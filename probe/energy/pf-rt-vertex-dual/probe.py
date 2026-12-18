#!/usr/bin/env python3
"""Five-level numerical probe for ``pf-rt-vertex-dual-v1``.

Run from the repository root with the project Python, for example:
  PYTHONPATH=py ~/miniconda3/envs/py312/bin/python \
      probe/energy/pf-rt-vertex-dual/probe.py

Every completed convergence case is saved to results.json.  After an interrupted
run, ``--resume`` retains completed cases with the same locked spec hash.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.linalg import eigh

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "py"))

from fvm_research import CONTRACT_ID, contract_hash, make_problem, mesh_family, testkit  # noqa: E402
from fvm_research.adapters.pf_rt_quad import PFRTQuadAdapter  # noqa: E402
from fvm_research.dual_meshes import centroid_dual_quad_mesh  # noqa: E402
from fvm_research.testkit import cell_balance_from_flux  # noqa: E402

LOCKED_HASH = "15873fa8728e556fe9d510f6aded379b9f8aa58bc461fb59197a93080a227a71"


def log(message):
    line = str(message)
    print(line, flush=True)
    with (HERE / "probe.log").open("a") as stream:
        stream.write(line + "\n")


def dual_mesh(family: str, level: int):
    primal = mesh_family(family).generate(level)
    mesh = centroid_dual_quad_mesh(primal)
    if any(len(cell) != 4 for cell in mesh.cells):
        raise RuntimeError("dual construction produced a non-quad cell")
    return mesh


def nonaffinity(mesh):
    max_abs = 0.0
    max_ratio = 0.0
    for cell in mesh.cells:
        V = mesh.vertices[list(cell)]
        value = float(np.linalg.norm(V[0] - V[1] + V[2] - V[3]))
        max_abs = max(max_abs, value)
        max_ratio = max(max_ratio, value / mesh.h_max)
    return max_abs, max_ratio


def rates(hs, errors):
    return [float(value) for value in testkit.pairwise_rates(hs, errors)]


def run_case(adapter, mesh, problem):
    started = time.time()
    system = adapter.assemble(mesh, problem, problem.boundary)
    u = adapter.solve(system)
    elapsed = time.time() - started
    ctx = adapter._last_ctx
    residual = system.matrix @ ctx["sol"] - system.rhs
    kkt = float(
        np.linalg.norm(residual, ord=np.inf)
        / max(1.0, float(np.linalg.norm(system.rhs, ord=np.inf)))
    )
    cell_res, global_res = adapter.conservation_residual(
        mesh, u, problem, problem.boundary
    )
    na_abs, na_ratio = nonaffinity(mesh)
    geom = adapter._mesh_geom(mesh)
    min_det = min(float(np.min(cell["det_corners"])) for cell in geom["cells"])
    return {
        "mesh": mesh.family,
        "level": mesh.level,
        "n_cells": mesh.n_cells,
        "n_vertices": mesh.n_vertices,
        "n_faces": mesh.n_faces,
        "h": mesh.h_max,
        "min_area": mesh.diagnostics["min_area"],
        "max_quality": mesh.diagnostics["max_quality_ratio"],
        "min_corner_detJ": min_det,
        "nonaffinity_abs_max": na_abs,
        "nonaffinity_over_h": na_ratio,
        "n_free_flux": system.dof_map["n_free_flux"],
        "n_pressure": system.dof_map["n_pressure_dofs"],
        "n_quadrature_points_per_direction": system.dof_map[
            "quadrature_points_per_direction"
        ],
        "nnz": int(system.matrix.nnz),
        "solve_time_s": elapsed,
        "kkt_residual": kkt,
        "pressure_l2": adapter.pressure_l2_error(mesh, u, problem, problem.boundary),
        "flux_l2": adapter.flux_l2_error(mesh, u, problem, problem.boundary),
        "cell_balance_max": cell_res,
        "global_balance": global_res,
        "constraint": system.constraint,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    spec_hash = hashlib.sha256((HERE / "spec.md").read_bytes()).hexdigest()
    if spec_hash != LOCKED_HASH:
        raise RuntimeError(f"spec hash changed: {spec_hash}")
    if not args.resume:
        (HERE / "probe.log").write_text("")
    result_path = HERE / "results.json"
    if args.resume and result_path.exists():
        out = json.loads(result_path.read_text())
        if out.get("spec_hash") != spec_hash:
            raise RuntimeError("cannot resume a different spec hash")
    else:
        out = {
            "spec_id": "pf-rt-vertex-dual-v1",
            "spec_hash": spec_hash,
            "contract_id": CONTRACT_ID,
            "contract_hash": contract_hash(),
            "partial": True,
            "degree_scope": [1, 2],
            "mesh_families": ["centroid duals of kershaw", "centroid duals of sine"],
            "conservation_center": "one dual control volume per original primal vertex",
            "space_flux": "RT_r(ref square)=Q_{r+1,r} x Q_{r,r+1}, bilinear Piola",
            "space_pressure": "Q_r reference-monomial coefficients; internal moments via SPD Gram map",
            "quadrature_order_rule": "n=2*r+8 per direction (fixed function of r)",
            "parameter_registry": [],
        }
    out["partial"] = True
    for key in (
        "mesh_diagnostics", "exact_tests", "arbitrary_dof_checks", "spectral_checks",
        "local_mass_checks", "convergence", "quadrature_sensitivity", "mutations",
    ):
        out.setdefault(key, [])

    def save():
        result_path.write_text(json.dumps(out, indent=2, ensure_ascii=False))

    started = time.time()
    log(f"spec_hash = {spec_hash}; contract_hash = {out['contract_hash']}")

    # 1. Vertex ownership, topology, and positive geometry on all five levels.
    mesh_rows = []
    for family in ("kershaw", "sine"):
        for level in range(5):
            mesh = dual_mesh(family, level)
            adapter = PFRTQuadAdapter(degree=1, spec_hash=spec_hash)
            geom = adapter._mesh_geom(mesh)
            min_det = min(float(np.min(cell["det_corners"])) for cell in geom["cells"])
            na_abs, na_ratio = nonaffinity(mesh)
            n = int(round(np.sqrt(mesh.diagnostics["n_primal_cells"])))
            topology_ok = bool(
                mesh.n_cells == (n + 1) ** 2
                and mesh.n_vertices == (n + 2) ** 2
                and len(mesh.boundary_faces()) == 4 * (n + 1)
                and abs(mesh.diagnostics["total_area"] - 1.0) < 1e-10
                and min_det > 0.0
                and all(
                    len(face.cells) == 2 and face.cells[0][1] + face.cells[1][1] == 0
                    for face in mesh.faces if not face.is_boundary
                )
            )
            row = {
                "family": family,
                "dual_family": mesh.family,
                "level": level,
                "n_cells": mesh.n_cells,
                "n_vertices": mesh.n_vertices,
                "n_faces": mesh.n_faces,
                "n_boundary_faces": len(mesh.boundary_faces()),
                "h": mesh.h_max,
                "min_area": mesh.diagnostics["min_area"],
                "max_quality": mesh.diagnostics["max_quality_ratio"],
                "min_corner_detJ": min_det,
                "nonaffinity_abs_max": na_abs,
                "nonaffinity_over_h": na_ratio,
                "vertex_ownership_and_topology_ok": topology_ok,
            }
            mesh_rows.append(row)
            log(
                f"topology {family} L{level}: C={mesh.n_cells} V={mesh.n_vertices} "
                f"minDet={min_det:.3e} quality={row['max_quality']:.3f} ok={topology_ok}"
            )
    out["mesh_diagnostics"] = mesh_rows
    save()

    # 2. Exactness, conservation, and all four boundary partitions.
    exact_rows = []
    for family in ("kershaw", "sine"):
        mesh = dual_mesh(family, 0)
        for r in (1, 2):
            adapter = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
            for pname in ("poly2_iso", "poly2_aniso"):
                for bname in ("dirichlet", "neumann", "mixed_lr", "mixed_bl"):
                    problem = make_problem(pname, bname)
                    system = adapter.assemble(mesh, problem, problem.boundary)
                    u = adapter.solve(system)
                    ctx = adapter._last_ctx
                    kkt = float(
                        np.linalg.norm(system.matrix @ ctx["sol"] - system.rhs, ord=np.inf)
                        / max(1.0, float(np.linalg.norm(system.rhs, ord=np.inf)))
                    )
                    cell_res, global_res = adapter.conservation_residual(
                        mesh, u, problem, problem.boundary
                    )
                    row = {
                        "family": family,
                        "r": r,
                        "problem": pname,
                        "boundary": bname,
                        "pressure_l2": adapter.pressure_l2_error(mesh, u, problem, problem.boundary),
                        "flux_l2": adapter.flux_l2_error(mesh, u, problem, problem.boundary),
                        "cell_balance_max": cell_res,
                        "global_balance": global_res,
                        "kkt_symmetry": testkit.check_symmetry(system),
                        "harness_balance_identity": testkit.check_balance_identity(mesh, adapter, u, problem),
                        "kkt_relative_residual": kkt,
                    }
                    exact_rows.append(row)
                    log(
                        f"exact {family} r={r} {pname}/{bname}: "
                        f"P={row['pressure_l2']:.2e} Q={row['flux_l2']:.2e} "
                        f"balance={cell_res:.2e}"
                    )
    out["exact_tests"] = exact_rows
    flux_ok = all(row["flux_l2"] < 2e-9 for row in exact_rows)
    pressure_r2_ok = all(row["pressure_l2"] < 2e-9 for row in exact_rows if row["r"] == 2)
    conservation_ok = all(
        row["cell_balance_max"] < 2e-8
        and abs(row["global_balance"]) < 2e-8
        and row["harness_balance_identity"] < 2e-8
        and row["kkt_symmetry"] == 0.0
        for row in exact_rows
    )
    out["exact_checks"] = {
        "flux_reproduction_all_families_boundaries_r1_r2": bool(flux_ok),
        "pressure_reproduction_r2": bool(pressure_r2_ok),
        "conservation_symmetry_arbitrary_state_balance": bool(conservation_ok),
        "max_flux_l2": max(row["flux_l2"] for row in exact_rows),
        "max_pressure_l2_r2": max(row["pressure_l2"] for row in exact_rows if row["r"] == 2),
        "r1_pressure_l2_range": [
            min(row["pressure_l2"] for row in exact_rows if row["r"] == 1),
            max(row["pressure_l2"] for row in exact_rows if row["r"] == 1),
        ],
    }
    save()

    # 3. Conservation is an identity for arbitrary pressure DOFs.
    arbitrary_rows = []
    for r in (1, 2):
        mesh = dual_mesh("kershaw", 0)
        adapter = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
        problem = make_problem("trig_aniso", "mixed_lr")
        system = adapter.assemble(mesh, problem, problem.boundary)
        u = adapter.solve(system)
        random_u = np.random.default_rng(71 + r).normal(size=u.shape)
        residual = adapter.cell_residuals(mesh, random_u, problem, problem.boundary)
        flux = adapter.oriented_face_fluxes(mesh, random_u)
        expected = cell_balance_from_flux(mesh, flux, problem, 8)
        row = {
            "r": r,
            "random_dof_balance_identity": float(np.max(np.abs(residual - expected))),
            "oriented_flux_shape_ok": flux.shape == (mesh.n_faces,),
        }
        arbitrary_rows.append(row)
        log(f"arbitrary DOF r={r}: {row['random_dof_balance_identity']:.3e}")
    out["arbitrary_dof_checks"] = arbitrary_rows
    save()

    # 4. Local W SPD, generalized reduced spectra, and Neumann gauge.
    spectral_rows = []
    for r in (1, 2):
        mesh = dual_mesh("kershaw", 0)
        adapter = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
        for bname in ("dirichlet", "mixed_lr", "neumann"):
            problem = make_problem("trig_aniso", bname)
            system = adapter.assemble(mesh, problem, problem.boundary)
            u = adapter.solve(system)
            A = adapter.reduced_operator_dense(mesh, problem, problem.boundary)
            M = adapter.pressure_mass_matrix(mesh, problem, problem.boundary)
            values = eigh(A, M, eigvals_only=True)
            zero_count = int(np.sum(values <= 1e-8 * max(1.0, values[-1])))
            row = {
                "r": r,
                "boundary": bname,
                "reduced_symmetry": float(np.max(np.abs(A - A.T))),
                "eig_min": float(values[0]),
                "eig_second": float(values[1]),
                "eig_max": float(values[-1]),
                "zero_count_at_1e-8max": zero_count,
                "cond_nonzero": float(values[-1] / values[1 if bname == "neumann" else 0]),
            }
            if bname == "neumann":
                row["gauge_integral"] = float(abs(adapter._last_ctx["gvec"] @ u))
            spectral_rows.append(row)
            log(
                f"spectrum r={r} {bname}: min={values[0]:.3e} "
                f"second={values[1]:.3e} zeros={zero_count}"
            )
    out["spectral_checks"] = spectral_rows

    local_rows = []
    for r in (1, 2):
        adapter = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
        for family in ("kershaw", "sine"):
            mesh = dual_mesh(family, 1)
            for pname in ("trig_aniso", "smooth_var"):
                problem = make_problem(pname, "dirichlet")
                row = {
                    "r": r,
                    "family": family,
                    "problem": pname,
                    **adapter.local_mass_diagnostics(mesh, problem),
                }
                local_rows.append(row)
                log(
                    f"local W r={r} {family}/{pname}: "
                    f"minEig={row['min_eigenvalue']:.3e} SPD={row['all_spd']}"
                )
    out["local_mass_checks"] = local_rows
    save()

    # 5. Five-level convergence, incrementally saved after every complete case.
    convergence = out["convergence"]

    def add_convergence(label, r, pname, bname, family):
        if any(case["label"] == label for case in convergence):
            log(f"resume: skip completed {label}")
            return
        adapter = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
        rows = []
        for level in range(5):
            mesh = dual_mesh(family, level)
            problem = make_problem(pname, bname)
            record = run_case(adapter, mesh, problem)
            rows.append(record)
            log(
                f"level {label} L{level}: P={record['pressure_l2']:.3e} "
                f"Q={record['flux_l2']:.3e} KKT={record['kkt_residual']:.2e}"
            )
        hs = [row["h"] for row in rows]
        ps = [row["pressure_l2"] for row in rows]
        qs = [row["flux_l2"] for row in rows]
        case = {
            "label": label,
            "r": r,
            "problem": pname,
            "boundary": bname,
            "family": family,
            "levels": list(range(5)),
            "hs": hs,
            "pressure_l2_errors": ps,
            "flux_l2_errors": qs,
            "pressure_pairwise_rates": rates(hs, ps),
            "flux_pairwise_rates": rates(hs, qs),
            "pressure_fitted_last3": float(testkit.fitted_order(hs, ps, fit_points=3)),
            "flux_fitted_last3": float(testkit.fitted_order(hs, qs, fit_points=3)),
            "rows": rows,
            "max_kkt_residual": max(row["kkt_residual"] for row in rows),
            "max_cell_balance": max(row["cell_balance_max"] for row in rows),
        }
        convergence.append(case)
        out["convergence_summary"] = [
            {
                "label": item["label"],
                "r": item["r"],
                "pressure_fitted_last3": item["pressure_fitted_last3"],
                "flux_fitted_last3": item["flux_fitted_last3"],
                "pressure_last_pair": item["pressure_pairwise_rates"][-1],
                "flux_last_pair": item["flux_pairwise_rates"][-1],
            }
            for item in convergence
        ]
        save()
        log(
            f"conv {label}: P={case['pressure_pairwise_rates']} "
            f"Q={case['flux_pairwise_rates']} fit="
            f"{case['pressure_fitted_last3']:.3f}/{case['flux_fitted_last3']:.3f}"
        )

    for r in (1, 2):
        for family in ("kershaw", "sine"):
            add_convergence(f"trig_aniso-dirichlet-{family}-r{r}", r, "trig_aniso", "dirichlet", family)
            add_convergence(f"smooth_var-dirichlet-{family}-r{r}", r, "smooth_var", "dirichlet", family)
    for pname in ("trig_aniso", "smooth_var"):
        for bname in ("neumann", "mixed_lr", "mixed_bl"):
            add_convergence(f"{pname}-{bname}-kershaw-r2", 2, pname, bname, "kershaw")

    # 6. Fixed quadrature versus +4 points per direction.
    quadrature_rows = []
    for r in (1, 2):
        mesh = dual_mesh("kershaw", 1)
        problem = make_problem("smooth_var", "dirichlet")
        values = []
        for extra in (0, 4):
            adapter = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
            adapter._quad_points = 2 * r + 8 + extra  # diagnostic only, not the scheme
            system = adapter.assemble(mesh, problem, problem.boundary)
            u = adapter.solve(system)
            values.append((
                adapter.pressure_l2_error(mesh, u, problem, problem.boundary),
                adapter.flux_l2_error(mesh, u, problem, problem.boundary),
            ))
        row = {
            "r": r,
            "n_fixed": 2 * r + 8,
            "n_check": 2 * r + 12,
            "pressure_l2_fixed": values[0][0],
            "pressure_l2_check": values[1][0],
            "flux_l2_fixed": values[0][1],
            "flux_l2_check": values[1][1],
            "pressure_abs_diff": abs(values[0][0] - values[1][0]),
            "flux_abs_diff": abs(values[0][1] - values[1][1]),
        }
        quadrature_rows.append(row)
        log(f"quadrature r={r}: dP={row['pressure_abs_diff']:.3e} dQ={row['flux_abs_diff']:.3e}")
    out["quadrature_sensitivity"] = quadrature_rows
    save()

    # 7. Internal-moment coordinate/activity diagnostics and red-light mutations.
    mesh = dual_mesh("kershaw", 0)
    adapter = PFRTQuadAdapter(degree=2, spec_hash=spec_hash)
    problem = make_problem("poly2_aniso", "dirichlet")
    system = adapter.assemble(mesh, problem, problem.boundary)
    u = adapter.solve(system)
    A = adapter.reduced_operator_dense(mesh, problem, problem.boundary)
    M = adapter.pressure_mass_matrix(mesh, problem, problem.boundary)
    nq = 9
    min_gram_eig = min(
        float(np.linalg.eigvalsh(M[cid*nq:(cid+1)*nq, cid*nq:(cid+1)*nq])[0])
        for cid in range(mesh.n_cells)
    )
    out["internal_mode_checks"] = {
        "min_pressure_gram_eigenvalue": min_gram_eig,
        "min_reduced_diagonal_all_pressure_modes": float(np.min(np.diag(A))),
        "all_pressure_modes_active": bool(np.min(np.diag(A)) > 1e-9),
        "moment_coordinate_map": "mu_K=M_K a_K; block-diagonal fixed SPD pressure Gram matrix",
    }
    base_flux = adapter.flux_l2_error(mesh, u, problem, problem.boundary)
    u_bad = u.copy()
    u_bad[nq - 1] += 1e-2
    bad_flux = adapter.flux_l2_error(mesh, u_bad, problem, problem.boundary)
    mutations = [{
        "name": "highest_pressure_mode_perturbation_1e-2",
        "base_flux_l2": base_flux,
        "mutated_flux_l2": bad_flux,
        "red": bool(bad_flux > 1e-5 and bad_flux > 100 * max(base_flux, 1e-16)),
    }]
    flux = adapter.oriented_face_fluxes(mesh, u)
    fid = next(face.id for face in mesh.faces if face.is_boundary)
    flux_bad = flux.copy()
    flux_bad[fid] *= -1.0
    base_balance = cell_balance_from_flux(mesh, flux, problem, 8)
    bad_balance = cell_balance_from_flux(mesh, flux_bad, problem, 8)
    mutations.append({
        "name": "flip_one_boundary_face_flux_sign",
        "face_id": int(fid),
        "base_max_balance": float(np.max(np.abs(base_balance))),
        "mutated_max_balance": float(np.max(np.abs(bad_balance))),
        "red": bool(np.max(np.abs(bad_balance)) > 1e-6),
    })
    out["mutations"] = mutations
    save()

    # 8. Evidence-bounded verdict and human-readable report.
    max_kkt = max(case["max_kkt_residual"] for case in convergence)
    max_balance = max(case["max_cell_balance"] for case in convergence)
    spectra_ok = all(
        (row["zero_count_at_1e-8max"] == 1 and row["eig_second"] > 1e-8)
        if row["boundary"] == "neumann"
        else (row["zero_count_at_1e-8max"] == 0 and row["eig_min"] > 1e-8)
        for row in spectral_rows
    )
    topology_ok = all(row["vertex_ownership_and_topology_ok"] for row in mesh_rows)
    local_spd_ok = all(row["all_spd"] for row in local_rows)
    arbitrary_ok = all(row["random_dof_balance_identity"] < 2e-8 for row in arbitrary_rows)
    mutations_ok = all(row["red"] for row in mutations)
    high_order_ok = all(
        case["pressure_fitted_last3"] >= case["r"] + 0.8
        and case["flux_fitted_last3"] >= case["r"] + 0.8
        for case in convergence
    )
    core_ok = bool(
        topology_ok and conservation_ok and arbitrary_ok and spectra_ok and local_spd_ok
        and max_kkt < 1e-8 and max_balance < 1e-8 and mutations_ok
    )
    out["solver_summary"] = {
        "max_kkt_relative_residual_convergence": max_kkt,
        "max_cell_balance_residual_convergence": max_balance,
        "local_mass_all_spd": local_spd_ok,
        "empty_parameter_registry": out["parameter_registry"] == [],
        "all_observed_tail_rates_at_least_order_minus_0p2": high_order_ok,
    }
    verdict = {
        "candidateId": "pf-rt-vertex-dual",
        "spec_id": "pf-rt-vertex-dual-v1",
        "spec_hash": spec_hash,
        "contract_id": CONTRACT_ID,
        "contract_hash": out["contract_hash"],
        "channel": "NUM",
        "schemeStatus": "usable-in-scope" if core_ok else "open",
        "targetStatus": "limited",
        "evidenceLevel": "E0+E1",
        "scope": (
            "strictly convex centroid-dual quadrilaterals of contract kershaw/sine logical "
            "quad meshes; one dual cell per original vertex; RT_1/Q_1 and RT_2/Q_2; "
            "C1/C2/C3; four boundary partitions and pure-Neumann gauge"
        ),
        "parameterAudit": "empty; fixed centers, midpoints, RT/Piola, quadrature and gauge",
        "checks": [
            {"name": "vertex_owned_dual_topology", "redLight": "bad tiling/incidence/detJ", "result": topology_ok, "value": len(mesh_rows)},
            {"name": "exact_flux_and_r2_pressure", "redLight": "reproduction error >=2e-9", "result": bool(flux_ok and pressure_r2_ok), "value": out["exact_checks"]},
            {"name": "conservation_for_solution_and_random_dofs", "redLight": "balance >=2e-8", "result": bool(conservation_ok and arbitrary_ok), "value": arbitrary_rows},
            {"name": "local_and_reduced_spd_kernel", "redLight": "non-SPD or wrong Neumann nullity", "result": bool(local_spd_ok and spectra_ok), "value": spectral_rows},
            {"name": "red_light_mutations", "redLight": "mutation does not fail", "result": mutations_ok, "value": mutations},
            {"name": "observed_high_order_rates", "redLight": "tail fit below r+0.8", "result": high_order_ok, "value": out["convergence_summary"]},
        ],
        "mainResults": {
            "max_exact_flux_l2": out["exact_checks"]["max_flux_l2"],
            "max_exact_pressure_l2_r2": out["exact_checks"]["max_pressure_l2_r2"],
            "max_kkt_relative_residual": max_kkt,
            "max_cell_balance_residual": max_balance,
            "r1_pressure_tail_fit_range": [min(c["pressure_fitted_last3"] for c in convergence if c["r"] == 1), max(c["pressure_fitted_last3"] for c in convergence if c["r"] == 1)],
            "r1_flux_tail_fit_range": [min(c["flux_fitted_last3"] for c in convergence if c["r"] == 1), max(c["flux_fitted_last3"] for c in convergence if c["r"] == 1)],
            "r2_pressure_tail_fit_range": [min(c["pressure_fitted_last3"] for c in convergence if c["r"] == 2), max(c["pressure_fitted_last3"] for c in convergence if c["r"] == 2)],
            "r2_flux_tail_fit_range": [min(c["flux_fitted_last3"] for c in convergence if c["r"] == 2), max(c["flux_fitted_last3"] for c in convergence if c["r"] == 2)],
        },
        "uncoveredObligations": [
            "mesh-uniform inf-sup/Poincare, approximation, consistency and high-order error root theorem",
            "general polygons, curved cells, 3D, C4 and dual-mesh repair outside the declared admissible families",
            "exact rational non-affine volume integration",
            "independent mathematical reviewer and physical numerical-operator Lean bridge",
            "mathematical novelty beyond standard RT on a centroid-dual complex",
        ],
        "scopeNote": (
            "The complete mixed KKT system is saddle-point, not SPD; SPD refers to W_ff "
            "and the pressure Schur complement after boundary elimination/gauge. "
            "Pressure coefficients are not mislabeled as moment values; mu=M a is the "
            "documented invertible internal-moment coordinate map."
        ),
    }
    out["verdict"] = verdict
    out["partial"] = False
    out["runtime_s"] = time.time() - started
    save()
    (HERE / "verdict-num.json").write_text(json.dumps(verdict, indent=2, ensure_ascii=False))

    lines = [
        "# pf-rt-vertex-dual 数值验证报告（2026-12-18）",
        "",
        f"规格：`pf-rt-vertex-dual-v1`，SHA-256 `{spec_hash}`；合同 `{CONTRACT_ID}`，哈希 `{out['contract_hash']}`。",
        "",
        "每个对偶控制体唯一归属于一个原始顶点；内部/非角边界/角顶点分别使用四个单元中心、两个中心加两个边界边中点、一个中心加两个中点及原始角点。未做三角化、几何松弛或参数修复。",
        "",
        "完整 KKT 是鞍点系统；SPD 结论是局部 `W` 与压力 Schur 补。压力实现坐标是参考单项式系数，内部矩坐标由可逆 SPD Gram 映射 `mu=M a` 给出；RT 通量含真实内部矩自由度。",
        "",
        "## 核心结论",
        "",
        f"- 数值核心可用性：**{'通过' if core_ok else '未通过/开放'}**；高阶经验阶目标检查：**{'通过' if high_order_ok else '未通过'}**。",
        f"- 精确通量最大误差 `{out['exact_checks']['max_flux_l2']:.3e}`；r=2 精确压力最大误差 `{out['exact_checks']['max_pressure_l2_r2']:.3e}`。",
        f"- 五层收敛最大 KKT 相对残差 `{max_kkt:.3e}`；最大对偶胞平衡残差 `{max_balance:.3e}`。",
        "- 证据仅为 E0+E1；观测斜率不是收敛定理，targetStatus 保持 `limited`。",
        "",
        "## 对偶拓扑与几何",
        "",
        "| 原始族 | level | 对偶胞/顶点/面 | h | min detJ | max quality | non-affinity/h | 拓扑 |",
        "|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for row in mesh_rows:
        lines.append(
            f"| {row['family']} | {row['level']} | {row['n_cells']}/{row['n_vertices']}/{row['n_faces']} | "
            f"{row['h']:.4f} | {row['min_corner_detJ']:.3e} | {row['max_quality']:.3f} | "
            f"{row['nonaffinity_over_h']:.3e} | {row['vertex_ownership_and_topology_ok']} |"
        )
    lines.extend([
        "",
        "## 精确性、四边界与守恒",
        "",
        f"32 个 E0 用例（2 网格族 × 2 阶 × 2 多项式 × 4 边界）通量复现：`{flux_ok}`；r=2 压力复现：`{pressure_r2_ok}`；守恒/对称/任意状态平衡：`{conservation_ok}`。",
        "",
        f"r=1 二次压力投影误差范围 `[{out['exact_checks']['r1_pressure_l2_range'][0]:.3e}, {out['exact_checks']['r1_pressure_l2_range'][1]:.3e}]`，不把它伪报成精确复现。",
        "",
        "## SPD、核与内部模态",
        "",
        "| r | 边界 | min eig | second eig | max eig | 零模数 | 非零条件数 | gauge |",
        "|---:|---|---:|---:|---:|---:|---:|---:|",
    ])
    for row in spectral_rows:
        gauge = f"{row['gauge_integral']:.2e}" if "gauge_integral" in row else "-"
        lines.append(
            f"| {row['r']} | {row['boundary']} | {row['eig_min']:.3e} | {row['eig_second']:.3e} | "
            f"{row['eig_max']:.3e} | {row['zero_count_at_1e-8max']} | {row['cond_nonzero']:.3f} | {gauge} |"
        )
    lines.extend([
        "",
        f"局部 W 全 SPD：`{local_spd_ok}`；压力 Gram 最小特征值 `{min_gram_eig:.3e}`；全部压力模态进入约化算子：`{out['internal_mode_checks']['all_pressure_modes_active']}`。这些是有限 patch 诊断，不是网格一致下界。",
        "",
        "## 五层收敛（全部相邻阶与末三层拟合）",
        "",
        "| 用例 | 压力误差历史 | 通量误差历史 | 压力相邻阶 | 通量相邻阶 | 拟合 P/Q |",
        "|---|---|---|---|---|---:|",
    ])
    for case in convergence:
        pe = ", ".join(f"{value:.2e}" for value in case["pressure_l2_errors"])
        qe = ", ".join(f"{value:.2e}" for value in case["flux_l2_errors"])
        pr = ", ".join(f"{value:.3f}" for value in case["pressure_pairwise_rates"])
        qr = ", ".join(f"{value:.3f}" for value in case["flux_pairwise_rates"])
        lines.append(
            f"| {case['label']} | {pe} | {qe} | {pr} | {qr} | "
            f"{case['pressure_fitted_last3']:.3f}/{case['flux_fitted_last3']:.3f} |"
        )
    lines.extend([
        "",
        "每层的 h、DOF、质量、非仿射度、KKT、守恒和求解时间均在 `results.json` 的 `convergence[].rows` 中，未用摘要替代原始数据。",
        "",
        "## 求积敏感度与变异",
        "",
        "| r | 固定 n | 检查 n | 压力误差差 | 通量误差差 |",
        "|---:|---:|---:|---:|---:|",
    ])
    for row in quadrature_rows:
        lines.append(
            f"| {row['r']} | {row['n_fixed']} | {row['n_check']} | "
            f"{row['pressure_abs_diff']:.3e} | {row['flux_abs_diff']:.3e} |"
        )
    lines.append("")
    for mutation in mutations:
        lines.append(f"- `{mutation['name']}`：red=`{mutation['red']}`；完整数值见 results.json。")
    lines.extend([
        "",
        "## 限制",
        "",
        "- 仅声明域内的直线边严格凸对偶四边形；不覆盖一般多边形、曲边、3D、C4 或自动几何修复。",
        "- 没有网格一致 inf–sup/Poincaré、逼近/一致性、对偶误差或高阶收敛根定理；不能把经验阶升级为 E3。",
        "- 非仿射有理积分采用固定高阶 Gauss 而非精确积分；+4 敏感度只是诊断。",
        "- 标准 RT 在质心对偶复形上的应用，不主张数学新颖性；尚无独立代理审查。",
        "",
    ])
    (HERE / "report.md").write_text("\n".join(lines))
    log(f"complete in {out['runtime_s']:.1f}s; verdict={verdict['schemeStatus']}/{verdict['targetStatus']}")


if __name__ == "__main__":
    main()
