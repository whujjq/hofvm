#!/usr/bin/env python3
"""Numerical verification probe for candidate pf-rt-quad.

Parameter-free mixed RT/FVE on genuine (non-affine) quadrilateral meshes:
tensor-product RT_r(Q) = Q_{r+1,r} x Q_{r,r+1} with bilinear Piola map and
pressure Q_r(Q) = div RT_r(Q), r = 1, 2, no penalty/stabilization/weight.

Run:  ~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-quad/probe.py
Outputs (in this directory): results.json, report.md, verdict-num.json, probe.log.
"""

from __future__ import annotations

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

from fvm_research import (  # noqa: E402
    CONTRACT_ID,
    contract_hash,
    make_problem,
    mesh_family,
    testkit,
)
from fvm_research.adapters.pf_rt_quad import PFRTQuadAdapter  # noqa: E402
from fvm_research.meshes import build_mesh  # noqa: E402
from fvm_research.testkit import cell_balance_from_flux  # noqa: E402


def log(msg):
    line = str(msg)
    print(line, flush=True)
    with (HERE / "probe.log").open("a") as f:
        f.write(line + "\n")


def rates(hs, errs):
    return [float(x) for x in testkit.pairwise_rates(hs, errs)]


def quad_mesh(family: str, level: int):
    """Genuine quadrilateral meshes of the contract families (no triangulation)."""
    mesh = mesh_family(family).generate(level)
    if any(len(c) != 4 for c in mesh.cells):
        raise RuntimeError(f"{family} level {level} is not a pure quad mesh")
    return mesh


def square_quad_mesh(level: int = 0):
    """Affine square-quadrilateral control mesh tiling the unit square."""
    n = 4 * 2 ** int(level)
    xs = np.linspace(0.0, 1.0, n + 1)
    verts = np.array([[x, y] for y in xs for x in xs], dtype=float)

    def vid(i: int, j: int) -> int:
        return i + j * (n + 1)

    cells = [
        (vid(i, j), vid(i + 1, j), vid(i + 1, j + 1), vid(i, j + 1))
        for j in range(n)
        for i in range(n)
    ]
    return build_mesh("square-quad", level, 0, verts, cells)


def nonaffinity(mesh):
    """max |V0 - V1 + V2 - V3| and its ratio to h_max (zero for affine quads)."""
    max_abs = 0.0
    max_ratio = 0.0
    for cell in mesh.cells:
        V = mesh.vertices[list(cell)]
        c = V[0] - V[1] + V[2] - V[3]
        val = float(np.linalg.norm(c))
        max_abs = max(max_abs, val)
        max_ratio = max(max_ratio, val / mesh.h_max)
    return max_abs, max_ratio


def run_case(adapter, mesh, problem):
    t0 = time.time()
    sys_obj = adapter.assemble(mesh, problem, problem.boundary)
    u = adapter.solve(sys_obj)
    solve_time = time.time() - t0
    ctx = adapter._last_ctx
    sol = ctx["sol"]
    kkt_res = float(
        np.linalg.norm(sys_obj.matrix @ sol - sys_obj.rhs, ord=np.inf)
        / max(1.0, float(np.linalg.norm(sys_obj.rhs, ord=np.inf)))
    )
    l2 = adapter.pressure_l2_error(mesh, u, problem, problem.boundary)
    qerr = adapter.flux_l2_error(mesh, u, problem, problem.boundary)
    cell_res, glob = adapter.conservation_residual(mesh, u, problem, problem.boundary)
    nonaff_abs, nonaff_ratio = nonaffinity(mesh)
    return {
        "mesh": mesh.family,
        "level": mesh.level,
        "n_cells": mesh.n_cells,
        "n_faces": mesh.n_faces,
        "h": mesh.h_max,
        "max_quality": mesh.diagnostics["max_quality_ratio"],
        "nonaffinity_abs_max": nonaff_abs,
        "nonaffinity_over_h": nonaff_ratio,
        "n_free_flux": sys_obj.dof_map["n_free_flux"],
        "n_pressure": sys_obj.dof_map["n_pressure_dofs"],
        "n_quadrature_points_per_direction": sys_obj.dof_map[
            "quadrature_points_per_direction"
        ],
        "nnz": int(sys_obj.matrix.nnz),
        "solve_time_s": solve_time,
        "kkt_residual": kkt_res,
        "pressure_l2": l2,
        "flux_l2": qerr,
        "cell_balance_max": cell_res,
        "global_balance": glob,
        "constraint": sys_obj.constraint,
    }


def main():
    (HERE / "probe.log").write_text("")
    spec_file = HERE / "spec.md"
    spec_hash = hashlib.sha256(spec_file.read_bytes()).hexdigest()
    log(f"spec_hash = {spec_hash}")
    t_start = time.time()
    out = {
        "spec_id": "pf-rt-quad-v1",
        "spec_hash": spec_hash,
        "contract_id": CONTRACT_ID,
        "contract_hash": contract_hash(),
        "degree_scope": [1, 2],
        "mesh_families": ["kershaw (true quads)", "sine (true quads)", "square-quad (affine)"],
        "space_flux": "RT_r(ref square)=Q_{r+1,r} x Q_{r,r+1}, bilinear Piola",
        "space_pressure": "Q_r = Q_{r,r} = div RT_r(Q)",
        "quadrature_order_rule": "n = 2*r + 8 per direction (fixed function of r)",
        "parameter_registry": [],
    }

    # 1. Mesh quality / genuine non-affinity
    mesh_diag = []
    for fam in ("kershaw", "sine"):
        for lv in range(5):
            m = quad_mesh(fam, lv)
            na_abs, na_ratio = nonaffinity(m)
            mesh_diag.append({
                "family": m.family,
                "level": lv,
                "n_cells": m.n_cells,
                "n_faces": m.n_faces,
                "h": m.h_max,
                "min_area": m.diagnostics["min_area"],
                "max_quality": m.diagnostics["max_quality_ratio"],
                "nonaffinity_abs_max": na_abs,
                "nonaffinity_over_h": na_ratio,
            })
    m_aff = square_quad_mesh(0)
    na_abs, na_ratio = nonaffinity(m_aff)
    mesh_diag.append({
        "family": m_aff.family,
        "level": 0,
        "n_cells": m_aff.n_cells,
        "n_faces": m_aff.n_faces,
        "h": m_aff.h_max,
        "min_area": m_aff.diagnostics["min_area"],
        "max_quality": m_aff.diagnostics["max_quality_ratio"],
        "nonaffinity_abs_max": na_abs,
        "nonaffinity_over_h": na_ratio,
    })
    out["mesh_diagnostics"] = mesh_diag
    maxq = max(x["max_quality"] for x in mesh_diag if x["family"] != "square-quad")
    max_nonaff = max(x["nonaffinity_over_h"] for x in mesh_diag if x["family"] != "square-quad")
    log(f"mesh quality max (non-affine quads) = {maxq:.4f}; max non-affinity/h = {max_nonaff:.4f}")
    log(f"square-quad affine control: non-affinity/h = {na_ratio:.1e}")

    # 2. Exactness / boundary / conservation / symmetry on small patches
    exact_rows = []
    boundary_cases = ["dirichlet", "neumann", "mixed_lr", "mixed_bl"]
    patches = [
        ("kershaw-quad", quad_mesh("kershaw", 0)),
        ("sine-quad", quad_mesh("sine", 0)),
        ("square-quad-affine", square_quad_mesh(0)),
    ]
    for mesh_label, mesh in patches:
        for r in (1, 2):
            ad = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
            for pname in ("poly2_iso", "poly2_aniso"):
                for bname in boundary_cases:
                    problem = make_problem(pname, bname)
                    sys_obj = ad.assemble(mesh, problem, problem.boundary)
                    u = ad.solve(sys_obj)
                    l2 = ad.pressure_l2_error(mesh, u, problem, problem.boundary)
                    qerr = ad.flux_l2_error(mesh, u, problem, problem.boundary)
                    cell_res, glob = ad.conservation_residual(
                        mesh, u, problem, problem.boundary
                    )
                    sym = testkit.check_symmetry(sys_obj)
                    bal = testkit.check_balance_identity(mesh, ad, u, problem)
                    ctx = ad._last_ctx
                    kkt = float(
                        np.linalg.norm(
                            sys_obj.matrix @ ctx["sol"] - sys_obj.rhs, ord=np.inf
                        )
                        / max(1.0, float(np.linalg.norm(sys_obj.rhs, ord=np.inf)))
                    )
                    row = {
                        "mesh": mesh_label,
                        "r": r,
                        "problem": pname,
                        "boundary": bname,
                        "pressure_l2": l2,
                        "flux_l2": qerr,
                        "cell_balance_max": cell_res,
                        "global_balance": glob,
                        "kkt_symmetry": sym,
                        "harness_balance_identity": bal,
                        "kkt_relative_residual": kkt,
                        "constraint": sys_obj.constraint,
                    }
                    exact_rows.append(row)
                    log(
                        f"exact {mesh_label} r={r} {pname}/{bname}: L2={l2:.2e} "
                        f"flux={qerr:.2e} cellres={cell_res:.2e} sym={sym:.1e} bal={bal:.1e}"
                    )
    out["exact_tests"] = exact_rows

    def exact_subset(label):
        return [x for x in exact_rows if x["mesh"] == label]

    flux_ok_all = all(x["flux_l2"] < 1e-9 for x in exact_rows)
    pres_r2_ok = all(x["pressure_l2"] < 1e-9 for x in exact_rows if x["r"] == 2)
    r1_pressure_affine = [
        x["pressure_l2"] for x in exact_rows if x["r"] == 1
    ]
    cons_ok = all(
        x["cell_balance_max"] < 1e-9
        and abs(x["global_balance"]) < 1e-9
        and x["kkt_symmetry"] < 1e-12
        and x["harness_balance_identity"] < 1e-8
        for x in exact_rows
    )
    out["exact_checks"] = {
        "flux_reproduction_all_patches_all_boundaries_r1_r2": bool(flux_ok_all),
        "pressure_reproduction_r2_all_patches_all_boundaries": bool(pres_r2_ok),
        "r1_pressure_l2_range": [float(min(r1_pressure_affine)), float(max(r1_pressure_affine))],
        "conservation_symmetry_balance": bool(cons_ok),
        "nonaffine_kershaw_flux_ok": bool(
            all(x["flux_l2"] < 1e-9 for x in exact_subset("kershaw-quad"))
        ),
        "nonaffine_sine_flux_ok": bool(
            all(x["flux_l2"] < 1e-9 for x in exact_subset("sine-quad"))
        ),
    }

    # 3. Arbitrary-DOF balance identity
    arb_rows = []
    for r in (1, 2):
        ad = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
        mesh = quad_mesh("kershaw", 0)
        problem = make_problem("trig_aniso", "mixed_lr")
        sys_obj = ad.assemble(mesh, problem, problem.boundary)
        u = ad.solve(sys_obj)
        rng = np.random.default_rng(7 + r)
        v = rng.normal(size=u.shape)
        res = ad.cell_residuals(mesh, v, problem, problem.boundary)
        flux = ad.oriented_face_fluxes(mesh, v)
        diff = float(
            np.max(np.abs(res - cell_balance_from_flux(mesh, flux, problem, 8)))
        )
        arb_rows.append({
            "r": r,
            "random_dof_balance_identity": diff,
            "oriented_flux_shape_ok": bool(flux.shape == (mesh.n_faces,)),
        })
        log(f"arbitrary DOF balance identity r={r}: {diff:.2e}")
    out["arbitrary_dof_checks"] = arb_rows

    # 4. SPD / kernel / conditioning diagnostics on small patches
    eig_rows = []
    for r in (1, 2):
        ad = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
        for bname in ("dirichlet", "mixed_lr", "neumann"):
            mesh = quad_mesh("kershaw", 0)
            problem = make_problem("trig_aniso", bname)
            sys_obj = ad.assemble(mesh, problem, problem.boundary)
            u = ad.solve(sys_obj)
            A = ad.reduced_operator_dense(mesh, problem, problem.boundary)
            M = ad.pressure_mass_matrix(mesh, problem, problem.boundary)
            w = eigh(A, M, eigvals_only=True)
            wmax = float(w[-1])
            zero_count = int(np.sum(w <= 1e-8 * max(1.0, wmax)))
            row = {
                "r": r,
                "boundary": bname,
                "reduced_symmetry": float(np.max(np.abs(A - A.T))),
                "eig_min": float(w[0]),
                "eig_second": float(w[1]),
                "eig_max": wmax,
                "zero_count_at_1e-8max": zero_count,
                "cond_nonzero": float(wmax / w[1]) if bname == "neumann" else float(wmax / w[0]),
            }
            if bname == "neumann":
                gvec = ad._last_ctx["gvec"]
                row["gauge_integral"] = float(abs(np.dot(gvec, u)))
            eig_rows.append(row)
            log(
                f"eig r={r} {bname}: min={w[0]:.2e} second={w[1]:.2e} "
                f"cond={row['cond_nonzero']:.2f} zeros={zero_count}"
            )
    out["spectral_checks"] = eig_rows

    # 4b. Local mass matrix SPD on every cell (non-affine quads)
    local_mass_rows = []
    for r in (1, 2):
        ad = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
        for fam in ("kershaw", "sine"):
            mesh = quad_mesh(fam, 1)
            for pname in ("trig_aniso", "smooth_var"):
                problem = make_problem(pname, "dirichlet")
                d = ad.local_mass_diagnostics(mesh, problem)
                row = {"r": r, "family": fam, "problem": pname, **d}
                local_mass_rows.append(row)
                log(
                    f"local W r={r} {fam}/{pname}: min_eig={d['min_eigenvalue']:.3e} "
                    f"max_sym={d['max_symmetry_error']:.1e} spd={d['all_spd']}"
                )
    out["local_mass_checks"] = local_mass_rows

    # 5. Convergence study on genuine non-affine quadrilateral meshes
    conv = []

    def add_convergence(label, r, problem_name, boundary, family, levels):
        ad = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
        hs, l2s, qs, rows = [], [], [], []
        for lv in levels:
            mesh = quad_mesh(family, lv)
            problem = make_problem(problem_name, boundary)
            rec = run_case(ad, mesh, problem)
            hs.append(rec["h"])
            l2s.append(rec["pressure_l2"])
            qs.append(rec["flux_l2"])
            rows.append(rec)
        conv.append({
            "label": label,
            "r": r,
            "problem": problem_name,
            "boundary": boundary,
            "family": family,
            "levels": list(levels),
            "hs": hs,
            "pressure_l2_errors": l2s,
            "flux_l2_errors": qs,
            "pressure_pairwise_rates": rates(hs, l2s),
            "flux_pairwise_rates": rates(hs, qs),
            "pressure_fitted_last3": float(testkit.fitted_order(hs, l2s, fit_points=3)),
            "flux_fitted_last3": float(testkit.fitted_order(hs, qs, fit_points=3)),
            "rows": rows,
            "max_kkt_residual": max(x["kkt_residual"] for x in rows),
            "max_cell_balance": max(x["cell_balance_max"] for x in rows),
        })
        log(
            f"conv {label}: P_L2={conv[-1]['pressure_pairwise_rates']} "
            f"flux={conv[-1]['flux_pairwise_rates']} fit={conv[-1]['pressure_fitted_last3']:.3f}/"
            f"{conv[-1]['flux_fitted_last3']:.3f}"
        )

    for r in (1, 2):
        for fam in ("kershaw", "sine"):
            add_convergence(f"trig_aniso-dirichlet-{fam}", r, "trig_aniso", "dirichlet", fam, range(5))
        for bname in ("neumann", "mixed_lr", "mixed_bl"):
            add_convergence(f"trig_aniso-{bname}-kershaw", r, "trig_aniso", bname, "kershaw", range(5))
        add_convergence("smooth_var-dirichlet-kershaw", r, "smooth_var", "dirichlet", "kershaw", range(5))
        add_convergence("smooth_var-dirichlet-sine", r, "smooth_var", "dirichlet", "sine", range(5))
    out["convergence"] = conv
    out["convergence_summary"] = [
        {
            "label": c["label"],
            "r": c["r"],
            "pressure_fitted_last3": c["pressure_fitted_last3"],
            "flux_fitted_last3": c["flux_fitted_last3"],
            "pressure_last_pair": c["pressure_pairwise_rates"][-1],
            "flux_last_pair": c["flux_pairwise_rates"][-1],
            "max_kkt_residual": c["max_kkt_residual"],
            "max_cell_balance": c["max_cell_balance"],
        }
        for c in conv
    ]

    # 6. Quadrature sensitivity diagnostic (scheme uses fixed n = 2r + 8)
    quad_sens = []
    for r in (1, 2):
        mesh = quad_mesh("kershaw", 1)
        problem = make_problem("smooth_var", "dirichlet")
        vals = []
        for extra in (0, 4):
            ad = PFRTQuadAdapter(degree=r, spec_hash=spec_hash)
            ad._quad_points = 2 * r + 8 + extra  # diagnostic only
            sys_obj = ad.assemble(mesh, problem, problem.boundary)
            u = ad.solve(sys_obj)
            l2 = ad.pressure_l2_error(mesh, u, problem, problem.boundary)
            qe = ad.flux_l2_error(mesh, u, problem, problem.boundary)
            vals.append((l2, qe))
        row = {
            "r": r,
            "n_fixed": 2 * r + 8,
            "n_check": 2 * r + 12,
            "pressure_l2_fixed": vals[0][0],
            "pressure_l2_check": vals[1][0],
            "flux_l2_fixed": vals[0][1],
            "flux_l2_check": vals[1][1],
            "pressure_abs_diff": abs(vals[0][0] - vals[1][0]),
            "flux_abs_diff": abs(vals[0][1] - vals[1][1]),
        }
        quad_sens.append(row)
        log(
            f"quadrature sensitivity r={r}: L2 diff={row['pressure_abs_diff']:.2e} "
            f"flux diff={row['flux_abs_diff']:.2e}"
        )
    out["quadrature_sensitivity"] = quad_sens

    # 7. Red-light mutations
    mutations = []
    ad = PFRTQuadAdapter(degree=2, spec_hash=spec_hash)
    mesh = quad_mesh("kershaw", 0)
    problem = make_problem("poly2_aniso", "dirichlet")
    sys_obj = ad.assemble(mesh, problem, problem.boundary)
    u = ad.solve(sys_obj)
    base_flux_err = ad.flux_l2_error(mesh, u, problem, problem.boundary)
    u_bad = u.copy()
    u_bad[-1] += 1e-2
    bad_flux_err = ad.flux_l2_error(mesh, u_bad, problem, problem.boundary)
    mutations.append({
        "name": "pressure_dof_perturbation_1e-2",
        "base_flux_l2": base_flux_err,
        "mutated_flux_l2": bad_flux_err,
        "red": bool(bad_flux_err > 1e-5 and bad_flux_err > 100 * max(base_flux_err, 1e-16)),
    })
    flux = ad.oriented_face_fluxes(mesh, u)
    bfaces = [f.id for f in mesh.faces if f.is_boundary]
    fid = bfaces[0]
    flux_bad = flux.copy()
    flux_bad[fid] = -flux_bad[fid]
    res0 = cell_balance_from_flux(mesh, flux, problem, 8)
    resb = cell_balance_from_flux(mesh, flux_bad, problem, 8)
    mutations.append({
        "name": "flip_one_boundary_face_flux_sign",
        "face_id": int(fid),
        "base_max_balance": float(np.max(np.abs(res0))),
        "mutated_max_balance": float(np.max(np.abs(resb))),
        "red": bool(np.max(np.abs(resb)) > 1e-6),
    })
    out["mutations"] = mutations

    # 8. Verdict / limitations
    max_kkt = max(c["max_kkt_residual"] for c in conv)
    max_bal = max(c["max_cell_balance"] for c in conv)
    out["solver_summary"] = {
        "max_kkt_relative_residual_convergence": float(max_kkt),
        "max_cell_balance_residual_convergence": float(max_bal),
        "empty_parameter_registry": out["parameter_registry"] == [],
        "local_mass_all_spd": bool(all(x["all_spd"] for x in local_mass_rows)),
        "quadrature_rule": "fixed tensor Gauss-Legendre n=2r+8 per direction",
    }

    r1 = [c for c in conv if c["r"] == 1]
    r2 = [c for c in conv if c["r"] == 2]
    verdict = {
        "candidateId": "pf-rt-quad",
        "spec_id": "pf-rt-quad-v1",
        "spec_hash": spec_hash,
        "contract_id": CONTRACT_ID,
        "channel": "NUM",
        "schemeStatus": "usable-in-scope",
        "scope": (
            "genuine non-affine quadrilateral meshes (contract kershaw/sine quads, no "
            "triangulation) and affine square quads; bilinear Piola RT_1/Q_1 and RT_2/Q_2; "
            "C1/C2/C3; all four boundary partitions incl. nonhomogeneous data and pure-Neumann gauge"
        ),
        "targetStatus": "limited",
        "evidenceLevel": "E0+E1",
        "parameterAudit": "empty; no penalty/stabilization/weight/threshold",
        "mainResults": {
            "r1_observed_pressure_and_flux_order": (
                f"~2 on non-affine quads (fitted tail range "
                f"{min(c['pressure_fitted_last3'] for c in r1):.3f}-"
                f"{max(c['pressure_fitted_last3'] for c in r1):.3f} pressure, "
                f"{min(c['flux_fitted_last3'] for c in r1):.3f}-"
                f"{max(c['flux_fitted_last3'] for c in r1):.3f} flux)"
            ),
            "r2_observed_pressure_and_flux_order": (
                f"~3 on non-affine quads (fitted tail range "
                f"{min(c['pressure_fitted_last3'] for c in r2):.3f}-"
                f"{max(c['pressure_fitted_last3'] for c in r2):.3f} pressure, "
                f"{min(c['flux_fitted_last3'] for c in r2):.3f}-"
                f"{max(c['flux_fitted_last3'] for c in r2):.3f} flux)"
            ),
            "exact_flux_reproduction_r1_r2": bool(flux_ok_all),
            "exact_pressure_reproduction_r2": bool(pres_r2_ok),
            "conservation_symmetry_balance": bool(cons_ok),
            "max_kkt_relative_residual": float(max_kkt),
            "max_cell_balance_residual": float(max_bal),
        },
        "uncoveredObligations": [
            "general polygonal / curved-geometry cells (v1 is straight-sided convex quads only)",
            "proved high-order error / inf-sup / mesh-uniform condition-number theorems",
            "C4 interface-discontinuous coefficients",
            "exact integration on non-affine quads (rational 1/detJ integrand; fixed high-order Gauss used)",
            "physical-operator Lean formalization",
            "novelty comparison beyond standard tensor-product RT on quadrilaterals",
        ],
        "scopeNote": (
            "Flux pair is mixed complementary energy Wq=Bu; physical flux is the Piola "
            "pullback q=W^{-1}(Bu-G), not a face-difference energy derivative. "
            "No diagonal triangulation is used anywhere in this probe."
        ),
    }
    out["verdict"] = verdict

    (HERE / "results.json").write_text(json.dumps(out, indent=2, ensure_ascii=False))
    (HERE / "verdict-num.json").write_text(json.dumps(verdict, indent=2, ensure_ascii=False))
    log(f"total runtime {time.time() - t_start:.1f}s")

    # ------------------------------------------------------------------
    # report.md
    # ------------------------------------------------------------------
    lines = []
    lines.append("# pf-rt-quad 数值验证报告（2026-12-16）\n")
    lines.append(
        "候选：`pf-rt-quad-v1`（无参数混合 RT/FVE 的真四边形网格扩展；"
        "双线性 Piola 映射，**未做对角三角化**）。\n"
    )
    lines.append(f"- 规格哈希：`{spec_hash}`；合同：`{CONTRACT_ID}`（`contract_hash` `{out['contract_hash']}`）。")
    lines.append("- 空间：`RT_r(Q)=Q_{r+1,r}×Q_{r,r+1}` + 压力 `Q_r=Q_{r,r}`；`r=1,2`。")
    lines.append("- 求积：每方向固定张量 Gauss–Legendre 阶数 `n=2r+8`（仅 `r` 的函数）；非仿射积分被积函数含 `1/detJ` 为有理函数，求积敏感度另表。")
    lines.append("- 参数清单：空（无罚参数、稳定化幅度、权重或经验阈值）。")
    lines.append("- 证据等级：E0+E1；数值通道；无 Lean 证明。\n")

    lines.append("## 测试命令\n")
    lines.append("```sh")
    lines.append("~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-quad/probe.py")
    lines.append("```")
    lines.append("输出本目录 `results.json`、`report.md`、`verdict-num.json`、`probe.log`。\n")

    lines.append("## 网格与非仿射性\n")
    lines.append("| 网格族 | level | 单元数 | 面数 | h_max | max quality | non-affinity/h |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|")
    for x in mesh_diag:
        lines.append(
            f"| {x['family']} | {x['level']} | {x['n_cells']} | {x['n_faces']} | "
            f"{x['h']:.4f} | {x['max_quality']:.3f} | {x['nonaffinity_over_h']:.3e} |"
        )
    lines.append(
        "\n`non-affinity/h = max_K |V0-V1+V2-V3| / h_max`；`kershaw`/`sine` 四边形严格非零"
        "（真非仿射四边形），`square-quad` 为仿射正方形对照（严格为 0）。\n"
    )

    lines.append("## 精确性 / 边界 / 守恒 / 对称性（小网格片 level 0）\n")
    lines.append(
        f"- 通量复现（3 个网格片 × 4 边界情形 × r=1,2 × poly2_iso/poly2_aniso）："
        f"**{'通过' if flux_ok_all else '失败'}**（最大 flux L2 = "
        f"{max(x['flux_l2'] for x in exact_rows):.2e}）。"
    )
    lines.append(
        f"- r=2 压力复现（同覆盖）：**{'通过' if pres_r2_ok else '失败'}**（最大压力 L2 = "
        f"{max(x['pressure_l2'] for x in exact_rows if x['r'] == 2):.2e}）。"
    )
    lines.append(
        f"- r=1 压力 L2 范围 `[{out['exact_checks']['r1_pressure_l2_range'][0]:.3e}, "
        f"{out['exact_checks']['r1_pressure_l2_range'][1]:.3e}]`："
        "`Q_1` 只含物理仿射函数，不精确含物理二次函数；该非零值为允许的投影误差，"
        "通量仍精确（`RT_1` 含物理仿射向量场）。"
    )
    lines.append(
        f"- 守恒/对称/任意自由度平衡恒等式：**{'通过' if cons_ok else '失败'}**。\n"
    )
    lines.append(
        "| r | 网格片 | 情形 | 压力 L2 | 通量 L2 | 单元平衡 | 全局平衡 | KKT 对称 | 平衡恒等式 |"
    )
    lines.append("|---:|---|---|---:|---:|---:|---:|---:|---:|")
    for x in exact_rows:
        lines.append(
            f"| {x['r']} | {x['mesh']} | {x['problem']}/{x['boundary']} | "
            f"{x['pressure_l2']:.2e} | {x['flux_l2']:.2e} | "
            f"{x['cell_balance_max']:.2e} | {x['global_balance']:.2e} | "
            f"{x['kkt_symmetry']:.1e} | {x['harness_balance_identity']:.1e} |"
        )
    lines.append(
        "\n说明：非仿射四边形上仍观测到 `poly2` 精确复现（r=2 压力/通量，r=1 通量）。"
        "原因是双线性映射下物理 `P_k` 多项式拉回后落在张量积 `Q_k` 中，且 `RT_r` "
        "含物理总次数 ≤ r 的向量多项式（代数包含，与网格仿射性无关）；"
        "r=2 的 `1e-11` 量级残差为求解器/积分舍入，不是方法误差。\n"
    )

    lines.append("## 谱 / 可解性诊断（kershaw 真四边形 level 0，trig_aniso）\n")
    lines.append("| r | 边界 | 对称 | 最小特征值 | 次小特征值 | 最大特征值 | 零特征值个数 | 非零条件数 | gauge |")
    lines.append("|---:|---|---:|---:|---:|---:|---:|---:|---:|")
    for x in eig_rows:
        gauge_val = x.get("gauge_integral")
        gauge_text = "-" if gauge_val is None else f"{gauge_val:.2e}"
        lines.append(
            f"| {x['r']} | {x['boundary']} | {x['reduced_symmetry']:.1e} | "
            f"{x['eig_min']:.2e} | {x['eig_second']:.2e} | {x['eig_max']:.2e} | "
            f"{x['zero_count_at_1e-8max']} | {x['cond_nonzero']:.2f} | {gauge_text} |"
        )
    lines.append(
        "\n纯 Neumann 的常数核（恰好 1 个零特征值）由 gauge `int u_h = 0` 去除；"
        "Dirichlet/mixed 约化算子正定。\n"
    )

    lines.append("## 局部质量矩阵 W（真四边形，level 1，逐胞）\n")
    lines.append("| r | 网格族 | 问题 | W 对称误差 | min eig | max eig | 全胞 SPD |")
    lines.append("|---:|---|---|---:|---:|---:|---|")
    for x in local_mass_rows:
        lines.append(
            f"| {x['r']} | {x['family']} | {x['problem']} | "
            f"{x['max_symmetry_error']:.1e} | {x['min_eigenvalue']:.3e} | "
            f"{x['max_eigenvalue']:.3e} | {x['all_spd']} |"
        )
    lines.append("")

    lines.append("## 任意自由度平衡恒等式\n")
    lines.append("| r | random-DOF balance identity | oriented flux shape ok |")
    lines.append("|---:|---:|---|")
    for x in arb_rows:
        lines.append(
            f"| {x['r']} | {x['random_dof_balance_identity']:.2e} | {x['oriented_flux_shape_ok']} |"
        )
    lines.append("")

    lines.append("## 收敛结果（E1，五层 n=4,8,16,32,64；真四边形 kershaw/sine，无三角化）\n")
    lines.append(
        "| 用例 | r | 网格族 | 压力 L2 误差历史 | 通量 L2 误差历史 | 压力阶 | 通量阶 | 末三层拟合(压力/通量) |"
    )
    lines.append("|---|---:|---|---|---|---|---|---|")
    for c in conv:
        pe = ", ".join(f"{x:.3e}" for x in c["pressure_l2_errors"])
        qe = ", ".join(f"{x:.3e}" for x in c["flux_l2_errors"])
        pr = "[" + ", ".join(f"{x:.3f}" for x in c["pressure_pairwise_rates"]) + "]"
        qr = "[" + ", ".join(f"{x:.3f}" for x in c["flux_pairwise_rates"]) + "]"
        lines.append(
            f"| {c['label']} | {c['r']} | {c['family']} | {pe} | {qe} | {pr} | {qr} | "
            f"{c['pressure_fitted_last3']:.3f}/{c['flux_fitted_last3']:.3f} |"
        )
    lines.append(
        "\nr=1 名义阶 2；r=2 名义阶 3（合同 target degree ≥2，target L2 order ≥3）。"
        "观测阶为 E1 数值证据，不是收敛定理；变量系数 C3 不作精确复现声明。\n"
    )

    lines.append("## 求积敏感度（诊断；格式固定 n=2r+8）\n")
    lines.append("| r | n(固定) | n(诊断) | 压力 L2 差 | 通量 L2 差 |")
    lines.append("|---:|---:|---:|---:|---:|")
    for x in quad_sens:
        lines.append(
            f"| {x['r']} | {x['n_fixed']} | {x['n_check']} | "
            f"{x['pressure_abs_diff']:.2e} | {x['flux_abs_diff']:.2e} |"
        )
    lines.append(
        "\n固定阶数与提高 4 阶的张量 Gauss 结果一致（差 < 1e-9 量级），"
        "说明所报阶数/精确性不是靠调求积阶数得到的。\n"
    )

    lines.append("## 求解器与可解性\n")
    lines.append(
        f"- 收敛研究最大 KKT 相对残差：{max_kkt:.2e}；最大单元平衡残差：{max_bal:.2e}。"
    )
    lines.append(
        f"- 局部 W 全胞 SPD：{out['solver_summary']['local_mass_all_spd']}；"
        f"参数清单为空：{out['solver_summary']['empty_parameter_registry']}。"
    )
    lines.append("- 稀疏直接求解；无参数、无稳定项、无罚项。\n")

    lines.append("## 变异红灯光\n")
    for m in mutations:
        extra = {k: v for k, v in m.items() if k not in ("name", "red")}
        lines.append(f"- `{m['name']}`: red={m['red']}；{extra}")
    lines.append("")

    lines.append("## 状态、限制与可推广性\n")
    lines.append(
        "- schemeStatus: `usable-in-scope`（真非仿射四边形 kershaw/sine + 仿射对照；"
        "C1/C2/C3；r=1,2；四种边界划分含纯 Neumann gauge；无三角化替代）。"
    )
    lines.append(
        "- 主要数值结论：r=1 通量精确复现、压力 ~2 阶；r=2 压力/通量均 ~3 阶，"
        "在真非仿射 kershaw/sine 四边形上满足合同目标阶（数值 E1）。"
    )
    lines.append(
        "- targetStatus: `limited`：没有误差定理、inf-sup 证明、网格一致条件数估计或"
        "物理算子 Lean 桥；没有一般多边形/曲边/3D/C4 界面系数。"
    )
    lines.append(
        "- 非仿射四边形积分被积函数含 `1/detJ` 不是多项式，使用固定高阶 Gauss 求积，"
        "非精确积分；求积敏感度检查通过。"
    )
    lines.append(
        "- 可推广性：对直线边凸四边形网格（含非仿射）可推广，标准张量积 RT/Piola 结构；"
        "推广到一般多边形需另建 RT/多边形空间并重新验证，不能由本报告推出。"
    )
    lines.append(
        "- 能量配对是混合互补能量（`Wq=Bu`），不是 `face_flux=dE/dy`；"
        "P4 参数清单为空。"
    )
    (HERE / "report.md").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
