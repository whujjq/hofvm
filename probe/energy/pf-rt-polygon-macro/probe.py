#!/usr/bin/env python3
"""Numerical verification probe for candidate pf-rt-polygon-macro.

Run:  ~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-polygon-macro/probe.py
Outputs: results.json, report.md, verdict-num.json, probe.log (in this directory).

Pre-registered targets from spec section 7 stay locked.  Observed red rows
(r=1 quadratic-pressure flux exactness, and flux convergence order r instead of
r+1) are recorded explicitly and are never retuned, weakened or removed.
"""

from __future__ import annotations

import gc
import hashlib
import inspect
import json
import sys
import time
import traceback
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.linalg import eigh, eigvalsh
from scipy.spatial import cKDTree

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "py"))

from fvm_research import CONTRACT_ID, make_problem, testkit  # noqa: E402
from fvm_research.adapters import PFRTTriAdapter, PFRTQuadAdapter  # noqa: E402
from fvm_research.adapters.pf_rt_polygon_macro import (  # noqa: E402
    PFRTPolygonMacroAdapter,
    quadrature_sensitivity_adapter,
)
from fvm_research.dual_meshes import centroid_dual_quad_mesh  # noqa: E402
from fvm_research.meshes import build_mesh  # noqa: E402
from fvm_research.polygon_meshes import (  # noqa: E402
    _voronoi_cell,
    hanging_polygon_mesh,
    mesh_quality,
    nonconvex_l_hanging_mesh,
    voronoi_mixed_mesh,
)
from fvm_research.problems import ProblemCase, boundary_condition  # noqa: E402

SPEC_FILE = HERE / "spec.md"
CANDIDATE_SPEC_FILE = ROOT / "research" / "energy" / "candidates" / "pf-rt-polygon-macro" / "spec.md"
SPEC_HASH_PREVIOUS = "84b2cbda74aa31dc29a3caf82cbe4b67b977547b3c342573ac5d10a23d253b2b"
BOUNDARIES = ("dirichlet", "neumann", "mixed_lr", "mixed_bl")
EXACT_TOL = 2e-8
E1_TOL = 0.25

_MESH_CACHE = {}
_MESH_QUALITY_CACHE = {}


# ---------------------------------------------------------------------------
# logging / serialization helpers
# ---------------------------------------------------------------------------
def log(msg):
    line = str(msg)
    print(line, flush=True)
    with (HERE / "probe.log").open("a") as handle:
        handle.write(line + "\n")


def _json_default(obj):
    if isinstance(obj, np.integer):
        return int(obj)
    if isinstance(obj, np.floating):
        return float(obj)
    if isinstance(obj, np.bool_):
        return bool(obj)
    if isinstance(obj, np.ndarray):
        return obj.tolist()
    raise TypeError(f"not JSON serializable: {type(obj)!r}")


def dump_results(out, partial=True):
    out["partial"] = bool(partial)
    out["updated_at_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    (HERE / "results.json").write_text(
        json.dumps(out, indent=2, ensure_ascii=False, default=_json_default) + "\n"
    )


def _capture(fn):
    """Run fn and return a JSON-safe success/exception record."""
    try:
        value = fn()
        return {"raised": False, "exception_type": None, "exception_message": None,
                "traceback_tail": None, "result": value}
    except Exception as exc:  # noqa: BLE001 - scope-control certificate
        return {
            "raised": True,
            "exception_type": type(exc).__name__,
            "exception_message": str(exc),
            "traceback_tail": traceback.format_exc().splitlines()[-4:],
            "result": None,
        }


def _record_error(out, section, exc, context=None):
    error = {
        "section": section,
        "context": context,
        "exception_type": type(exc).__name__,
        "exception_message": str(exc),
        "traceback_tail": traceback.format_exc().splitlines()[-6:],
    }
    out.setdefault("errors", []).append(error)
    log(f"ERROR in {section} ({context}): {type(exc).__name__}: {exc}")


# ---------------------------------------------------------------------------
# meshes / cached qualities
# ---------------------------------------------------------------------------
def get_mesh(family, level=0):
    key = (family, int(level))
    if key not in _MESH_CACHE:
        if family == "hanging":
            mesh = hanging_polygon_mesh(level, graded=False)
        elif family == "graded_hanging":
            mesh = hanging_polygon_mesh(level, graded=True)
        elif family == "voronoi_mixed":
            mesh = voronoi_mixed_mesh(level)
        elif family == "nonconvex_l_hanging":
            mesh = nonconvex_l_hanging_mesh()
        else:
            raise ValueError(f"unknown polygon family {family!r}")
        _MESH_CACHE[key] = mesh
    return _MESH_CACHE[key]


def get_quality(family, level=0):
    key = (family, int(level))
    if key not in _MESH_QUALITY_CACHE:
        _MESH_QUALITY_CACHE[key] = mesh_quality(get_mesh(family, level))
    return _MESH_QUALITY_CACHE[key]


# ---------------------------------------------------------------------------
# diagnostic poly1 problem (linear exact pressure => macro P1 is exact)
# ---------------------------------------------------------------------------
def _scalar_fn(expr):
    f = sp.lambdify((sp.Symbol("x", real=True), sp.Symbol("y", real=True)), expr, modules="numpy")

    def fn(x):
        x = np.asarray(x, dtype=float)
        return float(f(float(x[0]), float(x[1])))

    return fn


def _vector_fn(expr_vec):
    X, Y = sp.Symbol("x", real=True), sp.Symbol("y", real=True)
    f0 = sp.lambdify((X, Y), expr_vec[0], modules="numpy")
    f1 = sp.lambdify((X, Y), expr_vec[1], modules="numpy")

    def fn(x):
        x = np.asarray(x, dtype=float)
        return np.array([float(f0(float(x[0]), float(x[1]))), float(f1(float(x[0]), float(x[1])))])

    return fn


def _matrix_fn(expr_mat):
    X, Y = sp.Symbol("x", real=True), sp.Symbol("y", real=True)
    f = sp.lambdify((X, Y), expr_mat, modules="numpy")

    def fn(x):
        x = np.asarray(x, dtype=float)
        return np.asarray(f(float(x[0]), float(x[1])), dtype=float).reshape(2, 2)

    return fn


def make_poly1_diagnostic_problem(kind="iso"):
    """Diagnostic-only manufactured problem with linear exact u (u in P1)."""
    X, Y = sp.symbols("x y", real=True)
    u = sp.Rational(3, 10) + sp.Rational(11, 10) * X - sp.Rational(7, 10) * Y
    if kind == "iso":
        lam = 2 * sp.eye(2)
    elif kind == "aniso":
        lam = sp.Matrix(
            [[sp.Rational(5, 2), sp.Rational(7, 10)], [sp.Rational(7, 10), sp.Integer(1)]]
        )
    else:
        raise ValueError(kind)
    grad = sp.Matrix([sp.diff(u, X), sp.diff(u, Y)])
    q = -lam * grad
    f = sp.simplify(sp.diff(q[0], X) + sp.diff(q[1], Y))
    return ProblemCase(
        name=f"diag_poly1_{kind}",
        tensor_class="C1" if kind == "iso" else "C2",
        degree=1,
        u=_scalar_fn(u),
        grad_u=_vector_fn(grad),
        flux=_vector_fn(q),
        source=_scalar_fn(f),
        tensor=_matrix_fn(lam),
        boundary=boundary_condition("dirichlet"),
        sympy_u=u,
        sympy_lambda=lam,
    )


# ---------------------------------------------------------------------------
# generic measurement helpers
# ---------------------------------------------------------------------------
def _rate_list(hs, errs):
    return [float(x) for x in testkit.pairwise_rates(hs, errs)]


def _fitted_last3(hs, errs):
    return float(testkit.fitted_order(hs, errs, fit_points=3))


def _symmetry_measure(matrix):
    """Sparse-safe max |A - A^T| (testkit.check_symmetry densifies)."""
    if hasattr(matrix, "tocoo"):
        diff = (matrix - matrix.transpose()).tocoo()
        return float(np.max(np.abs(diff.data))) if diff.nnz else 0.0
    array = np.asarray(matrix, dtype=float)
    return float(np.max(np.abs(array - array.T))) if array.size else 0.0


def _measure_case(adapter, mesh, problem, family, level):
    """Assemble, solve, and measure one case with matching contexts."""
    t0 = time.time()
    system = adapter.assemble(mesh, problem, problem.boundary)
    u = adapter.solve(system)
    ctx = adapter._last_ctx
    sol = ctx["sol"]
    kkt = float(
        np.linalg.norm(system.matrix @ sol - system.rhs, ord=np.inf)
        / max(1.0, float(np.linalg.norm(system.rhs, ord=np.inf)))
    )
    pressure_l2 = adapter.pressure_l2_error(mesh, u, problem, problem.boundary)
    pressure_h1, pressure_h1_seminorm = adapter.pressure_h1_errors(
        mesh, u, problem, problem.boundary
    )
    flux_l2 = adapter.flux_l2_error(mesh, u, problem, problem.boundary)
    cell_res, global_bal = adapter.conservation_residual(mesh, u, problem, problem.boundary)
    symmetry = _symmetry_measure(system.matrix)
    quality = get_quality(family, level)
    assembled_source = adapter._assembled_cell_sources(ctx)
    flux = adapter._flux_for_ctx(ctx, u)
    assembled_balance = np.array(
        [
            sum(sign * flux[fid] for fid, sign in cf) - assembled_source[cid]
            for cid, cf in enumerate(mesh.cell_faces)
        ]
    )
    harness_assembled = float(np.max(np.abs(cell_res - assembled_balance)))
    # Evaluate the harness convention with the matching flux context.  Calling
    # testkit.check_balance_identity directly would call oriented_face_fluxes
    # without a context, which is intentionally rejected when several cached
    # boundary partitions share the same solved pressure vector.
    expected_polygon8 = testkit.cell_balance_from_flux(mesh, flux, problem, min_degree=8)
    harness_testkit = float(np.max(np.abs(cell_res - expected_polygon8)))
    polygon_source8 = testkit.cell_source_integrals(mesh, problem, min_degree=8)
    source_gap8 = float(np.max(np.abs(assembled_source - polygon_source8)))
    return {
        "mesh": family,
        "family": family,
        "r": int(adapter.r),
        "level": int(level),
        "n_cells": int(mesh.n_cells),
        "n_faces": int(mesh.n_faces),
        "n_auxiliary_cells": int(ctx["aux"]["mesh"].n_cells),
        "n_auxiliary_faces": int(ctx["aux"]["mesh"].n_faces),
        "degree": int(adapter.r),
        "problem": problem.name,
        "boundary": problem.boundary.name,
        "h": float(mesh.h_max),
        "mesh_min_area": float(quality["min_area"]),
        "mesh_max_diameter2_over_area": float(quality["max_diameter2_over_area"]),
        "mesh_max_edge_length_ratio": float(quality["max_edge_length_ratio"]),
        "n_free_flux": int(ctx["nfree"]),
        "n_pressure": int(ctx["nu"]),
        "nnz": int(system.matrix.nnz),
        "solve_time_s": float(time.time() - t0),
        "constraint": system.constraint,
        "kkt_residual": kkt,
        "pressure_l2": float(pressure_l2),
        "pressure_h1": float(pressure_h1),
        "pressure_h1_seminorm": float(pressure_h1_seminorm),
        "flux_l2": float(flux_l2),
        "cell_balance_max": float(cell_res),
        "global_balance": float(global_bal),
        "harness_balance_identity": harness_assembled,
        "harness_identity_assembled_load": harness_assembled,
        "harness_identity_testkit_default8": float(harness_testkit),
        "source_gap_default8": source_gap8,
        "kkt_symmetry": float(symmetry),
        "u": u,
    }


def _pressure_solution_diff_l2(adapter, mesh, u1, u2, min_degree):
    ctx = adapter._ctx_for(mesh)
    total = 0.0
    for fine_cid, _, _, points, weights in adapter._fine_quadrature(ctx, min_degree):
        macro_cid = int(ctx["aux"]["fine_to_macro"][fine_cid])
        chi = adapter._macro_chi(ctx, macro_cid, points)
        sl = slice(macro_cid * ctx["nq"], (macro_cid + 1) * ctx["nq"])
        diff = chi @ (u1[sl] - u2[sl])
        total += float(np.sum(weights * diff * diff))
    return float(np.sqrt(total))


def _flux_solution_diff_l2(adapter, ctx, c1, c2, min_degree):
    total = 0.0
    for fine_cid, cell, ref_points, _, weights in adapter._fine_quadrature(ctx, min_degree):
        q1 = adapter._fine_flux_values(ctx, fine_cid, cell, ref_points, c1)
        q2 = adapter._fine_flux_values(ctx, fine_cid, cell, ref_points, c2)
        total += float(np.sum(weights * np.sum((q1 - q2) ** 2, axis=1)))
    return float(np.sqrt(total))


def _auxiliary_cancellation(adapter, mesh, dofs, problem, boundary):
    """Check auxiliary-face cancellation and macro/fine balance equivalence."""
    ctx = adapter._ctx_for(mesh, problem, boundary)
    r = adapter.r
    c = adapter._flux_from_pressure(ctx, dofs)
    aux = ctx["aux"]
    fine = aux["mesh"]
    fine_flux = np.array([c[fid * (r + 1)] for fid in range(fine.n_faces)])
    tri_balance = np.zeros(fine.n_cells)
    for cid, cell_faces in enumerate(fine.cell_faces):
        tri_balance[cid] = sum(sign * fine_flux[fid] for fid, sign in cell_faces)
    macro_from_fine = np.zeros(mesh.n_cells)
    for fine_cid, value in enumerate(tri_balance):
        macro_from_fine[int(aux["fine_to_macro"][fine_cid])] += value
    original_flux = adapter._flux_for_ctx(ctx, dofs)
    macro_from_original = np.array(
        [sum(sign * original_flux[fid] for fid, sign in cf) for cf in mesh.cell_faces]
    )
    contribution = np.zeros(fine.n_faces)
    for cid, cell_faces in enumerate(fine.cell_faces):
        for fid, sign in cell_faces:
            contribution[fid] += sign * fine_flux[fid]
    internal_mask = aux["fine_to_macro_face"] < 0
    return {
        "max_macro_balance_difference": float(np.max(np.abs(macro_from_fine - macro_from_original))),
        "auxiliary_internal_face_imbalance_max": float(
            np.max(np.abs(contribution[internal_mask])) if np.any(internal_mask) else 0.0
        ),
        "n_auxiliary_internal_faces": int(np.sum(internal_mask)),
    }


# ---------------------------------------------------------------------------
# Section 0: spec / parameter audit
# ---------------------------------------------------------------------------
def section_parameters(out):
    def read_bytes(path):
        return path.read_bytes()

    probe_hash = hashlib.sha256(read_bytes(SPEC_FILE)).hexdigest()
    candidate_hash = hashlib.sha256(read_bytes(CANDIDATE_SPEC_FILE)).hexdigest()
    mirrors_identical = read_bytes(SPEC_FILE) == read_bytes(CANDIDATE_SPEC_FILE)
    out["spec"] = {
        "spec_id": "pf-rt-polygon-macro-v1",
        "probe_spec_hash": probe_hash,
        "candidate_spec_hash": candidate_hash,
        "mirrors_identical": bool(mirrors_identical),
        "previous_spec_hash": SPEC_HASH_PREVIOUS,
        "change_note": (
            "spec updated before the probe run only for (i) the fixed Voronoi "
            "generator canonical identity key (12-decimal vertex lookup), "
            "(ii) the residual source-integral convention (assembled macro load), "
            "and (iii) the explicit diagnostic-only status of the +4 auxiliary rule; "
            "all pre-registered numerical targets are unchanged."
        ),
    }
    if not mirrors_identical:
        raise RuntimeError("candidate and probe spec mirrors differ")

    signature = inspect.signature(PFRTPolygonMacroAdapter.__init__)
    parameters = [p.name for p in signature.parameters.values() if p.name != "self"]
    rejected = _capture(lambda: PFRTPolygonMacroAdapter(degree=1, quadrature_extra=4))
    default_adapter = PFRTPolygonMacroAdapter(degree=1)
    default_map = default_adapter.assemble(
        get_mesh("nonconvex_l_hanging"), make_problem("poly2_iso", "dirichlet"),
        make_problem("poly2_iso", "dirichlet").boundary,
    ).dof_map
    diagnostic_adapter = quadrature_sensitivity_adapter(1)
    diagnostic_map = diagnostic_adapter.assemble(
        get_mesh("nonconvex_l_hanging"), make_problem("poly2_iso", "dirichlet"),
        make_problem("poly2_iso", "dirichlet").boundary,
    ).dof_map
    out["parameter_audit"] = {
        "scheme_constructor_signature": str(signature),
        "scheme_constructor_parameters": parameters,
        "quadrature_extra_is_public_parameter": bool("quadrature_extra" in parameters),
        "quadrature_extra_call_rejected": bool(rejected["raised"]),
        "quadrature_extra_rejection_message": rejected["exception_message"],
        "parameter_registry": [],
        "default_rule_degree_r1": int(default_adapter.fine._rule_degree()),
        "default_rule_degree_r2": int(PFRTPolygonMacroAdapter(degree=2).fine._rule_degree()),
        "diagnostic_helper": "quadrature_sensitivity_adapter(degree)",
        "diagnostic_rule_degree_r1": int(diagnostic_adapter.fine._rule_degree()),
        "diagnostic_rule_degree_r2": int(quadrature_sensitivity_adapter(2).fine._rule_degree()),
        "default_dof_map_rule": default_map.get("auxiliary_triangle_rule_degree"),
        "default_dof_map_diagnostic_path": default_map.get("quadrature_diagnostic_path"),
        "diagnostic_dof_map_rule": diagnostic_map.get("auxiliary_triangle_rule_degree"),
        "diagnostic_dof_map_diagnostic_path": diagnostic_map.get("quadrature_diagnostic_path"),
        "locked_rules": {
            "auxiliary_triangle_rule_degree": "max(10, 2*r+6)",
            "boundary_edge_points": "max(12, 2*r+4)",
            "error_integration_degree": "2*r+8",
            "pressure_basis": "centered/scaled total-degree P_r monomials; center=vertex mean; scale=max vertex pairwise distance",
            "ear_clipping": "deterministic first admissible CCW ear; exact orientation tests; no Steiner point or tolerance",
            "residual_source": "constant-pressure row of f_macro = T^T f_fine (assembled auxiliary rule)",
            "gauge": "int_Omega u_h = 0 via one Lagrange multiplier for pure Neumann",
        },
        "note": (
            "no penalty/stabilization/weights/thresholds; quadrature_extra is not a "
            "scheme constructor parameter; the +4 rule exists only in the explicitly "
            "labelled diagnostic helper and cannot alter the default path"
        ),
    }
    out["parameter_registry"] = []
    log(f"spec_hash = {probe_hash} (previous {SPEC_HASH_PREVIOUS})")
    log(f"constructor parameters = {parameters}; quadrature_extra rejected={rejected['raised']}")
    log(
        f"locked auxiliary rule r1={out['parameter_audit']['default_rule_degree_r1']} "
        f"r2={out['parameter_audit']['default_rule_degree_r2']}; "
        f"diagnostic +4 r1={out['parameter_audit']['diagnostic_rule_degree_r1']} "
        f"r2={out['parameter_audit']['diagnostic_rule_degree_r2']}"
    )


# ---------------------------------------------------------------------------
# Section 1: scope controls
# ---------------------------------------------------------------------------
def section_scope_controls(out):
    scope_meshes = [
        ("nonconvex_l_hanging", get_mesh("nonconvex_l_hanging")),
        ("hanging_level0", get_mesh("hanging", 0)),
        ("voronoi_mixed_level0", get_mesh("voronoi_mixed", 0)),
    ]
    rows = []
    for mesh_name, mesh in scope_meshes:
        problem = make_problem("poly2_iso", "dirichlet")
        old_tools = []
        for adapter_cls in (PFRTTriAdapter, PFRTQuadAdapter):
            adapter = adapter_cls(degree=1)
            rec = _capture(lambda ad=adapter: ad.assemble(mesh, problem, problem.boundary))
            old_tools.append(
                {
                    "tool": adapter_cls.__name__,
                    "rejected": bool(rec["raised"]),
                    "exception_type": rec["exception_type"],
                    "exception_message": rec["exception_message"],
                    "traceback_tail": rec["traceback_tail"],
                }
            )
        rec = _capture(lambda: centroid_dual_quad_mesh(mesh))
        old_tools.append(
            {
                "tool": "centroid_dual_quad_mesh",
                "rejected": bool(rec["raised"]),
                "exception_type": rec["exception_type"],
                "exception_message": rec["exception_message"],
                "traceback_tail": rec["traceback_tail"],
            }
        )
        macro_rows = []
        for r in (1, 2):
            adapter = PFRTPolygonMacroAdapter(degree=r)
            try:
                system = adapter.assemble(mesh, problem, problem.boundary)
                u = adapter.solve(system)
                macro_rows.append(
                    {
                        "degree": r,
                        "handled": True,
                        "n_cells": int(mesh.n_cells),
                        "n_pressure": int(system.dof_map["n_pressure_dofs"]),
                        "n_auxiliary_cells": int(system.dof_map["n_auxiliary_cells"]),
                        "flux_l2": adapter.flux_l2_error(mesh, u, problem, problem.boundary),
                        "pressure_l2": adapter.pressure_l2_error(mesh, u, problem, problem.boundary),
                    }
                )
            except Exception as exc:  # noqa: BLE001
                macro_rows.append(
                    {
                        "degree": r,
                        "handled": False,
                        "exception_type": type(exc).__name__,
                        "exception_message": str(exc),
                    }
                )
            del adapter
            gc.collect()
        rows.append(
            {
                "mesh": mesh_name,
                "family": mesh.family,
                "level": int(mesh.level),
                "n_cells": int(mesh.n_cells),
                "cell_arities": sorted({len(cell) for cell in mesh.cells}),
                "old_tools": old_tools,
                "macro_adapter": macro_rows,
            }
        )
    out["scope_controls"] = rows
    for row in rows:
        for tool in row["old_tools"]:
            log(
                f"scope {row['mesh']} {tool['tool']}: rejected={tool['rejected']} "
                f"{tool['exception_type']}: {tool['exception_message']}"
            )
        for item in row["macro_adapter"]:
            log(
                f"scope {row['mesh']} macro r={item['degree']}: handled={item['handled']} "
                f"n_pressure={item.get('n_pressure')}"
            )


# ---------------------------------------------------------------------------
# Section 2: mesh quality / auxiliary topology / Voronoi canonicalization
# ---------------------------------------------------------------------------
def section_mesh_topology(out):
    families = [
        ("hanging", range(5)),
        ("graded_hanging", range(4)),
        ("voronoi_mixed", range(4)),
        ("nonconvex_l_hanging", [0]),
    ]
    quality_rows = []
    topology_rows = []
    for family, levels in families:
        for level in levels:
            mesh = get_mesh(family, level)
            quality = get_quality(family, level)
            quality_rows.append(
                {
                    "family": family,
                    "level": int(level),
                    "n": int(2 ** (level + 1)) if family in ("hanging", "graded_hanging") else None,
                    "quality": quality,
                }
            )
            for r in (1, 2):
                adapter = PFRTPolygonMacroAdapter(degree=r)
                aux = adapter.auxiliary(mesh)
                topology_rows.append(
                    {
                        "family": family,
                        "level": int(level),
                        "degree": r,
                        "audit": aux["audit"],
                        "auxiliary_quality": aux["quality"],
                    }
                )
                del adapter, aux
                gc.collect()
            log(
                f"mesh {family} lv={level}: n_cells={mesh.n_cells} n_faces={mesh.n_faces} "
                f"collinear={quality['n_collinear_vertices']} hanging={quality['n_true_hanging_nodes']} "
                f"min_area={quality['min_area']:.3e} max_d2a={quality['max_diameter2_over_area']:.2f} "
                f"max_edge_ratio={quality['max_edge_length_ratio']:.1f}"
            )
    out["mesh_quality"] = quality_rows
    out["topology"] = topology_rows
    audits = [row["audit"] for row in topology_rows]
    n_audits = len(audits)
    out["topology_summary"] = {
        "n_audits": n_audits,
        "all_checks_pass": bool(all(a["all_checks_pass"] for a in audits)),
        "all_macro_areas_positive": bool(all(a["macro_areas_positive"] for a in audits)),
        "all_fine_detJ_positive": bool(all(a["fine_detJ_positive"] for a in audits)),
        "max_area_mismatch": float(max(a["area_mismatch"] for a in audits)),
        "max_boundary_face_map_mismatch": int(max(a["boundary_face_map_mismatch"] for a in audits)),
        "max_original_face_incidence_mismatch": int(
            max(a["original_face_incidence_mismatch"] for a in audits)
        ),
        "max_nonmanifold_auxiliary_faces": int(
            max(a["nonmanifold_auxiliary_faces"] for a in audits)
        ),
        "max_ownership_mismatch": int(max(a["ownership_mismatch"] for a in audits)),
    }
    log(
        f"topology audits: {n_audits} total, all_pass={out['topology_summary']['all_checks_pass']}, "
        f"max_area_mismatch={out['topology_summary']['max_area_mismatch']:.2e}"
    )


def _voronoi_sites(level):
    n = 3 * 2 ** level
    rng = np.random.default_rng(1729)
    jitter = rng.uniform(-0.18, 0.18, size=(n, n, 2)) / n
    return np.array(
        [
            ((i + 0.5) / n + jitter[j, i, 0], (j + 0.5) / n + jitter[j, i, 1])
            for j in range(n)
            for i in range(n)
        ]
    )


def _build_from_polygons(polygons, decimals):
    vertices = []
    lookup = {}
    cells = []

    def vid(point):
        key = tuple(np.round(np.asarray(point, dtype=float), decimals=decimals))
        if key not in lookup:
            lookup[key] = len(vertices)
            vertices.append(np.asarray(point, dtype=float))
        return lookup[key]

    for poly in polygons:
        cells.append(tuple(vid(point) for point in poly))
    return np.asarray(vertices), tuple(cells)


def section_voronoi_identity(out):
    rows = []
    for level in range(4):
        sites = _voronoi_sites(level)
        polygons = [_voronoi_cell(site, sites) for site in sites]
        v_old, c_old = _build_from_polygons(polygons, 13)
        v_new, c_new = _build_from_polygons(polygons, 12)
        old_build = _capture(lambda: build_mesh("voronoi_mixed", level, 1729, v_old, c_old))
        new_build = _capture(lambda: build_mesh("voronoi_mixed", level, 1729, v_new, c_new))
        identical_012 = bool(
            v_old.shape == v_new.shape and np.array_equal(v_old, v_new) and c_old == c_new
        )
        points = np.vstack(polygons)
        pairs = cKDTree(points).query_pairs(1e-4)
        dists = np.array([np.linalg.norm(points[a] - points[b]) for a, b in pairs]) if pairs else np.array([])
        nonzero = dists[dists > 1e-12]
        row = {
            "level": level,
            "n_sites": int(len(sites)),
            "n_points_raw": int(len(points)),
            "n_vertices_13_decimals": int(len(v_old)),
            "n_vertices_12_decimals": int(len(v_new)),
            "n_cells": int(len(c_new)),
            "old_13_decimals_build_ok": bool(not old_build["raised"]),
            "old_13_decimals_error": old_build["exception_message"],
            "new_12_decimals_build_ok": bool(not new_build["raised"]),
            "new_12_decimals_error": new_build["exception_message"],
            "vertices_cells_bit_identical": bool(identical_012),
            "near_zero_vertex_pairs": int(np.sum(dists <= 1e-12)),
            "min_nonzero_vertex_distance": float(nonzero.min()) if len(nonzero) else None,
        }
        rows.append(row)
        log(
            f"voronoi identity lv={level}: verts13={row['n_vertices_13_decimals']} "
            f"verts12={row['n_vertices_12_decimals']} old_ok={row['old_13_decimals_build_ok']} "
            f"new_ok={row['new_12_decimals_build_ok']} bit_identical={row['vertices_cells_bit_identical']} "
            f"min_nonzero={row['min_nonzero_vertex_distance']}"
        )
    out["voronoi_identity_key_audit"] = rows


# ---------------------------------------------------------------------------
# Section 3: exactness (poly2 pre-registered + poly1 diagnostic)
# ---------------------------------------------------------------------------
def section_exactness(out):
    families = [
        ("nonconvex_l_hanging", 0),
        ("hanging", 0),
        ("voronoi_mixed", 0),
    ]
    rows = []
    diag_rows = []
    for family, level in families:
        mesh = get_mesh(family, level)
        for r in (1, 2):
            adapter = PFRTPolygonMacroAdapter(degree=r)
            for problem_name in ("poly2_iso", "poly2_aniso"):
                for boundary in BOUNDARIES:
                    problem = make_problem(problem_name, boundary)
                    rec = _measure_case(adapter, mesh, problem, family, level)
                    pressure = rec.pop("pressure_l2")
                    flux = rec.pop("flux_l2")
                    row = dict(rec)
                    row.update(
                        {
                            "pressure_l2": float(pressure),
                            "flux_l2": float(flux),
                            "flux_exact_pass": bool(flux < EXACT_TOL),
                            "pressure_exact_pass": (bool(pressure < EXACT_TOL) if r == 2 else None),
                            "pressure_projection_expected_nonzero": bool(r == 1),
                            "macro_balance_pass": bool(
                                row["cell_balance_max"] < EXACT_TOL
                                and abs(row["global_balance"]) < EXACT_TOL
                            ),
                            "kkt_residual_pass": bool(row["kkt_residual"] < EXACT_TOL),
                            "symmetry_pass": bool(row["kkt_symmetry"] == 0.0),
                        }
                    )
                    reasons = []
                    if not row["flux_exact_pass"]:
                        reasons.append("flux_exactness_red")
                    if r == 2 and not row["pressure_exact_pass"]:
                        reasons.append("r2_pressure_exactness_red")
                    if not row["macro_balance_pass"]:
                        reasons.append("macro_balance_red")
                    if not row["kkt_residual_pass"]:
                        reasons.append("kkt_residual_red")
                    row["red"] = bool(reasons)
                    row["red_reasons"] = reasons
                    rows.append(row)
            for kind in ("iso", "aniso"):
                base_problem = make_poly1_diagnostic_problem(kind)
                for boundary in BOUNDARIES:
                    problem = base_problem.with_boundary(boundary)
                    rec = _measure_case(adapter, mesh, problem, family, level)
                    pressure = rec.pop("pressure_l2")
                    flux = rec.pop("flux_l2")
                    row = dict(rec)
                    row.update(
                        {
                            "pressure_l2": float(pressure),
                            "flux_l2": float(flux),
                            "flux_exact_pass": bool(flux < EXACT_TOL),
                            "pressure_exact_pass": bool(pressure < EXACT_TOL),
                            "macro_balance_pass": bool(
                                row["cell_balance_max"] < EXACT_TOL
                                and abs(row["global_balance"]) < EXACT_TOL
                            ),
                            "kkt_residual_pass": bool(row["kkt_residual"] < EXACT_TOL),
                            "symmetry_pass": bool(row["kkt_symmetry"] == 0.0),
                            "diagnostic": True,
                            "diagnostic_note": (
                                "poly1 diagnostic (linear exact u): separates implementation "
                                "correctness from the pre-registered quadratic-pressure test; "
                                "not a replacement target"
                            ),
                        }
                    )
                    row["red"] = bool(not (row["flux_exact_pass"] and row["pressure_exact_pass"]))
                    row["red_reasons"] = [] if not row["red"] else ["poly1_diagnostic_red"]
                    diag_rows.append(row)
            del adapter
            gc.collect()
        dump_results(out, partial=True)
    out["exact_tests"] = rows
    out["exact_diagnostic_poly1"] = diag_rows
    r2_rows = [row for row in rows if row["r"] == 2]
    r1_rows = [row for row in rows if row["r"] == 1]
    out["exact_checks"] = {
        "total_rows": len(rows),
        "red_rows": int(sum(1 for row in rows if row["red"])),
        "r1_rows": len(r1_rows),
        "r2_rows": len(r2_rows),
        "r2_flux_exact_all": bool(all(row["flux_exact_pass"] for row in r2_rows)),
        "r2_pressure_exact_all": bool(all(row["pressure_exact_pass"] for row in r2_rows)),
        "r2_macro_balance_all": bool(all(row["macro_balance_pass"] for row in r2_rows)),
        "r2_kkt_residual_all": bool(all(row["kkt_residual_pass"] for row in r2_rows)),
        "r2_symmetry_all": bool(all(row["symmetry_pass"] for row in r2_rows)),
        "r1_flux_exact_all": bool(all(row["flux_exact_pass"] for row in r1_rows)),
        "r1_flux_red_rows": int(sum(1 for row in r1_rows if not row["flux_exact_pass"])),
        "r1_pressure_projection_nonzero_all": bool(
            all(row["pressure_l2"] > 1e-7 for row in r1_rows)
        ),
        "r1_macro_balance_all": bool(all(row["macro_balance_pass"] for row in r1_rows)),
        "r1_kkt_residual_all": bool(all(row["kkt_residual_pass"] for row in r1_rows)),
        "diagnostic_poly1_total_rows": len(diag_rows),
        "diagnostic_poly1_all_pass": bool(all(not row["red"] for row in diag_rows)),
        "diagnostic_poly1_max_pressure_l2": float(max(row["pressure_l2"] for row in diag_rows)),
        "diagnostic_poly1_max_flux_l2": float(max(row["flux_l2"] for row in diag_rows)),
    }
    log(
        f"exactness: rows={len(rows)} red={out['exact_checks']['red_rows']} "
        f"r2_flux_all={out['exact_checks']['r2_flux_exact_all']} "
        f"r2_pressure_all={out['exact_checks']['r2_pressure_exact_all']} "
        f"r1_flux_exact_all={out['exact_checks']['r1_flux_exact_all']} "
        f"poly1_diag_all={out['exact_checks']['diagnostic_poly1_all_pass']} "
        f"(max P={out['exact_checks']['diagnostic_poly1_max_pressure_l2']:.2e}, "
        f"Q={out['exact_checks']['diagnostic_poly1_max_flux_l2']:.2e})"
    )


# ---------------------------------------------------------------------------
# Section 4: conservation
# ---------------------------------------------------------------------------
def section_conservation(out):
    conservation_rows = []
    quad_rows = []
    mutations = []
    for family, level in (("nonconvex_l_hanging", 0), ("hanging", 0)):
        mesh = get_mesh(family, level)
        for r in (1, 2):
            adapter = PFRTPolygonMacroAdapter(degree=r)
            for boundary in BOUNDARIES:
                problem = make_problem("poly2_aniso", boundary)
                rec = _measure_case(adapter, mesh, problem, family, level)
                u = rec.pop("u")
                incidence = adapter.constant_mode_incidence(mesh)
                rng = np.random.default_rng(700 + 10 * r + BOUNDARIES.index(boundary))
                random_u = rng.normal(size=u.shape)
                res_v = adapter.cell_residuals(mesh, random_u, problem, problem.boundary)
                flux_v = adapter.oriented_face_fluxes(mesh, random_u, problem, problem.boundary)
                expected_v = testkit.cell_balance_from_flux(mesh, flux_v, problem, min_degree=8)
                ctx = adapter._last_ctx
                assembled_source = adapter._assembled_cell_sources(ctx)
                assembled_balance_v = np.array(
                    [
                        sum(sign * flux_v[fid] for fid, sign in cf) - assembled_source[cid]
                        for cid, cf in enumerate(mesh.cell_faces)
                    ]
                )
                arb_harness_assembled = float(np.max(np.abs(res_v - assembled_balance_v)))
                arb_harness_testkit = float(np.max(np.abs(res_v - expected_v)))
                arb_global = abs(
                    float(np.sum(res_v))
                    - testkit.global_conservation_defect(mesh, flux_v, problem, min_degree=8)
                )
                cancellation_solution = _auxiliary_cancellation(
                    adapter, mesh, u, problem, problem.boundary
                )
                cancellation_random = _auxiliary_cancellation(
                    adapter, mesh, random_u, problem, problem.boundary
                )
                row = dict(rec)
                row.update(
                    {
                        "solution_cell_balance_max": row["cell_balance_max"],
                        "solution_global_balance": row["global_balance"],
                        "solution_harness_identity": row["harness_balance_identity"],
                        "solution_harness_identity_testkit_default8": row[
                            "harness_identity_testkit_default8"
                        ],
                        "arbitrary_state_harness_identity": arb_harness_assembled,
                        "arbitrary_state_harness_identity_testkit_default8": arb_harness_testkit,
                        "arbitrary_state_global_identity": float(arb_global),
                        "auxiliary_cancellation_solution": cancellation_solution,
                        "auxiliary_cancellation_arbitrary": cancellation_random,
                        "constant_mode_incidence": incidence,
                        "solution_macro_balance_pass": bool(
                            row["cell_balance_max"] < EXACT_TOL
                            and abs(row["global_balance"]) < EXACT_TOL
                        ),
                        "arbitrary_identity_pass": bool(
                            arb_harness_assembled < EXACT_TOL and arb_global < EXACT_TOL
                        ),
                        "auxiliary_cancellation_pass": bool(
                            cancellation_solution["max_macro_balance_difference"] < 1e-10
                            and cancellation_solution["auxiliary_internal_face_imbalance_max"] < 1e-12
                            and cancellation_random["max_macro_balance_difference"] < 1e-10
                            and cancellation_random["auxiliary_internal_face_imbalance_max"] < 1e-12
                        ),
                        "incidence_pass": bool(
                            incidence["auxiliary_max"] < 2e-13
                            and incidence["original_max"] < 2e-13
                            and incidence["nonvacuous"]
                        ),
                    }
                )
                conservation_rows.append(row)
                log(
                    f"cons {family} r={r} {boundary}: cellbal={row['cell_balance_max']:.2e} "
                    f"global={row['global_balance']:.2e} harness={row['harness_balance_identity']:.2e} "
                    f"arb_harness={arb_harness_assembled:.2e} auxcancel={cancellation_solution['max_macro_balance_difference']:.2e} "
                    f"incidence={incidence['nonvacuous']}"
                )
            for problem_name in ("trig_aniso", "smooth_var"):
                problem = make_problem(problem_name, "dirichlet")
                rec = _measure_case(adapter, mesh, problem, family, level)
                u = rec.pop("u")
                ctx = adapter._last_ctx
                assembled = adapter._assembled_cell_sources(ctx)
                poly8 = testkit.cell_source_integrals(mesh, problem, min_degree=8)
                poly_high = testkit.cell_source_integrals(mesh, problem, min_degree=2 * r + 10)
                quad_rows.append(
                    {
                        "family": family,
                        "level": level,
                        "r": r,
                        "problem": problem_name,
                        "cell_balance_assembled_load_max": rec["cell_balance_max"],
                        "global_balance_assembled_load": rec["global_balance"],
                        "harness_testkit_default8": rec["harness_identity_testkit_default8"],
                        "source_gap_assembled_vs_polygon8": float(
                            np.max(np.abs(assembled - poly8))
                        ),
                        "source_gap_assembled_vs_polygon_high": float(
                            np.max(np.abs(assembled - poly_high))
                        ),
                        "note": (
                            "cell_balance_max uses the assembled macro load (constant row of "
                            "f_macro=T^T f_fine); testkit.check_balance_identity uses polygon "
                            "quadrature min_degree=8, so its gap is a quadrature-convention "
                            "difference, not a conservation defect (zero for poly2)"
                        ),
                    }
                )
            del adapter
            gc.collect()
    # Red mutation: flip one original boundary flux sign.
    mesh = get_mesh("nonconvex_l_hanging")
    adapter = PFRTPolygonMacroAdapter(degree=2)
    problem = make_problem("poly2_aniso", "dirichlet")
    system = adapter.assemble(mesh, problem, problem.boundary)
    u = adapter.solve(system)
    flux = adapter.oriented_face_fluxes(mesh, u, problem, problem.boundary)
    boundary_faces = [face for face in mesh.faces if face.is_boundary]
    fid = boundary_faces[0].id
    flux_bad = flux.copy()
    flux_bad[fid] = -flux_bad[fid]
    res_base = testkit.cell_balance_from_flux(mesh, flux, problem, min_degree=8)
    res_bad = testkit.cell_balance_from_flux(mesh, flux_bad, problem, min_degree=8)
    mutations.append(
        {
            "name": "flip_one_boundary_face_flux_sign",
            "face_id": int(fid),
            "owner_cell": int(boundary_faces[0].boundary_cell),
            "boundary_tag": boundary_faces[0].boundary_tag,
            "base_max_balance": float(np.max(np.abs(res_base))),
            "mutated_max_balance": float(np.max(np.abs(res_bad))),
            "red": bool(np.max(np.abs(res_bad)) > 1e-6),
            "note": "red mutation; baseline uses polygon-quadrature source, exact for constant poly2 source",
        }
    )
    out["conservation"] = conservation_rows
    out["conservation_quadrature_convention"] = quad_rows
    out["mutations"] = mutations
    out["conservation_summary"] = {
        "total_rows": len(conservation_rows),
        "solution_macro_balance_all": bool(
            all(row["solution_macro_balance_pass"] for row in conservation_rows)
        ),
        "arbitrary_identity_all": bool(
            all(row["arbitrary_identity_pass"] for row in conservation_rows)
        ),
        "auxiliary_cancellation_all": bool(
            all(row["auxiliary_cancellation_pass"] for row in conservation_rows)
        ),
        "constant_mode_incidence_all": bool(
            all(row["incidence_pass"] for row in conservation_rows)
        ),
        "mutation_red": bool(all(row["red"] for row in mutations)),
        "quadrature_convention_rows": len(quad_rows),
    }
    log(
        f"conservation summary: rows={len(conservation_rows)} "
        f"balance_all={out['conservation_summary']['solution_macro_balance_all']} "
        f"arb_all={out['conservation_summary']['arbitrary_identity_all']} "
        f"auxcancel_all={out['conservation_summary']['auxiliary_cancellation_all']} "
        f"incidence_all={out['conservation_summary']['constant_mode_incidence_all']} "
        f"mutation_red={out['conservation_summary']['mutation_red']}"
    )


# ---------------------------------------------------------------------------
# Section 5: SPD / kernel / pressure Gram
# ---------------------------------------------------------------------------
def section_spd_kernel(out):
    rows = []
    for family, level in (("nonconvex_l_hanging", 0), ("hanging", 0)):
        mesh = get_mesh(family, level)
        for r in (1, 2):
            adapter = PFRTPolygonMacroAdapter(degree=r)
            for boundary in ("dirichlet", "mixed_lr", "neumann"):
                problem = make_problem("trig_aniso", boundary)
                system = adapter.assemble(mesh, problem, problem.boundary)
                u = adapter.solve(system)
                ctx = adapter._last_ctx
                wff_values = eigvalsh(ctx["W_ff"].toarray())
                A = adapter.reduced_operator_dense(mesh, problem, problem.boundary)
                M = adapter.pressure_mass_matrix(mesh, problem, problem.boundary)
                ev, vecs = eigh(A, M)
                ev = np.asarray(ev, dtype=float)
                wmax = float(ev[-1])
                zero_count = int(np.sum(ev <= 1e-8 * max(1.0, wmax)))
                nq = ctx["nq"]
                block_eigs = []
                for cid in range(mesh.n_cells):
                    sl = slice(cid * nq, (cid + 1) * nq)
                    block_eigs.append(eigvalsh(M[sl, sl]))
                off_block = 0.0
                for cid1 in range(mesh.n_cells):
                    sl1 = slice(cid1 * nq, (cid1 + 1) * nq)
                    for cid2 in range(cid1 + 1, mesh.n_cells):
                        sl2 = slice(cid2 * nq, (cid2 + 1) * nq)
                        off_block = max(off_block, float(np.max(np.abs(M[sl1, sl2]))))
                T = adapter.auxiliary(mesh)["T"].toarray()
                t_rank = int(np.linalg.matrix_rank(T))
                row = {
                    "family": family,
                    "level": level,
                    "r": r,
                    "boundary": boundary,
                    "n_pressure": int(ctx["nu"]),
                    "n_free_flux": int(ctx["nfree"]),
                    "W_ff_size": int(ctx["W_ff"].shape[0]),
                    "W_ff_nnz": int(ctx["W_ff"].nnz),
                    "W_ff_eigen_min": float(wff_values[0]),
                    "W_ff_eigen_max": float(wff_values[-1]),
                    "W_ff_cond": float(wff_values[-1] / wff_values[0]),
                    "W_ff_eigenvalues_first5": [float(x) for x in wff_values[:5]],
                    "W_ff_eigenvalues_last5": [float(x) for x in wff_values[-5:]],
                    "W_ff_negative_count": int(np.sum(wff_values < 0.0)),
                    "reduced_symmetry": float(np.max(np.abs(A - A.T))),
                    "pressure_mass_symmetry": float(np.max(np.abs(M - M.T))),
                    "pressure_mass_min_eigen": float(eigvalsh(M)[0]),
                    "pressure_gram_block_min_eigen": float(min(block[0] for block in block_eigs)),
                    "pressure_gram_block_max_eigen": float(max(block[-1] for block in block_eigs)),
                    "pressure_gram_block_min_cond": float(
                        min(block[-1] / block[0] for block in block_eigs)
                    ),
                    "pressure_gram_block_max_cond": float(
                        max(block[-1] / block[0] for block in block_eigs)
                    ),
                    "pressure_gram_offblock_max": float(off_block),
                    "generalized_eigenvalues": [float(x) for x in ev],
                    "generalized_eigen_min": float(ev[0]),
                    "generalized_eigen_second": float(ev[1]),
                    "generalized_eigen_max": wmax,
                    "zero_count_at_1e-8max": zero_count,
                    "cond_nonzero": float(wmax / ev[1]) if boundary == "neumann" else float(wmax / ev[0]),
                    "T_rank": t_rank,
                    "T_ncols": int(T.shape[1]),
                    "T_full_column_rank": bool(t_rank == T.shape[1]),
                }
                if boundary == "neumann":
                    null_vec = adapter.constant_pressure_vector(mesh)
                    gauge = float(abs(adapter._last_ctx["gvec"] @ u))
                    v0 = vecs[:, 0]
                    cosine = float(
                        abs(np.dot(v0, null_vec)) / (np.linalg.norm(v0) * np.linalg.norm(null_vec))
                    )
                    row.update(
                        {
                            "neumann_null_vector_residual": float(
                                np.linalg.norm(A @ null_vec) / max(1.0, np.linalg.norm(A))
                            ),
                            "neumann_null_vector_cosine_to_constant": cosine,
                            "neumann_gauge_integral": gauge,
                            "neumann_second_eigen_positive": bool(ev[1] > 1e-8),
                            "neumann_one_zero_mode": bool(zero_count == 1),
                        }
                    )
                rows.append(row)
                log(
                    f"spd {family} r={r} {boundary}: Wff_min={row['W_ff_eigen_min']:.2e} "
                    f"e0={row['generalized_eigen_min']:.2e} e1={row['generalized_eigen_second']:.2e} "
                    f"zeros={zero_count} cond={row['cond_nonzero']:.1f} "
                    f"Mmin={row['pressure_mass_min_eigen']:.2e} blockmin={row['pressure_gram_block_min_eigen']:.2e} "
                    f"Trank={t_rank}/{T.shape[1]}"
                    + (
                        f" null_res={row['neumann_null_vector_residual']:.2e} "
                        f"null_cos={row['neumann_null_vector_cosine_to_constant']:.12f} "
                        f"gauge={row['neumann_gauge_integral']:.2e}"
                        if boundary == "neumann"
                        else ""
                    )
                )
            del adapter
            gc.collect()
    out["spd_checks"] = rows
    out["spd_summary"] = {
        "W_ff_positive_all": bool(all(row["W_ff_eigen_min"] > 0.0 for row in rows)),
        "pressure_mass_positive_all": bool(
            all(row["pressure_mass_min_eigen"] > 0.0 for row in rows)
        ),
        "pressure_gram_blocks_spd_all": bool(
            all(row["pressure_gram_block_min_eigen"] > 0.0 for row in rows)
        ),
        "T_full_column_rank_all": bool(all(row["T_full_column_rank"] for row in rows)),
        "dirichlet_mixed_positive_all": bool(
            all(
                row["generalized_eigen_min"] > 1e-8
                for row in rows
                if row["boundary"] != "neumann"
            )
        ),
        "neumann_one_zero_second_positive_all": bool(
            all(
                row["neumann_one_zero_mode"] and row["neumann_second_eigen_positive"]
                for row in rows
                if row["boundary"] == "neumann"
            )
        ),
        "neumann_null_vector_constant_all": bool(
            all(
                row["neumann_null_vector_residual"] < 1e-10
                and row["neumann_null_vector_cosine_to_constant"] > 1.0 - 1e-9
                for row in rows
                if row["boundary"] == "neumann"
            )
        ),
        "neumann_gauge_zero_all": bool(
            all(
                row["neumann_gauge_integral"] < 1e-10
                for row in rows
                if row["boundary"] == "neumann"
            )
        ),
    }
    log(f"spd summary: {out['spd_summary']}")


def section_internal_activity(out):
    mesh = get_mesh("nonconvex_l_hanging")
    rows = []
    for r in (1, 2):
        adapter = PFRTPolygonMacroAdapter(degree=r)
        problem = make_problem("poly2_aniso", "dirichlet")
        system = adapter.assemble(mesh, problem, problem.boundary)
        u = adapter.solve(system)
        ctx = adapter._last_ctx
        nq = ctx["nq"]
        macro_cid = mesh.n_cells - 1
        index = macro_cid * nq + (nq - 1)
        perturbed = u.copy()
        perturbed[index] += 1e-2
        base_flux = adapter.flux_l2_error(mesh, u, problem, problem.boundary)
        pert_flux = adapter.flux_l2_error(mesh, perturbed, problem, problem.boundary)
        base_pressure = adapter.pressure_l2_error(mesh, u, problem, problem.boundary)
        pert_pressure = adapter.pressure_l2_error(mesh, perturbed, problem, problem.boundary)
        c_base = adapter._flux_from_pressure(ctx, u)
        c_pert = adapter._flux_from_pressure(ctx, perturbed)
        flux_change = _flux_solution_diff_l2(adapter, ctx, c_base, c_pert, 2 * r + 8)
        face_change = float(
            np.linalg.norm(
                adapter.oriented_face_fluxes(mesh, perturbed, problem, problem.boundary)
                - adapter.oriented_face_fluxes(mesh, u, problem, problem.boundary)
            )
        )
        row = {
            "family": "nonconvex_l_hanging",
            "level": 0,
            "r": r,
            "problem": "poly2_aniso",
            "boundary": "dirichlet",
            "perturbed_macro_cell": int(macro_cid),
            "perturbed_pressure_index": int(index),
            "perturbation": 1e-2,
            "base_flux_l2": float(base_flux),
            "perturbed_flux_l2": float(pert_flux),
            "base_pressure_l2": float(base_pressure),
            "perturbed_pressure_l2": float(pert_pressure),
            "flux_change_l2": float(flux_change),
            "flux_change_face_l2": face_change,
            "flux_changed": bool(flux_change > 1e-8),
            "base_was_exact": bool(base_flux < EXACT_TOL),
            "exactness_destroyed": bool(base_flux < EXACT_TOL and pert_flux > 1e-6),
        }
        rows.append(row)
        log(
            f"internal activity r={r}: flux_change={flux_change:.2e} "
            f"base_flux={base_flux:.2e} pert_flux={pert_flux:.2e} "
            f"exactness_destroyed={row['exactness_destroyed']}"
        )
    out["internal_activity"] = rows
    out["internal_activity_summary"] = {
        "flux_changed_all": bool(all(row["flux_changed"] for row in rows)),
        "r2_exactness_destroyed": bool(
            all(row["exactness_destroyed"] for row in rows if row["r"] == 2)
        ),
    }


# ---------------------------------------------------------------------------
# Section 6: convergence
# ---------------------------------------------------------------------------
SERIES_SPECS = [
    # label, family, r, problem, boundary, levels, non_graded
    ("hanging-trig_aniso-dirichlet", "hanging", 1, "trig_aniso", "dirichlet", range(5), True),
    ("hanging-trig_aniso-dirichlet", "hanging", 2, "trig_aniso", "dirichlet", range(5), True),
    ("hanging-smooth_var-dirichlet", "hanging", 1, "smooth_var", "dirichlet", range(5), True),
    ("hanging-smooth_var-dirichlet", "hanging", 2, "smooth_var", "dirichlet", range(5), True),
    ("hanging-trig_aniso-neumann", "hanging", 2, "trig_aniso", "neumann", range(5), True),
    ("hanging-trig_aniso-mixed_lr", "hanging", 2, "trig_aniso", "mixed_lr", range(5), True),
    ("hanging-trig_aniso-mixed_bl", "hanging", 2, "trig_aniso", "mixed_bl", range(5), True),
    ("voronoi_mixed-trig_aniso-dirichlet", "voronoi_mixed", 1, "trig_aniso", "dirichlet", range(4), True),
    ("voronoi_mixed-trig_aniso-dirichlet", "voronoi_mixed", 2, "trig_aniso", "dirichlet", range(4), True),
    ("graded_hanging-trig_aniso-dirichlet", "graded_hanging", 1, "trig_aniso", "dirichlet", range(4), False),
    ("graded_hanging-trig_aniso-dirichlet", "graded_hanging", 2, "trig_aniso", "dirichlet", range(4), False),
]


def _summarize_series(series, out):
    hs = series["hs"]
    ps = series["pressure_l2_errors"]
    h1s = series["pressure_h1_errors"]
    qs = series["flux_l2_errors"]
    series["complete"] = bool(len(series["rows"]) == len(series["levels"]))
    if len(hs) >= 2:
        series["pressure_pairwise_rates"] = _rate_list(hs, ps)
        series["pressure_h1_pairwise_rates"] = _rate_list(hs, h1s)
        series["flux_pairwise_rates"] = _rate_list(hs, qs)
        series["pressure_fitted_last3"] = _fitted_last3(hs, ps)
        series["pressure_h1_fitted_last3"] = _fitted_last3(hs, h1s)
        series["flux_fitted_last3"] = _fitted_last3(hs, qs)
    else:
        series["pressure_pairwise_rates"] = []
        series["pressure_h1_pairwise_rates"] = []
        series["flux_pairwise_rates"] = []
        series["pressure_fitted_last3"] = None
        series["pressure_h1_fitted_last3"] = None
        series["flux_fitted_last3"] = None
    series["max_kkt_residual"] = float(max((row["kkt_residual"] for row in series["rows"]), default=float("nan")))
    series["max_cell_balance"] = float(
        max((row["cell_balance_max"] for row in series["rows"]), default=float("nan"))
    )
    series["max_harness_identity"] = float(
        max((row["harness_balance_identity"] for row in series["rows"]), default=float("nan"))
    )
    series["max_harness_testkit_default8"] = float(
        max(
            (row.get("harness_identity_testkit_default8", float("nan")) for row in series["rows"]),
            default=float("nan"),
        )
    )
    if series["complete"] and series["non_graded"]:
        verdict = testkit.rate_verdict(
            hs,
            {"pressure": ps, "flux": qs},
            {"pressure": float(series["r"] + 1), "flux": float(series["r"] + 1)},
            tolerance=E1_TOL,
            fit_points=3,
        )
        series["e1_target"] = {
            "applicable": True,
            "expected_order": float(series["r"] + 1),
            "tolerance": E1_TOL,
            "pressure": verdict["pressure"],
            "flux": verdict["flux"],
            "all_pass": bool(
                verdict["pressure"]["status"] == "pass" and verdict["flux"]["status"] == "pass"
            ),
        }
    else:
        series["e1_target"] = {
            "applicable": bool(series["non_graded"]),
            "status": "incomplete" if not series["complete"] else "not_pre_registered",
            "note": (
                "graded_hanging is a stress family; no order-pass guarantee is pre-registered"
                if not series["non_graded"]
                else "series incomplete"
            ),
        }


def section_convergence(out):
    out["convergence"] = []
    for label, family, r, problem_name, boundary, levels, non_graded in SERIES_SPECS:
        levels = list(levels)
        series = {
            "label": label,
            "family": family,
            "r": r,
            "problem": problem_name,
            "boundary": boundary,
            "levels": levels,
            "non_graded": non_graded,
            "rows": [],
            "hs": [],
            "pressure_l2_errors": [],
            "pressure_h1_errors": [],
            "flux_l2_errors": [],
            "complete": False,
            "e1_target": {},
        }
        out["convergence"].append(series)
        log(f"conv series start: {label} r={r}")
        adapter = PFRTPolygonMacroAdapter(degree=r)
        for level in levels:
            try:
                mesh = get_mesh(family, level)
                problem = make_problem(problem_name, boundary)
                rec = _measure_case(adapter, mesh, problem, family, level)
                rec.pop("u", None)
                rec["series_label"] = label
                series["rows"].append(rec)
                series["hs"].append(rec["h"])
                series["pressure_l2_errors"].append(rec["pressure_l2"])
                series["pressure_h1_errors"].append(rec["pressure_h1"])
                series["flux_l2_errors"].append(rec["flux_l2"])
                _summarize_series(series, out)
                log(
                    f"conv {label} r={r} lv={level} h={rec['h']:.4f} "
                    f"L2={rec['pressure_l2']:.3e} H1={rec['pressure_h1']:.3e} "
                    f"Q={rec['flux_l2']:.3e} "
                    f"kkt={rec['kkt_residual']:.2e} cellbal={rec['cell_balance_max']:.2e} "
                    f"harness={rec['harness_balance_identity']:.2e} t={rec['solve_time_s']:.2f}s"
                )
                dump_results(out, partial=True)
            except Exception as exc:  # noqa: BLE001
                _record_error(out, "convergence", exc, f"{label} r={r} level={level}")
                series["rows"].append(
                    {
                        "family": family,
                        "level": level,
                        "degree": r,
                        "problem": problem_name,
                        "boundary": boundary,
                        "error": f"{type(exc).__name__}: {exc}",
                    }
                )
                _summarize_series(series, out)
                break
        _summarize_series(series, out)
        if series["complete"] and series["pressure_pairwise_rates"]:
            log(
                f"conv {label} r={r}: P_rates={series['pressure_pairwise_rates']} "
                f"H1_rates={series['pressure_h1_pairwise_rates']} "
                f"Q_rates={series['flux_pairwise_rates']} "
                f"fits={series['pressure_fitted_last3']:.3f}/"
                f"{series['pressure_h1_fitted_last3']:.3f}/"
                f"{series['flux_fitted_last3']:.3f} "
                f"e1={series['e1_target'].get('all_pass')}"
            )
        del adapter
        gc.collect()
        dump_results(out, partial=True)
    out["convergence_summary"] = [
        {
            "label": series["label"],
            "family": series["family"],
            "r": series["r"],
            "problem": series["problem"],
            "boundary": series["boundary"],
            "levels": series["levels"],
            "complete": series["complete"],
            "pressure_pairwise_rates": series["pressure_pairwise_rates"],
            "pressure_h1_pairwise_rates": series["pressure_h1_pairwise_rates"],
            "flux_pairwise_rates": series["flux_pairwise_rates"],
            "pressure_fitted_last3": series["pressure_fitted_last3"],
            "pressure_h1_fitted_last3": series["pressure_h1_fitted_last3"],
            "flux_fitted_last3": series["flux_fitted_last3"],
            "max_kkt_residual": series["max_kkt_residual"],
            "max_cell_balance": series["max_cell_balance"],
            "max_harness_identity": series["max_harness_identity"],
            "max_harness_testkit_default8": series["max_harness_testkit_default8"],
            "e1_target": series["e1_target"],
        }
        for series in out["convergence"]
    ]
    non_graded = [series for series in out["convergence"] if series["non_graded"] and series["complete"]]
    out["e1_summary"] = {
        "target": "pressure/flux order r+1 within 0.25 on non-graded hanging/voronoi_mixed",
        "pressure_all_pass": bool(
            all(s["e1_target"]["pressure"]["status"] == "pass" for s in non_graded)
        ),
        "flux_all_pass": bool(all(s["e1_target"]["flux"]["status"] == "pass" for s in non_graded)),
        "pressure_red_series": [
            s["label"] + f"-r{s['r']}"
            for s in non_graded
            if s["e1_target"]["pressure"]["status"] != "pass"
        ],
        "flux_red_series": [
            s["label"] + f"-r{s['r']}"
            for s in non_graded
            if s["e1_target"]["flux"]["status"] != "pass"
        ],
        "note": (
            "Pre-registered targets are kept locked: r=1 exactness and flux order r+1 "
            "are RED where observed. The flux rate r is consistent with u_h in macro P_r(K) "
            "and (u_h-u, div v) ~ O(h^{r+1}) * h^{-1}; the conforming fine RT diagnostic "
            "on the same auxiliary mesh gives r+1 for pressure and flux."
        ),
    }
    log(
        f"e1 summary: pressure_all_pass={out['e1_summary']['pressure_all_pass']} "
        f"flux_all_pass={out['e1_summary']['flux_all_pass']} "
        f"flux_red={out['e1_summary']['flux_red_series']}"
    )


# ---------------------------------------------------------------------------
# Section 7: conforming fine RT diagnostic (attribution only)
# ---------------------------------------------------------------------------
def section_conforming_fine_diagnostic(out):
    rows = []
    for r in (1, 2):
        adapter = PFRTTriAdapter(degree=r)
        hs = []
        ps = []
        qs = []
        level_rows = []
        for level in range(4):
            base = get_mesh("hanging", level)
            aux = PFRTPolygonMacroAdapter(degree=r).auxiliary(base)
            fine = aux["mesh"]
            problem = make_problem("trig_aniso", "dirichlet")
            system = adapter.assemble(fine, problem, problem.boundary)
            u = adapter.solve(system)
            pe = adapter.pressure_l2_error(fine, u, problem, problem.boundary)
            qe = adapter.flux_l2_error(fine, u, problem, problem.boundary)
            hs.append(fine.h_max)
            ps.append(pe)
            qs.append(qe)
            level_rows.append(
                {
                    "level": level,
                    "n_auxiliary_triangles": int(fine.n_cells),
                    "h": float(fine.h_max),
                    "pressure_l2": float(pe),
                    "flux_l2": float(qe),
                }
            )
        row = {
            "r": r,
            "diagnostic": True,
            "note": (
                "conforming fine RT_r/P_r on the same auxiliary triangulation; "
                "diagnostic attribution only, NOT a replacement for the macro target"
            ),
            "levels": level_rows,
            "hs": hs,
            "pressure_pairwise_rates": _rate_list(hs, ps),
            "flux_pairwise_rates": _rate_list(hs, qs),
            "pressure_fitted_last3": _fitted_last3(hs, ps),
            "flux_fitted_last3": _fitted_last3(hs, qs),
        }
        rows.append(row)
        log(
            f"conforming fine RT diagnostic r={r}: P_rates={row['pressure_pairwise_rates']} "
            f"Q_rates={row['flux_pairwise_rates']} "
            f"fits={row['pressure_fitted_last3']:.3f}/{row['flux_fitted_last3']:.3f}"
        )
    out["diagnostic_conforming_fine_rt"] = rows


# ---------------------------------------------------------------------------
# Section 8: poor quality graded_hanging and nonconvex/hanging exact patch
# ---------------------------------------------------------------------------
def section_poor_quality(out):
    graded = [series for series in out["convergence"] if series["family"] == "graded_hanging"]
    graded_quality = [
        row for row in out["mesh_quality"] if row["family"] == "graded_hanging"
    ]
    patch_rows = [
        row
        for row in out["exact_tests"]
        if row["family"] in ("nonconvex_l_hanging", "hanging")
    ]
    out["poor_quality"] = {
        "graded_series": graded,
        "graded_mesh_quality": graded_quality,
        "nonconvex_hanging_exact_patch": {
            "n_rows": len(patch_rows),
            "r2_all_pass": bool(
                all(
                    row["flux_exact_pass"] and row["pressure_exact_pass"] and row["macro_balance_pass"]
                    for row in patch_rows
                    if row["r"] == 2
                )
            ),
            "r1_flux_red_rows": int(
                sum(1 for row in patch_rows if row["r"] == 1 and not row["flux_exact_pass"])
            ),
            "rows": patch_rows,
        },
        "note": (
            "graded_hanging is a stress/robustness family, not a shape-regular "
            "convergence promise.  All four levels are retained; no lost rate is "
            "repaired by changing the mesh or adding stabilization.  The "
            "nonconvex/hanging exact patch is reported in full; r=1 quadratic-pressure "
            "flux rows remain red as pre-registered."
        ),
    }
    for series in graded:
        log(
            f"poor quality graded r={series['r']}: P_rates={series['pressure_pairwise_rates']} "
            f"Q_rates={series['flux_pairwise_rates']} "
            f"fits={series['pressure_fitted_last3']}/{series['flux_fitted_last3']} "
            f"max_kkt={series['max_kkt_residual']:.2e}"
        )


# ---------------------------------------------------------------------------
# Section 9: sensitivity locked vs +4 auxiliary quadrature (diagnostic only)
# ---------------------------------------------------------------------------
def section_sensitivity(out):
    cases = [
        ("nonconvex_l_hanging", 0, 1, "trig_aniso", "dirichlet"),
        ("nonconvex_l_hanging", 0, 2, "trig_aniso", "dirichlet"),
        ("nonconvex_l_hanging", 0, 2, "smooth_var", "dirichlet"),
        ("nonconvex_l_hanging", 0, 2, "poly2_aniso", "dirichlet"),
        ("hanging", 0, 2, "trig_aniso", "dirichlet"),
        ("hanging", 1, 2, "trig_aniso", "dirichlet"),
        ("voronoi_mixed", 0, 2, "trig_aniso", "dirichlet"),
    ]
    rows = []
    for family, level, r, problem_name, boundary in cases:
        mesh = get_mesh(family, level)
        problem = make_problem(problem_name, boundary)
        locked = PFRTPolygonMacroAdapter(degree=r)
        system_locked = locked.assemble(mesh, problem, problem.boundary)
        u_locked = locked.solve(system_locked)
        ctx_locked = locked._last_ctx
        diagnostic = quadrature_sensitivity_adapter(r)
        system_diag = diagnostic.assemble(mesh, problem, problem.boundary)
        u_diag = diagnostic.solve(system_diag)
        ctx_diag = diagnostic._last_ctx
        p_locked = locked.pressure_l2_error(mesh, u_locked, problem, problem.boundary)
        q_locked = locked.flux_l2_error(mesh, u_locked, problem, problem.boundary)
        p_diag = diagnostic.pressure_l2_error(mesh, u_diag, problem, problem.boundary)
        q_diag = diagnostic.flux_l2_error(mesh, u_diag, problem, problem.boundary)
        c_locked = locked._flux_from_pressure(ctx_locked, u_locked)
        c_diag = diagnostic._flux_from_pressure(ctx_diag, u_diag)
        pressure_diff = _pressure_solution_diff_l2(locked, mesh, u_locked, u_diag, 2 * r + 8)
        flux_diff = _flux_solution_diff_l2(locked, ctx_locked, c_locked, c_diag, 2 * r + 8)
        face_locked = locked.oriented_face_fluxes(mesh, u_locked, problem, problem.boundary)
        face_diag = locked.oriented_face_fluxes(mesh, u_diag, problem, problem.boundary)
        face_diff = float(np.max(np.abs(face_locked - face_diag)))
        row = {
            "family": family,
            "level": level,
            "r": r,
            "problem": problem_name,
            "boundary": boundary,
            "n_cells": int(mesh.n_cells),
            "auxiliary_rule_degree_locked": int(locked.fine._rule_degree()),
            "auxiliary_rule_degree_diagnostic": int(diagnostic.fine._rule_degree()),
            "pressure_l2_locked": float(p_locked),
            "pressure_l2_plus4": float(p_diag),
            "flux_l2_locked": float(q_locked),
            "flux_l2_plus4": float(q_diag),
            "pressure_error_difference": float(p_diag - p_locked),
            "flux_error_difference": float(q_diag - q_locked),
            "pressure_solution_difference_l2": float(pressure_diff),
            "flux_solution_difference_l2": float(flux_diff),
            "face_total_flux_difference_max": face_diff,
            "kkt_residual_locked": float(
                np.linalg.norm(
                    system_locked.matrix @ ctx_locked["sol"] - system_locked.rhs, ord=np.inf
                )
                / max(1.0, float(np.linalg.norm(system_locked.rhs, ord=np.inf)))
            ),
            "kkt_residual_plus4": float(
                np.linalg.norm(system_diag.matrix @ ctx_diag["sol"] - system_diag.rhs, ord=np.inf)
                / max(1.0, float(np.linalg.norm(system_diag.rhs, ord=np.inf)))
            ),
            "control_polynomial": bool(problem_name.startswith("poly2")),
        }
        rows.append(row)
        log(
            f"sensitivity {family} lv={level} r={r} {problem_name}: "
            f"dP={pressure_diff:.2e} dQ={flux_diff:.2e} "
            f"P={p_locked:.3e}->{p_diag:.3e} Q={q_locked:.3e}->{q_diag:.3e} "
            f"rule={row['auxiliary_rule_degree_locked']}->{row['auxiliary_rule_degree_diagnostic']}"
        )
        del locked, diagnostic
        gc.collect()
    # Confirm that creating/using the diagnostic path leaves the default path unchanged.
    mesh = get_mesh("nonconvex_l_hanging")
    problem = make_problem("trig_aniso", "dirichlet")
    before = PFRTPolygonMacroAdapter(degree=2)
    u_before = before.solve(before.assemble(mesh, problem, problem.boundary))
    diagnostic = quadrature_sensitivity_adapter(2)
    diagnostic.solve(diagnostic.assemble(mesh, problem, problem.boundary))
    after = PFRTPolygonMacroAdapter(degree=2)
    u_after = after.solve(after.assemble(mesh, problem, problem.boundary))
    default_unaffected = float(np.max(np.abs(u_before - u_after)))
    out["sensitivity"] = rows
    out["sensitivity_summary"] = {
        "cases": len(rows),
        "max_pressure_solution_difference_l2": float(
            max(row["pressure_solution_difference_l2"] for row in rows)
        ),
        "max_flux_solution_difference_l2": float(
            max(row["flux_solution_difference_l2"] for row in rows)
        ),
        "max_pressure_error_difference": float(
            max(abs(row["pressure_error_difference"]) for row in rows)
        ),
        "max_flux_error_difference": float(
            max(abs(row["flux_error_difference"]) for row in rows)
        ),
        "polynomial_control_max_pressure_difference": float(
            max(
                (row["pressure_solution_difference_l2"] for row in rows if row["control_polynomial"]),
                default=0.0,
            )
        ),
        "polynomial_control_max_flux_difference": float(
            max(
                (row["flux_solution_difference_l2"] for row in rows if row["control_polynomial"]),
                default=0.0,
            )
        ),
        "default_path_unaffected_max_difference": default_unaffected,
        "note": (
            "The +4 auxiliary rule is diagnostic-only.  The default constructor has no "
            "quadrature parameter; the locked scheme is unchanged.  Polynomial-source "
            "cases are a control: both rules integrate polynomial integrands accurately."
        ),
    }
    log(
        f"sensitivity summary: max_dP={out['sensitivity_summary']['max_pressure_solution_difference_l2']:.2e} "
        f"max_dQ={out['sensitivity_summary']['max_flux_solution_difference_l2']:.2e} "
        f"default_unaffected={default_unaffected:.2e}"
    )


# ---------------------------------------------------------------------------
# Verdict and report
# ---------------------------------------------------------------------------
def build_verdict(out):
    exact = out.get("exact_checks", {})
    conv = out.get("convergence", [])
    e1 = out.get("e1_summary", {})
    spd = out.get("spd_summary", {})
    cons = out.get("conservation_summary", {})
    internal = out.get("internal_activity_summary", {})
    sens = out.get("sensitivity_summary", {})
    topo = out.get("topology_summary", {})
    all_rows = []
    for series in conv:
        all_rows.extend(series.get("rows", []))
    all_rows.extend(out.get("exact_tests", []))
    max_kkt = max(
        [row.get("kkt_residual", 0.0) for row in all_rows if "kkt_residual" in row]
        + [0.0]
    )
    max_balance = max(
        [row.get("cell_balance_max", 0.0) for row in all_rows if "cell_balance_max" in row]
        + [0.0]
    )
    hanging_rows = [
        row
        for row in conv
        if row["family"] == "hanging" and row["problem"] == "trig_aniso" and row["boundary"] == "dirichlet"
    ]
    vor_rows = [
        row
        for row in conv
        if row["family"] == "voronoi_mixed" and row["problem"] == "trig_aniso"
    ]

    def fitted(rows, r):
        for row in rows:
            if row["r"] == r:
                return {
                    "pressure_fitted_last3": row.get("pressure_fitted_last3"),
                    "pressure_h1_fitted_last3": row.get("pressure_h1_fitted_last3"),
                    "flux_fitted_last3": row.get("flux_fitted_last3"),
                }
        return None

    verdict = {
        "candidateId": "pf-rt-polygon-macro",
        "spec_id": "pf-rt-polygon-macro-v1",
        "spec_hash": out.get("spec", {}).get("probe_spec_hash"),
        "spec_hash_previous": out.get("spec", {}).get("previous_spec_hash"),
        "channel": "NUM",
        "schemeStatus": (
            "parameter-free implemented; RED on pre-registered flux exactness (r=1) and "
            "flux order r+1 targets; pressure order r+1 and r=2 exactness pass"
        ),
        "scope": (
            "cell-centered macro RT/FVE on straight-sided simple polygon meshes: "
            "hanging, graded_hanging, voronoi_mixed, nonconvex_l_hanging; r=1,2; four "
            "boundary partitions incl. nonhomogeneous data and pure-Neumann gauge"
        ),
        "targetStatus": "limited",
        "evidenceLevel": "E0+E1",
        "parameterAudit": (
            "empty; no penalty/stabilization/weights/thresholds; quadrature_extra "
            "removed from the public scheme constructor; +4 auxiliary rule reachable "
            "only through the explicitly labelled diagnostic helper"
        ),
        "mainResults": {
            "parameter_registry_empty": True,
            "r2_poly2_flux_and_pressure_exact": bool(
                exact.get("r2_flux_exact_all") and exact.get("r2_pressure_exact_all")
            ),
            "r2_poly2_exact_rows": exact.get("r2_rows"),
            "r1_poly2_flux_exact": bool(exact.get("r1_flux_exact_all")),
            "r1_poly2_flux_red_rows": exact.get("r1_flux_red_rows"),
            "r1_poly1_diagnostic_exact": bool(exact.get("diagnostic_poly1_all_pass")),
            "r1_poly1_diagnostic_max_pressure_l2": exact.get("diagnostic_poly1_max_pressure_l2"),
            "r1_poly1_diagnostic_max_flux_l2": exact.get("diagnostic_poly1_max_flux_l2"),
            "conservation_poly2_all_pass": bool(
                cons.get("solution_macro_balance_all")
                and cons.get("arbitrary_identity_all")
                and cons.get("auxiliary_cancellation_all")
                and cons.get("constant_mode_incidence_all")
            ),
            "conservation_mutation_red": cons.get("mutation_red"),
            "topology_all_pass": topo.get("all_checks_pass"),
            "voronoi_level3_fixed": bool(
                next(
                    (
                        row["new_12_decimals_build_ok"]
                        for row in out.get("voronoi_identity_key_audit", [])
                        if row["level"] == 3
                    ),
                    False,
                )
            ),
            "spd_small_patch": spd,
            "internal_activity": internal,
            "e1_pressure_order_target_pass": e1.get("pressure_all_pass"),
            "e1_flux_order_target_pass": e1.get("flux_all_pass"),
            "e1_flux_red_series": e1.get("flux_red_series"),
            "observed_hanging_trig_dirichlet_fits": {
                "r1": fitted(hanging_rows, 1),
                "r2": fitted(hanging_rows, 2),
            },
            "observed_voronoi_trig_dirichlet_fits": {
                "r1": fitted(vor_rows, 1),
                "r2": fitted(vor_rows, 2),
            },
            "pressure_error_norm_definition": (
                "L2 = pressure L2 error; H1 = broken H1 norm sqrt(||p_h-p||_L2^2 + "
                "||grad(p_h-p)||_L2^2) with macro pressure discontinuous across original cells"
            ),
            "max_kkt_relative_residual": float(max_kkt),
            "max_macro_balance_residual_assembled_load": float(max_balance),
            "sensitivity": {
                "max_pressure_solution_difference_l2": sens.get(
                    "max_pressure_solution_difference_l2"
                ),
                "max_flux_solution_difference_l2": sens.get("max_flux_solution_difference_l2"),
                "default_path_unaffected_max_difference": sens.get(
                    "default_path_unaffected_max_difference"
                ),
            },
        },
        "preRegisteredDeviations": [
            {
                "spec_section": "7.3",
                "target": "r=1 flux reproduced near solver precision (2e-8); r=2 pressure exact",
                "observed": (
                    "r=2 flux/pressure pass near precision on all three families and four "
                    "boundary partitions; r=1 quadratic-pressure flux is NOT exact "
                    f"({exact.get('r1_flux_red_rows')} red rows)"
                ),
                "reason": (
                    "With macro pressure P_r(K), q* is macro-feasible but not stationary "
                    "unless u* lies in P_r(K).  For r=1 quadratic u* not in P1(K); the "
                    "poly1 diagnostic (u in P1) is exact, so this is a pressure-space "
                    "limitation, not an implementation failure."
                ),
            },
            {
                "spec_section": "7.6",
                "target": "pressure/flux order r+1 within 0.25 on non-graded hanging and voronoi_mixed",
                "observed": (
                    f"pressure r+1 target passes all non-graded series={e1.get('pressure_all_pass')}; "
                    f"flux r+1 target passes={e1.get('flux_all_pass')} (RED: observed flux order r "
                    f"on all {len(e1.get('flux_red_series', []))} non-graded series)"
                ),
                "reason": (
                    "Offered explanation (numerical evidence, not a proof): the error identity "
                    "(Lambda^{-1}(q_h-q*),v)=(u_h-u*,div v) with macro P_r(K) pressure yields "
                    "O(h^{r+1})*h^{-1}.  Conforming fine RT_r on the same auxiliary triangulation "
                    "gives r+1 for both pressure and flux (diagnostic only)."
                ),
            },
        ],
        "diagnostics": {
            "poly1_linear_exactness": (
                "diagnostic only (not a replacement target); r=1,2 exact pressure/flux on "
                "nonconvex L, hanging and voronoi patches under all four boundary partitions"
            ),
            "conforming_fine_rt": (
                "diagnostic only; same auxiliary mesh, fine RT_r/P_r pressure gives r+1 for "
                "pressure and flux, attributing the macro flux order loss to the macro pressure space"
            ),
            "pressure_h1_error": (
                "broken H1 norm sqrt(||p_h-p||_L2^2 + ||grad(p_h-p)||_L2^2) of the macro pressure; "
                "non-graded fitted orders are r=1 ~1.0, r=2 ~2.0 (hanging/voronoi), i.e. order r, "
                "not r+1; reported as a new diagnostic by user request, not a pre-registered target"
            ),
            "source_quadrature_convention": (
                "cell balance uses the assembled macro load (constant row of f_macro=T^T f_fine); "
                "testkit cell_balance_from_flux uses polygon quadrature min_degree=8 and agrees "
                "exactly on polynomial sources; nonpolynomial gaps are recorded in "
                "conservation_quadrature_convention"
            ),
            "voronoi_canonicalization": (
                "fixed 12-decimal vertex-identity key for Voronoi clip intersections; levels 0-2 "
                "bit-identical, level 3 unique vertices 1156->1154 (merged pairs at ~1e-16), "
                "level 3 now builds; not a scheme parameter or geometric repair tolerance"
            ),
            "residual_context": (
                "solve(system) uses a per-system token; cell_residuals/conservation_residual use the "
                "matching assembly context; context-free oriented_face_fluxes/reconstruct match solved "
                "dofs to cached cases and reject ambiguous or same-u multi-boundary caches instead of "
                "guessing. Harness identities in the probe are evaluated with the matching flux context; "
                "tests cover the direct testkit helper on single-context adapters and its rejection on "
                "same-u ambiguous caches."
            ),
        },
        "uncoveredObligations": [
            "mesh-uniform SPD/coercivity and convergence proof (only finite E0/E1 evidence)",
            "universal theorem for every admissible simple polygon mesh (finite families only)",
            "r=1 flux exactness and flux order r+1 are not achieved by the locked macro P_r(K) pressure space",
            "condition-number bound and explicit geometric constants",
            "interface-discontinuous or high-contrast coefficients, C4-type problems",
            "Lean formalization of the polygon-macro assembly/SPD/conservation chain (separate T4 bridge only)",
            "novelty comparison beyond standard mixed RT/FVE and macro-cell pressure restrictions",
        ],
        "scopeNote": (
            "(a) Old-format scope rejection is documented separately: PFRTTriAdapter/PFRTQuadAdapter/"
            "centroid_dual_quad_mesh reject nonconforming polygon meshes; the new macro adapter handles "
            "them. (b) Macro-cell numerical evidence: exactness, conservation, SPD, convergence and "
            "stress results on the declared finite families. (c) Auxiliary triangular implementation "
            "details: deterministic ear clipping, RT_r basis/Piola/mass from the repository reference, "
            "T transfer, B_macro=B_fine T and auxiliary internal-face cancellation. (d) Untested geometry: "
            "self-intersecting/curved/3D/nonmanifold/zero-area cases and arbitrary polygon families. "
            "Finite diagnostics are not mesh-uniform proofs. The single-valued face total flux is "
            "q_sigma^0; facet-flux = dE/dy is not claimed."
        ),
    }
    return verdict


def _fmt_sci(value):
    if value is None:
        return "-"
    return f"{value:.3e}"


def _fmt_order(value):
    if value is None:
        return "-"
    return f"{value:.3f}"


def _fmt_rate_list(values):
    if not values:
        return "-"
    return "[" + ", ".join(f"{v:.3f}" for v in values) + "]"


def write_report(out, verdict, spec_hash, runtime_s):
    lines = []
    lines.append("# pf-rt-polygon-macro 数值验证报告（2026-12-18）\n")
    lines.append("候选：`pf-rt-polygon-macro-v1`（cell-centered 多边形宏观 RT/FVE；参数清单为空）。\n")
    lines.append(f"- 规格哈希（本次）：`{spec_hash}`；上一版哈希：`{SPEC_HASH_PREVIOUS}`。")
    lines.append(f"- 合同：`{CONTRACT_ID}`；通道：NUM；证据等级：E0+E1；无 Lean 收敛证明。")
    lines.append("- 参数清单：空（无 penalty/stabilization/weights/thresholds；`quadrature_extra` 已移出方案构造器）。")
    lines.append(f"- 运行完整性：`partial={out.get('partial')}`；错误数={len(out.get('errors', []))}；总运行 {runtime_s:.1f}s。\n")

    lines.append("## 结论摘要（先看红行）\n")
    lines.append("1. **预注册 §7.3 精确性：r=2 通过，r=1 通量红线。** 在 `nonconvex_l_hanging`、`hanging`、`voronoi_mixed` 三个网格族、`poly2_iso/poly2_aniso`、四种边界划分上，r=2 的通量与压力均达到 ~1e-12–1e-14；r=1 的 24 行通量均未达到 2e-8，压力为预期的 P1 投影误差（~1e-2），宏观平衡/KKT 残差仍为 ~1e-13。")
    lines.append("2. **按网格分类的 `h — L2 — H1 — 收敛阶` 主表见 §7。** 压力 **L2** 拟合阶为 r+1（hanging ~1.98/~3.01，voronoi ~1.96/~3.02）；压力破片 **H1** 范数拟合阶为 r（~1.01/~2.00 与 ~0.99/~1.99）；**通量 L2** 拟合阶为 r（~0.99/~2.00），故预注册 E1 仅压力 L2 目标通过、通量 r+1 目标为红行。H1 是本次新增诊断量，不替代预注册目标；未做结果依赖调参。")
    lines.append("3. **分离实现正确性与预注册目标：** 诊断性 `poly1`（线性精确解，u∈P1(K)）在 r=1/2 下通量与压力均 ~1e-14；诊断性共形细网格 RT（同一辅助三角网格、细网格 P_r 压力）压力/通量均为 r+1。两者仅作诊断归因，不替代预注册目标。")
    lines.append("4. **守恒/SPD/核：** poly2 的宏观平衡、任意状态 harness 恒等式、辅助内面抵消、P0 关联审计均通过；小网格片上 `W_ff` 正定、Dirichlet/mixed 广义 Schur 正定、纯 Neumann 恰有一个数值零模且对应常压力核，gauge 积分 ~1e-16，压力 Gram 块 SPD，最高压力模态扰动改变通量并破坏 r=2 精确性。")
    lines.append("5. **旧适配器范围拒绝 vs 新宏观行为：** 三个旧工具对非协调多边形网格均抛出明确 `ValueError`（范围拒绝）；新宏观适配器在这些网格上均可装配/求解，记录于 §2。")
    lines.append("6. **Voronoi level-3 修复：** 固定 12 位小数的顶点恒等键（仅用于共享 clip 交点识别）；level 0–2 与旧 13 位键逐位一致，level 3 顶点数 1156→1154（仅合并 ~1e-16 的数值同一点），level 3 现可构建（576 cells）。这是网格生成器的固定恒等规则，不是方案参数或几何修复容差。")
    lines.append("7. **源项求积口径：** 宏观平衡残差使用装配宏观载荷（`f_macro=T^T f_fine` 的常压力行）；通用 harness 的 `cell_balance_from_flux` 用多边形 `min_degree=8` 求积，在多项式源（poly2）上完全一致，在非多项式源上的差异作为求积口径诊断单列（§5），不当作守恒缺陷。")
    lines.append("8. **边界：** 有限 E0/E1 证据；不声称网格一致 SPD/收敛定理、任意多边形普适定理、条件数界或新颖性。\n")

    audit = out.get("parameter_audit", {})
    lines.append("## 1. 参数与诊断边界\n")
    lines.append(f"- 方案构造器签名：`{audit.get('scheme_constructor_signature')}`；参数：`{audit.get('scheme_constructor_parameters')}`。")
    lines.append(f"- 传入 `quadrature_extra` 被拒绝：`{audit.get('quadrature_extra_call_rejected')}`（{audit.get('quadrature_extra_rejection_message')}）。")
    lines.append(f"- 锁定规则：辅助三角求积 `{audit.get('locked_rules', {}).get('auxiliary_triangle_rule_degree')}`；边界边 `{audit.get('locked_rules', {}).get('boundary_edge_points')}`；误差积分 `{audit.get('locked_rules', {}).get('error_integration_degree')}`；压力基为居中/缩放总次数 P_r，中心=顶点均值、尺度=顶点最大两两距离，`h_K` 无自由参数。")
    lines.append(f"- `+4` 辅助规则只通过 `{audit.get('diagnostic_helper')}` 可达：r=1 规则 {audit.get('diagnostic_rule_degree_r1')}、r=2 规则 {audit.get('diagnostic_rule_degree_r2')}（默认 {audit.get('default_rule_degree_r1')}/{audit.get('default_rule_degree_r2')}）；默认路径 dof_map 标记 diagnostic={audit.get('default_dof_map_diagnostic_path')}，诊断路径标记={audit.get('diagnostic_dof_map_diagnostic_path')}。")
    lines.append("- 规格文本本次仅更新：(i) Voronoi 顶点恒等键；(ii) 平衡残差源项口径；(iii) `+4` 仅诊断；预注册数值目标未改动。候选与 probe 两份 spec 逐字节一致。\n")

    lines.append("## 2. 范围对照（旧格式拒绝 vs 新宏观行为）\n")
    lines.append("| 网格 | old tool | 结果 | 异常/说明 |")
    lines.append("|---|---|---|---|")
    for row in out.get("scope_controls", []):
        for tool in row["old_tools"]:
            result = "拒绝（ValueError）" if tool["rejected"] else "未拒绝（意外）"
            lines.append(
                f"| {row['mesh']} | {tool['tool']} | {result} | "
                f"{tool['exception_type']}: {tool['exception_message']} |"
            )
        for item in row["macro_adapter"]:
            lines.append(
                f"| {row['mesh']} | 新宏观 r={item['degree']} | "
                f"{'装配/求解成功' if item['handled'] else '失败'} | "
                f"n_cells={row['n_cells']}, n_pressure={item.get('n_pressure')}, "
                f"P={_fmt_sci(item.get('pressure_l2'))}, Q={_fmt_sci(item.get('flux_l2'))} |"
            )
    lines.append("\n旧适配器的异常是声明的范围控制，不是本候选缺陷；新宏观适配器对非协调/凹多边形/混合边数网格均可工作。\n")

    lines.append("## 3. 网格质量、拓扑与辅助三角化\n")
    lines.append("### 3.1 原多边形网格质量\n")
    lines.append("| family | lv | cells | faces | edge histogram | area | min d²/A | max d²/A | max edge ratio | angle min/max | collinear | true hanging |")
    lines.append("|---|---:|---:|---:|---|---:|---:|---:|---:|---|---:|---:|")
    for row in out.get("mesh_quality", []):
        q = row["quality"]
        lines.append(
            f"| {row['family']} | {row['level']} | {q['n_cells']} | {q['n_faces']} | "
            f"`{q['edge_count_histogram']}` | {q['total_area']:.12f} | "
            f"{q['min_diameter2_over_area']:.3f} | {q['max_diameter2_over_area']:.3f} | "
            f"{q['max_edge_length_ratio']:.1f} | "
            f"{q['min_interior_angle_deg']:.2f}/{q['max_interior_angle_deg']:.1f} | "
            f"{q['n_collinear_vertices']} | {q['n_true_hanging_nodes']} |"
        )
    lines.append("\n### 3.2 辅助三角化质量与拓扑审计\n")
    lines.append("| family | lv | r | aux tris | aux internal faces | min detJ | min tri angle | max tri angle | max tri edge ratio | audit all |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|---|")
    for row in out.get("topology", []):
        aq = row["auxiliary_quality"]
        lines.append(
            f"| {row['family']} | {row['level']} | {row['degree']} | "
            f"{aq['n_auxiliary_triangles']} | {aq['n_auxiliary_internal_faces']} | "
            f"{aq['min_detJ']:.3e} | {aq['min_triangle_angle_deg']:.2f} | "
            f"{aq['max_triangle_angle_deg']:.1f} | {aq['max_triangle_edge_length_ratio']:.2f} | "
            f"{row['audit']['all_checks_pass']} |"
        )
    ts = out.get("topology_summary", {})
    lines.append(
        f"\n拓扑审计共 {ts.get('n_audits')} 次（所有网格族/层 × r=1,2），全部通过={ts.get('all_checks_pass')}："
        f"宏观/辅助面积均为 1（最大面积差 {ts.get('max_area_mismatch'):.2e}），"
        f"宏观面积正={ts.get('all_macro_areas_positive')}、辅助 detJ 正={ts.get('all_fine_detJ_positive')}，"
        f"原始面映射/边界标签/关联错配={ts.get('max_boundary_face_map_mismatch')}/{ts.get('max_original_face_incidence_mismatch')}，"
        f"辅助非流形面={ts.get('max_nonmanifold_auxiliary_faces')}，归属错配={ts.get('max_ownership_mismatch')}。"
        "详细审计字段（含显式宏观归属、辅助内面双边反向关联、原始面→辅助面映射完整）见 `results.json` 的 `topology`。\n"
    )
    lines.append("### 3.3 Voronoi 顶点恒等键审计\n")
    lines.append("| lv | sites | vertices 13 dec | vertices 12 dec | cells | old build | new build | bit-identical 0–2 | near-zero pairs | min nonzero dist |")
    lines.append("|---:|---:|---:|---:|---:|---|---|---|---:|---:|")
    for row in out.get("voronoi_identity_key_audit", []):
        min_dist = row["min_nonzero_vertex_distance"]
        min_dist_text = "-" if min_dist is None else f"{min_dist:.3e}"
        old_text = "ok" if row["old_13_decimals_build_ok"] else f"FAIL: {row['old_13_decimals_error']}"
        new_text = "ok" if row["new_12_decimals_build_ok"] else "FAIL"
        lines.append(
            f"| {row['level']} | {row['n_sites']} | {row['n_vertices_13_decimals']} | "
            f"{row['n_vertices_12_decimals']} | {row['n_cells']} | "
            f"{old_text} | {new_text} | "
            f"{row['vertices_cells_bit_identical']} | {row['near_zero_vertex_pairs']} | "
            f"{min_dist_text} |"
        )
    lines.append("\n旧 13 位键在 level 3 把两对相距 ~1e-16 的同一点拆成不同顶点，导致 8 个单侧“边界”面构造失败；固定 12 位键仅合并这些数值同一点（最小不同顶点距离仍为 5.83e-5），level 0–2 的顶点/单元与旧键逐位相同。\n")

    lines.append("## 4. 精确性（预注册 §7.3 + 诊断）\n")
    lines.append("### 4.1 预注册 `poly2_iso/poly2_aniso` 结果（全 48 行，红行保留）\n")
    lines.append("| mesh | r | problem | boundary | P L2 | Q L2 | cell balance | global | harness | status |")
    lines.append("|---|---:|---|---|---:|---:|---:|---:|---:|---|")
    for row in out.get("exact_tests", []):
        status = "RED: " + ",".join(row["red_reasons"]) if row["red"] else "PASS"
        lines.append(
            f"| {row['mesh']} | {row['r']} | {row['problem']} | {row['boundary']} | "
            f"{row['pressure_l2']:.3e} | {row['flux_l2']:.3e} | {row['cell_balance_max']:.2e} | "
            f"{row['global_balance']:.2e} | {row['harness_balance_identity']:.2e} | {status} |"
        )
    ec = out.get("exact_checks", {})
    lines.append(
        f"\n汇总：r=2 通量精确={ec.get('r2_flux_exact_all')}、r=2 压力精确={ec.get('r2_pressure_exact_all')}、"
        f"r=2 宏观平衡={ec.get('r2_macro_balance_all')}、r=2 KKT={ec.get('r2_kkt_residual_all')}；"
        f"r=1 通量精确={ec.get('r1_flux_exact_all')}（红行 {ec.get('r1_flux_red_rows')}），"
        f"r=1 压力投影非零={ec.get('r1_pressure_projection_nonzero_all')}（符合预期，不算失败）；"
        f"全部宏观平衡={ec.get('r1_macro_balance_all') and ec.get('r2_macro_balance_all')}。\n"
    )
    lines.append("**r=1 通量红行的数学解释：** 精确通量 `q*` 满足宏观约束（已核对 `B_macro^T c_exact - f_macro ≈ 1e-13`），但 r=1 时精确压力 `u*` 是二次多项式，不属于宏观 `P1(K)`；离散驻值条件需要 `u_h` 在细网格上逼近 `u*` 到 `L2` 投影，而宏观 P1 无法做到，故 `q_h` 不是精确通量。r=2 时 `u*∈P2(K)`，故通量/压力均为机器精度。该解释把“实现正确性”与“预注册目标在宏观 P1 下不可达”分开。\n")
    lines.append("### 4.2 诊断：`poly1` 线性精确解（非替代目标）\n")
    lines.append("在 `nonconvex_l_hanging`、`hanging`、`voronoi_mixed` 上以线性 `u`（u∈P1(K)）做同样边界/阶数检查，r=1 通量与压力均应近机器精度；用于确认耳切/RT/Piola/T 转移/装配实现正确。\n")
    lines.append("| mesh | r | max P L2 (all kinds/boundaries) | max Q L2 | all pass |")
    lines.append("|---|---:|---:|---:|---|")
    diag_rows = out.get("exact_diagnostic_poly1", [])
    for family in ("nonconvex_l_hanging", "hanging", "voronoi_mixed"):
        for r in (1, 2):
            subset = [row for row in diag_rows if row["mesh"] == family and row["r"] == r]
            if subset:
                lines.append(
                    f"| {family} | {r} | {max(row['pressure_l2'] for row in subset):.2e} | "
                    f"{max(row['flux_l2'] for row in subset):.2e} | "
                    f"{all(not row['red'] for row in subset)} |"
                )
    lines.append(
        f"\n诊断 `poly1` 共 {ec.get('diagnostic_poly1_total_rows')} 行，全部通过={ec.get('diagnostic_poly1_all_pass')}；"
        f"最大压力误差 {_fmt_sci(ec.get('diagnostic_poly1_max_pressure_l2'))}，最大通量误差 {_fmt_sci(ec.get('diagnostic_poly1_max_flux_l2'))}。"
        "完整 48 行见 `results.json` 的 `exact_diagnostic_poly1`。\n"
    )
    lines.append("### 4.3 诊断：同一辅助网格上的共形细网格 RT（仅归因）\n")
    lines.append("| r | P pairwise rates | Q pairwise rates | P last3 fit | Q last3 fit |")
    lines.append("|---:|---|---|---:|---:|")
    for row in out.get("diagnostic_conforming_fine_rt", []):
        lines.append(
            f"| {row['r']} | {_fmt_rate_list(row['pressure_pairwise_rates'])} | "
            f"{_fmt_rate_list(row['flux_pairwise_rates'])} | "
            f"{row['pressure_fitted_last3']:.3f} | {row['flux_fitted_last3']:.3f} |"
        )
    lines.append("\n结论：同一辅助三角网格上，细网格 RT 压力与通量均为 r+1；宏观方案的压力也为 r+1，但通量降为 r。差异归因于宏观 `P_r(K)` 压力限制，而非耳切/ RT 实现或辅助网格。\n")

    lines.append("## 5. 守恒、辅助面抵消与变异红灯光\n")
    lines.append("### 5.1 `poly2_aniso` 宏观平衡与任意状态恒等式\n")
    lines.append("| mesh | r | boundary | cell balance | global | harness (assembled load) | arb harness (assembled) | arb global | aux cancel max | aux internal | P0 incidence nonvacuous |")
    lines.append("|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---|")
    for row in out.get("conservation", []):
        lines.append(
            f"| {row['mesh']} | {row['r']} | {row['boundary']} | "
            f"{row['cell_balance_max']:.2e} | {row['global_balance']:.2e} | "
            f"{row['harness_balance_identity']:.2e} | {row['arbitrary_state_harness_identity']:.2e} | "
            f"{row['arbitrary_state_global_identity']:.2e} | "
            f"{row['auxiliary_cancellation_solution']['max_macro_balance_difference']:.2e} | "
            f"{row['auxiliary_cancellation_solution']['auxiliary_internal_face_imbalance_max']:.2e} | "
            f"{row['constant_mode_incidence']['nonvacuous']} |"
        )
    cs = out.get("conservation_summary", {})
    lines.append(
        f"\n守恒汇总：平衡全过={cs.get('solution_macro_balance_all')}，任意状态全过={cs.get('arbitrary_identity_all')}，"
        f"辅助面抵消全过={cs.get('auxiliary_cancellation_all')}，P0 关联审计全过={cs.get('constant_mode_incidence_all')}。"
        "P0 审计逐项检查所有期望的原始面关联项（`n_expected_original_entries`）、辅助内面项与内部矩项；非空检查由 `nonvacuous` 字段验证。"
        "这里的 harness 恒等式采用与方案一致的装配载荷口径（常压力行 `f_macro`）。通用 testkit 的多边形 8 阶口径在匹配的 flux context 下评估（§5.3）：`testkit.check_balance_identity` 本身以无 context 方式调用 `oriented_face_fluxes`，当多个边界划分共享同一解向量时会被明确拒绝（歧义拒绝，拒绝猜测）；单 context 时测试仍直接调用该 harness 辅助函数。poly2 上两种口径一致。\n"
    )
    lines.append("### 5.2 变异红灯光\n")
    for row in out.get("mutations", []):
        lines.append(
            f"- `{row['name']}`: face_id={row['face_id']}（owner cell {row['owner_cell']}, tag={row['boundary_tag']}），"
            f"base max balance={row['base_max_balance']:.2e} → mutated={row['mutated_max_balance']:.2e}，red={row['red']}。"
        )
    lines.append("\n### 5.3 源项求积口径诊断（装配载荷 vs harness 多边形 8 阶）\n")
    lines.append("| mesh | r | problem | cell balance (assembled) | harness testkit default8 (matched context) | gap assembled vs polygon8 | gap assembled vs polygon high |")
    lines.append("|---|---:|---|---:|---:|---:|---:|")
    for row in out.get("conservation_quadrature_convention", []):
        lines.append(
            f"| {row['family']} | {row['r']} | {row['problem']} | "
            f"{row['cell_balance_assembled_load_max']:.2e} | {row['harness_testkit_default8']:.2e} | "
            f"{row['source_gap_assembled_vs_polygon8']:.2e} | {row['source_gap_assembled_vs_polygon_high']:.2e} |"
        )
    lines.append("\n说明：`cell_balance_max` 使用装配宏观载荷（常压力行的 `f_macro=T^T f_fine`，即方案固定辅助三角求积），因此对任意光滑源也达到求解器精度；通用 testkit 的 `cell_balance_from_flux` 默认用多边形 `min_degree=8` 求积（表中在解析出的匹配 context 下评估；直接调用无 context 的 `testkit.check_balance_identity` 在多个同解边界划分缓存时按设计抛出歧义错误）。两者在多项式源（poly2）上完全一致，对非多项式源（trig/smooth）的差异来自求积口径而非守恒缺陷。该差异已如实单列，不做阈值掩盖或方案改动。\n")

    lines.append("## 6. SPD / 核 / 压力 Gram / 内部活性\n")
    lines.append("### 6.1 小网格片谱诊断（原始广义特征值见 `results.json`）\n")
    lines.append("| mesh | r | boundary | W_ff min | W_ff cond | Schur min | Schur second | Schur max | zeros@1e-8max | cond non-zero | M min | Gram block min | T rank | null res | null cos | gauge |")
    lines.append("|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|")
    for row in out.get("spd_checks", []):
        null_res = row.get("neumann_null_vector_residual")
        null_cos = row.get("neumann_null_vector_cosine_to_constant")
        gauge = row.get("neumann_gauge_integral")
        null_cos_text = "-" if null_cos is None else f"{null_cos:.12f}"
        lines.append(
            f"| {row['family']} | {row['r']} | {row['boundary']} | "
            f"{row['W_ff_eigen_min']:.2e} | {row['W_ff_cond']:.1f} | "
            f"{row['generalized_eigen_min']:.2e} | {row['generalized_eigen_second']:.2e} | "
            f"{row['generalized_eigen_max']:.2e} | {row['zero_count_at_1e-8max']} | "
            f"{row['cond_nonzero']:.1f} | {row['pressure_mass_min_eigen']:.2e} | "
            f"{row['pressure_gram_block_min_eigen']:.2e} | {row['T_rank']}/{row['T_ncols']} | "
            f"{_fmt_sci(null_res)} | {null_cos_text} | "
            f"{_fmt_sci(gauge)} |"
        )
    spd = out.get("spd_summary", {})
    lines.append(
        f"\nSPD 汇总：`W_ff` 全正={spd.get('W_ff_positive_all')}；压力质量全正={spd.get('pressure_mass_positive_all')}；"
        f"压力 Gram 块全 SPD={spd.get('pressure_gram_blocks_spd_all')}；T 满列秩={spd.get('T_full_column_rank_all')}；"
        f"Dirichlet/mixed 广义 Schur 正定={spd.get('dirichlet_mixed_positive_all')}；"
        f"纯 Neumann 恰一零模且第二特征值正={spd.get('neumann_one_zero_second_positive_all')}；"
        f"Neumann 零向量为常压力核={spd.get('neumann_null_vector_constant_all')}；gauge 积分≈0={spd.get('neumann_gauge_zero_all')}。"
        "这些是有限小网格诊断，不是网格一致稳定性证明。\n"
    )
    lines.append("### 6.2 最高压力模态扰动（内部活性）\n")
    lines.append("| r | perturbed macro/index | base Q | perturbed Q | flux change L2 | base P | perturbed P | flux changed | exactness destroyed |")
    lines.append("|---:|---|---:|---:|---:|---:|---:|---|---|")
    for row in out.get("internal_activity", []):
        lines.append(
            f"| {row['r']} | cell {row['perturbed_macro_cell']} idx {row['perturbed_pressure_index']} | "
            f"{row['base_flux_l2']:.2e} | {row['perturbed_flux_l2']:.2e} | "
            f"{row['flux_change_l2']:.2e} | {row['base_pressure_l2']:.2e} | "
            f"{row['perturbed_pressure_l2']:.2e} | {row['flux_changed']} | {row['exactness_destroyed']} |"
        )
    ia = out.get("internal_activity_summary", {})
    lines.append(
        f"\n内部活性汇总：通量改变全过={ia.get('flux_changed_all')}；r=2 精确性被破坏={ia.get('r2_exactness_destroyed')}。"
        "r=1 基准本身不精确，最高模态扰动仍显著改变通量（并用于确认压力内部自由度非静默）。\n"
    )

    lines.append("## 7. 收敛报告（按网格分类：网格尺度 h — L2 误差 — H1 误差 — 收敛阶）\n")
    lines.append(
        "- 误差定义：**L2** = 压力 L2 误差 `||p_h-p||_L2`；**H1** = 压力破片 H1 范数 "
        "`sqrt(||p_h-p||_L2^2 + ||grad(p_h-p)||_L2^2)`（原始多边形间压力允许间断；"
        "纯 Neumann 对精确压力作零均值平移，梯度不受常数平移影响）。"
    )
    lines.append("- 网格尺度 `h` = 原多边形最大直径 `h_max`（与 `results.json` 同字段）。")
    lines.append(
        "- **收敛阶**：每层为相对上一层的相邻阶 `log(e_{l-1}/e_l)/log(h_{l-1}/h_l)`；"
        "每组末三点拟合阶列在该网格表末尾。预注册 E1（压力/通量 `r+1`）与通量 L2 诊断单列于 §7.4。"
    )
    lines.append(
        "- 失败/异常/分级层全部保留；不删层、不调参。所有数值见 `results.json` 的 `convergence[*].rows`。\n"
    )

    family_specs = [
        ("hanging", "7.1 `hanging`（粗/细网格悬挂节点；预注册 E1 族）", True),
        ("voronoi_mixed", "7.2 `voronoi_mixed`（混合边数非结构多边形；预注册 E1 族）", True),
        (
            "graded_hanging",
            "7.3 `graded_hanging`（强分级差质量压力测试族；无阶数通过保证）",
            False,
        ),
    ]
    for family, heading, _non_graded in family_specs:
        lines.append(f"### {heading}\n")
        series_list = [s for s in out.get("convergence", []) if s.get("family") == family]
        lines.append("| r | problem | boundary | lv | h | L2 error | L2 order | H1 error | H1 order |")
        lines.append("|---:|---|---|---:|---:|---:|---:|---:|---:|")
        for series in series_list:
            l2_rates = series.get("pressure_pairwise_rates", [])
            h1_rates = series.get("pressure_h1_pairwise_rates", [])
            for idx, row in enumerate(series.get("rows", [])):
                if "error" in row:
                    lines.append(
                        f"| {series['r']} | {series['problem']} | {series['boundary']} | "
                        f"{row.get('level', '-')} | - | ERROR | - | ERROR | - |"
                    )
                    continue
                l2_order = l2_rates[idx - 1] if idx > 0 and idx - 1 < len(l2_rates) else None
                h1_order = h1_rates[idx - 1] if idx > 0 and idx - 1 < len(h1_rates) else None
                lines.append(
                    f"| {series['r']} | {series['problem']} | {series['boundary']} | "
                    f"{row['level']} | {row['h']:.4f} | "
                    f"{_fmt_sci(row.get('pressure_l2'))} | {_fmt_order(l2_order)} | "
                    f"{_fmt_sci(row.get('pressure_h1'))} | {_fmt_order(h1_order)} |"
                )
        lines.append("")
        lines.append("| r | problem | boundary | levels | L2 last3 fit | H1 last3 fit |")
        lines.append("|---:|---|---|---:|---:|---:|")
        for series in series_list:
            lines.append(
                f"| {series['r']} | {series['problem']} | {series['boundary']} | "
                f"{len(series.get('levels', []))} | "
                f"{_fmt_order(series.get('pressure_fitted_last3'))} | "
                f"{_fmt_order(series.get('pressure_h1_fitted_last3'))} |"
            )
        lines.append("")
        if family == "graded_hanging":
            lines.append(
                "强分级下 `d²/A` 与边长比逐层增大，观测阶不保证；丢失/异常速率均如实报告，"
                "未修复网格或加稳定化。质量指标见 §3.1/§3.2 与 §8。\n"
            )

    lines.append("### 7.4 通量 L2 诊断与预注册 E1 对照（保留原预注册目标）\n")
    e1 = out.get("e1_summary", {})
    lines.append(
        f"- 预注册 E1 目标：{e1.get('target')}；压力全过={e1.get('pressure_all_pass')}，"
        f"通量全过={e1.get('flux_all_pass')}。"
    )
    lines.append(
        f"- 通量红行 series：`{e1.get('flux_red_series')}`；压力红行 series：`{e1.get('pressure_red_series')}`。\n"
    )
    lines.append("| family | r | problem | boundary | P L2 last3 fit | P H1 last3 fit | Q L2 last3 fit | E1 pressure | E1 flux | max KKT |")
    lines.append("|---|---:|---|---|---:|---:|---:|---|---|---:|")
    for row in out.get("convergence_summary", []):
        target = row.get("e1_target", {})
        if target.get("applicable") and "pressure" in target:
            pstat = target["pressure"]["status"]
            qstat = target["flux"]["status"]
        elif target.get("applicable"):
            pstat = qstat = target.get("status", "-")
        else:
            pstat = qstat = "not-guaranteed"
        lines.append(
            f"| {row['family']} | {row['r']} | {row['problem']} | {row['boundary']} | "
            f"{_fmt_order(row.get('pressure_fitted_last3'))} | "
            f"{_fmt_order(row.get('pressure_h1_fitted_last3'))} | "
            f"{_fmt_order(row.get('flux_fitted_last3'))} | "
            f"{pstat} | {qstat} | {row['max_kkt_residual']:.2e} |"
        )
    lines.append(
        "\n**红行说明（结果而非调参理由）：** 通量 L2 观测阶为 r（r=1 ~1、r=2 ~2），比预注册 r+1 少一阶；"
        "压力 L2 为 r+1；压力破片 H1 观测阶亦为 r（新增诊断量，非预注册 E1 目标）。"
        "未改网格、未加稳定化、未删除失败层、未做结果依赖调参。"
        "§4.3 共形细网格 RT 诊断给出 r+1/r+1，支持“宏观 P_r(K) 压力限制导致通量降阶”的归因；"
        "这只是数值证据/解释，不是证明。\n"
    )

    lines.append("### 7.5 `nonconvex_l_hanging` 精确补丁（单层；非收敛序列）\n")
    nonconvex_rows = [
        row for row in out.get("exact_tests", []) if row.get("family") == "nonconvex_l_hanging"
    ]
    lines.append(
        "非凸 L 形宏胞 + 两个矩形胞、带共线 T-junction 顶点；单层 `h` 固定，故无收敛阶。"
        "下表给出每种 r/problem 在四种边界划分上的最大 L2 与 H1 误差（原始误差细分见 §4 与 `results.json`）。\n"
    )
    lines.append("| r | problem | h | max L2 error | max H1 error | 收敛阶 |")
    lines.append("|---:|---|---:|---:|---:|---|")
    seen_keys = []
    for row in nonconvex_rows:
        key = (row.get("r"), row.get("problem"))
        if key in seen_keys:
            continue
        seen_keys.append(key)
        subset = [
            item
            for item in nonconvex_rows
            if item.get("r") == key[0] and item.get("problem") == key[1]
        ]
        max_l2 = max(item.get("pressure_l2", float("nan")) for item in subset)
        max_h1 = max(item.get("pressure_h1", float("nan")) for item in subset)
        lines.append(
            f"| {key[0]} | {key[1]} | {subset[0].get('h', float('nan')):.4f} | "
            f"{_fmt_sci(max_l2)} | {_fmt_sci(max_h1)} | - |"
        )
    lines.append("")

    lines.append("## 8. `graded_hanging` 质量指标与压力测试补充\n")
    graded_quality = [
        row for row in out.get("mesh_quality", []) if row.get("family") == "graded_hanging"
    ]
    lines.append("| lv | cells | max d²/A | max edge ratio | min area | max edge |")
    lines.append("|---:|---:|---:|---:|---:|---:|")
    for row in graded_quality:
        q = row["quality"]
        lines.append(
            f"| {row['level']} | {q['n_cells']} | {q['max_diameter2_over_area']:.2f} | "
            f"{q['max_edge_length_ratio']:.2f} | {q['min_area']:.2e} | {q['max_edge_length']:.3f} |"
        )
    patch = out.get("poor_quality", {}).get("nonconvex_hanging_exact_patch", {})
    lines.append(
        f"\n`nonconvex_l_hanging`/`hanging` 精确补丁：r=2 全部通过={patch.get('r2_all_pass')}；"
        f"r=1 通量红行={patch.get('r1_flux_red_rows')}（保留预注册红行）。"
        "分级网格的 h 为最大直径；误差/阶数见 §7.3，质量指标见上表。\n"
    )

    lines.append("## 9. 灵敏度：锁定规则 vs +4 辅助规则（仅诊断）\n")
    lines.append("| mesh | lv | r | problem | rule | P locked | P +4 | Q locked | Q +4 | dP sol L2 | dQ sol L2 | dP face max |")
    lines.append("|---|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|")
    for row in out.get("sensitivity", []):
        lines.append(
            f"| {row['family']} | {row['level']} | {row['r']} | {row['problem']} | "
            f"{row['auxiliary_rule_degree_locked']}→{row['auxiliary_rule_degree_diagnostic']} | "
            f"{row['pressure_l2_locked']:.3e} | {row['pressure_l2_plus4']:.3e} | "
            f"{row['flux_l2_locked']:.3e} | {row['flux_l2_plus4']:.3e} | "
            f"{row['pressure_solution_difference_l2']:.2e} | {row['flux_solution_difference_l2']:.2e} | "
            f"{row['face_total_flux_difference_max']:.2e} |"
        )
    sens = out.get("sensitivity_summary", {})
    lines.append(
        f"\n灵敏度汇总：最大压力解差 L2={_fmt_sci(sens.get('max_pressure_solution_difference_l2'))}，"
        f"最大通量解差 L2={_fmt_sci(sens.get('max_flux_solution_difference_l2'))}；"
        f"多项式源对照最大差 P={_fmt_sci(sens.get('polynomial_control_max_pressure_difference'))}/"
        f"Q={_fmt_sci(sens.get('polynomial_control_max_flux_difference'))}（应近机器精度）；"
        f"创建/使用诊断路径后默认路径最大解差={_fmt_sci(sens.get('default_path_unaffected_max_difference'))}。"
        "`+4` 规则仅由 `quadrature_sensitivity_adapter(degree)` 可达，不能影响默认方案；差异极小（~1e-6 以下）表明锁定规则对光滑源已足够，且未通过选择规则来调参。\n"
    )

    lines.append("## 10. 增量证据与可复现性\n")
    lines.append(f"- 每次完成用例/层/系列均写回 `results.json` 并带 `partial=True`；全部完成后 `partial={out.get('partial')}`。")
    lines.append(f"- 完成 section：`{out.get('completed_sections')}`；错误：`{out.get('errors')}`。")
    lines.append(f"- 命令：`~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-polygon-macro/probe.py`；总运行 {runtime_s:.1f}s。")
    lines.append("- 产物：`results.json`（机器可读）、`report.md`、`verdict-num.json`、`probe.log`。")
    lines.append("- 上下文安全：`solve(system)` 按 system token 恢复对应装配上下文（不在组装多个算例后误用最后一个 context）；残差/守恒辅助函数使用匹配 context；无 context 的 flux/reconstruct 对已解自由度按存解匹配，对同解多边界缓存或任意自由度明确拒绝。")
    lines.append("- 未删除任何失败网格/层/红行；未做结果依赖重调；`quadrature_extra` 已从公开方案构造器移除，仅诊断 helper 保留 `+4`。\n")

    lines.append("## 11. 状态与限制（按 spec §8 区分 (a)–(d)）\n")
    lines.append("- **(a) 旧格式范围拒绝：** `PFRTTriAdapter`、`PFRTQuadAdapter`、`centroid_dual_quad_mesh` 对非协调多边形网格抛出明确 `ValueError`；这是范围控制，不是本候选缺陷。新宏观适配器正常处理这些网格。")
    lines.append("- **(b) 宏观单元数值证据：** 参数为空；r=2 精确性/守恒/SPD/压力阶 r+1；r=1 通量精确性与通量阶 r+1 为预注册红行（目标保持锁定，未为通过而修改）；分级网格/混合 Voronoi 的压力与速率已记录；均为有限 E0/E1 证据。")
    lines.append("- **(c) 辅助三角形实现细节：** 确定性耳切（无 Steiner/容差）、仓库精确参考 RT_r 与 Piola/质量、T 基转移、`B_macro=B_fine T`、辅助内面抵消与边界匹配审计；辅助网格仅承载通量，原始多边形保留压力/守恒中心。")
    lines.append("- **(d) 未测试几何：** 自交/曲面/3D/非流形/零面积、任意一般多边形族未测试；Voronoi 强边比与 graded 强分级仅作压力测试；不声称网格一致 SPD/收敛定理、任意多边形普适定理、条件数界或新颖性。")
    lines.append("- **能量配对口径：** 能量为 `1/2 c^T W c`（辅助物理 RT 质量矩阵之和，无稳定化/罚），单值面总通量为 `q_sigma^0`；不声称 `face_flux=dE/dy`。\n")
    lines.append("## 12. Verdict-num 摘要\n")
    lines.append("```json")
    lines.append(json.dumps(
        {
            "schemeStatus": verdict["schemeStatus"],
            "targetStatus": verdict["targetStatus"],
            "evidenceLevel": verdict["evidenceLevel"],
            "parameterAudit": verdict["parameterAudit"],
            "mainResults": verdict["mainResults"],
            "preRegisteredDeviations": verdict["preRegisteredDeviations"],
        },
        indent=2,
        ensure_ascii=False,
        default=_json_default,
    ))
    lines.append("```\n")
    (HERE / "report.md").write_text("\n".join(lines) + "\n")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
SECTION_ORDER = [
    "parameters",
    "scope_controls",
    "mesh_topology",
    "voronoi_identity",
    "exactness",
    "conservation",
    "spd_kernel",
    "internal_activity",
    "convergence",
    "conforming_fine_diagnostic",
    "poor_quality",
    "sensitivity",
]


def main():
    (HERE / "probe.log").write_text("")
    t_start = time.time()
    spec_hash = hashlib.sha256(SPEC_FILE.read_bytes()).hexdigest()
    out = {
        "spec_id": "pf-rt-polygon-macro-v1",
        "spec_hash": spec_hash,
        "spec_hash_previous": SPEC_HASH_PREVIOUS,
        "contract_id": CONTRACT_ID,
        "degree_scope": [1, 2],
        "mesh_families": ["hanging", "graded_hanging", "voronoi_mixed", "nonconvex_l_hanging"],
        "parameter_registry": [],
        "evidence_classes": {
            "E0": [
                "parameter/constructor audit (empty registry; quadrature_extra rejected)",
                "deterministic ear clipping and topology/ownership/face-map audits",
                "algebraic identities: B_macro=B_fine*T, f_macro=T^T*f_fine, P0 incidence and auxiliary cancellation",
                "poly1 diagnostic exactness (u in P1(K)) near solver precision",
            ],
            "E1": [
                "finite-mesh exactness, conservation, SPD/kernel/Gram diagnostics",
                "observed adjacent convergence rates and last-three fits on hanging/voronoi/graded",
                "graded_hanging stress test (no order guarantee)",
                "locked vs +4 auxiliary quadrature sensitivity diagnostics",
            ],
            "not_claimed": [
                "mesh-uniform SPD/coercivity or convergence theorem",
                "universal arbitrary-polygon theorem",
                "condition-number bound or novelty",
            ],
        },
        "spec": {},
        "parameter_audit": {},
        "scope_controls": [],
        "mesh_quality": [],
        "topology": [],
        "topology_summary": {},
        "voronoi_identity_key_audit": [],
        "exact_tests": [],
        "exact_diagnostic_poly1": [],
        "exact_checks": {},
        "conservation": [],
        "conservation_quadrature_convention": [],
        "conservation_summary": {},
        "mutations": [],
        "spd_checks": [],
        "spd_summary": {},
        "internal_activity": [],
        "internal_activity_summary": {},
        "convergence": [],
        "convergence_summary": [],
        "e1_summary": {},
        "diagnostic_conforming_fine_rt": [],
        "poor_quality": {},
        "sensitivity": [],
        "sensitivity_summary": {},
        "completed_sections": [],
        "errors": [],
        "partial": True,
        "runtime_seconds": None,
    }
    dump_results(out, partial=True)

    def run_section(name, fn):
        t0 = time.time()
        log(f"=== section {name} start ===")
        try:
            fn(out)
            out["completed_sections"].append(
                {"name": name, "status": "ok", "seconds": float(time.time() - t0)}
            )
            log(f"=== section {name} done in {time.time() - t0:.2f}s ===")
        except Exception as exc:  # noqa: BLE001
            _record_error(out, name, exc)
            out["completed_sections"].append(
                {"name": name, "status": "error", "seconds": float(time.time() - t0)}
            )
            log(f"=== section {name} FAILED in {time.time() - t0:.2f}s ===")
        dump_results(out, partial=True)

    run_section("parameters", section_parameters)
    run_section("scope_controls", section_scope_controls)
    run_section("mesh_topology", section_mesh_topology)
    run_section("voronoi_identity", section_voronoi_identity)
    run_section("exactness", section_exactness)
    run_section("conservation", section_conservation)
    run_section("spd_kernel", section_spd_kernel)
    run_section("internal_activity", section_internal_activity)
    run_section("convergence", section_convergence)
    run_section("conforming_fine_diagnostic", section_conforming_fine_diagnostic)
    run_section("poor_quality", section_poor_quality)
    run_section("sensitivity", section_sensitivity)

    runtime_s = time.time() - t_start
    out["runtime_seconds"] = float(runtime_s)
    complete = bool(
        len(out["errors"]) == 0
        and len([s for s in out["completed_sections"] if s["status"] == "ok"]) == len(SECTION_ORDER)
    )
    out["partial"] = not complete
    dump_results(out, partial=out["partial"])

    verdict = build_verdict(out)
    verdict["completeness"] = {
        "partial": bool(out["partial"]),
        "completed_sections": [s["name"] for s in out["completed_sections"] if s["status"] == "ok"],
        "failed_sections": [s["name"] for s in out["completed_sections"] if s["status"] != "ok"],
        "errors": len(out.get("errors", [])),
    }
    out["verdict"] = verdict
    (HERE / "verdict-num.json").write_text(
        json.dumps(verdict, indent=2, ensure_ascii=False, default=_json_default) + "\n"
    )
    write_report(out, verdict, spec_hash, runtime_s)
    out["report_written"] = True
    dump_results(out, partial=out["partial"])
    log(f"total runtime {runtime_s:.1f}s; partial={out['partial']}; errors={len(out.get('errors', []))}")
    if out["partial"]:
        log("PROBE INCOMPLETE: see errors/section statuses; results are partial evidence only")
    else:
        log("PROBE COMPLETE: all pre-registered sections finished; red target rows retained")


if __name__ == "__main__":
    main()
