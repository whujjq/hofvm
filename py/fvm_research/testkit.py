"""Generic test-kit helpers consuming the common contract adapters.

Candidate-specific code belongs in a narrow adapter; these functions are shared
so that every candidate runs the same checks (README §5–§6).
"""

from __future__ import annotations

from typing import Iterable

import numpy as np

from .meshes import MeshData
from .problems import BoundaryCondition, ProblemCase
from .quadrature import (
    integrate_edge,
    moment_matrix_rank,
    polygon_area,
    polygon_quadrature,
    triangle_rule,
)
from .schemes import (
    CellMomentCapability,
    EnergyCapability,
    SchemeAdapter,
)


# ---------------------------------------------------------------------------
# Rates
# ---------------------------------------------------------------------------
def pairwise_rates(hs: Iterable[float], errors: Iterable[float]) -> list:
    hs = list(map(float, hs))
    errors = list(map(float, errors))
    out = []
    for i in range(len(hs) - 1):
        if errors[i] <= 0.0 or errors[i + 1] <= 0.0:
            out.append(float("nan"))
        else:
            out.append(float(np.log(errors[i] / errors[i + 1]) / np.log(hs[i] / hs[i + 1])))
    return out


def fitted_order(
    hs: Iterable[float], errors: Iterable[float], fit_points: int | None = None
) -> float:
    hs = np.asarray(list(hs), dtype=float)
    errors = np.asarray(list(errors), dtype=float)
    if fit_points is not None:
        hs = hs[-fit_points:]
        errors = errors[-fit_points:]
    if len(hs) < 2 or np.any(errors <= 0.0):
        return float("nan")
    slope = np.polyfit(np.log(hs), np.log(errors), 1)[0]
    return float(slope)


def rate_verdict(
    hs: Iterable[float],
    error_history: dict,
    expected: dict,
    tolerance: float = 0.25,
    fit_points: int = 3,
) -> dict:
    """Evaluate pre-registered order expectations on a per-quantity error history."""
    hs = list(map(float, hs))
    out = {}
    for qty, exp in expected.items():
        if qty not in error_history:
            out[qty] = {"status": "missing", "expected": float(exp)}
            continue
        errs = list(map(float, error_history[qty]))
        rates = pairwise_rates(hs, errs)
        fitted = fitted_order(hs, errs, fit_points=fit_points)
        decreasing = bool(
            len(errs) >= 2
            and np.all(np.diff(errs) < 0.0)
            and np.all(np.isfinite(errs))
            and errs[-1] > 0.0
        )
        within = bool(np.isfinite(fitted) and abs(fitted - float(exp)) <= tolerance)
        out[qty] = {
            "expected": float(exp),
            "fitted": fitted,
            "pairwise_rates": rates,
            "decreasing": decreasing,
            "within_tolerance": within,
            "status": "pass" if (decreasing and within) else "fail",
        }
    return out


# ---------------------------------------------------------------------------
# Discrete loads, boundary data and exact-flux integrals
# ---------------------------------------------------------------------------
def cell_source_integrals(mesh: MeshData, problem: ProblemCase, min_degree: int = 8) -> np.ndarray:
    out = np.zeros(mesh.n_cells)
    for cid in range(mesh.n_cells):
        pts, wts = polygon_quadrature(mesh.cell_vertices(cid), min_degree)
        out[cid] = float(np.sum(wts * np.array([problem.source(p) for p in pts])))
    return out


def total_source_integral(mesh: MeshData, problem: ProblemCase, min_degree: int = 8) -> float:
    return float(np.sum(cell_source_integrals(mesh, problem, min_degree)))


def exact_face_flux_integrals(
    mesh: MeshData, problem: ProblemCase, min_degree: int = 8
) -> np.ndarray:
    """Exact total flux ``int_sigma q . n_face`` in the canonical face orientation."""
    out = np.zeros(mesh.n_faces)
    npts = max(2, (min_degree + 1) // 2 + 1)
    for f in mesh.faces:
        a = mesh.vertices[f.a]
        b = mesh.vertices[f.b]
        normal = f.normal
        out[f.id] = integrate_edge(
            a, b, lambda x, n=normal: float(np.dot(problem.flux(x), n)), n_points=npts
        )
    return out


def neumann_boundary_loads(
    mesh: MeshData, problem: ProblemCase, min_degree: int = 8
) -> np.ndarray:
    """Per-face ``int_sigma g_N ds`` on Gamma_N, zero elsewhere.

    Note the weak-form sign: since ``g_N = q . n = -Lambda grad u . n``, the
    Neumann term on the right-hand side of the weak form is
    ``-int_{Gamma_N} g_N v ds``; use :func:`neumann_weak_form_load` for that.
    """
    out = np.zeros(mesh.n_faces)
    npts = max(2, (min_degree + 1) // 2 + 1)
    for f in mesh.faces:
        if not f.is_boundary:
            continue
        side = f.boundary_tag
        if problem.boundary.kind(side) != "N":
            continue
        n_out = f.boundary_outward_normal
        out[f.id] = integrate_edge(
            mesh.vertices[f.a],
            mesh.vertices[f.b],
            lambda x, n=n_out: problem.gN(x, n),
            n_points=npts,
        )
    return out


def neumann_weak_form_load(
    mesh: MeshData, problem: ProblemCase, min_degree: int = 8
) -> np.ndarray:
    """Per-face weak-form Neumann term ``-int_sigma g_N ds`` on Gamma_N."""
    return -neumann_boundary_loads(mesh, problem, min_degree)


def boundary_geometry_integrals(
    mesh: MeshData, problem: ProblemCase
) -> dict:
    """Exact geometric totals of boundary faces per side and boundary type."""
    out = {side: {"D": 0.0, "N": 0.0} for side in ("left", "right", "bottom", "top")}
    for f in mesh.faces:
        if f.is_boundary:
            out[f.boundary_tag][problem.boundary.kind(f.boundary_tag)] += f.length
    return out


# ---------------------------------------------------------------------------
# Operator / balance / conservation checks
# ---------------------------------------------------------------------------
def check_symmetry(system) -> float:
    """Return ``max |A - A^T|`` inferred from the sparse/dense matrix."""
    A = system.matrix
    if hasattr(A, "toarray"):
        A = A.toarray()
    A = np.asarray(A, dtype=float)
    return float(np.max(np.abs(A - A.T))) if A.size else 0.0


def cell_balance_from_flux(
    mesh: MeshData, flux: np.ndarray, problem: ProblemCase, min_degree: int = 8
) -> np.ndarray:
    """Recompute cell balances from the canonical flux vector and source integrals."""
    if np.shape(flux) != (mesh.n_faces,):
        raise ValueError(f"flux vector has shape {np.shape(flux)}, expected ({mesh.n_faces},)")
    src = cell_source_integrals(mesh, problem, min_degree)
    out = np.zeros(mesh.n_cells)
    for cid in range(mesh.n_cells):
        out[cid] = sum(sign * float(flux[fid]) for fid, sign in mesh.cell_faces[cid]) - src[cid]
    return out


def check_balance_identity(
    mesh: MeshData,
    adapter: SchemeAdapter,
    dofs: np.ndarray,
    problem: ProblemCase,
    min_degree: int = 8,
) -> float:
    """Max discrepancy between ``adapter.cell_residuals`` and the flux-sum-minus-source identity."""
    boundary = problem.boundary
    res = np.asarray(adapter.cell_residuals(mesh, dofs, problem, boundary), dtype=float)
    flux = np.asarray(adapter.oriented_face_fluxes(mesh, dofs), dtype=float)
    expected = cell_balance_from_flux(mesh, flux, problem, min_degree)
    if res.shape != expected.shape:
        raise ValueError(f"residual shape {res.shape} != cell count {expected.shape}")
    return float(np.max(np.abs(res - expected)))


def global_conservation_defect(
    mesh: MeshData, flux: np.ndarray, problem: ProblemCase, min_degree: int = 8
) -> float:
    """``sum_boundary s F - int_Omega f`` (equals sum of cell balance residuals)."""
    flux = np.asarray(flux, dtype=float)
    total = -total_source_integral(mesh, problem, min_degree)
    for f in mesh.faces:
        if f.is_boundary:
            total += float(f.cells[0][1]) * flux[f.id]
    return float(total)


def check_energy_gradient(
    adapter: SchemeAdapter,
    mesh: MeshData,
    dofs: np.ndarray,
    problem: ProblemCase,
    indices: Iterable[int] | None = None,
    eps: float = 1e-6,
) -> dict:
    """Finite-difference check of ``energy_gradient`` against ``discrete_energy``."""
    if not isinstance(adapter, EnergyCapability):
        raise TypeError("adapter does not declare EnergyCapability")
    if not isinstance(adapter, SchemeAdapter):
        raise TypeError("adapter must also be a SchemeAdapter")
    boundary = problem.boundary
    dofs = np.asarray(dofs, dtype=float)
    grad = np.asarray(adapter.energy_gradient(mesh, dofs, problem, boundary), dtype=float)
    if grad.shape != dofs.shape:
        raise ValueError(f"gradient shape {grad.shape} != dof shape {dofs.shape}")
    idx = list(range(len(dofs))) if indices is None else list(indices)
    max_abs = 0.0
    max_rel = 0.0
    for i in idx:
        e = np.zeros_like(dofs)
        e[i] = 1.0
        ep = adapter.discrete_energy(mesh, dofs + eps * e, problem, boundary)
        em = adapter.discrete_energy(mesh, dofs - eps * e, problem, boundary)
        fd = (float(ep) - float(em)) / (2.0 * eps)
        diff = abs(fd - float(grad[i]))
        max_abs = max(max_abs, diff)
        max_rel = max(max_rel, diff / max(1.0, abs(fd), abs(float(grad[i]))))
    return {"max_abs": float(max_abs), "max_rel": float(max_rel), "n_checked": len(idx)}


def check_moment_activity(
    adapter: SchemeAdapter,
    mesh: MeshData,
    problem: ProblemCase,
    base_dofs: np.ndarray,
    delta: float = 1e-2,
    rel_tol: float = 1e-10,
) -> dict:
    """Perturb each cell-moment DOF (mean untouched) and require a response.

    The response is measured by cell residuals, plus discrete energy when the
    adapter declares ``EnergyCapability``.
    """
    if not isinstance(adapter, CellMomentCapability):
        raise TypeError("adapter does not declare CellMomentCapability")
    if not isinstance(adapter, SchemeAdapter):
        raise TypeError("adapter must also be a SchemeAdapter")
    boundary = problem.boundary
    base = np.asarray(base_dofs, dtype=float)
    base_res = np.asarray(adapter.cell_residuals(mesh, base, problem, boundary), dtype=float)
    energy_cap = isinstance(adapter, EnergyCapability)
    base_energy = (
        float(adapter.discrete_energy(mesh, base, problem, boundary)) if energy_cap else 0.0
    )
    moment_indices = list(adapter.moment_dof_indices(mesh))
    inactive = []
    min_res = float("inf")
    min_energy = float("inf")
    for idx in moment_indices:
        if idx in set(adapter.mean_dof_indices(mesh)):
            raise ValueError(f"index {idx} is both mean and moment DOF")
        pert = base.copy()
        pert[idx] += delta
        res = np.asarray(adapter.cell_residuals(mesh, pert, problem, boundary), dtype=float)
        d_res = float(np.max(np.abs(res - base_res)))
        d_en = (
            abs(float(adapter.discrete_energy(mesh, pert, problem, boundary)) - base_energy)
            if energy_cap
            else 0.0
        )
        min_res = min(min_res, d_res)
        min_energy = min(min_energy, d_en) if energy_cap else min_energy
        scale_r = max(1.0, float(np.max(np.abs(base_res))))
        scale_e = max(1.0, abs(base_energy))
        if d_res <= rel_tol * scale_r and d_en <= rel_tol * scale_e:
            inactive.append(int(idx))
    return {
        "n_moments": len(moment_indices),
        "inactive": inactive,
        "min_residual_change": min_res if moment_indices else None,
        "min_energy_change": (min_energy if (energy_cap and moment_indices) else None),
        "active_all": len(inactive) == 0,
    }


# ---------------------------------------------------------------------------
# Error norms
# ---------------------------------------------------------------------------
def l2_error(
    mesh: MeshData, adapter: SchemeAdapter, dofs: np.ndarray, problem: ProblemCase, min_degree: int = 8
) -> float:
    total = 0.0
    for cid in range(mesh.n_cells):
        verts = mesh.cell_vertices(cid)
        pts, wts = polygon_quadrature(verts, min_degree)
        vals = np.asarray(adapter.reconstruct(mesh, dofs, pts), dtype=float)
        exact = np.array([problem.u(p) for p in pts], dtype=float)
        total += float(np.sum(wts * (vals - exact) ** 2))
    return float(np.sqrt(total))


def cell_mean_errors(
    mesh: MeshData, adapter: SchemeAdapter, dofs: np.ndarray, problem: ProblemCase, min_degree: int = 8
) -> np.ndarray:
    out = np.zeros(mesh.n_cells)
    for cid in range(mesh.n_cells):
        verts = mesh.cell_vertices(cid)
        area = abs(polygon_area(verts))
        pts, wts = polygon_quadrature(verts, min_degree)
        vals = np.asarray(adapter.reconstruct(mesh, dofs, pts), dtype=float)
        exact = np.array([problem.u(p) for p in pts], dtype=float)
        out[cid] = float(np.sum(wts * (vals - exact)) / area)
    return out


def face_flux_error(
    mesh: MeshData,
    flux: np.ndarray,
    problem: ProblemCase,
    min_degree: int = 8,
) -> float:
    """Face-normal flux L2 error using piecewise-constant flux ``F_sigma/|sigma|``."""
    flux = np.asarray(flux, dtype=float)
    exact = exact_face_flux_integrals(mesh, problem, min_degree)
    diff = flux - exact
    return float(np.sqrt(np.sum(diff * diff / np.array([f.length for f in mesh.faces]))))


# ---------------------------------------------------------------------------
# D0 polynomial unisolvence
# ---------------------------------------------------------------------------
def polynomial_unisolvence_mesh(
    mesh: MeshData, degree: int, min_degree: int | None = None
) -> dict:
    ranks = []
    expected = None
    ratios = []
    for cid in range(mesh.n_cells):
        r, n, sv = moment_matrix_rank(mesh.cell_vertices(cid), degree, min_degree)
        ranks.append(r)
        expected = n
        if len(sv) and sv[0] > 0:
            ratios.append(float(sv[-1] / sv[0]))
    return {
        "degree": int(degree),
        "expected_per_cell": expected,
        "min_rank": int(min(ranks)),
        "all_full": bool(all(r == expected for r in ranks)),
        "min_singular_ratio": float(min(ratios)) if ratios else None,
    }


# ---------------------------------------------------------------------------
# Misc helpers
# ---------------------------------------------------------------------------
def triangle_rule_points(degree: int):
    """Convenience wrapper around the reference triangle rule."""
    return triangle_rule(degree)
