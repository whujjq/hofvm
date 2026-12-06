"""Verification, convergence, and L1.5 operator diagnostics for `fvm_lab`.

Created by Gemini (2026-12-06) as part of the `fvm_lab` scheme-design toolkit.
"""
from __future__ import annotations

import math
import time
import numpy as np

from .quadrature import cell_average, poly_integral
from .scheme import FVMScheme, SchemeConfig


def l2_error_reconstruction(scheme: FVMScheme, rec: np.ndarray, problem) -> float:
    mesh = scheme.mesh
    q_deg = max(6, 2 * scheme.basis.degree + 2)
    s = 0.0
    for k in range(mesh.nc):
        s += poly_integral(
            mesh, k, lambda x, kk=k: (problem.u(x) - scheme.eval_reconstruction(rec, kk, x)) ** 2,
            min_degree=q_deg,
        )
    return float(math.sqrt(max(0.0, s)))


def l2_error_average(scheme: FVMScheme, u: np.ndarray, problem) -> float:
    mesh = scheme.mesh
    q_deg = max(5, 2 * scheme.basis.degree)
    s = 0.0
    for k in range(mesh.nc):
        ubar = cell_average(mesh, k, problem.u, min_degree=q_deg)
        s += mesh.areas[k] * (u[k] - ubar) ** 2
    return float(math.sqrt(max(0.0, s)))


def h1_error_broken(scheme: FVMScheme, rec: np.ndarray, problem) -> float:
    mesh = scheme.mesh
    q_deg = max(5, 2 * scheme.basis.degree)
    s = 0.0
    for k in range(mesh.nc):
        def sq_grad(x, kk=k):
            e = problem.grad_u(x) - scheme.eval_gradient(rec, kk, x)
            return float(e @ e)
        s += poly_integral(mesh, k, sq_grad, min_degree=q_deg)
    return float(math.sqrt(max(0.0, s)))


def check_redlights(scheme: FVMScheme, problem) -> dict[str, object]:
    """Run structural redlight checks (reproduction, antisymmetry, residuals, rank)."""
    mesh = scheme.mesh
    u = scheme.solve(problem)
    scale = max(1.0, float(np.abs(u).max()))
    q_deg = max(5, 2 * scheme.basis.degree)

    # A1 reproduction (only meaningful when problem degree <= active recovery degree)
    a1_err = float("nan")
    a1_pass = None
    if problem.poly_degree is not None and problem.poly_degree <= scheme.rec.active_degree:
        a1_err = max(abs(u[k] - cell_average(mesh, k, problem.u, min_degree=q_deg)) for k in range(mesh.nc))
        a1_pass = a1_err < 1e-9

    # A2 face antisymmetry
    worst_a2 = 0.0
    for _, _, _, FK, FL in scheme.face_fluxes(u, problem):
        if FL is not None:
            worst_a2 = max(worst_a2, abs(FK + FL))
    a2_scaled = worst_a2 / scale

    # A3l local & A3g global residuals
    r = scheme.A @ u - scheme.rhs(problem)
    a3l = float(np.abs(r).max()) / scale
    a3g = float(abs(r.sum())) / scale

    # A4 recovery conditioning
    smin_rel = float(scheme.rec.smin_rel.min())
    max_cond_rec = float(scheme.rec.cond_A.max())
    expanded = int((scheme.rec.rings_used > 1).sum())

    return {
        "scheme": scheme.config.name,
        "problem": problem.name,
        "nc": mesh.nc,
        "A1_err": a1_err,
        "A1_pass": a1_pass,
        "A2_antisym": a2_scaled,
        "A2_pass": a2_scaled < 1e-12,
        "A3l_local": a3l,
        "A3l_pass": a3l < 1e-10,
        "A3g_global": a3g,
        "A3g_pass": a3g < 1e-10,
        "A4_smin_rel": smin_rel,
        "A4_rec_cond_max": max_cond_rec,
        "A4_expanded": expanded,
        "A4_pass": smin_rel > scheme.rec.tol,
    }


def diagnose_operator(scheme: FVMScheme, problem) -> dict[str, float | int | str]:
    """L1.5 operator spectral, non-normality, coercivity, and residual-amplification metrics."""
    mesh = scheme.mesh
    A = scheme.A.toarray().astype(float)
    AtA = A.T @ A
    normA = float(np.linalg.norm(A, "fro"))
    sym_defect = float(np.linalg.norm(A - A.T, "fro")) / max(normA, 1e-300)
    norm_defect = float(np.linalg.norm(AtA - A @ A.T, "fro")) / max(float(np.linalg.norm(AtA, "fro")), 1e-300)
    sv = np.linalg.svd(A, compute_uv=False)
    smax, smin = float(sv[0]), float(sv[-1])

    # Coercivity indicator: smallest eigenvalue of symmetric part 0.5*(A + A^T)
    Asym = 0.5 * (A + A.T)
    sym_eigs = np.linalg.eigvalsh(Asym)
    sym_lmin = float(sym_eigs[0])

    # Weighted L2 coercivity indicator (with respect to cell-area inner product D^{-1/2} Asym D^{-1/2})
    inv_sqrt_area = 1.0 / np.sqrt(mesh.areas)
    Asym_l2 = (inv_sqrt_area[:, None] * Asym) * inv_sqrt_area[None, :]
    l2_sym_lmin = float(np.linalg.eigvalsh(Asym_l2)[0])

    u = scheme.solve(problem)
    q_deg = max(5, 2 * scheme.basis.degree)
    ubar = np.array([cell_average(mesh, k, problem.u, min_degree=q_deg) for k in range(mesh.nc)], dtype=float)
    r = scheme.A @ ubar - scheme.rhs(problem)
    e = u - ubar
    residual_l2 = float(math.sqrt(float(np.sum(mesh.areas * r * r))))
    error_l2avg = float(math.sqrt(float(np.sum(mesh.areas * e * e))))
    nnz_mean = float(scheme.A.nnz) / mesh.nc

    return {
        "scheme": scheme.config.name,
        "nc": mesh.nc,
        "nnz_per_row": nnz_mean,
        "symmetry_defect": sym_defect,
        "normality_defect": norm_defect,
        "sym_lambda_min": sym_lmin,
        "l2_sym_lambda_min": l2_sym_lmin,
        "sigma_min": smin,
        "sigma_max": smax,
        "condition": smax / max(smin, 1e-300),
        "residual_l2": residual_l2,
        "error_l2avg": error_l2avg,
        "error_over_residual": error_l2avg / max(residual_l2, 1e-300),
    }


def run_convergence(
    config: SchemeConfig,
    mesh_fn,
    problem,
    levels: list[int],
) -> list[dict[str, float | int | str]]:
    """Run multi-level convergence study and annotate empirical rates."""
    rows: list[dict[str, float | int | str]] = []
    for n in levels:
        t0 = time.time()
        mesh = mesh_fn(n)
        scheme = FVMScheme(mesh, problem.Lam, config)
        u = scheme.solve(problem)
        dt = time.time() - t0
        rec = scheme.recover(u)
        A = scheme.A.tocsr()
        nnz_row_mean = float(A.nnz) / mesh.nc
        nnz_row_max = int(np.diff(A.indptr).max())
        rows.append({
            "scheme": config.name,
            "n": n,
            "nc": mesh.nc,
            "h": 1.0 / n,
            "L2_recon": l2_error_reconstruction(scheme, rec, problem),
            "L2_avg": l2_error_average(scheme, u, problem),
            "H1_broken": h1_error_broken(scheme, rec, problem),
            "smin_rel": float(scheme.rec.smin_rel.min()),
            "nnz_mean": nnz_row_mean,
            "nnz_max": nnz_row_max,
            "time_s": dt,
        })

    for idx, row in enumerate(rows):
        if idx == 0:
            row["rate_L2"] = float("nan")
            row["rate_avg"] = float("nan")
            row["rate_H1"] = float("nan")
        else:
            prev = rows[idx - 1]
            denom = math.log(float(prev["h"]) / float(row["h"]))
            for key, rkey in (("L2_recon", "rate_L2"), ("L2_avg", "rate_avg"), ("H1_broken", "rate_H1")):
                if float(prev[key]) > 0 and float(row[key]) > 0:
                    row[rkey] = math.log(float(prev[key]) / float(row[key])) / denom
                else:
                    row[rkey] = float("nan")
    return rows


def compare_schemes(
    configs: list[SchemeConfig],
    mesh_fn,
    problem,
    levels: list[int],
) -> dict[str, list[dict[str, float | int | str]]]:
    """Run convergence studies across multiple schemes on the same mesh and problem."""
    return {cfg.name: run_convergence(cfg, mesh_fn, problem, levels) for cfg in configs}
