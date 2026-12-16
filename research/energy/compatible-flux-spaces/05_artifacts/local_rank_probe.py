#!/usr/bin/env python3
"""Exact local-space algebra and bounded numerical diagnostics for
compatible local flux spaces on convex polygons.

Run from the repository root:

    ~/miniconda3/envs/py312/bin/python \
        research/energy/compatible-flux-spaces/05_artifacts/local_rank_probe.py

This script is self-contained apart from read-only imports of the existing
reference RT construction (``probe/energy/divmatch-rt/probe.py``) and the two
existing adapters ``PFRTTriAdapter`` / ``PFRTQuadAdapter``.  It does not modify
any existing implementation.

Evidence classes:
  E0: exact rational ranks, exact matrices, exact Sylvester (leading principal
      minor) SPD certificates, exact consistency identities.
  E1: floating-point eigenvalues/condition numbers and solver-based
      manufactured-solution errors.  E1 eigenvalues are conditioning
      diagnostics only and are NOT used as an SPD proof.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import sys
import time
import traceback
from pathlib import Path

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "py"))

X, Y, T = sp.symbols("x y t")
XI, ETA = sp.symbols("xi eta")


# ---------------------------------------------------------------------------
# exact polygon integration
# ---------------------------------------------------------------------------
def rat(x):
    return sp.Rational(str(x)) if not isinstance(x, sp.Basic) else x


def make_polygon(raw):
    poly = [tuple(rat(c) for c in v) for v in raw]
    # require CCW strictly convex rational polygon
    n = len(poly)
    for i in range(n):
        a = poly[i]
        b = poly[(i + 1) % n]
        c = poly[(i + 2) % n]
        cross = (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0])
        if cross <= 0:
            raise ValueError(f"polygon is not strictly CCW convex: {raw}")
    return poly


class PolygonIntegrator:
    def __init__(self, poly):
        self.poly = poly
        self.v0 = poly[0]
        self.cache = {}

    def monomial(self, a, b):
        key = (int(a), int(b))
        if key in self.cache:
            return self.cache[key]
        total = sp.Integer(0)
        for i in range(1, len(self.poly) - 1):
            v1, v2 = self.poly[i], self.poly[i + 1]
            j00, j01 = v1[0] - self.v0[0], v2[0] - self.v0[0]
            j10, j11 = v1[1] - self.v0[1], v2[1] - self.v0[1]
            detj = j00 * j11 - j01 * j10
            x = self.v0[0] + j00 * XI + j01 * ETA
            y = self.v0[1] + j10 * XI + j11 * ETA
            expr = sp.expand(x ** key[0] * y ** key[1])
            p = sp.Poly(expr, XI, ETA)
            val = sp.Integer(0)
            for (ia, ib), c in p.terms():
                val += c * sp.factorial(ia) * sp.factorial(ib) / sp.factorial(
                    ia + ib + 2
                )
            total += detj * val
        total = sp.simplify(total)
        self.cache[key] = total
        return total

    def poly_expr(self, expr):
        p = sp.Poly(sp.expand(expr), X, Y)
        return sum(c * self.monomial(a, b) for (a, b), c in p.terms())


def integrate_t(expr):
    p = sp.Poly(sp.expand(expr), T)
    out = sp.Integer(0)
    for (power,), coeff in p.terms():
        out += coeff / sp.Integer(power + 1)
    return sp.simplify(out)


def edge_data(poly):
    out = []
    n = len(poly)
    for i in range(n):
        a, b = poly[i], poly[(i + 1) % n]
        dx, dy = b[0] - a[0], b[1] - a[1]
        # CCW polygon: unnormalized outward normal
        out.append((a, b, dx, dy, dy, -dx))
    return out


# ---------------------------------------------------------------------------
# candidate polynomial flux spaces V_r = (P_r)^2 + x H_r
# ---------------------------------------------------------------------------
def basis_vr(r):
    mon = []
    for total in range(r + 1):
        for a in range(total + 1):
            mon.append((a, total - a))
    vecs = []
    for a, b in mon:
        vecs.append((X ** a * Y ** b, sp.Integer(0)))
    for a, b in mon:
        vecs.append((sp.Integer(0), X ** a * Y ** b))
    for a in range(r + 1):
        b = r - a
        p = X ** a * Y ** b
        vecs.append((X * p, Y * p))
    return vecs, mon


def basis_tensor_rt1():
    vecs = []
    mon_x = [(a, b) for a in range(3) for b in range(2)]  # deg_a<=2, deg_b<=1
    mon_y = [(a, b) for a in range(2) for b in range(3)]  # deg_a<=1, deg_b<=2
    for a, b in mon_x:
        vecs.append((X ** a * Y ** b, sp.Integer(0)))
    for a, b in mon_y:
        vecs.append((sp.Integer(0), X ** a * Y ** b))
    return vecs, [(a, b) for a in range(2) for b in range(2)]


def face_moment_rows(poly, vecs, r):
    rows = []
    for a, b, dx, dy, nx, ny in edge_data(poly):
        xt, yt = a[0] + dx * T, a[1] + dy * T
        for l in range(r + 1):
            leg = sp.legendre(l, 2 * T - 1)
            row = []
            for vx, vy in vecs:
                nflux = nx * vx.subs({X: xt, Y: yt}) + ny * vy.subs(
                    {X: xt, Y: yt}
                )
                row.append(integrate_t(nflux * leg))
            rows.append(row)
    return sp.Matrix(rows)


def interior_moment_rows(poly, vecs, r, kind="total"):
    """Cell-interior flux moments used by the repository RT reference:
    component x against x^a y^b with a+b <= r-1, then component y.
    For tensor RT_1 quad use the adapter's exact interior_mons instead.
    """
    integ = PolygonIntegrator(poly)
    rows = []
    if kind == "total":
        mons = [(a, b) for total in range(r) for a in range(total + 1)
                for b in [total - a]]
        specs = [(a, b, comp) for comp in (0, 1) for (a, b) in mons]
    else:
        # quad tensor RT_1: x-comp (a,b)=(0,0),(0,1); y-comp (0,0),(1,0)
        specs = [(0, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1)]
    for a, b, comp in specs:
        row = []
        for vx, vy in vecs:
            f = vx if comp == 0 else vy
            row.append(integ.poly_expr(f * X ** a * Y ** b))
        rows.append(row)
    return sp.Matrix(rows)


def div_rows(vecs, mon):
    cols = []
    for vx, vy in vecs:
        div = sp.diff(vx, X) + sp.diff(vy, Y)
        p = sp.Poly(sp.expand(div), X, Y)
        cols.append([p.coeff_monomial(X ** a * Y ** b) for a, b in mon])
    return sp.Matrix(cols).T


def exact_rank(M):
    return int(sp.Matrix(M).rank())


def candidate_exact(poly, r):
    vecs, mon = basis_vr(r)
    F = face_moment_rows(poly, vecs, r)
    I = interior_moment_rows(poly, vecs, r, "total")
    D = div_rows(vecs, mon)
    rF = exact_rank(F)
    rI = exact_rank(I)
    rFull = exact_rank(F.col_join(I))
    rD = exact_rank(D)
    dim = len(vecs)
    return {
        "family": "V_r=(P_r)^2+xH_r",
        "r": r,
        "n_vertices": len(poly),
        "dim_space": dim,
        "face_functionals": int(F.rows),
        "interior_functionals": int(I.rows),
        "rank_boundary_trace": rF,
        "interior_kernel_dim": dim - rF,
        "rank_interior_only": rI,
        "full_dof_matrix_rank": rFull,
        "rank_divergence": rD,
        "dim_P_r": len(mon),
        "face_unisolvent": bool(rF == F.rows),
        "full_dof_square": bool(rFull == dim),
        "div_surjective_onto_Pr": bool(rD == len(mon)),
    }


def tensor_rt1_quad_exact(poly):
    vecs, qmons = basis_tensor_rt1()
    F = face_moment_rows(poly, vecs, 1)
    I = interior_moment_rows(poly, vecs, 1, "tensor")
    D = div_rows(vecs, qmons)
    dim = len(vecs)
    rF = exact_rank(F)
    rFull = exact_rank(F.col_join(I))
    rD = exact_rank(D)
    return {
        "family": "tensor RT_1(Q)=Q_{2,1}xQ_{1,2}",
        "r": 1,
        "n_vertices": len(poly),
        "dim_space": dim,
        "face_functionals": int(F.rows),
        "interior_functionals": int(I.rows),
        "rank_boundary_trace": rF,
        "interior_kernel_dim": dim - rF,
        "full_dof_matrix_rank": rFull,
        "rank_divergence": rD,
        "dim_Q_1_1": len(qmons),
        "face_unisolvent": bool(rF == F.rows),
        "full_dof_square": bool(rFull == dim),
        "div_surjective_onto_Q11": bool(rD == len(qmons)),
    }


# ---------------------------------------------------------------------------
# MFD r=1 local construction (Gyrya-Lipnikov-Manzini 2016)
# ---------------------------------------------------------------------------
def spd_exact(M):
    if M != M.T:
        return False, "not symmetric"
    n = M.shape[0]
    for k in range(1, n + 1):
        d = sp.simplify(M[:k, :k].det())
        if not (d > 0):
            return False, f"leading principal minor {k} is not positive"
    return True, "all leading principal minors > 0"


def mfd_local_r1(poly, polygon_name="polygon"):
    integ = PolygonIntegrator(poly)
    area = integ.monomial(0, 0)
    edges = edge_data(poly)
    n_edges = len(edges)
    r = 1
    n_face_local = r + 2  # 3 face moments per edge (degree <= 2)
    n_scalar = (r + 1) * (r + 2) // 2  # dim P_1 = 3

    def int_poly(expr):
        return integ.poly_expr(expr)

    cx = sp.simplify(int_poly(X) / area)
    cy = sp.simplify(int_poly(Y) / area)
    phi0 = sp.Integer(1)
    phi1 = X - cx
    g1 = sp.simplify(int_poly(phi1 ** 2))
    raw2 = Y - cy
    c21 = sp.simplify(int_poly(raw2 * phi1) / g1)
    phi2 = sp.expand(raw2 - c21 * phi1)
    phis = [phi0, phi1, phi2]
    grams = [sp.simplify(int_poly(ph ** 2)) for ph in phis]
    grads = [(sp.diff(ph, X), sp.diff(ph, Y)) for ph in phis]
    duals = [sp.simplify(area * ph / g) for ph, g in zip(phis, grams)]

    legs = [sp.legendre(l, 2 * T - 1) for l in range(n_face_local)]
    n_face_dofs = n_edges * n_face_local
    n_cell_flux = n_scalar - 1
    dim_x = n_face_dofs + n_cell_flux

    def fidx(e, l):
        return e * n_face_local + l

    # discrete divergence: (DIV v)_i = (1/|E|)[-int v.grad phi_i + sum_e int (n.v) phi_i]
    div_mat = sp.zeros(n_scalar, dim_x)
    for e, (a, b, dx, dy, nx, ny) in enumerate(edges):
        xt, yt = a[0] + dx * T, a[1] + dy * T
        for l in range(n_face_local):
            ghat = (2 * l + 1) * legs[l]
            for i, ph in enumerate(phis):
                val = integrate_t(ghat * ph.subs({X: xt, Y: yt})) / area
                div_mat[i, fidx(e, l)] = sp.simplify(val)
    for j in range(n_cell_flux):
        div_mat[j + 1, n_face_dofs + j] = -sp.Integer(1)

    # N: DOF vectors of grad(q), q nonconstant monomials of P_3
    q_mon = []
    for total in range(1, r + 3):
        for a in range(total + 1):
            q_mon.append((a, total - a))
    N = sp.zeros(dim_x, len(q_mon))
    for qi, (a, b) in enumerate(q_mon):
        q = X ** a * Y ** b
        gx, gy = sp.diff(q, X), sp.diff(q, Y)
        for e, (v0, v1, dx, dy, nx, ny) in enumerate(edges):
            xt, yt = v0[0] + dx * T, v0[1] + dy * T
            nflux = (nx * gx + ny * gy).subs({X: xt, Y: yt})
            for l in range(n_face_local):
                N[fidx(e, l), qi] = sp.simplify(integrate_t(nflux * legs[l]))
        for j in range(n_cell_flux):
            ggx, ggy = grads[j + 1]
            val = int_poly(gx * ggx + gy * ggy) / area
            N[n_face_dofs + j, qi] = sp.simplify(val)

    R = sp.zeros(dim_x, len(q_mon))
    for qi, (a, b) in enumerate(q_mon):
        q = X ** a * Y ** b
        col = sp.zeros(dim_x, 1)
        for e, (v0, v1, dx, dy, nx, ny) in enumerate(edges):
            xt, yt = v0[0] + dx * T, v0[1] + dy * T
            qe = q.subs({X: xt, Y: yt})
            for l in range(n_face_local):
                col[fidx(e, l)] += sp.simplify(
                    (2 * l + 1) * integrate_t(legs[l] * qe)
                )
        avec = sp.zeros(n_scalar, 1)
        for i, (ph, dual) in enumerate(zip(phis, duals)):
            avec[i] = -sp.simplify(int_poly(dual * q))
        col += div_mat.T * avec
        for d in range(dim_x):
            R[d, qi] = sp.simplify(col[d])

    S = N.T * R
    S_sym = S == S.T
    S_spd, S_reason = spd_exact(S) if S_sym else (False, "not symmetric")
    rank_N = exact_rank(N)
    rank_div = exact_rank(div_mat)

    # ambient polynomial realization check for the 17/20 DOF functionals on
    # (P_3)^2 (dim 20); this is a diagnostic, not a canonical MFD realization.
    amb_vecs = []
    amb_mons = [(a, b) for total in range(4) for a in range(total + 1)
                for b in [total - a]]
    for a, b in amb_mons:
        amb_vecs.append((X ** a * Y ** b, sp.Integer(0)))
    for a, b in amb_mons:
        amb_vecs.append((sp.Integer(0), X ** a * Y ** b))
    F_amb = face_moment_rows(poly, amb_vecs, r + 1)  # degree <= 2
    # cell flux moments on (P_3)^2: against grad(phi_1), grad(phi_2), /area
    I_amb_rows = []
    for j in range(n_cell_flux):
        ggx, ggy = grads[j + 1]
        row = []
        for vx, vy in amb_vecs:
            row.append(sp.simplify(int_poly(vx * ggx + vy * ggy) / area))
        I_amb_rows.append(row)
    I_amb = sp.Matrix(I_amb_rows)
    amb_face_rank = exact_rank(F_amb)
    amb_full_rank = exact_rank(F_amb.col_join(I_amb))

    out = {
        "polygon": polygon_name,
        "r": r,
        "area": str(area),
        "dim_Q_scalar": n_scalar,
        "face_dofs": n_face_dofs,
        "cell_flux_dofs": n_cell_flux,
        "dim_X": dim_x,
        "rank_boundary_trace_by_definition": n_face_dofs,
        "interior_kernel_dim_by_definition": n_cell_flux,
        "full_dof_matrix_rank_by_definition": dim_x,
        "rank_discrete_div": rank_div,
        "kernel_dim_discrete_div": dim_x - rank_div,
        "N_columns": len(q_mon),
        "rank_N": rank_N,
        "NtR_symmetric": bool(S_sym),
        "NtR_spd": bool(S_spd),
        "NtR_spd_reason": S_reason,
        "ambient_P3_squared_dim": len(amb_vecs),
        "ambient_face_rank": amb_face_rank,
        "ambient_full_dof_rank": amb_full_rank,
        "ambient_kernel_dim": len(amb_vecs) - amb_full_rank,
    }

    if S_spd and rank_N == len(q_mon):
        Sinv = S.inv()
        M0 = R * Sinv * R.T
        NtN = N.T * N
        P = sp.eye(dim_x) - N * NtN.inv() * N.T
        consistent = (M0 * N - R).applyfunc(sp.simplify) == sp.zeros(
            dim_x, len(q_mon)
        )
        mu1 = sp.simplify(sum(M0[i, i] for i in range(dim_x)))
        mu2 = 2 * mu1
        M_mu1 = (M0 + mu1 * P).applyfunc(sp.simplify)
        M_mu2 = (M0 + mu2 * P).applyfunc(sp.simplify)
        M1_spd, M1_reason = spd_exact(M_mu1)
        M2_spd, M2_reason = spd_exact(M_mu2)
        diff_nonzero = any(
            sp.simplify(M_mu2[i, j] - M_mu1[i, j]) != 0
            for i in range(dim_x)
            for j in range(dim_x)
        )
        out.update(
            {
                "M0_consistency_MN_equals_R": bool(consistent),
                "mu_star": str(mu1),
                "M_mu_star_spd": bool(M1_spd),
                "M_mu_star_reason": M1_reason,
                "M_2mu_star_spd": bool(M2_spd),
                "M_2mu_star_reason": M2_reason,
                "two_mu_metrics_differ": bool(diff_nonzero),
                "projection_rank": exact_rank(P),
            }
        )
        # floating-point conditioning diagnostics of the exact M(mu*) matrix
        Mf = np.array(M_mu1.tolist(), dtype=float)
        ev = np.linalg.eigvalsh(0.5 * (Mf + Mf.T))
        out["M_mu_star_float_eigs"] = {
            "min": float(ev[0]),
            "max": float(ev[-1]),
            "cond": float(ev[-1] / ev[0]) if ev[0] > 0 else float("inf"),
            "note": "floating-point diagnostic only; SPD is certified by exact leading principal minors",
        }
        out["_exact"] = {
            "M0": M0,
            "P": P,
            "N": N,
            "R": R,
            "M_mu_star": M_mu1,
            "M_2mu_star": M_mu2,
            "NtR": S,
        }
    return out


# ---------------------------------------------------------------------------
# exact reference energy matrices (adapter DOF ordering)
# ---------------------------------------------------------------------------
def load_divmatch_probe():
    path = ROOT / "probe" / "energy" / "divmatch-rt" / "probe.py"
    spec = importlib.util.spec_from_file_location("_divmatch_probe_ref_cfs", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def exact_reference_basis(ref):
    C = ref["C_exact"]
    vecs = ref["vecs"]
    m = ref["m"]
    basis = []
    for j in range(m):
        vx = sp.Integer(0)
        vy = sp.Integer(0)
        for iv, (dx, dy) in enumerate(vecs):
            c = C[iv, j]
            if c == 0:
                continue
            for (a, b), coeff in dx.items():
                vx += c * coeff * X ** a * Y ** b
            for (a, b), coeff in dy.items():
                vy += c * coeff * X ** a * Y ** b
        basis.append((sp.expand(vx), sp.expand(vy)))
    return basis


def exact_reference_energy(kind, lam):
    pol = {
        "tri": make_polygon([(0, 0), (1, 0), (0, 1)]),
        "quad": make_polygon([(0, 0), (1, 0), (1, 1), (0, 1)]),
    }[kind]
    integ = PolygonIntegrator(pol)
    ref = _DM.build_reference(kind, 1)
    basis = exact_reference_basis(ref)
    m = len(basis)
    lam = sp.Matrix(lam)
    linv = lam.inv()
    W = sp.zeros(m, m)
    for i in range(m):
        for j in range(m):
            vix, viy = basis[i]
            vjx, vjy = basis[j]
            expr = (
                linv[0, 0] * vix * vjx
                + linv[0, 1] * (vix * vjy + viy * vjx)
                + linv[1, 1] * viy * vjy
            )
            W[i, j] = sp.simplify(integ.poly_expr(expr))
    sym = W == W.T
    spd, reason = spd_exact(W) if sym else (False, "not symmetric")
    Wf = np.array(W.tolist(), dtype=float)
    ev = np.linalg.eigvalsh(0.5 * (Wf + Wf.T))
    return {
        "kind": kind,
        "r": 1,
        "lambda": [[str(lam[i, j]) for j in range(2)] for i in range(2)],
        "dim": m,
        "reference_basis_dof_rank": exact_rank(ref["C_exact"]),
        "W_symmetric_exact": bool(sym),
        "W_spd_exact": bool(spd),
        "W_spd_reason": reason,
        "W_float_min_eig": float(ev[0]),
        "W_float_max_eig": float(ev[-1]),
        "W_float_cond": float(ev[-1] / ev[0]) if ev[0] > 0 else float("inf"),
        "W_float_symmetry_error": float(np.max(np.abs(Wf - Wf.T))),
        "W_exact": W,
    }


def matrix_to_str(M):
    return [[str(sp.simplify(M[i, j])) for j in range(M.cols)]
            for i in range(M.rows)]


def adapter_reference_cross_check(exact_energy):
    """Compare exact reference W with the adapters' float local W on the same
    reference cell and the same Lambda from the contract problems."""
    from fvm_research import make_problem
    from fvm_research.adapters import PFRTTriAdapter
    from fvm_research.adapters.pf_rt_quad import PFRTQuadAdapter

    out = []
    tri_V = np.array([[0.0, 0.0], [1.0, 0.0], [0.0, 1.0]])
    tri_J = np.column_stack([tri_V[1] - tri_V[0], tri_V[2] - tri_V[0]])
    tri_cell = {
        "V": tri_V,
        "v0": tri_V[0],
        "J": tri_J,
        "detJ": float(np.linalg.det(tri_J)),
        "centroid": tri_V.mean(axis=0),
    }
    quad_V = np.array([[0.0, 0.0], [1.0, 0.0], [1.0, 1.0], [0.0, 1.0]])
    quad_cell = {
        "V0": quad_V[0],
        "a": quad_V[1] - quad_V[0],
        "b": quad_V[3] - quad_V[0],
        "c": quad_V[0] - quad_V[1] + quad_V[2] - quad_V[3],
    }
    ad_tri = PFRTTriAdapter(1)
    ad_quad = PFRTQuadAdapter(1)
    pts, w = ad_quad._ref_rule()
    ref = ad_quad._reference()
    bx, by = ad_quad._basis_at_ref(ref, pts)
    for rec in exact_energy:
        problem = make_problem(rec["lambda_name"], "dirichlet")
        M_ex = rec["W_exact"]
        W_ex = np.array(
            [[float(M_ex[i, j]) for j in range(M_ex.cols)]
             for i in range(M_ex.rows)],
            dtype=float,
        )
        if rec["kind"] == "tri":
            W_ad = np.asarray(ad_tri._local_W(tri_cell, problem), dtype=float)
        else:
            W_ad = np.asarray(
                ad_quad._local_W(
                    quad_cell, problem, pts, w, bx, by,
                    ad_quad._geom_at(quad_cell, pts)[1],
                    ad_quad._geom_at(quad_cell, pts)[2],
                ),
                dtype=float,
            )
        out.append(
            {
                "kind": rec["kind"],
                "lambda_name": rec["lambda_name"],
                "max_abs_diff": float(np.max(np.abs(W_ad - W_ex))),
                "max_rel_diff": float(
                    np.max(np.abs(W_ad - W_ex)) / np.max(np.abs(W_ex))
                ),
                "note": "cross-check of exact W against adapter float local W on the reference cell",
            }
        )
    return out


# ---------------------------------------------------------------------------
# floating-point local W diagnostics on actual mesh cells
# ---------------------------------------------------------------------------
def tri_local_energy_float(mesh, problem, r=1):
    from fvm_research.adapters import PFRTTriAdapter

    ad = PFRTTriAdapter(degree=r)
    geom = ad._mesh_geom(mesh)
    mins = []
    maxs = []
    conds = []
    sym = 0.0
    for cell in geom["cells"]:
        W = np.asarray(ad._local_W(cell, problem), dtype=float)
        sym = max(sym, float(np.max(np.abs(W - W.T))))
        ev = np.linalg.eigvalsh(0.5 * (W + W.T))
        mins.append(float(ev[0]))
        maxs.append(float(ev[-1]))
        conds.append(float(ev[-1] / ev[0]) if ev[0] > 0 else float("inf"))
    return {
        "mesh": mesh.family,
        "level": mesh.level,
        "degree": r,
        "n_cells": mesh.n_cells,
        "min_eigenvalue": min(mins),
        "max_eigenvalue": max(maxs),
        "max_condition_number": max(conds),
        "max_condition_cell": int(np.argmax(conds)),
        "max_symmetry_error": sym,
        "all_float_positive": bool(min(mins) > 0),
        "note": "floating-point local W diagnostics; not an SPD proof",
    }


def quad_local_energy_float(mesh, problem):
    from fvm_research.adapters.pf_rt_quad import PFRTQuadAdapter

    ad = PFRTQuadAdapter(degree=1)
    diag = ad.local_mass_diagnostics(mesh, problem)
    geom = ad._mesh_geom(mesh)
    pts, w = ad._ref_rule()
    ref = ad._reference()
    bx, by = ad._basis_at_ref(ref, pts)
    conds = []
    for cell in geom["cells"]:
        _, jacs, det = ad._geom_at(cell, pts)
        W = ad._local_W(cell, problem, pts, w, bx, by, jacs, det)
        ev = np.linalg.eigvalsh(0.5 * (W + W.T))
        conds.append(float(ev[-1] / ev[0]) if ev[0] > 0 else float("inf"))
    return {
        "mesh": mesh.family,
        "level": mesh.level,
        "degree": 1,
        "n_cells": mesh.n_cells,
        "min_eigenvalue": diag["min_eigenvalue"],
        "max_eigenvalue": diag["max_eigenvalue"],
        "max_condition_number": max(conds),
        "max_condition_cell": int(np.argmax(conds)),
        "max_symmetry_error": diag["max_symmetry_error"],
        "all_float_positive": bool(diag["all_spd"]),
        "note": "floating-point local W diagnostics; not an SPD proof",
    }


# ---------------------------------------------------------------------------
# modest manufactured-solution trials on the two working adapters
# ---------------------------------------------------------------------------
def solve_case(adapter, mesh, problem):
    sys_obj = adapter.assemble(mesh, problem, problem.boundary)
    u = adapter.solve(sys_obj)
    ctx = adapter._last_ctx
    sol = ctx["sol"]
    kkt = float(
        np.linalg.norm(sys_obj.matrix @ sol - sys_obj.rhs, ord=np.inf)
        / max(1.0, float(np.linalg.norm(sys_obj.rhs, ord=np.inf)))
    )
    l2 = adapter.pressure_l2_error(mesh, u, problem, problem.boundary, min_degree=None)
    ql2 = adapter.flux_l2_error(mesh, u, problem, problem.boundary, min_degree=None)
    cell_res, glob = adapter.conservation_residual(mesh, u, problem, problem.boundary)
    return {
        "mesh": mesh.family,
        "level": mesh.level,
        "n_cells": mesh.n_cells,
        "n_faces": mesh.n_faces,
        "r": adapter.r,
        "problem": problem.name,
        "boundary": problem.boundary.name,
        "n_free_flux": int(sys_obj.dof_map["n_free_flux"]),
        "n_pressure_dofs": int(sys_obj.dof_map["n_pressure_dofs"]),
        "kkt_relative_residual": kkt,
        "pressure_l2_error": l2,
        "flux_l2_error": ql2,
        "cell_balance_max": cell_res,
        "global_balance": glob,
    }


def square_quad_mesh():
    from fvm_research.meshes import build_mesh

    n = 4
    xs = np.linspace(0.0, 1.0, n + 1)
    verts = np.array([[x, y] for y in xs for x in xs], dtype=float)

    def vid(i, j):
        return i + j * (n + 1)

    cells = [
        (vid(i, j), vid(i + 1, j), vid(i + 1, j + 1), vid(i, j + 1))
        for j in range(n)
        for i in range(n)
    ]
    return build_mesh("square-quad", 0, 0, verts, cells)


def manufactured_trials():
    from fvm_research import make_problem, mesh_family
    from fvm_research.adapters import PFRTTriAdapter
    from fvm_research.adapters.pf_rt_quad import PFRTQuadAdapter

    out = {"tri": [], "quad": []}
    tri_mesh = mesh_family("triangular").generate(0)
    if any(len(c) != 3 for c in tri_mesh.cells):
        raise RuntimeError("triangular level 0 is not pure triangles")
    kershaw = mesh_family("kershaw").generate(0)
    if any(len(c) != 4 for c in kershaw.cells):
        raise RuntimeError("kershaw level 0 is not pure quads")
    square = square_quad_mesh()
    for r in (1, 2):
        for pname in ("poly2_iso", "poly2_aniso"):
            problem = make_problem(pname, "dirichlet")
            ad = PFRTTriAdapter(degree=r)
            out["tri"].append(solve_case(ad, tri_mesh, problem))
            adq = PFRTQuadAdapter(degree=r)
            out["quad"].append(solve_case(adq, kershaw, problem))
            out["quad"].append(solve_case(adq, square, problem))
    return out


def main():
    t0 = time.time()
    (HERE / "probe.log").write_text("")

    def log(msg):
        line = str(msg)
        print(line, flush=True)
        with (HERE / "probe.log").open("a") as fh:
            fh.write(line + "\n")

    log("command: ~/miniconda3/envs/py312/bin/python "
        "research/energy/compatible-flux-spaces/05_artifacts/local_rank_probe.py")
    log(f"python={sys.version.split()[0]} sympy={sp.__version__} numpy={np.__version__}")

    polygons = {
        "triangle": make_polygon([(0, 0), (1, 0), (0, 1)]),
        "quad_affine": make_polygon([(0, 0), (1, 0), (1, 1), (0, 1)]),
        "quad_nonaffine": make_polygon([(0, 0), (2, 0), (3, 1), (0, 2)]),
        "pentagon": make_polygon([(0, 0), (2, 0), (3, 1), (1, 3), (0, 2)]),
        "pentagon_irregular": make_polygon(
            [(0, 0), (3, 0), (4, 2), (2, 5), (-1, 1)]
        ),
        "hexagon": make_polygon(
            [(0, 0), (2, 0), (3, 1), (2, 3), (0, 3), (-1, 2)]
        ),
        "hexagon_irregular": make_polygon(
            [(0, 0), (3, 0), (4, "3/2"), (3, 3), (1, 4), (-1, 2)]
        ),
    }
    log("polygons: " + ", ".join(polygons))

    poly_rows = []
    for name, poly in polygons.items():
        for r in (1, 2):
            row = candidate_exact(poly, r)
            row["polygon"] = name
            poly_rows.append(row)
            log(f"V_r polygon={name} r={r}: dim={row['dim_space']} "
                f"face_rows={row['face_functionals']} rank_face={row['rank_boundary_trace']} "
                f"int_kernel={row['interior_kernel_dim']} full_rank={row['full_dof_matrix_rank']} "
                f"div_rank={row['rank_divergence']}")

    # tensor RT_1 on the reference square; ranks are invariant under the
    # bilinear Piola map on every nondegenerate straight-sided quad.
    tensor_quad = tensor_rt1_quad_exact(polygons["quad_affine"])
    log(f"tensor RT_1 ref square: {json.dumps({k: v for k, v in tensor_quad.items()})}")

    # MFD r=1 exact local construction on all polygons
    mfd_rows = []
    exact_mfd = {}
    for name, poly in polygons.items():
        row = mfd_local_r1(poly, name)
        ex = row.pop("_exact", None)
        mfd_rows.append(row)
        if ex is not None:
            exact_mfd[name] = {k: matrix_to_str(v) for k, v in ex.items()}
        log(
            f"MFD r=1 polygon={name}: dimX={row['dim_X']} face={row['face_dofs']} "
            f"cell={row['cell_flux_dofs']} div_rank={row['rank_discrete_div']} "
            f"NtR_spd={row['NtR_spd']} MN=R={row.get('M0_consistency_MN_equals_R')} "
            f"Mmu_spd={row.get('M_mu_star_spd')} ambient_full_rank={row['ambient_full_dof_rank']}"
        )

    # exact reference energy matrices in the adapters' reference basis
    global _DM
    _DM = load_divmatch_probe()
    lam_iso = sp.Matrix([[2, 0], [0, 2]])
    lam_aniso = sp.Matrix(
        [[sp.Rational(5, 2), sp.Rational(7, 10)],
         [sp.Rational(7, 10), sp.Integer(1)]]
    )
    exact_energy = []
    for kind in ("tri", "quad"):
        for lname, lam in (("poly2_iso", lam_iso), ("poly2_aniso", lam_aniso)):
            rec = exact_reference_energy(kind, lam)
            rec["lambda_name"] = lname
            exact_energy.append(rec)
            log(
                f"exact W kind={kind} lambda={lname}: dim={rec['dim']} "
                f"sym={rec['W_symmetric_exact']} spd={rec['W_spd_exact']} "
                f"float_eig=[{rec['W_float_min_eig']:.6e},{rec['W_float_max_eig']:.6e}] "
                f"cond={rec['W_float_cond']:.6e}"
            )
    reference_cross_check = adapter_reference_cross_check(exact_energy)
    for item in reference_cross_check:
        log(
            f"exact-vs-adapter W kind={item['kind']} lambda={item['lambda_name']}: "
            f"max_rel_diff={item['max_rel_diff']:.3e}"
        )

    # floating-point local W diagnostics on real mesh cells
    from fvm_research import make_problem, mesh_family

    prob_iso = make_problem("poly2_iso", "dirichlet")
    prob_aniso = make_problem("poly2_aniso", "dirichlet")
    tri_mesh = mesh_family("triangular").generate(0)
    kershaw = mesh_family("kershaw").generate(0)
    sine = mesh_family("sine").generate(0)
    square = square_quad_mesh()
    local_energy_float = {
        "tri": [
            tri_local_energy_float(tri_mesh, prob_iso, r=1),
            tri_local_energy_float(tri_mesh, prob_aniso, r=1),
        ],
        "quad": [
            quad_local_energy_float(kershaw, prob_iso),
            quad_local_energy_float(kershaw, prob_aniso),
            quad_local_energy_float(sine, prob_iso),
            quad_local_energy_float(square, prob_iso),
        ],
    }
    for item in local_energy_float["tri"] + local_energy_float["quad"]:
        log(
            f"local W float mesh={item['mesh']} deg={item['degree']} "
            f"min={item['min_eigenvalue']:.6e} max={item['max_eigenvalue']:.6e} "
            f"maxcond={item['max_condition_number']:.6e} "
            f"allpos={item['all_float_positive']}"
        )

    # manufactured-solution (polynomial reproduction) trials
    manu = manufactured_trials()
    for item in manu["tri"] + manu["quad"]:
        log(
            f"manufactured mesh={item['mesh']} r={item['r']} "
            f"problem={item['problem']} pressure_l2={item['pressure_l2_error']:.3e} "
            f"flux_l2={item['flux_l2_error']:.3e} kkt={item['kkt_relative_residual']:.3e}"
        )

    # strip sympy matrices from records and write exact matrices separately
    exact_energy_json = []
    for rec in exact_energy:
        W = rec.pop("W_exact")
        rec["W_exact"] = matrix_to_str(W)
        exact_energy_json.append(rec)

    out = {
        "probe": "compatible-flux-spaces local numerical validation",
        "date": "2026-12-16",
        "script": str(HERE.name + "/local_rank_probe.py"),
        "command": "~/miniconda3/envs/py312/bin/python "
                   "research/energy/compatible-flux-spaces/05_artifacts/local_rank_probe.py",
        "evidence": {
            "E0": [
                "exact rational ranks of face/interior/divergence DOF matrices",
                "exact rational reference energy Gram matrices and Sylvester SPD certificates",
                "exact MFD local matrices, N^T R SPD, M0 N = R, two-mu nonuniqueness",
            ],
            "E1": [
                "floating-point eigenvalues/condition numbers of exact W and local W",
                "solver-based polynomial manufactured-solution errors on triangle/quad adapters",
            ],
            "not_done": [
                "no global polygonal (pentagon/hexagon) scheme implementation or convergence data",
                "no error/SPD proof from numerical eigenvalues",
            ],
        },
        "polygons": {
            name: [[str(poly[i][0]), str(poly[i][1])] for i in range(len(poly))]
            for name, poly in polygons.items()
        },
        "polynomial_Vr_candidates": poly_rows,
        "tensor_rt1_quad_reference_square": tensor_quad,
        "mfd_r1_local_exact": mfd_rows,
        "exact_reference_energy": exact_energy_json,
        "exact_vs_adapter_reference_W_cross_check": reference_cross_check,
        "local_energy_float_diagnostics": local_energy_float,
        "manufactured_solution": manu,
        "blockers": [
            "pentagon/hexagon/irregular polygons have no global polygonal adapter; no convergence data produced",
            "MFD r=1 local metric depends on free scalar mu; local SPD is not a global inf-sup or convergence proof",
        ],
        "runtime_seconds": round(time.time() - t0, 3),
    }
    (HERE / "results.json").write_text(json.dumps(out, indent=2) + "\n")
    (HERE / "exact_mfd_matrices.json").write_text(
        json.dumps(exact_mfd, indent=2) + "\n"
    )
    log(f"runtime_seconds={out['runtime_seconds']}")
    log("wrote results.json and exact_mfd_matrices.json")


if __name__ == "__main__":
    main()
