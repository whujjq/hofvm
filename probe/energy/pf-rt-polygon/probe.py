#!/usr/bin/env python3
"""Exact feasibility probe for extending pf-rt-tri to general convex polygons.

Run:
    ~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-polygon/probe.py

This probe is deliberately small and algebraic.  It does NOT implement or
claim a converged polygonal scheme.  It records:

  A. the exact failure path of the current adapter on a quad mesh and on a
     convex pentagon mesh;
  B. exact-rational rank/dimension obstructions for the naive polynomial
     "RT_r on a polygon" space V_r(K) = (P_r(K))^2 + x H_r(K);
  C. an exact-rational MFD r=1 construction on one convex pentagon
     (DOF layout, discrete divergence, consistency matrix N^T R, local SPD
     metric M(mu), and its non-uniqueness in mu).

Evidence classes: E0 = exact rational/algebraic facts; E1 = floating-point
geometry/numerical observations.  No E1 convergence result is produced.
"""

from __future__ import annotations

import json
import sys
import traceback
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "py"))

X, Y, T = sp.symbols("x y t")


# ---------------------------------------------------------------------------
# exact polygon integration
# ---------------------------------------------------------------------------
def _rat(x):
    return sp.Rational(x)


def _vertices(raw):
    return [tuple(_rat(c) for c in v) for v in raw]


def _monomial_integral_fn(poly):
    """Return an exact integrator for x^a y^b over a CCW convex polygon."""
    v0 = poly[0]
    cache = {}

    def integral(a, b):
        key = (int(a), int(b))
        if key in cache:
            return cache[key]
        total = sp.Integer(0)
        for i in range(1, len(poly) - 1):
            v1, v2 = poly[i], poly[i + 1]
            j00, j01 = v1[0] - v0[0], v2[0] - v0[0]
            j10, j11 = v1[1] - v0[1], v2[1] - v0[1]
            detj = j00 * j11 - j01 * j10
            x = v0[0] + j00 * sp.symbols("xi") + j01 * sp.symbols("eta")
            y = v0[1] + j10 * sp.symbols("xi") + j11 * sp.symbols("eta")
            expr = sp.expand(x**key[0] * y**key[1])
            xi, eta = sp.symbols("xi eta")
            p = sp.Poly(expr, xi, eta)
            val = sp.Integer(0)
            for (ia, ib), c in p.terms():
                val += c * sp.factorial(ia) * sp.factorial(ib) / sp.factorial(
                    ia + ib + 2
                )
            total += detj * val
        total = sp.simplify(total)
        cache[key] = total
        return total

    return integral


def _integrate_t(expr):
    """Exact integral of a polynomial in T over [0, 1]."""
    p = sp.Poly(sp.expand(expr), T)
    out = sp.Integer(0)
    for (power,), coeff in p.terms():
        out += coeff / sp.Integer(power + 1)
    return sp.simplify(out)


def _edge_data(poly):
    out = []
    for i in range(len(poly)):
        a, b = poly[i], poly[(i + 1) % len(poly)]
        dx, dy = b[0] - a[0], b[1] - a[1]
        # CCW polygon: outward unit normal is right normal (dy, -dx)/|d|.
        out.append((a, b, dx, dy, dy, -dx))
    return out


def _basis_vectors(r):
    """Basis of V_r = (P_r)^2 + x H_r as list of (vx, vy) expressions."""
    mon = []
    for total in range(r + 1):
        for a in range(total + 1):
            mon.append((a, total - a))
    vecs = []
    for a, b in mon:
        vecs.append((X**a * Y**b, sp.Integer(0)))
    for a, b in mon:
        vecs.append((sp.Integer(0), X**a * Y**b))
    for a in range(r + 1):
        b = r - a
        p = X**a * Y**b
        vecs.append((X * p, Y * p))
    return vecs, mon


def _face_moment_rows(poly, vecs, r):
    rows = []
    edges = _edge_data(poly)
    for a, b, dx, dy, nx, ny in edges:
        xt = a[0] + dx * T
        yt = a[1] + dy * T
        for l in range(r + 1):
            leg = sp.legendre(l, 2 * T - 1)
            row = []
            for vx, vy in vecs:
                nflux = nx * vx.subs({X: xt, Y: yt}) + ny * vy.subs(
                    {X: xt, Y: yt}
                )
                row.append(_integrate_t(nflux * leg))
            rows.append(row)
    return sp.Matrix(rows)


def _div_rows(vecs, mon):
    """Exact divergence map V_r -> P_r in the monomial basis."""
    cols = []
    for vx, vy in vecs:
        div = sp.diff(vx, X) + sp.diff(vy, Y)
        p = sp.Poly(div, X, Y)
        cols.append([p.coeff_monomial(X**a * Y**b) for a, b in mon])
    return sp.Matrix(cols).T


def polynomial_rt_test(poly, r):
    vecs, mon = _basis_vectors(r)
    n_edges = len(poly)
    face_rows = n_edges * (r + 1)
    F = _face_moment_rows(poly, vecs, r)
    D = _div_rows(vecs, mon)
    rank_F = F.rank()
    rank_D = D.rank()
    return {
        "n_edges": n_edges,
        "r": r,
        "dim_Vr": len(vecs),
        "face_functionals": face_rows,
        # NOTE: len(vecs)-face_rows is only a signed capacity difference, not a kernel.
        "dimV_minus_face_functionals": len(vecs) - face_rows,
        "kernel_dim_face_map": len(vecs) - int(rank_F),
        "cokernel_dim_face_map": face_rows - int(rank_F),
        "rank_face_normal_moments": int(rank_F),
        "rank_div_to_Pr": int(rank_D),
        "dim_Pr": len(mon),
        "face_surjective": bool(rank_F == face_rows),
        "face_injective": bool(rank_F == len(vecs)),
        "face_only_square_unisolvent": bool(
            len(vecs) == face_rows and rank_F == face_rows
        ),
        "face_surjectivity_obstruction": bool(rank_F < face_rows),
    }


# ---------------------------------------------------------------------------
# exact MFD r=1 local construction on one convex pentagon
# ---------------------------------------------------------------------------
def _spd_exact(M):
    """Exact Sylvester test for a symmetric rational matrix."""
    if M != M.T:
        return False, "not symmetric"
    n = M.shape[0]
    for k in range(1, n + 1):
        d = sp.simplify(M[:k, :k].det())
        if not (d > 0):
            return False, f"leading principal minor {k} is not positive"
    return True, "all leading principal minors > 0"


def mfd_local_r1(poly, polygon_name="convex_pentagon"):
    """MFD (Gyrya-Lipnikov-Manzini 2016) local r=1 data, exact rationals.

    This is a single-cell algebra patch only: it checks that the MFD DOF
    layout closes on a pentagon and that its local SPD metric depends on the
    free scalar mu.  It does not assemble or solve a global problem.
    """
    integral = _monomial_integral_fn(poly)
    area = integral(0, 0)
    edges = _edge_data(poly)
    n_edges = len(edges)
    r = 1
    n_face_local = r + 2  # normal-flux moments degree <= r+1: 3 per edge
    n_scalar = (r + 1) * (r + 2) // 2  # dim P_1 = 3

    def int_poly(expr):
        p = sp.Poly(sp.expand(expr), X, Y)
        return sum(c * integral(a, b) for (a, b), c in p.terms())

    # Orthogonal rational basis of P_1(K): 1, x-cx, (y-cy) - c21*(x-cx).
    cx = sp.simplify(int_poly(X) / area)
    cy = sp.simplify(int_poly(Y) / area)
    phi0 = sp.Integer(1)
    phi1 = X - cx
    g1 = sp.simplify(int_poly(phi1**2))
    raw2 = Y - cy
    c21 = sp.simplify(int_poly(raw2 * phi1) / g1)
    phi2 = sp.expand(raw2 - c21 * phi1)
    phis = [phi0, phi1, phi2]
    grams = [sp.simplify(int_poly(ph**2)) for ph in phis]
    grads = [(sp.diff(ph, X), sp.diff(ph, Y)) for ph in phis]
    duals = [sp.simplify(area * ph / g) for ph, g in zip(phis, grams)]

    legs = [sp.legendre(l, 2 * T - 1) for l in range(n_face_local)]

    # DOF ordering: (edge, l) face normal moments, then cell flux moments
    # against grad(phi_j), j=1,2.
    n_face_dofs = n_edges * n_face_local
    n_cell_flux = n_scalar - 1
    dim_x = n_face_dofs + n_cell_flux

    def face_dof_index(e, l):
        return e * n_face_local + l

    # Discrete DIV matrix: (DIV v)_i = (1/|E|)[-∫ v·∇φ_i + Σ_e∫ (n·v) φ_i].
    div_mat = sp.zeros(n_scalar, dim_x)
    for e, (a, b, dx, dy, nx, ny) in enumerate(edges):
        xt, yt = a[0] + dx * T, a[1] + dy * T
        for l in range(n_face_local):
            ghat = (2 * l + 1) * legs[l]
            for i, ph in enumerate(phis):
                val = _integrate_t(
                    ghat * ph.subs({X: xt, Y: yt})
                ) / area
                div_mat[i, face_dof_index(e, l)] = sp.simplify(val)
    for j in range(n_cell_flux):
        div_mat[j + 1, n_face_dofs + j] = -sp.Integer(1)

    # N: DOF vectors of grad(q) for nonconstant monomials q of P_3.
    q_mon = []
    for total in range(1, r + 3):
        for a in range(total + 1):
            q_mon.append((a, total - a))
    n_q = len(q_mon)
    N = sp.zeros(dim_x, n_q)
    for qi, (a, b) in enumerate(q_mon):
        q = X**a * Y**b
        gx, gy = sp.diff(q, X), sp.diff(q, Y)
        for e, (v0, v1, dx, dy, nx, ny) in enumerate(edges):
            xt, yt = v0[0] + dx * T, v0[1] + dy * T
            nflux = (nx * gx + ny * gy).subs({X: xt, Y: yt})
            for l in range(n_face_local):
                N[face_dof_index(e, l), qi] = sp.simplify(
                    _integrate_t(nflux * legs[l])
                )
        for j in range(n_cell_flux):
            ggx, ggy = grads[j + 1]
            val = int_poly(gx * ggx + gy * ggy) / area
            N[n_face_dofs + j, qi] = sp.simplify(val)

    # R: R_j functional on X_E: -∫ \widehat{DIV v} q_j + Σ_e ∫ \tilde v^e q_j.
    R = sp.zeros(dim_x, n_q)
    for qi, (a, b) in enumerate(q_mon):
        q = X**a * Y**b
        col = sp.zeros(dim_x, 1)
        # boundary term from reconstructed face traces
        for e, (v0, v1, dx, dy, nx, ny) in enumerate(edges):
            xt, yt = v0[0] + dx * T, v0[1] + dy * T
            qe = q.subs({X: xt, Y: yt})
            for l in range(n_face_local):
                col[face_dof_index(e, l)] += sp.simplify(
                    (2 * l + 1) * _integrate_t(legs[l] * qe)
                )
        # volume term via reconstructed DIV and the dual scalar basis
        avec = sp.zeros(n_scalar, 1)
        for i, (ph, dual) in enumerate(zip(phis, duals)):
            avec[i] = -sp.simplify(int_poly(dual * q))
        col += div_mat.T * avec
        for d in range(dim_x):
            R[d, qi] = sp.simplify(col[d])

    S = N.T * R
    S_sym = S == S.T
    S_spd, S_reason = _spd_exact(S) if S_sym else (False, "not symmetric")
    rank_N = N.rank()
    rank_div = div_mat.rank()

    result = {
        "polygon": polygon_name,
        "r": r,
        "areas": str(area),
        "dim_Q_scalar": n_scalar,
        "face_dofs": n_face_dofs,
        "cell_flux_dofs": n_cell_flux,
        "dim_X": dim_x,
        "rank_discrete_div": int(rank_div),
        "kernel_dim_discrete_div": int(dim_x - rank_div),
        "n_q_consistency_columns": n_q,
        "rank_N": int(rank_N),
        "NtR_symmetric": bool(S_sym),
        "NtR_spd": bool(S_spd),
        "NtR_spd_reason": S_reason,
    }

    if S_spd and rank_N == n_q:
        Sinv = S.inv()
        M0 = R * Sinv * R.T
        NtN = N.T * N
        P = sp.eye(dim_x) - N * NtN.inv() * N.T
        consistent = (M0 * N - R).applyfunc(sp.simplify) == sp.zeros(
            dim_x, n_q
        )
        mu1 = sp.simplify(sum(M0[i, i] for i in range(dim_x)))
        mu2 = 2 * mu1
        M_mu1 = (M0 + mu1 * P).applyfunc(sp.simplify)
        M_mu2 = (M0 + mu2 * P).applyfunc(sp.simplify)
        M1_spd, M1_reason = _spd_exact(M_mu1)
        M2_spd, M2_reason = _spd_exact(M_mu2)
        diff_nonzero = any(
            sp.simplify(M_mu2[i, j] - M_mu1[i, j]) != 0
            for i in range(dim_x)
            for j in range(dim_x)
        )
        result.update(
            {
                "M0_consistency_MN_equals_R": bool(consistent),
                "mu_star": str(mu1),
                "M_mu_star_spd": bool(M1_spd),
                "M_mu_star_reason": M1_reason,
                "M_2mu_star_spd": bool(M2_spd),
                "M_2mu_star_reason": M2_reason,
                "two_mu_metrics_differ": bool(diff_nonzero),
                "projection_rank": int(P.rank()),
            }
        )
    return result


def _capture_adapter_failure(mesh, label):
    from fvm_research import make_problem
    from fvm_research.adapters import PFRTTriAdapter

    adapter = PFRTTriAdapter(1)
    problem = make_problem("poly2_iso", "dirichlet")
    try:
        adapter.assemble(mesh, problem, problem.boundary)
    except Exception as exc:  # noqa: BLE001 - certificate of current failure
        return {
            "case": label,
            "mesh": mesh.family,
            "n_cells": mesh.n_cells,
            "cell_arities": sorted({len(c) for c in mesh.cells}),
            "exception_type": type(exc).__name__,
            "exception_message": str(exc),
            "traceback_tail": traceback.format_exc().splitlines()[-3:],
        }
    return {"case": label, "mesh": mesh.family, "assembled": True}


def adapter_rejection_tests():
    from fvm_research import mesh_family
    from fvm_research.meshes import build_mesh

    out = []

    # (1) A pure affine square quad mesh: rejects at the arity gate too.
    xs = [0.0, 0.5, 1.0]
    verts = [(x, y) for y in xs for x in xs]
    cells = []
    for j in range(2):
        for i in range(2):
            a = i + j * 3
            b = (i + 1) + j * 3
            c = (i + 1) + (j + 1) * 3
            d = i + (j + 1) * 3
            cells.append((a, b, c, d))
    affine_quad = build_mesh("affine-quad-2x2", 0, 0, verts, cells)
    out.append(
        _capture_adapter_failure(affine_quad, "affine square quads (4 vertices)")
    )

    # (2) Contract non-affine quad family, level 0 (Kershaw).
    kershaw = mesh_family("kershaw").generate(0)
    out.append(
        _capture_adapter_failure(kershaw, "contract Kershaw level-0 quads")
    )

    # (3) Convex pentagon patch tiling the unit square (pentagon + 2 triangles).
    pverts = [
        (0.0, 0.0),
        (0.6, 0.0),
        (1.0, 0.4),
        (0.7, 1.0),
        (0.0, 1.0),
        (1.0, 0.0),
        (1.0, 1.0),
    ]
    pcells = [
        (0, 1, 2, 3, 4),  # convex pentagon
        (1, 5, 2),        # triangle below-right
        (2, 6, 3),        # triangle above-right
    ]
    pentagon = build_mesh("convex-pentagon-patch", 0, 0, pverts, pcells)
    out.append(
        _capture_adapter_failure(pentagon, "convex pentagon + 2 triangles patch")
    )

    # (4) Control: triangular contract family assembles.
    tri = mesh_family("triangular").generate(0)
    out.append(_capture_adapter_failure(tri, "contract triangular level-0 control"))
    return out


def main():
    polygons = {
        "triangle_control": _vertices([(0, 0), (1, 0), (0, 1)]),
        "parallelogram_control": _vertices([(0, 0), (1, 0), (1, 1), (0, 1)]),
        "convex_quad_nonparallelogram": _vertices(
            [(0, 0), (2, 0), (3, 1), (0, 2)]
        ),
        "convex_pentagon": _vertices([(0, 0), (2, 0), (3, 1), (1, 3), (0, 2)]),
        "convex_hexagon": _vertices(
            [(0, 0), (2, 0), (3, 1), (2, 3), (0, 3), (-1, 2)]
        ),
    }
    poly_results = []
    for name, poly in polygons.items():
        for r in (1, 2, 3):
            item = polynomial_rt_test(poly, r)
            item["polygon"] = name
            poly_results.append(item)

    # MFD r=1 DOF counts for convex n-gons: n_e*(r+2) face + (dim P_r - 1) cell
    # flux moments; scalar dim P_r.
    mfd_counts = []
    for n_edges in (3, 4, 5, 6):
        for r in (1, 2):
            dim_pr = (r + 1) * (r + 2) // 2
            mfd_counts.append(
                {
                    "n_edges": n_edges,
                    "r": r,
                    "dim_P_r_scalar": dim_pr,
                    "face_dofs": n_edges * (r + 2),
                    "cell_flux_dofs": dim_pr - 1,
                    "dim_X_MFD": n_edges * (r + 2) + dim_pr - 1,
                    "mfd_face_dofs_minus_dim_Vr": n_edges * (r + 2)
                    - (r + 1) * (r + 3),
                }
            )

    # Triangulation-fallback exact DOF counts: a convex n-gon split into n-2
    # triangles with n-3 internal diagonals; each triangle uses the current
    # triangle RT_r layout (r+1 normal moments per triangle face, dim P_r
    # pressure DOFs per triangle).
    tri_fallback = []
    for n_edges in (4, 5, 6):
        for r in (1, 2):
            n_pr = (r + 1) * (r + 2) // 2
            n_tri = n_edges - 2
            n_internal = n_edges - 3
            tri_fallback.append(
                {
                    "n_edges": n_edges,
                    "r": r,
                    "n_subtriangles": n_tri,
                    "n_internal_faces": n_internal,
                    "polygon_P_r_dofs": n_pr,
                    "triangulated_pressure_dofs": n_tri * n_pr,
                    "polygon_face_moment_dofs": n_edges * (r + 1),
                    "triangulated_face_moment_dofs": (
                        n_edges + n_internal
                    )
                    * (r + 1),
                }
            )

    out = {
        "probe": "pf-rt-polygon feasibility audit",
        "evidence": {
            "E0": [
                "exact adapter rejection (arity gate)",
                "exact rational dimension/rank of V_r and face-normal moment map",
            ],
            "E1": [],
            "not_done": [
                "no polygonal convergence study",
                "no claim that a general-polygon scheme is implemented",
            ],
        },
        "adapter_rejection": adapter_rejection_tests(),
        "polynomial_rt_space_tests": poly_results,
        "mfd_dof_counts": mfd_counts,
        "triangulation_fallback_counts": tri_fallback,
        "polynomial_rt_necessary_condition": (
            "for V_r=(P_r)^2 + x H_r, dim V_r=(r+1)(r+3); matching "
            "n_edges*(r+1) face-normal moments with degree<=r requires "
            "n_edges <= r+3; exact rank tests confirm full rank precisely "
            "on the tested polygons satisfying this bound and a rank "
            "deficit otherwise"
        ),
        "mfd_local_exact_r1": [
            mfd_local_r1(polygons["convex_pentagon"], "convex_pentagon"),
            mfd_local_r1(polygons["convex_hexagon"], "convex_hexagon"),
        ],
    }
    (HERE / "results.json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
