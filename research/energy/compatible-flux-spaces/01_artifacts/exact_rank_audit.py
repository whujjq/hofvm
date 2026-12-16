#!/usr/bin/env python3
"""Independent exact-rational audit of local flux spaces (2026-12-16).

This script is self-contained: it imports no repository module, no SymPy, and
no probe code.  All geometry and matrix elimination are exact rational
arithmetic (``fractions.Fraction``).

It computes, for the polynomial space

    V_r(K) = (P_r(K))^2 + x H_r(K),   dim V_r = (r+1)(r+3),

on strictly convex rational polygons:

  * rank F_r of the boundary normal-moment map (deg <= r moments per edge);
  * rank of the equivalent boundary normal-trace evaluation map;
  * dim ker F_r and dim coker F_r;
  * rank D_r of div : V_r -> P_r;
  * a combined checklist with the triangle-style interior moments.

It also builds the two implemented reference spaces independently:
  * triangle RT_r = (P_r)^2 + x H_r, pressure P_r;
  * tensor-product quadrilateral RT_r = Q_{r+1,r} x Q_{r,r+1}, pressure Q_{r,r};
and checks their face moments, interior moments, and divergence ranks.

Finally it sweeps deterministic random strictly convex rational polygons to
test whether coordinates/symmetry/geometry change the ranks, and records a
weakly-convex (collinear-vertex) example showing that degeneracy can.

Run:
    ~/miniconda3/envs/py312/bin/python \
        research/energy/compatible-flux-spaces/01_artifacts/exact_rank_audit.py
Output:
    01_artifacts/exact_rank_results.json  (next to this script)
"""

from __future__ import annotations

import json
import math
import random
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# exact bivariate / univariate polynomial utilities
# ---------------------------------------------------------------------------
def pmul(p, q):
    out = {}
    for (a, b), c in p.items():
        for (d, e), f in q.items():
            key = (a + d, b + e)
            out[key] = out.get(key, Fraction(0)) + c * f
    return {k: v for k, v in out.items() if v}


def padd(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, Fraction(0)) + v
    return {k: v for k, v in out.items() if v}


def pscale(p, c):
    return {k: v * c for k, v in p.items() if v * c}


def pderiv_x(p):
    return {(a - 1, b): c * a for (a, b), c in p.items() if a >= 1 and c * a}


def pderiv_y(p):
    return {(a, b - 1): c * b for (a, b), c in p.items() if b >= 1 and c * b}


def up_add(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, Fraction(0)) + v
    return {k: v for k, v in out.items() if v}


def up_scale(p, c):
    return {k: v * c for k, v in p.items() if v * c}


def up_mul(p, q):
    out = {}
    for a, c in p.items():
        for b, d in q.items():
            out[a + b] = out.get(a + b, Fraction(0)) + c * d
    return {k: v for k, v in out.items() if v}


def up_pow_linear(c0, c1, n):
    """(c0 + c1*t)^n as a univariate polynomial."""
    out = {0: Fraction(1)}
    base = {0: Fraction(c0), 1: Fraction(c1)}
    for _ in range(n):
        out = up_mul(out, base)
    return out


def up_integral(p):
    return sum((c / (k + 1) for k, c in p.items()), Fraction(0))


def up_eval(p, t):
    return sum((c * t**k for k, c in p.items()), Fraction(0))


_LEG = {0: {0: Fraction(1)}, 1: {0: Fraction(-1), 1: Fraction(2)}}


def legendre_t(n):
    """L_n(2t-1) as a polynomial in t on [0,1], exact rationals."""
    while n not in _LEG:
        k = max(_LEG)  # build P_{k+1} from P_k and P_{k-1}
        zPk = up_mul({0: Fraction(-1), 1: Fraction(2)}, _LEG[k])
        num = up_add(up_scale(zPk, 2 * k + 1), up_scale(_LEG[k - 1], -k))
        _LEG[k + 1] = up_scale(num, Fraction(1, k + 1))
    return _LEG[n]


def linear_pow_bivar(c0, c1, c2, n):
    """(c0 + c1*xi + c2*eta)^n as a bivariate polynomial."""
    out = {(0, 0): Fraction(1)}
    base = {(0, 0): Fraction(c0), (1, 0): Fraction(c1), (0, 1): Fraction(c2)}
    for _ in range(n):
        out = pmul(out, base)
    return out


# ---------------------------------------------------------------------------
# exact monomial integration over convex polygons (fan from vertex 0)
# ---------------------------------------------------------------------------
def tri_monomial_integral(p0, p1, p2, a, b):
    x0, y0 = p0
    e1x, e1y = p1[0] - x0, p1[1] - y0
    e2x, e2y = p2[0] - x0, p2[1] - y0
    det = e1x * e2y - e1y * e2x
    if det == 0:
        return Fraction(0)
    # reference triangle (xi,eta) >= 0, xi+eta <= 1
    px = linear_pow_bivar(x0, e1x, e2x, a)
    py = linear_pow_bivar(y0, e1y, e2y, b)
    prod = pmul(px, py)
    val = Fraction(0)
    for (j, k), c in prod.items():
        val += c * Fraction(math.factorial(j) * math.factorial(k),
                            math.factorial(j + k + 2))
    return abs(det) * val


class PolygonMoments:
    def __init__(self, poly):
        self.poly = [(Fraction(x), Fraction(y)) for x, y in poly]
        self.cache = {}

    def integral(self, a, b):
        key = (a, b)
        if key in self.cache:
            return self.cache[key]
        total = Fraction(0)
        v0 = self.poly[0]
        for i in range(1, len(self.poly) - 1):
            total += tri_monomial_integral(
                v0, self.poly[i], self.poly[i + 1], a, b
            )
        self.cache[key] = total
        return total


# ---------------------------------------------------------------------------
# exact ranks
# ---------------------------------------------------------------------------
def rank_matrix(rows):
    A = [[Fraction(x) for x in row] for row in rows]
    m = len(A)
    if m == 0:
        return 0
    n = len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for i in range(r + 1, m):
            if A[i][c] != 0:
                f = A[i][c] / pv
                Ai, Ar = A[i], A[r]
                for j in range(c, n):
                    Ai[j] -= f * Ar[j]
        r += 1
        if r == m:
            break
    return r


# ---------------------------------------------------------------------------
# bases and maps
# ---------------------------------------------------------------------------
def p_monomials(r):
    return [(a, t - a) for t in range(r + 1) for a in range(t + 1)]


def basis_polygon_Vr(r):
    """(P_r)^2 + x H_r as list of (x-component poly, y-component poly)."""
    mons = p_monomials(r)
    vec = []
    for a, b in mons:
        vec.append(({(a, b): Fraction(1)}, {}))
    for a, b in mons:
        vec.append(({}, {(a, b): Fraction(1)}))
    for a in range(r + 1):
        b = r - a
        vec.append(({(a + 1, b): Fraction(1)}, {(a, b + 1): Fraction(1)}))
    return vec


def lean_rt1_dof_matrix_check():
    """Compare our exact reference-triangle RT_1 DOF matrix with Lean."""
    # Lean HOFVM/PFRTTri/ReferenceRT1DOF.lean : dofMatrix
    lean = [
        [0, 0, 0, -1, Fraction(-1, 2), 0, 0, 0],
        [0, 0, 0, 0, Fraction(-1, 6), 0, 0, 0],
        [1, Fraction(1, 2), Fraction(1, 2), 1, Fraction(1, 2),
         Fraction(1, 2), Fraction(1, 6), Fraction(1, 6)],
        [0, Fraction(-1, 6), Fraction(1, 6), 0, Fraction(-1, 6),
         Fraction(1, 6), Fraction(1, 18), Fraction(-1, 18)],
        [-1, 0, Fraction(-1, 2), 0, 0, 0, 0, 0],
        [0, 0, Fraction(1, 6), 0, 0, 0, 0, 0],
        [Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), 0, 0, 0,
         Fraction(1, 72), Fraction(1, 36)],
        [0, 0, 0, Fraction(1, 2), Fraction(1, 6), Fraction(1, 6),
         Fraction(1, 36), Fraction(1, 72)],
    ]
    poly = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)),
            (Fraction(0), Fraction(1))]
    moments = PolygonMoments(poly)
    basis = basis_polygon_Vr(1)
    mat = face_moment_rows(poly, basis, 1) + standard_interior_rows(
        moments, basis, 1
    )
    # our columns: x(1,xi1,xi0), y(1,xi1,xi0), (x*y,y^2), (x^2,x*y)
    # Lean columns: x(1,xi0,xi1), y(1,xi0,xi1),
    #               (1/3)(x*y,y^2), (1/3)(x^2,x*y)
    order = [0, 2, 1, 3, 5, 4, 6, 7]
    scales = [Fraction(1)] * 6 + [Fraction(1, 3), Fraction(1, 3)]
    converted = []
    for row in mat:
        r = [row[j] for j in order]
        converted.append([r[j] * scales[j] for j in range(8)])
    return {
        "lean_file": "HOFVM/PFRTTri/ReferenceRT1DOF.lean",
        "mapping": {
            "our_to_lean_column_order": order,
            "column_scales": [str(s) for s in scales],
            "reason": "basis order xi1/xi0 and scaled x*H_1 part",
        },
        "exact_match": converted == lean,
        "our_matrix": [[str(x) for x in row] for row in mat],
        "lean_matrix": [[str(x) for x in row] for row in lean],
    }


def basis_tensor_quad(r):
    """Q_{r+1,r} x Q_{r,r+1}: x comp a<=r+1,b<=r; y comp a<=r,b<=r+1."""
    vec = []
    for a in range(r + 2):
        for b in range(r + 1):
            vec.append(({(a, b): Fraction(1)}, {}))
    for a in range(r + 1):
        for b in range(r + 2):
            vec.append(({}, {(a, b): Fraction(1)}))
    return vec


def bivar_to_t_on_edge(poly, a_pt, d):
    out = {}
    for (a, b), c in poly.items():
        tx = up_pow_linear(a_pt[0], d[0], a)
        ty = up_pow_linear(a_pt[1], d[1], b)
        out = up_add(out, up_scale(up_mul(tx, ty), c))
    return out


def edge_flux_t(px, py, a_pt, d):
    """(q . (dy,-dx)) on x=a_pt+t*d, as a polynomial in t."""
    tx = bivar_to_t_on_edge(px, a_pt, d)
    ty = bivar_to_t_on_edge(py, a_pt, d)
    dx, dy = d
    return up_add(up_scale(tx, dy), up_scale(ty, -dx))


def edge_list(poly):
    n = len(poly)
    out = []
    for i in range(n):
        a = poly[i]
        b = poly[(i + 1) % n]
        out.append((a, (b[0] - a[0], b[1] - a[1])))
    return out


def face_moment_rows(poly, basis, r):
    rows = []
    for a_pt, d in edge_list(poly):
        for i in range(r + 1):
            row = []
            for px, py in basis:
                flux = edge_flux_t(px, py, a_pt, d)
                row.append(up_integral(up_mul(flux, legendre_t(i))))
            rows.append(row)
    return rows


def trace_eval_rows(poly, basis, r):
    """Evaluate q.(dy,-dx) at r+1 distinct points per edge."""
    rows = []
    for a_pt, d in edge_list(poly):
        for j in range(r + 1):
            t = Fraction(j, r + 1) if r > 0 else Fraction(0)
            row = []
            for px, py in basis:
                flux = edge_flux_t(px, py, a_pt, d)
                row.append(up_eval(flux, t))
            rows.append(row)
    return rows


def div_rows(basis, pressure_monomials):
    rows = []
    for mon in pressure_monomials:
        row = []
        for px, py in basis:
            divp = padd(pderiv_x(px), pderiv_y(py))
            row.append(divp.get(mon, Fraction(0)))
        rows.append(row)
    return rows


def integral_of_poly_times_monomial(moments, poly, a, b):
    total = Fraction(0)
    for (ma, mb), c in poly.items():
        total += c * moments.integral(ma + a, mb + b)
    return total


def standard_interior_rows(moments, basis, r):
    """Triangle-style interior moments: both components against P_{r-1}."""
    if r <= 0:
        return []
    mon = p_monomials(r - 1)
    rows = []
    for i in (0, 1):
        for a, b in mon:
            row = []
            for px, py in basis:
                p = px if i == 0 else py
                row.append(integral_of_poly_times_monomial(moments, p, a, b))
            rows.append(row)
    return rows


def quad_interior_rows(moments, basis, r):
    """Reference-quad interior moments used by build_reference(quad, r)."""
    rows = []
    xmons = [(a, b) for a in range(r) for b in range(r + 1)]
    ymons = [(a, b) for a in range(r + 1) for b in range(r)]
    for which, mon in ((0, xmons), (1, ymons)):
        for a, b in mon:
            row = []
            for px, py in basis:
                p = px if which == 0 else py
                row.append(integral_of_poly_times_monomial(moments, p, a, b))
            rows.append(row)
    return rows


# ---------------------------------------------------------------------------
# polygon tests
# ---------------------------------------------------------------------------
def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def polygon_area2(poly):
    s = 0
    for i in range(len(poly)):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % len(poly)]
        s += x1 * y2 - x2 * y1
    return s


def strictly_convex(poly):
    n = len(poly)
    if n < 3:
        return False
    signs = []
    for i in range(n):
        c = cross(poly[i], poly[(i + 1) % n], poly[(i + 2) % n])
        signs.append(c)
    return all(c > 0 for c in signs)


def convex_hull(points):
    """Monotone chain; returns strictly convex CCW hull vertices (no collinear)."""
    pts = sorted(set(points))
    if len(pts) <= 2:
        return pts
    lower = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def polygon_case(poly, r, name=None):
    poly = [(Fraction(x), Fraction(y)) for x, y in poly]
    moments = PolygonMoments(poly)
    basis = basis_polygon_Vr(r)
    dim_v = len(basis)
    dim_pr = (r + 1) * (r + 2) // 2
    face = face_moment_rows(poly, basis, r)
    trace = trace_eval_rows(poly, basis, r)
    r_face = rank_matrix(face)
    r_trace = rank_matrix(trace)
    pomons = p_monomials(r)
    r_div = rank_matrix(div_rows(basis, pomons))
    interior = standard_interior_rows(moments, basis, r)
    r_combined = rank_matrix(face + interior)
    combined_rows = len(face) + len(interior)
    return {
        "name": name,
        "n_edges": len(poly),
        "r": r,
        "vertices": [[str(x), str(y)] for x, y in poly],
        "strictly_convex": strictly_convex(poly),
        "dim_Vr": dim_v,
        "dim_Pr": dim_pr,
        "face_functionals": len(face),
        "rank_face_moments": r_face,
        "rank_normal_trace_eval": r_trace,
        "dim_ker_face": dim_v - r_face,
        "dim_cokernel_face": len(face) - r_face,
        "rank_div_to_Pr": r_div,
        "face_surjective": r_face == len(face),
        "face_injective": r_face == dim_v,
        "face_only_square_unisolvent": (
            len(face) == dim_v and r_face == dim_v
        ),
        "combined_standard_interior": {
            "rows": combined_rows,
            "rank": r_combined,
            "dim_Vr": dim_v,
            "square": combined_rows == dim_v,
            "full_rank_equals_dim_Vr": r_combined == dim_v,
        },
        "_matrices": {
            "face_moments": [[str(x) for x in row] for row in face],
            "div": [[str(x) for x in row] for row in div_rows(basis, pomons)],
        },
        "geometry": {
            "area": str(polygon_area2(poly) / 2),
            "note": "rank uses exact rationals; face normal is unnormalized "
                    "(dy,-dx) times dt, equal to q.n ds with unit normal",
        },
    }


# ---------------------------------------------------------------------------
# reference adapter spaces
# ---------------------------------------------------------------------------
def reference_triangle_case(r):
    poly = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)),
            (Fraction(0), Fraction(1))]
    moments = PolygonMoments(poly)
    basis = basis_polygon_Vr(r)
    dim_v = len(basis)
    face = face_moment_rows(poly, basis, r)
    interior = standard_interior_rows(moments, basis, r)
    pomons = p_monomials(r)
    div = div_rows(basis, pomons)
    r_face = rank_matrix(face)
    r_int = rank_matrix(interior)
    r_comb = rank_matrix(face + interior)
    r_div = rank_matrix(div)
    return {
        "space": "triangle RT_r = (P_r)^2 + x H_r",
        "r": r,
        "dim_flux": dim_v,
        "dim_pressure_P_r": len(pomons),
        "face_functionals": len(face),
        "interior_functionals": len(interior),
        "rank_face_moments": r_face,
        "dim_ker_face": dim_v - r_face,
        "rank_interior": r_int,
        "combined_rows": len(face) + len(interior),
        "rank_combined_DOF": r_comb,
        "full_local_DOF_unisolvent": (
            len(face) + len(interior) == dim_v and r_comb == dim_v
        ),
        "rank_div_to_P_r": r_div,
        "div_surjective_onto_P_r": r_div == len(pomons),
        "_matrices": {
            "face_moments": [[str(x) for x in row] for row in face],
            "interior": [[str(x) for x in row] for row in interior],
            "div": [[str(x) for x in row] for row in div],
        },
    }


def reference_quad_case(r):
    poly = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)),
            (Fraction(1), Fraction(1)), (Fraction(0), Fraction(1))]
    moments = PolygonMoments(poly)
    basis = basis_tensor_quad(r)
    dim_t = len(basis)
    face = face_moment_rows(poly, basis, r)
    interior = quad_interior_rows(moments, basis, r)
    qmons = [(a, b) for a in range(r + 1) for b in range(r + 1)]
    div = div_rows(basis, qmons)
    r_face = rank_matrix(face)
    r_int = rank_matrix(interior)
    r_comb = rank_matrix(face + interior)
    r_div = rank_matrix(div)
    return {
        "space": "tensor quad RT_r = Q_{r+1,r} x Q_{r,r+1}",
        "r": r,
        "dim_flux": dim_t,
        "dim_pressure_Q_rr": len(qmons),
        "face_functionals": len(face),
        "interior_functionals": len(interior),
        "rank_face_moments": r_face,
        "dim_ker_face": dim_t - r_face,
        "rank_interior": r_int,
        "combined_rows": len(face) + len(interior),
        "rank_combined_DOF": r_comb,
        "full_local_DOF_unisolvent": (
            len(face) + len(interior) == dim_t and r_comb == dim_t
        ),
        "rank_div_to_Q_rr": r_div,
        "div_surjective_onto_Q_rr": r_div == len(qmons),
        "_matrices": {
            "face_moments": [[str(x) for x in row] for row in face],
            "interior": [[str(x) for x in row] for row in interior],
            "div": [[str(x) for x in row] for row in div],
        },
    }


def main():
    named_polygons = {
        "triangle_unit": [(0, 0), (1, 0), (0, 1)],
        "triangle_skew": [(0, 0), (3, 0), (1, 2)],
        "square_unit": [(0, 0), (1, 0), (1, 1), (0, 1)],
        "parallelogram_skew": [(0, 0), (2, 0), (3, 1), (1, 1)],
        "quad_nonparallelogram_probe": [(0, 0), (2, 0), (3, 1), (0, 2)],
        "quad_nonparallelogram_2": [(0, 0), (3, 0), (4, 2), (1, 3)],
        "pentagon_probe": [(0, 0), (2, 0), (3, 1), (1, 3), (0, 2)],
        "pentagon_symmetric": [(0, 0), (4, 0), (5, 2), (2, 4), (-1, 2)],
        "pentagon_irregular": [(0, 0), (5, 0), (6, 2), (2, 5), (-1, 1)],
        "hexagon_probe": [(0, 0), (2, 0), (3, 1), (2, 3), (0, 3), (-1, 2)],
        "hexagon_symmetric": [(0, 0), (4, 0), (5, 2), (4, 4), (0, 4), (-1, 2)],
        "hexagon_irregular": [(0, 0), (5, 0), (6, 1), (4, 4), (2, 5), (-1, 2)],
    }

    results = []
    matrices = {}
    for name, poly in named_polygons.items():
        for r in (1, 2, 3):
            case = polygon_case(poly, r, name)
            key = f"{name}_r{r}"
            case["case"] = key
            matrices[key] = case.pop("_matrices")
            results.append(case)

    # deterministic random strictly convex rational polygons (r = 1, 2)
    rng = random.Random(20261216)
    sweep_cases = []
    collected = {}
    tries = 0
    while tries < 4000 and sum(len(v) for v in collected.values()) < 60:
        tries += 1
        pts = [(rng.randint(-12, 12), rng.randint(-12, 12))
               for _ in range(rng.randint(8, 18))]
        hull = convex_hull(pts)
        n = len(hull)
        if 3 <= n <= 7:
            bucket = collected.setdefault(n, [])
            # keep a few geometrically distinct hulls per edge count
            if len(bucket) < 4 and hull not in bucket:
                bucket.append(hull)
    sweep_summary = []
    for n in sorted(collected):
        for r in (1, 2):
            ranks = []
            for hull in collected[n]:
                poly = [(Fraction(x), Fraction(y)) for x, y in hull]
                moments = PolygonMoments(poly)
                basis = basis_polygon_Vr(r)
                face = face_moment_rows(poly, basis, r)
                ranks.append(rank_matrix(face))
            dim_v = (r + 1) * (r + 3)
            m = n * (r + 1)
            expected = min(dim_v, m)
            sweep_summary.append({
                "n_edges": n,
                "r": r,
                "polygons_tested": len(collected[n]),
                "dim_Vr": dim_v,
                "face_functionals": m,
                "rank_list": ranks,
                "expected_min_dim_face": expected,
                "all_rank_equals_expected": all(x == expected for x in ranks),
            })
            for k, hull in enumerate(collected[n]):
                case = polygon_case(hull, r, f"random_n{n}_{k}")
                key = f"random_n{n}_{k}_r{r}"
                case["case"] = key
                case["random_sweep"] = True
                case.pop("_matrices")
                sweep_cases.append(case)

    # degeneracy example: triangle with one edge split by a collinear vertex
    degenerate = {
        "triangle_edge_split": [(0, 0), (1, 0), (2, 0), (0, 1)],
    }
    degenerate_results = []
    for name, poly in degenerate.items():
        for r in (1, 2):
            case = polygon_case(poly, r, name)
            case["case"] = f"{name}_r{r}"
            case["strictly_convex"] = strictly_convex(
                [(Fraction(x), Fraction(y)) for x, y in poly]
            )
            case["note"] = ("weakly convex: consecutive collinear vertices; "
                            "face moment map loses rank relative to min(dimV,m)")
            matrices[case["case"]] = case.pop("_matrices")
            degenerate_results.append(case)

    tri_cases = [reference_triangle_case(r) for r in (1, 2, 3)]
    quad_cases = [reference_quad_case(r) for r in (1, 2, 3)]
    for case in tri_cases:
        key = f"reference_triangle_r{case['r']}"
        matrices[key] = case.pop("_matrices")
    for case in quad_cases:
        key = f"reference_tensor_quad_r{case['r']}"
        matrices[key] = case.pop("_matrices")

    # independent cross-check against the pre-existing probe results (read-only)
    probe_cross_check = []
    probe_path = HERE.parents[3] / "probe" / "energy" / "pf-rt-polygon" / "results.json"
    if probe_path.exists():
        probe = json.loads(probe_path.read_text())
        probe_name_map = {
            "triangle_control": "triangle_unit",
            "parallelogram_control": "square_unit",
            "convex_quad_nonparallelogram": "quad_nonparallelogram_probe",
            "convex_pentagon": "pentagon_probe",
            "convex_hexagon": "hexagon_probe",
        }
        for item in probe.get("polynomial_rt_space_tests", []):
            ours = next(
                c for c in results
                if c["name"] == probe_name_map[item["polygon"]]
                and c["r"] == item["r"]
            )
            pairs = {
                "dim_Vr": (item["dim_Vr"], ours["dim_Vr"]),
                "face_functionals": (
                    item["face_functionals"], ours["face_functionals"]
                ),
                "rank_face_moments": (
                    item["rank_face_normal_moments"],
                    ours["rank_face_moments"],
                ),
                "rank_div_to_Pr": (
                    item["rank_div_to_Pr"], ours["rank_div_to_Pr"]
                ),
                "dim_Pr": (item["dim_Pr"], ours["dim_Pr"]),
            }
            probe_cross_check.append({
                "probe_polygon": item["polygon"],
                "our_case": ours["name"],
                "r": item["r"],
                "matches": all(a == b for a, b in pairs.values()),
                "pairs": {k: [a, b] for k, (a, b) in pairs.items()},
            })
    lean_check = lean_rt1_dof_matrix_check()

    out = {
        "audit": "independent exact-rational local-space rank audit",
        "evidence": "E0 (exact Fraction arithmetic; no floating point used)",
        "script": str(Path(__file__).resolve()),
        "formula": {
            "V_r": "V_r(K)=(P_r(K))^2 + x H_r(K); dim V_r=(r+1)(r+3)",
            "face_moments": "n_e*(r+1) functionals deg<=r",
            "div_image": "div V_r = P_r, dim P_r=(r+1)(r+2)/2 for r>=1",
            "tensor_quad": "RT_r(Q)=Q_{r+1,r} x Q_{r,r+1}; dim=2(r+1)(r+2)",
            "quad_pressure": "Q_{r,r}; dim=(r+1)^2",
        },
        "named_polygon_tests": results,
        "random_convex_sweep_summary": sweep_summary,
        "random_convex_cases": sweep_cases,
        "degenerate_examples": degenerate_results,
        "reference_triangle": tri_cases,
        "reference_tensor_quad": quad_cases,
        "cross_check_existing_probe": probe_cross_check,
        "lean_rt1_dof_matrix_check": lean_check,
        "matrices_reproduced_exactly": matrices,
    }
    outpath = HERE / "exact_rank_results.json"
    outpath.write_text(json.dumps(out, indent=2) + "\n")

    # compact human-readable summary
    print("V_r polygon tests (exact):")
    print("name                              r n_e dimV face rankF ker coker rankDiv")
    for case in results:
        print(f"{case['name']:<33} {case['r']} {case['n_edges']:>3} "
              f"{case['dim_Vr']:>4} {case['face_functionals']:>4} "
              f"{case['rank_face_moments']:>5} {case['dim_ker_face']:>3} "
              f"{case['dim_cokernel_face']:>5} {case['rank_div_to_Pr']:>7}")
    print("\nRandom convex sweep:")
    for row in sweep_summary:
        print(row)
    print("\nDegenerate examples:")
    for case in degenerate_results:
        print(f"  {case['case']}: n_e={case['n_edges']} r={case['r']} "
              f"dimV={case['dim_Vr']} face={case['face_functionals']} "
              f"rankF={case['rank_face_moments']} ker={case['dim_ker_face']}")
    print("\nReference triangle RT_r:")
    for case in tri_cases:
        print(f"  r={case['r']} dim={case['dim_flux']} "
              f"face={case['face_functionals']} int={case['interior_functionals']} "
              f"rankF={case['rank_face_moments']} "
              f"rankDOF={case['rank_combined_DOF']} "
              f"rankDiv={case['rank_div_to_P_r']}")
    print("\nReference tensor quad RT_r:")
    for case in quad_cases:
        print(f"  r={case['r']} dim={case['dim_flux']} "
              f"face={case['face_functionals']} int={case['interior_functionals']} "
              f"rankF={case['rank_face_moments']} "
              f"rankDOF={case['rank_combined_DOF']} "
              f"rankDiv={case['rank_div_to_Q_rr']}")
    print(f"\nwrote {outpath}")


if __name__ == "__main__":
    main()
