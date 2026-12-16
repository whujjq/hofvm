"""Exact-rational checks for candidate enriched RT local spaces.

Independent artifact for 02_candidate_space_constructions.md.  No existing
implementation, spec, README or ledger is modified.

Run:
  ~/miniconda3/envs/py312/bin/python \
      research/energy/compatible-flux-spaces/02_artifacts/check_enriched_rt.py

All claims below are E0 (exact SymPy rationals) on the two polygons used by
probe/energy/pf-rt-polygon.  This is a single-cell algebra check only.  It
checks (i) RT_r face-moment deficiency + Farkas dual certificates, (ii) the
moment-only space W_m = {v in (P_m)^2 : div v in P_r}, and (iii) the strict
H(div) space {v in (P_m)^2 : normal trace degree <= r, div v in P_r}.  The
latter is the space relevant to a pressure-P_r, degree-r face-moment mixed
element; its face-moment rank saturates on the tested polygons.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROBE = ROOT / "probe" / "energy" / "pf-rt-polygon" / "probe.py"
spec = importlib.util.spec_from_file_location("_probe_mod", PROBE)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

X, Y, T = mod.X, mod.Y, mod.T
_vertices = mod._vertices
_edge_data = mod._edge_data
_integrate_t = mod._integrate_t
_monomial_integral_fn = mod._monomial_integral_fn
_basis_vectors = mod._basis_vectors


def monomials(max_total):
    out = []
    for total in range(max_total + 1):
        for a in range(total + 1):
            out.append((a, total - a))
    return out


def poly_vec_basis(m):
    """All vector monomials (vx, vy) of total degree <= m."""
    vecs = []
    for a, b in monomials(m):
        vecs.append((X**a * Y**b, sp.Integer(0)))
    for a, b in monomials(m):
        vecs.append((sp.Integer(0), X**a * Y**b))
    return vecs


def face_rows(poly, vecs, r):
    rows = []
    edges = _edge_data(poly)
    for a, b, dx, dy, nx, ny in edges:
        xt, yt = a[0] + dx * T, a[1] + dy * T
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


def div_rows(vecs, r):
    """div : span(vecs) -> P_r, coefficients in monomials of P_r."""
    mon = monomials(r)
    cols = []
    for vx, vy in vecs:
        div = sp.expand(sp.diff(vx, X) + sp.diff(vy, Y))
        p = sp.Poly(div, X, Y)
        cols.append([p.coeff_monomial(X**a * Y**b) for a, b in mon])
    return sp.Matrix(cols).T


def report(poly, vecs, r, label):
    F = face_rows(poly, vecs, r)
    D = div_rows(vecs, r)
    C = F.col_join(D)
    dim = len(vecs)
    target_face = len(poly) * (r + 1)
    n_r = (r + 1) * (r + 2) // 2
    d_min = target_face + n_r - 1
    out = {
        "label": label,
        "n_edges": len(poly),
        "r": r,
        "dim": dim,
        "face_target": target_face,
        "dim_target_pair": d_min,
        "rank_face": int(F.rank()),
        "rank_div": int(D.rank()),
        "rank_combined_face_div": int(C.rank()),
        "dim_ker_face": int(dim - F.rank()),
        "rank_combined_if_face_surjective": (
            int(F.rank()) == target_face
        ),
    }
    if F.rank() == target_face:
        # div restricted to ker(face): rank = comb rank - face rank
        out["rank_div_on_ker_face"] = int(C.rank() - F.rank())
        out["ker_face_dim"] = int(dim - target_face)
        out["full_moment_capacity"] = bool(
            D.rank() == n_r
            and dim - target_face >= n_r - 1
            and C.rank() - F.rank() >= n_r - 1
        )
    return out


def rt_obstruction_certificate(poly, r=1):
    vecs, mon = _basis_vectors(r)
    F = face_rows(poly, vecs, r)
    N = F.T.nullspace()
    return {
        "label": "RT_r face-moment dual certificate",
        "polygon": str(poly),
        "r": r,
        "dim_RT": len(vecs),
        "face_rows": len(poly) * (r + 1),
        "rank_face": int(F.rank()),
        "nullspace_dim": int(len(N)),
        "certificate_vectors": [
            [str(sp.simplify(c)) for c in v] for v in N
        ],
        "certificate_check_Ft_c_zero": all(
            all(sp.simplify(c) == 0 for c in (F.T * v)) for v in N
        ),
    }


def w3_hexagon_minimal():
    """r=1, hexagon: W_3={v in (P_3)^2: div v in P_1}; build explicit
    14-dimensional minimal subspace containing RT_1."""
    poly = POLYGONS["convex_hexagon"]
    r = 1
    vecs3 = poly_vec_basis(3)
    # constraints: div v has zero coefficients on degree-2 monomials
    D2 = div_rows(vecs3, 2)  # 6 rows: monomials of P_2
    mon2 = monomials(2)
    deg2_rows = [i for i, (a, b) in enumerate(mon2) if a + b == 2]
    constraints = D2[deg2_rows, :]
    ns = constraints.nullspace()
    W3 = []
    for c in ns:
        vx = sum(sp.simplify(c[i]) * vecs3[i][0] for i in range(len(vecs3)))
        vy = sum(sp.simplify(c[i]) * vecs3[i][1] for i in range(len(vecs3)))
        W3.append((sp.expand(vx), sp.expand(vy)))

    def rank_of(space):
        return int(
            face_rows(poly, space, r).col_join(div_rows(space, r)).rank()
        )

    rt1, _ = _basis_vectors(1)
    selected = list(rt1)
    n_rt = len(rt1)
    current_rank = rank_of(selected)
    chosen_extras = []
    for i, v in enumerate(W3):
        trial = selected + [v]
        new_rank = rank_of(trial)
        if new_rank > current_rank:
            selected = trial
            chosen_extras.append(i)
            current_rank = new_rank
        if current_rank == 14:
            break
    # collect the basis vectors of W3 that were selected (by recombination)
    # We rebuild the selected extras in terms of ns.
    extra_vecs = []
    for i in chosen_extras:
        c = ns[i]
        vx = sum(sp.simplify(c[j]) * vecs3[j][0] for j in range(len(vecs3)))
        vy = sum(sp.simplify(c[j]) * vecs3[j][1] for j in range(len(vecs3)))
        extra_vecs.append((sp.expand(vx), sp.expand(vy)))
    out = report(
        poly, selected, r, "W3 minimal 14-dim subspace containing RT_1"
    )
    out["dim_W3"] = len(W3)
    out["n_RT1_basis"] = n_rt
    out["n_extra_W3_basis"] = len(extra_vecs)
    out["extra_basis_in_W3_indices"] = chosen_extras
    out["dim_selected"] = len(selected)
    out["extra_basis_polynomials"] = [
        (str(vx), str(vy)) for vx, vy in extra_vecs
    ]
    return out



def w_m_basis(poly, r, m):
    """Basis of W_m(r) = {v in (P_m)^2 : div v in P_r}, m > r."""
    vecs_m = poly_vec_basis(m)
    D = div_rows(vecs_m, m - 1)  # div: (P_m)^2 -> P_{m-1}
    mon = monomials(m - 1)
    rows = [i for i, (a, b) in enumerate(mon) if a + b > r]
    if not rows:
        return vecs_m
    ns = D[rows, :].nullspace()
    out = []
    for c in ns:
        vx = sum(sp.simplify(c[i]) * vecs_m[i][0] for i in range(len(vecs_m)))
        vy = sum(sp.simplify(c[i]) * vecs_m[i][1] for i in range(len(vecs_m)))
        out.append((sp.expand(vx), sp.expand(vy)))
    return out


def w_m_rank_test(poly, r, m):
    W = w_m_basis(poly, r, m)
    F = face_rows(poly, W, r)
    D = div_rows(W, r)
    C = F.col_join(D)
    n_r = (r + 1) * (r + 2) // 2
    d_min = len(poly) * (r + 1) + n_r - 1
    return {
        "n_edges": len(poly),
        "r": r,
        "m": m,
        "dim_W_m": len(W),
        "face_target": len(poly) * (r + 1),
        "dim_target_pair": d_min,
        "rank_face": int(F.rank()),
        "rank_div": int(D.rank()),
        "rank_combined_face_div": int(C.rank()),
        "dimension_necessary_condition": bool(len(W) >= d_min),
        "full_moment_capacity_rank_condition": bool(
            F.rank() == len(poly) * (r + 1)
            and D.rank() == n_r
            and C.rank() == d_min
        ),
    }


def minimal_subspace(poly, r, max_m=4):
    """Find first m>=r+1 with full combined rank and greedily select a
    d_min-dimensional subspace of W_m containing RT_r with (trace,div)
    bijective onto the compatible hyperplane."""
    n_r = (r + 1) * (r + 2) // 2
    d_min = len(poly) * (r + 1) + n_r - 1
    for m in range(r + 1, max_m + 1):
        W = w_m_basis(poly, r, m)
        F = face_rows(poly, W, r)
        D = div_rows(W, r)
        C = F.col_join(D)
        if not (
            len(W) >= d_min
            and F.rank() == len(poly) * (r + 1)
            and D.rank() == n_r
            and C.rank() == d_min
        ):
            continue
        rt, _ = _basis_vectors(r)
        # confirm RT_r is in the span of W (rank check) and start from it
        selected = list(rt)
        current = int(face_rows(poly, selected, r).col_join(
            div_rows(selected, r)).rank())
        chosen = []
        for i, v in enumerate(W):
            trial = selected + [v]
            new = int(face_rows(poly, trial, r).col_join(
                div_rows(trial, r)).rank())
            if new > current:
                selected = trial
                chosen.append(i)
                current = new
            if current == d_min:
                break
        if current != d_min:
            continue
        return {
            "n_edges": len(poly),
            "r": r,
            "m": m,
            "dim_W_m": len(W),
            "dim_selected": len(selected),
            "dim_target_pair": d_min,
            "n_RT_basis": len(rt),
            "n_extra_W_basis": len(chosen),
            "extra_W_basis_indices": chosen,
            "extra_basis_polynomials": [
                (str(W[i][0]), str(W[i][1])) for i in chosen
            ],
            "rank_face_selected": int(face_rows(poly, selected, r).rank()),
            "rank_div_selected": int(div_rows(selected, r).rank()),
            "rank_combined_selected": int(
                face_rows(poly, selected, r).col_join(
                    div_rows(selected, r)).rank()),
        }
    return None



def hdiv_space(poly, r, m):
    """Maximal subspace of (P_m)^2 with normal trace degree <= r on every
    edge AND div in P_r (strict H(div) conformity + fixed pressure P_r).

    NOTE: without the div constraint the face-rank numbers are not those of a
    pressure-P_r mixed space; both constraints are imposed here.
    """
    vecs_m = poly_vec_basis(m)
    rows = []
    for l in range(r + 1, m + 1):
        rows.append(_face_single_degree(poly, vecs_m, l))
    # div v in P_r: zero coefficients on monomials of degree > r in P_{m-1}
    Dfull = div_rows(vecs_m, m - 1)
    mon = monomials(m - 1)
    for i, (a, b) in enumerate(mon):
        if a + b > r:
            rows.append(Dfull[i, :])
    if not rows:
        return vecs_m
    C = sp.Matrix.vstack(*rows)
    ns = C.nullspace()
    out = []
    for c in ns:
        vx = sum(sp.simplify(c[i]) * vecs_m[i][0] for i in range(len(vecs_m)))
        vy = sum(sp.simplify(c[i]) * vecs_m[i][1] for i in range(len(vecs_m)))
        out.append((sp.expand(vx), sp.expand(vy)))
    return out


def _face_single_degree(poly, vecs, l):
    rows = []
    edges = _edge_data(poly)
    leg = sp.legendre(l, 2 * T - 1)
    for a, b, dx, dy, nx, ny in edges:
        xt, yt = a[0] + dx * T, a[1] + dy * T
        row = []
        for vx, vy in vecs:
            nflux = nx * vx.subs({X: xt, Y: yt}) + ny * vy.subs(
                {X: xt, Y: yt}
            )
            row.append(_integrate_t(nflux * leg))
        rows.append(row)
    return sp.Matrix(rows)


def hdiv_rank_test(poly, r, m):
    H = hdiv_space(poly, r, m)
    F = face_rows(poly, H, r)
    D = div_rows(H, r)
    C = F.col_join(D)
    n_r = (r + 1) * (r + 2) // 2
    d_min = len(poly) * (r + 1) + n_r - 1
    return {
        "n_edges": len(poly),
        "r": r,
        "m": m,
        "dim_H_m": len(H),
        "face_target": len(poly) * (r + 1),
        "dim_target_pair": d_min,
        "rank_face": int(F.rank()),
        "rank_div": int(D.rank()),
        "rank_combined_face_div": int(C.rank()),
        "full_moment_capacity_rank_condition": bool(
            F.rank() == len(poly) * (r + 1)
            and D.rank() == n_r
            and C.rank() == d_min
        ),
    }


def minimal_hdiv_subspace(poly, r, max_m=5):
    n_r = (r + 1) * (r + 2) // 2
    d_min = len(poly) * (r + 1) + n_r - 1
    for m in range(r + 1, max_m + 1):
        H = hdiv_space(poly, r, m)
        if len(H) < d_min:
            continue
        F = face_rows(poly, H, r)
        D = div_rows(H, r)
        if not (
            F.rank() == len(poly) * (r + 1)
            and D.rank() == n_r
            and F.col_join(D).rank() == d_min
        ):
            continue
        rt, _ = _basis_vectors(r)
        selected = list(rt)
        current = int(face_rows(poly, selected, r).col_join(
            div_rows(selected, r)).rank())
        chosen = []
        for i, v in enumerate(H):
            trial = selected + [v]
            new = int(face_rows(poly, trial, r).col_join(
                div_rows(trial, r)).rank())
            if new > current:
                selected = trial
                chosen.append(i)
                current = new
            if current == d_min:
                break
        if current != d_min:
            continue
        return {
            "n_edges": len(poly),
            "r": r,
            "m": m,
            "dim_H_m": len(H),
            "dim_selected": len(selected),
            "dim_target_pair": d_min,
            "n_RT_basis": len(rt),
            "n_extra_H_basis": len(chosen),
            "extra_H_basis_indices": chosen,
            "extra_basis_polynomials": [
                (str(H[i][0]), str(H[i][1])) for i in chosen
            ],
            "rank_face_selected": int(face_rows(poly, selected, r).rank()),
            "rank_div_selected": int(div_rows(selected, r).rank()),
            "rank_combined_selected": int(
                face_rows(poly, selected, r).col_join(
                    div_rows(selected, r)).rank()),
        }
    return None


def minimal_degree_table(r_values=(1, 2, 3, 4), n_values=(3, 4, 5, 6, 7, 8, 10, 12)):
    rows = []
    for r in r_values:
        n_r = (r + 1) * (r + 2) // 2
        for n_e in n_values:
            d_min = n_e * (r + 1) + n_r - 1
            d_rt = (r + 1) * (r + 3)
            m = r + 1
            while (m + 1) * (m + 4) // 2 + n_r < d_min:
                m += 1
            rows.append(
                {
                    "r": r,
                    "n_edges": n_e,
                    "dim_RT_r": d_rt,
                    "minimal_dim_target": d_min,
                    "minimal_enrichment_dim": max(0, d_min - d_rt),
                    "minimal_polynomial_degree_m": m,
                }
            )
    return rows


POLYGONS = {
    "convex_pentagon": _vertices([(0, 0), (2, 0), (3, 1), (1, 3), (0, 2)]),
    "convex_hexagon": _vertices(
        [(0, 0), (2, 0), (3, 1), (2, 3), (0, 3), (-1, 2)]
    ),
}


def main():
    res = {"evidence": "E0 exact SymPy rational algebra; single-cell only"}
    polys = {}
    for name, poly in POLYGONS.items():
        r = 1
        rt = report(poly, _basis_vectors(r)[0], r, f"RT_1 on {name}")
        p2 = report(poly, poly_vec_basis(2), r, f"(P_2)^2 on {name}")
        r2 = 2
        p3 = report(poly, poly_vec_basis(3), r2, f"(P_3)^2 on {name} (r=2)")
        polys[name] = {"RT_r1": rt, "P2sq_r1": p2, "P3sq_r2": p3}
    res["polygon_rank_tests"] = polys
    res["rt_obstruction_certificates"] = [
        rt_obstruction_certificate(POLYGONS["convex_pentagon"], 1),
        rt_obstruction_certificate(POLYGONS["convex_hexagon"], 1),
    ]
    res["hexagon_r1_minimal_degree3_candidate"] = w3_hexagon_minimal()
    res["w_m_rank_tests"] = [
        w_m_rank_test(POLYGONS[name], r, m)
        for name in ("convex_pentagon", "convex_hexagon")
        for r, m in ((1, 2), (1, 3), (2, 3), (2, 4))
    ]
    res["minimal_subspace_certificates"] = [
        minimal_subspace(POLYGONS["convex_pentagon"], 1),
        minimal_subspace(POLYGONS["convex_hexagon"], 1),
        minimal_subspace(POLYGONS["convex_pentagon"], 2),
        minimal_subspace(POLYGONS["convex_hexagon"], 2),
    ]
    res["hdiv_trace_rank_tests"] = [
        hdiv_rank_test(POLYGONS[name], r, m)
        for name in ("convex_pentagon", "convex_hexagon")
        for r, m in ((1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5))
    ] + [
        hdiv_rank_test(POLYGONS["convex_hexagon"], 1, 6),
        hdiv_rank_test(POLYGONS["convex_hexagon"], 1, 7),
        hdiv_rank_test(POLYGONS["convex_pentagon"], 1, 6),
    ]
    res["minimal_hdiv_subspace_certificates"] = [
        minimal_hdiv_subspace(POLYGONS["convex_pentagon"], 1),
        minimal_hdiv_subspace(POLYGONS["convex_hexagon"], 1),
    ]
    res["minimal_degree_table_dimension_necessary_only"] = minimal_degree_table()
    outpath = HERE / "enriched_rt_checks.json"
    outpath.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
