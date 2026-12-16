"""Exact rational r=1 MFD on the unit square, showing mu_E non-uniqueness.

E0 artifact for 03_energy_spd_analysis.md.  The construction follows
Gyrya-Lipnikov-Manzini (2016) as recorded in
research/energy/literature/notes/mfd.md and implemented for pentagons/hexagons
in probe/energy/pf-rt-polygon/probe.py.  This script re-runs the same exact
rational algebra on the simpler unit square and certifies:

  * M_E(mu) = M_0 + mu * P with M_0 = R (N^T R)^{-1} R^T,
    P = I - N (N^T N)^{-1} N^T;
  * N^T R symmetric SPD, M_0 N = R, M_E(mu) N = R;
  * M_E(mu) is exactly SPD for several positive mu, including
    mu = tr(M_0), 2 tr(M_0), and mu = 1;
  * the metrics for different mu are different (so the consistency condition
    M N = R alone does not determine M);
  * dim X = 4*3 + 2 = 14, dim Q = 3, rank(DIV) = 3, rank N = 9.

Run:  python3 research/energy/compatible-flux-spaces/03_artifacts/mfd_square_mu_exact.py
"""
from __future__ import annotations

import json
from pathlib import Path

import sympy as sp

X, Y, T = sp.symbols("X Y T")
ZERO = sp.Integer(0)


def _integrate_t(expr):
    p = sp.Poly(sp.expand(expr), T)
    out = ZERO
    for (power,), coeff in p.terms():
        out += coeff / sp.Integer(power + 1)
    return sp.simplify(out)


def _monomial_integral_fn(poly):
    v0 = poly[0]
    cache = {}

    def integral(a, b):
        key = (int(a), int(b))
        if key in cache:
            return cache[key]
        total = ZERO
        xi, eta = sp.symbols("xi eta")
        for i in range(1, len(poly) - 1):
            v1, v2 = poly[i], poly[i + 1]
            j00, j01 = v1[0] - v0[0], v2[0] - v0[0]
            j10, j11 = v1[1] - v0[1], v2[1] - v0[1]
            detj = j00 * j11 - j01 * j10
            x = v0[0] + j00 * xi + j01 * eta
            y = v0[1] + j10 * xi + j11 * eta
            expr = sp.expand(x**key[0] * y**key[1])
            p = sp.Poly(expr, xi, eta)
            val = ZERO
            for (ia, ib), c in p.terms():
                val += c * sp.factorial(ia) * sp.factorial(ib) / sp.factorial(ia + ib + 2)
            total += detj * val
        total = sp.simplify(total)
        cache[key] = total
        return total

    return integral


def _edge_data(poly):
    out = []
    for i in range(len(poly)):
        a, b = poly[i], poly[(i + 1) % len(poly)]
        dx, dy = b[0] - a[0], b[1] - a[1]
        out.append((a, b, dx, dy, dy, -dx))
    return out


def _spd_exact(M):
    if sp.simplify(M - M.T) != sp.zeros(*M.shape):
        return False, "not symmetric"
    for k in range(1, M.shape[0] + 1):
        d = sp.factor(M[:k, :k].det())
        if not (d > 0):
            return False, f"leading principal minor {k} is not positive"
    return True, "all leading principal minors > 0"


def mfd_local_r1_square():
    poly = [(sp.Rational(0), sp.Rational(0)),
            (sp.Rational(1), sp.Rational(0)),
            (sp.Rational(1), sp.Rational(1)),
            (sp.Rational(0), sp.Rational(1))]
    integral = _monomial_integral_fn(poly)
    area = integral(0, 0)
    edges = _edge_data(poly)
    n_edges = len(edges)
    r = 1
    n_face_local = r + 2  # 3 moments per edge
    n_scalar = (r + 1) * (r + 2) // 2  # dim P_1 = 3

    def int_poly(expr):
        p = sp.Poly(sp.expand(expr), X, Y)
        return sum(c * integral(a, b) for (a, b), c in p.terms())

    # orthogonal rational basis of P_1(K): 1, x-cx, (y-cy) - c21*(x-cx)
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

    n_face_dofs = n_edges * n_face_local
    n_cell_flux = n_scalar - 1
    dim_x = n_face_dofs + n_cell_flux

    def face_dof_index(e, l):
        return e * n_face_local + l

    # discrete DIV matrix
    div_mat = sp.zeros(n_scalar, dim_x)
    for e, (a, b, dx, dy, nx, ny) in enumerate(edges):
        xt, yt = a[0] + dx * T, a[1] + dy * T
        for l in range(n_face_local):
            ghat = (2 * l + 1) * legs[l]
            for i, ph in enumerate(phis):
                val = _integrate_t(ghat * ph.subs({X: xt, Y: yt})) / area
                div_mat[i, face_dof_index(e, l)] = sp.simplify(val)
    for j in range(n_cell_flux):
        div_mat[j + 1, n_face_dofs + j] = -sp.Integer(1)

    # N: DOF vectors of grad(q) for nonconstant monomials q of P_3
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
                N[face_dof_index(e, l), qi] = sp.simplify(_integrate_t(nflux * legs[l]))
        for j in range(n_cell_flux):
            ggx, ggy = grads[j + 1]
            val = int_poly(gx * ggx + gy * ggy) / area
            N[n_face_dofs + j, qi] = sp.simplify(val)

    # R: R_j functional on X_E
    R = sp.zeros(dim_x, n_q)
    for qi, (a, b) in enumerate(q_mon):
        q = X**a * Y**b
        col = sp.zeros(dim_x, 1)
        for e, (v0, v1, dx, dy, nx, ny) in enumerate(edges):
            xt, yt = v0[0] + dx * T, v0[1] + dy * T
            qe = q.subs({X: xt, Y: yt})
            for l in range(n_face_local):
                col[face_dof_index(e, l)] += sp.simplify(
                    (2 * l + 1) * _integrate_t(legs[l] * qe)
                )
        avec = sp.zeros(n_scalar, 1)
        for i, (ph, dual) in enumerate(zip(phis, duals)):
            avec[i] = -sp.simplify(int_poly(dual * q))
        col += div_mat.T * avec
        for d in range(dim_x):
            R[d, qi] = sp.simplify(col[d])

    S = N.T * R
    S_sym = sp.simplify(S - S.T) == sp.zeros(n_q, n_q)
    S_spd, S_reason = _spd_exact(S) if S_sym else (False, "not symmetric")
    rank_N = int(N.rank())
    rank_div = int(div_mat.rank())

    result = {
        "polygon": "unit square",
        "r": r,
        "area": str(area),
        "dim_Q_scalar": n_scalar,
        "face_dofs": n_face_dofs,
        "cell_flux_dofs": n_cell_flux,
        "dim_X": dim_x,
        "rank_discrete_div": rank_div,
        "kernel_dim_discrete_div": dim_x - rank_div,
        "n_q_consistency_columns": n_q,
        "rank_N": rank_N,
        "NtR_symmetric": bool(S_sym),
        "NtR_spd": bool(S_spd),
        "NtR_spd_reason": S_reason,
    }

    assert S_spd and rank_N == n_q
    Sinv = S.inv()
    M0 = (R * Sinv * R.T).applyfunc(sp.simplify)
    NtN = N.T * N
    P = (sp.eye(dim_x) - N * NtN.inv() * N.T).applyfunc(sp.simplify)
    consistent0 = sp.simplify(M0 * N - R) == sp.zeros(dim_x, n_q)
    mu_star = sp.simplify(sum(M0[i, i] for i in range(dim_x)))
    metrics = {}
    for name, mu in [("mu_1", sp.Integer(1)), ("mu_trace", mu_star), ("mu_2trace", 2 * mu_star)]:
        Mmu = (M0 + mu * P).applyfunc(sp.simplify)
        spd, reason = _spd_exact(Mmu)
        consistent = sp.simplify(Mmu * N - R) == sp.zeros(dim_x, n_q)
        metrics[name] = {
            "mu": str(mu),
            "SPD": bool(spd),
            "SPD_reason": reason,
            "M_N_equals_R": bool(consistent),
            "trace": str(sp.simplify(sum(Mmu[i, i] for i in range(dim_x)))),
        }
        assert spd and consistent, name
    M_trace = (M0 + mu_star * P).applyfunc(sp.simplify)
    M_2trace = (M0 + 2 * mu_star * P).applyfunc(sp.simplify)
    diff_nonzero = sp.simplify(M_2trace - M_trace) != sp.zeros(dim_x, dim_x)
    assert diff_nonzero
    # explicit quadratic difference on a vector where P x != 0
    witness = None
    for i in range(dim_x):
        e = sp.zeros(dim_x, 1)
        e[i] = 1
        Pe = (P * e).applyfunc(sp.simplify)
        if Pe != sp.zeros(dim_x, 1):
            val = sp.simplify((e.T * (M_2trace - M_trace) * e)[0])
            witness = {"basis_index": i, "quadratic_difference": str(val),
                       "expected_positive": "mu_star * ||P e_i||^2 > 0"}
            break
    assert witness is not None and sp.Rational(witness["quadratic_difference"]) > 0

    result.update({
        "M0_consistency_MN_equals_R": bool(consistent0),
        "M0_rank": int(M0.rank()),
        "M0_kernel_dim": dim_x - int(M0.rank()),
        "projection_P_rank": int(P.rank()),
        "mu_star": str(mu_star),
        "mu_star_approx": float(sp.N(mu_star, 12)),
        "metrics": metrics,
        "two_mu_metrics_differ": bool(diff_nonzero),
        "explicit_metric_difference_witness": witness,
        "formula": "M_E(mu) = R (N^T R)^{-1} R^T + mu * (I - N (N^T N)^{-1} N^T)",
        "conclusion": "Consistency M N = R fixes M only on span(N); every mu>0 gives an SPD compatible metric, so P4 requires an independently locked rule for mu and a separate uniform-stability proof.",
        "evidence_level": "E0 exact rational",
    })
    return result


def main():
    report = mfd_local_r1_square()
    out = Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(report, indent=2, ensure_ascii=False))
    print(json.dumps(report, indent=2, ensure_ascii=False))
    print("ALL EXACT ASSERTIONS PASSED")


if __name__ == "__main__":
    main()
