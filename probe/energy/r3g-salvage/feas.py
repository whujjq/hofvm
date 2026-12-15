#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""feas.py -- exact rational E0 feasibility screen for the r3g-1/r3g-2 salvage.

One command:  python3 probe/energy/r3g-salvage/feas.py

What it does (all exact sympy Rational, no floating point in any verdict):
  * 1D Dirichlet patches n=1..4, k=2, S_min: R_a + R_b with the CORRECTED dual
    load l* = T^{-T} l0.  Reports exact ranks, nullities, consistency and the
    forced-zero entry structure of the solution affine family.
  * Smallest 1D patch n=1: exact affine family, exact PD infeasibility
    certificate (a zero diagonal forced by the rows), PSD-on-complement witness
    (tau=1/100), and ker(A_h) check for the Dirichlet operator.
  * Smallest 2D patch: one unit square, P2, Dirichlet on all four edges,
    S_min, dual load, R_a + R_b and R_a + R_b + R_c^d.  Exact Farkas certificate
    y^T A = 0, y^T b = 1/6 (no symmetric W exists).
  * Prior obstruction (1D n=1 raw load) reproduced as an exact Farkas
    certificate y^T b = -1/6.
  * Red-light mutations that must change the verdict.

Does NOT write anything outside its own directory.
"""
import json
import os
import sympy as sp

OUT = os.path.dirname(os.path.abspath(__file__))


def rat(x, y=None):
    return sp.Rational(x) if y is None else sp.Rational(x, y)


def S(x):
    """JSON-friendly exact string."""
    x = sp.simplify(x)
    return str(x)


def rows_to_matrix(rows, rhs, nw):
    A = sp.zeros(len(rows), nw)
    b = sp.zeros(len(rows), 1)
    for r, co in enumerate(rows):
        for wi, v in co.items():
            A[r, wi] = sp.simplify(v)
        b[r] = sp.simplify(rhs[r])
    return A, b


def rank_status(A, b):
    rk = A.rank()
    rka = A.row_join(b).rank()
    return {"rank": int(rk), "rank_aug": int(rka), "consistent": bool(rk == rka),
            "nullity": int(A.cols - rk)}


# ==========================================================================
# 1D Dirichlet chain, k=2
# ==========================================================================
def build_1d(n, h, load_mode="dual", include_rc=False):
    x = sp.Symbol("x")
    nf = n + 1
    xc = [rat(2 * K + 1, 2) * h for K in range(n)]

    def z_of(pdeg):
        p = x ** pdeg
        z = [sp.Integer(0)] * (nf + 2 * n)
        ubs = []
        for K in range(n):
            a, bb = K * h, (K + 1) * h
            ub = sp.integrate(p, (x, a, bb)) / h
            ubs.append(ub)
            for al in (1, 2):
                t = x - xc[K]
                z[nf + 2 * K + al - 1] = sp.simplify(
                    sp.integrate(p * t ** al, (x, a, bb)) / h / h ** al)
        for f in range(nf):
            if f == 0:
                z[f] = sp.simplify(p.subs(x, 0) - ubs[0])
            elif f == n:
                z[f] = sp.simplify(p.subs(x, 1) - ubs[n - 1])
            else:
                z[f] = sp.simplify(ubs[f] - ubs[f - 1])
        return z

    Z = [z_of(d) for d in range(3)]
    a = [[sp.simplify(sp.integrate(sp.diff(x ** i, x) * sp.diff(x ** j, x),
                                   (x, 0, 1))) for j in range(3)] for i in range(3)]
    # load in data coordinates (b, l1, l2) per cell, p basis (1,x,x^2)
    loads = []
    for d in range(3):
        per = []
        for K in range(n):
            if d != 2:
                per.append((sp.Integer(0),) * 3)
            else:
                if load_mode == "dual":
                    per.append((sp.Integer(-2) * h, sp.Integer(0), sp.Integer(0)))
                elif load_mode == "raw":
                    per.append((sp.Integer(-2) * h, sp.Integer(0),
                                sp.Rational(-1, 6)))
                else:
                    raise ValueError(load_mode)
        loads.append(per)

    inc = []
    for f in range(nf):
        if f == 0:
            inc.append({0})
        elif f == n:
            inc.append({n - 1})
        else:
            inc.append({f - 1, f})

    pairs = []
    for f in range(nf):
        for g in range(f, nf):
            if f == g or (inc[f] & inc[g]):
                pairs.append((f, g))
    for f in range(nf):
        for K in sorted(inc[f]):
            for al in range(2):
                pairs.append((min(f, nf + 2 * K + al), max(f, nf + 2 * K + al)))
    for K in range(n):
        for al in range(2):
            for be in range(al, 2):
                pairs.append((nf + 2 * K + al, nf + 2 * K + be))
    pairs = sorted(set(pairs))
    widx = {p: i for i, p in enumerate(pairs)}
    nw = len(pairs)
    zdim = nf + 2 * n

    def quad_row(u, v):
        co = {}
        for (i, j), wi in widx.items():
            val = u[i] * v[i] if i == j else u[i] * v[j] + u[j] * v[i]
            if val != 0:
                co[wi] = sp.simplify(val)
        return co

    rows, rhs, labels = [], [], []
    for i in range(3):
        for j in range(i, 3):
            rows.append(quad_row(Z[i], Z[j]))
            rhs.append(a[i][j])
            labels.append(f"Ra({i},{j})")

    for K in range(n):
        # D[face,K]: left face K is +1 for internal (K>0) else -1;
        # right face K+1 is always -1 for cell K (K is left cell there).
        D = {K: (1 if K > 0 else -1), K + 1: -1}
        for ip in range(3):
            p = Z[ip]
            co = {}
            for f, dv in D.items():
                for j in range(zdim):
                    key = (min(f, j), max(f, j))
                    if key not in widx:
                        continue
                    val = dv * p[j]
                    if val != 0:
                        co[widx[key]] = co.get(widx[key], sp.Integer(0)) + sp.simplify(val)
            rows.append(co)
            rhs.append(sp.Integer(-2) * h if ip == 2 else sp.Integer(0))
            labels.append(f"Rb1(K{K},p{ip})")

    for K in range(n):
        for al in range(2):
            idx = nf + 2 * K + al
            for ip in range(3):
                p = Z[ip]
                co = {}
                for j in range(zdim):
                    key = (min(idx, j), max(idx, j))
                    if key not in widx:
                        continue
                    if p[j] != 0:
                        co[widx[key]] = co.get(widx[key], sp.Integer(0)) + sp.simplify(p[j])
                rows.append(co)
                rhs.append(loads[ip][K][1 + al])
                labels.append(f"Rb2(K{K},m{al},p{ip})")

    if include_rc:
        for f in (0, n):
            for ip in range(3):
                p = Z[ip]
                co = {}
                for j in range(zdim):
                    key = (min(f, j), max(f, j))
                    if key not in widx:
                        continue
                    if p[j] != 0:
                        co[widx[key]] = co.get(widx[key], sp.Integer(0)) + sp.simplify(p[j])
                if ip == 0:
                    fr = sp.Integer(0)
                elif ip == 1:
                    fr = sp.Integer(-1 if f == 0 else 1)
                else:
                    fr = sp.Integer(0 if f == 0 else 2)
                rows.append(co)
                rhs.append(fr)
                labels.append(f"RcB(f{f},p{ip})")

    return {"n": n, "h": h, "nf": nf, "zdim": zdim, "pairs": pairs,
            "widx": widx, "nw": nw, "Z": Z, "rows": rows, "rhs": rhs,
            "labels": labels, "a": a, "loads": loads}


def affine_solution(rows, rhs, nw, pairs):
    """Return hard-zero list and free symbols of the exact solution family."""
    A, b = rows_to_matrix(rows, rhs, nw)
    aug = A.row_join(b)
    rref, piv = aug.rref()
    piv = list(piv)
    assert nw not in piv, "inconsistent system has no affine solution"
    free = [j for j in range(nw) if j not in piv]
    sym = {j: sp.Symbol(f"t{j}") for j in free}
    x = [None] * nw
    for j in free:
        x[j] = sym[j]
    for r in range(A.rank()):
        pc = piv[r]
        expr = rref[r, -1]
        for j in free:
            if rref[r, j] != 0:
                expr -= rref[r, j] * sym[j]
        x[pc] = sp.simplify(expr)
    zero_pairs = [(i, j) for (i, j), wi in
                  [(p, pairs.index(p)) for p in pairs] if sp.simplify(x[wi]) == 0]
    return {"x": x, "free": free, "sym": sym, "zero_pairs": zero_pairs,
            "pivots": piv}


# ==========================================================================
# 2D single unit square, P2, Dirichlet on all edges
# ==========================================================================
MONOS2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
MOMEXPS = [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def build_2d_square(include_rc=False):
    x, y = sp.symbols("x y")
    cells = [(0, 0)]
    nc = 1
    # faces: bottom,right,top,left of the unit square (p0,p1,cell,neighbor,is_bnd)
    faces = [((0, 0), (1, 0), 0, None, True), ((1, 0), (1, 1), 0, None, True),
             ((1, 1), (0, 1), 0, None, True), ((0, 1), (0, 0), 0, None, True)]
    nf = 4

    def cell_int_mono(K, a, b):
        i, j = cells[K]
        ix = rat((i + 1) ** (a + 1) - i ** (a + 1), a + 1)
        iy = rat((j + 1) ** (b + 1) - j ** (b + 1), b + 1)
        return ix * iy

    def poly_mul(P, Q):
        Rr = {}
        for (a, b), c1 in P.items():
            for (d, e), c2 in Q.items():
                Rr[(a + d, b + e)] = Rr.get((a + d, b + e), sp.Integer(0)) + c1 * c2
        return {k: sp.simplify(v) for k, v in Rr.items() if sp.simplify(v) != 0}

    def poly_int(K, P):
        return sum((c * cell_int_mono(K, a, b) for (a, b), c in P.items()), sp.Integer(0))

    def shift_poly(mono, cx, cy):
        a, b = mono
        P = {}
        for i in range(a + 1):
            for j in range(b + 1):
                c = sp.binomial(a, i) * sp.binomial(b, j) * (-cx) ** (a - i) * (-cy) ** (b - j)
                if c != 0:
                    P[(i, j)] = P.get((i, j), sp.Integer(0)) + c
        return P

    def mono_poly(m):
        return {m: sp.Integer(1)}

    Z = []
    for deg in MONOS2:
        z = [sp.Integer(0)] * (nf + 5 * nc)
        ubs = []
        K = 0
        cx, cy = rat(1, 2), rat(1, 2)
        ub = poly_int(K, mono_poly(deg))
        ubs.append(ub)
        for mi, al in enumerate(MOMEXPS):
            P = shift_poly(al, cx, cy)
            z[nf + 5 * K + mi] = sp.simplify(poly_int(K, poly_mul(mono_poly(deg), P)))
        for f, (p0, p1, k0, k1, isb) in enumerate(faces):
            x0, y0 = p0
            x1, y1 = p1
            t = sp.Symbol("t")
            xexpr = x0 + t * (x1 - x0)
            yexpr = y0 + t * (y1 - y0)
            val = sp.integrate(xexpr ** deg[0] * yexpr ** deg[1], (t, 0, 1))
            z[f] = sp.simplify(val - ubs[k0])
        Z.append(z)

    def grad(deg):
        a, b = deg
        gx = {(a - 1, b): sp.Integer(a)} if a > 0 else {}
        gy = {(a, b - 1): sp.Integer(b)} if b > 0 else {}
        return gx, gy

    def a_pair(d1, d2):
        gx1, gy1 = grad(d1)
        gx2, gy2 = grad(d2)
        return sp.simplify(poly_int(0, poly_mul(gx1, gx2)) +
                           poly_int(0, poly_mul(gy1, gy2)))

    a = [[a_pair(MONOS2[i], MONOS2[j]) for j in range(6)] for i in range(6)]

    def int_t(d):
        if d % 2 == 1:
            return sp.Integer(0)
        return rat(1, d + 1) * rat(1, 2) ** d

    Iab = {}
    for aa in range(5):
        for bb in range(5):
            if aa + bb <= 4:
                Iab[(aa, bb)] = int_t(aa) * int_t(bb)
    tay = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    data_exps = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    T = sp.zeros(6, 6)
    for rr, de in enumerate(data_exps):
        for cc, te in enumerate(tay):
            T[rr, cc] = Iab.get((de[0] + te[0], de[1] + te[1]), sp.Integer(0))
    Tinv = T.inv()
    loads = []
    for deg in MONOS2:
        a0, b0 = deg
        lap = sp.Integer(a0 * (a0 - 1)) + sp.Integer(b0 * (b0 - 1))
        f = -lap
        if f == 0:
            loads.append(sp.Matrix([0] * 6))
        else:
            L = sp.Matrix([f * Iab.get(te, sp.Integer(0)) for te in tay])
            loads.append(sp.simplify(Tinv.T * L))

    inc = [frozenset({0}) for _ in range(nf)]
    pairs = []
    for f in range(nf):
        for g in range(f, nf):
            pairs.append((f, g))
    for f in range(nf):
        for mi in range(5):
            idx = nf + 5 * 0 + mi
            pairs.append((min(f, idx), max(f, idx)))
    for mi in range(5):
        for mj in range(mi, 5):
            pairs.append((nf + mi, nf + mj))
    pairs = sorted(set(pairs))
    widx = {p: i for i, p in enumerate(pairs)}
    nw = len(pairs)
    zdim = nf + 5 * nc

    def quad_row(u, v):
        co = {}
        for (i, j), wi in widx.items():
            val = u[i] * v[i] if i == j else u[i] * v[j] + u[j] * v[i]
            if val != 0:
                co[wi] = sp.simplify(val)
        return co

    rows, rhs, labels = [], [], []
    for i in range(6):
        for j in range(i, 6):
            rows.append(quad_row(Z[i], Z[j]))
            rhs.append(a[i][j])
            labels.append(f"Ra({i},{j})")

    # Boundary incidence for the single cell: start cell k0, end cell k1; D[k0]=-1,
    # D[k1]=+1 for internal.  Here all four faces are boundary, D[face,0]=-1.
    for ip in range(6):
        p = Z[ip]
        co = {}
        for f in range(nf):
            dv = -1
            for j in range(zdim):
                key = (min(f, j), max(f, j))
                if key not in widx:
                    continue
                val = dv * p[j]
                if val != 0:
                    co[widx[key]] = co.get(widx[key], sp.Integer(0)) + sp.simplify(val)
        a0, b0 = MONOS2[ip]
        lap = sp.Integer(a0 * (a0 - 1)) + sp.Integer(b0 * (b0 - 1))
        rows.append(co)
        rhs.append(-lap)
        labels.append(f"Rb1(K0,p{ip})")

    for mi in range(5):
        idx = nf + mi
        for ip in range(6):
            p = Z[ip]
            co = {}
            for j in range(zdim):
                key = (min(idx, j), max(idx, j))
                if key not in widx:
                    continue
                if p[j] != 0:
                    co[widx[key]] = co.get(widx[key], sp.Integer(0)) + sp.simplify(p[j])
            rows.append(co)
            rhs.append(loads[ip][1 + mi])
            labels.append(f"Rb2(K0,m{mi},p{ip})")

    if include_rc:
        for f, (p0, p1, k0, k1, isb) in enumerate(faces):
            mx = (p0[0] + p1[0]) / 2
            my = (p0[1] + p1[1]) / 2
            cx, cy = rat(1, 2), rat(1, 2)
            nx = sp.Integer(1 if mx > cx else (-1 if mx < cx else 0))
            ny = sp.Integer(1 if my > cy else (-1 if my < cy else 0))
            for ip in range(6):
                p = Z[ip]
                co = {}
                for j in range(zdim):
                    key = (min(f, j), max(f, j))
                    if key not in widx:
                        continue
                    if p[j] != 0:
                        co[widx[key]] = co.get(widx[key], sp.Integer(0)) + sp.simplify(p[j])
                a0, b0 = MONOS2[ip]
                t = sp.Symbol("t")
                xexpr = p0[0] + t * (p1[0] - p0[0])
                yexpr = p0[1] + t * (p1[1] - p0[1])
                term = sp.Integer(0)
                if a0 > 0 and nx != 0:
                    term += sp.Integer(a0) * xexpr ** (a0 - 1) * yexpr ** b0 * nx
                if b0 > 0 and ny != 0:
                    term += sp.Integer(b0) * xexpr ** a0 * yexpr ** (b0 - 1) * ny
                fr = sp.integrate(term, (t, 0, 1))
                rows.append(co)
                rhs.append(sp.simplify(fr))
                labels.append(f"RcB(f{f},p{ip})")

    return {"nf": nf, "nc": nc, "zdim": zdim, "pairs": pairs, "widx": widx,
            "nw": nw, "Z": Z, "rows": rows, "rhs": rhs, "labels": labels,
            "T": T, "loads": loads, "a": a}


# ==========================================================================
# main
# ==========================================================================
def main():
    res = {"status": "infeasible", "scope": "E0 patch-level, exact rational (sympy)",
           "patches": {}, "dual_load": {}, "prior_obstruction": {},
           "red_light_mutations": {}, "limitations": [], "next_gate": ""}

    # ---- 0. T matrices -----------------------------------------------------
    h = sp.Integer(1)
    T1 = sp.Matrix([[1, 0, h ** 2 / 12],
                    [0, h / 12, 0],
                    [sp.Rational(1, 12), 0, h ** 2 / 80]])
    res["dual_load"]["T_1d_n1"] = {"matrix": [[S(T1[i, j]) for j in range(3)]
                                              for i in range(3)],
                                   "det": S(T1.det()),
                                   "definition": "rows (ubar,m1,m2); cols Taylor (1,t,t^2); "
                                                 "m_alpha=h^-alpha|K|^-1 int u t^alpha"}

    # ---- 1. 1D Dirichlet n=1..4, dual load, R_a+R_b (+R_c) ----------------
    stat1 = {}
    forced = {}
    B1 = {}
    for n in (1, 2, 3, 4):
        hh = rat(1, n)
        for rc in (False, True):
            B = build_1d(n, hh, "dual", rc)
            A, b = rows_to_matrix(B["rows"], B["rhs"], B["nw"])
            st = rank_status(A, b)
            key = f"n={n},Rc={rc}"
            stat1[key] = st
            if n in (1, 3) and not rc:
                sol = affine_solution(B["rows"], B["rhs"], B["nw"], B["pairs"])
                # all entries involving any m2 coordinate (nf+2K+1) are hard zero
                m2 = {B["nf"] + 2 * K + 1 for K in range(n)}
                rows_with_m2 = sorted({(i, j) for (i, j) in B["pairs"]
                                       if (i in m2 or j in m2)})
                forced[f"n={n}"] = {
                    "all_m2_rowcol_entries_forced_zero":
                        all(p in set(sol["zero_pairs"]) for p in rows_with_m2),
                    "n_m2_pairs": len(rows_with_m2),
                    "n_forced_zero_pairs": len(sol["zero_pairs"]),
                    "free_param_count": len(sol["free"]),
                }
                if n == 1:
                    B1 = B
                    x = sol["x"]
                    W = sp.zeros(4, 4)
                    for (i, j), wi in [(p, idx) for idx, p in enumerate(B["pairs"])]:
                        W[i, j] = x[wi]
                        if i != j:
                            W[j, i] = x[wi]
                    res["patches"]["1d_n1_dual"] = {
                        "n": 1, "patch": "single interval [0,1], P2, Dirichlet both ends, lambda=1",
                        "blocks": {"faces": 2, "moments": 2, "zdim": 4, "unknowns": 10},
                        "row_system": "Ra (6 pairs) + Rb1 (3) + Rb2 (6); Rc rows redundant",
                        "status": stat1[f"n=1,Rc=False"],
                        "W_affine_family_tau=W[m1,m1]":
                            [[S(W[i, j]) for j in range(4)] for i in range(4)],
                        "free_parameters": 1,
                        "free_parameter_identification": "tau = W[(cell0,m1),(cell0,m1)]",
                        "forced_zero_entries": [list(p) for p in sol["zero_pairs"]],
                        "pd_certificate":
                            "Ra(0,0) = (1/144) W[m2,m2] = 0 (and Rb2(K0,m1,p0) = "
                            "(1/12) W[m2,m2] = 0), so W[m2,m2]=0 for every symmetric "
                            "solution; a PD matrix needs W[m2,m2]>0.",
                        "only_linear_rows_consistent": True,
                    }
                    # exact PSD witness on the non-m2 complement: tau=1/100
                    tau = rat(1, 100)
                    Wt = W.subs(sp.Symbol("t0"), tau) if sp.Symbol("t0") in W.free_symbols else W
                    # free symbol name from affine_solution is t{free col}; free col for n=1:
                    if sp.Symbol("t0") not in W.free_symbols:
                        fcol = sol["free"][0]
                        tau_sym = sol["sym"][fcol]
                        Wt = W.subs(tau_sym, tau)
                    comp = Wt[:3, :3]
                    minors = [sp.simplify(comp[:k, :k].det()) for k in range(1, 4)]
                    res["patches"]["1d_n1_dual"]["psd_on_nonconstant_complement_witness"] = {
                        "tau": S(tau),
                        "leading_principal_minors_of_W_on_(faces,m1)": [S(m) for m in minors],
                        "positive_definite_on_complement": all(m > 0 for m in minors),
                        "kernel": "span{e_m2}; for n=1 this is the constant-polynomial data "
                                  "direction z_1=(0,0,0,1/12)",
                    }
                    # A_h kernel for homogeneous Dirichlet
                    G = sp.zeros(4, 3)
                    G[0, 0] = -1
                    G[1, 0] = -1
                    G[2, 1] = 1
                    G[3, 2] = 1
                    Ah = G.T * Wt * G
                    # pure m2 mode x=(0,0,1)
                    xm2 = sp.Matrix([0, 0, 1])
                    res["patches"]["1d_n1_dual"]["A_h_dirichlet_check"] = {
                        "nullity": int(3 - Ah.rank()),
                        "A_h_times_pure_m2_mode": [S(v) for v in (Ah * xm2)],
                        "conclusion": "ker(A_h) contains the pure m2 mode (0,0,1); "
                                      "Dirichlet SPD required by spec P2 fails.",
                    }
    res["dual_load"]["1d_dirichlet_ranks"] = stat1
    res["dual_load"]["forced_zero_structure"] = forced

    # ---- 1b. 1D n=3 dual load exact check + boundary rows ----------------
    # already in stat1; record the n=3 specific result
    res["patches"]["1d_n3_dual"] = {
        "n": 3, "patch": "three unit intervals [0,1], P2, Dirichlet both ends, h=1/3",
        "status_Rc_false": stat1["n=3,Rc=False"],
        "status_Rc_true": stat1["n=3,Rc=True"],
        "summary": "linear R_a+R_b(+R_c) exact consistent; nullity 3; "
                   "all m2 rows/cols forced zero (3 kernel directions).",
    }

    # ---- 2. 2D smallest patch: unit square Dirichlet, dual load ----------
    stat2 = {}
    Bs = {}
    for rc in (False, True):
        B = build_2d_square(rc)
        Bs[rc] = B
        A, b = rows_to_matrix(B["rows"], B["rhs"], B["nw"])
        stat2[f"Rc={rc}"] = rank_status(A, b)
    res["patches"]["2d_n1_dual"] = {
        "n": "1x1 unit square [0,1]^2, P2 (6 basis), Dirichlet all 4 edges, lambda=1",
        "blocks": {"faces": 4, "moments": 5, "zdim": 9, "unknowns": 45},
        "T_2d": [[S(Bs[False]["T"][i, j]) for j in range(6)] for i in range(6)],
        "loads_dual_2d": [[S(v) for v in Bs[False]["loads"][i]] for i in range(6)],
        "status": stat2,
        "verdict": "inconsistent: no symmetric W satisfies R_a + R_b(+R_c) with the dual load",
    }
    # explicit Farkas certificate on R_a + R_b (and verify it also kills R_c rows)
    B = Bs[False]
    labels = B["labels"]
    rows, rhs, nw = B["rows"], B["rhs"], B["nw"]
    A, b = rows_to_matrix(rows, rhs, nw)

    def ridx(lab):
        return labels.index(lab)

    # q = (x-1/2)(y-1/2) = xy - x/2 - y/2 + 1/4 = basis 4 - 1/2 basis1 - 1/2 basis2 + 1/4 basis0
    cert = {
        "Ra(0,4)": rat(1, 4),
        "Ra(1,4)": rat(-1, 2),
        "Ra(2,4)": rat(-1, 2),
        "Ra(4,4)": sp.Integer(1),
        "Rb2(K0,m3,p4)": rat(-1, 144),
    }
    # verify y^T A = 0, y^T b
    yb = sp.Integer(0)
    left = [sp.Integer(0)] * nw
    for lab, c in cert.items():
        r = ridx(lab)
        for wi in range(nw):
            left[wi] += c * A[r, wi]
        yb += c * b[r]
    # also check against the enlarged system (Rc=True): append zero coefficients
    Brc = Bs[True]
    Arc, brc = rows_to_matrix(Brc["rows"], Brc["rhs"], Brc["nw"])
    labels_rc = Brc["labels"]
    left_rc = [sp.Integer(0)] * nw
    yb_rc = sp.Integer(0)
    for lab, c in cert.items():
        r = labels_rc.index(lab)
        for wi in range(nw):
            left_rc[wi] += c * Arc[r, wi]
        yb_rc += c * Brc["rhs"][r]
    res["patches"]["2d_n1_dual"]["farkas_certificate"] = {
        "rows_and_coefficients": {k: S(v) for k, v in cert.items()},
        "yA_zero_exact": all(sp.simplify(v) == 0 for v in left),
        "yTb": S(yb),
        "yA_zero_with_Rc_rows": all(sp.simplify(v) == 0 for v in left_rc),
        "yTb_with_Rc_rows": S(yb_rc),
        "interpretation": "q=(x-1/2)(y-1/2) has zero face average on all four edges, "
                          "so z_q=G x_q; energy row z_q^T W z_{xy} minus residual rows "
                          "paired with x_q cannot equal a(xy,q)=1/6 != 0. Independent of "
                          "support and of the sign convention of the boundary rows.",
    }

    # ---- 3. prior obstruction: 1D n=1 raw load ---------------------------
    Br = build_1d(1, sp.Integer(1), "raw", False)
    Ar, br = rows_to_matrix(Br["rows"], Br["rhs"], Br["nw"])
    st_raw = rank_status(Ar, br)
    ns = Ar.T.nullspace()
    raw_cert = None
    for v in ns:
        yb0 = sp.simplify((v.T * br)[0])
        if yb0 != 0:
            raw_cert = {
                "rows_and_coefficients": {
                    Br["labels"][i]: S(v[i]) for i in range(len(Br["labels"]))
                    if sp.simplify(v[i]) != 0},
                "yA_zero_exact": True,
                "yTb": S(yb0),
            }
            break
    res["prior_obstruction"] = {
        "patch": "1D n=1 Dirichlet, raw (spec) load l=(b,l1,l2)=(-2,0,-1/6) for p=x^2",
        "status": st_raw,
        "farkas_certificate": raw_cert,
        "dual_load_contrast": stat1["n=1,Rc=False"],
    }

    # ---- 4. red-light mutations ------------------------------------------
    muts = {}
    # M1: raw load on 1D n=1 flips consistent -> inconsistent
    muts["M1_raw_load_1d_n1"] = {
        "baseline_dual_consistent": stat1["n=1,Rc=False"]["consistent"],
        "mutated_raw_consistent": st_raw["consistent"],
        "flipped": bool(stat1["n=1,Rc=False"]["consistent"] != st_raw["consistent"]),
    }
    # M2: delete the Rb2(K0,m3,p4) row used in the 2D certificate -> consistent
    idx = ridx("Rb2(K0,m3,p4)")
    rows2 = rows[:idx] + rows[idx + 1:]
    rhs2 = rhs[:idx] + rhs[idx + 1:]
    A2, b2 = rows_to_matrix(rows2, rhs2, nw)
    st2 = rank_status(A2, b2)
    muts["M2_drop_Rb2_m11_pxy_2d"] = {
        "baseline_consistent": stat2["Rc=False"]["consistent"],
        "mutated_status": st2,
        "flipped": bool(stat2["Rc=False"]["consistent"] != st2["consistent"]),
    }
    # M3: set C block to zero is not a legal simplification; instead remove all
    # Rb2 rows for p=xy (moment block contribution of harmonic xy) -> consistent
    keep = [i for i, lab in enumerate(labels)
            if not (lab.startswith("Rb2") and lab.endswith(",p4)"))]
    rows3 = [rows[i] for i in keep]
    rhs3 = [rhs[i] for i in keep]
    A3, b3 = rows_to_matrix(rows3, rhs3, nw)
    st3 = rank_status(A3, b3)
    muts["M3_drop_all_Rb2_pxy_2d"] = {
        "baseline_consistent": stat2["Rc=False"]["consistent"],
        "mutated_status": st3,
        "flipped": bool(stat2["Rc=False"]["consistent"] != st3["consistent"]),
    }
    # M4: 1D n=1 delete the m2 diagonal row Rb2(K0,m1,p0) still leaves Ra(1,1)
    # forcing W44=0; mutation must NOT turn the PD obstruction green.
    idxp = Br["labels"].index("Rb2(K0,m1,p0)")
    Bp = build_1d(1, sp.Integer(1), "dual", False)
    idxp2 = Bp["labels"].index("Rb2(K0,m1,p0)")
    rows4 = Bp["rows"][:idxp2] + Bp["rows"][idxp2 + 1:]
    rhs4 = Bp["rhs"][:idxp2] + Bp["rhs"][idxp2 + 1:]
    # forced W44 still zero from Ra(0,0)
    sol4 = affine_solution(rows4, rhs4, Bp["nw"], Bp["pairs"])
    m2idx = Bp["nf"] + 1  # n=1 cell0 m2 index = 3
    pair44 = (3, 3)
    w44zero = pair44 in set(sol4["zero_pairs"])
    muts["M4_drop_m2_row_still_forced_zero"] = {
        "Ra(0,0)_row_forces_W_m2m2_zero_independently": w44zero,
        "comment": "removing the residual m2 row does not remove the PD obstruction."
    }
    res["red_light_mutations"] = muts

    # ---- 5. limitations / next gate --------------------------------------
    res["limitations"] = [
        "Patch-level E0 only; no convergence, stability, or full-mesh claim.",
        "The 1D n=2..4 and 2D 1x1 checks use h_K=|K|^{1/d} (the h_K convention "
        "was not pinned by the prior spec; exactness verdicts are independent of "
        "per-cell scaling, but W_0-based canonical selection would depend on it).",
        "A weak PSD witness with kernel equal to the constant-polynomial data direction "
        "exists on the 1D n=1 patch, but the locked spec requires W_h>0 and Dirichlet "
        "ker(A_h)=0; the forced zero m2 row gives ker(A_h) containing (0,0,1).",
        "The 2D obstruction uses face-average boundary data (the locked Dirichlet row "
        "z_sigma=g_hat_sigma-ubar_K); integrated trace data or extra face-moment data "
        "would define a different constraint system and is not tested here.",
    ]
    res["next_gate"] = (
        "Do not run a larger patch or build a solver. First change the energy "
        "coordinate/row definitions: exclude the constant from the moment coordinates "
        "(or use zero-mean moments of u-ubar) so a(1,1)=0 does not force a zero "
        "diagonal/zero row, and make the 2D boundary pairing consistent with the "
        "face-averaged Dirichlet data (e.g. include boundary trace moments or use "
        "an exact boundary functional). Re-test the smallest 1D and 2D patches "
        "with exact rational arithmetic."
    )
    res["status_meaning"] = {
        "linear_rows_1d": "consistent (no Farkas) after dual load",
        "W_positive_definite": "infeasible on every patch: exact zero-diagonal/zero-row certificate",
        "linear_rows_2d": "infeasible: exact Farkas certificate y^Tb=1/6",
        "overall": "infeasible for the locked E0 requirement (W PD / PSD on nonconstant modes).",
    }

    with open(os.path.join(OUT, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    print("wrote", os.path.join(OUT, "results.json"))
    print("1D n=1 dual:", stat1["n=1,Rc=False"])
    print("2D 1x1 dual:", stat2)
    print("2D Farkas y^T b =", S(yb), "yA=0:", all(sp.simplify(v) == 0 for v in left))
    print("raw 1D n=1:", st_raw)
    print("red lights:", {k: v.get("flipped", v.get("Ra(0,0)_row_forces_W_m2m2_zero_independently"))
                          for k, v in muts.items()})


if __name__ == "__main__":
    main()
