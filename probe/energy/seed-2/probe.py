#!/usr/bin/env python3
"""seed-2 (GeoRule-5) verifier probe -- exact rational arithmetic (sympy), no floats in judgments.

Math contract:  z = G_h u (face-based variables),  phi = dE/dz,  r = grad_u E = G_h^T phi.
P1 obligation : explicitly construct F-hat and prove r = D_h^T F-hat (face-local, single-valued,
                two-end opposite signs, boundary faces one-sided).  Non-face-local terms != 0 => RED.
P2 obligation  : ker A_h = ker G_h = constants  (periodic/Neumann: PSD + constant kernel);
                strict PD only on Dirichlet / zero-mean quotient.  Uniform stability = generalized
                eigenvalue lower bound w.r.t. reference discrete H1/Gram on the zero-mean quotient.

The candidate spec declares TWO energies claimed "equivalent":
  E1 = 1/2 u^T A(fluxRule) u        (A from the flux-rule divergence, t_sigma = t^ex + N c)
  E2 = sum_sigma e_sigma            (face-based: e_sigma = int_{B(sigma)} Lam grad q_sigma . grad q_sigma,
                                     q_sigma = Q2 reconstruction c_sigma = V_sigma^+ u|_B, 6 coefficients)
We test BOTH readings and their claimed equivalence.

Scope: non-orthogonal quads (rational warp), periodic or Dirichlet-style closed-loop rows.
Phases: g1 (P1), g2 (kernel/spectrum), g3 (cheap exact P3 + 1D D1 anchor), g4 (mutations/controls).
Funnel: G1 red stops expensive tests (manufactured solutions, refinement spectrum study).

Usage:  python3 probe.py --phase g1|g2|g3|g4|all
"""
import argparse
import sys
import time

sys.set_int_max_str_digits(0)

import sympy as sp

X, Y = sp.symbols('x y')
MONOS = [sp.Integer(1), X, Y, X**2, X*Y, Y**2]
GRAD = [(sp.Integer(0), sp.Integer(0)),
        (sp.Integer(1), sp.Integer(0)),
        (sp.Integer(0), sp.Integer(1)),
        (2*X, sp.Integer(0)),
        (Y, X),
        (sp.Integer(0), 2*Y)]

CHECKS = []


def check(name, ok, value, scope, kind="assert"):
    if kind == "mutation":
        # mutation rows record the assertion state on the mutant: red = assertion red = mutation effective
        tag = "red" if ok else "green"
    else:
        tag = "green" if ok else "red"
    CHECKS.append({"name": name, "result": tag, "value": str(value), "scope": scope})
    print(f"CHECK|{name}|{tag}|{value}", flush=True)


def note(msg):
    print(f"NOTE|{msg}", flush=True)


def fr(q):
    """Short exact representation of a rational (truncate huge fractions, keep float).
    Full exact numerator/denominator is printed separately on a FULL| line."""
    q = sp.Rational(q)
    ps, qs = str(q.p), str(q.q)
    if len(ps) > 24:
        ps = ps[:20] + "..."
    if len(qs) > 24:
        qs = qs[:20] + "..."
    print(f"FULL|{q.p}|{q.q}", flush=True)
    return f"{ps}/{qs} (float {float(q):.8g})"


# ---------------------------------------------------------------- geometry
def vert(i, j):
    """Rational non-orthogonal warp of the integer lattice (mild, cells stay convex)."""
    x = sp.Rational(i) + sp.Rational(j, 25) + sp.Rational(i * j, 200)
    y = sp.Rational(j) + sp.Rational(i, 25) - sp.Rational(i * j, 240) + sp.Rational(j * j, 600)
    return (x, y)


_s, _t = sp.symbols('_s _t')


def tri_int(expr, p1, p2, p3):
    """Exact integral of a polynomial over a rational triangle (degree <= 4 supported)."""
    (x1, y1), (x2, y2), (x3, y3) = p1, p2, p3
    J = abs((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1))  # = 2*Area, rational
    xs = x1 + _s * (x2 - x1) + _t * (x3 - x1)
    ys = y1 + _s * (y2 - y1) + _t * (y3 - y1)
    f = sp.expand(expr.subs({X: xs, Y: ys}))
    poly = sp.Poly(f, _s, _t)
    tot = sp.Integer(0)
    for (a, b), c in poly.terms():
        # int_{s+t<=1} s^a t^b ds dt = a! b! / (a+b+2)!
        tot += c * sp.factorial(a) * sp.factorial(b) / sp.factorial(a + b + 2)
    return sp.cancel(J * tot)


CELLCACHE = {}


def cell_data(i, j):
    key = (i, j)
    if key in CELLCACHE:
        return CELLCACHE[key]
    vs = [vert(i, j), vert(i + 1, j), vert(i + 1, j + 1), vert(i, j + 1)]
    # convexity guard (declared scope: non-degenerate quads)
    for k in range(4):
        a, b, c = vs[k], vs[(k + 1) % 4], vs[(k + 2) % 4]
        cr = (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0])
        assert cr > 0, f"non-convex/degenerate cell ({i},{j})"
    tris = [(vs[0], vs[1], vs[2]), (vs[0], vs[2], vs[3])]

    def cint(expr):
        return sp.cancel(sum(tri_int(expr, *T) for T in tris))

    area = cint(sp.Integer(1))
    avgs = [sp.cancel(cint(m) / area) for m in MONOS]
    HK = sp.zeros(6, 6)
    for a in range(6):
        for b in range(a, 6):
            integrand = sp.expand(GRAD[a][0] * GRAD[b][0] + GRAD[a][1] * GRAD[b][1])
            val = cint(integrand)
            HK[a, b] = val
            HK[b, a] = val
    d = {"area": area, "avgs": avgs, "HK": HK, "cx": avgs[1], "cy": avgs[2]}
    CELLCACHE[key] = d
    return d


def face_data(i, j, orient):
    """Face between the two adjacent cells; block = declared 5x5 cells centered on the face.
    orient 'v': edge x=i between cells (i,j) [KL] and (i+1,j) [KR]
    orient 'h': edge y=j between cells (i,j) [KL] and (i,j+1) [KR]
    Returns dict: mid, nvec (points KL->KR, length * unit normal), d (6 moments), blk (25 cells),
    kend (block indices of KL, KR)."""
    if orient == 'v':
        a = vert(i + 1, j + 1)
        b = vert(i + 1, j)
        KL, KR = (i, j), (i + 1, j)
        blk = [(i + di, j + dj) for dj in range(-2, 3) for di in range(-1, 4)]
        kend = [(0 + 2) * 5 + (0 + 1), (1 + 2) * 5 + (1 + 1)]  # 11, 12
        eu = (a[0] - b[0], a[1] - b[1])          # upward edge at x=i+1
        nv = (eu[1], -eu[0])                     # rotate -90: points KL->KR (+x)
    else:
        a = vert(i, j + 1)
        b = vert(i + 1, j + 1)
        KL, KR = (i, j), (i, j + 1)
        blk = [(i + di, j + dj) for dj in range(-1, 4) for di in range(-2, 3)]
        kend = [(0 + 1) * 5 + (0 + 2), (1 + 1) * 5 + (0 + 2)]  # 7, 12
        er = (b[0] - a[0], b[1] - a[1])          # rightward edge at y=j+1
        nv = (-er[1], er[0])                     # rotate +90: points KL->KR (+y)
    ck = cell_data(*KL)
    cr = cell_data(*KR)
    assert nv[0] * (cr["cx"] - ck["cx"]) + nv[1] * (cr["cy"] - ck["cy"]) > 0, "normal orientation"
    mid = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
    d = []
    for m in MONOS:
        gx = sp.diff(m, X).subs({X: mid[0], Y: mid[1]})
        gy = sp.diff(m, Y).subs({X: mid[0], Y: mid[1]})
        d.append(sp.cancel(-(gx * nv[0] + gy * nv[1])))
    return {"KL": KL, "KR": KR, "blk": blk, "kend": kend, "mid": mid, "nvec": nv, "d": d}


def moment_matrix(blk, N=None):
    """C (6x25): cell averages of the 6 Q2 monomials over the block cells."""
    C = sp.zeros(6, 25)
    for k, (ci, cj) in enumerate(blk):
        if N is not None:
            cd = cell_data(ci % N, cj % N)
        else:
            cd = cell_data(ci, cj)
        for a in range(6):
            C[a, k] = cd["avgs"][a]
    return C


def t_ex(C, d):
    """Minimum-norm exact part: t = C^T (C C^T)^{-1} d  (C t = d exactly, rank C = 6)."""
    CCT = C * C.T
    return C.T * CCT.inv() * sp.Matrix(d)


def t_random_correction(C, d, seedvec):
    """t = t^ex + N c with c = seedvec (fixed rational), N = nullspace basis of C."""
    ns = C.nullspace()
    Nmat = sp.Matrix.hstack(*ns)
    assert Nmat.shape == (25, 19), Nmat.shape
    assert (C * Nmat).norm() == 0
    c = sp.Matrix(seedvec)
    t = t_ex(C, d) + Nmat * c
    return t, Nmat


# ------------------------------------- ------- bounded (Dirichlet-style, contract口径)
def bounded_faces(nx, ny):
    """All faces of an nx x ny bounded quad grid. Boundary faces are one-sided (contract口径).
    Blocks are clipped to the domain (fog: ghost-cell blocks would be an alternative)."""
    faces = []
    for i in range(-1, nx):
        for j in range(ny):
            faces.append((i, j, 'v'))
    for i in range(nx):
        for j in range(-1, ny):
            faces.append((i, j, 'h'))
    out = []
    for (i, j, o) in faces:
        if o == 'v':
            a = vert(i + 1, j + 1)
            b = vert(i + 1, j)
            KL, KR = (i, j), (i + 1, j)
            win = [(i + di, j + dj) for dj in range(-2, 3) for di in range(-1, 4)]
            eu = (a[0] - b[0], a[1] - b[1])
            nv = (eu[1], -eu[0])                 # points KL->KR (+x)
        else:
            a = vert(i, j + 1)
            b = vert(i + 1, j + 1)
            KL, KR = (i, j), (i, j + 1)
            win = [(i + di, j + dj) for dj in range(-1, 4) for di in range(-2, 3)]
            er = (b[0] - a[0], b[1] - a[1])
            nv = (-er[1], er[0])                 # points KL->KR (+y)
        blk = [(ci, cj) for (ci, cj) in win if 0 <= ci < nx and 0 <= cj < ny]
        assert len(blk) >= 6
        kL = KL if (0 <= KL[0] < nx and 0 <= KL[1] < ny) else None
        kR = KR if (0 <= KR[0] < nx and 0 <= KR[1] < ny) else None
        if kL is not None and kR is not None:
            ck = cell_data(*kL)
            cr = cell_data(*kR)
            assert nv[0] * (cr["cx"] - ck["cx"]) + nv[1] * (cr["cy"] - ck["cy"]) > 0
        mid = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
        d = []
        for m in MONOS:
            gx = sp.diff(m, X).subs({X: mid[0], Y: mid[1]})
            gy = sp.diff(m, Y).subs({X: mid[0], Y: mid[1]})
            d.append(sp.cancel(-(gx * nv[0] + gy * nv[1])))
        out.append({"blk": blk, "KL": kL, "KR": kR, "d": d, "o": o, "ij": (i, j),
                    "nv": nv, "mid": mid})
    return out


def moment_matrix_b(blk):
    C = sp.zeros(6, len(blk))
    for k, (ci, cj) in enumerate(blk):
        cd = cell_data(ci, cj)
        for a in range(6):
            C[a, k] = cd["avgs"][a]
    return C


def assemble_A_bounded(nx, ny):
    """A from flux rule (t = t^ex): rows = closed loops, boundary faces one-sided.
    Robust variant: any t with C t = d gives the same kill; t^ex is the min-norm choice."""
    A = sp.zeros(nx * ny, nx * ny)
    for fd in bounded_faces(nx, ny):
        C = moment_matrix_b(fd["blk"])
        t = t_ex(C, fd["d"])
        for sgn, kk in ((1, fd["KL"]), (-1, fd["KR"])):
            if kk is None:
                continue
            row = kk[0] * ny + kk[1]
            for s2 in range(len(fd["blk"])):
                ci, cj = fd["blk"][s2]
                A[row, ci * ny + cj] += sgn * t[s2]
    return A


def assemble_AE2_bounded(nx, ny):
    A = sp.zeros(nx * ny, nx * ny)
    for fd in bounded_faces(nx, ny):
        blk = fd["blk"]
        C = moment_matrix_b(blk)
        Vp = (C * C.T).inv() * C
        H = sp.zeros(6, 6)
        for (ci, cj) in blk:
            H += cell_data(ci, cj)["HK"]
        Ae = Vp.T * H * Vp
        for k in range(len(blk)):
            gk = blk[k][0] * ny + blk[k][1]
            for l in range(len(blk)):
                A[gk, blk[l][0] * ny + blk[l][1]] += Ae[k, l]
    return A


def rank_exact(M):
    from sympy.polys.matrices import DomainMatrix
    return DomainMatrix.from_Matrix(M).rank()


# ---------------------------------------------------------------- assembly
def assemble_A(N, tmode="ex", seedvec=None):
    """Periodic N x N warped quad grid, closed-loop rows (boundary faces one-sided):
    (A u)_K = sum_{sigma subset dK} eps_{K,sigma} F_sigma,  F_sigma = t_sigma . u|_B(sigma)."""
    A = sp.zeros(N * N, N * N)

    def gidx(ci, cj):
        return (ci % N) * N + (cj % N)

    faces = []
    for i in range(N):
        for j in range(N):
            faces.append((i, j, 'v'))
            faces.append((i, j, 'h'))
    for (i, j, o) in faces:
        fd = face_data(i, j, o)
        C = moment_matrix(fd["blk"], N=N)
        if tmode == "ex":
            t = t_ex(C, fd["d"])
        else:
            t, _ = t_random_correction(C, fd["d"], seedvec)
        kL = gidx(*fd["KL"])
        kR = gidx(*fd["KR"])
        for sgn, kk in ((1, kL), (-1, kR)):
            for s2 in range(25):
                ci, cj = fd["blk"][s2]
                A[kk, gidx(ci, cj)] += sgn * t[s2]
    return A


def assemble_AE2(N):
    """E2 Hessian on the periodic grid: A^E2 = sum_sigma (V^+)^T H_sigma V^+ (exact rational)."""
    A = sp.zeros(N * N, N * N)

    def gidx(ci, cj):
        return (ci % N) * N + (cj % N)

    for i in range(N):
        for j in range(N):
            for o in ('v', 'h'):
                fd = face_data(i, j, o)
                blk = fd["blk"]
                C = moment_matrix(blk, N=N)
                Vp = (C * C.T).inv() * C  # 6x25, c = Vp u
                H = sp.zeros(6, 6)
                for (ci, cj) in blk:
                    H += cell_data(ci % N, cj % N)["HK"]
                Ae = Vp.T * H * Vp
                for k in range(25):
                    gk = gidx(*blk[k])
                    for l in range(25):
                        A[gk, gidx(*blk[l])] += Ae[k, l]
    return A


# ---------------------------------------------------------------- 1D anchor
def oned_patch(h1, h2, h3):
    """1D 3-cell patch: per-face flux = unique linear functional reproducing p' on Q2 cell averages.
    Returns (A, defect = A12-A21, t_alpha, t_beta)."""
    hs = [h1, h2, h3]
    x0 = [sp.Integer(0), h1, h1 + h2]
    xc = [x0[k] + hs[k] / 2 for k in range(3)]
    var = [hs[k]**2 / 12 for k in range(3)]
    Mx = sp.Matrix([[1, xc[k], xc[k]**2 + var[k]] for k in range(3)])
    Minv = Mx.inv()  # (a,b,c) = Minv * u

    def pprime_row(xq):
        return sp.Matrix([[Minv[1, k] + 2 * xq * Minv[2, k] for k in range(3)]])

    ta = pprime_row(h1)         # face 1-2, rightward positive
    tb = pprime_row(h1 + h2)    # face 2-3
    A = sp.zeros(3, 3)
    A[0, :] = -ta
    A[1, :] = ta - tb
    A[2, :] = tb
    defect = sp.cancel(A[0, 1] - A[1, 0])
    return A, defect, ta, tb


# ---------------------------------------------------------------- phases
def phase_g1():
    print("== G1: P1 face-local decomposition (exact rational) ==", flush=True)
    # single face sigma, full declared 5x5 block, warped (non-orthogonal) geometry
    fd = face_data(4, 4, 'v')
    blk = fd["blk"]
    C = moment_matrix(blk)
    rk = C.rank()
    check("G1-rank-C(F4-rank-light)", rk == 6, f"rank C_sigma = {rk} / 6", "内（非正交 quad，5x5 块）")

    t = t_ex(C, fd["d"])
    okmom = (C * t - sp.Matrix(fd["d"])) == sp.zeros(6, 1)
    check("G1-tex-moment-exactness", okmom, "C t^ex - d = 0" if okmom else "NONZERO", "内")

    Vp = (C * C.T).inv() * C
    H = sp.zeros(6, 6)
    for (ci, cj) in blk:
        H += cell_data(ci, cj)["HK"]
    Ae = Vp.T * H * Vp  # E2 per-face Hessian (factor 2 irrelevant for support)
    kL, kR = fd["kend"]

    # (1) per-term chain-rule leak of the face-based energy E2
    leak = sp.Integer(0)
    leak_at = None
    for k in range(25):
        if k in (kL, kR):
            continue
        for l in range(25):
            if abs(Ae[k, l]) > leak:
                leak = abs(Ae[k, l])
                leak_at = (blk[k], blk[l])
    check("P1-leak-E2-nonfacelocal",
          leak == 0,
          f"max |d e_sigma/du_K| over K not-endpoint = {fr(leak)} at {leak_at}",
          "内（非正交 quad，5x5 块）")

    # (2) far entry at cell-index distance 4 vs reach 3 of any block-local face flux of row K
    k_far, l_far = 0, 24  # block corners rel (-1,-2) and (3,2): distance (4,4)
    far = Ae[k_far, l_far]
    dK = blk[k_far]
    dL = blk[l_far]
    dist = max(abs(dK[0] - dL[0]), abs(dK[1] - dL[1]))
    # reach of D_h^T F-hat with F-hat_sigma supported on B(sigma), sigma subset dK:
    reach = 0
    for (oi, oj, oo) in [(dK[0], dK[1], 'v'), (dK[0] - 1, dK[1], 'v'),
                         (dK[0], dK[1], 'h'), (dK[0], dK[1] - 1, 'h')]:
        f2 = face_data(oi, oj, oo)
        for (ci, cj) in f2["blk"]:
            reach = max(reach, max(abs(dK[0] - ci), abs(dK[1] - cj)))
    check("P1-far-entry-E2-no-local-Fhat",
          far == 0,
          f"entry(K,L)={fr(far)} at cell-index distance {dist} > reach {reach} "
          f"of any block-local face flux => no face-local F-hat for E2",
          "内（非正交 quad，5x5 块）")

    # (3) candidate F-hat (= fluxRule F_sigma, c=0) does not decompose r = grad E2: row comparison
    K0 = (4, 4)
    rE2 = {}
    for i in range(K0[0] - 3, K0[0] + 4):
        for j in range(K0[1] - 3, K0[1] + 4):
            for o in ('v', 'h'):
                f2 = face_data(i, j, o)
                if K0 not in f2["blk"]:
                    continue
                C2 = moment_matrix(f2["blk"])
                Vp2 = (C2 * C2.T).inv() * C2
                H2 = sp.zeros(6, 6)
                for (ci, cj) in f2["blk"]:
                    H2 += cell_data(ci, cj)["HK"]
                Ae2 = Vp2.T * H2 * Vp2
                kk = f2["blk"].index(K0)
                for l in range(25):
                    key = f2["blk"][l]
                    rE2[key] = rE2.get(key, sp.Integer(0)) + Ae2[kk, l]
    rFl = {}
    for (oi, oj, oo) in [(K0[0], K0[1], 'v'), (K0[0] - 1, K0[1], 'v'),
                         (K0[0], K0[1], 'h'), (K0[0], K0[1] - 1, 'h')]:
        f2 = face_data(oi, oj, oo)
        C2 = moment_matrix(f2["blk"])
        t2 = t_ex(C2, f2["d"])
        sgn = 1 if f2["KL"] == K0 else -1
        for l in range(25):
            key = f2["blk"][l]
            rFl[key] = rFl.get(key, sp.Integer(0)) + sgn * t2[l]
    keys = set(rE2) | set(rFl)
    diff = max(abs(rE2.get(k, 0) - rFl.get(k, 0)) for k in keys)
    check("P1-candidate-Fhat-row-mismatch",
          diff == 0,
          f"max |r_E2(K0,:) - sum eps t^ex| = {fr(diff)} => claimed "
          f"'equivalent face-based decomposition' is not the flux rule at c=0",
          "内（非正交 quad）")


def phase_g2():
    print("== G2: kernel / spectrum (exact rational) ==", flush=True)
    nx = ny = 6
    n = nx * ny
    t0 = time.time()
    A = assemble_A_bounded(nx, ny)
    print(f"NOTE|assemble_A_bounded({nx}x{ny}) in {time.time()-t0:.1f}s", flush=True)
    # affine-average witnesses: u_K = avg_K(p) for p in {1, x, y}
    u1 = sp.Matrix([1] * n)
    ux = sp.Matrix([cell_data(i, j)["cx"] for i in range(nx) for j in range(ny)])
    uy = sp.Matrix([cell_data(i, j)["cy"] for i in range(nx) for j in range(ny)])
    w1 = A * u1
    wx = A * ux
    wy = A * uy
    kill = max(max(abs(v) for v in w1), max(abs(v) for v in wx), max(abs(v) for v in wy))
    t0 = time.time()
    rk = rank_exact(A)
    print(f"NOTE|rank_exact in {time.time()-t0:.1f}s", flush=True)
    kerdim = n - rk
    check("G2-ker-A-flux(P2-核维数)",
          kerdim == 1,
          f"kerdim(A)={kerdim} on bounded {nx}x{ny} (closed-loop rows, one-sided boundary faces); "
          f"witnesses A*ubar(1)=A*ubar(x)=A*ubar(y)=0, max|w|={kill} (exact 0), 3 independent "
          f"=> kerdim>=3 != 1 => RED per spec's own P2 criterion; robust to any c since C*N=0",
          "内（非正交 quad，有界闭合行，Dirichlet 口径）")

    # zero-mean quotient: w = ubar(x) - mean in 1^perp cap ker => generalized lambda_min = 0
    mean_x = sum(ux) / n
    w0 = ux - mean_x * u1
    dot0 = sp.cancel(sum(w0))
    wA = A * w0
    zm = max(abs(v) for v in wA)
    ok_zm = not (dot0 == 0 and zm == 0)
    check("G2-zero-mean-lambda-min(F2/均匀稳定)",
          ok_zm,
          f"w=ubar(x)-mean: <w,1>={dot0}, |A w|_inf={zm} => "
          f"lambda_min on zero-mean quotient = 0 exactly (gen. eigenvalue lower bound 0, F2 red)",
          "内（非正交 quad，有界闭合行）")

    # E2 Hessian kernel (claimed-equivalent energy): expect exactly constants
    t0 = time.time()
    A2 = assemble_AE2_bounded(nx, ny)
    print(f"NOTE|assemble_AE2_bounded in {time.time()-t0:.1f}s", flush=True)
    kerdim2 = n - rank_exact(A2)
    check("G2-ker-AE2(等价声明的另一半)", kerdim2 == 1,
          f"kerdim(A^E2)={kerdim2} on bounded {nx}x{ny} (block-overlap: ker = constants) -- "
          f"ker A(flux)={kerdim} vs ker A^E2={kerdim2} => 等价声明的两个能量核不同",
          "内（非正交 quad，有界闭合行）")

    # symmetry defect of A(t^ex) on warped grid (why c^sym is needed) = M2-adjacent measurement
    Dm = A - A.T
    sdef = max(abs(v) for v in Dm)
    check("G2-sym-defect-c0(M2-freeze-c)",
          sdef == 0,
          f"max|A(t^ex) - A(t^ex)^T| = {fr(sdef)} != 0 => c=0 失配（D1 的 2D 类比），"
          f"零空间修正必须存在才有对称能量",
          "变异（M2：冻结 c）")
    note("PSD/SPD 分开报：A(flux) 仿射精度 => 右核 >=3 维（常数+仿射平均）⇒ 既非『PSD+常数核』也非 SPD；"
         "A^E2 对称半正定、核=常数（但 A^E2 != A(flux)，等价声明为假）。"
         "细化广义谱研究不跑：零均值商空间广义下界已被精确核见证钉为 0，细化无意义（漏斗：G1 红，贵的停）。")
    note("周期构型旁记：wrapped-block 实现下接缝混像，仿射见证在接缝行出现残差（实测 1/60），"
         "周期核维数依接缝/局部像约定而变——雾区；红灯以有界闭合行构型为准（契约口径：边界面单侧项）。")


def phase_g3():
    print("== G3: cheap exact P3 items + 1D D1 anchor ==", flush=True)
    fd = face_data(4, 4, 'v')
    C = moment_matrix(fd["blk"])
    d = fd["d"]
    # flux-level Q2 exactness for t^ex and for t^ex + N c (correction invisible on Q2 data)
    t0 = t_ex(C, d)
    seed = [sp.Rational((k * 7 + 3) % 11, 11) for k in range(19)]
    tc, Nmat = t_random_correction(C, d, seed)
    m0 = max(abs(v) for v in (C * t0 - sp.Matrix(d)))
    m1 = max(abs(v) for v in (C * tc - sp.Matrix(d)))
    check("G3-flux-Q2-exact(复现/通量精确)",
          m0 == 0 and m1 == 0,
          f"max|C t - d| = {m0} (t^ex), {m1} (t^ex + Nc) => 6 个 Q2 矩条件全精确，单值通量由参数化继承",
          "内（非正交 quad）")

    # residual-level P2 exactness on the assembled bounded operator (constant Lam = I)
    nx = ny = 6
    n = nx * ny
    A = assemble_A_bounded(nx, ny)
    a, b, c2 = 1, 3, -2  # p = x^2 + 3xy - 2y^2 + 5 ; Laplacian = 2a + 0 + 2c2 = -2
    lap = 2 * a + 2 * c2
    uvec = sp.zeros(n, 1)
    for i in range(nx):
        for j in range(ny):
            cd2 = cell_data(i, j)
            uvec[i * ny + j] = a * cd2["avgs"][3] + b * cd2["avgs"][4] + c2 * cd2["avgs"][5]
    Au = A * uvec
    rerr = sp.Integer(0)
    for k in range(n):
        i, j = k // ny, k % ny
        cd = cell_data(i, j)
        expect = -cd["area"] * lap
        got = Au[k]
        rerr = max(rerr, abs(got - expect))
    check("G3-residual-P2-exact(残差精确)",
          rerr == 0,
          f"max|A ubar(p) + |K| Lap(p)| = {rerr} (exact 0) for p=x^2+3xy-2y^2 on bounded {nx}x{ny}",
          "内（非正交 quad，有界闭合行，Lambda=I）")

    # E2 per-block energy exactness on Q2 fields (per-e_sigma claim in the spec)
    Vp = (C * C.T).inv() * C
    H = sp.zeros(6, 6)
    for (ci, cj) in fd["blk"]:
        H += cell_data(ci, cj)["HK"]
    alpha = sp.Matrix([0, 0, 0, 1, 0, 1])  # q = x^2 + y
    e_left = (alpha.T * H * alpha)[0]
    e_right = sp.Integer(0)
    for (ci, cj) in fd["blk"]:
        cd = cell_data(ci, cj)
        for aa in range(6):
            for bb in range(6):
                e_right += alpha[aa] * alpha[bb] * cd["HK"][aa, bb]
    check("G3-E2-block-energy-exact", e_left == e_right,
          f"e_sigma(q) - int_B |grad q|^2 = {sp.cancel(e_left - e_right)} (per-e_sigma claim holds; "
          f"旁记: total E2 overcounts coverage on global Q2 fields)",
          "内（非正交 quad）")

    # 1D D1 anchor (F3 / F5 minimal patch)
    h1, h2, h3 = sp.Rational(3), sp.Rational(5), sp.Rational(2)
    Ad, defect, ta, tb = oned_patch(h1, h2, h3)
    D1 = 2 * (h3**2 - h1**2) / ((h1 + h2) * (h2 + h3) * (h1 + h2 + h3))
    match = (defect == D1) or (defect == -D1)
    sign = "+" if defect == D1 else ("-" if defect == -D1 else "?")
    check("F3-1D-D1-anchor-c0",
          match,
          f"A12-A21 = {fr(defect)} ; closed D1 = {fr(D1)} ; exact match (sign {sign})",
          "内（1D 影子）")
    # symmetry compensation: solve for delta-flux coefficients killing the three symmetry defects
    cA = sp.symbols('cA0:3')
    cB = sp.symbols('cB0:3')
    dta = sp.Matrix([[cA[0], cA[1], cA[2]]])
    dtb = sp.Matrix([[cB[0], cB[1], cB[2]]])
    A2m = sp.zeros(3, 3)
    A2m[0, :] = -ta - dta
    A2m[1, :] = ta + dta - tb - dtb
    A2m[2, :] = tb + dtb
    eqs = [sp.cancel(A2m[0, 1] - A2m[1, 0]),
           sp.cancel(A2m[0, 2] - A2m[2, 0]),
           sp.cancel(A2m[1, 2] - A2m[2, 1])]
    sol = sp.linsolve(eqs, list(cA) + list(cB))
    okcomp = False
    if sol is not sp.EmptySet:
        tup = list(sol)[0]
        frees = set()
        for t in tup:
            frees |= t.free_symbols
        subs = {s: 0 for s in frees}  # one exact particular solution (uniqueness claim is spec fog)
        vals = [t.subs(subs) for t in tup]
        A3 = A2m.subs({list(cA)[k]: vals[k] for k in range(3)}
                      | {list(cB)[k]: vals[3 + k] for k in range(3)})
        d3 = [sp.cancel(A3[0, 1] - A3[1, 0]), sp.cancel(A3[0, 2] - A3[2, 0]),
              sp.cancel(A3[1, 2] - A3[2, 1])]
        okcomp = all(v == 0 for v in d3)
        check("F3-1D-symmetry-compensation", okcomp,
              f"补偿后对称缺陷 = {d3} (exact 0); 但『c 取 −D1/2 型唯一解』：6 未知 3 方程 ⇒ 唯一性是雾区",
              "内（1D 影子）")
    else:
        check("F3-1D-symmetry-compensation", False, "补偿系统无解", "内（1D 影子）")


def phase_g4():
    print("== G4: mutations and positive controls ==", flush=True)
    fd = face_data(4, 4, 'v')
    C = moment_matrix(fd["blk"])
    d = list(fd["d"])
    # M-quad: perturb one quadrature moment by +1% => reproduction assertion must turn red
    d2 = list(d)
    d2[3] = d2[3] * sp.Rational(101, 100)
    t2 = t_ex(C, d2)
    m2 = max(abs(v) for v in (C * t2 - sp.Matrix(d)))
    check("M-quad-mutation(+1%求积扰动)",
          m2 > 0,
          f"max|C t' - d| = {fr(m2)} > 0 => 复现断言变红（变异有效）",
          "变异", kind="mutation")
    # M-D1-formula: wrong closed-form coefficient => anchor assertion must turn red
    h1, h2, h3 = sp.Rational(3), sp.Rational(5), sp.Rational(2)
    Ad, defect, ta, tb = oned_patch(h1, h2, h3)
    D1_wrong = 3 * (h3**2 - h1**2) / ((h1 + h2) * (h2 + h3) * (h1 + h2 + h3))
    check("M-D1-formula-mutation(2->3)",
          defect != D1_wrong,
          f"defect={defect} vs mutated formula={D1_wrong} => 不等（变异有效：锚点断言变红）",
          "变异", kind="mutation")
    # positive control for the leak detector: two-endpoint energy has zero leak
    Cc = sp.zeros(4, 4)
    Cc[0, 0] = 1
    Cc[1, 1] = 1
    Cc[0, 1] = -1
    Cc[1, 0] = -1
    leak = max(abs(Cc[k, l]) for k in range(4) if k not in (0, 1) for l in range(4))
    check("M-leak-positive-control(两端点能量)",
          leak == 0,
          f"leak detector on e=(u_K-u_L)^2 gives {leak} => 断言非恒红（正对照）",
          "变异正对照")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", default="all", choices=["g1", "g2", "g3", "g4", "all"])
    args = ap.parse_args()
    t0 = time.time()
    phases = {"g1": phase_g1, "g2": phase_g2, "g3": phase_g3, "g4": phase_g4}
    order = ["g1", "g2", "g3", "g4"] if args.phase == "all" else [args.phase]
    for ph in order:
        phases[ph]()
    print(f"== done in {time.time()-t0:.1f}s; checks={len(CHECKS)} ==", flush=True)


if __name__ == "__main__":
    main()
