#!/usr/bin/env python3
"""
OP-1 hunt: 1D NON-UNIFORM grid, operator-level P2 reproduction feasibility.

Question: on a non-uniform 1D grid, is there a linear, symmetric (SPD),
exactly conservative, cell-average-only, bounded-stencil scheme whose INTERIOR
face fluxes reproduce P2 exactly?

Formulation notes:
  * only interior faces get fluxes F_f = sum_L c_{f,L} ubar_L (width-cell
    stencils); the interior block of A depends only on those,
  * boundary rows are affine (they carry Dirichlet data g, not cell averages),
    so they are excluded: exactness on interior faces, symmetry of the interior
    block, SPD of the interior block (boundary rows can always be completed),
  * (Au)_i = F_i - F_{i+1}, F_i = face between cells i-1 and i,
    target F_f(ubar_p) = -p'(x_f)  =>  (A ubar_p)_i = |K_i|(-p'').

Control: uniform grid must be feasible (classical two-point flux).

Run:  ~/miniconda3/envs/py312/bin/python probe_1d_nonuniform.py
"""
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import minimize

rng = np.random.default_rng(20260614)


def cell_avg(p, xc, h):
    P = np.polyint(p)
    return (np.polyval(P, xc + h / 2) - np.polyval(P, xc - h / 2)) / h


def monlap(deg):
    return 2.0 if deg == 2 else 0.0


def run_case(name, hw, width, report_spd=True, level="flux"):
    n = len(hw)
    xc = np.cumsum(hw) - hw / 2
    fx = np.array([xc[i] + hw[i] / 2 for i in range(n - 1)])   # interior faces
    # stencil for interior face f (between cells f and f+1 in 0-based cell idx):
    faces = [(i, i + 1) for i in range(n - 1)]                  # cell pairs
    stencils = []
    for (a, b) in faces:
        c = 0.5 * (a + b)                                       # nominal center
        lo = int(round(c - (width - 1) / 2))
        cells = [i for i in range(lo, lo + width) if 0 <= i < n]
        stencils.append(cells)
    nvar = sum(len(s) for s in stencils)
    IROWS = list(range(1, n - 1))                               # interior rows
    rows, rhs = [], []
    off = 0
    if level == "flux":
        for fi, fcells in enumerate(stencils):
            for deg in (0, 1, 2):
                p = np.zeros(deg + 1); p[0] = 1.0
                row = np.zeros(nvar)
                for si, i in enumerate(fcells):
                    row[off + si] = cell_avg(p, xc[i], hw[i])
                rows.append(row)
                rhs.append(-(deg * fx[fi] ** (deg - 1)) if deg > 0 else 0.0)
            off += len(fcells)
    else:  # residual level: (A ubar_p)_i = |K_i| (-p'') for interior rows
        for i in range(1, n - 1):
            for deg in (0, 1, 2):
                p = np.zeros(deg + 1); p[0] = 1.0
                row = np.zeros(nvar)
                off2 = 0
                for fi, fcells in enumerate(stencils):
                    for si, j in enumerate(fcells):
                        if fi == i:
                            row[off2 + si] += cell_avg(p, xc[j], hw[j])
                        if fi + 1 == i:
                            row[off2 + si] += -cell_avg(p, xc[j], hw[j])
                    off2 += len(fcells)
                rows.append(row)
                rhs.append(hw[i] * (-monlap(deg)))
        off = nvar
    C_ex = np.array(rows); d_ex = np.array(rhs)

    def A_of(x):
        A = np.zeros((n - 2, n - 2))                    # interior block, rows 1..n-2
        off = 0
        for fi, fcells in enumerate(stencils):
            for si, i in enumerate(fcells):
                for (rowcell, sgn) in ((fi, +1), (fi + 1, -1)):
                    if 1 <= rowcell <= n - 2:
                        A[rowcell - 1, i - 1] += sgn * x[off + si] if i >= 1 else 0.0
            off += len(fcells)
        return A

    # NOTE: columns for cell 0 / cell n-1 exist only in boundary rows; interior
    # block uses columns 1..n-2.  Rebuild A_of with proper column mapping:
    def A_of(x):
        A = np.zeros((n, n))
        off = 0
        for fi, fcells in enumerate(stencils):
            for si, i in enumerate(fcells):
                A[fi, i] += x[off + si]
                A[fi + 1, i] += -x[off + si]
            off += len(fcells)
        return A[1:n - 1, 1:n - 1]

    pairs = [(i, j) for i in range(n - 2) for j in range(i + 1, n - 2)]
    A_basis = np.array([A_of(np.eye(nvar)[v]).ravel() for v in range(nvar)])
    C_sym = np.zeros((len(pairs), nvar))
    for pi, (i, j) in enumerate(pairs):
        C_sym[pi] = A_basis[:, i * (n - 2) + j] - A_basis[:, j * (n - 2) + i]
    C = np.vstack([C_ex, C_sym])
    d = np.concatenate([d_ex, np.zeros(len(pairs))])
    x, *_ = np.linalg.lstsq(C, d, rcond=None)
    resid = np.max(np.abs(C @ x - d)) if len(d) else 0.0
    feasible = resid < 1e-8
    print(f"\n--- {name} width={width}: vars={nvar} eqs={C.shape[0]} "
          f"max|Cx-d| = {resid:.3e} -> {'FEASIBLE' if feasible else 'INFEASIBLE'}")
    if not feasible:
        bad = np.argsort(-np.abs(C @ x - d))[:3]
        kind = ["exact" if i < len(d_ex) else "symmetry" for i in bad]
        print(f"    worst rows: {[(int(i), kind[k], float((C @ x - d)[i])) for k, i in enumerate(bad)]}")
        return None, resid
    NS = null_space(C)
    A0 = A_of(x)
    m = n - 2
    Br = np.array([A_of(NS[:, r]).ravel() for r in range(NS.shape[1])]) \
        if NS.shape[1] else np.zeros((0, m * m))

    def fg(t):
        A = (A0 + (t @ Br).reshape(m, m)) if len(t) else A0
        s, V = np.linalg.eigh(A)
        if s.min() <= 1e-12:
            return 1e6 - 1e3 * s.min(), np.zeros_like(t)
        Ainv = (V * (1.0 / s)) @ V.T
        return -np.sum(np.log(s)), -np.einsum('ij,rij->r', Ainv, Br.reshape(-1, m, m))

    best = (-np.inf, x)
    if NS.shape[1] == 0:
        best = (np.linalg.eigvalsh(A0).min(), x)
    r2 = np.random.default_rng(1)

    def lmin_of(t):
        A = (A0 + (t @ Br).reshape(m, m)) if len(t) else A0
        s, V = np.linalg.eigh(A)
        return s, V

    # concave maximization of lambda_min: supergradient ascent + logdet polish
    for trial in range(12 if NS.shape[1] else 0):
        t = np.zeros(NS.shape[1]) if trial == 0 else r2.normal(scale=0.5, size=NS.shape[1])
        step = 0.05
        for it in range(4000):
            s, V = lmin_of(t)
            v = V[:, 0]
            g = np.einsum('i,rij,j->r', v, Br.reshape(-1, m, m), v)
            t = t + step * g
            t = np.clip(t, -1e4, 1e4)
            step *= 0.9995
            if it % 500 == 499:
                step = max(step, 1e-4)
        s, V = lmin_of(t)
        if s.min() <= 1e-9:
            continue
        res = minimize(lambda z: fg(z), t, jac=True, method="L-BFGS-B",
                       bounds=[(-1e4, 1e4)] * NS.shape[1],
                       options=dict(maxiter=300, gtol=1e-10, ftol=1e-14))
        A = x + NS @ res.x if NS.shape[1] else x
        lm = np.linalg.eigvalsh(A_of(A)).min()
        if lm > best[0]:
            best = (lm, A)
    # re-project onto the exact constraint set (kills accumulated NS drift)
    if best[0] > -np.inf:
        xcorr = best[1] - np.linalg.pinv(C) @ (C @ best[1] - d)
        best = (np.linalg.eigvalsh(A_of(xcorr)).min(), xcorr)
    if report_spd:
        print(f"    SPD search: lambda_min(interior block) = {best[0]:.4e} "
              f"({'PD point FOUND' if best[0] > 1e-6 else 'no PD point found'})")
    # reproduction check of returned point on interior rows (full columns)
    def A_full(z):
        A = np.zeros((n, n)); o = 0
        for fi, fcells in enumerate(stencils):
            for si, j in enumerate(fcells):
                A[fi, j] += z[o + si]
                A[fi + 1, j] += -z[o + si]
            o += len(fcells)
        return A
    Af = A_full(best[1])
    werr = 0.0
    for _ in range(5):
        p = rng.normal(size=3)
        up = np.array([cell_avg(p, xc[i], hw[i]) for i in range(n)])
        tgt = hw * (-np.polyval(np.polyder(p, 2), xc))
        werr = max(werr, np.max(np.abs((Af @ up)[1:n - 1] - tgt[1:n - 1])))
    print(f"    reproduction of returned point (interior rows): max err {werr:.2e}")
    return best[0], resid


print("=" * 72)
print("1D operator-level feasibility: P2 reproduction + symmetry")
print("=" * 72)
hw_uni = np.full(10, 0.1)
hw_non = 0.05 + np.random.default_rng(3).random(10) * 0.2
hw_non2 = 0.05 + np.random.default_rng(11).random(14) * 0.2
res = []
for level in ("flux", "resid"):
    for width in (4, 6):
        lm, r = run_case(f"uniform  n=10 {level}", hw_uni, width, level=level)
        res.append((f"uniform {level}", width, r, lm))
for level in ("flux", "resid"):
    for width in (4, 6):
        lm, r = run_case(f"non-unif n=10 {level}", hw_non, width, level=level)
        res.append((f"non-unif {level}", width, r, lm))
for level in ("flux", "resid"):
    for width in (4, 6):
        lm, r = run_case(f"non-unif n=14 {level}", hw_non2, width, level=level)
        res.append((f"non14  {level}", width, r, lm))

print()
print("=" * 72)
print("SUMMARY")
for row in res:
    print(f"  {row[0]:11s} width={row[1]}  resid={row[2]:.2e}  lambda_min={row[3]}")
print("=" * 72)
