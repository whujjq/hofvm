#!/usr/bin/env python3
"""
OP-1 hunt: WHY is flux-exact P2 + symmetry infeasible on non-uniform 1D grids?
Three diagnostics:

  (1) minimal patch algebra: 3 cells (h1,h2,h3), two interior faces, each face
      flux = linear combination of the 3 cell averages, exact on P2.
      Exactness determines both fluxes uniquely; then the two symmetry
      conditions of the interior block are checked exactly.  Sweep the
      non-uniformity to extract the closed-form mismatch.

  (2) Farkas certificate on the full probe system (n=10, width=4):
      y with y^T C = 0 but y^T d != 0 proves infeasibility exactly.
      Report the certificate and which rows carry it.

  (3) scaling sanity: row-equilibrated least squares + rank, and the residual
      vs non-uniformity amplitude (real infeasibility must vanish at amp -> 0).

Run:  ~/miniconda3/envs/py312/bin/python probe_1d_obstruction.py
"""
import numpy as np

rng = np.random.default_rng(20260614)


def cell_avg(p, xc, h):
    P = np.polyint(p)
    return (np.polyval(P, xc + h / 2) - np.polyval(P, xc - h / 2)) / h


print("=" * 72)
print("(1) minimal patch: 3 cells, two faces, exact-on-P2 fluxes, symmetry test")
print("=" * 72)


def patch_mismatch(h1, h2, h3):
    x1 = 0.0
    x2 = x1 + (h1 + h2) / 2
    x3 = x2 + (h2 + h3) / 2
    s_a = x1 + h1 / 2          # face between 1-2
    s_b = x2 + h2 / 2          # face between 2-3
    M = np.array([[1.0, 1.0, 1.0],
                  [x1, x2, x3],
                  [x1**2 + h1**2/12, x2**2 + h2**2/12, x3**2 + h3**2/12]])
    a = np.linalg.solve(M, np.array([0.0, -1.0, -2 * s_a]))
    b = np.linalg.solve(M, np.array([0.0, -1.0, -2 * s_b]))
    D1 = (b[0] - a[0]) - a[1]      # symmetry A_21 = A_12  ->  0 required
    D2 = (b[2] - a[2]) + b[1]      # symmetry A_23 = A_32  ->  0 required
    return D1, D2


for h in [(1.0, 1.0, 1.0), (1.1, 1.0, 1.0), (1.0, 1.1, 1.0), (1.0, 1.0, 1.1),
          (1.2, 1.0, 0.9), (0.5, 1.0, 1.5), (1.0, 2.0, 3.0)]:
    D1, D2 = patch_mismatch(*h)
    print(f"  h=({h[0]:.2f},{h[1]:.2f},{h[2]:.2f})   D1={D1:+.6e}  D2={D2:+.6e}")

# amplitude sweep along h = (1+t, 1, 1-t): how fast does the mismatch grow?
print("\n  amplitude sweep h=(1+t,1,1-t):")
prev = None
for t in [0.0, 1e-3, 1e-2, 5e-2, 0.1, 0.2, 0.4]:
    D1, D2 = patch_mismatch(1 + t, 1.0, 1 - t)
    ratio = f"D1/t={D1/t:.4e}" if t else "D1/t=  --"
    print(f"    t={t:6.3f}  D1={D1:+.4e}  D2={D2:+.4e}  {ratio}")

# closed-form hypothesis: D1 = k * (something in h1,h2,h3)
# fit against candidate basis functions on random widths
print("\n  closed-form probe on random widths (target: exact identity):")
resids = []
for _ in range(5):
    h1, h2, h3 = 0.3 + rng.random(3) * 1.5
    D1, D2 = patch_mismatch(h1, h2, h3)
    # candidate: D1 = c * (h2-h1)(h3-h1)(h3-h2) / scale  (antisymmetric vanish on uniform)
    cand = (h2 - h1) * (h3 - h1) * (h3 - h2)
    print(f"    h=({h1:.4f},{h2:.4f},{h3:.4f})  D1={D1:+.6e}  D2={D2:+.6e}  "
          f"D1/cand={D1/cand if cand != 0 else float('nan'):+.6e}  "
          f"D2/cand={D2/cand if cand != 0 else float('nan'):+.6e}")

print()
print("=" * 72)
print("(2) Farkas certificate on the full system (n=10, width=4)")
print("=" * 72)
n = 10
hw = 0.05 + np.random.default_rng(3).random(n) * 0.2
xc = np.cumsum(hw) - hw / 2
fx = np.array([xc[i] + hw[i] / 2 for i in range(n - 1)])
width = 4
stencils = []
for i in range(n - 1):
    c = i + 0.5
    lo = int(round(c - (width - 1) / 2))
    stencils.append([j for j in range(lo, lo + width) if 0 <= j < n])
nvar = sum(len(s) for s in stencils)
rows, rhs = [], []
off = 0
for fi, cells in enumerate(stencils):
    for deg in (0, 1, 2):
        p = np.zeros(deg + 1); p[0] = 1.0
        row = np.zeros(nvar)
        for si, j in enumerate(cells):
            row[off + si] = cell_avg(p, xc[j], hw[j])
        rows.append(row)
        rhs.append(-(deg * fx[fi] ** (deg - 1)) if deg > 0 else 0.0)
    off += len(cells)
C_ex = np.array(rows); d_ex = np.array(rhs)


def A_of(x):
    A = np.zeros((n, n))
    off = 0
    for fi, cells in enumerate(stencils):
        for si, j in enumerate(cells):
            A[fi, j] += x[off + si]
            A[fi + 1, j] += -x[off + si]
        off += len(cells)
    return A[1:n - 1, 1:n - 1]


m = n - 2
pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
A_basis = np.array([A_of(np.eye(nvar)[v]).ravel() for v in range(nvar)])
C_sym = np.zeros((len(pairs), nvar))
for pi, (i, j) in enumerate(pairs):
    C_sym[pi] = A_basis[:, i * m + j] - A_basis[:, j * m + i]
C = np.vstack([C_ex, C_sym])
d = np.concatenate([d_ex, np.zeros(len(pairs))])

# row equilibration
sc = np.linalg.norm(C, axis=1); sc[sc == 0] = 1.0
Cs = C / sc[:, None]; ds = d / sc
U, S, Vt = np.linalg.svd(Cs, full_matrices=True)
rank = int(np.sum(S > S[0] * 1e-11))
print(f"  shape {Cs.shape}, numerical rank {rank}, smallest sv {S[-1]:.3e}")
left_null = U[:, rank:]                      # columns span left null space of Cs
proj = left_null.T @ ds
k = np.argmax(np.abs(proj))
y = left_null[:, k]
print(f"  |y^T d| max over certificate basis = {np.abs(proj).max():.6e}   "
      f"(scale ||d||={np.linalg.norm(ds):.3e})")
print(f"  => {'INFEASIBLE (exact certificate)' if np.abs(proj).max() > 1e-8 else 'feasible (artifact resolved)'}")
# which rows carry the certificate
nz = np.argsort(-np.abs(y))[:8]
def rowname(i):
    if i < len(d_ex):
        return f"exact face {i//3} deg {i%3}"
    return f"symmetry pair {pairs[i - len(d_ex)]}"
print("  certificate support:", [(rowname(int(i)), float(y[i])) for i in nz])

print()
print("=" * 72)
print("(3) residual vs non-uniformity amplitude (row-equilibrated lstsq)")
print("=" * 72)
for amp in [0.0, 0.01, 0.02, 0.05, 0.1, 0.2]:
    hwn = 0.1 * (1 + amp * (np.random.default_rng(5).random(n) - 0.5) * 2)
    xc2 = np.cumsum(hwn) - hwn / 2
    fx2 = np.array([xc2[i] + hwn[i] / 2 for i in range(n - 1)])
    r2 = []
    off = 0
    rows2, rhs2 = [], []
    for fi, cells in enumerate(stencils):
        for deg in (0, 1, 2):
            p = np.zeros(deg + 1); p[0] = 1.0
            row = np.zeros(nvar)
            for si, j in enumerate(cells):
                row[off + si] = cell_avg(p, xc2[j], hwn[j])
            rows2.append(row)
            rhs2.append(-(deg * fx2[fi] ** (deg - 1)) if deg > 0 else 0.0)
        off += len(cells)
    Cx2 = np.array(rows2); dx2 = np.array(rhs2)
    Ab2 = []
    for v in range(nvar):
        A = np.zeros((n, n))
        offv = 0
        for fi, cells in enumerate(stencils):
            for si, j in enumerate(cells):
                A[fi, j] += (np.eye(nvar)[v][offv + si])
                A[fi + 1, j] += -(np.eye(nvar)[v][offv + si])
            offv += len(cells)
        Ab2.append(A[1:n - 1, 1:n - 1].ravel())
    Ab2 = np.array(Ab2)
    Cs2 = np.zeros((len(pairs), nvar))
    for pi, (i, j) in enumerate(pairs):
        Cs2[pi] = Ab2[:, i * m + j] - Ab2[:, j * m + i]
    Cc = np.vstack([Cx2, Cs2]); dd = np.concatenate([dx2, np.zeros(len(pairs))])
    scc = np.linalg.norm(Cc, axis=1); scc[scc == 0] = 1.0
    Ccs = Cc / scc[:, None]; dds = dd / scc
    x3, *_ = np.linalg.lstsq(Ccs, dds, rcond=None)
    resid = np.max(np.abs(Ccs @ x3 - dds))
    print(f"  amp={amp:5.2f}  max|Cx-d| (equilibrated) = {resid:.6e}")
print("=" * 72)
