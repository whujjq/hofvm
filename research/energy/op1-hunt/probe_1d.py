#!/usr/bin/env python3
"""
OP-1 hunt, 1D probes.  OP-1 (docs/archive/hofvm2-research/open-problems.md):
  linear + SPD + cell-average-only + bounded stencil + single-valued face flux
  conservation  =>  cannot reproduce degree >= 2 polynomials exactly.

Convention (matches OP-1:  sum_{s<∂K} F_s = |K| f_K, f = -p''):
  F_{i+1/2} = (1/h) sum_j gamma_j u_{i+j};   (Au)_i = F_{i+1/2} - F_{i-1/2}.
  Flux-level P2 exactness:  F_{i+1/2} = -p'(x_{i+1/2}) for all quadratics p
  <=>  S0 := sum gamma = 0,  S1 := sum j gamma_j = -1,  S2 := sum j^2 gamma_j = -1.

Sections:
  A. uniform grid flux algebra: symmetry of A forces the identity S2 = S1,
     which is exactly what flux-level P2 exactness needs (no contradiction).
     Classical two-point flux verified as counterexample.
  B. classical operator: symmetric / SPD / conservation / P2 exactness.
  C. energy counterexample (wide-difference + curvature form): symmetric,
     exact H1 inner product on P2 x P2, conservative, face flux exact on P2.
  D. non-uniform 1D: local quadratic-reconstruction energy, exact on P2 x P2.
  E. precise inequality for the RESTRICTED class (pure two-point weight,
     translation invariant): per-cell excess (h^3/6)(p'')^2 > 0.

Run:  ~/miniconda3/envs/py312/bin/python probe_1d.py
"""
import numpy as np

rng = np.random.default_rng(20260614)
FAIL = []


def check(name, cond, detail=""):
    tag = "PASS" if cond else "FAIL"
    if not cond:
        FAIL.append(name)
    print(f"  [{tag}] {name}  {detail}")


def rand_quad():
    return rng.normal(size=3)          # a x^2 + b x + c, np.poly order desc


def poly_prod_integral(p, q, lo, hi):
    """exact integral of p' q' over [lo,hi] for degree-2 polys"""
    r = np.polymul(np.polyder(p), np.polyder(q))
    R = np.polyint(r)
    return np.polyval(R, hi) - np.polyval(R, lo)


def cell_avg(p, xc, h):
    P = np.polyint(p)
    return (np.polyval(P, xc + h / 2) - np.polyval(P, xc - h / 2)) / h


print("=" * 72)
print("Section A: uniform grid, flux-level algebra")
print("=" * 72)
M = 4
js = np.arange(-M, M + 2)                       # flux stencil indices
h = 1.0
xs = js * h
face = 0.5 * h

rows, rhs = [], []
for deg in (0, 1, 2):
    p = np.zeros(deg + 1); p[0] = 1.0           # x^deg
    rows.append([cell_avg(p, x, h) for x in xs])
    rhs.append(-(deg * face ** (deg - 1)) if deg > 0 else 0.0)   # target -p'(face)
A_ex = np.array(rows); b_ex = np.array(rhs)
S = lambda g, k: float(np.sum((js ** k) * g))

g_cls = np.zeros(len(js))
g_cls[np.where(js == 0)[0][0]] = 1.0
g_cls[np.where(js == 1)[0][0]] = -1.0
check("A1 classical gamma (1 at j=0, -1 at j=1) has flux-level P2 exactness",
      np.allclose(A_ex @ g_cls, b_ex, atol=1e-12),
      f"S0={S(g_cls,0):.1f} S1={S(g_cls,1):.1f} S2={S(g_cls,2):.1f}")

# symmetry rows: k_m = gamma_m - gamma_{m+1} even:  k_m - k_{-m} = 0
A_sym = np.zeros((M, len(js)))
for r, m in enumerate(range(1, M + 1)):
    i_m = np.where(js == m)[0][0]; i_mp = np.where(js == m + 1)[0][0]
    i_nm = np.where(js == -m)[0][0]; i_nmp = np.where(js == -m + 1)[0][0]
    A_sym[r, i_m] += 1; A_sym[r, i_mp] -= 1
    A_sym[r, i_nm] -= 1; A_sym[r, i_nmp] += 1
check("A2 classical gamma gives symmetric residual operator",
      np.allclose(A_sym @ g_cls, 0, atol=1e-12))

# forced identity: on {S0 = 0} n {k even}, the functional S2 - S1 vanishes
v = js.astype(float) ** 2 - js.astype(float)      # (S2 - S1) coefficients
A_both = np.vstack([A_ex[:1], A_sym])
coef, *_ = np.linalg.lstsq(A_both.T, v, rcond=None)
check("A3 symmetry + conservativity FORCE the identity S2 = S1",
      np.allclose(A_both.T @ coef, v, atol=1e-9),
      "flux-level P2 exactness (S2=S1=-1) is therefore compatible with symmetry")

# explicit symbol check of the identity on random symmetric-conservative gammas
ok = True
for _ in range(200):
    g = rng.normal(size=len(js)) * np.exp(-0.3 * np.abs(js))
    g -= S(g, 0) / len(js) * 0.0                  # keep general
    A = np.vstack([A_ex[:1], A_sym])
    # project g onto the feasible affine subspace {S0=0, k even}
    x, *_ = np.linalg.lstsq(A, np.zeros(A.shape[0]), rcond=None)
    null = np.linalg.svd(A)[2][np.linalg.matrix_rank(A):]
    g2 = null.T @ rng.normal(size=null.shape[0])
    g2[np.abs(g2) < 1e-14] = 0.0
    if abs(S(g2, 2) - S(g2, 1)) > 1e-8 * (1 + abs(S(g2, 2))):
        ok = False
check("A4 random schemes in the symmetric+conservative class satisfy S2 = S1", ok)

print()
print("Section B: classical scheme as counterexample (operator level)")
print("=" * 72)
n, h = 12, 0.1
x = (np.arange(n) + 0.5) * h
Aop = (np.diag(2.0 * np.ones(n)) - np.diag(np.ones(n - 1), 1)
       - np.diag(np.ones(n - 1), -1)) / h
check("B1 operator symmetric", np.allclose(Aop, Aop.T, atol=1e-14))
ev = np.linalg.eigvalsh(Aop)
check("B2 operator SPD (Dirichlet)", ev.min() > 0, f"lambda_min={ev.min():.4f}")
p = rand_quad()
ubar = np.array([cell_avg(p, xi, h) for xi in x])
res = Aop @ ubar
tgt = h * (-np.polyval(np.polyder(p, 2), x))       # |K| f_K, f = -p''
check("B3 residual exact on P2 interior:  A u = |K|(-p'')",
      np.max(np.abs(res[1:-1] - tgt[1:-1])) < 1e-12,
      f"max err {np.max(np.abs(res[1:-1]-tgt[1:-1])):.2e} (boundary rows carry boundary flux)")
F = (ubar[:-1] - ubar[1:]) / h                      # F_{i+1/2} = (u_i-u_{i+1})/h
res2 = np.zeros(n); res2[0] = F[0]; res2[-1] = -F[-1]
res2[1:-1] = F[1:] - F[:-1]
check("B4 conservation: residual = single-valued face flux differences",
      np.max(np.abs(res[1:-1] - res2[1:-1])) < 1e-12)
xf = (np.arange(n - 1) + 1.0) * h
check("B5 face flux exact on P2:  F = -p'(face)",
      np.max(np.abs(F + np.polyval(np.polyder(p), xf))) < 1e-12)

print()
print("Section C: energy counterexample, exact H1 inner product on P2")
print("=" * 72)
# a(u,v) = sum_i [ (u_{i+1}-u_{i-1})(v_{i+1}-v_{i-1})/(4h)
#                + (d2u_i)(d2v_i)/(12h) ],  windows i = 1..n-2
n, h = 14, 0.1
x = (np.arange(n) + 0.5) * h
K = np.zeros((n, n))
for i in range(1, n - 1):
    g = np.zeros(n); g[i + 1] = 1; g[i - 1] = -1
    s = np.zeros(n); s[i + 1] = 1; s[i] = -2; s[i - 1] = 1
    K += np.outer(g, g) / (4 * h) + np.outer(s, s) / (12 * h)
check("C1 energy bilinear form symmetric", np.allclose(K, K.T, atol=1e-12))
ev = np.linalg.eigvalsh(K)
check("C2 PSD, kernel = constants",
      ev[0] < 1e-8 * ev[-1] and ev[1] > 1e-8 * ev[-1],
      f"eig range [{ev[0]:.2e}, {ev[-1]:.2e}]")
lo, hi = x[1] - h / 2, x[-2] + h / 2
err = 0.0
for _ in range(20):
    p, q = rand_quad(), rand_quad()
    up = np.array([cell_avg(p, xi, h) for xi in x])
    uq = np.array([cell_avg(q, xi, h) for xi in x])
    err = max(err, abs(up @ K @ uq - poly_prod_integral(p, q, lo, hi)))
check("C3 energy exact on P2 x P2:  a(p,q) = int p'q'", err < 1e-9, f"max err {err:.2e}")
p = rand_quad(); up = np.array([cell_avg(p, xi, h) for xi in x])
tgt = h * (-np.polyval(np.polyder(p, 2), x))
check("C4 operator exact on P2 (interior rows): (Kp)_i = |K|(-p'')",
      np.max(np.abs((K @ up)[2:-2] - tgt[2:-2])) < 1e-9)
mm = np.arange(-5, 6)
kv = np.array([K[n // 2, n // 2 + m] for m in mm])
g = np.array([kv[mm >= m].sum() for m in mm])        # g_m = sum_{l>=m} k_l
resid_k = np.max(np.abs((g[:-1] - g[1:]) - kv[:-1]))
check("C5 flux extraction: k_m = g_m - g_{m+1} solved exactly", resid_k < 1e-10)
fp = 0.0
for _ in range(10):
    p = rand_quad(); up = np.array([cell_avg(p, xi, h) for xi in x])
    for i in range(3, n - 5):
        Fv = sum(gj * up[i + m] for gj, m in zip(g, mm))
        fp = max(fp, abs(Fv + np.polyval(np.polyder(p), (i + 1) * h)))
check("C6 extracted single-valued face flux exact on P2 (F = -p'(face))",
      fp < 1e-8, f"max err {fp:.2e};  g = " + np.array2string(g, precision=4))

print()
print("Section D: non-uniform 1D grid, reconstruction energy")
print("=" * 72)
n = 12
hw = 0.02 + rng.random(n) * 0.2
xc = np.cumsum(hw) - hw / 2
Km = np.zeros((n, n))
Pfun = np.zeros((n, n)); Cfun = np.zeros((n, n))
for i in range(1, n - 1):
    idx = [i - 1, i, i + 1]
    Mat = np.array([[xc[j] ** 2 + hw[j] ** 2 / 12, xc[j], 1.0] for j in idx])
    coef = np.linalg.inv(Mat)
    for row, j in enumerate(idx):
        Pfun[i, j] += 2 * coef[0, row] * xc[i] + coef[1, row]
        Cfun[i, j] += 2 * coef[0, row]
    Km += hw[i] * np.outer(Pfun[i], Pfun[i]) + (hw[i] ** 3 / 12) * np.outer(Cfun[i], Cfun[i])
check("D1 non-uniform energy symmetric", np.allclose(Km, Km.T, atol=1e-12))
ev = np.linalg.eigvalsh(Km)
check("D2 PSD, kernel = constants",
      ev[0] < 1e-8 * ev[-1] and ev[1] > 1e-8 * ev[-1],
      f"eig range [{ev[0]:.2e}, {ev[-1]:.2e}]")
lo, hi = xc[1] - hw[1] / 2, xc[-2] + hw[-2] / 2
err = 0.0
for _ in range(20):
    p, q = rand_quad(), rand_quad()
    up = np.array([cell_avg(p, xc[i], hw[i]) for i in range(n)])
    uq = np.array([cell_avg(q, xc[i], hw[i]) for i in range(n)])
    err = max(err, abs(up @ Km @ uq - poly_prod_integral(p, q, lo, hi)))
check("D3 non-uniform energy exact on P2 x P2", err < 1e-9, f"max err {err:.2e}")
check("D4 conservative: row sums zero (flux form exists, local)",
      np.max(np.abs(Km.sum(axis=1))) < 1e-9)

print()
print("Section E: restricted class (pure two-point weight, translation invariant)")
print("=" * 72)
# per-cell split of a(u,u) = sum_f w_f (u_{i+1}-u_i)^2  (each face halved):
#   two-point cell contribution :  w h^2 P_i^2 + w h^4 (p'')^2 / 4
#   exact  cell energy of p     :  h P_i^2 + h^3 (p'')^2 / 12
# matching the P_i^2 term forces w = 1/h, leaving a curvature excess
#   (h^3/6)(p'')^2 per cell > 0  for every genuine quadratic.
n, h = 500, 0.01
x = (np.arange(n) + 0.5) * h
worst = 0.0
for _ in range(30):
    p = rand_quad()
    up = np.array([cell_avg(p, xi, h) for xi in x])
    Pp = np.polyval(np.polyder(p), x)
    ppp = np.polyval(np.polyder(p, 2), x[0])
    jp = np.diff(up)                                  # jumps at interior faces
    two_cell = (jp[:-1] ** 2 + jp[1:] ** 2) / (2 * h)  # w = 1/h, per interior cell
    exact_cell = h * Pp[1:-1] ** 2 + (h ** 3 / 12) * ppp ** 2
    excess = two_cell - exact_cell
    expected = np.full_like(excess, (h ** 3 / 6) * ppp ** 2)
    worst = max(worst, np.max(np.abs(excess - expected))
                / (np.max(np.abs(two_cell)) + 1e-300))
check("E1 identity: two-point(1/h) exceeds exact energy by (h^3/6)(p'')^2 per cell",
      worst < 1e-9, f"max err / term scale {worst:.2e} (exact identity; fp cancellation)")
p = rand_quad()
up = np.array([cell_avg(p, xi, h) for xi in x])
Pp = np.polyval(np.polyder(p), x)
ppp = np.polyval(np.polyder(p, 2), x[0])
jp = np.diff(up)
exact_cell = h * Pp[1:-1] ** 2 + (h ** 3 / 12) * ppp ** 2
gapmin = np.inf
for w in np.linspace(0.2 / h, 3.0 / h, 281):
    two_cell = w * (jp[:-1] ** 2 + jp[1:] ** 2) / 2
    gapmin = min(gapmin, abs(np.sum(two_cell) - np.sum(exact_cell)))
check("E2 no translation-invariant two-point weight reproduces P2 energy",
      gapmin > 1e-6, f"min |total gap| over w-sweep = {gapmin:.3e}")
# the gap is a perfect square-type quantity: (wh^2-h) * sum P_i^2 term
w_opt = 1 / h
two_cell = w_opt * (jp[:-1] ** 2 + jp[1:] ** 2) / 2
gap_formula = ((w_opt * h ** 4 / 4 - h ** 3 / 12) * ppp ** 2) * len(exact_cell)
check("E3 closed form of the deficit matches: (h^3/6)(p'')^2 * n_cells",
      abs(np.sum(two_cell) - np.sum(exact_cell) - gap_formula) < 1e-9,
      f"gap={np.sum(two_cell)-np.sum(exact_cell):.6e}, formula={gap_formula:.6e}")

print()
print("=" * 72)
print("1D VERDICT:", "ALL CHECKS PASSED" if not FAIL else f"FAILURES: {FAIL}")
print("=" * 72)
