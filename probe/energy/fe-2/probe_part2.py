#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""fe-2 probe part2：harness 自检 + G4 变异 + G2 旁记（快速版）
（probe.py 的 L2/L3 已给 G1 红灯；本文件补：①装配符号约定自检（TPFA 对称控制 +
   min-norm gamma 独立交叉验证）②M3/M5/M1/M4 变异 ③G2 旁记 mod-p 精确秩）"""
import sys, time
import numpy as np
from fractions import Fraction as F
from sympy import Matrix, Rational

T0 = time.time()
def log(*a):
    print(*a); sys.stdout.flush()

MONS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
S4 = [0, 1, 0, -1]; C4 = [1, 0, -1, 0]
def px(m, n): return S4[m % 4] * C4[n % 4]
def py(m, n): return C4[m % 4] * S4[(n + 2) % 4]
def V(m, n, eps): return (Rational(m) + eps * px(m, n), Rational(n) + eps * py(m, n))
def cross2(a, b): return a[0] * b[1] - a[1] * b[0]
def sub(a, b): return (a[0] - b[0], a[1] - b[1])
def mid(p, q): return ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
def tri_area2(p0, p1, p2): return cross2(sub(p1, p0), sub(p2, p0))
def tri_int_mon(a, b, p0, p1, p2):
    ar2 = tri_area2(p0, p1, p2)
    m01, m12, m20 = mid(p0, p1), mid(p1, p2), mid(p2, p0)
    f = lambda p: (p[0] ** a) * (p[1] ** b)
    return ar2 / 2 * (f(m01) + f(m12) + f(m20)) / 3
def cell_quad(m, n, eps):
    return (V(m, n, eps), V(m + 1, n, eps), V(m + 1, n + 1, eps), V(m, n + 1, eps))
def cell_area(m, n, eps):
    v0, v1, v2, v3 = cell_quad(m, n, eps)
    return (tri_area2(v0, v1, v2) + tri_area2(v0, v2, v3)) / 2
def cell_center(m, n, eps):
    v0, v1, v2, v3 = cell_quad(m, n, eps)
    return ((v0[0] + v1[0] + v2[0] + v3[0]) / 4, (v0[1] + v1[1] + v2[1] + v3[1]) / 4)
CELL_CACHE = {}
def cell_avg(m, n, a, b, eps):
    key = (m, n, a, b, eps)
    if key in CELL_CACHE: return CELL_CACHE[key]
    v0, v1, v2, v3 = cell_quad(m, n, eps)
    ar = (tri_area2(v0, v1, v2) + tri_area2(v0, v2, v3)) / 2
    val = (tri_int_mon(a, b, v0, v1, v2) + tri_int_mon(a, b, v0, v2, v3)) / ar
    CELL_CACHE[key] = val
    return val
def face_geom(kind, m, n, eps):
    if kind == 'E':
        p0, p1 = V(m + 1, n, eps), V(m + 1, n + 1, eps)
        own, nei = (m, n), (m + 1, n)
    else:
        p0, p1 = V(m, n + 1, eps), V(m + 1, n + 1, eps)
        own, nei = (m, n), (m, n + 1)
    t = sub(p1, p0); nraw = (t[1], -t[0])
    d = sub(cell_center(*nei, eps), cell_center(*own, eps))
    if nraw[0] * d[0] + nraw[1] * d[1] < 0: nraw = (-nraw[0], -nraw[1])
    return dict(mid=mid(p0, p1), nraw=nraw, own=own, nei=nei)
def mon_grad(a, b, x, y):
    dx = Rational(a) * x ** (a - 1) * y ** b if a > 0 else Rational(0)
    dy = Rational(b) * x ** a * y ** (b - 1) if b > 0 else Rational(0)
    return (dx, dy)
def mon_lap(a, b):
    return Rational(a * (a - 1) if a >= 2 else 0) + Rational(b * (b - 1) if b >= 2 else 0)
SLOTS5 = [(di, dj) for di in range(-2, 3) for dj in range(-2, 3)]
SLOTS3 = [(di, dj) for di in range(-1, 2) for dj in range(-1, 2)]

def face_gamma(kind, m, n, eps, lam=(1, 1), wmode='spec', slots=SLOTS5,
               drop_row=None, wrapN=None):
    fg = face_geom(kind, m, n, eps)
    rows, rhs = [], []
    for j, (a, b) in enumerate(MONS):
        r = [cell_avg(m + di, n + dj, a, b, eps) for (di, dj) in slots]
        gx, gy = mon_grad(a, b, *fg['mid'])
        rows.append(r); rhs.append(-(lam[0] * gx * fg['nraw'][0] + lam[1] * gy * fg['nraw'][1]))
    if drop_row is not None:
        rows = [r for j, r in enumerate(rows) if j != drop_row]
        rhs = [v for j, v in enumerate(rhs) if j != drop_row]
    Mm = Matrix(rows); b = Matrix(rhs); rankM = Mm.rank()
    w = []
    for (di, dj) in slots:
        cm, cn = m + di, n + dj
        if wmode == 'spec':
            ar = cell_area(cm, cn, eps); cc = cell_center(cm, cn, eps)
            d2 = (cc[0] - fg['mid'][0]) ** 2 + (cc[1] - fg['mid'][1]) ** 2
            w.append(ar / d2)
        else:
            w.append(Rational(1))
    Dw = Matrix.diag(*[1 / wi for wi in w])
    S = Mm * Dw * Mm.T
    gamma = Dw * Mm.T * S.LUsolve(b)
    assert all(v == 0 for v in (Mm * gamma - b))
    gd = {}
    for si, (di, dj) in enumerate(slots):
        cm, cn = m + di, n + dj
        if wrapN: cm, cn = cm % wrapN, cn % wrapN
        gd[(cm, cn)] = gd.get((cm, cn), Rational(0)) + gamma[si]
    return gd, rankM, gamma, w, Mm, b

def A_row(m, n, eps, **kw):
    row = {}
    for kind, mm, nn, sgn in (('E', m, n, +1), ('N', m, n, +1),
                              ('E', m - 1, n, -1), ('N', m, n - 1, -1)):
        gd, _, _, _, _, _ = face_gamma(kind, mm, nn, eps, **kw)
        for k, v in gd.items():
            row[k] = row.get(k, Rational(0)) + sgn * v
    return {k: v for k, v in row.items() if v != 0}

log("=" * 76)
log("fe-2 probe part2：harness 自检 + G4 变异 + G2 旁记")
log("=" * 76)

# ---------------- A1 装配符号自检：两点通量（图拉普拉斯）必须精确对称 ----------
log("\n[A1 harness 自检] TPFA 两点通量装配对称性（精确有理）")
for eps in [Rational(0), Rational(1, 10)]:
    # F_f = c_f (ubar_L - ubar_K)，c_f=1；装配 A[K][L]+=c, A[K][K]-=c, A[L][K]+=c, A[L][L]-=c
    A = {}
    def addA(r, c, v):
        A.setdefault(r, {}); A[r][c] = A[r].get(c, Rational(0)) + v
    for m in range(-1, 3):
        for n in range(-1, 3):
            for (kind, K, L) in (('E', (m, n), (m + 1, n)), ('N', (m, n), (m, n + 1))):
                addA(K, L, Rational(1)); addA(K, K, Rational(-1))
                addA(L, K, Rational(1)); addA(L, L, Rational(-1))
    mx = Rational(0)
    for K in A:
        for Kp in A.get(K, {}):
            mx = max(mx, abs(A[K].get(Kp, Rational(0)) - A.get(Kp, {}).get(K, Rational(0))))
    log(f"  eps={eps}: max|A-A^T| = {mx}  -> {'GREEN(装配符号正确)' if mx == 0 else 'RED: harness 符号错!'}")
    assert mx == 0

# ---------------- A2 min-norm gamma 独立交叉验证（numpy float KKT） ----------
log("\n[A2 harness 自检] min-norm gamma：sympy vs numpy SVD 独立实现")
eps = Rational(1, 10)
gd, rankM, gamma_s, w, Mm, b = face_gamma('E', 0, 0, eps)
Mf = np.array([[float(v) for v in r] for r in Mm.tolist()])
bf = np.array([float(v) for v in b])
Wf = np.diag([float(wi) for wi in w])
# min 1/2 gamma^T W gamma s.t. M gamma = b（独立路径：KKT）<=> gamma = W^{-1}M^T(MW^{-1}M^T)^{-1}b
KKT = np.block([[Wf, Mf.T], [Mf, np.zeros((6, 6))]])
sol = np.linalg.solve(KKT, np.concatenate([np.zeros(25), bf]))
g_np = sol[:25]
g_sy = np.array([float(v) for v in gamma_s])
log(f"  max|gamma_syp y - gamma_numpy| = {np.abs(g_sy - g_np).max():.3e}  "
    f"-> {'GREEN(实现一致)' if np.abs(g_sy - g_np).max() < 1e-9 else 'RED: 实现分歧'}")

# ---------------- G4 变异 ----------------
log("\n[G4 变异]（每条断言先见红）")
epsM = Rational(1, 10)
# M3：删约束行 x^2（下标 3）-> F1 红
gd3, _, _, _, _, _ = face_gamma('E', 0, 0, epsM, drop_row=3)
log("  [M3 删 x^2 行] F1 逐单项式 diff：")
for (a, b) in MONS:
    Fv = sum(gd3[k] * cell_avg(k[0], k[1], a, b, epsM) for k in gd3)
    fg = face_geom('E', 0, 0, epsM)
    gx, gy = mon_grad(a, b, *fg['mid'])
    exact = -(gx * fg['nraw'][0] + gy * fg['nraw'][1])
    if Fv != exact:
        log(f"    p=x^{a}y^{b}: diff = {float(Fv - exact):.6e}  -> 断言见红 OK")
log(f"    （对照：未删行时 F1 恒 0，见 probe.log L1）")
# M5：扰动轨截断 gamma(0) 用于 eps>0 -> F1 红，看缩放
log("  [M5 截断 gamma^0] F1 max|diff| 随 eps 缩放：")
gd00, _, _, _, _, _ = face_gamma('E', 0, 0, Rational(0))
for epsx in [Rational(1, 20), Rational(1, 10), Rational(3, 20)]:
    worst = Rational(0)
    for (a, b) in MONS:
        Fv = sum(gd00[k] * cell_avg(k[0], k[1], a, b, epsx) for k in gd00)
        fg = face_geom('E', 0, 0, epsx)
        gx, gy = mon_grad(a, b, *fg['mid'])
        exact = -(gx * fg['nraw'][0] + gy * fg['nraw'][1])
        worst = max(worst, abs(Fv - exact))
    log(f"    eps={str(epsx):6s} max|diff| = {float(worst):.6e}  diff/eps = {float(worst / epsx):.6e}")
# M1：W->I + 各向异性 Lambda=diag(2,1) —— spec 预期 F1 红；实测如实记
log("  [M1 W->I] Lambda=diag(2,1), eps=3/20（spec 预期 F1 红）：")
for wmode in ('spec', 'I'):
    gd, _, _, _, _, _ = face_gamma('E', 0, 0, Rational(3, 20), lam=(2, 1), wmode=wmode)
    worst = Rational(0)
    for (a, b) in MONS:
        Fv = sum(gd[k] * cell_avg(k[0], k[1], a, b, Rational(3, 20)) for k in gd)
        fg = face_geom('E', 0, 0, Rational(3, 20))
        gx, gy = mon_grad(a, b, *fg['mid'])
        exact = -(2 * gx * fg['nraw'][0] + 1 * gy * fg['nraw'][1])
        worst = max(worst, abs(Fv - exact))
    log(f"    wmode={wmode}: F1 max|diff| = {worst}  "
        f"-> {'F1 仍 GREEN（W 不进约束行，M1 无法杀 F1——变异点错配）' if worst == 0 else 'F1 RED'}")
# M4：stencil 缩回 3×3 —— spec 预期 F1 红；实测如实记
log("  [M4 3x3 stencil]（spec 预期 F1 红、残差 ~1e-4）：")
gd33, rk33, _, _, _, _ = face_gamma('E', 0, 0, Rational(3, 20), slots=SLOTS3)
worst = Rational(0)
for (a, b) in MONS:
    Fv = sum(gd33[k] * cell_avg(k[0], k[1], a, b, Rational(3, 20)) for k in gd33)
    fg = face_geom('E', 0, 0, Rational(3, 20))
    gx, gy = mon_grad(a, b, *fg['mid'])
    exact = -(gx * fg['nraw'][0] + gy * fg['nraw'][1])
    worst = max(worst, abs(Fv - exact))
log(f"    rank(M)={rk33}, F1 max|diff| = {worst}  "
    f"-> {'F1 仍 GREEN（6 行 9 未知恒可解；op1-hunt 1e-4 障碍属 exactness+SYMMETRY 联合）' if worst == 0 else 'F1 RED'}")

# ---------------- G2 旁记：周期 N=5 精确秩（mod-p）+ float 谱 ----------------
log("\n[G2 旁记] 周期 N=5, eps=3/20（G1 已红，不计入红绿；裸欧氏 lambda 仅记账不用作稳定判据）")
N, epsN = 5, Rational(3, 20)
faces = [(k, m, n) for m in range(N) for n in range(N) for k in ('E', 'N')]
faceG = {}
for (kind, m, n) in faces:
    gd, rk, _, _, _, _ = face_gamma(kind, m, n, epsN, wrapN=N)
    faceG[(kind, m, n)] = gd
def cid(m, n): return (m % N, n % N)
cells = [cid(m, n) for m in range(N) for n in range(N)]
A = {K: {} for K in cells}
for (kind, m, n) in faces:
    fg = face_geom(kind, m, n, epsN)
    K, L = cid(*fg['own']), cid(*fg['nei'])
    for kp, v in faceG[(kind, m, n)].items():
        A[K][kp] = A[K].get(kp, Rational(0)) + v
        A[L][kp] = A[L].get(kp, Rational(0)) - v
Mx = Matrix([[A[K].get(Kp, Rational(0)) for Kp in cells] for K in cells])
def modp_rank(Mx, p):
    a = [[(int(r.numerator) % p) * pow(int(r.denominator) % p, p - 2, p) % p
          for r in row] for row in Mx.tolist()]
    n, m = len(a), len(a[0]); rank = 0
    for col in range(m):
        piv = None
        for r in range(rank, n):
            if a[r][col] % p: piv = r; break
        if piv is None: continue
        a[rank], a[piv] = a[piv], a[rank]
        inv = pow(a[rank][col], p - 2, p)
        a[rank] = [(x * inv) % p for x in a[rank]]
        for r in range(n):
            if r != rank and a[r][col] % p:
                f = a[r][col]
                a[r] = [(a[r][c] - f * a[rank][c]) % p for c in range(m)]
        rank += 1
        if rank == n: break
    return rank
p1, p2 = 1000003, 1000033
r1, r2 = modp_rank(Mx, p1), modp_rank(Mx, p2)
log(f"  精确秩（mod {p1} / mod {p2}）= {r1} / {r2}  "
    f"-> rank={r1 if r1 == r2 else 'DISAGREE'}, nullity={N*N - r1 if r1 == r2 else '?'}  "
    f"({'ker=常数' if r1 == r2 == N*N-1 else '核维数 != 1'})")
Af = np.array([[float(A[K].get(Kp, Rational(0))) for Kp in cells] for K in cells])
evs = np.linalg.eigvals(Af)
log(f"  float 谱（原 A 非对称）: max|Im eig| = {np.abs(evs.imag).max():.4e}, "
    f"min Re = {evs.real.min():.4e}, max Re = {evs.real.max():.4e}")
evsym = np.linalg.eigvalsh((Af + Af.T) / 2)
log(f"  float 谱（B=(A+A^T)/2）: min={evsym[0]:.4e}  2nd={evsym[1]:.4e}  max={evsym[-1]:.4e}  "
    f"cond={evsym[-1] / evsym[1]:.3e}（PSD？ {evsym[0] > -1e-10 * evsym[-1]}）")
log(f"  注：均匀稳定须对参考离散 H1/Gram 广义特征值下界与 h 一致——G2 细化谱研究按漏斗停跑。")
log(f"\n总耗时 {time.time() - T0:.1f}s")
