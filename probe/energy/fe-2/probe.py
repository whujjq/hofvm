#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
fe-2 数值验证探针（数值验证者）—— 5×5 反例系数的几何规则化
============================================================
数学契约（全程一致）：z=G_h u；phi=dE/dz；r=grad_u E = A ubar（A 对称时）。
P1 义务：显式构造 F_hat 并证 r = D_h^T F_hat（面局部单值、两端反号、边界面单侧项）。

候选规格：probe/energy/fe-2/spec.md
- 系数主公式（precise core）：每面 min-norm 解
      gamma_sigma = W^{-1} M^T (M W^{-1} M^T)^+ b,
  行 1-6 = P2 精确（p=1,x,y,x^2,xy,y^2；p=1 行即守恒行），
  W = diag(|K'|/dist(x_sigma,x_{K'})^2)。
  【雾区】行 7+「对称配对行」涉及相邻面系数、非纯局部，spec 自认未知；
  本探针实现 spec 的 precise core（行 1-6），并对 route-(b)（A<- (A+A^T)/2）
  做面局部可分解性秩检验，供再判。
- 面 stencil：op1-hunt probe_2d w=5 参数化 = 以 owner 胞为中心的 5×5 胞块（25 系数）。
- 符号约定（probe_2d 一致）：F_f(ubar_p) = -int_sigma grad p . n ds（n: owner->neigh），
  eps_owner=+1, eps_neigh=-1, (Au)_K = sum eps_{Kf} F_f, (A ubar_p)_K = -int_K Lap p。

声明适用域：非正交 quad（形状正则）+ 扩展（宣称）。测试矩阵严格按声明域：
非正交 quad 扰动族；Cartesian 只作控制组/变异对照（域内退化情形）。

=================================================================
【跑之前预注册的预测阶】（G3 若开跑才用；先写后跑，禁止事后改）
  L2 = 2.0   energy-H1 = 2.0   flux(per-face) = 2.0
G1 预测：F1 逐面 P2 精确 = green（约束行直接编码）；
        F2 对称 = red（非正交 quad 上 A-A^T != 0，预计 O(eps)，1D D~(h3^2-h1^2) 机制）。
=================================================================

漏斗：G1 P1 面局部分解（本文件 L1/L2）；若红 -> 最小化反例 -> 停昂贵测试（G2 谱/G3 不跑）。
变异（G4）：M3 删约束行、M5 扰动轨截断 gamma^0、M1 W->I、M4 stencil 3×3。

运行： ~/miniconda3/envs/py312/bin/python probe.py
"""
import sys, math, time
from fractions import Fraction as F
from sympy import Matrix, Rational, ZZ, QQ

T0 = time.time()
def log(*a):
    print(*a); sys.stdout.flush()

MONS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]

# ----------------------------------------------------------------------
# 有理非正交 quad 网格（unrolled Z^2，无边界假象；eps=0 为 Cartesian 控制）
#   v(m,n) = (m + eps*px(m,n), n + eps*py(m,n)),  px,py 为周期 4 有理表
#   （与 op1-hunt probe_2d 的平滑周期扰动同族：sin/cos 的有理模拟，amp=eps）
S4 = [0, 1, 0, -1]
C4 = [1, 0, -1, 0]
def px(m, n):
    return S4[m % 4] * C4[n % 4]
def py(m, n):
    return C4[m % 4] * S4[(n + 2) % 4]
def V(m, n, eps):
    return (Rational(m) + eps * px(m, n), Rational(n) + eps * py(m, n))

def cross2(a, b):
    return a[0] * b[1] - a[1] * b[0]
def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])
def add(a, b):
    return (a[0] + b[0], a[1] + b[1])
def mid(p, q):
    return ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)

def tri_area2(p0, p1, p2):
    """signed 2*area"""
    return cross2(sub(p1, p0), sub(p2, p0))

def tri_int_mon(a, b, p0, p1, p2):
    """exact int x^a y^b over triangle (3-midpoint rule, exact deg<=2), signed area"""
    ar2 = tri_area2(p0, p1, p2)          # signed 2*area
    m01, m12, m20 = mid(p0, p1), mid(p1, p2), mid(p2, p0)
    f = lambda p: (p[0] ** a) * (p[1] ** b)
    return ar2 / 2 * (f(m01) + f(m12) + f(m20)) / 3

CELL_CACHE = {}
def cell_quad(m, n, eps):
    return (V(m, n, eps), V(m + 1, n, eps), V(m + 1, n + 1, eps), V(m, n + 1, eps))

def cell_area(m, n, eps):
    v0, v1, v2, v3 = cell_quad(m, n, eps)
    return (tri_area2(v0, v1, v2) + tri_area2(v0, v2, v3)) / 2

def cell_center(m, n, eps):
    v0, v1, v2, v3 = cell_quad(m, n, eps)
    return ((v0[0] + v1[0] + v2[0] + v3[0]) / 4, (v0[1] + v1[1] + v2[1] + v3[1]) / 4)

def cell_avg(m, n, a, b, eps):
    key = (m, n, a, b, eps)
    if key in CELL_CACHE:
        return CELL_CACHE[key]
    v0, v1, v2, v3 = cell_quad(m, n, eps)
    ar = (tri_area2(v0, v1, v2) + tri_area2(v0, v2, v3)) / 2
    val = (tri_int_mon(a, b, v0, v1, v2) + tri_int_mon(a, b, v0, v2, v3)) / ar
    CELL_CACHE[key] = val
    return val

# ----------------------------------------------------------------------
# 面：east(m,n): owner=(m,n), neigh=(m+1,n)；north(m,n): owner=(m,n), neigh=(m,n+1)
# n_raw = 未归一化法向（指向 neigh）：int_sigma grad p . n ds = grad p(mid) . n_raw
FACE_CACHE = {}
def face_geom(kind, m, n, eps):
    if kind == 'E':
        p0, p1 = V(m + 1, n, eps), V(m + 1, n + 1, eps)
        own, nei = (m, n), (m + 1, n)
    else:
        p0, p1 = V(m, n + 1, eps), V(m + 1, n + 1, eps)
        own, nei = (m, n), (m, n + 1)
    t = sub(p1, p0)
    nraw = (t[1], -t[0])
    d = sub(cell_center(*nei, eps), cell_center(*own, eps))
    if nraw[0] * d[0] + nraw[1] * d[1] < 0:
        nraw = (-nraw[0], -nraw[1])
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
    """min-norm 解 gamma = W^{-1} M^T (M W^{-1} M^T)^+ b（精确有理）。
    lam: 常数对角 Lambda=(l1,l2)。wmode: 'spec' W=|K'|/dist^2；'I' = M1 变异。
    drop_row: 删约束行下标（M3 变异）。wrapN: 周期 id（L3 用），否则 unrolled。
    返回 (gamma dict, rankM, cond_info)。"""
    key = (kind, m, n, eps, lam, wmode, tuple(slots), drop_row, wrapN)
    if key in FACE_CACHE:
        return FACE_CACHE[key]
    fg = face_geom(kind, m, n, eps)
    nm = len(MONS)
    rows, rhs = [], []
    for j, (a, b) in enumerate(MONS):
        r = []
        for (di, dj) in slots:
            r.append(cell_avg(m + di, n + dj, a, b, eps))
        gx, gy = mon_grad(a, b, *fg['mid'])
        exact = -(lam[0] * gx * fg['nraw'][0] + lam[1] * gy * fg['nraw'][1])
        rows.append(r); rhs.append(exact)
    if drop_row is not None:
        rows = [r for j, r in enumerate(rows) if j != drop_row]
        rhs = [v for j, v in enumerate(rhs) if j != drop_row]
    Mm = Matrix(rows)                      # (6 or 5) x 25
    rankM = Mm.rank()
    b = Matrix(rhs)
    w = []
    for (di, dj) in slots:
        cm, cn = m + di, n + dj
        if wmode == 'spec':
            ar = cell_area(cm, cn, eps)
            cc = cell_center(cm, cn, eps)
            d2 = (cc[0] - fg['mid'][0]) ** 2 + (cc[1] - fg['mid'][1]) ** 2
            w.append(ar / d2)
        else:
            w.append(Rational(1))
    Dw = Matrix.diag(*[1 / wi for wi in w])
    S = Mm * Dw * Mm.T                    # (6x6)
    try:
        gamma = Dw * Mm.T * S.LUsolve(b)
    except Exception:
        gamma = Dw * Mm.T * S.pinv() * b
    # 精确回代核验
    resid = Mm * gamma - b
    assert all(v == 0 for v in resid), f"min-norm 回代失败 {resid}"
    gd = {}
    for si, (di, dj) in enumerate(slots):
        cm, cn = m + di, n + dj
        if wrapN:
            cm, cn = cm % wrapN, cn % wrapN
        gd[(cm, cn)] = gd.get((cm, cn), Rational(0)) + gamma[si]
    FACE_CACHE[key] = (gd, rankM, w)
    return FACE_CACHE[key]

def A_row(m, n, eps, **kw):
    """(A ubar) 的系数行：sum_sigma eps_{K sigma} gamma_sigma，返回 dict"""
    row = {}
    for kind, mm, nn, sgn in (('E', m, n, +1), ('N', m, n, +1),
                              ('E', m - 1, n, -1), ('N', m, n - 1, -1)):
        gd, _, _ = face_gamma(kind, mm, nn, eps, **kw)
        for k, v in gd.items():
            row[k] = row.get(k, Rational(0)) + sgn * v
    return {k: v for k, v in row.items() if v != 0}

def A_entry(row, kp):
    return row.get(kp, Rational(0))

# ----------------------------------------------------------------------
log("=" * 76)
log("fe-2 数值验证 probe（精确有理算术，sympy）")
log("预注册预测阶（先写后跑）：L2=2.0  energy-H1=2.0  flux=2.0")
log("G1 预测：F1=green（约束行编码）；F2=red（非正交 quad，A-A^T≠0，预计 O(eps)）")
log("=" * 76)

# harness 自检：cell_avg 精确性
e0 = Rational(0)
assert cell_avg(0, 0, 2, 0, e0) == Rational(1, 3), cell_avg(0, 0, 2, 0, e0)
assert cell_avg(0, 0, 1, 1, e0) == Rational(1, 4)
assert cell_area(0, 0, e0) == 1
log("[self-test] Cartesian 单胞矩精确：avg x^2=1/3, avg xy=1/4, area=1  OK")

# ======================================================================
# L0 控制组：eps=0 Cartesian，Lambda=I
# ======================================================================
log("\n" + "=" * 76)
log("L0  控制组 eps=0 (Cartesian), Lambda=I")
log("=" * 76)
gd0, rankM0, w0 = face_gamma('E', 0, 0, e0)
log(f"  rank(M) = {rankM0} (期望 6)  {'OK' if rankM0 == 6 else 'RED: Gamma 无定义'}")
# F1 逐面 P2 精确（系数级回代已在 face_gamma 内 assert；这里再显式核验通量级）
for j, (a, b) in enumerate(MONS):
    ub = {k: cell_avg(k[0], k[1], a, b, e0) for k in gd0}
    Fv = sum(gd0[k] * ub[k] for k in gd0)
    fg = face_geom('E', 0, 0, e0)
    gx, gy = mon_grad(a, b, *fg['mid'])
    exact = -(gx * fg['nraw'][0] + gy * fg['nraw'][1])
    log(f"  F1 p={('x^%d y^%d' % (a, b)):9s}: F={Fv}  exact={exact}  diff={Fv - exact}")
nz0 = sum(1 for v in gd0.values() if v != 0)
log(f"  [claim check] eps=0 min-norm gamma 非零元个数 = {nz0}  "
    f"(spec 称 track-2 gamma^0 = 经典两点通量、非零元 2 个)")
# 对称性（控制组）
pairs = [((0, 0), (1, 0)), ((0, 0), (0, 1)), ((0, 0), (1, 1)), ((0, 0), (0, 2)),
         ((0, 0), (2, 0)), ((1, 0), (1, 1)), ((0, 1), (1, 1))]
rows0 = {}
for K in set([p for pr in pairs for p in pr]):
    rows0[K] = A_row(*K, e0)
maxasym0 = Rational(0); ex0 = None
for (K, Kp) in pairs:
    d = A_entry(rows0[K], Kp) - A_entry(rows0[Kp], K)
    if abs(d) > abs(maxasym0):
        maxasym0, ex0 = d, (K, Kp)
log(f"  [F2 control] max|A-A^T| = {maxasym0}  例 {ex0}  "
    f"-> {'GREEN' if maxasym0 == 0 else 'RED(控制组即非对称!)'}")
# residual 级 Stokes 核验（控制组，中心胞）
for (a, b) in MONS:
    K = (0, 0)
    r = sum(A_entry(rows0[K], kp) * cell_avg(kp[0], kp[1], a, b, e0) for kp in rows0[K])
    exact = -cell_area(0, 0, e0) * mon_lap(a, b)
    assert r == exact, (a, b, r, exact)
log("  [residual Stokes 控制组] (A ubar_p)_K = -int_K Lap p 全 6 单项式精确 0  OK")

# ======================================================================
# L1 决定腿：eps ∈ {1/20,1/10,3/20} 非正交有理 quad，Lambda=I
#   F2 对称 + P1 r = D_h^T F_hat（候选自身通量规则）
# ======================================================================
log("\n" + "=" * 76)
log("L1  非正交有理 quad，Lambda=I：F2 对称 + P1 分解（候选通量规则）")
log("=" * 76)
EPS_SET = [Rational(1, 20), Rational(1, 10), Rational(3, 20)]
red_examples = {}
for eps in EPS_SET:
    # 凸性体检
    minar = min(cell_area(m, n, eps) for m in range(-3, 5) for n in range(-3, 5))
    log(f"\n-- eps = {eps}")
    log(f"   网格体检: min cell area = {minar} ({float(minar):.4f})  "
        f"{'凸/形状正则 OK' if minar > 0 else 'RED: 退化'}")
    gdE, rankME, _ = face_gamma('E', 0, 0, eps)
    log(f"   rank(M) = {rankME}  {'OK' if rankME == 6 else 'RED'}")
    # F1
    worst = Rational(0)
    for (a, b) in MONS:
        Fv = sum(gdE[k] * cell_avg(k[0], k[1], a, b, eps) for k in gdE)
        fg = face_geom('E', 0, 0, eps)
        gx, gy = mon_grad(a, b, *fg['mid'])
        exact = -(gx * fg['nraw'][0] + gy * fg['nraw'][1])
        worst = max(worst, abs(Fv - exact))
    log(f"   [F1] 逐面 P2 精确 max|diff| = {worst}  -> {'GREEN' if worst == 0 else 'RED'}")
    # 对称性：rows for K in 3x3 中心窗，K' 在 reach 内
    win = [(i, j) for i in range(0, 3) for j in range(0, 3)]
    reach = [(i, j) for i in range(-2, 5) for j in range(-2, 5)]
    rows = {}
    for K in win + reach:
        if K not in rows:
            rows[K] = A_row(*K, eps)
    maxasym = Rational(0); ex = None; allpairs = []
    for K in win:
        for Kp in reach:
            if K == Kp:
                continue
            d = A_entry(rows[K], Kp) - A_entry(rows[Kp], K)
            if d != 0:
                allpairs.append((K, Kp, d))
            if abs(d) > abs(maxasym):
                maxasym, ex = d, (K, Kp)
    log(f"   [F2] max|A-A^T| = {maxasym}")
    log(f"        例 pair {ex}: A(K,K')-A(K',K) = {maxasym}  = {float(maxasym):.6e}")
    log(f"        非对称对数 = {len(allpairs)} / {len(win) * len(reach)}")
    if allpairs:
        smp = sorted(allpairs, key=lambda t: (abs(t[0][0] - t[1][0]) + abs(t[0][1] - t[1][1]),
                                              -abs(t[2])))[:6]
        for (K, Kp, d) in smp:
            log(f"        ({K},{Kp}) : {d}  ({float(d):.6e})")
    red_examples[eps] = (maxasym, ex, len(allpairs))
    # P1 字面：r = grad E = (A+A^T)/2 ubar vs D_h^T F_hat_rule = A ubar
    #   差 = (A^T-A)/2 ubar != 0  <=> A 非对称。给出具体系数差（basis 级）。
    K = ex[0] if ex else (0, 0)
    diff_row = {}
    for Kp in reach:
        d = (A_entry(rows[Kp], K) - A_entry(rows[K], Kp)) / 2
        if d != 0:
            diff_row[Kp] = d
    log(f"   [P1 literal] r - D_h^T F_hat_rule 的 ubar 系数（行 {K}）非零元数 = {len(diff_row)}")
    if diff_row:
        items = sorted(diff_row.items(), key=lambda t: -abs(t[1]))[:3]
        for kp, d in items:
            log(f"        ubar_{kp}: {d}  ({float(d):.6e})")
    log(f"   -> {'RED: r != D_h^T F_hat（候选通量规则非 E 的梯度分解）' if maxasym != 0 else 'GREEN'}")

# ======================================================================
# L2 最小化反例：最小足迹 + eps 阶数
# ======================================================================
log("\n" + "=" * 76)
log("L2  最小化反例")
log("=" * 76)
eps = Rational(1, 10)
K0, K1 = (0, 0), (1, 0)
r0 = A_row(*K0, eps); r1 = A_row(*K1, eps)
d01 = A_entry(r0, K1) - A_entry(r1, K0)
log(f"  最小对：K={K0}, K'={K1}（共享面 E(0,0)）, eps={eps}")
log(f"  A(K,K')-A(K',K) = {d01}  = {float(d01):.6e}  -> {'RED' if d01 != 0 else 'GREEN'}")
# 足迹：该差值涉及哪些面
log("  足迹（两胞的 7 个邻面，各面 5x5 stencil = 25 胞 -> patch 7x7 胞）:")
for kind, mm, nn in (('E', 0, 0), ('N', 0, 0), ('E', -1, 0), ('N', 0, -1),
                     ('E', 1, 0), ('N', 1, 0), ('E', 1, -1)):
    gd, _, _ = face_gamma(kind, mm, nn, eps)
    log(f"    face {kind}({mm},{nn}) owner={face_geom(kind, mm, nn, eps)['own']} "
        f"neigh={face_geom(kind, mm, nn, eps)['nei']}  系数非零元 {sum(1 for v in gd.values() if v != 0)}/25")
# eps 阶数（精确值 + 比值）
log("  eps 阶数（同一最小对，精确有理值）:")
vals = []
for epsx in [Rational(1, 80), Rational(1, 40), Rational(1, 20), Rational(1, 10),
             Rational(3, 20), Rational(1, 5)]:
    ra = A_row(0, 0, epsx); rb = A_row(1, 0, epsx)
    dx = A_entry(ra, (1, 0)) - A_entry(rb, (0, 0))
    vals.append((epsx, dx))
    log(f"    eps={str(epsx):6s}  D={dx}  ({float(dx):.8e})  D/eps={float(dx / epsx):.8e}  "
        f"D/eps^2={float(dx / epsx**2):.6e}")
# float log-log slope（阶数估计，辅助判定级）
import math as _m
xs = [_m.log(float(e)) for e, _ in vals[1:5]]
ys = [_m.log(abs(float(d))) for _, d in vals[1:5]]
n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
slope = sum((xs[i] - mx) * (ys[i] - my) for i in range(n)) / sum((x - mx) ** 2 for x in xs)
log(f"  log-log slope(D, eps) over eps=1/40..1/10 = {slope:.4f}  -> D ~ eps^{slope:.2f}")

# ======================================================================
# L3 route-(b) 救援检验：B=(A+A^T)/2 的面局部可分解性（支撑约束，周期 N=5，eps=3/20）
#   B = D_h G 逐列解耦：对每个 K'，未知 {g_sigma(K') : K' in S_sigma}，
#   方程 B[K,K'] = sum_{sigma in dK} eps_{K sigma} g_sigma(K')。秩检验精确。
# ======================================================================
log("\n" + "=" * 76)
log("L3  route-(b)：B=(A+A^T)/2 面局部分解可行性（周期 N=5，eps=3/20，Lambda=I）")
log("=" * 76)
N = 5
epsN = Rational(3, 20)
# 算子装配（wrapped id，unrolled 像取均值 —— 同 probe_2d 口径）
nF = 2 * N * N
faces = []
for m in range(N):
    for n in range(N):
        faces.append(('E', m, n))
        faces.append(('N', m, n))
faceG = {}
for (kind, m, n) in faces:
    gd, rk, _ = face_gamma(kind, m, n, epsN, wrapN=N)
    assert rk == 6
    faceG[(kind, m, n)] = gd
def cid(m, n):
    return (m % N, n % N)
cells = [cid(m, n) for m in range(N) for n in range(N)]
A = {K: {} for K in cells}
for (kind, m, n) in faces:
    fg = face_geom(kind, m, n, epsN)
    K, L = cid(*fg['own']), cid(*fg['nei'])
    gd = faceG[(kind, m, n)]
    for kp, v in gd.items():
        A[K][kp] = A[K].get(kp, Rational(0)) + v
        A[L][kp] = A[L].get(kp, Rational(0)) - v
# 守恒行核验 A*1 = 0
for K in cells:
    s = sum(A[K].values())
    assert s == 0, (K, s)
log("  [守恒行] A·1 = 0（精确）OK  => B 的每列和为 0")
maxasymN = Rational(0)
B = {K: {} for K in cells}
for K in cells:
    for Kp in cells:
        d = A[K].get(Kp, Rational(0)) - A[Kp].get(K, Rational(0))
        if abs(d) > abs(maxasymN):
            maxasymN, exN = d, (K, Kp)
        B[K][Kp] = (A[K].get(Kp, Rational(0)) + A[Kp].get(K, Rational(0))) / 2
log(f"  [F2 periodic] max|A-A^T| = {maxasymN}  ({float(maxasymN):.6e})  例 {exN}")
# 逐 K' 秩检验（支撑约束）
feas_all = True
detail = []
for Kp in cells:
    sigs = [(kind, m, n) for (kind, m, n) in faces if Kp in faceG[(kind, m, n)]]
    cols = {sg: i for i, sg in enumerate(sigs)}
    eqs = []
    for K in cells:
        row = [Rational(0)] * len(sigs)
        for (kind, m, n) in sigs:
            fg = face_geom(kind, m, n, epsN)
            sgn = 0
            if cid(*fg['own']) == K:
                sgn += 1
            if cid(*fg['nei']) == K:
                sgn -= 1
            if sgn:
                row[cols[(kind, m, n)]] += sgn
        eqs.append(row)
    Mx = Matrix(eqs)
    bv = Matrix([B[K].get(Kp, Rational(0)) for K in cells])
    ra = Mx.rank()
    ra2 = Mx.row_join(bv).rank()
    ok = (ra == ra2)
    feas_all = feas_all and ok
    detail.append((Kp, len(sigs), ra, ra2, ok))
log(f"  逐 K' 支撑约束可行性（未知=含 K' 的面，方程=25 胞）:")
for (Kp, ns, ra, ra2, ok) in detail:
    log(f"    K'={Kp}: 未知 {ns}, rank={ra}, rank_aug={ra2} -> {'FEASIBLE' if ok else 'INFEASIBLE'}")
log(f"  [route-(b)] B 面局部分解（含 stencil 支撑约束）: "
    f"{'全部 FEASIBLE' if feas_all else '存在 INFEASIBLE 列 -> route-(b) 也断'}")

# G2 旁记（最小 patch 精确秩/核维数；G1 已红则不计入红绿）
log("\n  [G2 旁记] 周期 N=5 精确秩/核维数（ker A ?= 常数）:")
MM = Matrix([[A[K].get(Kp, Rational(0)) for Kp in cells] for K in cells])
rkA = MM.rank()
log(f"    rank(A) = {rkA} / {N*N}  nullity = {N*N - rkA}  "
    f"({'ker=常数 OK' if N*N - rkA == 1 else '核维数异常'})")
import numpy as np
Af = np.array([[float(A[K].get(Kp, Rational(0))) for Kp in cells] for K in cells])
ev = np.linalg.eigvalsh((Af + Af.T) / 2)
log(f"    float 谱（对称化后）: min={ev[0]:.4e}  2nd={ev[1]:.4e}  max={ev[-1]:.4e}  "
    f"{'PSD' if ev[0] > -1e-10 * max(abs(ev[-1]), 1) else '非 PSD'}")
log(f"    float 谱（原 A，非对称）: eig 虚部最大 |Im| = "
    f"{np.abs(np.linalg.eigvals(Af).imag).max():.4e}")

# ======================================================================
# L4 变异（G4：每条断言先见红）
# ======================================================================
log("\n" + "=" * 76)
log("L4  变异测试")
log("=" * 76)
epsM = Rational(1, 10)
# M3: 删约束行 x^2（下标 3）
gd3, _, _ = face_gamma('E', 0, 0, epsM, drop_row=3)
for (a, b) in MONS:
    Fv = sum(gd3[k] * cell_avg(k[0], k[1], a, b, epsM) for k in gd3)
    fg = face_geom('E', 0, 0, epsM)
    gx, gy = mon_grad(a, b, *fg['mid'])
    exact = -(gx * fg['nraw'][0] + gy * fg['nraw'][1])
    if Fv != exact:
        log(f"  [M3 删 x^2 行] p=x^{a}y^{b}: diff = {Fv - exact}  ({float(Fv - exact):.6e}) -> 断言见红 OK")
# M5: 扰动轨截断 gamma(eps)->gamma(0)（min-norm eps=0 系数用于 eps>0 网格）
log("  [M5 截断 gamma^0] 用 eps=0 的 min-norm 系数于 eps>0 网格，F1 残差:")
for epsx in [Rational(1, 20), Rational(1, 10), Rational(3, 20)]:
    gd00, _, _ = face_gamma('E', 0, 0, Rational(0))
    worst = Rational(0)
    for (a, b) in MONS:
        Fv = sum(gd00[k] * cell_avg(k[0], k[1], a, b, epsx) for k in gd00)
        fg = face_geom('E', 0, 0, epsx)
        gx, gy = mon_grad(a, b, *fg['mid'])
        exact = -(gx * fg['nraw'][0] + gy * fg['nraw'][1])
        worst = max(worst, abs(Fv - exact))
    log(f"    eps={str(epsx):6s}  max|F1 diff| = {worst}  ({float(worst):.6e})  "
        f"diff/eps = {float(worst / epsx):.6e}")
# M1: W->I，各向异性 Lambda=diag(2,1)，eps=3/20 —— 按 spec 预期 F1 红；
#   但 F1 由约束行编码、与 W 无关：实测（如实记账）
lamA = (2, 1)
for wmode in ('spec', 'I'):
    gd, _, _ = face_gamma('E', 0, 0, Rational(3, 20), lam=lamA, wmode=wmode)
    worst = Rational(0)
    for (a, b) in MONS:
        Fv = sum(gd[k] * cell_avg(k[0], k[1], a, b, Rational(3, 20)) for k in gd)
        fg = face_geom('E', 0, 0, Rational(3, 20))
        gx, gy = mon_grad(a, b, *fg['mid'])
        exact = -(2 * gx * fg['nraw'][0] + 1 * gy * fg['nraw'][1])
        worst = max(worst, abs(Fv - exact))
    log(f"  [M1 W->{wmode}] Lambda=diag(2,1), eps=3/20: F1 max|diff| = {worst}  "
        f"-> {'F1 仍 GREEN（变异不杀 F1：W 不进约束）' if worst == 0 else 'F1 RED'}")
# M4: stencil 缩回 3×3 —— spec 预期 F1 红；实测 6 行 9 未知的一致性
gd33, rk33, _ = face_gamma('E', 0, 0, Rational(3, 20), slots=SLOTS3)
worst = Rational(0)
for (a, b) in MONS:
    Fv = sum(gd33[k] * cell_avg(k[0], k[1], a, b, Rational(3, 20)) for k in gd33)
    fg = face_geom('E', 0, 0, Rational(3, 20))
    gx, gy = mon_grad(a, b, *fg['mid'])
    exact = -(gx * fg['nraw'][0] + gy * fg['nraw'][1])
    worst = max(worst, abs(Fv - exact))
log(f"  [M4 3x3 stencil] rank(M)={rk33}, F1 max|diff| = {worst}  "
    f"-> {'F1 仍 GREEN（6 行 9 未知可解；op1-hunt 1e-4 障碍是 exactness+SYMMETRY 联合）' if worst == 0 else 'F1 RED'}")
# 3x3 下的对称性（辅助信息）
rows3 = {}
for K in [(0, 0), (1, 0)]:
    r = {}
    for kind, mm, nn, sgn in (('E', K[0], K[1], +1), ('N', K[0], K[1], +1),
                              ('E', K[0] - 1, K[1], -1), ('N', K[0], K[1] - 1, -1)):
        gd, _, _ = face_gamma(kind, mm, nn, Rational(3, 20), slots=SLOTS3)
        for k, v in gd.items():
            r[k] = r.get(k, Rational(0)) + sgn * v
    rows3[K] = r
d33 = rows3[(0, 0)].get((1, 0), Rational(0)) - rows3[(1, 0)].get((0, 0), Rational(0))
log(f"       [M4 辅助] 3x3 下最小对 A-A^T = {d33} ({float(d33):.6e})")

log("\n" + "=" * 76)
log(f"总耗时 {time.time() - T0:.1f}s")
log("=" * 76)
