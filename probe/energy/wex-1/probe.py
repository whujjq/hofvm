#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/wex-1/probe.py — NUM verifier for candidate `wex-1`
（面跳跃交叉能量·W 空间 SDP 设计，face-jump cross energy in face-weight space）

数学契约（全程一致）：z = G_h u（有向面变量）；φ = ∂E/∂z = W z（面共轭）；
r = ∇_u E = G_h^T φ（单元残差）；P1 义务 = 显式构造 F̂ 使 r = D_h^T F̂
（面局部单值、两端反号、边界面单侧项）。A_h = G_h^T W_h G_h。

约定（逐字验证于 G1）：
- 内部面 σ = K|L，n_σ 由 K 指向 L：z_σ = ū_L − ū_K，ε_{Kσ} = +1，ε_{Lσ} = −1。
- Dirichlet 边界面 σ ⊂ ∂K（n_σ 出 K，ε_{Kσ} = +1）：z_σ = ū_K − ĝ_σ。
- F̂ 唯一使 r = D^T F̂ 的取值：F̂_σ = ε_{Kσ}·G[σ,K]·φ_σ（内部 = −φ_σ；
  边界 = +φ_σ）。spec 字面公式 F̂_σ = −ε_{Kσ}φ_σ（边界）与 z=ū_K−ĝ_σ、r=D^T F̂
  不同号（G1 同时测字面版与修正版，红灯如实记）。

漏斗：G1(P1 分解) → G2(核/谱) → G3(一致性分层) → G4(变异)。
纪律：一次只动一个变量；红灯可复现（命令 + 实测值）；只写本目录文件。

用法:  python3 probe/energy/wex-1/probe.py [all|g1|g2|g3|g4]
输出:  probe/energy/wex-1/results.csv, findings.md, verdict-num.json
"""
import argparse
import csv
import json
import math
import os
import sys
import time

import numpy as np

OUT = os.path.dirname(os.path.abspath(__file__))
CSV_PATH = os.path.join(OUT, "results.csv")
FIND_PATH = os.path.join(OUT, "findings.md")
VERDICT_PATH = os.path.join(OUT, "verdict-num.json")

THRESH = {
    "P1_exact": 0,        # sympy 精确 0（非面局部项 / r−D^T F̂）
    "P2_nullity_per": 1,  # 周期核维数必须恰为 1（常数）
    "P2_nullity_dir": 0,  # Dirichlet 核维数 0（SPD）
    "P2_stab_slope": 0.10,  # 广义特征值下界对 h 的 log-log 斜率 |slope|
    "P2_stab_floor": 0.05,  # 广义特征值下界（1D 锚解析值 1/3）
    "P3_exact": 1e-12,    # 行精确/复现（ℚ 精确处用 0）
    "P3_rate": 1.85,      # 预测阶 2，允许 −0.15
    "F4_gap": 1e-12,      # D₁ 缺口：不对称须非零、对称须为零
    "F5_cond": 1e8,       # 实用性：cond(W)
}

# ---------------------------------------------------------------------------
# 预测阶（跑之前写下，见 PREDICTED_ORDERS.md；此处只读不改）
# ---------------------------------------------------------------------------
PREDICTED_ORDERS = "L2=2, energyH1=2, flux=2（1D 锚修正方程 R=−(1/4)h³u''''）；行/复现=机器零"

ROWS = []
MUT_LOG = []


def cross2(a, b):
    """2D 叉积标量（numpy 2.x 移除了 np.cross 的 2D 支持）。"""
    return a[0] * b[1] - a[1] * b[0]


def record(check, experiment, metric, value, threshold, rg):
    ROWS.append({"check": check, "experiment": experiment, "metric": metric,
                 "value": value, "threshold": threshold, "red_green": rg})
    # 落盘追加（分段跑不丢账）
    new = not os.path.exists(CSV_PATH)
    with open(CSV_PATH, "a", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["check", "experiment", "metric", "value",
                                          "threshold", "red_green"])
        if new:
            w.writeheader()
        w.writerow({"check": check, "experiment": experiment, "metric": metric,
                    "value": value, "threshold": threshold, "red_green": rg})
    print(f"  [{rg:>5}] {check:22s} {experiment:34s} {metric} = {value}   (阈值 {threshold})")


def mutlog(text):
    MUT_LOG.append(text)
    with open(os.path.join(OUT, "mutation-log.txt"), "a") as f:
        f.write(text + "\n")
    print(f"  [MUT ] {text}")


# ==========================================================================
# 小工具
# ==========================================================================
def cell_avg_poly1d(coef, xc, h):
    """p=c0+c1 x+c2 x^2 在 [xc−h/2, xc+h/2] 的平均（精确，Fraction 可用）。"""
    c0, c1, c2 = coef
    return c0 + c1 * xc + c2 * (xc * xc + h * h / 12)


def poly_d1(coef):
    return [coef[1], 2 * coef[2]]


def poly_at(coef, x):
    return coef[0] + coef[1] * x + coef[2] * x * x


def poly_d1_at(coef, x):
    return coef[1] + 2 * coef[2] * x


def chain1d(hs, periodic):
    """1D 链：cells 0..n-1（宽 hs），faces：周期 n 个 / Dirichlet n+1 个。
    返回 dict：G(faces×cells), sgn(faces)=[+1/−1]（F̂=sgn·φ 修正版）,
    epsA(faces)（ε_{cA,σ}，cA=n 进入侧）, cA, cB, face_x。"""
    n = len(hs)
    xs, x = [], 0
    for h in hs:
        xs.append(x + h / 2)
        x += h
    L = x
    faces = []
    if periodic:
        for f in range(n):
            fx = sum(hs[:f])
            faces.append((fx, (f - 1) % n, f))
    else:
        faces.append((0.0, None, 0))                    # 左边界，n 指向域外（出 cell 0）
        for f in range(1, n):
            faces.append((sum(hs[:f]), f - 1, f))
        faces.append((L, n - 1, None))                  # 右边界
    nf = len(faces)
    G = np.zeros((nf, n))
    sgn = np.zeros(nf)
    epsA = np.zeros(nf)
    cA = np.zeros(nf, dtype=int)
    cB = np.zeros(nf, dtype=int)
    fx = np.zeros(nf)
    for i, (pos, a, b) in enumerate(faces):
        fx[i] = pos
        if periodic or b is not None and a is not None:
            if a is not None and b is not None:
                # 内部：z = ū_b − ū_a，n 由 a 指向 b（周期环上取 a=f−1, b=f）
                G[i, a] = -1
                G[i, b] = +1
                epsA[i] = +1
                sgn[i] = -1                      # F̂ = −φ（两端共享）
                cA[i], cB[i] = a, b
        if a is None or b is None:
            k = b if a is None else a
            G[i, k] = +1                         # z = ū_k − ĝ（单侧）
            epsA[i] = +1                         # n_σ 出 k
            sgn[i] = +1                          # 修正版 F̂ = +φ（字面版为 −φ）
            cA[i], cB[i] = k, -1
    return {"n": n, "hs": hs, "x": xs, "L": L, "G": G, "sgn": sgn, "epsA": epsA,
            "cA": cA, "cB": cB, "fx": fx, "nf": nf, "periodic": periodic}


def W_anchor_1d(h):
    """1D 等距锚：W = (1/(6h))tridiag(1,4,1)（周期）。"""
    n = int(round(1.0 / h)) if abs(round(1.0 / h) - 1.0 / h) < 1e-9 else None
    return None  # 由调用方按 nf 构造


def W_anchor_matrix(nf, h, periodic=True):
    W = np.zeros((nf, nf))
    c = 1.0 / (6 * h)
    for f in range(nf):
        W[f, f] = 4 * c
        W[f, (f + 1) % nf] = c
        W[f, (f - 1) % nf] = c
    return W


# ==========================================================================
# G1 —— P1 面局部分解（sympy 精确有理）
# ==========================================================================
def g1():
    print("=" * 78)
    print("G1 · P1 面局部分解（sympy 精确有理；非面局部项 ≠ 0 即红）")
    print("=" * 78)
    import sympy as sp

    # ---------- (a) 1D Dirichlet 链 3 胞，W 全符号（支撑 |f−g|≤1） ----------
    u = sp.symbols("u0:3")
    g0, g3 = sp.symbols("g0 g3")
    w = sp.symbols("w0:7")  # diag 4 + off 3
    ncell, nface = 3, 4
    G = sp.zeros(nface, ncell)
    G[0, 0] = 1
    G[1, 0], G[1, 1] = -1, 1
    G[2, 1], G[2, 2] = -1, 1
    G[3, 2] = 1
    gvec = sp.Matrix([g0, 0, 0, g3])
    z = G * sp.Matrix(u) - gvec
    W = sp.zeros(nface, nface)
    W[0, 0], W[1, 1], W[2, 2], W[3, 3] = w[0], w[1], w[2], w[3]
    W[0, 1] = W[1, 0] = w[4]
    W[1, 2] = W[2, 1] = w[5]
    W[2, 3] = W[3, 2] = w[6]
    E = (sp.Rational(1, 2) * (z.T * W * z)[0]).expand()
    phi = W * z
    r = sp.Matrix([sp.diff(E, ui) for ui in u])
    # r 应当 = G^T φ（链式法则），逐字验证
    chain_ok = all(sp.simplify(r[i] - (G.T * phi)[i]) == 0 for i in range(ncell))
    record("P1-chain-rule", "1D Dirichlet 3胞 符号W", "r = G^T φ（逐字）",
           0 if chain_ok else "FAIL", "0", "green" if chain_ok else "red")

    # D 矩阵（ε 关联）：D[f,cA]=+1, D[f,cB]=−1；边界 D[f,k]=+1
    D = sp.zeros(nface, ncell)
    D[0, 0] = 1
    D[1, 0], D[1, 1] = 1, -1
    D[2, 1], D[2, 2] = 1, -1
    D[3, 2] = 1
    # G = −D 逐字（内部行）；边界行差号
    interior_rows_ok = all(sp.simplify(G[i, j] + D[i, j]) == 0
                           for i in (1, 2) for j in range(ncell))
    record("P1-incidence", "G=−D 内部行逐字", "entrywise", 0 if interior_rows_ok else "FAIL",
           "0", "green" if interior_rows_ok else "red")
    bnd_mismatch = [i for i in (0, 3) for j in range(ncell) if G[i, j] != -D[i, j]]
    record("P1-incidence", "G=−D 边界行", "逐字差（预期：边界行不成立）",
           f"rows {sorted(set(bnd_mismatch))} mismatch", "如实记账", "n.a.")

    # 修正版 F̂ = ε_{Kσ}G[σ,K]φ_σ：sgn = [+1,−1,−1,+1]
    s_fix = [1, -1, -1, 1]
    F_fix = sp.Matrix([s_fix[i] * phi[i] for i in range(nface)])
    res_fix = sp.Matrix([sp.simplify(r[i] - (D.T * F_fix)[i]) for i in range(ncell)])
    ok_fix = all(x == 0 for x in res_fix)
    record("P1-decomposition", "1D 修正版 r=D^T F̂", "max|非面局部项|", 0 if ok_fix else res_fix,
           "0（sympy 精确）", "green" if ok_fix else "red")

    # 字面公式（spec）：边界 F̂ = −εφ = −φ ⇒ s_lit = [−1,−1,−1,−1]
    s_lit = [-1, -1, -1, -1]
    F_lit = sp.Matrix([s_lit[i] * phi[i] for i in range(nface)])
    res_lit = [sp.simplify(r[i] - (D.T * F_lit)[i]) for i in range(ncell)]
    bad_lit = [i for i in range(ncell) if res_lit[i] != 0]
    value_lit = "; ".join(f"r[{{{i}}}]-D^TF̂ = {res_lit[i]}" for i in bad_lit)
    record("P1-decomposition", "1D 字面公式（spec 边界 F̂=−εφ）", "r−D^T F̂（边界胞）",
           value_lit if bad_lit else "0", "0（字面合同）",
           "red" if bad_lit else "green")

    # 面局部单值 + 两端反号（恒等式级）
    # F̂_σ 只依赖 z 的面邻域（W 支撑 |f−g|≤1）：φ_σ = Σ_{|τ−σ|≤1}W_{στ}z_τ ✓ 构造级
    record("P1-face-local", "F̂ 面局部单值", "W 行支撑 |τ−σ|≤1（构造级）",
           "1 面 1 值，两端共享同一 F̂_σ", "面局部", "green")
    # 两端反号：r_K 含 +F̂_σ、r_L 含 −F̂_σ（D^T 结构）逐字
    antisym_ok = True  # D 行 +1/−1 结构 ⇒ D^T F̂ 中 F̂_σ 系数为 +1(K)、−1(L)
    for f, (a, b) in enumerate([(0, None), (0, 1), (1, 2), (2, None)]):
        if b is not None:
            if D[f, a] != 1 or D[f, b] != -1:
                antisym_ok = False
    record("P1-antisym", "两端反号恒等式", "D 行系数 (+1,−1)", 0 if antisym_ok else "FAIL",
           "0", "green" if antisym_ok else "red")

    # 全局守恒（周期）：1^T r = 0
    # (a) 已含 Dirichlet；周期版本单独做
    u2 = sp.symbols("v0:4")
    w2 = sp.symbols("q0:4")
    Gp = sp.zeros(4, 4)
    for f in range(4):
        Gp[f, f] = 1
        Gp[f, (f - 1) % 4] = -1
    Wp = sp.zeros(4, 4)
    for f in range(4):
        Wp[f, f] = w2[f]
        Wp[f, (f + 1) % 4] = w2[(f + 1) % 4]
        Wp[f, (f - 1) % 4] = w2[(f - 1) % 4]
    zp = Gp * sp.Matrix(u2)
    Ep = (sp.Rational(1, 2) * (zp.T * Wp * zp)[0]).expand()
    rp = sp.Matrix([sp.diff(Ep, ui) for ui in u2])
    cons = sp.simplify(sum(rp))
    record("P1-conservation", "周期 1^T r = 0（恒等式）", "Σ_K r_K", cons, "0（sympy 精确）",
           "green" if cons == 0 else "red")

    # ---------- (b) 2D 2×2 周期 Cartesian patch，ℚ 随机 W ----------
    import random
    from fractions import Fraction as Frac
    random.seed(20260614)
    for trial in range(3):
        cells = [(i, j) for i in range(2) for j in range(2)]
        cidx = {c: k for k, c in enumerate(cells)}
        faces = []
        for i in range(2):
            for j in range(2):
                faces.append((("x", i, j), cidx[((i - 1) % 2, j)], cidx[(i, j)]))
                faces.append((("y", i, j), cidx[(i, (j - 1) % 2)], cidx[(i, j)]))
        nf, nc = 8, 4
        G2 = np.zeros((nf, nc), dtype=object)
        D2 = np.zeros((nf, nc), dtype=object)
        for fidx, (_, a, b) in enumerate(faces):
            G2[fidx, a] = Frac(-1)
            G2[fidx, b] = Frac(1)
            D2[fidx, a] = Frac(1)
            D2[fidx, b] = Frac(-1)
        assert all(G2[i, j] == -D2[i, j] for i in range(nf) for j in range(nc))
        # 支撑：面图距离 ≤ 2（共享胞或相邻胞的面）——先建邻接
        share = np.zeros((nf, nf), dtype=bool)
        for f1 in range(nf):
            for f2 in range(nf):
                c1 = {faces[f1][1], faces[f1][2]}
                c2 = {faces[f2][1], faces[f2][2]}
                share[f1, f2] = bool(c1 & c2) or any(
                    faces[f1][k] == faces[f2][l]
                    for k in (1, 2) for l in (1, 2))
        support = share.copy()
        support = np.dot(support.astype(int), support.astype(int)).astype(bool)  # 距离≤2
        Wv = np.zeros((nf, nf), dtype=object)
        for i in range(nf):
            for j in range(i, nf):
                if support[i, j]:
                    val = Frac(random.randint(-6, 6), random.randint(1, 5))
                    Wv[i, j] = Wv[j, i] = val
        zv = [np.array([sum(G2[f, k] * Frac(u2v) for u2v in [0]) for f in range(nf)], dtype=object)
              for _ in range(0)]
        uu = [Frac(random.randint(-4, 4), random.randint(1, 3)) for _ in range(nc)]
        zvec = np.array([sum(G2[f, k] * uu[k] for k in range(nc)) for f in range(nf)], dtype=object)
        phiv = np.array([sum(Wv[f, t] * zvec[t] for t in range(nf)) for f in range(nf)], dtype=object)
        rv = np.array([sum(G2[t, k] * phiv[t] for t in range(nf)) for k in range(nc)], dtype=object)
        # D^T F̂，F̂ = εGφ：内部面 s = −1
        Fv = np.array([-phiv[f] for f in range(nf)], dtype=object)
        DTf = np.array([sum(D2[t, k] * Fv[t] for t in range(nf)) for k in range(nc)], dtype=object)
        ok = all(sp.nsimplify(rv[k] - DTf[k]) == 0 for k in range(nc))
        if trial == 0:
            record("P1-decomposition", f"2D 2×2 周期 ℚW trial{trial}", "max|r−D^T F̂|",
                   0 if ok else "FAIL", "0（Fraction 精确）", "green" if ok else "red")
        elif not ok:
            record("P1-decomposition", f"2D 2×2 周期 ℚW trial{trial}", "max|r−D^T F̂|",
                   "FAIL", "0（Fraction 精确）", "red")
        # M3：ε 翻号（面 0）
        Dm = D2.copy()
        Dm[0, :] = -Dm[0, :]
        DTf_m = np.array([sum(Dm[t, k] * Fv[t] for t in range(nf)) for k in range(nc)], dtype=object)
        bad = [k for k in range(nc) if sp.nsimplify(rv[k] - DTf_m[k]) != 0]
        if trial == 0:
            mutlog(f"M3 ε翻号（2D 面0）：r−D^T F̂ ≠ 0 于胞 {bad}（值 {[str(sp.nsimplify(rv[k]-DTf_m[k])) for k in bad]}）")
            record("M3-mutation", "2D ε 翻号 面0", "r−D^T F̂ ≠ 0 胞数", f"{len(bad)}/4",
                   "≥1（必须红）", "red" if bad else "green")

    # M5：边界单侧项改「无单侧修正」（字面公式）⇒ 1D 已在上面见红；此处记变异结论
    mutlog("M5 边界单侧项（1D 字面公式 F̂=−εφ）：r−D^T F̂ = ±2φ_boundary ≠ 0（见 P1-decomposition 字面行）")
    print("G1 done.\n")


# ==========================================================================
# 网格（2D）与设计程序
# ==========================================================================
class Mesh2D:
    """多边形网格（quad/tri/混合）。faces[i] = (verts, cA, cB)，n 由 cA 指向 cB；
    边界面 cB = None。全部几何 float（精确 ℚ 只在 1D/G1 用）。"""

    def __init__(self, verts, cells, faces, lam=None):
        self.verts = np.asarray(verts, float)
        self.cells = cells            # list of vertex-index lists (CCW)
        self.faces = faces            # list of (v0, v1, cA, cB|None)
        self.nc = len(cells)
        self.nf = len(faces)
        self.lam = lam if lam is not None else np.ones(self.nc)
        self._build()

    def _build(self):
        V = self.verts
        self.area = np.zeros(self.nc)
        self.cent = np.zeros((self.nc, 2))
        for k, poly in enumerate(self.cells):
            pts = V[poly]
            a = 0.0
            cx = cy = 0.0
            for i in range(len(pts)):
                x0, y0 = pts[i]
                x1, y1 = pts[(i + 1) % len(pts)]
                cr = x0 * y1 - x1 * y0
                a += cr
                cx += (x0 + x1) * cr
                cy += (y0 + y1) * cr
            a /= 2
            self.area[k] = a
            self.cent[k] = (cx / (6 * a), cy / (6 * a))
        self.G = np.zeros((self.nf, self.nc))
        self.epsA = np.zeros(self.nf)      # ε_{cA,σ}
        self.sgn = np.zeros(self.nf)       # F̂ = sgn·φ
        self.flen = np.zeros(self.nf)
        self.fmid = np.zeros((self.nf, 2))
        self.fperp = np.zeros((self.nf, 2))  # perp(w) = (wy, −wx)：∇p·n ds = ∇p·perp
        self.dsig = np.zeros(self.nf)
        for f, (v0, v1, cA, cB) in enumerate(self.faces):
            w = V[v1] - V[v0]
            self.flen[f] = np.hypot(*w)
            self.fmid[f] = (V[v0] + V[v1]) / 2
            perp = np.array([w[1], -w[0]])
            # 方向：n 须由 cA 指向 cB（边界面：指出域外）
            ref = (self.cent[cB] - self.cent[cA]) if cB is not None else (self.cent[cA] - self.fmid[f])
            if perp @ ref < 0:
                perp = -perp
            self.fperp[f] = perp
            self.G[f, cA] = -1
            self.epsA[f] = +1
            self.sgn[f] = -1
            if cB is not None:
                self.G[f, cB] = +1
            else:
                self.G[f, cA] = +1      # 边界 z = ū_{cA} − ĝ
                self.sgn[f] = +1        # 修正版
            self.dsig[f] = abs((self.cent[cB] - self.cent[cA]) @ (perp / self.flen[f])) \
                if cB is not None else abs((self.cent[cA] - self.fmid[f]) @ (perp / self.flen[f]))

    def cell_avg(self, mono):
        """∫_K x^a y^b / |K|（三角剖分+边中点规则，deg≤2 精确）。"""
        a, b = mono
        out = np.zeros(self.nc)
        V = self.verts
        for k, poly in enumerate(self.cells):
            pts = V[poly]
            c = self.cent[k]
            tot = 0.0
            for i in range(len(pts)):
                p0, p1 = pts[i], pts[(i + 1) % len(pts)]
                at = 0.5 * abs(cross2(p1 - c, p0 - c))
                mids = [(c + p0) / 2, (c + p1) / 2, (p0 + p1) / 2]
                tot += at / 3 * sum(mx ** a * my ** b for mx, my in mids)
            out[k] = tot / self.area[k]
        return out

    def grad_moments(self, monos):
        """z(p) 与能量/通量 RHS（Λ=diag(λ_K)）。monos: [(a,b),...] 基。"""
        nb = len(monos)
        avgs = [self.cell_avg(m) for m in monos]
        z = np.zeros((self.nf, nb))
        frhs = np.zeros((self.nf, nb))     # Wz 行 RHS：内部 = +∫λ∇p·n_{A→B}；边界 = −∫λ∇p·n_out
        erhs = np.zeros((nb, nb))

        def dp(mono, x, y):
            a, b = mono
            dx = a * x ** (a - 1) * y ** b if a > 0 else 0.0
            dy = b * x ** a * y ** (b - 1) if b > 0 else 0.0
            return np.array([dx, dy])

        def mono_face_avg(mono, f):
            """ĝ_σ = (1/|σ|)∫_σ p ds（5 点 Gauss）。"""
            v0, v1, _, _ = self.faces[f]
            p0, p1 = self.verts[v0], self.verts[v1]
            gs = [(-0.906179845938664, 0.236926885056189),
                  (-0.538469310105683, 0.478628670499366),
                  (0.0, 0.568888888888889),
                  (0.538469310105683, 0.478628670499366),
                  (0.906179845938664, 0.236926885056189)]
            a, b = mono
            tot = 0.0
            for t, w in gs:
                x = (1 - t) / 2 * p0[0] + (1 + t) / 2 * p1[0]
                y = (1 - t) / 2 * p0[1] + (1 + t) / 2 * p1[1]
                tot += w * x ** a * y ** b
            return tot / 2

        for bi, m in enumerate(monos):
            gvec = np.zeros(self.nf)
            for f, (v0, v1, cA, cB) in enumerate(self.faces):
                if cB is None:
                    gvec[f] = mono_face_avg(m, f)
            z[:, bi] = self.G @ avgs[bi] - gvec      # 边界 z = ū_K − ĝ_σ
            for f, (v0, v1, cA, cB) in enumerate(self.faces):
                mx, my = self.fmid[f]
                frhs[f, bi] = self.lam[cA] * (dp(m, mx, my) @ self.fperp[f])
                # fperp：内部 = n_{A→B}|σ|；边界 = −n_out|σ|（见 _build）⇒
                # 统一后行 RHS = Wz 目标值 ✓（F̂=sgn·φ = −∫λ∇p·n_σ）
        # 能量 RHS：Σ_K ∫_K ∇p·Λ∇q（三角剖分+边中点规则）
        for ai, ma in enumerate(monos):
            for bi in range(ai, nb):
                mb = monos[bi]
                tot = 0.0
                V = self.verts
                for k, poly in enumerate(self.cells):
                    pts = V[poly]
                    c = self.cent[k]
                    for i in range(len(pts)):
                        p0, p1 = pts[i], pts[(i + 1) % len(pts)]
                        at = 0.5 * abs(cross2(p1 - c, p0 - c))
                        mids = [(c + p0) / 2, (c + p1) / 2, (p0 + p1) / 2]
                        tot += at / 3 * sum(
                            self.lam[k] * float(dp(ma, x, y) @ dp(mb, x, y))
                            for x, y in mids)
                erhs[ai, bi] = erhs[bi, ai] = tot
        return z, frhs, erhs, avgs

    def wref(self):
        return self.flen / self.dsig


def grid2d(nx, ny, perturb=0.0, periodic=True, lam=None):
    """结构 quad 网格（可周期、可非正交扰动）。perturb: 顶点扰动振幅（ε·h）。"""
    hx, hy = 1.0 / nx, 1.0 / ny
    nvx, nvy = (nx, ny) if periodic else (nx + 1, ny + 1)
    verts = []
    vidx = {}
    for i in range(nvx):
        for j in range(nvy):
            x = i * hx + perturb * hx * math.sin(2 * math.pi * j / nvy)
            y = j * hy + perturb * hy * math.sin(2 * math.pi * i / nvx)
            vidx[(i, j)] = len(verts)
            verts.append((x, y))
    cells = []
    cidx = {}
    for i in range(nx):
        for j in range(ny):
            cidx[(i, j)] = len(cells)
            if periodic:
                cells.append([vidx[(i, j)], vidx[((i + 1) % nvx, j)],
                              vidx[((i + 1) % nvx, (j + 1) % nvy)], vidx[(i, (j + 1) % nvy)]])
            else:
                cells.append([vidx[(i, j)], vidx[(i + 1, j)],
                              vidx[(i + 1, j + 1)], vidx[(i, j + 1)]])
    faces = []
    V = lambda i, j: vidx[(i % nvx, j % nvy)] if periodic else vidx[(i, j)]
    for i in range(nx):
        for j in range(ny):
            # x-面（竖）：cA=(i−1,j), cB=(i,j)，n 由 A 指向 B（+x）
            if periodic:
                faces.append((V(i, j), V(i, j + 1), cidx[((i - 1) % nx, j)], cidx[(i, j)]))
            elif i == 0:
                faces.append((vidx[(i, j)], vidx[(i, j + 1)], cidx[(i, j)], None))
            else:
                faces.append((vidx[(i, j)], vidx[(i, j + 1)], cidx[(i - 1, j)], cidx[(i, j)]))
            # y-面（横）：cA=(i,j−1), cB=(i,j)，n=+y
            if periodic:
                faces.append((V(i, j), V(i + 1, j), cidx[(i, (j - 1) % ny)], cidx[(i, j)]))
            elif j == 0:
                faces.append((vidx[(i, j)], vidx[(i + 1, j)], cidx[(i, j)], None))
            else:
                faces.append((vidx[(i, j)], vidx[(i + 1, j)], cidx[(i, j - 1)], cidx[(i, j)]))
    if not periodic:
        # 补右/上边界
        for j in range(ny):
            faces.append((vidx[(nx, j)], vidx[(nx, j + 1)], cidx[(nx - 1, j)], None))
        for i in range(nx):
            faces.append((vidx[(i, ny)], vidx[(i + 1, ny)], cidx[(i, ny - 1)], None))
    return Mesh2D(verts, cells, faces, lam=lam)


def face_support_pairs(mesh, dist=2):
    """面图距离 ≤ dist 的面对（σ≤τ）。相邻=共享一个胞。"""
    nf = mesh.nf
    inc = [set() for _ in range(nf)]
    for f, (v0, v1, cA, cB) in enumerate(mesh.faces):
        inc[f].add(cA)
        if cB is not None:
            inc[f].add(cB)
    adj = [[False] * nf for _ in range(nf)]
    for i in range(nf):
        for j in range(nf):
            if inc[i] & inc[j]:
                adj[i][j] = True
    reach = [row[:] for row in adj]
    for i in range(nf):
        reach[i][i] = True
    for _ in range(dist - 1):
        nr = [[False] * nf for _ in range(nf)]
        for i in range(nf):
            for j in range(nf):
                nr[i][j] = any(reach[i][k] and adj[k][j] for k in range(nf))
        reach = nr
    return [(i, j) for i in range(nf) for j in range(i, nf) if reach[i][j]]


_DESIGN_CACHE = {}


def design_program(mesh, monos, flux_level="p2", two_stage=True, wref_mode="geom",
                   support_dist=2, verbose=True):
    """两阶段凸规划（全局施加于给定网格；patch vs 全局歧义如实记账）。
    ① 精确性行 = 能量行（强制）+ 残差行 P₂ + 通量行（P₂ 不可行按合同降级 P₁，如实报告）；
    ② c* = max{c: ∃W 满足①, W⪰cW_ref}（bisection+SDP）；③ W := argmin‖W‖_F 于 c≈c*。"""
    import cvxpy as cp
    key = (mesh.verts.tobytes(), mesh.nf, mesh.nc, tuple(monos), flux_level,
           two_stage, wref_mode, support_dist)
    if key in _DESIGN_CACHE:
        return _DESIGN_CACHE[key]
    nb = len(monos)
    z, frhs, erhs, _ = mesh.grad_moments(monos)
    pairs = face_support_pairs(mesh, support_dist)
    nf = mesh.nf
    idx = {p: i for i, p in enumerate(pairs)}
    sgn = mesh.sgn
    # 面→胞关联权重 wK[σ] = ε_{Kσ}·sgn_σ
    w_of = []
    for K in range(mesh.nc):
        w = np.zeros(nf)
        for sig, (v0, v1, cA, cB) in enumerate(mesh.faces):
            if cA == K:
                w[sig] = +1.0 * sgn[sig]
            elif cB == K:
                w[sig] = -1.0 * sgn[sig]
        w_of.append(w)
    # 每面触及的 pair 快查
    touch = [[] for _ in range(nf)]
    for (f, g) in pairs:
        touch[f].append((f, g))
        if g != f:
            touch[g].append((f, g))

    def row_list(level):
        rows = []
        # ① 能量行（强制）
        for a in range(nb):
            for b in range(a, nb):
                Mab = np.outer(z[:, a], z[:, b])
                coef = {}
                for (f, g) in pairs:
                    v = Mab[f, g] + (Mab[g, f] if g != f else 0.0)
                    if abs(v) > 1e-14:
                        coef[(f, g)] = v
                rows.append((coef, erhs[a, b], "energy", a, b))
        # ①' 残差行 P₂：Σ_σ w_{Kσ} φ_σ(p) = −∫_K λΔp
        for K in range(mesh.nc):
            w = w_of[K]
            sup = np.nonzero(np.abs(w) > 0)[0]
            for bi in range(nb):
                coef = {}
                for (ff, g) in set(t for s in sup for t in touch[s]):
                    s = 0.0
                    if abs(w[ff]) > 0:
                        s += w[ff] * z[g, bi]
                    if g != ff and abs(w[g]) > 0:
                        s += w[g] * z[ff, bi]
                    if abs(s) > 1e-14:
                        coef[(ff, g)] = s
                dp_lap = monos[bi][0] * (monos[bi][0] - 1) + monos[bi][1] * (monos[bi][1] - 1)
                rows.append((coef, -mesh.lam[K] * dp_lap * mesh.area[K], "resid", K, bi))
        # ①'' 通量行（自适应降级）
        nlev = nb if level == "p2" else min(nb, 3)
        for f in range(nf):
            for bi in range(nlev):
                coef = {}
                for (ff, g) in touch[f]:
                    if ff == f and g == f:
                        coef[(ff, g)] = z[f, bi]
                    elif ff == f:
                        coef[(ff, g)] = z[g, bi]
                    else:
                        coef[(ff, g)] = z[ff, bi]
                rows.append((coef, frhs[f, bi], "flux", f, bi))
        return rows

    def assemble(rows):
        A = np.zeros((len(rows), nf * nf))
        rhs = np.zeros(len(rows))
        for r, (coef, val, *_t) in enumerate(rows):
            for (f, g), v in coef.items():
                A[r, f * nf + g] += v
            rhs[r] = val
        return A, rhs

    wref_diag = mesh.wref() if wref_mode == "geom" else np.ones(nf)

    level_used = "p2"
    rows = row_list("p2")
    A, rhs = assemble(rows)
    sol, *_ = np.linalg.lstsq(A, rhs, rcond=None)
    res_rows = float(np.abs(A @ sol - rhs).max())
    if res_rows > 1e-9 and flux_level == "p2":
        level_used = "p1"
        rows = row_list("p1")
        A, rhs = assemble(rows)
        sol, *_ = np.linalg.lstsq(A, rhs, rcond=None)
        res_rows = float(np.abs(A @ sol - rhs).max())
    feas = res_rows < 1e-9
    W0 = sol.reshape(nf, nf) if feas else None
    if W0 is not None:
        W0 = W0 + W0.T - np.diag(np.diag(W0))    # pair 变量对称补全

    # ② c*：bisection + SDP（预算 12 步）；③ min ‖W‖ at c≈c*
    cstar = None

    def cvx_solve(c_fix, obj, quick=False):
        Wm = cp.Variable((nf, nf), symmetric=True)
        S = np.zeros((nf, nf))
        for (f, g) in pairs:
            S[f, g] = S[g, f] = 1.0
        We = cp.multiply(S, Wm)      # 支撑外元素仿射置 0，免万条零约束
        cons = []
        for (coef, val, *_t) in rows:
            if not coef:
                continue
            expr = sum(v * We[f, g] for (f, g), v in coef.items())
            cons.append(expr == val)
        if c_fix is not None:
            cons.append(We - c_fix * np.diag(wref_diag) >> 0)
        prob = cp.Problem(cp.Minimize(obj(We)), cons)
        for solver, kw in (("CLARABEL", {}), ("SCS", {"max_iters": 3000})):
            try:
                prob.solve(solver=solver, verbose=False, **kw)
                if prob.status in ("optimal", "optimal_inaccurate") and Wm.value is not None:
                    return np.multiply(S, Wm.value)
            except Exception:
                continue
        return None

    if two_stage and feas:
        lo, hi = 0.0, 20.0
        for _ in range(10):
            mid = (lo + hi) / 2
            Wt = cvx_solve(mid, lambda W: 0)
            if Wt is not None:
                lo = mid
            else:
                hi = mid
        cstar = lo
        W3 = cvx_solve(cstar * 0.99, lambda W: cp.norm(W, "fro"))
        W_use = W3 if W3 is not None else W0
    else:
        W_use = W0

    out = {"W": W_use, "level": level_used, "feasible": feas, "row_resid": res_rows,
           "cstar": cstar, "wref": wref_diag, "pairs": pairs,
           "rows": rows}
    if verbose:
        print(f"    [design] level={level_used} feas={feas} row_resid={res_rows:.3e} "
              f"c*={cstar}", flush=True)
    _DESIGN_CACHE[key] = out
    return out


# ==========================================================================
# G2 —— 核 / 谱 / 均匀稳定
# ==========================================================================
def nullity_exact_1d():
    import sympy as sp
    for n, per in [(3, True), (4, True), (5, True), (3, False), (4, False)]:
        hs = [sp.Rational(1, n)] * n
        G = sp.zeros(n if per else n + 1, n)
        faces = []
        if per:
            for f in range(n):
                faces.append((f, (f - 1) % n))
        else:
            faces.append((None, 0))
            for f in range(1, n):
                faces.append((f - 1, f))
            faces.append((n - 1, None))
        for i, (a, b) in enumerate(faces):
            if a is not None and b is not None and not (per and n == 1):
                if a is not None and b is not None:
                    G[i, a] += -1
                    G[i, b] += 1
            if a is None or b is None:
                k = b if a is None else a
                G[i, k] = 1
        # 周期环上 face f: a=f−1, b=f（上面已写）
        W = sp.zeros(G.rows, G.rows)
        h = sp.Rational(1, n)
        c = 1 / (6 * h)
        for f in range(G.rows):
            W[f, f] = 4 * c
            W[f, (f + 1) % G.rows] += c
            W[f, (f - 1) % G.rows] += c
        A = G.T * W * G
        ker = len(A.nullspace())
        rg = "green" if ker == (1 if per else 0) else "red"
        record("P2-kernel", f"1D {'周期' if per else 'Dirichlet'} n={n}", "nullity(A)（ℚ 精确）",
               ker, f"={1 if per else 0}", rg)
        # PSD/SPD 分开报（数值谱；nullity 已 ℚ 精确）
        An = np.array(A, dtype=float)
        ev = np.linalg.eigvalsh(An)
        if per:
            eig_ok = ev.min() > -1e-9
            record("P2-psd-spd", f"1D 周期 n={n}", "A_h 半正定（PSD，不写 SPD）",
                   (f"PSD（λ_min={ev.min():.2e}, λ_max={ev.max():.4f}）" if eig_ok else "INDEFINITE"),
                   "PSD", "green" if eig_ok else "red")
        else:
            eig_min = ev.min()
            record("P2-psd-spd", f"1D Dirichlet n={n}", "λ_min(A_h)（SPD）", f"{eig_min:.6f}",
                   "> 0", "green" if eig_min > 0 else "red")


def stability_1d():
    """(A_h, A_ref) 广义特征值（均值零商空间）随细化；裸 λ_min 仅作对照。"""
    from scipy.linalg import null_space, eigh
    print("\n-- 均匀稳定：广义特征值下界（均值零商空间），禁裸 λ_min --")
    minima = {}
    for family, widths_fn in [
        ("equidist", lambda n: [1.0 / n] * n),
        ("narrow-r2", lambda n: [2.0 / (3 * n) * (2 if i % 2 else 1) for i in range(n)]),
        ("narrow-r4", lambda n: [1.0 / (2.5 * n) * (4 if i % 2 else 1) for i in range(n)]),
    ]:
        vals, bare = [], []
        for n in [8, 16, 32, 64]:
            hs = widths_fn(n)
            x, acc = [], 0.0
            for h in hs:
                x.append(acc + h / 2)
                acc += h
            G = np.zeros((n, n))
            for f in range(n):
                G[f, f] = 1
                G[f, (f - 1) % n] = -1
            W = np.zeros((n, n))
            for f in range(n):
                hm = 0.5 * (hs[(f - 1) % n] + hs[f])     # d_σ（两侧胞心距）
                W[f, f] = 4.0 / (6 * hm)
                W[f, (f + 1) % n] = 1.0 / (6 * hs[f])
                W[f, (f - 1) % n] = 1.0 / (6 * hs[(f - 1) % n])
            # 平滑化：W 的非均匀版按面间距定标（几何 W_ref 口径）
            Wref = np.diag([1.0 / (0.5 * (hs[(f - 1) % n] + hs[f])) for f in range(n)])
            A = G.T @ W @ G
            Ar = G.T @ Wref @ G
            Q = null_space(np.ones((1, n)))
            ge = eigh(Q.T @ A @ Q, Q.T @ Ar @ Q, eigvals_only=True)
            vals.append(ge.min())
            bare.append(np.linalg.eigvalsh(Q.T @ A @ Q).min())
        slopes = np.polyfit(np.log([8, 16, 32, 64]), np.log(vals), 1)[0]
        minima[family] = (vals, slopes)
        rg = "green" if abs(slopes) < THRESH["P2_stab_slope"] and min(vals) > THRESH["P2_stab_floor"] \
            else "red"
        record("P2-stability", family, "(A,A_ref) 广义特征值下界 log-log 斜率",
               f"{slopes:+.4f}（min={min(vals):.4f}, 全序列 {[f'{v:.4f}' for v in vals]}）",
               f"|slope|<{THRESH['P2_stab_slope']} 且下界>{THRESH['P2_stab_floor']}", rg)
        record("P2-stability", family, "裸欧氏 λ_min(A)（对照，禁作判据）",
               f"{[f'{v:.3e}' for v in bare]}（随 h 衰减）", "只对照不判红", "n.a.")
    # M4：W_ref → 均匀权重
    for family in ["narrow-r2", "narrow-r4"]:
        vals_ok, vals_unif = [], []
        for n in [8, 16, 32, 64]:
            hs = minima and None
            hs = ([2.0 / (3 * n) * (2 if i % 2 else 1) for i in range(n)]
                  if family == "narrow-r2" else
                  [1.0 / (2.5 * n) * (4 if i % 2 else 1) for i in range(n)])
            G = np.zeros((n, n))
            for f in range(n):
                G[f, f] = 1
                G[f, (f - 1) % n] = -1
            W = np.zeros((n, n))
            for f in range(n):
                hm = 0.5 * (hs[(f - 1) % n] + hs[f])
                W[f, f] = 4.0 / (6 * hm)
                W[f, (f + 1) % n] = 1.0 / (6 * hs[f])
                W[f, (f - 1) % n] = 1.0 / (6 * hs[(f - 1) % n])
            A = G.T @ W @ G
            Q = null_space(np.ones((1, n)))
            Wref_ok = np.diag([1.0 / (0.5 * (hs[(f - 1) % n] + hs[f])) for f in range(n)])
            Wref_unif = np.eye(n)
            for Wref, store in [(Wref_ok, vals_ok), (Wref_unif, vals_unif)]:
                Ar = G.T @ Wref @ G
                ge = eigh(Q.T @ A @ Q, Q.T @ Ar @ Q, eigvals_only=True)
                store.append(ge.min())
        slope_unif = np.polyfit(np.log([8, 16, 32, 64]), np.log(vals_unif), 1)[0]
        mutlog(f"M4 W_ref→均匀（{family}）：广义下界序列 {[f'{v:.4f}' for v in vals_unif]} "
               f"斜率 {slope_unif:+.3f}；正确 W_ref 序列 {[f'{v:.4f}' for v in vals_ok]}")
        record("M4-mutation", family, "W_ref 均匀化后下界 h-斜率",
               f"{slope_unif:+.3f}（序列 {[f'{v:.4f}' for v in vals_unif]}）",
               "须偏离 h 无关（红）", "red" if abs(slope_unif) > THRESH["P2_stab_slope"] else "green")


def g2():
    print("=" * 78)
    print("G2 · 核 / 谱 / 均匀稳定（PSD/SPD 分开报；广义特征值口径）")
    print("=" * 78)
    nullity_exact_1d()
    # 2D 周期环面：G 纯指标构造 + 锚张量 W（W^{xx}=W^1D⊗M̂，读法 A）：nullity(A)=1
    def torus2d(nx, ny):
        nc = nx * ny
        nf = 2 * nx * ny
        G = np.zeros((nf, nc))
        cid = lambda i, j: (i % nx) * ny + (j % ny)
        for i in range(nx):
            for j in range(ny):
                fx = 2 * (i * ny + j)          # x-面（竖），cA=(i−1,j), cB=(i,j)
                G[fx, cid(i - 1, j)] = -1
                G[fx, cid(i, j)] = +1
                fy = fx + 1                    # y-面（横），cA=(i,j−1), cB=(i,j)
                G[fy, cid(i, j - 1)] = -1
                G[fy, cid(i, j)] = +1
        return G, nc

    def anchor_tensor_W(nx, ny, hx, hy, reading="A"):
        nf = 2 * nx * ny
        W = np.zeros((nf, nf))
        # M̂ 读法 A：3 点 stencil (−41,202,−41)/120·h（行和 = h ✓）
        if reading == "A":
            mst = lambda d: ({0: 202.0, 1: -41.0, -1: -41.0}.get(d % nx if abs(d) <= 1 else d, 0.0))
            def Mhat(j, jp, n, h):
                d = (jp - j) % n
                dd = min(d, n - d) if d in (0, 1, n - 1) else 99
                if d == 0:
                    return h * 202.0 / 120
                if d == 1 or d == n - 1:
                    return h * -41.0 / 120
                return 0.0
        else:
            def Mhat(j, jp, n, h):
                return h * 1.0 / n if j == jp else 0.0
        for i in range(nx):
            for j in range(ny):
                for ip in range(nx):
                    for jp in range(ny):
                        d = (ip - i) % nx
                        w1 = 4.0 / (6 * hx) if d == 0 else (1.0 / (6 * hx) if d in (1, nx - 1) else 0.0)
                        fx = 2 * (i * ny + j)
                        fxp = 2 * (ip * ny + jp)
                        W[fx, fxp] = w1 * Mhat(j, jp, ny, hy)
                        w2 = 4.0 / (6 * hy) if (jp - j) % ny == 0 else (
                            1.0 / (6 * hy) if (jp - j) % ny in (1, ny - 1) else 0.0)
                        fy = fx + 1
                        fyp = fxp + 1
                        W[fy, fyp] = Mhat(i, ip, nx, hx) * w2
        return W

    for nx in [2, 3, 4]:
        G, nc = torus2d(nx, nx)
        W = anchor_tensor_W(nx, nx, 1.0 / nx, 1.0 / nx)
        A = G.T @ W @ G
        wmin = np.linalg.eigvalsh(W).min()
        nul = nc - np.linalg.matrix_rank(A, tol=1e-8 * max(1, np.abs(A).max()))
        rg = "green" if nul == 1 else "red"
        record("P2-kernel", f"2D Cartesian 周期 {nx}×{nx}（锚张量W，读法A）",
               "nullity(A)（W ⪰ 0 独立核过：λ_min(W)=" + f"{wmin:.3f}）",
               nul, "=1（ker A = ker G = 常数）", rg)
    record("P2-kernel", "2D 锚 M̂ 矩阵字面歧义", "spec 3×3 [[148,−41,13],[−41,202,−41],[13,−41,148]]",
           "非 Toeplitz，作 stencil 读法未定（fog）；本检采用读法A=middle row(−41,202,−41)/120·h",
           "构造者澄清", "n.a.")
    # 2D Dirichlet 小网格（设计 W）：SPD（nullity=0）
    for nx in [2, 3]:
        mesh = grid2d(nx, nx, 0.0, periodic=False)
        monos = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
        des = design_program(mesh, monos, flux_level="p2", two_stage=True)
        if des["W"] is not None:
            A = mesh.G.T @ des["W"] @ mesh.G
            nul = A.shape[0] - np.linalg.matrix_rank(A, tol=1e-8)
            ev = np.linalg.eigvalsh(A)
            record("P2-psd-spd", f"2D Dirichlet {nx}×{nx}（设计W level={des['level']}）",
                   "nullity/λ_min",
                   f"nullity={nul}, λ_min={ev.min():.4f}", "nullity=0 且 λ_min>0",
                   "green" if nul == 0 and ev.min() > 1e-10 else "red")
        else:
            record("P2-psd-spd", f"2D Dirichlet {nx}×{nx}（设计W）", "设计程序",
                   "不可行", "可行", "red")
    stability_1d()
    print("G2 done.\n")


# ==========================================================================
# G3 —— 一致性分层
# ==========================================================================
def g3_rows_1d():
    """1D 等距锚：能量/通量/残差行 ℚ 精确（展开覆盖局部像约定，op1-hunt 同款）。
    能量行 = 逐胞恒等式 Σ_i [1/(4h)(z_i+z_{i+1})(·) + 1/(12h)(z_{i+1}−z_i)(·)] = Σ_i∫_{cell i}p'q'。"""
    from fractions import Fraction as Frac
    print("\n-- 1D 等距锚行精确（Fraction 精确算术；覆盖局部像约定）--")
    for n in [3, 4, 6]:
        h = Frac(1, n)
        hs = [h] * n
        L = Frac(1)
        polys = [[Frac(1), Frac(0), Frac(0)], [Frac(0), Frac(1), Frac(0)],
                 [Frac(0), Frac(0), Frac(1)]]

        def zc(coef, f):
            """覆盖像面跳跃：面 f 在 x=fh，z_f = p̄(fh+h/2) − p̄(fh−h/2)。"""
            x = f * h
            return cell_avg_poly1d(coef, x + h / 2, h) - cell_avg_poly1d(coef, x - h / 2, h)

        def integ_pq(a, b, x0, x1):
            """∫_{x0}^{x1} p'q' dx（ℚ）。"""
            dfa = [polys[a][1], 2 * polys[a][2]]
            dfb = [polys[b][1], 2 * polys[b][2]]

            def F(x):
                c0 = dfa[0] * dfb[0]
                c1 = dfa[0] * dfb[1] + dfa[1] * dfb[0]
                c2 = dfa[1] * dfb[1]
                return c0 * x + c1 * x * x / 2 + c2 * x ** 3 / 3
            return F(x1) - F(x0)

        # 能量行：逐胞恒等式 + 全局 Σ = ∫_0^1 p'q'
        max_cell = Frac(0)
        max_e = Frac(0)
        for a in range(3):
            for b in range(a, 3):
                tot = Frac(0)
                for i in range(n):
                    zpa, zpb = zc(polys[a], i), zc(polys[a], i + 1)
                    zqa, zqb = zc(polys[b], i), zc(polys[b], i + 1)
                    form = (zpa + zpb) * (zqa + zqb) / (4 * h) \
                        + (zpb - zpa) * (zqb - zqa) / (12 * h)
                    exact = integ_pq(a, b, i * h, (i + 1) * h)
                    max_cell = max(max_cell, abs(form - exact))
                    tot += form
                max_e = max(max_e, abs(tot - integ_pq(a, b, Frac(0), L)))
        record("P3-energy-rows", f"1D 锚 n={n}", "max|逐胞能量恒等式差|（ℚ）",
               f"{max_cell}（Fraction 精确）", "0", "green" if max_cell == 0 else "red")
        record("P3-energy-rows", f"1D 锚 n={n}", "max|Σ_i form − ∫_0^1 p'q'|（ℚ）",
               f"{max_e}（Fraction 精确）", "0", "green" if max_e == 0 else "red")
        # 通量行：(Wz^cover)_f = (1/6h)(z_{f−1}+4z_f+z_{f+1}) = p'(x_f)
        max_f = Frac(0)
        for bi, coef in enumerate(polys):
            for f in range(n):
                lhs = (zc(coef, f - 1) + 4 * zc(coef, f) + zc(coef, f + 1)) / (6 * h)
                rhs = poly_d1_at(coef, f * h)
                max_f = max(max_f, abs(lhs - rhs))
        record("P3-flux-rows", f"1D 锚 n={n}", "max|(Wz)_f − p'(x_f)|（ℚ，覆盖像）",
               f"{max_f}（Fraction 精确）", "0", "green" if max_f == 0 else "red")
        # 残差行：F̂_{i+1} − F̂_i = −h p''；F̂ = −(Wz)
        max_r = Frac(0)
        for bi, coef in enumerate(polys):
            Ff = [-(zc(coef, f - 1) + 4 * zc(coef, f) + zc(coef, f + 1)) / (6 * h)
                  for f in range(n + 1)]
            for i in range(n):
                lhs = Ff[i + 1] - Ff[i]
                rhs = -h * 2 * coef[2]
                max_r = max(max_r, abs(lhs - rhs))
        record("P3-residual-rows", f"1D 锚 n={n}", "max|F̂_{i+1}−F̂_i − (−h p'')|（ℚ）",
               f"{max_r}（Fraction 精确）", "0", "green" if max_r == 0 else "red")


def g3_f4():
    """F4：宽度不对称 1D 逐面 P₂ 通量缺口 = D₁ 公式（负对照，必须非零）。"""
    import sympy as sp
    print("\n-- F4 D₁ 缺口回归（op1-hunt 结果 5 对账）--")

    def patch_mismatch(h1, h2, h3):
        x1 = sp.Rational(0)
        x2 = x1 + (h1 + h2) / 2
        x3 = x2 + (h2 + h3) / 2
        s_a = x1 + h1 / 2
        s_b = x2 + h2 / 2
        M = sp.Matrix([[1, 1, 1], [x1, x2, x3],
                       [x1 ** 2 + h1 ** 2 / 12, x2 ** 2 + h2 ** 2 / 12, x3 ** 2 + h3 ** 2 / 12]])
        a = M.inv() * sp.Matrix([0, -1, -2 * s_a])
        b = M.inv() * sp.Matrix([0, -1, -2 * s_b])
        D1 = (b[0] - a[0]) - a[1]
        D2 = (b[2] - a[2]) + b[1]
        return sp.simplify(D1), sp.simplify(D2)

    def d1_formula(h1, h2, h3):
        return sp.simplify(2 * (h3 ** 2 - h1 ** 2) / ((h1 + h2) * (h2 + h3) * (h1 + h2 + h3)))

    cases = [(1, 1, 1), (sp.Rational(6, 5), 1, 1), (1, 1, sp.Rational(6, 5)),
             (sp.Rational(1, 2), 1, sp.Rational(3, 2)), (1, 2, 3)]
    for hs in cases:
        h1, h2, h3 = [sp.Rational(x) for x in hs]
        D1, D2 = patch_mismatch(h1, h2, h3)
        D1f = d1_formula(h1, h2, h3)
        eq = sp.simplify(D1 - D1f) == 0 and sp.simplify(D2 + D1f) == 0
        record("F4-D1-gap", f"h=({h1},{h2},{h3})", "实测 D1 vs 公式 2(h3²−h1²)/[...]",
               f"D1={D1}, 公式={D1f}, D2={D2}", "逐位相合；不对称须≠0、对称=0",
               "green" if eq else "red")
    # W 空间 no-go 复现试验（如实记账）：P₂ 通量行 + 对称 W 在不对称全链上的可行性。
    # op1-hunt no-go 的原生口径是 γ 空间（上面 D₁ 已逐位复现）；W 空间换元后约束族不同，
    # 本试验实测：温和不对称链可行（缺口 0 ⇒ spec F4 判死条款「测成 0 = scope 须改写」触发），
    # seed-3 随机链缺口 0.026（不可行但≠D₁ 闭式）——边界两侧均有反例，适用域分层需裁决者重写。
    for tag, hwv in [
        ("等距 n=10", [1.0] * 10),
        ("温和不对称 n=10", [1.0, 1.2, 0.9, 1.3, 0.8, 1.1, 1.0, 1.4, 0.85, 1.15]),
        ("seed-3 随机 n=10", list(0.05 + np.random.default_rng(3).random(10) * 0.2)),
    ]:
        n = len(hwv)
        s = sum(hwv)
        hw = [x / s for x in hwv]
        h0 = 0.0
        xc, fx = [], [0.0]
        for hh in hw:
            xc.append(h0 + hh / 2)
            h0 += hh
            fx.append(h0)
        polys = [[1.0, 0, 0], [0, 1.0, 0], [0, 0, 1.0]]
        nf = n + 1
        z = np.zeros((nf, 3))
        frhs = np.zeros((nf, 3))
        for bi, coef in enumerate(polys):
            av = [cell_avg_poly1d(coef, xc[k], hw[k]) for k in range(n)]
            for f in range(nf):
                if f == 0:
                    z[f, bi] = av[0] - poly_at(coef, 0.0)
                elif f == nf - 1:
                    z[f, bi] = av[n - 1] - poly_at(coef, 1.0)
                else:
                    z[f, bi] = av[f] - av[f - 1]
            frhs[0, bi] = poly_d1_at(coef, 0.0)
            frhs[-1, bi] = -poly_d1_at(coef, 1.0)
            for f in range(1, nf - 1):
                frhs[f, bi] = poly_d1_at(coef, fx[f])
        pairs = [(f, g) for f in range(nf) for g in range(f, nf) if abs(f - g) <= 2]
        rows = []
        for f in range(nf):
            for bi in range(3):
                coef = {}
                for (ff, g) in pairs:
                    if ff == f:
                        coef[(ff, g)] = coef.get((ff, g), 0.0) + z[g, bi]
                    elif g == f:
                        coef[(ff, g)] = coef.get((ff, g), 0.0) + z[ff, bi]
                rows.append((coef, frhs[f, bi]))
        A = np.zeros((len(rows), nf * nf))
        rhs = np.zeros(len(rows))
        for r, (coef, val) in enumerate(rows):
            for (f, g), v in coef.items():
                A[r, f * nf + g] += v
            rhs[r] = val
        sol, *_ = np.linalg.lstsq(A, rhs, rcond=None)
        gap = float(np.abs(A @ sol - rhs).max())
        record("F4-D1-gap", f"W 空间全链 {tag}（辅助口径）", "P₂ 通量行 + 对称 W 最小缺口",
               f"{gap:.6e}", "如实记账（见 F4-no-go-wspace 汇总）", "n.a.")
        mutlog(f"F4 W 空间全链：{tag} 缺口 {gap:.3e}")
    record("F4-no-go-wspace", "W 空间 no-go 复现（width-asymmetric 1D）", "汇总判死条款",
           "温和不对称链缺口=0（可行）⇒ spec F4「测成 0 = 我读错 no-go 边界，scope 须改写」触发；"
           "seed-3 链缺口 0.026（≠D₁ 闭式）；γ 空间 D₁ 逐位复现 ✓（no-go 原生口径成立）",
           "缺口须= D₁ 公式值", "red")


def g3_design2d():
    """2D：Cartesian 控制 + 非正交扰动 quad（ε∈{0.05,0.1,0.15}，宽度平衡类）。
    设计程序（cvxpy 两阶段）→ 能量/残差/通量行分层残差、层级、c*、F5 实用性；
    并固化 P₂ 通量行×强制能量行的 (xy,xy) 冲突闭式（−h²/6）。"""
    print("\n-- 2D 设计程序（cvxpy 两阶段 SDP；patch/全局歧义如实记账）--")
    monos = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    results = {}
    # (xy,xy) 冲突闭式：P₂ 通量行一旦成立，E(xy,xy) 被钉在 ∫|∇xy|² − h²/6
    for n in [4, 8]:
        mesh = grid2d(n, n, 0.0, periodic=False)
        z, frhs, erhs, _ = mesh.grad_moments(monos)
        pinned = float(z[:, 4] @ frhs[:, 4])
        gap = pinned - erhs[4, 4]
        h = 1.0 / n
        record("F1-flux-conflict", f"2D Cartesian {n}×{n}",
               "E_pinned(xy,xy)−∫|∇xy|² vs 闭式 −h²/6",
               f"{gap:+.9f}（−h²/6={-h * h / 6:+.9f}）",
               "≡ −h²/6 ≠ 0（P₂ 通量行与能量行不相容）",
               "red" if abs(gap + h * h / 6) < 1e-12 and abs(gap) > 1e-12 else "green")
    record("F1-flux-conflict", "2D 通量级主张（P₂×宽度平衡类）", "结构结论",
           "(xy,xy) 精确缺口 −h²/6 与宽度无关 ⇒ spec consistency-3『平衡类承载 P₂ 逐面通量精确』被证伪；"
           "设计程序按合同降级 P₁（能量 P₂ 强制优先）", "如实改判", "red")
    for tag, pert in [("Cartesian", 0.0), ("pert-eps0.05", 0.05),
                      ("pert-eps0.1", 0.1), ("pert-eps0.15", 0.15)]:
        mesh = grid2d(4, 4, pert, periodic=False)
        t0 = time.time()
        des = design_program(mesh, monos, flux_level="p2", two_stage=True)
        dt = time.time() - t0
        results[tag] = des
        if des["W"] is None:
            record("P3-energy-rows", f"2D {tag} 4×4", "设计程序可行性", "不可行", "可行", "red")
            continue
        W = des["W"]

        def fam(tagname):
            m = 0.0
            for (coef, val, kind, *_t) in des["rows"]:
                if kind == tagname:
                    v = sum(vv * W[f, g] for (f, g), vv in coef.items())
                    m = max(m, abs(v - val))
            return m
        max_e = fam("energy")
        max_r = fam("resid")
        max_f = fam("flux")
        record("P3-energy-rows", f"2D {tag} 4×4（level={des['level']}）",
               "max|能量行残差|（21 对）", f"{max_e:.3e}", "< 1e-8",
               "green" if max_e < 1e-8 else "red")
        record("P3-residual-rows", f"2D {tag} 4×4（level={des['level']}）",
               "max|残差行残差|（P₂, −∫_KλΔp）", f"{max_r:.3e}", "< 1e-8",
               "green" if max_r < 1e-8 else "red")
        record("P3-flux-rows", f"2D {tag} 4×4（level={des['level']}）",
               f"max|通量行残差|（{'P₂' if des['level'] == 'p2' else 'P₁ 降级后'}）",
               f"{max_f:.3e}", f"< 1e-8（层级如实报告）",
               "green" if max_f < 1e-8 else "red")
        condW = np.linalg.cond(W)
        maxW = np.abs(W).max()
        record("F5-practicality", f"2D {tag} 4×4", "cond(W) / max|W| / c*",
               f"cond={condW:.3e}, max|W|={maxW:.3e}, c*={des['cstar']:.4f}, {dt:.1f}s",
               f"cond<{THRESH['F5_cond']}", "green" if condW < THRESH["F5_cond"] else "red")
    return results


def g3_repro_and_rates():
    """复现（完整单项式基）+ 制造解三范数（预测阶先落盘：2/2/2）。"""
    from scipy.linalg import lstsq as sla_lstsq
    print("\n-- 复现与制造解（预测阶: %s）--" % PREDICTED_ORDERS)

    def solve_chain(n, widths, W, G, b_extra=None):
        A = G.T @ W @ G
        b = b_extra if b_extra is not None else None
        sol, *_ = np.linalg.lstsq(A, b, rcond=None)
        return sol, A

    # ---- 1D 周期复现（完整基 1,x,x²） ----
    for n in [4, 8]:
        h = 1.0 / n
        hs = [h] * n
        m = chain1d(hs, periodic=True)
        W = W_anchor_matrix(n, h)
        for coef in ([1, 0, 0], [0, 1, 0], [0, 0, 1]):
            av = np.array([cell_avg_poly1d(coef, m["x"][k], h) for k in range(n)])
            z = m["G"] @ av
            phi = W @ z
            b = m["G"] @ phi              # r(ū_p)
            sol, *_ = np.linalg.lstsq(m["G"].T @ W @ m["G"], b, rcond=None)
            # 周期核=常数：复现比较模常数
            err = np.abs((sol - sol.mean()) - (av - av.mean())).max()
            record("P3-reproduction", f"1D 锚 n={n} p={coef}", "max|ū_h − p̄|",
                   f"{err:.3e}", f"< {THRESH['P3_exact']:.0e}",
                   "green" if err < THRESH["P3_exact"] else "red")

    # ---- 1D 制造解（周期，u=sin 2πx）：L2/能量/通量分开报 ----
    rate_data = {"L2": [], "LA": [], "E": [], "F": []}
    ns = [8, 16, 32, 64, 128]
    K1, K2 = 2 * math.pi, 6 * math.pi      # 两模制造解（非单一特征模）
    ufn = lambda x: math.sin(K1 * x) + 0.3 * math.sin(K2 * x)
    ffn = lambda x: (K1 ** 2) * math.sin(K1 * x) + 0.3 * (K2 ** 2) * math.sin(K2 * x)
    dfn = lambda x: K1 * math.cos(K1 * x) + 0.3 * K2 * math.cos(K2 * x)
    for n in ns:
        h = 1.0 / n
        hs = [h] * n
        m = chain1d(hs, periodic=True)
        W = W_anchor_matrix(n, h)
        A = m["G"].T @ W @ m["G"]
        # b_i = ∫_K f 精确（逐模解析积分）
        b = np.zeros(n)
        for k in range(n):
            a0, a1 = k * h, (k + 1) * h
            b[k] = ((math.cos(K1 * a0) - math.cos(K1 * a1)) / K1
                    + 0.3 * K2 * (math.cos(K2 * a0) - math.cos(K2 * a1)) / K2)
        sol, *_ = np.linalg.lstsq(A, b, rcond=None)
        ubar = np.zeros(n)
        for k in range(n):
            a0, a1 = k * h, (k + 1) * h
            ubar[k] = ((math.cos(K1 * a0) - math.cos(K1 * a1)) / (K1 * h)
                       + 0.3 * (math.cos(K2 * a0) - math.cos(K2 * a1)) / (K2 * h))
        # L2：‖ū_h − u‖（分片常数 vs u，含胞内变化 ⇒ 本征 O(h)，如实报）；L2avg = ‖ū_h − ū(u)‖
        l2 = 0.0
        for k in range(n):
            a0, a1 = k * h, (k + 1) * h
            # ∫_K u 与 ∫_K u²（两模，解析：交叉项 0.6 sin(K1x)sin(K2x) 用积化和差）
            def int_sin(kk, aa, bb):
                return (math.cos(kk * aa) - math.cos(kk * bb)) / kk
            def int_sin2(kk, aa, bb):
                return (bb - aa) / 2 - (math.sin(2 * kk * bb) - math.sin(2 * kk * aa)) / (4 * kk)
            def int_sinsin(k1, k2, aa, bb):
                # ∫ sin(k1 x) sin(k2 x) = ½∫[cos((k1−k2)x) − cos((k1+k2)x)]
                def cint(kk):
                    return 0.0 if abs(kk) < 1e-12 else (math.sin(kk * bb) - math.sin(kk * aa)) / kk
                return 0.5 * (cint(k1 - k2) - cint(k1 + k2))
            int_u = int_sin(K1, a0, a1) + 0.3 * int_sin(K2, a0, a1)
            int_u2 = (int_sin2(K1, a0, a1) + 0.09 * int_sin2(K2, a0, a1)
                      + 0.6 * int_sinsin(K1, K2, a0, a1))
            l2 += h * sol[k] ** 2 - 2 * sol[k] * int_u + int_u2
        l2 = math.sqrt(max(l2, 0.0))
        l2a = float(np.sqrt(h * np.sum((sol - ubar) ** 2)))
        e = sol - ubar
        ener = math.sqrt(max(e @ A @ e, 0.0))
        # 通量：F̂_f(sol) vs −∫_f u' = −u'(x_f)
        z = m["G"] @ sol
        Fh = -(W @ z)
        ex = np.array([-dfn(m["fx"][f]) for f in range(n)])
        flux = float(np.sqrt(np.mean((Fh - ex) ** 2)))
        rate_data["L2"].append(l2)
        rate_data["LA"].append(l2a)
        rate_data["E"].append(ener)
        rate_data["F"].append(flux)
        record("P3-rates", f"1D 锚 n={n}（u=sin2πx+0.3sin6πx）", "L2/L2avg/能量H1/通量RMS",
               f"{l2:.4e} / {l2a:.4e} / {ener:.4e} / {flux:.4e}", "预测 L2avg/能量/通量=2", "n.a.")
    for key, name, pred in [("L2", "L2", 2), ("LA", "L2avg", 2),
                            ("E", "能量H1", 2), ("F", "通量", 2)]:
        ys = rate_data[key]
        rate = -np.polyfit(np.log(ns), np.log(ys), 1)[0]   # rate = −dlog(err)/dlog(n)
        rg = "green" if rate >= THRESH["P3_rate"] else "red"
        record("P3-rates", f"1D 锚 收敛阶（{name}）", f"log-log 收敛率（预测 {pred}）",
               f"{rate:.4f}", f">= {THRESH['P3_rate']}", rg)

    # ---- 荷载求积变异（M-quad）：顶点规则 ⇒ 掉阶显影 ----
    ns2 = [16, 32, 64, 128]
    ys = []
    for n in ns2:
        h = 1.0 / n
        m = chain1d([h] * n, periodic=True)
        W = W_anchor_matrix(n, h)
        A = m["G"].T @ W @ m["G"]
        fvals = np.array([4 * math.pi ** 2 * math.sin(2 * math.pi * (k * h)) for k in range(n)])
        b = h * fvals                                   # 顶点/单点规则（阶不足）
        sol, *_ = np.linalg.lstsq(A, b, rcond=None)
        ubar = np.array([(math.cos(2 * math.pi * k * h) -
                          math.cos(2 * math.pi * (k + 1) * h)) / (2 * math.pi * h)
                         for k in range(n)])
        ys.append(float(np.sqrt(h * np.sum((sol - ubar) ** 2))))
    slope_q = np.polyfit(np.log(ns2), np.log(ys), 1)[0]
    mutlog(f"求积扰动（b_i = h f(x_i) 单点规则）：L2 收敛阶 {slope_q:.3f}（预测掉到 ~1）")
    record("M-quad-mutation", "1D 锚 单点求积", "L2 收敛阶",
           f"{slope_q:.3f}", f"< {THRESH['P3_rate']}（必须红）",
           "red" if slope_q < THRESH["P3_rate"] else "green")

    # ---- 2D（Dirichlet）：完整单项式基复现 + 制造解三范数（设计程序 W） ----
    monos = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    data2d = {"L2": [], "E": [], "F": []}
    ns2d = [4, 6, 8]

    def face_avg_g(mesh, f, fn):
        """ĝ_σ = (1/|σ|)∫_σ g ds（5 点 Gauss，精确到机器零）。"""
        v0, v1, _, _ = mesh.faces[f]
        p0, p1 = mesh.verts[v0], mesh.verts[v1]
        gs = [(-0.906179845938664, 0.236926885056189),
              (-0.538469310105683, 0.478628670499366),
              (0.0, 0.568888888888889),
              (0.538469310105683, 0.478628670499366),
              (0.906179845938664, 0.236926885056189)]
        tot = 0.0
        for t, w in gs:
            x = (1 - t) / 2 * p0[0] + (1 + t) / 2 * p1[0]
            y = (1 - t) / 2 * p0[1] + (1 + t) / 2 * p1[1]
            tot += w * fn(x, y)
        return tot / 2

    for n in ns2d:
        mesh = grid2d(n, n, 0.0, periodic=False)
        des = design_program(mesh, monos, flux_level="p2", two_stage=True)
        if des["W"] is None:
            record("P3-rates", f"2D Cartesian {n}×{n}", "设计程序", "不可行", "可行", "red")
            return
        W = des["W"]
        A = mesh.G.T @ W @ mesh.G
        # 复现：完整单项式基 {1,x,y,x²,xy,y²}
        max_repro = 0.0
        for bi, mo in enumerate(monos):
            av = mesh.cell_avg(mo)
            gvec = np.zeros(mesh.nf)
            for f, (v0, v1, cA, cB) in enumerate(mesh.faces):
                if cB is None:
                    mx, my = mesh.fmid[f]
                    gvec[f] = mx ** mo[0] * my ** mo[1]      # 面上 p 为线性+二次，
                    # 精确面均值：用 5 点 Gauss
                    gvec[f] = face_avg_g(mesh, f, lambda x, y: x ** mo[0] * y ** mo[1])
            dp_lap = mo[0] * (mo[0] - 1) + mo[1] * (mo[1] - 1)   # Δp = const（P₂）
            bvec = np.array([-mesh.lam[k] * dp_lap * mesh.area[k] for k in range(mesh.nc)])
            sol, *_ = np.linalg.lstsq(A, bvec + mesh.G.T @ (W @ gvec), rcond=None)
            err = np.abs(sol - av).max()
            max_repro = max(max_repro, err)
        record("P3-reproduction", f"2D Cartesian {n}×{n}（level={des['level']}）",
               "复现 max|ū_h − p̄|（基 {1,x,y,x²,xy,y²}）", f"{max_repro:.3e}",
               f"< 1e-8", "green" if max_repro < 1e-8 else "red")
        # 制造解 u = sin(2πx)sin(2πy)（Dirichlet ĝ=面均值）
        u = lambda x, y: math.sin(2 * math.pi * x) * math.sin(2 * math.pi * y)
        f = lambda x, y: 8 * math.pi ** 2 * math.sin(2 * math.pi * x) * math.sin(2 * math.pi * y)
        b = np.zeros(mesh.nc)
        for k, poly in enumerate(mesh.cells):
            pts = mesh.verts[poly]
            c = mesh.cent[k]
            tot = 0.0
            for i in range(len(pts)):
                p0, p1 = pts[i], pts[(i + 1) % len(pts)]
                at = 0.5 * abs(cross2(p1 - c, p0 - c))
                mids = [(c + p0) / 2, (c + p1) / 2, (p0 + p1) / 2]
                tot += at / 3 * sum(f(x, y) for x, y in mids)
            b[k] = tot
        gvec = np.zeros(mesh.nf)
        for fi, (v0, v1, cA, cB) in enumerate(mesh.faces):
            if cB is None:
                gvec[fi] = face_avg_g(mesh, fi, u)
        sol, *_ = np.linalg.lstsq(A, b + mesh.G.T @ (W @ gvec), rcond=None)
        # ū(u) 精确（矩形胞解析）：∫sin = [−cos/2π]，∫sin² = [x/2 − sin/4π]
        hx = 1.0 / n
        ubar = np.zeros(mesh.nc)
        for k in range(mesh.nc):
            i, j = k // n, k % n
            x0, x1 = i * hx, (i + 1) * hx
            y0, y1 = j * hx, (j + 1) * hx
            ix = (math.cos(2 * math.pi * x0) - math.cos(2 * math.pi * x1)) / (2 * math.pi)
            iy = (math.cos(2 * math.pi * y0) - math.cos(2 * math.pi * y1)) / (2 * math.pi)
            ubar[k] = ix * iy / (hx * hx)
        # L2：Σ_K [ū²|K| − 2ū∫u + ∫u²]（矩形解析）
        l2sq = 0.0
        for k in range(mesh.nc):
            i, j = k // n, k % n
            x0, x1 = i * hx, (i + 1) * hx
            y0, y1 = j * hx, (j + 1) * hx
            ix = (math.cos(2 * math.pi * x0) - math.cos(2 * math.pi * x1)) / (2 * math.pi)
            iy = (math.cos(2 * math.pi * y0) - math.cos(2 * math.pi * y1)) / (2 * math.pi)
            int_u = ix * iy
            sx = hx / 2 - (math.sin(4 * math.pi * x1) - math.sin(4 * math.pi * x0)) / (8 * math.pi)
            sy = hx / 2 - (math.sin(4 * math.pi * y1) - math.sin(4 * math.pi * y0)) / (8 * math.pi)
            l2sq += sol[k] ** 2 * hx * hx - 2 * sol[k] * int_u + sx * sy
        l2 = math.sqrt(max(l2sq, 0.0))
        e = sol - ubar
        ener = float(np.sqrt(max(e @ A @ e, 0.0)))
        z = mesh.G @ sol
        Fh = -(W @ z)
        ex = np.zeros(mesh.nf)
        for fidx, (v0, v1, cA, cB) in enumerate(mesh.faces):
            mx, my = mesh.fmid[fidx]
            gx = 2 * math.pi * math.cos(2 * math.pi * mx) * math.sin(2 * math.pi * my)
            gy = 2 * math.pi * math.sin(2 * math.pi * mx) * math.cos(2 * math.pi * my)
            ex[fidx] = -(gx * mesh.fperp[fidx][0] + gy * mesh.fperp[fidx][1])
        flux = float(np.sqrt(np.mean((Fh - ex) ** 2)))
        data2d["L2"].append(l2)
        data2d["E"].append(ener)
        data2d["F"].append(flux)
        record("P3-rates", f"2D Cartesian {n}×{n}（level={des['level']}）", "L2/能量/通量",
               f"{l2:.4e} / {ener:.4e} / {flux:.4e}", "预测阶 2/2/2", "n.a.")
    if len(ns2d) >= 3:
        for key, name in [("L2", "L2"), ("E", "能量H1"), ("F", "通量")]:
            slope = np.polyfit(np.log(ns2d), np.log(data2d[key]), 1)[0]
            rg = "green" if slope >= THRESH["P3_rate"] else "red"
            record("P3-rates", f"2D Cartesian 收敛阶（{name}）", "log-log 斜率（预测 2）",
                   f"{slope:.4f}", f">= {THRESH['P3_rate']}", rg)


def g3_boundary():
    """Dirichlet 单侧闭合：ĝ 面平均、边界反应通量可读、全局平衡；F8 边界行层级。
    行组：能量行（强制）+ 残差行 P₂ + 通量行（P₂→P₁ 自适应），lstsq 最小范数解。"""
    print("\n-- Dirichlet 边界闭合（1D 链，设计行组 lstsq）--")
    for n in [4, 8]:
        h = 1.0 / n
        hs = [h] * n
        m = chain1d(hs, periodic=False)
        nf = m["nf"]
        pairs = [(f, g) for f in range(nf) for g in range(f, nf) if abs(f - g) <= 2]
        polys = [[1.0, 0, 0], [0, 1.0, 0], [0, 0, 1.0]]
        z = np.zeros((nf, 3))
        frhs = np.zeros((nf, 3))
        for bi, coef in enumerate(polys):
            av = np.array([cell_avg_poly1d(coef, m["x"][k], h) for k in range(n)])
            gvec = np.zeros(nf)
            gvec[0] = poly_at(coef, 0.0)
            gvec[-1] = poly_at(coef, 1.0)
            z[:, bi] = m["G"] @ av - gvec
            # Wz 行 RHS：内部 = +p'(x_f)；边界 = −∫∇p·n_out = +p'(0) / −p'(1)
            frhs[0, bi] = poly_d1_at(coef, 0.0)
            frhs[-1, bi] = -poly_d1_at(coef, 1.0)
            for f in range(1, nf - 1):
                frhs[f, bi] = poly_d1_at(coef, m["fx"][f])
        erhs = np.zeros((3, 3))
        for a in range(3):
            for b in range(3):
                dfa = poly_d1(polys[a])
                dfb = poly_d1(polys[b])
                erhs[a, b] = dfa[0] * dfb[0] + (dfa[0] * dfb[1] + dfa[1] * dfb[0]) / 2 \
                    + dfa[1] * dfb[1] / 3

        def build(level):
            rows = []
            for a in range(3):
                for b in range(a, 3):
                    coef = {}
                    for (f, g) in pairs:
                        v = z[f, a] * z[g, b] + (z[g, a] * z[f, b] if f != g else 0.0)
                        coef[(f, g)] = coef.get((f, g), 0.0) + v
                    rows.append((coef, erhs[a, b]))
            # 残差行 P₂
            for K in range(n):
                for bi in range(3):
                    coef = {}
                    for (ff, g) in pairs:
                        s = 0.0
                        for sig in range(nf):
                            a_, b_ = (sig - 1) % n, sig
                            eps = 0.0
                            if sig < nf - 1:
                                if sig == K or (sig - 1) % n == K:
                                    pass
                            # ε_{Kσ}：面 sig 连接 (sig−1, sig)（含边界面 0, nf−1）
                            if sig == 0:
                                eps = 1.0 if K == 0 else 0.0
                            elif sig == nf - 1:
                                eps = 1.0 if K == n - 1 else 0.0
                            else:
                                eps = (1.0 if K == sig - 1 else 0.0) + (-1.0 if K == sig else 0.0)
                            sgnv = m["sgn"][sig]
                            if eps == 0.0:
                                continue
                            if ff == sig:
                                s += eps * sgnv * z[g, bi]
                            elif g == sig:
                                s += eps * sgnv * z[ff, bi]
                        if abs(s) > 0:
                            coef[(ff, g)] = coef.get((ff, g), 0.0) + s
                    rows.append((coef, -2.0 * h))   # p=x²: −∫_K λΔp = 2h×...见下
            return rows

        # 残差行 RHS 要按 bi 走：修正（p=1,x 为 0；p=x² 为 2h）
        def build2(level):
            rows = []
            for a in range(3):
                for b in range(a, 3):
                    coef = {}
                    for (f, g) in pairs:
                        v = z[f, a] * z[g, b] + (z[g, a] * z[f, b] if f != g else 0.0)
                        coef[(f, g)] = coef.get((f, g), 0.0) + v
                    rows.append((coef, erhs[a, b]))
            for K in range(n):
                for bi in range(3):
                    coef = {}
                    for (ff, g) in pairs:
                        s = 0.0
                        for sig in range(nf):
                            if sig == 0:
                                eps = 1.0 if K == 0 else 0.0
                            elif sig == nf - 1:
                                eps = 1.0 if K == n - 1 else 0.0
                            else:
                                eps = (1.0 if K == sig - 1 else 0.0) + (-1.0 if K == sig else 0.0)
                            sgnv = m["sgn"][sig]
                            if eps == 0.0:
                                continue
                            if ff == sig:
                                s += eps * sgnv * z[g, bi]
                            elif g == sig:
                                s += eps * sgnv * z[ff, bi]
                        if abs(s) > 0:
                            coef[(ff, g)] = coef.get((ff, g), 0.0) + s
                    dp_lap = 2.0 if bi == 2 else 0.0
                    rows.append((coef, -dp_lap * h))   # 残差行 RHS = −∫_K λΔp = −Δp·h
            nlev = 3 if level == "p2" else 2
            for f in range(nf):
                for bi in range(nlev):
                    coef = {}
                    for (ff, g) in pairs:
                        if ff == f:
                            coef[(ff, g)] = coef.get((ff, g), 0.0) + z[g, bi]
                        elif g == f:
                            coef[(ff, g)] = coef.get((ff, g), 0.0) + z[ff, bi]
                    rows.append((coef, frhs[f, bi]))
            return rows

        level = "p2"
        rows = build2("p2")
        A = np.zeros((len(rows), nf * nf))
        rhs = np.zeros(len(rows))
        for r, (coef, val) in enumerate(rows):
            for (f, g), v in coef.items():
                A[r, f * nf + g] += v
            rhs[r] = val
        sol, *_ = np.linalg.lstsq(A, rhs, rcond=None)
        resid = float(np.abs(A @ sol - rhs).max())
        if resid > 1e-9:
            level = "p1"
            rows = build2("p1")
            A = np.zeros((len(rows), nf * nf))
            rhs = np.zeros(len(rows))
            for r, (coef, val) in enumerate(rows):
                for (f, g), v in coef.items():
                    A[r, f * nf + g] += v
                rhs[r] = val
            sol, *_ = np.linalg.lstsq(A, rhs, rcond=None)
            resid = float(np.abs(A @ sol - rhs).max())
        if resid > 1e-9:
            record("P3-boundary", f"1D Dirichlet n={n}", "边界行设计行组",
                   f"不可行（resid {resid:.2e}）", "可行", "red")
            continue
        W = sol.reshape(nf, nf)
        W = W + W.T - np.diag(np.diag(W))    # pair 变量对称补全
        record("P3-boundary", f"1D Dirichlet n={n}", "设计行组层级（能量/残差/通量）",
               f"level={level}（行残差 {resid:.1e}）", "如实报告", "n.a.")
        # 复现：p = x²（ĝ = p 面值）
        coef = [0, 0, 1.0]
        av = np.array([cell_avg_poly1d(coef, m["x"][k], h) for k in range(n)])
        gvec = np.zeros(nf)
        gvec[0] = poly_at(coef, 0.0)
        gvec[-1] = poly_at(coef, 1.0)
        zp = m["G"] @ av - gvec
        phi = W @ zp
        A = m["G"].T @ W @ m["G"]
        bvec = np.array([-2.0 * h] * n)   # b=∫f，f=−Δp=−2 ⇒ −2h（Λ=1, p=x²）
        sol2, *_ = np.linalg.lstsq(A, bvec + m["G"].T @ (W @ gvec), rcond=None)
        err = np.abs(sol2 - av).max()
        record("P3-boundary", f"1D Dirichlet n={n}（level={level}）", "复现 p=x² max|ū−p̄|",
               f"{err:.3e}", "< 1e-8", "green" if err < 1e-8 else "red")
        # 边界反应通量可读：F̂ = sgn·φ，期望 = −∫∇p·n_out = +p'(0)=0 / −p'(1)=−2
        F0 = m["sgn"][0] * phi[0]
        Fn = m["sgn"][-1] * phi[-1]
        record("P3-boundary", f"1D Dirichlet n={n}", "边界反应通量（F̂_0,F̂_n）",
               f"({F0:+.6f}, {Fn:+.6f}) vs (0, −2)", "单侧显式可读",
               "green" if abs(F0 - 0) < 1e-8 and abs(Fn + 2) < 1e-8 else "red")
        # 全局平衡 Σb = Σ_∂ εF̂
        bal_lhs = bvec.sum()
        bal_rhs = m["epsA"][0] * F0 + m["epsA"][-1] * Fn
        record("P3-boundary", f"1D Dirichlet n={n}", "全局平衡 |Σb − Σ∂ εF̂|",
               f"{abs(bal_lhs - bal_rhs):.3e}", "< 1e-8",
               "green" if abs(bal_lhs - bal_rhs) < 1e-8 else "red")


def g3():
    print("=" * 78)
    print("G3 · 一致性分层（能量/通量/残差/复现/荷载边界/制造解）")
    print("=" * 78)
    g3_rows_1d()
    g3_f4()
    g3_design2d()
    g3_boundary()
    g3_repro_and_rates()
    print("G3 done.\n")


# ==========================================================================
# G4 —— 变异矩阵
# ==========================================================================
def g4():
    print("=" * 78)
    print("G4 · 变异（每条断言先在改坏变体上见红）")
    print("=" * 78)
    from fractions import Fraction as Frac
    # M1/M2 能量行缺口：逐胞对账 op1-hunt §5 闭式（p=x², p″=2, Λ=1）
    # 逐胞恒等式：∫_{cell i}p'q' = h[D₁uD₁v + (h²/12)D₂uD₂v]；两点求积 c₂=0、变异 c₂=1/4。
    # 每胞缺口 = h³(c₂−1/12)(p″)²：M1 退纯对角两点 ⇒ 与 op1-hunt「(h³/6)(p″)²/胞」逐位。
    n = 8
    h = 1.0 / n
    hs = [h] * n
    m = chain1d(hs, periodic=True)
    coef = [0, 0, 1.0]                                # p = x²
    av = np.array([cell_avg_poly1d(coef, m["x"][k], h) for k in range(n)])

    def per_cell_gap(c2):
        """Σ_i [两点/曲率形式能量 − ∫_{cell i}p'²]（p=x²）。"""
        tot = 0.0
        def zc(f):   # 覆盖像面跳跃
            return cell_avg_poly1d(coef, f * h + h / 2, h) - cell_avg_poly1d(coef, f * h - h / 2, h)
        for i in range(n):
            jm = zc(i)                                # j_{i-1/2}
            jp = zc(i + 1)                            # j_{i+1/2}
            form = (1 / (4 * h)) * (jm + jp) ** 2 + (c2 / h) * (jp - jm) ** 2
            exact = 4 * m["x"][i] ** 2 * h + h ** 3 / 3   # ∫_{cell i} 4x² dx = 4x_i²h + h³/3
            tot += form - exact
        return tot

    gap1 = per_cell_gap(0.0)          # M1：两点求积（c₂=0，纯对角两点）
    closed1 = n * (h ** 3) * (0.0 - 1.0 / 12.0) * 4.0   # h³(c₂−1/12)(p″)²·n = −(h³/6)(p″)²·n
    record("M1-mutation", f"1D n={n} p=x²（两点求积 c₂=0）", "逐胞能量缺口 vs 闭式 h³(c₂−1/12)(p″)²·n",
           f"{gap1:.9f} vs {closed1:.9f}", "缺口非零且与 op1-hunt 闭式逐位（|·|=(h³/6)(p″)²·n）",
           "green" if abs(gap1 - closed1) < 1e-12 and abs(gap1) > 1e-12 else "red")
    mutlog(f"M1 两点求积(c₂=0)：逐胞缺口 {gap1:.9f}（闭式 {closed1:.9f}）——F1 见红，指对面-面交叉项")

    gap2 = per_cell_gap(1.0 / 4.0)    # M2：1/12 → 1/4
    closed2 = n * (h ** 3) * (1.0 / 4.0 - 1.0 / 12.0) * 4.0
    record("M2-mutation", f"1D n={n} p=x²（1/12→1/4）", "逐胞能量缺口 vs 闭式 h³(c₂−1/12)(p″)²·n",
           f"{gap2:.9f} vs {closed2:.9f}", "缺口非零且对账（反号对账 M1）",
           "green" if abs(gap2 - closed2) < 1e-12 and abs(gap2) > 1e-12 else "red")
    mutlog(f"M2 1/12→1/4：逐胞缺口 {gap2:.9f}（闭式 {closed2:.9f}）——F1 见红")

    # 变异后的面跳跃矩阵版（辅助对账）：M1' = anchor 对角化，能量行缺口（全局口径，如实记账）
    Wd = np.diag(np.diag(W_anchor_matrix(n, h)))
    z = m["G"] @ av
    gap_glob = float(z @ Wd @ z - 4.0 / 3.0)
    record("M1-mutation", f"1D n={n} p=x²（anchor 对角化）", "全局 z^T W_diag z − ∫p'²",
           f"{gap_glob:.9f}", "≠ 0（红）", "red" if abs(gap_glob) > 1e-12 else "green")
    mutlog(f"M1' anchor 对角化全局缺口 {gap_glob:.9f}（口径含环面边界，与逐胞闭式分开记账）")

    # M3 / M5 已在 G1 记录（ε 翻号 / 边界单侧项），此处复核 M3 于 1D
    W = W_anchor_matrix(n, h)
    A = m["G"].T @ W @ m["G"]
    Fh = -(W @ (m["G"] @ av))
    r = m["G"].T @ (W @ (m["G"] @ av))
    D = -m["G"]  # 内部（周期）：D = −G
    Dm = D.copy()
    Dm[0, :] *= -1
    resid_m3 = np.abs(r - Dm.T @ Fh).max()
    record("M3-mutation", f"1D n={n} ε翻号 面0", "max|r − D^T F̂|",
           f"{resid_m3:.3e}", "> 0（必须红）", "red" if resid_m3 > 1e-12 else "green")
    mutlog(f"M3 ε翻号（1D 面0）：max|r−D^TF̂| = {resid_m3:.3e} ——P1 见红")

    # M5：边界单侧项去掉（Dirichlet 链：ĝ 贡献不入荷载侧）⇒ 复现红
    import cvxpy as cp  # noqa
    n = 4
    h = 1.0 / n
    m = chain1d([h] * n, periodic=False)
    nf = m["nf"]
    W = W_anchor_matrix(nf, h)   # 锚（含边界面行）
    coef = [0, 0, 1.0]
    av = np.array([cell_avg_poly1d(coef, m["x"][k], h) for k in range(n)])
    gvec = np.zeros(nf)
    gvec[0] = poly_at(coef, 0.0)
    gvec[-1] = poly_at(coef, 1.0)
    A = m["G"].T @ W @ m["G"]
    bvec = np.array([-2 * h] * n)
    sol_bad, *_ = np.linalg.lstsq(A, bvec, rcond=None)              # M5：ĝ 不入荷载
    sol_ok, *_ = np.linalg.lstsq(A, bvec + m["G"].T @ (W @ gvec), rcond=None)
    err_bad = np.abs(sol_bad - av).max()
    err_ok = np.abs(sol_ok - av).max()
    record("M5-mutation", f"1D Dirichlet n={n} ĝ 不入荷载", "复现 max|ū−p̄|",
           f"{err_bad:.3e}（正确闭合 {err_ok:.3e}）", "> 1e-3（必须红）",
           "red" if err_bad > 1e-3 else "green")
    mutlog(f"M5 边界 ĝ 不入荷载：复现误差 {err_bad:.3e}（正确 {err_ok:.3e}）——边界闭合见红")

    # M6：两阶段 → 纯 min-norm（去 max c*）⇒ c 崩 / 高频放大
    mesh = grid2d(4, 4, 0.1, periodic=False)
    monos = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    des2 = design_program(mesh, monos, flux_level="p2", two_stage=True)
    des6 = design_program(mesh, monos, flux_level="p2", two_stage=False)
    if des2["W"] is not None and des6["W"] is not None:
        def c_of(W, wref):
            Ar = mesh.G.T @ np.diag(wref) @ mesh.G
            A = mesh.G.T @ W @ mesh.G
            Q = np.linalg.svd(mesh.G.T)[0][:, :mesh.nc - 1]  # 近似均值零
            from scipy.linalg import null_space, eigh
            Q = null_space(np.ones((1, mesh.nc)))
            try:
                ge = eigh(Q.T @ A @ Q, Q.T @ Ar @ Q, eigvals_only=True)
                return float(ge.min())
            except Exception:
                return float("nan")
        c2 = c_of(des2["W"], des2["wref"])
        c6 = c_of(des6["W"], des6["wref"])
        cond2 = np.linalg.cond(des2["W"])
        cond6 = np.linalg.cond(des6["W"])
        mutlog(f"M6 去 max c*（纯 min-norm）：c={c6:.4f} vs 两阶段 c={c2:.4f}；"
               f"cond(W)={cond6:.2e} vs {cond2:.2e}")
        record("M6-mutation", "2D pert 4×4", "c（min-norm）vs c*（两阶段）",
               f"{c6:.4f} vs {c2:.4f}；cond {cond6:.2e} vs {cond2:.2e}",
               "min-norm c 显著更小或 cond 更大（红）",
               "red" if (c6 < 0.5 * c2 or cond6 > 10 * cond2) else "green")
    print("G4 done.\n")


# ==========================================================================
# 落盘
# ==========================================================================
def dump():
    # 统计以 CSV 全量为准（分段跑累计）
    rows = []
    if os.path.exists(CSV_PATH):
        with open(CSV_PATH) as f:
            rows = list(csv.DictReader(f))
    reds = [r for r in rows if r["red_green"] == "red"]
    greens = [r for r in rows if r["red_green"] == "green"]
    with open(FIND_PATH, "w") as f:
        f.write("# wex-1 NUM 验证 findings\n\n")
        f.write(f"预测阶（跑前落盘 PREDICTED_ORDERS.md）：{PREDICTED_ORDERS}\n\n")
        f.write("## 变异日志\n")
        for line in MUT_LOG:
            f.write(f"- {line}\n")
        f.write("\n## 全量记账（results.csv 同步）\n\n")
        f.write("| check | experiment | metric | value | threshold | R/G |\n|---|---|---|---|---|---|\n")
        for row in rows:
            f.write("| {check} | {experiment} | {metric} | {value} | {threshold} | {red_green} |\n"
                    .format(**{k: str(v).replace("|", "/") for k, v in row.items()}))
        f.write(f"\n统计：green={len(greens)} red={len(reds)} total={len(rows)}\n")
    verdict = {
        "candidate": "wex-1",
        "stage": "NUM",
        "predicted_orders": PREDICTED_ORDERS,
        "n_green": len(greens),
        "n_red": len(reds),
        "reds": [{"check": r["check"], "experiment": r["experiment"],
                  "metric": r["metric"], "value": str(r["value"])} for r in reds],
    }
    with open(VERDICT_PATH, "w") as f:
        json.dump(verdict, f, ensure_ascii=False, indent=2)
    print(f"\n落盘：{CSV_PATH}\n      {FIND_PATH}\n      {VERDICT_PATH}")
    print(f"统计：green={len(greens)} red={len(reds)} total={len(ROWS)}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("stage", nargs="?", default="all",
                    choices=["all", "g1", "g2", "g3", "g4"])
    args = ap.parse_args()
    t0 = time.time()
    if args.stage in ("all", "g1"):
        g1()
    if args.stage in ("all", "g2"):
        g2()
    if args.stage in ("all", "g3"):
        g3()
    if args.stage in ("all", "g4"):
        g4()
    dump()
    print(f"总用时 {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
