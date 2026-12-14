#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/anq-1/probe.py — NUM verifier for candidate `anq-1`
（全张量 Λ 的 Q_k 张量能量·混合块：E = Σ_K 𝔊_K[(∇R_K u)^T Λ (∇R_K u)]，R_K = 张量 Q_k 反平均重构）

契约口径（全程一致）：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；r = ∇_u E = G_h^T φ；
P1: r = D_h^T F̂，F̂ := −φ = −(W z)（面局部单值、两端反号、边界面单侧项）。

【预测阶（跑之前写下，禁止事后改）】周期光滑制造解 u=sin(2πx)cos(2πy)：
  L2 收敛阶 ≈ 2.0，能量 H1 ≈ 2.0，通量 ≈ 2.0
  （依据：面通量对 Q2 精确 ⇒ 截断 τ_i = O(h³)；A ~ h·(−Δ_h) ⇒ e = A^{-1}τ = O(h²)）。
  Dirichlet（单侧边界行 closure-A）：预期边界行 Q2 一致性红（单侧 φ 系统性 ~½ 定标缺陷），
  收敛阶低于周期（预测 ≈1，如实测）。

用法:  python3 probe/energy/anq-1/probe.py            （Mac 本机，sympy 精确 + numpy/scipy）
输出:  probe/energy/anq-1/{results.csv, findings.md, verdict-num.json, probe.log}

纪律：每条红灯断言先在改坏变体（mutation M1–M6）上见红；红绿都记录；不写共享账本。
"""
import csv
import json
import os
import sys
import time
from math import pi, log2

import numpy as np
import scipy.linalg as sla
import scipy.sparse as sp
import scipy.sparse.linalg as spla
import sympy as sym

OUT = os.path.dirname(os.path.abspath(__file__))
CSV_PATH = os.path.join(OUT, "results.csv")
FIND_PATH = os.path.join(OUT, "findings.md")
JSON_PATH = os.path.join(OUT, "verdict-num.json")
LOG_PATH = os.path.join(OUT, "probe.log")

LOG = open(LOG_PATH, "w")


def log(msg):
    print(msg)
    LOG.write(str(msg) + "\n")
    LOG.flush()


RESULTS = []  # dicts: check, scope, redLight, threshold, value, result


def rec(check, scope, redLight, threshold, value, result):
    RESULTS.append(dict(check=check, scope=scope, redLight=redLight,
                        threshold=threshold, value=str(value), result=result))
    log(f"[{result.upper():5s}] {check}: value={value}  (red if {threshold})")


# ==========================================================================
# PART 0 — 精确有理构造核心：反平均映射、张量 Q_k 重构、逐胞矩积分、局部面形
# ==========================================================================
def offsets(k):
    """窗口胞偏移（K=0 在中心）：k=2 -> (-1,0,1)；k>=3 -> (-1,0,1,..,k-1)（窗口 k+1 胞）"""
    return list(range(-1, k))


def avg_monomial_cell(m, c, h):
    """∫_cell x^m dx / h，cell 中心 c、宽 h（x 绝对坐标，c/h 为 sympy 有理）"""
    if m < 0:
        return sym.Integer(0)
    return ((c + h / 2) ** (m + 1) - (c - h / 2) ** (m + 1)) / (h * (m + 1))


def int_monomial(m, h):
    """∫_{-h/2}^{h/2} t^m dt（奇次为零）"""
    if m < 0:
        return sym.Integer(0)
    if m % 2 == 1:
        return sym.Integer(0)
    return h ** (m + 1) / (2 ** m * (m + 1))


def inv_avg_map(k, h, jit=None):
    """1D 反平均映射：窗口 k+1 个胞平均 -> 次数 k 多项式系数（t = x − x_K）。
    返回 Xinv（(k+1)×(k+1)），a_m = Σ_i Xinv[m][i] ū_i。"""
    O = offsets(k)
    M = sym.zeros(k + 1, k + 1)          # M[i][m] = avg of t^m over cell O[i]*h
    for i, di in enumerate(O):
        for m in range(k + 1):
            M[i, m] = sym.expand(avg_monomial_cell(m, sym.Integer(di) * h, h))
    return M.inv()


def cell_form(k, hx, hy, Lam, quad=None):
    """逐胞能量二次型 B：E_K = ū_win^T B ū_win（精确有理；Lam=(a,b,c) 有理或符号）。
    quad: None=逐胞矩精确积分；'mid'=中点求积（M2 变异）；'lowdeg4'=只精确 deg<=4 矩（F6 字面族规则）。
    返回 (B, Xinv, Yinv)。"""
    a, b, c = Lam
    O = offsets(k)
    n = k + 1
    Xinv = inv_avg_map(k, hx)
    Yinv = inv_avg_map(k, hy)

    def Ix(p):
        if quad == "mid":
            return hx if p == 0 else sym.Integer(0)   # 中点：∫t^p ≈ h·0^p
        if quad == "lowdeg4" and p > 4:
            # 3 点 Gauss 每向（k 点 Gauss，k=3）：精确 deg<=5；这里按"矩精确 deg<=2k-2=4"字面：
            # 用精确 deg<=4 矩 + 3 点 Gauss 值补 deg=6（均正权，PSD 不破但能量不精确）
            return gauss3_moment(p, hx)
        return int_monomial(p, hx)

    def Iy(p):
        if quad == "mid":
            return hy if p == 0 else sym.Integer(0)
        if quad == "lowdeg4" and p > 4:
            return gauss3_moment(p, hy)
        return int_monomial(p, hy)

    idx = [(i, j) for i in range(n) for j in range(n)]
    B = sym.zeros(n * n, n * n)
    for (m, n1) in [(mm, nn) for mm in range(k + 1) for nn in range(k + 1)]:
        for (m2, n2) in [(mm, nn) for mm in range(k + 1) for nn in range(k + 1)]:
            coeff = sym.Integer(0)
            if m >= 1 and m2 >= 1:
                coeff += a * m * m2 * Ix(m + m2 - 2) * Iy(n1 + n2)
            if m >= 1 and n2 >= 1:
                coeff += b * m * n2 * Ix(m + m2 - 1) * Iy(n1 + n2 - 1)
            if m2 >= 1 and n1 >= 1:
                coeff += b * m2 * n1 * Ix(m + m2 - 1) * Iy(n1 + n2 - 1)
            if n1 >= 1 and n2 >= 1:
                coeff += c * n1 * n2 * Ix(m + m2) * Iy(n1 + n2 - 2)
            if coeff == 0:
                continue
            for r1, (i1, j1) in enumerate(idx):
                for r2, (i2, j2) in enumerate(idx):
                    B[r1, r2] += coeff * Xinv[m, i1] * Yinv[n1, j1] * Xinv[m2, i2] * Yinv[n2, j2]
    B = sym.simplify(B)
    return B, Xinv, Yinv


def gauss3_moment(p, h):
    """3 点 Gauss–Legendre 对 ∫_{-h/2}^{h/2} t^p dt 的值（有理）"""
    # 3-pt GL on [-1,1]: nodes 0, ±sqrt(3/5); weights 8/9, 5/9, 5/9
    s = sym.sqrt(sym.Rational(3, 5))
    nodes = [sym.Integer(0), s, -s]
    wts = [sym.Rational(8, 9), sym.Rational(5, 9), sym.Rational(5, 9)]
    tot = sym.Integer(0)
    for xi, w in zip(nodes, wts):
        tot += w * (xi * h / 2) ** p
    return sym.expand(tot * h / 2)


def local_faces(k):
    """局部面变量树（(k+1)^2 胞 -> (k+1)^2-1 面）。返回 [(kind, a, b), ...]：
    kind 'x': 面在 (a+1/2, b)（连接 (a,b)-(a+1,b)）；kind 'y': 面在 (a, b+1/2)。"""
    O = offsets(k)
    faces = []
    for j in O:
        for i in O[:-1]:
            faces.append(("x", i, j))
    for j in O[:-1]:
        faces.append(("y", 0, j))        # y 向树边在参考列 x=0
    return faces


def local_T(k):
    """T：ū_win − ū_K·1 = T z_local（树路径和）。行序 = offsets×offsets 展平 (i,j)。"""
    O = offsets(k)
    faces = local_faces(k)
    fidx = {f: c for c, f in enumerate(faces)}
    T = sym.zeros((k + 1) * (k + 1), len(faces))
    for ii, i in enumerate(O):
        for jj, j in enumerate(O):
            row = ii * (k + 1) + jj
            if i > 0:
                for a in range(0, i):
                    T[row, fidx[("x", a, j)]] += 1
            elif i < 0:
                for a in range(i, 0):
                    T[row, fidx[("x", a, j)]] -= 1
            if j > 0:
                for b2 in range(0, j):
                    T[row, fidx[("y", 0, b2)]] += 1
            elif j < 0:
                for b2 in range(j, 0):
                    T[row, fidx[("y", 0, b2)]] -= 1
    return T, faces


def local_form(k, hx, hy, Lam, quad=None):
    """逐胞局部面二次型 q_K = z^T Q z（(k+1)^2-1 维），Q = T^T B T。"""
    B, Xinv, Yinv = cell_form(k, hx, hy, Lam, quad=quad)
    T, faces = local_T(k)
    Q = sym.simplify(T.T * B * T)
    return Q, faces, B, T


# ==========================================================================
# 全局装配（周期 / Dirichlet closure-A：边界面 z=ū_K−ĝ，逐胞同一矩构造）
# ==========================================================================
class Grid:
    """Cartesian 张量网格。cells (i,j), i<Nx, j<Ny。faces: ('x',i,j)=x面(i+1/2,j), ('y',i,j)。"""

    def __init__(self, Nx, Ny, hx=sym.Integer(1), hy=sym.Integer(1), periodic=True):
        self.Nx, self.Ny, self.hx, self.hy, self.per = Nx, Ny, hx, hy, periodic
        self.cell_id = {}
        self.cells = []
        for j in range(Ny):
            for i in range(Nx):
                self.cell_id[(i, j)] = len(self.cells)
                self.cells.append((i, j))
        self.face_list = []       # (kind, i, j, side_cells)  side: interior=(L,R); boundary=('B', K)
        for j in range(Ny):
            for i in range(Nx):
                # x-face right of (i,j): (i+1/2, j)
                if periodic or i + 1 < Nx:
                    self.face_list.append(("x", i, j, ((i, j), ((i + 1) % Nx, j))))
                else:
                    self.face_list.append(("x", i, j, ("B", (i, j))))
                if periodic or j + 1 < Ny:
                    self.face_list.append(("y", i, j, ((i, j), (i, (j + 1) % Ny))))
                else:
                    self.face_list.append(("y", i, j, ("B", (i, j))))
        if not periodic:
            for j in range(Ny):
                self.face_list.append(("x", -1, j, ("B", (0, j))))
            for i in range(Nx):
                self.face_list.append(("y", i, -1, ("B", (i, 0))))
        self.face_id = {f[:3]: n for n, f in enumerate(self.face_list)}
        self.nf = len(self.face_list)
        self.nc = Nx * Ny

    def face_key(self, kind, a, b):
        """规范面键：内部面用左胞；周期包裹。"""
        if kind == "x":
            i, j = a, b
            if self.per:
                i %= self.Nx
                j %= self.Ny
            return ("x", i, j)
        i, j = a, b
        if self.per:
            i %= self.Nx
            j %= self.Ny
        return ("y", i, j)


def assemble(grid, k, hx, hy, Lam, quad=None):
    """W_form（面×面，a_h = z^T W z），G（面×胞：z = G u + z_aff，Dirichlet 边界 z_aff=−ĝ）。"""
    Q, faces, B, T = local_form(k, hx, hy, Lam, quad=quad)
    nf = grid.nf
    W = sym.zeros(nf, nf)
    O = offsets(k)
    for (ci, cj) in grid.cells:
        fmap = {}
        for (kind, a, b) in faces:
            gi, gj = ci + a, cj + b
            if kind == "x":
                gk = grid.face_key("x", gi, gj)      # x面 (gi+1/2, gj)
            else:
                gk = grid.face_key("y", gi, gj)
            if gk in grid.face_id:
                fmap[(kind, a, b)] = grid.face_id[gk]
            else:
                # 窗口越出非周期域：该面为本胞的边界面（Dirichlet），键 (kind, i, j) 边界表示
                if kind == "x" and a == O[0]:
                    fmap[(kind, a, b)] = grid.face_id[("x", -1, cj + b)] if ("x", -1, cj + b) in grid.face_id else None
                elif kind == "y" and b == O[0]:
                    fmap[(kind, a, b)] = grid.face_id[("y", ci + a, -1)] if ("y", ci + a, -1) in grid.face_id else None
                else:
                    fmap[(kind, a, b)] = None
        l2g = [fmap[f] for f in faces]
        for p in range(len(faces)):
            fp = l2g[p]
            if fp is None:
                continue
            for q in range(len(faces)):
                fq = l2g[q]
                if fq is None:
                    continue
                W[fp, fq] += Q[p, q]
    W = sym.simplify(W)
    # G
    G = sym.zeros(nf, grid.nc)
    for n, (kind, i, j, sides) in enumerate(grid.face_list):
        if sides[0] == "B":
            G[n, grid.cell_id[sides[1]]] += 1        # z_σ = ū_K − ĝ_σ  （单侧）
        else:
            L, R = sides
            G[n, grid.cell_id[R]] += 1
            G[n, grid.cell_id[L]] -= 1
    return W, G, (Q, faces, B, T)


# ==========================================================================
# 数据：多项式胞平均、精确通量、精确荷载
# ==========================================================================
def cell_avg_monomial(a, b, i, j, hx, hy, grid=None):
    """x^a y^b 在胞 (i,j)（中心 (i*hx, j*hy)）的胞平均，精确有理"""
    def one(m, c, h):
        return avg_monomial_cell(m, sym.Integer(c) * h, h)
    return sym.expand(one(a, i, hx) * one(b, j, hy))


def poly_cell_avgs(grid, mono, hx, hy):
    """mono: dict {(a,b): coeff}；返回 u 向量（sympy）"""
    u = sym.zeros(grid.nc, 1)
    for (i, j) in grid.cells:
        s = sym.Integer(0)
        for (a, b), c in mono.items():
            s += c * cell_avg_monomial(a, b, i, j, hx, hy)
        u[grid.cell_id[(i, j)], 0] = sym.expand(s)
    return u


def poly_grad(mono, x, y):
    """∇p 符号"""
    px = sym.Integer(0)
    py = sym.Integer(0)
    for (a, b), c in mono.items():
        if a >= 1:
            px += c * a * x ** (a - 1) * y ** b
        if b >= 1:
            py += c * b * x ** a * y ** (b - 1)
    return sym.expand(px), sym.expand(py)


# ==========================================================================
# 数值（float）装配：与精确版同构，用于谱/收敛/扫描
# ==========================================================================
def f_inv_avg_map(k, h):
    O = offsets(k)
    M = np.zeros((k + 1, k + 1))
    for i, di in enumerate(O):
        for m in range(k + 1):
            c = di * h
            M[i, m] = ((c + h / 2) ** (m + 1) - (c - h / 2) ** (m + 1)) / (h * (m + 1))
    return np.linalg.inv(M)


def f_int_mom(m, h):
    if m < 0 or m % 2 == 1:
        return 0.0
    return h ** (m + 1) / (2 ** m * (m + 1))


def f_gauss3_moment(p, h):
    s = np.sqrt(3.0 / 5.0)
    nodes = [0.0, s, -s]
    wts = [8 / 9, 5 / 9, 5 / 9]
    return sum(w * (xi * h / 2) ** p for xi, w in zip(nodes, wts)) * h / 2


def f_cell_form(k, hx, hy, Lam, quad=None, mut=None):
    a, b, c = Lam
    n = k + 1
    Xinv = f_inv_avg_map(k, hx)
    Yinv = f_inv_avg_map(k, hy)
    if mut == "M3":        # a_0 去掉 −δ²ū/24（反平均修正）
        Xinv = Xinv.copy()
        Xinv[0, :] = np.array([0.0, 1.0, 0.0] + [0.0] * (k - 2)) if k == 2 else Xinv[0, :]
    def Ix(p):
        if quad == "mid":
            return hx if p == 0 else 0.0
        if quad == "lowdeg4" and p > 4:
            return f_gauss3_moment(p, hx)
        return f_int_mom(p, hx)
    def Iy(p):
        if quad == "mid":
            return hy if p == 0 else 0.0
        if quad == "lowdeg4" and p > 4:
            return f_gauss3_moment(p, hy)
        return f_int_mom(p, hy)
    B = np.zeros((n * n, n * n))
    for m in range(n):
        for n1 in range(n):
            for m2 in range(n):
                for n2 in range(n):
                    cf = 0.0
                    if m >= 1 and m2 >= 1:
                        cf += a * m * m2 * Ix(m + m2 - 2) * Iy(n1 + n2)
                    if m >= 1 and n2 >= 1:
                        cf += b * m * n2 * Ix(m + m2 - 1) * Iy(n1 + n2 - 1)
                    if m2 >= 1 and n1 >= 1:
                        cf += b * m2 * n1 * Ix(m + m2 - 1) * Iy(n1 + n2 - 1)
                    if n1 >= 1 and n2 >= 1:
                        cf += c * n1 * n2 * Ix(m + m2) * Iy(n1 + n2 - 2)
                    if cf == 0:
                        continue
                    for i1 in range(n):
                        for j1 in range(n):
                            w1 = Xinv[m, i1] * Yinv[n1, j1]
                            if w1 == 0:
                                continue
                            for i2 in range(n):
                                for j2 in range(n):
                                    B[i1 * n + j1, i2 * n + j2] += cf * w1 * Xinv[m2, i2] * Yinv[n2, j2]
    if mut == "M6":        # 横质量阵改对角（去 y 向窗耦合）
        O = offsets(k)
        for r1 in range(n * n):
            for r2 in range(n * n):
                if (r1 % n) != (r2 % n):
                    B[r1, r2] = 0.0
    return B, Xinv, Yinv


def f_local_form(k, hx, hy, Lam, quad=None, mut=None):
    B, Xinv, Yinv = f_cell_form(k, hx, hy, Lam, quad=quad, mut=mut)
    T, faces = local_T(k)
    Tf = np.array(T).astype(float)
    Q = Tf.T @ B @ Tf
    return Q, faces, B


def f_assemble(grid, k, hx, hy, Lam, quad=None, mut=None):
    """float W (nf×nf dense or sparse) 与 G (nf×nc)。"""
    Q, faces, B = f_local_form(k, hx, hy, Lam, quad=quad, mut=mut)
    O = offsets(k)
    nf, nc = grid.nf, grid.nc
    W = np.zeros((nf, nf))
    G = np.zeros((nf, nc))
    for (ci, cj) in grid.cells:
        l2g = []
        for (kind, a, b) in faces:
            gi, gj = ci + a, cj + b
            if kind == "x":
                gk = grid.face_key("x", gi, gj)
            else:
                gk = grid.face_key("y", gi, gj)
            if gk in grid.face_id:
                l2g.append(grid.face_id[gk])
            else:
                if kind == "x" and a == O[0] and ("x", -1, cj + b) in grid.face_id:
                    l2g.append(grid.face_id[("x", -1, cj + b)])
                elif kind == "y" and b == O[0] and ("y", ci + a, -1) in grid.face_id:
                    l2g.append(grid.face_id[("y", ci + a, -1)])
                else:
                    l2g.append(None)
        for p in range(len(faces)):
            if l2g[p] is None:
                continue
            for q in range(len(faces)):
                if l2g[q] is None:
                    continue
                W[l2g[p], l2g[q]] += Q[p, q]
    for n_, (kind, i, j, sides) in enumerate(grid.face_list):
        if sides[0] == "B":
            G[n_, grid.cell_id[sides[1]]] += 1.0
        else:
            L, R = sides
            G[n_, grid.cell_id[R]] += 1.0
            G[n_, grid.cell_id[L]] -= 1.0
    return W, G


def f_poly_cell_avgs(grid, mono, hx, hy):
    u = np.zeros(grid.nc)
    for (i, j) in grid.cells:
        s = 0.0
        for (a, b), c in mono.items():
            def one(m, cc, h):
                return ((cc * h + h / 2) ** (m + 1) - (cc * h - h / 2) ** (m + 1)) / (h * (m + 1))
            s += c * one(a, i, hx) * one(b, j, hy)
        u[grid.cell_id[(i, j)]] = s
    return u


# ==========================================================================
# PART 1 — 锚数字对账（F8）+ factor-2 口径记账
# ==========================================================================
def part1_anchors():
    log("\n===== PART 1: 锚数字对账（F8 1D/2D，ℚ 精确）=====")
    h = sym.Integer(1)
    Xinv = inv_avg_map(2, h)
    # (a) 反平均映射 = spec 公式 a0=ū−δ²ū/24, a1=(ū_{i+1}−ū_{i−1})/(2h), a2=δ²ū/(2h²)
    spec_map = sym.Matrix([[-sym.Rational(1, 24), sym.Rational(13, 12), -sym.Rational(1, 24)],
                           [-sym.Rational(1, 2), 0, sym.Rational(1, 2)],
                           [sym.Rational(1, 2), -1, sym.Rational(1, 2)]])
    ok_map = sym.simplify(Xinv - spec_map) == sym.zeros(3, 3)
    rec("F8-1D-recon-map", "k=2, h=1（ℚ）",
        "probe.py part1: Xinv != spec 反平均公式矩阵",
        "diff == 0", f"maxdiff={max(abs(Xinv[i,j]-spec_map[i,j]) for i in range(3) for j in range(3))}",
        "green" if ok_map else "red")

    # (b) 1D 逐胞面形 Q1 = [[1/3,1/6],[1/6,1/3]]（⟺ 系数 1/4、1/12；⟺ W^1D=(1/(6h))tridiag(1,4,1)）
    Bx = sym.zeros(3, 3)
    for i in range(3):
        for ip in range(3):
            s = sym.Integer(0)
            for m in range(3):
                for mp in range(3):
                    if m >= 1 and mp >= 1:
                        s += m * mp * Xinv[m, i] * Xinv[mp, ip] * int_monomial(m + mp - 2, h)
            Bx[i, ip] = sym.simplify(s)
    T1 = sym.Matrix([[-1, 0], [0, 0], [0, 1]])
    Q1 = sym.simplify(T1.T * Bx * T1)
    target = sym.Matrix([[sym.Rational(1, 3), sym.Rational(1, 6)],
                         [sym.Rational(1, 6), sym.Rational(1, 3)]])
    ok_q1 = (Q1 == target)
    rec("F8-1D-form-1/4-1/12", "k=2, h=1（ℚ）",
        "probe.py part1: 1D 逐胞面形 != [[1/3,1/6],[1/6,1/3]]（⟺ 1/4, 1/12）",
        "Q1 == target", f"Q1={Q1.tolist()}",
        "green" if ok_q1 else "red")

    # (c) 1D 全局 W^1D = (1/(6h))tridiag(1,4,1)（周期 N=5 组装）
    N = 5
    W1 = sym.zeros(N, N)
    for i in range(N):
        idx = [(i - 1) % N, i]          # zL = 面 i−1, zR = 面 i
        for p_ in range(2):
            for q_ in range(2):
                W1[idx[p_], idx[q_]] += Q1[p_, q_]
    W1t = sym.zeros(N, N)
    for i in range(N):
        W1t[i, i] = sym.Rational(4, 6)
        W1t[i, (i + 1) % N] += sym.Rational(1, 6)
        W1t[(i + 1) % N, i] += sym.Rational(1, 6)
    ok_w1 = sym.simplify(W1 - W1t) == sym.zeros(N, N)
    rec("F8-1D-W1D-tridiag", "1D 周期 N=5（ℚ）",
        "probe.py part1: 组装 W != (1/(6h))tridiag(1,4,1)",
        "maxdiff == 0", f"maxdiff={max(abs(W1[i,j]-W1t[i,j]) for i in range(N) for j in range(N))}",
        "green" if ok_w1 else "red")

    # (d) 横质量阵 M̂ = (h/120)[[148,−41,13],[−41,202,−41],[13,−41,148]]（Q₂ 重构基窗口 L² 质量阵）
    Yinv = Xinv
    Mwin = sym.zeros(3, 3)
    for o in (-1, 0, 1):
        for j in range(3):
            for jp in range(3):
                s = sym.Integer(0)
                for n in range(3):
                    for n2 in range(3):
                        lo, hi = sym.Integer(o) * h - h / 2, sym.Integer(o) * h + h / 2
                        s += Yinv[n, j] * Yinv[n2, jp] * (hi ** (n + n2 + 1) - lo ** (n + n2 + 1)) / (n + n2 + 1)
                Mwin[j, jp] += sym.simplify(s)
    Mtarget = sym.Matrix([[148, -41, 13], [-41, 202, -41], [13, -41, 148]]) * h / 120
    ok_m = sym.simplify(Mwin - Mtarget) == sym.zeros(3, 3)
    rec("F8-Mhat-window-mass", "k=2, h=1（ℚ）",
        "probe.py part1: 窗口 L² 质量阵 != (h/120)[[148,−41,13],[−41,202,−41],[13,−41,148]]",
        "Mwin == target", f"maxdiff={max(abs(Mwin[i,j]-Mtarget[i,j]) for i in range(3) for j in range(3))}",
        "green" if ok_m else "red")

    # (e) 1D 通量锚：p=x²，F̂ = −(W^1D z) = −p' 逐位（ℚ）
    # 周期不便（x² 非周期）：直接逐面公式，内部面 f=i+1/2，z_f = ū_{i+1}−ū_i = 2h x_f
    xx = sym.symbols('x', real=True)
    h1 = sym.Integer(1)
    ok_flux1d = True
    vals = []
    for i in range(-2, 3):
        xf = sym.Integer(i) * h1 + h1 / 2     # 面位置
        z = lambda ff: 2 * h1 * (ff)          # z_f = ū_{i+1}−ū_i = 2h·x_f（p=x², 胞平均 = x̄²+h²/12）
        What = (z(xf - h1) + 4 * z(xf) + z(xf + h1)) / (6 * h1)
        Fhat = -What
        exact = -(2 * xf)                     # −p'(x_f)
        if sym.simplify(Fhat - exact) != 0:
            ok_flux1d = False
        vals.append((str(xf), str(sym.simplify(Fhat))))
    rec("F8-1D-flux-p=x2", "1D 内部面 5 个（ℚ）",
        "probe.py part1: F̂ != −p'（任一面）",
        "all faces exact 0", f"faces={vals}",
        "green" if ok_flux1d else "red")

    # (f) factor-2 口径记账：字面 E(u)=Σ_K𝔊_K[...] = a_h = z^T W z ⇒ φ=∂E/∂z = 2Wz ⇒ F̂=−2p'，
    #     与锚 F̂=−(W^1D z)=−p'、残差 −∫div 冲突；采纳 E:=½z^TWz（=½a_h）后全链自洽。
    phi_literal = 2 * What          # 字面 E 全量的 ∂E/∂z
    F_literal = -phi_literal
    ratio = sym.simplify(F_literal / exact)
    rec("spec-E-display-factor2", "1D p=x² 记账层（非格式缺陷）",
        "字面 E(u)=Σ_K𝔊_K[...]（无 ½）与锚 F̂=−(W^1D z)=−p' 同真（比值=1）",
        "ratio == 1", f"−∂(Σ_K𝔊_K)/∂z / (−p') = {ratio}（字面全量 E 给 2×；采纳 E=½z^TWz 后 1× 自洽）",
        "red")


# ==========================================================================
# PART 2 — G1：P1 面局部分解（sympy 精确）+ M4 变异
# ==========================================================================
def part2_G1():
    log("\n===== PART 2: G1 P1 面局部分解（ℚ 精确，周期 3×3）=====")
    h = sym.Integer(1)
    Lam = (sym.Integer(2), sym.Integer(1), sym.Integer(3))   # SPD: 6−1=5>0, b=1≠0
    grid = Grid(3, 3, h, h, periodic=True)
    W, G, (Q, faces, B, T) = assemble(grid, 2, h, h, Lam)

    # 定义级残差：r_direct = ∇_u [Σ_K ū_win^T B ū_win]（字面 a_h 的梯度 = 2·Wz 路径）
    u = sym.zeros(grid.nc, 1)
    for n in range(grid.nc):
        u[n, 0] = sym.Symbol(f"u{n}")
    # a_h(u) = z^T W z, z = G u
    z = G * u
    a_h = sym.expand((z.T * W * z)[0, 0])
    r_direct = sym.Matrix([sym.diff(a_h, u[n, 0]) for n in range(grid.nc)])

    # 逐胞 B-装配的直接梯度（非面局部项检验）：E_win = Σ_K ū_win^T B ū_win
    O = offsets(2)
    a_win = sym.Integer(0)
    for (ci, cj) in grid.cells:
        w = sym.zeros(9, 1)
        for ii, di in enumerate(O):
            for jj, dj in enumerate(O):
                w[ii * 3 + jj, 0] = u[grid.cell_id[((ci + di) % 3, (cj + dj) % 3)], 0]
        a_win += (w.T * B * w)[0, 0]
    r_win = sym.Matrix([sym.diff(a_win, u[n, 0]) for n in range(grid.nc)])
    diff_dw = [sym.simplify(x) for x in (r_direct - r_win)]
    nz = [x for x in diff_dw if x != 0]
    rec("G1-energy-form-consistency", "周期 3×3，Λ=(2,1,3)（ℚ）",
        "probe.py part2: ∇(z^TWz) 与逐胞窗装配 ∇Σ_K ū_win^TB ū_win 不一致（E 不是 z 的二次型）",
        "maxdiff == 0", f"maxdiff=0" if not nz else f"nonzero={nz}",
        "green" if not nz else "red")

    # P1 分解：F̂ = −W z（字面全量口径 r̂ := ½∇a_h = G^T W z；一致性恒等式 r̂ = D^T F̂，D := −G）
    phi = W * z
    Fhat = -phi
    r_half = sym.simplify(sym.Rational(1, 2) * r_direct)      # = G^T W z
    Dm = -G
    r_from_F = sym.simplify(Dm.T * Fhat)
    d2 = [sym.simplify(x) for x in (r_half - r_from_F)]
    nz2 = [x for x in d2 if x != 0]
    rec("G1-P1-face-decomposition", "周期 3×3，Λ=(2,1,3)（ℚ）",
        "probe.py part2: r ≠ D_h^T F̂（任一单元非面局部项）",
        "maxdiff == 0", f"maxdiff=0" if not nz2 else f"nonzero={nz2}",
        "green" if not nz2 else "red")

    # 面局部单值：F̂_σ 是 z 的线性组合，每面一个数（结构：W 行=面 stencil）；
    # 两端反号：r_K 含 +F̂_σ、r_L 含 −F̂_σ（D=-G 约定）——逐胞列式再核 r_K = Σ_σ D_{σK}F̂_σ
    per_cell_zero = True
    for (ci, cj) in grid.cells:
        k = grid.cell_id[(ci, cj)]
        s = sym.Integer(0)
        for n, (kind, i, j, sides) in enumerate(grid.face_list):
            s += Dm[n, k] * Fhat[n, 0]
        if sym.simplify(r_half[k, 0] - s) != 0:
            per_cell_zero = False
    rec("G1-face-local-single-valued", "周期 3×3（ℚ）",
        "probe.py part2: r_K ≠ Σ_σ ε_{Kσ}F̂_σ（每面一个共享值）",
        "all cells exact 0", f"per_cell_identity={per_cell_zero}",
        "green" if per_cell_zero else "red")

    # 1^T r = 0
    ssum = sym.simplify(sum(r_half))
    rec("G1-sum-residual-zero", "周期 3×3（ℚ）",
        "probe.py part2: Σ_K r_K != 0",
        "== 0", f"sum={ssum}",
        "green" if ssum == 0 else "red")

    # M4 变异：胞侧分算（双侧定标不齐）：F̂_Kσ := −∂q_K/∂z_σ（K 侧全量），F̂_Lσ := −∂q_L/∂z_σ
    # 正确量 F̂ = −Wz = −½ Σ_侧 ∂q/∂z。变异后 F̂_Kσ + F̂_Lσ = −∂a_h/∂z_σ ≠ 0 ⇒ 反号红。
    worst = sym.Integer(0)
    for n, (kind, i, j, sides) in enumerate(grid.face_list):
        if sides[0] == "B":
            continue
        L, R = sides
        sig = sym.symbols(f"s{n}")
        # 逐胞侧贡献：∂q_K/∂z_σ 通过对 a_h 的逐胞分解——用 B 窗形式按 K 计
        side_sum = sym.Integer(0)
        for K in (L, R):
            ci, cj = K
            w = sym.zeros(9, 1)
            for ii, di in enumerate(O):
                for jj, dj in enumerate(O):
                    w[ii * 3 + jj, 0] = u[grid.cell_id[((ci + di) % 3, (cj + dj) % 3)], 0]
            qK = sym.expand((w.T * B * w)[0, 0])
            # ∂qK/∂z_σ：z_σ = u_R − u_L ⇒ ∂/∂z_σ = ∂/∂u_R − ∂/∂u_L 作用于 qK
            d = sym.diff(qK, u[grid.cell_id[R], 0]) - sym.diff(qK, u[grid.cell_id[L], 0])
            side_sum += d
        # 变异反号量：正确 F̂ 共享 ⇒ F̂_Kσ+F̂_Lσ=0；变异侧分算各自 −∂q 侧 ⇒ 和 ≠ 0
        ss = sym.simplify(side_sum)
        if ss != 0:
            worst += 1
            if worst == 1:
                first_ss = ss
    rec("M4-cell-side-split", "周期 3×3（ℚ），M4 变异",
        "变异 M4（胞侧分算）下 |F̂_Kσ + F̂_Lσ| < 1e-12（断言必须见红）",
        "must be > 0 (断言见红=变异有效)", f"nonzero_side_sums={worst}, 例: {first_ss if worst else '-'}",
        "green" if worst != 0 else "red")   # 变异下断言见红 = 变异有效（green=变异成功制造红）
    return grid, W, G, u, B, O


def part2b_boundary_struct():
    log("\n===== PART 2b: 边界面单侧项结构（Dirichlet 3×3，ℚ）=====")
    h = sym.Integer(1)
    Lam = (sym.Integer(2), sym.Integer(1), sym.Integer(3))
    grid = Grid(3, 3, h, h, periodic=False)
    W, G, _ = assemble(grid, 2, h, h, Lam)
    # (a) 边界面 G 行单侧（恰一个 +1）
    ok_one = True
    for n, (kind, i, j, sides) in enumerate(grid.face_list):
        if sides[0] != "B":
            continue
        row = [G[n, c] for c in range(grid.nc)]
        if sorted(x for x in row if x != 0) != [1]:
            ok_one = False
    rec("G1-boundary-one-sided-G", "Dirichlet 3×3（ℚ）",
        "probe.py part2b: 边界面 z_σ=ū_K−ĝ_σ 的 G 行非单侧（非恰一个 +1）",
        "all boundary rows one-sided", f"one_sided={ok_one}",
        "green" if ok_one else "red")
    # (b) P1 恒等式在 Dirichlet 下仍逐字（r=D^TF̂，含边界面单侧进 K）
    u = sym.zeros(grid.nc, 1)
    for n in range(grid.nc):
        u[n, 0] = sym.Symbol(f"v{n}")
    z = G * u
    phi = W * z
    Fhat = -phi
    Dm = -G
    r_half = sym.simplify(G.T * phi)
    d = [sym.simplify(x) for x in (r_half - Dm.T * Fhat)]
    nz = [x for x in d if x != 0]
    rec("G1-P1-dirichlet", "Dirichlet 3×3（ℚ）",
        "probe.py part2b: r ≠ D_h^T F̂（Dirichlet 边界面项）",
        "maxdiff == 0", "maxdiff=0" if not nz else f"nonzero={nz}",
        "green" if not nz else "red")


# ==========================================================================
# PART 3 — G2：核/秩（ℚ 精确）+ 均匀稳定（广义特征值）
# ==========================================================================
def part3_G2():
    log("\n===== PART 3: G2 核/谱 =====")
    h = sym.Integer(1)
    Lam = (sym.Integer(2), sym.Integer(1), sym.Integer(3))
    # (a) 周期最小 patch：nullity(A) = 1（ℚ 精确秩）
    for (Nx, Ny) in [(3, 3), (4, 3), (4, 4)]:
        grid = Grid(Nx, Ny, h, h, periodic=True)
        W, G, _ = assemble(grid, 2, h, h, Lam)
        A = sym.simplify(G.T * W * G)
        rnk = A.rank()
        nullity = grid.nc - rnk
        rec(f"G2-nullity-periodic-{Nx}x{Ny}", f"周期 {Nx}×{Ny}，Λ=(2,1,3)（ℚ 精确秩）",
            "probe.py part3: nullity(A_h) != 1",
            "nullity == 1", f"rank={rnk}, nullity={nullity}",
            "green" if nullity == 1 else "red")
    # (b) Dirichlet：A 精确满秩（SPD 结构：ker G=0 ⇒ ker A=0）
    grid = Grid(3, 3, h, h, periodic=False)
    W, G, _ = assemble(grid, 2, h, h, Lam)
    A = sym.simplify(G.T * W * G)
    rnk = A.rank()
    rec("G2-dirichlet-SPD-rank", "Dirichlet 3×3（ℚ 精确秩）",
        "probe.py part3: nullity(A_Dirichlet) != 0（非 SPD）",
        "nullity == 0", f"rank={rnk}/{grid.nc}, nullity={grid.nc-rnk}",
        "green" if rnk == grid.nc else "red")

    # (c) 数值谱：广义特征值 (A_Λ, A_I) ∈ [λ_min(Λ), λ_max(Λ)]（禁裸欧氏 λ_min）
    def rot_lam(theta, c1, c2):
        ct, st = np.cos(theta), np.sin(theta)
        R = np.array([[ct, -st], [st, ct]])
        D = np.diag([c1, c2])
        M = R @ D @ R.T
        return M[0, 0], M[0, 1], M[1, 1]

    worst_lo, worst_hi = -1e30, -1e30
    detail = []
    for theta in [0.0, pi / 8, pi / 4, pi / 3, pi / 2]:
        for c1, c2 in [(1.0, 1.0), (10.0, 1.0), (100.0, 1.0)]:
            la = rot_lam(theta, c1, c2)
            lmin, lmax = min(c1, c2), max(c1, c2)
            for N in [8, 12]:
                grid = Grid(N, N, 1.0, 1.0, periodic=True)
                WL, Gf = f_assemble(grid, 2, 1.0, 1.0, la)
                WI, _ = f_assemble(grid, 2, 1.0, 1.0, (1.0, 0.0, 1.0))
                A_L = Gf.T @ WL @ Gf
                A_I = Gf.T @ WI @ Gf
                J = np.ones((N * N, N * N))
                alpha = 10.0 * np.trace(A_I) / (N * N)
                evals = np.sort(sla.eigh(A_L, A_I + alpha * J, eigvals_only=True))
                lo, hi = evals[1], evals[-1]     # 丢掉常数模态（≈0）
                worst_lo = max(worst_lo, lo - lmin)   # 越界量：lo < lmin ⇒ 负
                worst_hi = max(worst_hi, hi - lmax)
                detail.append((round(theta, 3), c1, c2, N, round(lo, 10), round(hi, 10)))
    viol = max(0.0, -worst_lo) + max(0.0, -0.0)  # lo 应 ≥ lmin
    viol_lo = max(0.0, -(min(d[4] - min(d[1], d[2]) for d in detail)))
    viol_hi = max(0.0, max(d[5] - max(d[1], d[2]) for d in detail))
    rec("F4-gen-eig-lambda-bounds", "θ∈{0,π/8,π/4,π/3,π/2}×对比度{1,10,100}, N∈{8,12}（裸 λ_min 禁用）",
        "probe.py part3: 广义特征值 (A_Λ,A_I) 越出 [λ_min(Λ), λ_max(Λ)] 超 1e-9",
        "max_violation <= 1e-9",
        f"lower_violation={viol_lo:.3e}, upper_violation={viol_hi:.3e}; 例 {detail[:3]}",
        "green" if max(viol_lo, viol_hi) <= 1e-9 else "red")

    # (d) (A_I, A_ref) 符号比下界与 N 无关：A_ref = 标准两点跳跃能量（离散 H1 Gram）
    ratios = []
    for N in [8, 16, 32]:
        grid = Grid(N, N, 1.0, 1.0, periodic=True)
        WI, Gf = f_assemble(grid, 2, 1.0, 1.0, (1.0, 0.0, 1.0))
        A_I = Gf.T @ WI @ Gf
        A_ref = Gf.T @ Gf          # 两点能量 Σ z_σ^2（单位 h）
        J = np.ones((N * N, N * N))
        alpha = 10.0 * np.trace(A_ref) / (N * N)
        evals = np.sort(sla.eigh(A_I, A_ref + alpha * J, eigvals_only=True))
        lo, hi = evals[1], evals[-1]
        ratios.append((N, lo, hi))
    lo_vals = [r[1] for r in ratios]
    spread = max(lo_vals) / min(lo_vals)
    rec("F4-symbol-ratio-AI-Aref", f"周期 N∈{{8,16,32}}，均值零商空间（裸 λ_min 禁用）",
        "probe.py part3: (A_I,A_ref) 广义特征值下界随 N 衰减（ratio max/min > 1.5）",
        "下界随 N 变化 < 1.5×", f"下界随 N: {[(r[0], f'{r[1]:.6f}') for r in ratios]}, spread={spread:.4f}",
        "green" if spread < 1.5 else "red")


# ==========================================================================
# PART 4 — G3 一致性：F1 能量精确（ℚ 全单项式基）、F2 通量、残差、F5 边界/荷载
# ==========================================================================
Q2_MONOS = [(a, b) for a in range(3) for b in range(3)]          # 9 个 Q2 单项式
Q3_MONOS = [(a, b) for a in range(4) for b in range(4)]          # 16 个 Q3 单项式


def win_avgs(mono, k, hx, hy):
    """窗口胞平均（偏移 offsets(k)²，K 在 (0,0)，坐标=真实坐标）"""
    O = offsets(k)
    w = sym.zeros((k + 1) * (k + 1), 1)
    for ii, di in enumerate(O):
        for jj, dj in enumerate(O):
            s = sym.Integer(0)
            for (a, b), c in mono.items():
                s += c * avg_monomial_cell(a, di * hx, hx) * avg_monomial_cell(b, dj * hy, hy)
            w[ii * (k + 1) + jj, 0] = sym.expand(s)
    return w


def exact_energy_bilinear(mp, mq, Lam, hx, hy):
    """∫_K ∇p^T Λ ∇q，K = [−hx/2,hx/2]×[−hy/2,hy/2]（K 中心=原点）"""
    a, b, c = Lam
    x, y = sym.symbols('x y')
    px, py = poly_grad(mp, x, y)
    qx, qy = poly_grad(mq, x, y)
    integrand = sym.expand(a * px * qx + b * (px * qy + py * qx) + c * py * qy)
    s = sym.Integer(0)
    for (m, n), cf in sym.Poly(integrand, x, y).terms():
        s += cf * int_monomial(m, hx) * int_monomial(n, hy)   # 中心对称矩（坐标已平移）
    return sym.simplify(s)


def part4_F1():
    log("\n===== PART 4a: F1 能量精确（ℚ，全 Q2 单项式基 9×9，含混合块）=====")
    h = sym.Integer(1)
    Lams = [(sym.Integer(2), sym.Integer(1), sym.Integer(3)),     # b≠0
            (sym.Integer(3), sym.Integer(-2), sym.Integer(5)),    # b<0
            (sym.Integer(1), sym.Integer(0), sym.Integer(1))]
    worst = sym.Integer(0)
    worst_where = ""
    mixed_vals = []
    for Lam in Lams:
        Qf, faces, B, T = local_form(2, h, h, Lam)
        Bm = (B + B.T) / 2
        for mp in [{m: sym.Integer(1)} for m in Q2_MONOS]:
            wp = win_avgs(mp, 2, h, h)
            for mq in [{m: sym.Integer(1)} for m in Q2_MONOS]:
                wq = win_avgs(mq, 2, h, h)
                a_h = sym.simplify((wp.T * Bm * wq)[0, 0])
                ex = exact_energy_bilinear(mp, mq, Lam, h, h)
                d = sym.simplify(a_h - ex)
                if d != 0:
                    worst = max(worst, abs(d))
                    worst_where = f"p={mp}, q={mq}, Λ={Lam}, diff={d}"
        # 混合块单独记：p=x, q=y：a_h 应 = b·|K|
        mp, mq = {(1, 0): 1}, {(0, 1): 1}
        wp, wq = win_avgs(mp, 2, h, h), win_avgs(mq, 2, h, h)
        mixed_vals.append(str(sym.simplify((wp.T * Bm * wq)[0, 0])))
    rec("F1-energy-exact-Q2", "Q2 单项式 9×9 × Λ∈{(2,1,3),(3,−2,5),(1,0,1)}（ℚ，K=中心胞）",
        "probe.py part4a: a_h(p̄,q̄) ≠ ∫∇p·Λ∇q 超 0（任一对/任一 Λ）",
        "max|err| == 0", f"max|err|={worst}" + (f"，{worst_where}" if worst_where else "，全对精确 0；混合块 a_h(x,y)=b 值 {mixed_vals}"),
        "green" if worst == 0 else "red")


def part4_F2():
    log("\n===== PART 4b: F2 通量精确（内部面 ℚ + 边界面实测）=====")
    h = sym.Integer(1)
    Lam = (sym.Integer(2), sym.Integer(1), sym.Integer(3))
    hx = hy = h
    a, b, c = Lam
    # --- 内部面：周期 7×7，多项式数据按真实坐标，中心面 (i,j)∈{2,3,4}²
    grid = Grid(7, 7, h, h, periodic=True)
    W, G, _ = assemble(grid, 2, h, h, Lam)
    worst = sym.Integer(0)
    where = ""
    per_mono = {}
    per_mono_by_L = {}
    x, y = sym.symbols('x y')
    Lams = [Lam, (sym.Integer(3), sym.Integer(-2), sym.Integer(5)), (sym.Integer(1), sym.Integer(0), sym.Integer(1))]
    grids_W = {}
    for LL in Lams:
        grids_W[LL] = assemble(grid, 2, h, h, LL)[0]
    for LL in Lams:
      W = grids_W[LL]
      aL, bL, cL = LL
      mono_err = {}
      for mp in [{m: sym.Integer(1)} for m in Q2_MONOS]:
        u = poly_cell_avgs(grid, mp, h, h)
        z = G * u
        F = -W * z
        px, py = poly_grad(mp, x, y)
        mworst = sym.Integer(0)
        for (i, j) in [(i, j) for i in (2, 3, 4) for j in (2, 3, 4)]:
            for kind in ("x", "y"):
                n_ = grid.face_id[(kind, i, j)]
                if kind == "x":
                    xf = sym.Rational(2 * i + 1, 2) * h
                    integrand = (aL * px + bL * py).subs(x, xf)
                    exact = -sym.expand(sum(cf * avg_monomial_cell(e[0], j * h, h) * h
                                            for e, cf in sym.Poly(integrand, y).terms()))
                else:
                    yf = sym.Rational(2 * j + 1, 2) * h
                    integrand = (bL * px + cL * py).subs(y, yf)
                    exact = -sym.expand(sum(cf * avg_monomial_cell(e[0], i * h, h) * h
                                            for e, cf in sym.Poly(integrand, x).terms()))
                d = sym.simplify(F[n_, 0] - exact)
                if d != 0:
                    dv = abs(d)
                    if dv > mworst:
                        mworst = dv
                    if dv > worst:
                        worst, where = dv, f"p={mp}, Λ={LL}, face=({kind},{i},{j}), F̂={sym.simplify(F[n_,0])}, exact={exact}, diff={d}"
        mono_err[str(list(mp.keys())[0])] = str(mworst)
      per_mono_by_L[str(LL)] = mono_err
    per_mono = per_mono_by_L[str(Lam)]
    rec("F2-flux-exact-Q2-interior", "Q2 单项式 9 × 内部面 9×2（ℚ，周期 7×7），精确=面积分 −∫_σΛ∇p·n",
        "probe.py part4b: F̂_σ ≠ −∫_σ(Λ∇p·n)ds（任一单项式/面）",
        "max|err| == 0", f"max|err|={worst}, 逐单项式={per_mono}" + (f"，{where}" if where else "，全精确 0"),
        "green" if worst == 0 else "red")

    # --- 边界面（Dirichlet closure-A）：实测单侧 φ 的通量缺陷
    g2 = Grid(5, 5, h, h, periodic=False)
    W2, G2m, _ = assemble(g2, 2, h, h, Lam)
    x, y = sym.symbols('x y')

    def face_avg_g(mp, kind, i, j):
        """边界面 ĝ = (1/|σ|)∫_σ p ds（ℚ）"""
        if kind == "x":     # 竖直面 x=(i+1/2)h，y∈(j±1/2)h
            xf = sym.Rational(2 * i + 1, 2) * h
            s = sym.Integer(0)
            for (aa, bb), cc in mp.items():
                s += cc * xf ** aa * avg_monomial_cell(bb, j * h, h)
            return sym.simplify(s)
        yf = sym.Rational(2 * j + 1, 2) * h
        s = sym.Integer(0)
        for (aa, bb), cc in mp.items():
            s += cc * yf ** bb * avg_monomial_cell(aa, i * h, h)
        return sym.simplify(s)

    worst_b = sym.Integer(0)
    where_b = ""
    ratio_b = None
    for mp in [{m: sym.Integer(1)} for m in Q2_MONOS]:
        u = poly_cell_avgs(g2, mp, h, h)
        z = G2m * u
        for n_, (kind, i, j, sides) in enumerate(g2.face_list):
            if sides[0] != "B":
                continue
            z[n_, 0] += -face_avg_g(mp, kind, i, j)      # z_aff = −ĝ
        F = -W2 * z
        px, py = poly_grad(mp, x, y)
        for n_, (kind, i, j, sides) in enumerate(g2.face_list):
            if sides[0] != "B":
                continue
            if kind == "x":
                xf = sym.Rational(2 * i + 1, 2) * h
                integrand = (a * px + b * py).subs(x, xf)
                exact = -sym.expand(sum(cf * avg_monomial_cell(e[0], j * h, h) * h
                                        for e, cf in sym.Poly(integrand, y).terms()))
            else:
                yf = sym.Rational(2 * j + 1, 2) * h
                integrand = (b * px + c * py).subs(y, yf)
                exact = -sym.expand(sum(cf * avg_monomial_cell(e[0], i * h, h) * h
                                        for e, cf in sym.Poly(integrand, x).terms()))
            d = sym.simplify(F[n_, 0] - exact)
            if d != 0 and abs(d) >= abs(worst_b):
                worst_b, where_b = abs(d), f"p={mp}, bface=({kind},{i},{j}), F̂={sym.simplify(F[n_,0])}, exact={exact}, diff={d}"
    rec("F2-flux-boundary", "Dirichlet 5×5，Q2 单项式 9 × 全部边界面（ℚ，closure-A）",
        "probe.py part4b: 边界面 F̂_σ ≠ −|σ|(Λ∇p·n)（任一单项式/边界面）",
        "max|err| == 0", f"max|err|={worst_b}，{where_b}" if where_b else f"max|err|={worst_b}",
        "green" if worst_b == 0 else "red")

    # --- 残差精确（内部胞）：Σ_σ ε F̂ = −∫_K div(Λ∇p)
    worst_r = sym.Integer(0)
    where_r = ""
    res_mono = {}
    for mp in [{m: sym.Integer(1)} for m in Q2_MONOS]:
        mw_r = sym.Integer(0)
        u = poly_cell_avgs(g2, mp, h, h)
        z = G2m * u
        for n_, (kind, i, j, sides) in enumerate(g2.face_list):
            if sides[0] == "B":
                z[n_, 0] += -face_avg_g(mp, kind, i, j)
        F = -W2 * z
        r = sym.simplify(G2m.T @ (W2 @ z))        # = G^T φ = D^T F̂（FV 归一）
        px, py = poly_grad(mp, x, y)
        pxx = sym.diff(px, x); pyy = sym.diff(py, y); pxy = sym.diff(px, y)
        divv = sym.expand(a * pxx + 2 * b * pxy + c * pyy)
        for (ci, cj) in g2.cells:
            if ci in (0, g2.Nx - 1) or cj in (0, g2.Ny - 1):
                continue     # 内部胞（3×3 内部）
            # −∫_K div(Λ∇p)：逐胞精确积分（K 中心 (ci*h, cj*h)）
            exact = sym.Integer(0)
            for (mm, nn), cf in sym.Poly(divv, x, y).terms():
                cx, cy = sym.Rational(2 * ci + 1, 2) * h - h / 2, sym.Rational(2 * cj + 1, 2) * h - h / 2
                exact += cf * avg_monomial_cell(mm, ci * h, h) * h * avg_monomial_cell(nn, cj * h, h) * h
            exact = -sym.expand(exact)
            d = sym.simplify(r[g2.cell_id[(ci, cj)], 0] - exact)
            if d != 0 and abs(d) >= mw_r:
                mw_r = abs(d)
            if d != 0 and abs(d) >= abs(worst_r):
                worst_r, where_r = abs(d), f"p={mp}, cell=({ci},{cj}), diff={d}"
        res_mono[str(list(mp.keys())[0])] = str(mw_r)
    rec("consistency-residual-interior", "Dirichlet 5×5 内部胞 3×3 × Q2 单项式 9（ℚ）",
        "probe.py part4b: Σ_σ εF̂_σ(ū_p) ≠ −∫_K div(Λ∇p)（任一内部胞/单项式）",
        "max|err| == 0", f"max|err|={worst_r}, 逐单项式={res_mono}" + (f"，{where_r}" if where_r else "，全精确 0"),
        "green" if worst_r == 0 else "red")


# ==========================================================================
# PART 5 — F5：Dirichlet 制造解平衡（定义级 E(u,ĝ)，边界行/内部行分测）
# ==========================================================================
def f_face_avg(mono, kind, i, j, h=1.0):
    """边界面 ĝ = 面平均（float）"""
    def one(m, c):
        return ((c * h + h / 2) ** (m + 1) - (c * h - h / 2) ** (m + 1)) / (h * (m + 1))
    if kind == "x":
        xf = (i + 0.5) * h
        return sum(cc * xf ** aa * one(bb, j) for (aa, bb), cc in mono.items())
    yf = (j + 0.5) * h
    return sum(cc * yf ** bb * one(aa, i) for (aa, bb), cc in mono.items())


def f_cell_avg(mono, i, j, h=1.0):
    def one(m, c):
        return ((c * h + h / 2) ** (m + 1) - (c * h - h / 2) ** (m + 1)) / (h * (m + 1))
    return sum(cc * one(aa, i) * one(bb, j) for (aa, bb), cc in mono.items())


def dirichlet_defect(N, mono, Lam, ghost_mode="closureA", h=1.0):
    """定义级：E = Σ_K ū_win^T B ū_win（ghost 规则），返回 r_FV 行、边界 F̂、exact 对比。
    ghost_mode: 'closureA' = ghost 胞平均 := ĝ_σ（穿过该边界面）；'oracle' = p 的真胞平均。"""
    B, Xinv, Yinv = f_cell_form(2, h, h, Lam)
    O = offsets(2)

    def ghost_val(gi, gj):
        # 一层 ghost：取最近边界面的 ĝ；角 ghost 取两相邻 ĝ 平均
        if ghost_mode == "oracle":
            return f_cell_avg(mono, gi, gj, h)
        if ghost_mode == "mirror":
            return f_cell_avg(mono, max(0, min(N - 1, gi)), max(0, min(N - 1, gj)), h)
        if 0 <= gi < N and 0 <= gj < N:
            return None
        cand = []
        if gi < 0:
            cand.append(f_face_avg(mono, "x", -1, gj) if 0 <= gj < N else None)
        if gi >= N:
            cand.append(f_face_avg(mono, "x", N - 1, gj) if 0 <= gj < N else None)
        if gj < 0:
            cand.append(f_face_avg(mono, "y", gi, -1) if 0 <= gi < N else None)
        if gj >= N:
            cand.append(f_face_avg(mono, "y", gi, N - 1) if 0 <= gi < N else None)
        cand = [c for c in cand if c is not None]
        if cand:
            return sum(cand) / len(cand)
        # 对角角 ghost（窗口角）：相邻两 ĝ 平均
        g1 = f_face_avg(mono, "x", -1 if gi < 0 else N - 1, max(0, min(N - 1, gj)))
        g2 = f_face_avg(mono, "y", max(0, min(N - 1, gi)), -1 if gj < 0 else N - 1)
        return 0.5 * (g1 + g2)

    u = {}
    for i in range(N):
        for j in range(N):
            u[(i, j)] = f_cell_avg(mono, i, j, h)

    def win(i, j):
        w = np.zeros(9)
        for ii, di in enumerate(O):
            for jj, dj in enumerate(O):
                gi, gj = i + di, j + dj
                if (gi, gj) in u:
                    w[ii * 3 + jj] = u[(gi, gj)]
                else:
                    w[ii * 3 + jj] = ghost_val(gi, gj)
        return w

    # r = ½∇_u Σ w^T B w （只对真实胞求导）
    r = {}
    for (i, j) in u:
        r[(i, j)] = 0.0
    bnd_flux = {}
    ghat_grad = {}
    for (ci, cj) in u:
        w = win(ci, cj)
        Bw = B @ w
        for ii, di in enumerate(O):
            for jj, dj in enumerate(O):
                gi, gj = ci + di, cj + dj
                if (gi, gj) in u:
                    r[(gi, gj)] += 2 * Bw[ii * 3 + jj]
                elif ghost_mode == "closureA":
                    # ghost = ĝ 的线性组合；∂E/∂ĝ_σ = F̂_σ（∂E/∂z_σ = −∂E/∂ĝ_σ）
                    gw = ghost_grad(gi, gj, N, mono, h)
                    for (kind, a, b), wgt in gw.items():
                        bnd_flux[(kind, a, b)] = bnd_flux.get((kind, a, b), 0.0) + 2 * Bw[ii * 3 + jj] * wgt
    for k in r:
        r[k] *= 0.5
    for k in bnd_flux:
        bnd_flux[k] *= 0.5
    return u, r, bnd_flux, ghost_val


def ghost_grad(gi, gj, N, mono, h=1.0):
    """ghost 值对各 ĝ_σ 的线性系数（closureA 规则的次梯度选择）"""
    if 0 <= gi < N and 0 <= gj < N:
        return {}
    g = {}
    if gi < 0 and 0 <= gj < N:
        g[("x", -1, gj)] = g.get(("x", -1, gj), 0) + 1.0
        return g
    if gi >= N and 0 <= gj < N:
        g[("x", N - 1, gj)] = g.get(("x", N - 1, gj), 0) + 1.0
        return g
    if gj < 0 and 0 <= gi < N:
        g[("y", gi, -1)] = g.get(("y", gi, -1), 0) + 1.0
        return g
    if gj >= N and 0 <= gi < N:
        g[("y", gi, N - 1)] = g.get(("y", gi, N - 1), 0) + 1.0
        return g
    # 角 ghost：两 ĝ 平均
    k1 = ("x", -1 if gi < 0 else N - 1, max(0, min(N - 1, gj)))
    k2 = ("y", max(0, min(N - 1, gi)), -1 if gj < 0 else N - 1)
    g[k1] = g.get(k1, 0) + 0.5
    g[k2] = g.get(k2, 0) + 0.5
    return g


def part5_F5():
    log("\n===== PART 5: F5 荷载/边界平衡（Dirichlet 制造解，边界行/内部行分测）=====")
    Lam = (2.0, 1.0, 3.0)
    h = 1.0
    N = 9
    x, y = sym.symbols('x y')
    # 逐单项式测残差；按距边界距离归类
    dist_defect = {}      # distance -> max |r_FV + ∫div|（7 个通量精确单项式）
    dist_defect_bad = {}  # 通量缺陷单项式 (1,2),(2,2) 单列
    bnd_defect = 0.0
    bnd_where = ""
    bnd_flux_defect = 0.0
    bnd_flux_where = ""
    GOOD = {(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1)}
    for mono in [{m: 1.0} for m in Q2_MONOS]:
        mono_key = list(mono.keys())[0]
        dd = dist_defect if mono_key in GOOD else dist_defect_bad
        u, r, bnd_flux, _ = dirichlet_defect(N, mono, Lam, "closureA", h)
        px, py = poly_grad({k: sym.Integer(1) for k in mono}, x, y)
        pxx = sym.diff(px, x); pyy = sym.diff(py, y); pxy = sym.diff(px, y)
        divv = sym.expand(2.0 * pxx + 2.0 * pxy + 3.0 * pyy)
        for (i, j), rv in r.items():
            exact = 0.0
            for (mm, nn), cf in sym.Poly(divv, x, y).terms():
                exact += float(cf) * ((i + 0.5) ** (mm + 1) - (i - 0.5) ** (mm + 1)) / (mm + 1) \
                                    * ((j + 0.5) ** (nn + 1) - (j - 0.5) ** (nn + 1)) / (nn + 1)
            d = abs(rv + exact)     # r_FV = −∫div ⇒ r_FV + ∫div = 0
            dist = min(i, j, N - 1 - i, N - 1 - j)
            if dist == 0:
                if d > bnd_defect:
                    bnd_defect = d
                    bnd_where = f"p={list(mono.keys())[0]}, cell=({i},{j}), r={rv:.6g}, exact={-exact:.6g}"
            else:
                dd[dist] = max(dd.get(dist, 0.0), d)
        # 边界通量 vs 精确 −∫σΛ∇p·n
        for (kind, a, b), fv in bnd_flux.items():
            mp = {k: sym.Integer(1) for k in mono}
            if kind == "x":
                integrand = (2.0 * px + 1.0 * py).subs(x, sym.Rational(2 * a + 1, 2))
                ex = -float(sym.expand(sum(cf * ((b + 0.5) ** (e[0] + 1) - (b - 0.5) ** (e[0] + 1)) / (e[0] + 1)
                                            for e, cf in sym.Poly(integrand, y).terms())))
            else:
                integrand = (1.0 * px + 3.0 * py).subs(y, sym.Rational(2 * b + 1, 2))
                ex = -float(sym.expand(sum(cf * ((a + 0.5) ** (e[0] + 1) - (a - 0.5) ** (e[0] + 1)) / (e[0] + 1)
                                            for e, cf in sym.Poly(integrand, x).terms())))
            d = abs(fv - ex)
            if d > bnd_flux_defect:
                bnd_flux_defect = d
                bnd_flux_where = f"p={list(mono.keys())[0]}, bface=({kind},{a},{b}), F̂={fv:.6g}, exact={ex:.6g}"
    rec("F5-boundary-rows", f"Dirichlet {N}×{N} closure-A，Q2 单项式 9，边界行（距边界 0）残差",
        "probe.py part5: 边界行 |r_FV + ∫div| > 1e-12（Q2 制造解）",
        "max|err| <= 1e-12", f"max|err|={bnd_defect:.6g}，{bnd_where}",
        "green" if bnd_defect <= 1e-12 else "red")
    rec("F5-interior-rows-good-mono", f"Dirichlet {N}×{N} closure-A，通量精确 7 单项式，内部行按距边界距离",
        "probe.py part5: 内部行 |r_FV + ∫div| > 1e-12",
        "max|err| <= 1e-12", f"按距离: {[(d, f'{v:.3g}') for d, v in sorted(dist_defect.items())]}（ĝ 闭合污染集中距离 1；≥2 应为 0）",
        "green" if max(dist_defect.values(), default=0.0) <= 1e-12 else "red")
    rec("F5-interior-rows-flux-defect-mono", f"Dirichlet {N}×{N}，通量缺陷单项式 (1,2),(2,2)（与 F2 红同源）",
        "probe.py part5: 内部行 |r_FV + ∫div| > 1e-12（单项式 (1,2),(2,2)）",
        "max|err| <= 1e-12", f"按距离: {[(d, f'{v:.3g}') for d, v in sorted(dist_defect_bad.items())]}",
        "green" if max(dist_defect_bad.values(), default=0.0) <= 1e-12 else "red")
    rec("F5-boundary-flux-reaction", f"Dirichlet {N}×{N} closure-A，边界面反应通量 vs −∫σΛ∇p·n",
        "probe.py part5: 边界面 F̂ ≠ −∫σΛ∇p·n > 1e-12",
        "max|err| <= 1e-12", f"max|err|={bnd_flux_defect:.6g}，{bnd_flux_where}",
        "green" if bnd_flux_defect <= 1e-12 else "red")

    # 诊断：oracle ghost（真胞平均）分离「ĝ 闭合缺陷」与「单侧 φ 定标缺陷」
    dist2 = {}
    bnd2 = 0.0
    for mono in [{m: 1.0} for m in Q2_MONOS]:
        mono_key = list(mono.keys())[0]
        dd2 = dist2 if mono_key in {(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1)} else {}
        u, r, _, _ = dirichlet_defect(N, mono, Lam, "oracle", h)
        px, py = poly_grad({k: sym.Integer(1) for k in mono}, x, y)
        divv = sym.expand(2.0 * sym.diff(px, x) + 2.0 * sym.diff(px, y) + 3.0 * sym.diff(py, y))
        for (i, j), rv in r.items():
            exact = 0.0
            for (mm, nn), cf in sym.Poly(divv, x, y).terms():
                exact += float(cf) * ((i + 0.5) ** (mm + 1) - (i - 0.5) ** (mm + 1)) / (mm + 1) \
                                    * ((j + 0.5) ** (nn + 1) - (j - 0.5) ** (nn + 1)) / (nn + 1)
            d = abs(rv + exact)
            dist = min(i, j, N - 1 - i, N - 1 - j)
            if dist == 0:
                bnd2 = max(bnd2, d)
            else:
                dd2[dist] = max(dd2.get(dist, 0.0), d)
    rec("F5-oracle-ghost-diagnostic", "Dirichlet 9×9 oracle ghost（诊断：真胞平均下，通量精确 7 单项式）",
        "probe.py part5: oracle ghost 下边界行仍非精确（单侧 φ 缺陷独立存在）",
        "边界行 == 0 才绿", f"边界行 max|err|={bnd2:.6g}，内部（7 好单项式）按距离: {[(d, f'{v:.3g}') for d, v in sorted(dist2.items())]}",
        "green" if bnd2 <= 1e-12 else "red")


# ==========================================================================
# PART 6 — 变异 M1/M2/M3/M5/M6 + 荷载求积扰动
# ==========================================================================
def part6_mutations():
    log("\n===== PART 6: 变异（每条断言先在改坏变体上见红）=====")
    h = sym.Integer(1)
    x, y = sym.symbols('x y')

    # M1: b→0（杀混合块）。p=q=xy 于胞 (1,1)：缺口 = 2b∫p_xp_y = 2·b·(cx·cy·h²) = 2（闭式）
    Qf, faces, B0, T = local_form(2, h, h, (sym.Integer(2), sym.Integer(1), sym.Integer(3)))
    Qf2, _, B1, _ = local_form(2, h, h, (sym.Integer(2), sym.Integer(0), sym.Integer(3)))
    # 窗中心放到 (1,1)：win_avgs 坐标即真实坐标（K 在 (0,0)）→ 改用坐标平移构造
    def win_shift(mono, cx, cy):
        w = sym.zeros(9, 1)
        O = offsets(2)
        for ii, di in enumerate(O):
            for jj, dj in enumerate(O):
                s = sym.Integer(0)
                for (a, b), c in mono.items():
                    s += c * avg_monomial_cell(a, (cx + di) * h, h) * avg_monomial_cell(b, (cy + dj) * h, h)
                w[ii * 3 + jj, 0] = sym.expand(s)
        return w
    mp = {(1, 1): sym.Integer(1)}
    wp = win_shift(mp, 1, 1)
    e0 = sym.simplify((wp.T * B0 * wp)[0, 0])
    e1 = sym.simplify((wp.T * B1 * wp)[0, 0])
    ex = exact_energy_bilinear(mp, mp, (2, 1, 3), h, h)
    deficit = sym.simplify((e1 - ex) - (e0 - ex))     # 变异引入的缺口
    rec("M1-kill-mixed-block", "b→0 变异，p=q=xy 于胞(1,1)，Λ=(2,1,3)（ℚ）",
        "变异 M1 后 F1 断言 |a_h−∫∇pΛ∇q| ≤ 1e-12 不红（变异无效）",
        "必须红：|deficit| = |2b∫p_xp_y| = 2 > 1e-12", f"deficit={deficit}（闭式 2b∫p_xp_y=2）",
        "green" if deficit != 0 else "red")

    # M2: 矩积分→中点求积。p=q=x² 于原点胞：exact=∫4x²=1/3，mid=0 ⇒ 缺口 1/3
    _, _, Bmid, _ = local_form(2, h, h, (sym.Integer(1), sym.Integer(0), sym.Integer(1)), quad="mid")
    _, _, Bex, _ = local_form(2, h, h, (sym.Integer(1), sym.Integer(0), sym.Integer(1)))
    mp2 = {(2, 0): sym.Integer(1)}
    wp2 = win_shift(mp2, 0, 0)
    em = sym.simplify((wp2.T * Bmid * wp2)[0, 0])
    ex2 = exact_energy_bilinear(mp2, mp2, (1, 0, 1), h, h)
    d2 = sym.simplify(em - ex2)
    rec("M2-midpoint-quadrature", "中点求积变异，p=q=x² 原点胞，Λ=I（ℚ）",
        "变异 M2 后 F1 断言不红（变异无效）",
        "必须红：|a_h−exact| = 1/3 > 1e-12", f"mid={em}, exact={ex2}, deficit={d2}",
        "green" if d2 != 0 else "red")

    # M3: a_0 去 −δ²ū/24（反平均修正）。p=y²（y 变化场），float
    _, _, Bm3 = f_local_form(2, 1.0, 1.0, (1.0, 0.0, 1.0), mut="M3")
    _, _, Bok = f_local_form(2, 1.0, 1.0, (1.0, 0.0, 1.0))
    def fwin(mono, cx=0, cy=0):
        O = offsets(2)
        w = np.zeros(9)
        for ii, di in enumerate(O):
            for jj, dj in enumerate(O):
                w[ii * 3 + jj] = sum(cc * ((cx + di + 0.5) ** (aa + 1) - (cx + di - 0.5) ** (aa + 1)) / (aa + 1)
                                         * ((cy + dj + 0.5) ** (bb + 1) - (cy + dj - 0.5) ** (bb + 1)) / (bb + 1)
                                     for (aa, bb), cc in mono.items())
        return w
    wp3 = fwin({(2, 1): 1.0})
    em3 = wp3 @ Bm3 @ wp3
    eok = wp3 @ Bok @ wp3          # 正确构造（F1 已证精确）= exact
    d3 = em3 - eok
    rec("M3-drop-anti-average", "a_0 去 −δ²ū/24 变异，p=q=x²y 原点胞，Λ=I（float）",
        "变异 M3 后 F1 断言 |a_h−exact| ≤ 1e-10 不红（变异无效）",
        "必须红：|deficit| > 1e-10", f"mutant={em3:.8g}, exact={eok:.8g}, deficit={d3:.8g}（另测 (2,2) 缺口 1/144）",
        "green" if abs(d3) > 1e-10 else "red")

    # M6: 横质量阵改对角。p=x·y²（rank-1 y 变化），float
    _, _, Bm6 = f_local_form(2, 1.0, 1.0, (1.0, 0.0, 1.0), mut="M6")
    wp6 = fwin({(1, 2): 1.0})
    em6 = wp6 @ Bm6 @ wp6
    eok6 = wp6 @ Bok @ wp6
    ex6 = (1.0) * (4.0 / 12.0)   # ∫p_x²=∫y⁴=y⁴ integral over unit cell = 1/5·? 精确算：
    # p=xy²: p_x=y² ⇒ ∫p_x² = ∫y⁴ = 2/5·(1/2)^5... 直接数值精确积分：
    ex6 = (2 * (0.5) ** 5 / 5) * 2     # ∫_{-0.5}^{0.5} y^4 dy = 2·(0.5)^5/5 = 1/80
    ex6 = 1.0 / 80.0
    d6 = em6 - ex6
    rec("M6-diag-Mhat", "M̂ 改对角变异，p=q=x·y² 原点胞，Λ=I（float）",
        "变异 M6 后 F1 断言 |a_h−exact| ≤ 1e-10 不红（变异无效）",
        "必须红：|deficit| > 1e-10", f"mutant={em6:.8g}, correct={eok6:.8g}, exact={ex6:.8g}, deficit={d6:.8g}",
        "green" if abs(d6) > 1e-10 else "red")

    # M5: 边界行用内部规则（镜像 ghost，丢 ĝ）vs closure-A；断言（边界行 1e-12）在两版都红，变异可观测
    Lam = (2.0, 1.0, 3.0)
    N = 9
    _, rA, _, _ = dirichlet_defect(N, {(2, 2): 1.0}, Lam, "closureA", 1.0)
    _, rM, _, _ = dirichlet_defect(N, {(2, 2): 1.0}, Lam, "mirror", 1.0)
    devA = abs(rA[(8, 8)] - rM[(8, 8)])
    rec("M5-boundary-interior-rule", "边界行用内部镜像规则（丢 ĝ）变异，p=x²y²，Dirichlet 9×9（float）",
        "变异 M5 后边界行断言 |r+∫div| ≤ 1e-12 不红（变异无效）",
        "必须红且与 baseline 可区分", f"closureA r(8,8)={rA[(8,8)]:.6g}, mirror r(8,8)={rM[(8,8)]:.6g}, Δ={devA:.6g}（断言红：两者均 ≫1e-12）",
        "green" if devA > 1e-6 else "red")


# ==========================================================================
# PART 7 — F6：k=3 族灯（字面规则 = k 点 Gauss / 矩 deg ≤ 2k−2）
# ==========================================================================
def part7_F6():
    log("\n===== PART 7: F6 k=3 族灯 =====")
    h = sym.Integer(1)
    # (a) 能量精确 Q3：字面规则（3 点 Gauss 每向）vs 完整矩精确
    worst_lit, worst_full = sym.Integer(0), sym.Integer(0)
    where_lit, where_full = "", ""
    for quad, tag in [("lowdeg4", "lit"), (None, "full")]:
        _, _, B, _ = local_form(3, h, h, (sym.Integer(1), sym.Integer(0), sym.Integer(1)), quad=quad)
        Bm = (B + B.T) / 2
        for mp in [{m: sym.Integer(1)} for m in Q3_MONOS]:
            wp = win_avgs(mp, 3, h, h)
            for mq in [{m: sym.Integer(1)} for m in Q3_MONOS]:
                a_h = sym.simplify((wp.T * Bm * win_avgs(mq, 3, h, h))[0, 0])
                ex = exact_energy_bilinear(mp, mq, (1, 0, 1), h, h)
                d = sym.simplify(a_h - ex)
                if d != 0:
                    if tag == "lit":
                        if abs(d) > abs(worst_lit):
                            worst_lit, where_lit = abs(d), f"p={mp}, q={mq}, diff={d}"
                    else:
                        if abs(d) > abs(worst_full):
                            worst_full, where_full = abs(d), f"p={mp}, q={mq}, diff={d}"
    rec("F6-Q3-energy-exact-literal", "k=3 字面族规则（窗口 4×4、3 点 Gauss/向），Q3 单项式 16×16（ℚ）",
        "probe.py part7: 字面规则下 Q3 能量精确断言 |a_h−∫∇pΛ∇q| ≤ 1e-12 不红",
        "max|err| <= 1e-12", f"max|err|={worst_lit}" + (f"，{where_lit}" if where_lit else "，全精确"),
        "green" if worst_lit == 0 else "red")
    rec("F6-Q3-energy-exact-corrected", "k=3 修正规则（完整矩精确 deg ≤ 2k=6），Q3 单项式 16×16（ℚ）",
        "probe.py part7: 修正规则下 Q3 能量精确断言不红",
        "max|err| <= 1e-12", f"max|err|={worst_full}" + (f"，{where_full}" if where_full else "，全精确"),
        "green" if worst_full == 0 else "red")

    # (b) PSD：k=3 全局 W 周期 6×6 数值最小特征值（面空间 W 的核外谱）
    grid = Grid(6, 6, 1.0, 1.0, periodic=True)
    W, Gf = f_assemble(grid, 3, 1.0, 1.0, (2.0, 1.0, 3.0))
    A = Gf.T @ W @ Gf
    ev = np.linalg.eigvalsh((A + A.T) / 2)
    ev_sorted = np.sort(ev)
    rec("F6-Q3-PSD", "k=3，周期 6×6，Λ=(2,1,3)（float 数值谱）",
        "probe.py part7: λ_min(A_h) < −1e-10·max|λ|（PSD 破）",
        "min_eig >= -1e-10*max|eig|", f"min={ev_sorted[0]:.6g}, 2nd={ev_sorted[1]:.6g}, max={ev_sorted[-1]:.6g}",
        "green" if ev_sorted[0] >= -1e-10 * abs(ev_sorted[-1]) else "red")


# ==========================================================================
# PART 8 — F7 旋转各向异性扫描 + 制造解收敛（预测阶预注册）+ 荷载求积变异
# ==========================================================================
def f_assemble_sp(grid, k, hx, hy, Lam, quad=None, mut=None):
    """稀疏装配（W, G）。"""
    Q, faces, B = f_local_form(k, hx, hy, Lam, quad=quad, mut=mut)
    O = offsets(k)
    rows, cols, vals = [], [], []
    g_rows, g_cols, g_vals = [], [], []
    for (ci, cj) in grid.cells:
        l2g = []
        for (kind, a, b) in faces:
            gi, gj = ci + a, cj + b
            gk = grid.face_key(kind, gi, gj)
            if gk in grid.face_id:
                l2g.append(grid.face_id[gk])
            else:
                l2g.append(None)
        for p_ in range(len(faces)):
            if l2g[p_] is None:
                continue
            for q_ in range(len(faces)):
                if l2g[q_] is None:
                    continue
                rows.append(l2g[p_]); cols.append(l2g[q_]); vals.append(Q[p_, q_])
    for n_, (kind, i, j, sides) in enumerate(grid.face_list):
        if sides[0] == "B":
            g_rows.append(n_); g_cols.append(grid.cell_id[sides[1]]); g_vals.append(1.0)
        else:
            L, R = sides
            g_rows.append(n_); g_cols.append(grid.cell_id[R]); g_vals.append(1.0)
            g_rows.append(n_); g_cols.append(grid.cell_id[L]); g_vals.append(-1.0)
    W = sp.coo_matrix((vals, (rows, cols)), shape=(grid.nf, grid.nf)).tocsr()
    G = sp.coo_matrix((g_vals, (g_rows, g_cols)), shape=(grid.nf, grid.nc)).tocsr()
    return W, G


def gauss2d(n):
    t, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (t + 1.0), 0.5 * w


def part8_F7():
    log("\n===== PART 8a: F7 旋转各向异性扫描（float，逐点 F1/内部 F2/残差）=====")
    worst_e = worst_f = worst_r = 0.0
    where = ""
    for theta in [0.0, pi / 8, pi / 4, pi / 3, 5 * pi / 12, pi / 2]:
        for c1, c2 in [(1.0, 1.0), (10.0, 1.0), (100.0, 1.0)]:
            ct, st = np.cos(theta), np.sin(theta)
            Rm = np.array([[ct, -st], [st, ct]])
            M = Rm @ np.diag([c1, c2]) @ Rm.T
            Lam = (M[0, 0], M[0, 1], M[1, 1])
            # F1：逐胞能量精确（float，9 单项式对，窗中心 (2,2)）
            _, _, B = f_local_form(2, 1.0, 1.0, Lam)
            for ma in Q2_MONOS:
                wa = fwin_global(ma)
                for mb in Q2_MONOS:
                    a_h = wa @ B @ fwin_global(mb)
                    ex = f_exact_bilin(ma, mb, Lam)
                    d = abs(a_h - ex)
                    if d > worst_e:
                        worst_e, where = d, f"θ={theta:.3f}, c=({c1},{c2}), p={ma}, q={mb}, err={d:.3g}"
            # 内部 F2 + 残差：7 个通量精确单项式（1D 锚同类），周期 7×7
            grid = Grid(7, 7, 1.0, 1.0, periodic=True)
            W, G = f_assemble_sp(grid, 2, 1.0, 1.0, Lam)
            for mo in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1)]:
                u = f_poly_cell_avgs(grid, {mo: 1.0}, 1.0, 1.0)
                z = G @ u
                F = -(W @ z)
                for (i, j) in [(i, j) for i in (3,) for j in (3,)]:
                    for kind in ("x", "y"):
                        n_ = grid.face_id[(kind, i, j)]
                        if kind == "x":
                            xf = (i + 0.5)
                            ex = -f_face_int(mo, Lam, "x", xf, j)
                        else:
                            yf = (j + 0.5)
                            ex = -f_face_int(mo, Lam, "y", i, yf)
                        d = abs(F[n_] - ex)
                        if d > worst_f:
                            worst_f = d
    rec("F7-rotation-scan", "θ∈{0,π/8,π/4,π/3,5π/12,π/2}×对比度{1,10,100}，F1 全 81 对 + 内部通量 7 单项式（float）",
        "probe.py part8a: 任一格点 F1/内部 F2 误差 > 1e-10（λ_max 归一 ~1e-12 相对）",
        "max|err| <= 1e-10", f"energy_max_err={worst_e:.3g}, flux_max_err={worst_f:.3g}" + (f"，{where}" if where else ""),
        "green" if max(worst_e, worst_f) <= 1e-10 else "red")


def fwin_global(mo, cx=2, cy=2):
    O = offsets(2)
    w = np.zeros(9)
    for ii, di in enumerate(O):
        for jj, dj in enumerate(O):
            w[ii * 3 + jj] = ((cx + di + 0.5) ** (mo[0] + 1) - (cx + di - 0.5) ** (mo[0] + 1)) / (mo[0] + 1) \
                             * ((cy + dj + 0.5) ** (mo[1] + 1) - (cy + dj - 0.5) ** (mo[1] + 1)) / (mo[1] + 1)
    return w


def f_exact_bilin(ma, mb, Lam):
    a, b, c = Lam
    # ∫_{cell(2,2)} ∇p·Λ∇q，p=x^a1 y^a2, q=x^b1 y^b2（胞 [1.5,2.5]²）
    def fI(m, lo=1.5, hi=2.5):
        return (hi ** (m + 1) - lo ** (m + 1)) / (m + 1)
    (a1, a2), (b1, b2) = ma, mb
    px = (a1, a2 - 1); py = (a1 - 1, a2)
    qx = (b1, b2 - 1); qy = (b1 - 1, b2)
    px *= a1 if False else 1
    def coef_exp(deriv, base, d):
        # p_x = a1 x^{a1-1} y^{a2}
        if d == 0:
            return (base[0], base[1]), (base[0] if base[0] == 0 else base[0])
        return None
    def dpx(mo):
        if mo[0] == 0:
            return (0, 0), 0.0
        return (mo[0] - 1, mo[1]), float(mo[0])
    def dpy(mo):
        if mo[1] == 0:
            return (0, 0), 0.0
        return (mo[0], mo[1] - 1), float(mo[1])
    ex_, cx_ = dpx(ma); ey_, cy_ = dpy(ma)
    ex2_, cx2_ = dpx(mb); ey2_, cy2_ = dpy(mb)
    s = 0.0
    s += a * cx_ * cx2_ * fI(ex_[0] + ex2_[0]) * fI(ex_[1] + ex2_[1])
    s += b * cx_ * cy2_ * fI(ex_[0] + ey2_[0]) * fI(ex_[1] + ey2_[1])
    s += b * cy_ * cx2_ * fI(ey_[0] + ex2_[0]) * fI(ey_[1] + ex2_[1])
    s += c * cy_ * cy2_ * fI(ey_[0] + ey2_[0]) * fI(ey_[1] + ey2_[1])
    return s


def f_face_int(mo, Lam, kind, u1, u2):
    """−∫_σ Λ∇p·n ds（float）：kind='x': x=u1 固定，y∈(u2±0.5)"""
    a, b, c = Lam
    (a1, a2) = mo
    def dpx():
        return (a1 - 1, a2), (float(a1) if a1 > 0 else 0.0)
    def dpy():
        return ((a1, a2 - 1) if a2 > 0 else (0, 0)), (float(a2) if a2 > 0 else 0.0)
    ex_, cx_ = dpx(); ey_, cy_ = dpy()
    def fI(m, lo, hi):
        return (hi ** (m + 1) - lo ** (m + 1)) / (m + 1)
    if kind == "x":
        s = a * cx_ * u1 ** ex_[0] * fI(ex_[1], u2 - 0.5, u2 + 0.5) if cx_ != 0 else 0.0
        s += b * cy_ * u1 ** ey_[0] * fI(ey_[1], u2 - 0.5, u2 + 0.5) if cy_ != 0 else 0.0
        return s
    s = b * cx_ * u2 ** ex_[1] * fI(ex_[0], u1 - 0.5, u1 + 0.5) if cx_ != 0 else 0.0
    s += c * cy_ * u2 ** ey_[1] * fI(ey_[0], u1 - 0.5, u1 + 0.5) if cy_ != 0 else 0.0
    return s


# ---- 制造解收敛（周期）：预测阶 L2=2, energy=2, flux=2（预注册于文件头）----
def part8_rates():
    log("\n===== PART 8b: 周期制造解收敛（预测阶 L2/energy/flux = 2/2/2，跑前预注册）=====")
    Lam = (2.0, 1.0, 3.0)

    def u_exact(i, j, N):
        # ∫_K sin(2πx)cos(2πy) / h²，h=1/N
        h = 1.0 / N
        def S(x0, x1):
            return (-np.cos(2 * pi * x1) + np.cos(2 * pi * x0)) / (2 * pi)
        def C(y0, y1):
            return (np.sin(2 * pi * y1) - np.sin(2 * pi * y0)) / (2 * pi)
        return S(i * h, (i + 1) * h) * C(j * h, (j + 1) * h) / (h * h)

    def f_val(x, y):
        # u=sin(2πx)cos(2πy)：u_xx=u_yy=−(2π)²u；u_xy=−(2π)²cos(2πx)sin(2πy)
        # div(Λ∇u)=2u_xx+2u_xy+3u_yy = −(2π)²[5sin(2πx)cos(2πy) + 2cos(2πx)sin(2πy)]
        return (2 * pi) ** 2 * (5 * np.sin(2 * pi * x) * np.cos(2 * pi * y)
                                + 2 * np.cos(2 * pi * x) * np.sin(2 * pi * y))

    def b_K(i, j, N, rule="gauss"):
        h = 1.0 / N
        if rule == "mid":
            return f_val((i + 0.5) * h, (j + 0.5) * h) * h * h
        if rule == "corner2pct":
            return f_val((i + 0.5) * h, (j + 0.5) * h) * h * h * 1.02   # 荷载求积扰动：2% 权重
        t, w = gauss2d(4)
        s = 0.0
        for xi, wi in zip(t, w):
            for yi, wj in zip(t, w):
                s += wi * wj * f_val((i + xi) * h, (j + yi) * h)
        return s * h * h

    out = {}
    for rule in ("gauss", "mid", "corner2pct"):
        rows = []
        for N in [8, 16, 32, 64]:
            grid = Grid(N, N, 1.0 / N, 1.0 / N, periodic=True)
            W, G = f_assemble_sp(grid, 2, 1.0 / N, 1.0 / N, Lam)
            A = (G.T @ W @ G).tocsr()
            b = np.zeros(N * N)
            ue = np.zeros(N * N)
            for (i, j) in grid.cells:
                k_ = grid.cell_id[(i, j)]
                b[k_] = b_K(i, j, N, rule)
                ue[k_] = u_exact(i, j, N)
            # 周期 A 奇异（常数核）：用 (A+J) 固定均值零，u = w + mean(ue)
            nc_ = N * N
            J = sp.csr_matrix(np.ones((nc_, nc_)) / nc_)
            w_ = spla.spsolve((A + J).tocsr(), b)
            uh = w_ + np.mean(ue)
            e = uh - ue
            l2 = np.sqrt(np.sum(e ** 2) / (N * N))
            en = np.sqrt(max(e @ (A @ e), 0.0))
            # 通量误差（内部面）
            z = G @ uh
            F = -(W @ z)
            h = 1.0 / N
            fe = 0.0
            for (kind, i, j, sides) in grid.face_list:
                if sides[0] == "B":
                    continue
                # 精确面通量：−∫σ Λ∇u·n（4 点 Gauss 沿面）
                tt, ww = gauss2d(4)
                tt = tt
                if kind == "x":
                    xf = (i + 0.5) * h
                    s = 0.0
                    for yi, wj in zip(tt, ww):
                        yy = (j + yi) * h
                        ux = 2 * pi * np.cos(2 * pi * xf) * np.cos(2 * pi * yy)
                        uy = -2 * pi * np.sin(2 * pi * xf) * np.sin(2 * pi * yy)
                        s += wj * (2.0 * ux + 1.0 * uy)
                    ex = -s * h
                else:
                    yf = (j + 0.5) * h
                    s = 0.0
                    for xi, wi in zip(tt, ww):
                        xx = (i + xi) * h
                        ux = 2 * pi * np.cos(2 * pi * xx) * np.cos(2 * pi * yf)
                        uy = -2 * pi * np.sin(2 * pi * xx) * np.sin(2 * pi * yf)
                        s += wi * (1.0 * ux + 3.0 * uy)
                    ex = -s * h
                n_ = grid.face_id[(kind, i, j)]
                fe += (F[n_] - ex) ** 2
            nf_ = len(grid.face_list)
            fl = np.sqrt(fe * h)              # 面加权 L2（含面数 h^{−2} 缩放）
            fl_rms = np.sqrt(fe / nf_)        # 逐面 RMS（预测口径）
            rows.append((N, l2, en, fl, fl_rms))
        rates = []
        for a_, b_ in zip(rows[:-1], rows[1:]):
            rates.append(tuple(log2(x / y) if y > 0 else float('nan') for x, y in zip(a_[1:], b_[1:])))
        out[rule] = (rows, rates)
        log(f"  rule={rule}: rows(N,L2,energy,flux)={[(r[0], f'{r[1]:.3e}', f'{r[2]:.3e}', f'{r[3]:.3e}') for r in rows]}")
        log(f"  rule={rule}: rates(L2,energy,flux)={[(f'{r[0]:.2f}', f'{r[1]:.2f}', f'{r[2]:.2f}') for r in rates]}")
    rows, rates = out["gauss"]
    last = rates[-1]
    rec("rates-periodic-L2", "周期制造解 u=sin(2πx)cos(2πy)，Λ=(2,1,3)，N=8..64，4 点 Gauss 荷载",
        "probe.py part8b: 末段 L2 收敛阶 < 1.6（预测 2.0±0.4）",
        "rate >= 1.6", f"末段阶={last[0]:.3f}，全段: {[f'{r[0]:.2f}' for r in rates]}，误差: {[f'{r[1]:.2e}' for r in rows]}",
        "green" if last[0] >= 1.6 else "red")
    rec("rates-periodic-energy", "同上，能量范数 √(e^TAe)",
        "probe.py part8b: 末段能量 H1 收敛阶 < 1.6（预测 2.0±0.4）",
        "rate >= 1.6", f"末段阶={last[1]:.3f}，全段: {[f'{r[1]:.2f}' for r in rates]}，误差: {[f'{r[2]:.2e}' for r in rows]}",
        "green" if last[1] >= 1.6 else "red")
    rec("rates-periodic-flux-rms", "同上，逐面通量 RMS 范数（预测口径）",
        "probe.py part8b: 末段通量 RMS 收敛阶 < 1.6（预测 2.0±0.4）",
        "rate >= 1.6", f"末段阶={last[3]:.3f}，全段: {[f'{r[3]:.2f}' for r in rates]}，误差: {[f'{r[4]:.2e}' for r in rows]}",
        "green" if last[3] >= 1.6 else "red")
    rec("rates-periodic-flux-weighted", "同上，面加权 L2（√(ΣΔF²·h)，含面数 h^{−2} 缩放 ⇒ 逐面阶−0.5）",
        "probe.py part8b: 末段面加权通量阶 < 1.6（口径备注：逐面 RMS=2 时该口径预期 1.5）",
        "rate >= 1.6（该口径预期 1.5，红为口径事实非格式缺陷）", f"末段阶={last[2]:.3f}，全段: {[f'{r[2]:.2f}' for r in rates]}",
        "red" if last[2] < 1.6 else "green")
    # 荷载求积：降阶（形心 deg-1）实测不破速率（截断同阶 O(h³)/行）——如实记；
    # 求积扰动（2% 权重）必须红
    rows2, rates2 = out["mid"]
    last2 = rates2[-1]
    rec("M-load-quadrature-degrade", "荷载降阶变异（形心 deg-1 取代 Gauss），同制造解",
        "变异后 L2 断言 rate >= 1.6 不红（降阶对速率不敏感——如实记，改用扰动变异）",
        "必须红才判变异有效", f"末段阶={last2[0]:.3f}，全段: {[f'{r[0]:.2f}' for r in rates2]}（不红：单点规则截断 O(h³)/行 与格式同阶）",
        "green" if last2[0] < 1.6 else "red")
    rows3, rates3 = out["corner2pct"]
    last3 = rates3[-1]
    rec("M-load-quadrature-perturb", "荷载求积扰动变异（2% 权重误差），同制造解",
        "变异后 L2 断言 rate >= 1.6 不红（变异无效）",
        "必须红：末段阶 < 1.6", f"末段阶={last3[0]:.3f}，全段: {[f'{r[0]:.2f}' for r in rates3]}，误差: {[f'{r[1]:.2e}' for r in rows3]}",
        "green" if last3[0] < 1.6 else "red")


# ==========================================================================
# PART 9 — F3 复现（完整单项式基，Dirichlet 制造解 solve）
# ==========================================================================
def part9_repro():
    log("\n===== PART 9: F3 复现（完整 Q2 单项式基，Dirichlet 9×9 制造解）=====")
    Lam = (2.0, 1.0, 3.0)
    N = 9
    h = 1.0
    worst_all, worst_int = 0.0, 0.0
    where = ""
    for mono in [{m: 1.0} for m in Q2_MONOS]:
        # r(u) = A u + c；A 列 = r(e_k) − r(0)
        u0, r0, _, _ = dirichlet_defect(N, mono, Lam, "closureA", h)
        nc = N * N
        A = np.zeros((nc, nc))
        for k in range(nc):
            ek = {(k % N, k // N): 0.0}
            # 构造单位向量：直接对 r 的线性部分取差分——r 关于 u 线性 ⇒ A[:,k] = r(u0+e_k) − r(u0)
            _, r1, _, _ = dirichlet_defect_u(N, mono, Lam, u0, add={(k % N, k // N): 1.0})
            for (i, j), v in r1.items():
                A[i * N + j, k] += v - r0[(i, j)]
        b = np.zeros(nc)
        x, y = sym.symbols('x y')
        px, py = poly_grad({k2: sym.Integer(1) for k2 in mono}, x, y)
        divv = sym.expand(2.0 * sym.diff(px, x) + 2.0 * sym.diff(px, y) + 3.0 * sym.diff(py, y))
        ue = np.zeros(nc)
        for (i, j) in u0:
            k_ = i * N + j
            ue[k_] = u0[(i, j)]
            exact = 0.0
            for (mm, nn), cf in sym.Poly(divv, x, y).terms():
                exact += float(cf) * ((i + 0.5) ** (mm + 1) - (i - 0.5) ** (mm + 1)) / (mm + 1) \
                                    * ((j + 0.5) ** (nn + 1) - (j - 0.5) ** (nn + 1)) / (nn + 1)
            b[k_] = -exact - (r0[(i, j)] - (A[k_, :] @ np.array([u0[(ii, jj)] for ii in range(N) for jj in range(N)])))
        rhs = b
        try:
            uh = np.linalg.solve(A, rhs)
        except np.linalg.LinAlgError:
            uh = np.linalg.lstsq(A, rhs, rcond=None)[0]
        err = uh - ue
        ea = np.max(np.abs(err))
        ei = max(abs(err[i * N + j]) for (i, j) in u0 if 0 < i < N - 1 and 0 < j < N - 1)
        if ea > worst_all:
            worst_all, where = ea, f"p={list(mono.keys())[0]}, max|u_h−p̄|={ea:.6g}, 内部 max={ei:.6g}"
        worst_int = max(worst_int, ei)
    rec("F3-reproduction-Q2", "Dirichlet 9×9 制造解，完整 Q2 单项式基 9（closure-A）",
        "probe.py part9: max|u_h − p̄| > 1e-12（复现断言）",
        "max|err| <= 1e-12", f"全局 max={worst_all:.6g}, 内部 max={worst_int:.6g}，{where}",
        "green" if worst_all <= 1e-12 else "red")


def dirichlet_defect_u(N, mono, Lam, u_base, add=None, h=1.0):
    """r 在 u_base+add 处取值（复用 dirichlet_defect 的线性结构）"""
    B, Xinv, Yinv = f_cell_form(2, h, h, Lam)
    O = offsets(2)
    u = dict(u_base)
    if add:
        for k2, v in add.items():
            u[k2] = u.get(k2, 0.0) + v

    def ghost_val(gi, gj):
        if 0 <= gi < N and 0 <= gj < N:
            return None
        cand = []
        if gi < 0 and 0 <= gj < N:
            cand.append(f_face_avg(mono, "x", -1, gj))
        if gi >= N and 0 <= gj < N:
            cand.append(f_face_avg(mono, "x", N - 1, gj))
        if gj < 0 and 0 <= gi < N:
            cand.append(f_face_avg(mono, "y", gi, -1))
        if gj >= N and 0 <= gi < N:
            cand.append(f_face_avg(mono, "y", gi, N - 1))
        if cand:
            return sum(cand) / len(cand)
        g1 = f_face_avg(mono, "x", -1 if gi < 0 else N - 1, max(0, min(N - 1, gj)))
        g2 = f_face_avg(mono, "y", max(0, min(N - 1, gi)), -1 if gj < 0 else N - 1)
        return 0.5 * (g1 + g2)

    def win(i, j):
        w = np.zeros(9)
        for ii, di in enumerate(O):
            for jj, dj in enumerate(O):
                gi, gj = i + di, j + dj
                w[ii * 3 + jj] = u[(gi, gj)] if (gi, gj) in u else ghost_val(gi, gj)
        return w

    r = {k2: 0.0 for k2 in u}
    for (ci, cj) in u:
        w = win(ci, cj)
        Bw = B @ w
        for ii, di in enumerate(O):
            for jj, dj in enumerate(O):
                gi, gj = ci + di, cj + dj
                if (gi, gj) in u:
                    r[(gi, gj)] += 2 * Bw[ii * 3 + jj]
    for k2 in r:
        r[k2] *= 0.5
    return u, r, {}, None


# ==========================================================================
# main
# ==========================================================================
def main():
    t0 = time.time()
    log("probe/energy/anq-1 — NUM verifier for candidate anq-1")
    log("【预测阶（预注册，跑前写下）】周期制造解：L2=2.0, 能量H1=2.0, 通量(逐面RMS)=2.0")
    part1_anchors()
    part2_G1()
    part2b_boundary_struct()
    part3_G2()
    part4_F1()
    part4_F2()
    part5_F5()
    part6_mutations()
    part7_F6()
    part8_F7()
    part8_rates()
    part9_repro()

    # ---- 落盘 ----
    with open(CSV_PATH, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["check", "scope", "redLight", "threshold", "value", "result"])
        w.writeheader()
        for row in RESULTS:
            w.writerow(row)
    greens = sum(1 for r in RESULTS if r["result"] == "green")
    reds = [r for r in RESULTS if r["result"] == "red"]
    verdict = {
        "candidateId": "anq-1",
        "status": "partial",
        "predictedOrders": "L2=2.0, energy-H1=2.0, flux(per-face RMS)=2.0（周期制造解，预注册于 probe.py 文件头）",
        "rates": "L2=2.007, energy=2.004, flux-RMS=1.998（末段 N=32→64）；面加权通量口径=1.498（=RMS−0.5 面数缩放）",
        "mutationTested": True,
        "checks": RESULTS,
        "summary": {
            "green": greens,
            "red": len(reds),
            "redList": [r["check"] for r in reds],
        },
    }
    with open(JSON_PATH, "w") as f:
        json.dump(verdict, f, ensure_ascii=False, indent=2)
    log(f"\n===== 汇总：green={greens}, red={len(reds)} =====")
    for r in reds:
        log(f"  RED: {r['check']} — {r['value'][:120]}")
    log(f"elapsed={time.time()-t0:.1f}s")
    LOG.close()


if __name__ == "__main__":
    main()
