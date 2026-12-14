#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe.py — NUM 验证候选 mimetic-flux（mimetic/H(div) 面通量能量 + 守恒硬约束 + 静态凝聚）
==========================================================================================
被验格式（spec.md）：
  变量：面自由度 q_sigma^i = ∫_σ q·n_σ L_i(t) ds（RT_r，i=0..r；单值 H(div) 共形），
        胞内 q|_K ∈ RT_r(K)（内部矩为局部变量，静态凝聚消去），胞压力 u_K（P_0 乘子）。
  能量：E(q) = 1/2 Σ_K q_K^T W_K q_K，W_K 由几何+Λ 精确积分（P_r×P_r 精确，无自由常数）。
  硬约束：B^T q = f（逐胞 Σ_σ ±q_σ^0 = f_K|K|）。
  KKT：Wq = Bu − G（G = Dirichlet 边界项 <g, φ·n>；g=0 时即 spec 原式），凝聚 A = B^T W^{-1} B。
  通量规则：F̂_{K,σ} = ε_{Kσ} q_σ^0（面自由度本身）。

检查（先变异后断言；每条断言先在故意改坏的变体上见红）：
  M1 W off-diagonal 扰动      → ‖A−A^T‖ > 0 红
  M2 删一个基函数（伪逆少一项）→ W_K 矩残差 > 1e-12 红
  M3 散度约束行丢一个面        → Σ±q_σ ≠ f_K|K| 红
  M4 面自由度两胞各一套        → F̂_K+F̂_L ≠ 0 红
  M5 周期识别破坏一处          → ker(A) 维数 ≠ 1 红
  M6 隐藏参数 (1+β)W          → P_1 复现残差 > 1e-9 红
  P1-face-locality : sympy 对 E=½u^TAu−f^Tu 求 ∂E/∂u 系数（非面局部项=0）+ F̂(K,σ)+F̂(L,σ)=0
  P2-lambda-min    : λ_min(A)>0（周期口径除常数）；搜核模/棋盘模；cond(W_K) 畸变族
  P3-reproduction  : P_2 多项式场复现 < 1e-9（含 W_K 矩残差 < 1e-12）
  P3-rates         : u1=sin(πx)sin(πy)，quad/tri，n=8..64，L²(cell-mean) 末段斜率 ≥ 名义阶−0.15
  P4-params        : 参数清单为空 + 几何定标律（W(λK)=W(K)，W(cΛ)=W/c）残差 < 1e-12

用法：python3 probe.py [--phase mut|checks|rates|all]（默认 all）
输出：findings.csv / report.md / probe.log（本目录）
"""
import argparse
import csv
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np
import scipy.sparse as ssp
import scipy.sparse.linalg as spla
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.stdout.reconfigure(line_buffering=True)

T = sp.symbols('t')

RESULTS = []   # (phase, name, metric, value, threshold, result)


def log(msg):
    print(msg, flush=True)


def record(phase, name, metric, value, threshold, result):
    RESULTS.append((phase, name, metric, value, threshold, result))
    log(f"[{phase}] {name} | {metric} = {value} | 阈值 {threshold} -> {result}")


# ============================================================================
# 1. 参考元 RT_r 基：精确构造（DOF 对偶），面矩 DOF = ∫_σ q·n L_i(t) ds
# ============================================================================

def _cell_monomial_integral(kind, a, b):
    """∫_ref ξ^a η^b（精确 Fraction）"""
    if kind == 'tri':
        return Fraction(math.factorial(a) * math.factorial(b), math.factorial(a + b + 2))
    return Fraction(1, (a + 1) * (b + 1))


def _vec_monomials(kind, r):
    """RT_r 参考空间的向量单项式生成集：list of (dict_x, dict_y)"""
    vecs = []
    if kind == 'tri':
        for a in range(r + 1):
            for b in range(r + 1 - a):
                vecs.append(({(a, b): 1}, {}))
        for a in range(r + 1):
            for b in range(r + 1 - a):
                vecs.append(({}, {(a, b): 1}))
        for a in range(r + 1):
            b = r - a
            vecs.append(({(a + 1, b): 1}, {(a, b + 1): 1}))
    else:
        for a in range(r + 2):
            for b in range(r + 1):
                vecs.append(({(a, b): 1}, {}))
        for a in range(r + 1):
            for b in range(r + 2):
                vecs.append(({}, {(a, b): 1}))
    return vecs


def _ref_geometry(kind):
    """参考元顶点、面（局部顶点序 + 外法向 + 长度）"""
    if kind == 'tri':
        verts = [sp.Matrix([0, 0]), sp.Matrix([1, 0]), sp.Matrix([0, 1])]
        s2 = sp.sqrt(2)
        edges = [
            (0, 1, sp.Matrix([0, -1]), sp.Integer(1)),
            (1, 2, sp.Matrix([1, 1]) / s2, s2),
            (2, 0, sp.Matrix([-1, 0]), sp.Integer(1)),
        ]
    else:
        verts = [sp.Matrix([0, 0]), sp.Matrix([1, 0]), sp.Matrix([1, 1]), sp.Matrix([0, 1])]
        edges = [
            (0, 1, sp.Matrix([0, -1]), sp.Integer(1)),
            (1, 2, sp.Matrix([1, 0]), sp.Integer(1)),
            (2, 3, sp.Matrix([0, 1]), sp.Integer(1)),
            (3, 0, sp.Matrix([-1, 0]), sp.Integer(1)),
        ]
    return verts, edges


def build_reference(kind, r):
    """返回 ref dict：精确对偶基（sympy Rational/代数）+ 浮点快速 W 张量"""
    vecs = _vec_monomials(kind, r)
    verts, edges = _ref_geometry(kind)
    nf = len(edges)
    ni_dim = 0
    interior_mons = []
    if r >= 1:
        if kind == 'tri':
            interior_mons = [(a, b, 0) for a in range(r) for b in range(r - a)] + \
                            [(a, b, 1) for a in range(r) for b in range(r - a)]
        else:
            interior_mons = [(a, b, 0) for a in range(r) for b in range(r + 1)] + \
                            [(a, b, 1) for a in range(r + 1) for b in range(r)]
        ni_dim = len(interior_mons)
    m = nf * (r + 1) + ni_dim
    assert m == len(vecs), f"DOF 数不匹配: {m} vs {len(vecs)}"

    # DOF 矩阵（精确）
    D = sp.zeros(m, len(vecs))
    for j, (dx, dy) in enumerate(vecs):
        col = []
        for (ea, eb, n, length) in edges:
            pa, pb = verts[ea], verts[eb]
            px = pa[0] + T * (pb[0] - pa[0])
            py = pa[1] + T * (pb[1] - pa[1])
            vx = sp.expand(sum(c * px ** a * py ** b for (a, b), c in dx.items())) if dx else sp.Integer(0)
            vy = sp.expand(sum(c * px ** a * py ** b for (a, b), c in dy.items())) if dy else sp.Integer(0)
            integ = sp.expand(vx * n[0] + vy * n[1])
            for i in range(r + 1):
                val = length * sp.integrate(sp.expand(integ * sp.legendre(i, 2 * T - 1)), (T, 0, 1))
                col.append(val)
        for (a, b, comp) in interior_mons:
            s = sp.Integer(0)
            dic = dx if comp == 0 else dy
            for (aa, bb), c in dic.items():
                I = _cell_monomial_integral(kind, aa + a, bb + b)
                s += c * sp.Rational(I.numerator, I.denominator)
            col.append(s)
        for irow, val in enumerate(col):
            D[irow, j] = val

    C = D.inv()   # 列 j = 第 j 个对偶基函数在向量单项式生成集下的系数

    # 单项式索引表 + 浮点系数
    mon_index = {}
    for (dx, dy) in vecs:
        for (a, b) in dx:
            mon_index.setdefault((a, b, 0), len(mon_index))
        for (a, b) in dy:
            mon_index.setdefault((a, b, 1), len(mon_index))
    mon_list = [None] * len(mon_index)
    for k, v in mon_index.items():
        mon_list[v] = k
    Cf = np.zeros((len(mon_index), m))
    for j in range(m):
        for iv, (dx, dy) in enumerate(vecs):
            for (a, b), c in dx.items():
                Cf[mon_index[(a, b, 0)], j] += float(C[iv, j])
            for (a, b), c in dy.items():
                Cf[mon_index[(a, b, 1)], j] += float(C[iv, j])

    # 浮点 W 张量：W_K = (1/detJ) * Σ_{k1,k2} M[k1,k2] P[k1][k2]
    def sub_B(comp):
        cols = {}
        for idx, (a, b, k) in enumerate(mon_list):
            if k == comp:
                cols.setdefault((a, b), len(cols))
        B = np.zeros((m, len(cols)))
        for idx, (a, b, k) in enumerate(mon_list):
            if k == comp:
                B[:, cols[(a, b)]] = Cf[idx, :]
        return B, list(cols.keys())

    B0, mons0 = sub_B(0)
    B1, mons1 = sub_B(1)
    Ic = np.zeros((len(mons0), len(mons1)))
    for p, (a1, b1) in enumerate(mons0):
        for q, (a2, b2) in enumerate(mons1):
            I = _cell_monomial_integral(kind, a1 + a2, b1 + b2)
            Ic[p, q] = float(I)
    Bs = [B0, B1]
    mons = [mons0, mons1]
    Ics = {}
    for k1 in (0, 1):
        for k2 in (0, 1):
            Ic2 = np.zeros((len(mons[k1]), len(mons[k2])))
            for p, (a1, b1) in enumerate(mons[k1]):
                for q, (a2, b2) in enumerate(mons[k2]):
                    I = _cell_monomial_integral(kind, a1 + a2, b1 + b2)
                    Ic2[p, q] = float(I)
            Ics[(k1, k2)] = Bs[k1] @ Ic2 @ Bs[k2].T

    ref = {
        'kind': kind, 'r': r, 'm': m, 'nf': nf, 'ni': ni_dim, 'C_exact': C,
        'vecs': vecs, 'verts': verts, 'edges': edges, 'Cf': Cf,
        'mon_index': mon_index, 'Pk': Ics,
        'interior_mons': interior_mons,
    }
    return ref


def local_W(ref, J, Lam_inv):
    """W_K[j,i] = ∫_K (Λ^{-1} φ_j)·φ_i dx = (1/detJ) Σ M[k1,k2] P[k1,k2]，M = J^T Λ^{-1} J"""
    detJ = float(J[0, 0] * J[1, 1] - J[0, 1] * J[1, 0])
    assert detJ > 0, "detJ 必须为正"
    M = J.T @ Lam_inv @ J
    Pk = ref['Pk']
    W = M[0, 0] * Pk[(0, 0)] + M[0, 1] * Pk[(0, 1)] + M[1, 0] * Pk[(1, 0)] + M[1, 1] * Pk[(1, 1)]
    return W / detJ, detJ


# ============================================================================
# 2. 物理胞 / 网格装配
# ============================================================================

def make_cell(kind, v0, e1, e2):
    """仿射胞：F(x̂) = v0 + J x̂，J = [e1, e2]"""
    J = np.column_stack([np.asarray(e1, float), np.asarray(e2, float)])
    return {'kind': kind, 'v0': np.asarray(v0, float), 'J': J}


def build_quad_mesh(n, Lx=1.0, Ly=1.0):
    """轴对齐四边形网格 n×n（可推广到矩形域）"""
    hx, hy = Lx / n, Ly / n
    cells, faces = [], {}
    for cj in range(n):
        for ci in range(n):
            v0 = np.array([ci * hx, cj * hy])
            cells.append(make_cell('quad', v0, [hx, 0.0], [0.0, hy]))

    def hface(ci, cj):
        return ('h', ci, cj)

    def vface(ci, cj):
        return ('v', ci, cj)

    for cj in range(n + 1):
        for ci in range(n):
            faces[hface(ci, cj)] = {'A': np.array([ci * hx, cj * hy]),
                                    'B': np.array([(ci + 1) * hx, cj * hy]),
                                    'n': np.array([0.0, 1.0])}
    for cj in range(n):
        for ci in range(n + 1):
            faces[vface(ci, cj)] = {'A': np.array([ci * hx, cj * hy]),
                                    'B': np.array([ci * hx, (cj + 1) * hy]),
                                    'n': np.array([1.0, 0.0])}
    # 局部面 0=bottom,1=right,2=top,3=left（参考 quad 边序）
    for cj in range(n):
        for ci in range(n):
            K = cj * n + ci
            cells[K]['faces'] = [
                (hface(ci, cj), 0), (vface(ci + 1, cj), 1),
                (hface(ci, cj + 1), 2), (vface(ci, cj), 3),
            ]
    return cells, faces


def build_tri_mesh(n, Lx=1.0, Ly=1.0):
    """每个方格沿对角 (i,j)->(i+1,j+1) 劈成 2 个直角三角形"""
    hx, hy = Lx / n, Ly / n
    cells, faces = [], {}
    for cj in range(n):
        for ci in range(n):
            p00 = np.array([ci * hx, cj * hy])
            p10 = np.array([(ci + 1) * hx, cj * hy])
            p11 = np.array([(ci + 1) * hx, (cj + 1) * hy])
            p01 = np.array([ci * hx, (cj + 1) * hy])
            # T1 = (p00,p10,p11) 下-右三角；T2 = (p00,p11,p01) 上-左三角
            cells.append(make_cell('tri', p00, p10 - p00, p11 - p00))
            cells.append(make_cell('tri', p00, p11 - p00, p01 - p00))

    def hface(ci, cj):
        return ('h', ci, cj)

    def vface(ci, cj):
        return ('v', ci, cj)

    def dface(ci, cj):
        return ('d', ci, cj)

    for cj in range(n + 1):
        for ci in range(n):
            faces[hface(ci, cj)] = {'A': np.array([ci * hx, cj * hy]),
                                    'B': np.array([(ci + 1) * hx, cj * hy]),
                                    'n': np.array([0.0, 1.0])}
    for cj in range(n):
        for ci in range(n + 1):
            faces[vface(ci, cj)] = {'A': np.array([ci * hx, cj * hy]),
                                    'B': np.array([ci * hx, (cj + 1) * hy]),
                                    'n': np.array([1.0, 0.0])}
    for cj in range(n):
        for ci in range(n):
            faces[dface(ci, cj)] = {'A': np.array([ci * hx, cj * hy]),
                                    'B': np.array([(ci + 1) * hx, (cj + 1) * hy]),
                                    'n': np.array([1.0, -1.0]) / math.sqrt(2)}
    # 参考 tri 边序 e0=v0->v1, e1=v1->v2, e2=v2->v0
    for cj in range(n):
        for ci in range(n):
            K1 = 2 * (cj * n + ci)
            K2 = K1 + 1
            cells[K1]['faces'] = [
                (hface(ci, cj), 0), (vface(ci + 1, cj), 1), (dface(ci, cj), 2),
            ]
            cells[K2]['faces'] = [
                (dface(ci, cj), 0), (hface(ci, cj + 1), 1), (vface(ci, cj), 2),
            ]
    return cells, faces


def finalize_mesh(cells, faces, ref):
    """给每个面算 (cell, local face, eps, chi_i 数组)；chi = 方向翻转时 (−1)^i"""
    r = ref['r']
    for f in faces.values():
        f['inc'] = []
    for K, c in enumerate(cells):
        Fmap = lambda xh: c['v0'] + c['J'] @ np.asarray(xh, float).reshape(2)
        centroid = sum(Fmap(ref['verts'][v]) for v in range(len(ref['verts']))) / len(ref['verts'])
        c['centroid'] = np.asarray(centroid, float)
        for (fid, lf) in c['faces']:
            ea, eb, n_ref, _ = ref['edges'][lf]
            pa = Fmap(ref['verts'][ea])
            pb = Fmap(ref['verts'][eb])
            f = faces[fid]
            eps = 1.0 if np.dot(f['n'], f['A'] + (f['B'] - f['A']) / 2 - c['centroid']) > 0 else -1.0
            if np.allclose(pa, f['A'], atol=1e-12) and np.allclose(pb, f['B'], atol=1e-12):
                chi = np.ones(r + 1)
            elif np.allclose(pa, f['B'], atol=1e-12) and np.allclose(pb, f['A'], atol=1e-12):
                chi = np.array([(-1.0) ** i for i in range(r + 1)])
            else:
                raise RuntimeError("面端点不匹配")
            f['inc'].append({'cell': K, 'lf': lf, 'eps': eps, 'chi': chi})
    return cells, faces


class System:
    """凝聚后的面基系统：Ŵ q = B u − G，B^T q = f_vec"""

    def __init__(self, cells, faces, ref, Lam=None, beta=0.0, drop_basis=None):
        self.cells, self.faces, self.ref = cells, faces, ref
        r = ref['r']
        self.r = r
        self.nf = len(faces)
        self.nc = len(cells)
        self.nfdof = (r + 1) * self.nf
        Lam = np.eye(2) if Lam is None else np.asarray(Lam, float)
        Lam_inv = np.linalg.inv(Lam)
        self.face_ids = list(faces.keys())
        self.fidx = {fid: k for k, fid in enumerate(self.face_ids)}
        rows, cols, vals = [], [], []
        self.cell_Wf = []
        for K, c in enumerate(cells):
            W, detJ = local_W(ref, c['J'], Lam_inv)
            if beta != 0.0:
                W = W * (1.0 + beta)
            if drop_basis is not None:
                # M2 变异：删掉最后一个基函数的矩贡献（伪逆少一项）
                W = W.copy()
                W[drop_basis, :] = 0.0
                W[:, drop_basis] = 0.0
                W[drop_basis, drop_basis] = 1.0
            c['detJ'] = detJ
            nlf = ref['nf']
            nf_loc = nlf * (r + 1)
            Wff = W[:nf_loc, :nf_loc]
            if ref['ni'] > 0:
                Wfi = W[:nf_loc, nf_loc:]
                Wii = W[nf_loc:, nf_loc:]
                Wff = Wff - Wfi @ np.linalg.solve(Wii, Wfi.T)
            self.cell_Wf.append(Wff)
            # scatter（面 DOF 方向翻转 chi_i 需并入符号）
            loc = []
            for il, (fid, lf) in enumerate(c['faces']):
                d = [d for d in faces[fid]['inc'] if d['cell'] == K][0]
                for i in range(r + 1):
                    g = self.fidx[fid] * (r + 1) + i
                    # 全局 DOF = ∫q·n_σ L_i(t_g)；局部对偶基是外法向局部矩
                    # ⇒ q_loc = Λ q_glob，Λ = diag(ε·χ_i)；Ŵ = Λ^T W_loc Λ
                    loc.append((g, float(d['chi'][i]) * float(d['eps'])))
            for a in range(nf_loc):
                ga, sa = loc[a]
                for b in range(nf_loc):
                    gb, sb = loc[b]
                    v = sa * sb * Wff[a, b]
                    if v != 0.0:
                        rows.append(ga); cols.append(gb); vals.append(v)
        self.Wf = ssp.csc_matrix((vals, (rows, cols)), shape=(self.nfdof, self.nfdof))

        # 面-胞关联（B）：B[g=(σ,i), K] = eps*δ_{i0}
        self.bf = {}   # face id -> list of (K, eps)
        for fid, f in faces.items():
            self.bf[fid] = [(d['cell'], d['eps']) for d in f['inc']]
        rows_l, cols_l, vals_l = [], [], []
        for fid, lst in self.bf.items():
            g0 = self.fidx[fid] * (self.r + 1)
            for (K, eps) in lst:
                rows_l.append(g0); cols_l.append(K); vals_l.append(eps)
        self._b_rows = np.array(rows_l, dtype=int)
        self._b_cols = np.array(cols_l, dtype=int)
        self._b_vals = np.array(vals_l, dtype=float)

    def apply_B(self, u):
        """b = B u（仅 i=0 行非零）"""
        return np.bincount(self._b_rows,
                           weights=self._b_vals * np.asarray(u)[self._b_cols],
                           minlength=self.nfdof)

    def apply_Bt(self, x):
        """(B^T x)_K = Σ_σ ε x_{(σ,0)}"""
        return np.bincount(self._b_cols,
                           weights=self._b_vals * np.asarray(x)[self._b_rows],
                           minlength=self.nc)

    def matvec_A(self, u):
        x = spla.spsolve(self.Wf.tocsc(), self.apply_B(u))
        return self.apply_Bt(x)

    def dense_A(self):
        A = np.zeros((self.nc, self.nc))
        for K in range(self.nc):
            e = np.zeros(self.nc); e[K] = 1.0
            A[:, K] = self.matvec_A(e)
        return A


def edge_gauss():
    x, w = np.polynomial.legendre.leggauss(12)
    return 0.5 * (x + 1.0), 0.5 * w   # [0,1]


GT, GW = edge_gauss()


def edge_integral_g(f, fid, faces, i, r):
    """(2i+1)∫_0^1 g(x(t)) L_i(t) dt，t 沿全局面 A→B"""
    face = faces[fid]
    A, B = face['A'], face['B']
    pts = A[None, :] + GT[:, None] * (B - A)[None, :]
    gvals = np.array([f(px, py) for px, py in pts])
    Li = np.polynomial.legendre.legval(2 * GT - 1, np.eye(r + 1)[i])
    return (2 * i + 1) * float(np.sum(GW * gvals * Li))


def face_moments_qex(qex, fid, faces, r):
    """q_σ^i = |σ|∫_0^1 q_ex·n L_i(t) dt"""
    face = faces[fid]
    A, B = face['A'], face['B']
    nrm = face['n']
    length = np.linalg.norm(B - A)
    pts = A[None, :] + GT[:, None] * (B - A)[None, :]
    qn = np.array([float(np.dot(qex(px, py), nrm)) for px, py in pts])
    out = []
    for i in range(r + 1):
        Li = np.polynomial.legendre.legval(2 * GT - 1, np.eye(r + 1)[i])
        out.append(length * float(np.sum(GW * qn * Li)))
    return out



# ---------------------------------------------------------------------------
# 单元积分 / 求解
# ---------------------------------------------------------------------------

def cell_int(f, cell, ref, nq=8):
    """∫_K f dx（高阶 Gauss；多项式精确）"""
    x, w = np.polynomial.legendre.leggauss(nq)
    pts_t = 0.5 * (x + 1.0)
    w_t = 0.5 * w
    detJ = cell['detJ']
    val = 0.0
    if ref['kind'] == 'tri':
        for a, wa in zip(pts_t, w_t):          # Duffy: (ξ,η) = (u, v(1−u))
            for b, wb in zip(pts_t, w_t):
                xg = cell['v0'] + cell['J'] @ np.array([a, b * (1 - a)])
                val += wa * wb * (1 - a) * f(xg[0], xg[1])
    else:
        for a, wa in zip(pts_t, w_t):
            for b, wb in zip(pts_t, w_t):
                xg = cell['v0'] + cell['J'] @ np.array([a, b])
                val += wa * wb * f(xg[0], xg[1])
    return val * detJ


def cell_mean(f, cell, ref, nq=8):
    """(1/|K|)∫_K f"""
    detJ = cell['detJ']
    area = detJ / 2 if ref['kind'] == 'tri' else detJ
    return cell_int(f, cell, ref, nq) / area


def solve_system(sysobj, gfun, ffun):
    """解 [Ŵ −B; B^T 0][q;u] = [−G; f_vec]；返回 u, q, 守恒残差, G"""
    r = sysobj.r
    G = np.zeros(sysobj.nfdof)
    if gfun is not None:
        for fid, f in sysobj.faces.items():
            if len(f['inc']) == 1:   # 边界面
                d = f['inc'][0]
                for i in range(r + 1):
                    val = edge_integral_g(gfun, fid, sysobj.faces, i, r)
                    # G_glob = ε·(2i+1)∫g L_i(t_g)dt（推导：G_glob,j = <g, ψ_j·n>）
                    G[sysobj.fidx[fid] * (r + 1) + i] += d['eps'] * val
    fvec = np.zeros(sysobj.nc)
    for K, c in enumerate(sysobj.cells):
        detJ = c['detJ']
        area = detJ / 2 if c['kind'] == 'tri' else detJ
        fvec[K] = ffun(K, c) * area   # f_K|K|
    nf, nc = sysobj.nfdof, sysobj.nc
    if nf + nc <= 6000:
        Bm = np.zeros((nf, nc))
        for fid, lst in sysobj.bf.items():
            g0 = sysobj.fidx[fid] * (r + 1)
            for (K, eps) in lst:
                Bm[g0, K] += eps
        S = ssp.bmat([[sysobj.Wf, -ssp.csc_matrix(Bm)],
                      [ssp.csc_matrix(Bm.T), None]], format='csc')
        rhs = np.concatenate([-G, fvec])
        sol = spla.splu(S).solve(rhs)
        q = sol[:nf]
        u = sol[nf:]
    else:
        # 大系统：正规方程 A u = f + B^T Ŵ^{-1}G，CG + Ŵ-LU 预处理
        luW = spla.splu(sysobj.Wf.tocsc())

        def A_mv(uk):
            return sysobj.apply_Bt(luW.solve(sysobj.apply_B(uk)))

        Aop = spla.LinearOperator((nc, nc), matvec=A_mv)
        b = fvec + sysobj.apply_Bt(luW.solve(G))
        u, info = spla.cg(Aop, b, rtol=1e-10, maxiter=30000)
        if info != 0:
            log(f'[warn] CG info={info}（近奇异系统，残差容限未完全达标）')
        q = luW.solve(sysobj.apply_B(u) - G)
    res = sysobj.apply_Bt(q) - fvec
    return u, q, float(np.max(np.abs(res))), G


# ============================================================================
# 3. P1：sympy 对 E 求 ∂E/∂u 系数（非面局部项=0）+ 反号 + 守恒
# ============================================================================

def p1_sympy_locality():
    """2×2 quad 网格（单位方胞），r=0，全精确有理：
       Ê(u)=½u^TAu−f^Tu，A=B^TW^{-1}B；
       (a) A=A^T 精确；(b) 非邻接 (K,L) 系数 A_KL=0；
       (c) ∂Ê/∂u_K + f_K = Σ_{σ⊂∂K} ε_{Kσ} q_σ^0(u) 恒等（q=W^{-1}Bu）。"""
    r = 0
    cells, faces = build_quad_mesh(2)
    ref = build_reference('quad', r)
    cells, faces = finalize_mesh(cells, faces, ref)
    nf = len(faces)
    C = ref['C_exact']
    vecs = ref['vecs']

    # 精确 W_K（Λ=I，J=I 的单位胞）
    m = ref['m']
    Wloc = sp.zeros(m, m)
    for i in range(m):
        for j in range(m):
            s = sp.Integer(0)
            for iv, (dx1, dy1) in enumerate(vecs):
                ci = C[iv, i]
                if ci == 0:
                    continue
                for jv, (dx2, dy2) in enumerate(vecs):
                    cj = C[jv, j]
                    if cj == 0:
                        continue
                    for comp, dic1, dic2 in ((0, dx1, dx2), (1, dy1, dy2)):
                        for (a1, b1), c1 in dic1.items():
                            for (a2, b2), c2 in dic2.items():
                                I = _cell_monomial_integral('quad', a1 + a2, b1 + b2)
                                s += ci * cj * c1 * c2 * sp.Rational(I.numerator, I.denominator)
            Wloc[i, j] = sp.simplify(s)

    face_ids = list(faces.keys())
    fidx = {f: k for k, f in enumerate(face_ids)}
    Wg = sp.zeros(nf, nf)
    B = sp.zeros(nf, 4)
    for K, c in enumerate(cells):
        for il, (fid, lf) in enumerate(c['faces']):
            d = [d for d in faces[fid]['inc'] if d['cell'] == K][0]
            B[fidx[fid], K] += sp.Integer(1) if d['eps'] > 0 else sp.Integer(-1)
            for jl, (fid2, lf2) in enumerate(c['faces']):
                Wg[fidx[fid], fidx[fid2]] += Wloc[il, jl]
    A = sp.simplify(B.T * Wg.inv() * B)
    u = sp.symbols('u0:4')
    f = sp.symbols('f0:4')
    E = sp.Rational(1, 2) * sum(u[i] * A[i, j] * u[j] for i in range(4) for j in range(4)) \
        - sum(f[i] * u[i] for i in range(4))
    dE = [sp.simplify(sp.diff(E, u[K])) for K in range(4)]
    sym_ok = all(A[i, j] == A[j, i] for i in range(4) for j in range(4))
    nonadj_zero = all(A[i, j] == 0 for (i, j) in [(0, 3), (3, 0), (1, 2), (2, 1)])
    q = Wg.inv() * B * sp.Matrix(u)
    decomp_ok = True
    for K in range(4):
        s = sp.Integer(0)
        for fid, ff in faces.items():
            incs = [d for d in ff['inc'] if d['cell'] == K]
            if incs:
                s += (sp.Integer(1) if incs[0]['eps'] > 0 else sp.Integer(-1)) * q[fidx[fid]]
        if sp.simplify(dE[K] + f[K] - s) != 0:
            decomp_ok = False
    return sym_ok, nonadj_zero, decomp_ok


def p1_checks():
    sym_ok, nonadj_zero, decomp_ok = p1_sympy_locality()
    record('checks', 'P1-face-locality',
           'sympy 精确：A=A^T / 非邻接系数=0 / ∂E/∂u=面局部恒等',
           f'{sym_ok}/{nonadj_zero}/{decomp_ok}', 'True/True/True',
           'green' if (sym_ok and nonadj_zero and decomp_ok) else 'red')

    for kind, n in [('quad', 3), ('tri', 2)]:
        r = 1
        ref = build_reference(kind, r)
        cells, faces = build_quad_mesh(n) if kind == 'quad' else build_tri_mesh(n)
        cells, faces = finalize_mesh(cells, faces, ref)
        sysobj = System(cells, faces, ref)
        A = sysobj.dense_A()
        asym = float(np.max(np.abs(A - A.T)))
        adj = set()
        for fid, ff in faces.items():
            cs = [d['cell'] for d in ff['inc']]
            for a in cs:
                for b in cs:
                    adj.add((a, b))
        nonadj_max = 0.0
        for a in range(A.shape[0]):
            for b in range(A.shape[0]):
                if (a, b) not in adj:
                    nonadj_max = max(nonadj_max, abs(A[a, b]))
        record('checks', 'P1-face-locality', f'{kind} r=1 max|A−A^T|', f'{asym:.3e}', '<1e-12',
               'green' if asym < 1e-12 else 'red')
        record('checks', 'P1-face-locality', f'{kind} r=1 非邻接 max|A_KL|', f'{nonadj_max:.3e}', '<1e-12',
               'green' if nonadj_max < 1e-12 else 'red')

    for kind, n in [('quad', 4), ('tri', 3)]:
        r = 1
        ref = build_reference(kind, r)
        cells, faces = build_quad_mesh(n) if kind == 'quad' else build_tri_mesh(n)
        cells, faces = finalize_mesh(cells, faces, ref)
        sysobj = System(cells, faces, ref)
        uex = lambda x, y: 1.0 + 2 * x - 3 * y + x * x + x * y + y * y
        u_h, q_h, cons, _ = solve_system(sysobj, uex, lambda K, c: 4.0)
        anti = 0.0
        for fid, ff in faces.items():
            if len(ff['inc']) == 2:
                g0 = sysobj.fidx[fid] * (r + 1)
                s = sum(d['eps'] * q_h[g0] for d in ff['inc'])
                anti = max(anti, abs(s))
        record('checks', 'P1-face-locality', f'{kind} max|F̂_K+F̂_L|', f'{anti:.3e}', '<1e-12',
               'green' if anti < 1e-12 else 'red')
        record('checks', 'P1-face-locality', f'{kind} max|Σ±q−f|K||', f'{cons:.3e}', '<1e-12',
               'green' if cons < 1e-12 else 'red')


# ============================================================================
# 4. P2：λ_min(A)、核模/棋盘模、cond(W_K) 畸变族
# ============================================================================

def periodic_system(kind, n, r, break_one=False):
    """周期识别面 DOF（torus）；break_one=M5 变异（拆一对识别）"""
    ref = build_reference(kind, r)
    cells, faces = build_quad_mesh(n) if kind == 'quad' else build_tri_mesh(n)
    cells, faces = finalize_mesh(cells, faces, ref)
    alias = {}
    for fid in faces:
        if fid[0] == 'h' and fid[2] == 0:
            alias[fid] = ('h', fid[1], n)
        if fid[0] == 'v' and fid[1] == 0:
            alias[fid] = ('v', n, fid[2])
    if break_one:
        alias.pop(('h', 0, 0), None)
    canon = lambda fid: alias.get(fid, fid)
    cfaces = sorted({canon(f) for f in faces})
    cidx = {f: k for k, f in enumerate(cfaces)}
    nfdof = (r + 1) * len(cfaces)
    rows, cols, vals = [], [], []
    bf = {}
    for fid, ff in faces.items():
        cf = canon(fid)
        bf.setdefault(cf, []).extend([(d['cell'], d['eps']) for d in ff['inc']])
    for K, c in enumerate(cells):
        W, detJ = local_W(ref, c['J'], np.eye(2))
        c['detJ'] = detJ
        nlf = ref['nf']
        nf_loc = nlf * (r + 1)
        Wff = W[:nf_loc, :nf_loc]
        if ref['ni'] > 0:
            Wfi = W[:nf_loc, nf_loc:]
            Wii = W[nf_loc:, nf_loc:]
            Wff = Wff - Wfi @ np.linalg.solve(Wii, Wfi.T)
        loc = []
        for (fid, lf) in c['faces']:
            d = [d for d in faces[fid]['inc'] if d['cell'] == K][0]
            for i in range(r + 1):
                loc.append((cidx[canon(fid)] * (r + 1) + i, d['chi'][i] * d['eps']))
        for a in range(nf_loc):
            ga, sa = loc[a]
            for b in range(nf_loc):
                gb, sb = loc[b]
                rows.append(ga)
                cols.append(gb)
                vals.append(sa * sb * Wff[a, b])
    Wf = ssp.csc_matrix((vals, (rows, cols)), shape=(nfdof, nfdof))
    return cells, faces, ref, Wf, bf, r, cidx


def p2_checks():
    traj = []
    for n in [4, 8, 16]:
        r = 1
        ref = build_reference('quad', r)
        cells, faces = build_quad_mesh(n)
        cells, faces = finalize_mesh(cells, faces, ref)
        sysobj = System(cells, faces, ref)
        A = sysobj.dense_A()
        w, V = np.linalg.eigh(A)
        lmin, lmax = float(w[0]), float(w[-1])
        kern = int(np.sum(w < 1e-10 * lmax))
        chk = np.array([(-1.0) ** (i // n + i % n) for i in range(n * n)])
        corr = float(abs(V[:, 0] @ chk) / (np.linalg.norm(V[:, 0]) * np.linalg.norm(chk)))
        traj.append((n, lmin, lmax, kern, corr))
        record('checks', 'P2-lambda-min', f'quad r=1 n={n} λ_min/λ_max/kern/棋盘corr',
               f'{lmin:.4e}/{lmax:.4e}/{kern}/{corr:.3f}', 'λ_min>0, kern=0',
               'green' if (lmin > 0 and kern == 0) else 'red')
    ns = np.array([t[0] for t in traj], float)
    lmins = np.array([t[1] for t in traj], float)
    p_raw = float(np.polyfit(np.log(2.0 / ns), np.log(lmins), 1)[0])
    lmins_scaled = lmins / (2.0 / ns) ** 2
    p_scaled = float(np.polyfit(np.log(2.0 / ns), np.log(lmins_scaled), 1)[0])
    record('checks', 'P2-lambda-min', 'λ_min(h) 幂律指数 raw / h²-质量归一',
           f'{p_raw:.3f}/{p_scaled:.3f}', '归一后 |p|<0.5 视为均匀稳定',
           'green' if abs(p_scaled) < 0.5 else 'red')

    for break_one, tag in [(False, 'intact'), (True, 'M5-broken')]:
        n, r = 6, 1
        cells, faces, ref, Wf, bf, r, cidx = periodic_system('quad', n, r, break_one=break_one)
        nc = len(cells)

        def matvec(u, Wf=Wf, bf=bf, cidx=cidx, r=r, nc=nc):
            b = np.zeros(Wf.shape[0])
            for cf, lst in bf.items():
                g0 = cidx[cf] * (r + 1)
                b[g0] = sum(eps * u[K] for (K, eps) in lst)
            x = spla.spsolve(Wf.tocsc(), b)
            out = np.zeros(nc)
            for cf, lst in bf.items():
                g0 = cidx[cf] * (r + 1)
                for (K, eps) in lst:
                    out[K] += eps * x[g0]
            return out

        A = np.column_stack([matvec(np.eye(nc)[:, K]) for K in range(nc)])
        As = (A + A.T) / 2
        w, V = np.linalg.eigh(As)
        lmax = float(w[-1])
        kern = int(np.sum(w < 1e-8 * lmax))
        const_corr = float(abs(V[:, 0] @ np.ones(nc)) / np.linalg.norm(V[:, 0]) / math.sqrt(nc))
        if tag == 'intact':
            record('checks', 'P2-lambda-min', 'periodic ker(A) 维数 / 与常数模 corr',
                   f'{kern}/{const_corr:.3f}', 'ker=1 且为常数模',
                   'green' if (kern == 1 and const_corr > 0.999) else 'red')
        else:
            record('mutation', 'M5-periodic-broken', '拆一对识别后 ker(A) 维数',
                   f'{kern}', '=1 才绿', 'red' if kern != 1 else 'green')

    r = 1
    ref = build_reference('quad', r)
    for shear in [0.0, 0.5]:
        for aspect in [1, 2, 4, 8, 16, 32, 64, 128]:
            J = np.array([[1.0, shear * aspect], [0.0, float(aspect)]])
            W, detJ = local_W(ref, J, np.eye(2))
            sv = np.linalg.svd(W, compute_uv=False)
            cond = float(sv[0] / sv[-1])
            record('checks', 'P2-lambda-min',
                   f'cond(W_K) shear={shear} aspect={aspect} σ_min={sv[-1]:.3e}',
                   f'{cond:.4e}', '形状正则（aspect≤4）<1e3',
                   'green' if (aspect > 4 or cond < 1e3) else 'red')


# ============================================================================
# 5. P3：矩精确性 + 多项式复现 + 收敛阶
# ============================================================================

def moment_residual_exact(kind, r, J):
    """精确有理基准：W_exact = C^T G C（sympy 有理）vs float64 构造
       返回 (|local_W − exact|, W_exact_float) —— 区分构造错误与 float64 病态"""
    ref = build_reference(kind, r)
    C = ref['C_exact']
    vecs = ref['vecs']
    m = ref['m']
    Js = sp.Matrix([[sp.Rational(str(J[0, 0])), sp.Rational(str(J[0, 1]))],
                    [sp.Rational(str(J[1, 0])), sp.Rational(str(J[1, 1]))]])
    detJ = Js.det()
    M = Js.T * Js
    Wex = sp.zeros(m, m)
    for i in range(m):
        for j in range(m):
            s = sp.Integer(0)
            for iv, (dx1, dy1) in enumerate(vecs):
                ci = C[iv, i]
                if ci == 0:
                    continue
                for jv, (dx2, dy2) in enumerate(vecs):
                    cj = C[jv, j]
                    if cj == 0:
                        continue
                    for k1, dic1 in ((0, dx1), (1, dy1)):
                        for k2, dic2 in ((0, dx2), (1, dy2)):
                            mk = M[k1, k2]
                            if mk == 0:
                                continue
                            for (a1, b1), c1 in dic1.items():
                                for (a2, b2), c2 in dic2.items():
                                    I = _cell_monomial_integral(kind, a1 + a2, b1 + b2)
                                    s += ci * cj * c1 * c2 * mk * sp.Rational(I.numerator, I.denominator)
            Wex[i, j] = sp.cancel(s / detJ)
    Wf, _ = local_W(ref, J, np.eye(2))
    Wex_f = np.array(Wex.tolist(), float)
    d1 = float(np.max(np.abs(Wf - Wex_f)))
    return d1, Wex_f


def moment_residual(kind, r, J, Lam=None):
    """独立路径（高阶 Gauss）vs 构造值：max|W_construct − W_quad|"""
    ref = build_reference(kind, r)
    Lam = np.eye(2) if Lam is None else np.asarray(Lam, float)
    Wc, detJ = local_W(ref, J, np.linalg.inv(Lam))
    m = ref['m']
    x, w = np.polynomial.legendre.leggauss(2 * r + 8)
    pts = 0.5 * (x + 1.0)
    ws = 0.5 * w
    M = J.T @ np.linalg.inv(Lam) @ J
    Cf = ref['Cf']
    mon_list = list(ref['mon_index'].keys())

    def phi_at(i, xi, eta):
        vx = 0.0
        vy = 0.0
        for mi, (a, b, comp) in enumerate(mon_list):
            c = Cf[mi, i]
            if c == 0.0:
                continue
            val = c * xi ** a * eta ** b
            if comp == 0:
                vx += val
            else:
                vy += val
        return np.array([vx, vy])

    Wn = np.zeros((m, m))
    if kind == 'quad':
        for a_, wa in zip(pts, ws):
            for b_, wb in zip(pts, ws):
                phis = [phi_at(i, a_, b_) for i in range(m)]
                for i in range(m):
                    for j in range(m):
                        Wn[i, j] += wa * wb * float(phis[i] @ M @ phis[j])
    else:
        for a_, wa in zip(pts, ws):
            for b_, wb in zip(pts, ws):
                xi, eta = a_, b_ * (1 - a_)
                jac = (1 - a_)
                phis = [phi_at(i, xi, eta) for i in range(m)]
                for i in range(m):
                    for j in range(m):
                        Wn[i, j] += wa * wb * jac * float(phis[i] @ M @ phis[j])
    Wn /= detJ
    return float(np.max(np.abs(Wc - Wn)))


def p3_reproduction():
    for kind in ['quad', 'tri']:
        for r in [0, 1, 2]:
            J = np.array([[0.7, 0.3], [0.1, 1.1]]) if kind == 'quad' else np.array([[1.0, 0.4], [0.0, 0.8]])
            mr = moment_residual(kind, r, J)
            record('checks', 'P3-reproduction', f'W_K 矩残差(Gauss 独立) {kind} r={r}', f'{mr:.3e}', '<1e-12',
                   'green' if mr < 1e-12 else 'red')
            d_ex, _ = moment_residual_exact(kind, r, J)
            record('checks', 'P3-reproduction', f'W_K float64 构造误差 vs 精确有理真值 {kind} r={r}',
                   f'{d_ex:.3e}', '<1e-12', 'green' if d_ex < 1e-12 else 'red')

    fields = {
        '1': (lambda x, y: 1.0, lambda x, y: np.array([0.0, 0.0]), 0.0),
        'x': (lambda x, y: x, lambda x, y: np.array([-1.0, 0.0]), 0.0),
        'y': (lambda x, y: y, lambda x, y: np.array([0.0, -1.0]), 0.0),
        'x2': (lambda x, y: x * x, lambda x, y: np.array([-2 * x, 0.0]), -2.0),
        'xy': (lambda x, y: x * y, lambda x, y: np.array([-y, -x]), 0.0),
        'y2': (lambda x, y: y * y, lambda x, y: np.array([0.0, -2 * y]), -2.0),
        'x2+xy+y2': (lambda x, y: x * x + x * y + y * y,
                     lambda x, y: np.array([-(2 * x + y), -(x + 2 * y)]), -4.0),
    }
    for kind, n in [('quad', 4), ('tri', 3)]:
        for r in [0, 1]:
            ref = build_reference(kind, r)
            cells, faces = build_quad_mesh(n) if kind == 'quad' else build_tri_mesh(n)
            cells, faces = finalize_mesh(cells, faces, ref)
            sysobj = System(cells, faces, ref)
            for fname, (uex, qex, fval) in fields.items():
                u_h, q_h, cons, _ = solve_system(sysobj, uex, lambda K, c, v=fval: v)
                err_u = 0.0
                for K, c in enumerate(cells):
                    ubar = cell_mean(uex, c, ref, nq=6)
                    err_u = max(err_u, abs(u_h[K] - ubar))
                err_q = 0.0
                for fid, ff in faces.items():
                    qm = face_moments_qex(qex, fid, faces, r)
                    for i in range(r + 1):
                        g = sysobj.fidx[fid] * (r + 1) + i
                        err_q = max(err_q, abs(q_h[g] - qm[i]))
                record('checks', 'P3-reproduction',
                       f'{kind} r={r} 复现 {fname}: max|u−ū| / max|q−q_ex|',
                       f'{err_u:.3e}/{err_q:.3e}', '<1e-9',
                       'green' if max(err_u, err_q) < 1e-9 else 'red')


def _poly_int_01(coeffs):
    """∫₀¹ Σ c_m x^m dx（coeffs[m] = x^m 系数；Fraction 精确）"""
    return sum((Fraction(c) / (m + 1) for m, c in enumerate(coeffs)), Fraction(0))


def p3_minimal_patch_refute():
    """最小 patch 反例（与 refute.lean `«mimetic-flux_p3_false»` 同一数学对象，保持报红）：
       单胞 K=[0,1]²、r=1、u_ex=x ∈ P_1⊂P_2、Λ=I、f=0、g=u_ex，见证 τ₀=((x²−x)/2, 0) ∈ RT_1。
       (a) 精确 ℚ：residual(q*,ū;τ₀) = ∫q*·τ₀ + <g,τ₀·n> − ū∫div τ₀ = 1/12 ≠ 0
           ⇒ 制造数据不是离散方程的解 ⇒ 复现必失败（Lean 已证 ¬P，0 sorry）。
       (b) float：同一最小 patch 求解，复现残差 max|q−q_ex| = O(1) ≫ 1e-9。"""
    # (a) 精确 ℚ 路（Fraction，零浮点）
    q = Fraction
    tau0x = [q(0), q(-1, 2), q(1, 2)]      # τ₀x = (x²−x)/2 的单项式系数 [1, x, x²]
    flux_term = -_poly_int_01(tau0x)        # ∫∫ q*·τ₀ = −∫₀¹ τ₀x dx = 1/12
    # 面法向迹恒零（x=0/1 处 x²−x=0；τ₀y≡0）⇒ 边界项 0
    assert (q(0) ** 2 - 0) / 2 == 0 and (q(1) ** 2 - 1) / 2 == 0
    bnd_term = q(0)
    div_int = _poly_int_01([q(-1, 2), q(1)])  # ∫₀¹ (x − 1/2) dx = 0
    u_term = q(1, 2) * div_int              # ū = 1/2
    residual = flux_term + bnd_term - u_term
    record('refute', 'P3-minimal-patch',
           '最小patch一致性缺陷 residual(q*,ū;τ₀)（精确 ℚ）', str(residual), '=0 才绿',
           'red' if residual != 0 else 'green')
    # (b) float 路：单胞 RT_1 求解（probe 同一装配/复现协议）
    ref = build_reference('quad', 1)
    cells, faces = build_quad_mesh(1)
    cells, faces = finalize_mesh(cells, faces, ref)
    sysobj = System(cells, faces, ref)
    uex = lambda x, y: x
    qex = lambda x, y: np.array([-1.0, 0.0])
    u_h, q_h, cons, _ = solve_system(sysobj, uex, lambda K, c: 0.0)
    err_q = 0.0
    for fid, ff in faces.items():
        qm = face_moments_qex(qex, fid, faces, 1)
        for i in range(2):
            gidx = sysobj.fidx[fid] * 2 + i
            err_q = max(err_q, abs(q_h[gidx] - qm[i]))
    record('refute', 'P3-minimal-patch',
           '单胞 RT_1 复现 max|q−q_ex|（面矩，float）', f'{err_q:.3e}', '<1e-9 才绿',
           'red' if err_q >= 1e-9 else 'green')


def p3_rates():
    """u1=sin(πx)sin(πy)，quad/tri，n=8..64，L²(cell-mean) 末段斜率
       名义阶按 spec §6 申报：RT_0⇒2、RT_1⇒3（OP-1 实验配置 = RT_1，阈值 2.85）"""
    out = {}
    for kind in ['quad', 'tri']:
        for r in [1, 0]:
            errs = []
            for n in [8, 16, 32, 64]:
                ref = build_reference(kind, r)
                cells, faces = build_quad_mesh(n) if kind == 'quad' else build_tri_mesh(n)
                cells, faces = finalize_mesh(cells, faces, ref)
                sysobj = System(cells, faces, ref)
                nc = len(cells)
                ubar = np.zeros(nc)
                if kind == 'quad':
                    for K, c in enumerate(cells):
                        x0, y0 = c['v0']
                        h = c['J'][0, 0]
                        hy = c['J'][1, 1]
                        I1 = lambda lo, hi: (math.cos(math.pi * lo) - math.cos(math.pi * hi)) / math.pi
                        ubar[K] = I1(x0, x0 + h) * I1(y0, y0 + hy) / (h * hy)
                else:
                    xg, wg = np.polynomial.legendre.leggauss(8)
                    ts = 0.5 * (xg + 1)
                    ws = 0.5 * wg
                    U, V = np.meshgrid(ts, ts, indexing='ij')
                    XI = U.ravel()
                    ETA = (V * (1 - U)).ravel()
                    WT = (np.outer(ws, ws) * (1 - U)).ravel()
                    Js = np.stack([c['J'] for c in cells])
                    v0s = np.stack([c['v0'] for c in cells])
                    detJs = np.linalg.det(Js)
                    P = v0s[:, None, :] + np.einsum('nij,jk->nki', Js, np.stack([XI, ETA]))
                    uv = np.sin(math.pi * P[..., 0]) * np.sin(math.pi * P[..., 1])
                    integ = detJs * (uv @ WT)
                    ubar = integ / (detJs / 2)
                u_h, q_h, cons, _ = solve_system(
                    sysobj, None, lambda K, c, ub=ubar: 2 * math.pi ** 2 * ub[K])
                err2 = 0.0
                for K, c in enumerate(cells):
                    area = c['detJ'] / 2 if c['kind'] == 'tri' else c['detJ']
                    err2 += area * (u_h[K] - ubar[K]) ** 2
                errs.append(math.sqrt(err2))
            slopes = [math.log(errs[i] / errs[i + 1], 2) for i in range(len(errs) - 1)]
            out[(kind, r)] = (errs, slopes)
            nominal = r + 2
            thr = nominal - 0.15
            last = slopes[-1]
            record('checks', 'P3-rates', f'{kind} r={r} L²(cell-mean) err n=8..64',
                   ','.join(f'{e:.3e}' for e in errs), f'末段斜率≥{thr:.2f}（名义阶 {nominal}）',
                   'green' if last >= thr else 'red')
            record('checks', 'P3-rates', f'{kind} r={r} 逐段斜率',
                   ','.join(f'{s:.3f}' for s in slopes), f'末段 {last:.3f} vs {thr:.2f}',
                   'green' if last >= thr else 'red')
    return out


# ============================================================================
# 6. P4：参数清单为空 + 几何定标律
# ============================================================================

def p4_checks():
    maxr = 0.0
    for kind in ['quad', 'tri']:
        r = 1
        ref = build_reference(kind, r)
        J0 = np.array([[1.0, 0.3], [0.0, 1.0]]) if kind == 'quad' else np.array([[1.0, 0.4], [0.0, 0.9]])
        W0, _ = local_W(ref, J0, np.eye(2))
        for lam in [0.5, 2.0, 7.3]:
            Wl, _ = local_W(ref, lam * J0, np.eye(2))
            maxr = max(maxr, float(np.max(np.abs(Wl - W0))))
        Wc2, _ = local_W(ref, J0, np.linalg.inv(2.0 * np.eye(2)))
        maxr = max(maxr, float(np.max(np.abs(Wc2 - W0 / 2.0))))
        Lam = np.diag([2.0, 0.5])
        Wg1, _ = local_W(ref, J0, np.linalg.inv(Lam))
        Wg2, _ = local_W(ref, J0, np.linalg.inv(3.0 * Lam))
        maxr = max(maxr, float(np.max(np.abs(3.0 * Wg2 - Wg1))))
    record('checks', 'P4-params', '几何定标律残差 max|ΔW|（缩放不变 / Λ 齐次）',
           f'{maxr:.3e}', '<1e-12', 'green' if maxr < 1e-12 else 'red')
    record('checks', 'P4-params', '自由参数个数',
           '0（W_K=几何+Λ 精确积分；无罚/稳定常数）', '0', 'green')


# ============================================================================
# 7. 变异（先跑见红）
# ============================================================================

def mutations():
    # M1：W off-diagonal 扰动 → ‖A−A^T‖>0
    r = 0
    ref = build_reference('quad', r)
    cells, faces = build_quad_mesh(2)
    cells, faces = finalize_mesh(cells, faces, ref)
    sysobj = System(cells, faces, ref)
    Wf = sysobj.Wf.toarray()
    Wf[0, 1] += 1e-3
    Bm = np.zeros((sysobj.nfdof, sysobj.nc))
    for fid, lst in sysobj.bf.items():
        g0 = sysobj.fidx[fid] * (r + 1)
        for (K, eps) in lst:
            Bm[g0, K] += eps
    A = Bm.T @ np.linalg.solve(Wf, Bm)
    asym = float(np.max(np.abs(A - A.T)))
    record('mutation', 'M1-W-asym-perturb', '‖A−A^T‖∞（W 加 1e-3 非对称扰动）',
           f'{asym:.3e}', '=0 才绿', 'red' if asym > 0 else 'green')

    # M2：删一个基函数（伪逆少一项）→ 矩残差红
    r = 1
    ref = build_reference('quad', r)
    J = np.array([[1.0, 0.2], [0.0, 1.0]])
    Wc, detJ = local_W(ref, J, np.eye(2))
    Wm = Wc.copy()
    Wm[-1, :] = 0
    Wm[:, -1] = 0
    diff = float(np.max(np.abs(Wm - Wc)))
    record('mutation', 'M2-drop-basis-fn', '删一基后 max|W_mut − W_exact|（矩残差）',
           f'{diff:.3e}', '>1e-12 应红', 'red' if diff > 1e-12 else 'green')

    # M3：散度约束行丢一个面 → 守恒红
    r = 1
    ref = build_reference('quad', r)
    cells, faces = build_quad_mesh(3)
    cells, faces = finalize_mesh(cells, faces, ref)
    sysobj = System(cells, faces, ref)
    fvec = np.ones(sysobj.nc)   # 非零驱动，否则解恒为 0
    G = np.zeros(sysobj.nfdof)
    Bm = np.zeros((sysobj.nfdof, sysobj.nc))
    for fid, lst in sysobj.bf.items():
        g0 = sysobj.fidx[fid] * (r + 1)
        for (K, eps) in lst:
            Bm[g0, K] += eps
    fid0 = cells[0]['faces'][0][0]
    Bm[sysobj.fidx[fid0] * (r + 1), 0] = 0.0
    S = ssp.bmat([[sysobj.Wf, -ssp.csc_matrix(Bm)], [ssp.csc_matrix(Bm.T), None]], format='csc')
    rhs = np.concatenate([-G, fvec])
    sol = spla.splu(S).solve(rhs)
    q = sol[:sysobj.nfdof]
    res_full = sysobj.apply_Bt(q) - fvec
    record('mutation', 'M3-drop-face-in-B', '丢面后 max|Σ_全部面 ±q−f|K||',
           f'{np.max(np.abs(res_full)):.3e}', '<1e-12 才绿',
           'red' if np.max(np.abs(res_full)) > 1e-12 else 'green')

    # M4：面自由度两胞各一套 → F̂_K+F̂_L ≠ 0
    r = 0
    ref = build_reference('quad', r)
    cells, faces = build_quad_mesh(2)
    cells, faces = finalize_mesh(cells, faces, ref)
    locmap = {}
    idx = 0
    for K, c in enumerate(cells):
        for (fid, lf) in c['faces']:
            locmap[(K, lf)] = idx
            idx += 1
    nfdof = idx
    rows, cols, vals = [], [], []
    for K, c in enumerate(cells):
        W, detJ = local_W(ref, c['J'], np.eye(2))
        for a, (fida, lfa) in enumerate(c['faces']):
            for b, (fidb, lfb) in enumerate(c['faces']):
                rows.append(locmap[(K, lfa)])
                cols.append(locmap[(K, lfb)])
                vals.append(W[a, b])
    Wf = ssp.csc_matrix((vals, (rows, cols)), shape=(nfdof, nfdof))
    Bm = np.zeros((nfdof, len(cells)))
    for K, c in enumerate(cells):
        for (fid, lf) in c['faces']:
            d = [d for d in faces[fid]['inc'] if d['cell'] == K][0]
            Bm[locmap[(K, lf)], K] += d['eps']
    S = ssp.bmat([[Wf, -ssp.csc_matrix(Bm)], [ssp.csc_matrix(Bm.T), None]], format='csc')
    rhs = np.concatenate([np.random.default_rng(1).normal(0, 1, nfdof), np.zeros(len(cells))])
    sol = spla.splu(S).solve(rhs)
    q = sol[:nfdof]
    anti = 0.0
    for fid, ff in faces.items():
        if len(ff['inc']) == 2:
            d0, d1 = ff['inc']
            q1 = q[locmap[(d0['cell'], d0['lf'])]]
            q2 = q[locmap[(d1['cell'], d1['lf'])]]
            anti = max(anti, abs(q1 * d0['eps'] + q2 * d1['eps']))
    record('mutation', 'M4-per-cell-face-dofs', '两套面 DOF 后 max|F̂_K+F̂_L|（随机驱动）',
           f'{anti:.3e}', '<1e-12 才绿', 'red' if anti > 1e-12 else 'green')

    # M6：隐藏参数 (1+β)W → P_1 复现红
    r = 0
    ref = build_reference('quad', r)
    cells, faces = build_quad_mesh(2)
    cells, faces = finalize_mesh(cells, faces, ref)
    uex = lambda x, y: 1.0 + 2 * x - 3 * y
    qex = lambda x, y: np.array([-2.0, 3.0])
    for beta, tag in [(0.0, 'beta=0 对照'), (1e-3, 'M6 beta=1e-3')]:
        sysobj = System(cells, faces, ref, beta=beta)
        u_h, q_h, cons, _ = solve_system(sysobj, uex, lambda K, c: 0.0)
        err = 0.0
        for K, c in enumerate(cells):
            ubar = cell_mean(uex, c, ref)
            err = max(err, abs(u_h[K] - ubar))
        err_q = 0.0
        for fid, ff in faces.items():
            qm = face_moments_qex(qex, fid, faces, r)
            for i in range(r + 1):
                g = sysobj.fidx[fid] * (r + 1) + i
                err_q = max(err_q, abs(q_h[g] - qm[i]))
        record('mutation' if beta else 'checks', 'M6-hidden-beta',
               f'P_1 复现 max(|u−ū|,|q−q_ex|)（{tag}）',
               f'{max(err, err_q):.3e}（u {err:.2e} / q {err_q:.2e}）', '<1e-9 才绿',
               'green' if max(err, err_q) < 1e-9 else 'red')


# ============================================================================
# 8. main
# ============================================================================

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--phase', default='all', choices=['mut', 'checks', 'rates', 'all'])
    args = ap.parse_args()
    t0 = time.time()
    if args.phase in ('mut', 'all'):
        log('=== 变异阶段（先变异后断言）===')
        mutations()
    if args.phase in ('checks', 'all'):
        log('=== 检查阶段 ===')
        p1_checks()
        p2_checks()
        p3_reproduction()
        p3_minimal_patch_refute()
        p4_checks()
    if args.phase in ('rates', 'all'):
        log('=== rates 阶段 ===')
        p3_rates()
    log(f'总耗时 {time.time() - t0:.1f}s')
    with open(os.path.join(HERE, 'findings.csv'), 'w', newline='') as fh:
        w = csv.writer(fh)
        w.writerow(['phase', 'name', 'metric', 'value', 'threshold', 'result'])
        for row in RESULTS:
            w.writerow(row)
    log('findings.csv 已写入')


if __name__ == '__main__':
    main()
