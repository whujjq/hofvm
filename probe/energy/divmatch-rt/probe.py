#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe.py — NUM 验证候选 divmatch-rt（div 匹配 RT 互补能量，乘子空间 = div RT_r = P_r）
==========================================================================================
被验格式（spec.md）：
  变量：面自由度 q_σ^i = ∫_σ q·n_σ L_i(2t−1) ds（RT_r，i=0..r；H(div) 共形一面一套），
        胞内 RT_r 内部矩（局部），胞乘子 u_K^j（Q_K = div RT_r(K) 矩）。
  能量：E(q) = 1/2 Σ_K q_K^T W_K q_K，W_K = ∫_K (Λ^{-1}φ_j)·φ_i（SPD）。
  硬约束：∀χ ∈ Q_K：(div q, χ)_K = (f, χ)_K（div 匹配；mimetic-flux 只有 χ=1）。
  KKT：Wc = Bu − G，B^T c = f_r ⇒ A = B^T W^{-1} B，A u = f_r + B^T W^{-1} G。
  通量：F̂_{K,σ}^i = ε_{Kσ} q_σ^i（面自由度本身，反号恒等）。
  约定：q = −Λ∇u_ex，f = div q = −Δu_ex，边界自然项 G_a = <g, τ_a·n>，g = u_D。

实现取舍（如实记账）：
  · 乘子空间取 Q_K := div RT_r(K)（候选核心机制『div 匹配』）：tri = P_r（总次数），
    quad(标准 RT = P_{r+1,r}×P_{r,r+1}) = P_{r,r} ⊇ P_r。spec 的『∀χ∈P_r』在 quad 上若严格读成
    总次数 P_r 会破坏 P₂ 复现（div RT_r(□)=P_{r,r} ⊋ P_r），本探针以 div 匹配为准，
    并附『严格总次数读法』缺陷实测（记入 notes）。『r+1 条/胞』计数与 2D 不符：
    实际行数 tri (r+1)(r+2)/2、quad (r+1)²。
  · W_K 用高阶 Gauss 直接求积基函数值（多项式精确；r=2 单项式系数装配在 float64 有
    3e-8 级相消误差，mimetic-flux 已实测，故改走求积路径），并以精确有理 W 对照 <1e-12。

检查（先变异后断言；每条断言先在故意改坏的变体上见红）：
  M1 乘子降回 P₀           → 死因回归缺陷精确回 1/12（红）；OP-1 判决同款
  M2 W 非对称扰动          → ‖A−A^T‖>0 红（P1）
  M3 约束丢一个面(Bᵀ少列)  → 守恒 Σ±q−(f,1)_K ≠ 0 红（P1）
  M4 面自由度两胞各一套    → F̂_K+F̂_L ≠ 0 红（P1）
  M5 W 删一个基函数        → 复现/矩残差红（P3-reproduction）
  M6a 删 χ=1 守恒行        → ker(A)=0（≠1）红；M6b 断连网格 → ker=2（涨）红（P2）
  M7 隐藏参数 (1+β)W       → P4 参数清单非空 + 复现红（P4）

用法：
  python3 probe.py --phase all            # 变异 → checks → rates → 报告
  python3 probe.py --assert P1-face-locality   # 只跑该红灯所需最小集，exit 0/1
输出：findings.csv / probe.log / report.md（本目录）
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
import scipy.linalg as sla
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.stdout.reconfigure(line_buffering=True)

T = sp.symbols('t')

RESULTS = []
PARAM_REGISTRY = {}   # P4 审计：自由参数必须为空；变异 M7 会塞进 beta


def log(msg):
    print(msg, flush=True)


def record(phase, name, metric, value, threshold, result):
    RESULTS.append((phase, name, metric, str(value), threshold, result))
    log(f"[{phase}] {name} | {metric} = {value} | 阈值 {threshold} -> {result}")


def flush_csv():
    with open(os.path.join(HERE, 'findings.csv'), 'w', newline='') as fh:
        w = csv.writer(fh)
        w.writerow(['phase', 'name', 'metric', 'value', 'threshold', 'result'])
        for row in RESULTS:
            w.writerow(row)


# ============================================================================
# 1. 参考元 RT_r 基（DOF 对偶，精确有理）+ Q 空间 = div RT_r + C 行
# ============================================================================

def _cell_monomial_integral(kind, a, b):
    if kind == 'tri':
        return Fraction(math.factorial(a) * math.factorial(b), math.factorial(a + b + 2))
    return Fraction(1, (a + 1) * (b + 1))


def _vec_monomials(kind, r):
    """RT_r 参考空间向量单项式生成集：tri = [P_r]^2 + x̃P̃_r；quad = P_{r+1,r}×P_{r,r+1}"""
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


def _q_monomials(kind, r, qspace):
    """Q 空间单项式：'div' = div RT_r（tri P_r / quad P_{r,r}）；'total' = 总次数 P_r（对照读法）"""
    if qspace == 'total':
        return [(a, b) for a in range(r + 1) for b in range(r + 1 - a)]
    if kind == 'tri':
        return [(a, b) for a in range(r + 1) for b in range(r + 1 - a)]
    return [(a, b) for a in range(r + 1) for b in range(r + 1)]


_REF_CACHE = {}


def build_reference(kind, r, qspace='div'):
    key = (kind, r, qspace)
    if key in _REF_CACHE:
        return _REF_CACHE[key]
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

    # DOF 矩阵（精确）：面矩 ∫_σ q·n L_i(2t−1)、内部矩 ∫ ξ^a η^b ψ_comp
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

    C = D.inv()          # 列 j = 第 j 个对偶基函数系数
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
    Cf_exact = sp.zeros(len(mon_index), m)
    for j in range(m):
        for iv, (dx, dy) in enumerate(vecs):
            for (a, b), c in dx.items():
                Cf[mon_index[(a, b, 0)], j] += float(C[iv, j])
                Cf_exact[mon_index[(a, b, 0)], j] += C[iv, j] * c
            for (a, b), c in dy.items():
                Cf[mon_index[(a, b, 1)], j] += float(C[iv, j])
                Cf_exact[mon_index[(a, b, 1)], j] += C[iv, j] * c

    # Cq[j,a] = ∫_ref (div ψ̂_a) χ̂_j dξ（精确→float）：约束行/耦合矩阵（div 匹配核心）
    Qmons = _q_monomials(kind, r, qspace)
    nq = len(Qmons)
    Cq_exact = sp.zeros(nq, m)
    for a in range(m):
        div_mons = {}   # (p,q) -> coeff  of div ψ̂_a
        for iv, (dx, dy) in enumerate(vecs):
            cv = C[iv, a]
            if cv == 0:
                continue
            for (p, q), c in dx.items():
                if p >= 1:
                    div_mons[(p - 1, q)] = div_mons.get((p - 1, q), sp.Integer(0)) + cv * c * p
            for (p, q), c in dy.items():
                if q >= 1:
                    div_mons[(p, q - 1)] = div_mons.get((p, q - 1), sp.Integer(0)) + cv * c * q
        for j, (qa, qb) in enumerate(Qmons):
            s = sp.Integer(0)
            for (p, q), c in div_mons.items():
                I = _cell_monomial_integral(kind, p + qa, q + qb)
                s += c * sp.Rational(I.numerator, I.denominator)
            Cq_exact[j, a] = sp.simplify(s)
    Cq = np.array(Cq_exact.tolist(), float)

    # Q 质量（参考胞，精确积分→float）
    Mq = np.zeros((nq, nq))
    for j, (ja, jb) in enumerate(Qmons):
        for k, (ka, kb) in enumerate(Qmons):
            I = _cell_monomial_integral(kind, ja + ka, jb + kb)
            Mq[j, k] = float(I)

    # Pk 张量（精确有理→float 一次转换）：Pk[k1,k2][i,j] = ∫_ref ψ̂_i,comp1 ψ̂_j,comp2 dξ
    # W_K = (1/detJ) Σ_{k1,k2} (J^T Λ^{-1} J)[k1,k2] Pk[k1,k2] —— 无逐胞相消
    subs = {}
    for k in (0, 1):
        cols = {}
        for idx, (p, q, comp) in enumerate(mon_list):
            if comp == k:
                cols.setdefault((p, q), len(cols))
        Bk = sp.zeros(m, len(cols))
        for idx, (p, q, comp) in enumerate(mon_list):
            if comp == k:
                for ri in range(m):
                    Bk[ri, cols[(p, q)]] = Cf_exact[idx, ri]
        subs[k] = (Bk, list(cols.keys()))
    Pk = {}
    for k1 in (0, 1):
        for k2 in (0, 1):
            B1, mons1 = subs[k1]
            B2, mons2 = subs[k2]
            Ic = sp.zeros(len(mons1), len(mons2))
            for p_, (a1, b1) in enumerate(mons1):
                for q_, (a2, b2) in enumerate(mons2):
                    I = _cell_monomial_integral(kind, a1 + a2, b1 + b2)
                    Ic[p_, q_] = sp.Rational(I.numerator, I.denominator)
            Pk[(k1, k2)] = np.array((B1 * Ic * B2.T).tolist(), float)

    ref = {
        'kind': kind, 'r': r, 'm': m, 'nf': nf, 'ni': ni_dim,
        'C_exact': C, 'vecs': vecs, 'verts': verts, 'edges': edges,
        'Cf': Cf, 'mon_index': mon_index, 'mon_list': mon_list,
        'interior_mons': interior_mons,
        'Cq': Cq, 'Cq_exact': Cq_exact, 'Qmons': Qmons, 'nq': nq, 'Mq': Mq,
        'Pk': Pk,
    }
    _REF_CACHE[key] = ref
    return ref


def local_W(ref, J, Lam_inv):
    """W_K[i,j] = ∫_K (Λ^{-1}ψ_j)·ψ_i dx = (1/detJ) Σ_{k1,k2} (J^T Λ^{-1} J)[k1,k2] Pk[k1,k2]
       （Pk 精确有理一次构造；无逐胞相消，误差 ~1e-15）"""
    detJ = float(J[0, 0] * J[1, 1] - J[0, 1] * J[1, 0])
    assert detJ > 0, "detJ 必须为正"
    M = J.T @ Lam_inv @ J
    Pk = ref['Pk']
    W = M[0, 0] * Pk[(0, 0)] + M[0, 1] * Pk[(0, 1)] + M[1, 0] * Pk[(1, 0)] + M[1, 1] * Pk[(1, 1)]
    return W / detJ, detJ


def local_W_exact(kind, r, J, Lam_inv=None):
    """精确有理 W（sympy）——仅小规模对照用；J 须为有理可表"""
    ref = build_reference(kind, r)
    C = ref['C_exact']
    vecs = ref['vecs']
    m = ref['m']
    Js = sp.Matrix([[sp.Rational(str(J[0, 0])), sp.Rational(str(J[0, 1]))],
                    [sp.Rational(str(J[1, 0])), sp.Rational(str(J[1, 1]))]])
    detJ = Js.det()
    Mtx = Js.T * Js if Lam_inv is None else Js.T * sp.Matrix(2, 2, [float(v) for v in np.asarray(Lam_inv).ravel()]) * Js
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
                            mk = Mtx[k1, k2]
                            if mk == 0:
                                continue
                            for (a1, b1), c1 in dic1.items():
                                for (a2, b2), c2 in dic2.items():
                                    I = _cell_monomial_integral(kind, a1 + a2, b1 + b2)
                                    s += ci * cj * c1 * c2 * mk * sp.Rational(I.numerator, I.denominator)
            Wex[i, j] = sp.cancel(s / detJ)
    return Wex


# ============================================================================
# 2. 网格
# ============================================================================

def make_cell(kind, v0, e1, e2):
    J = np.column_stack([np.asarray(e1, float), np.asarray(e2, float)])
    return {'kind': kind, 'v0': np.asarray(v0, float), 'J': J}


def build_par_mesh(n, e1, e2, kind='quad'):
    """平行四边形格：p_{ij} = i*e1 + j*e2；quad=格胞，tri=每格对角劈 2"""
    e1 = np.asarray(e1, float)
    e2 = np.asarray(e2, float)
    cells, faces = [], {}

    def P(i, j):
        return i * e1 + j * e2

    def hface(i, j):
        return ('h', i, j)

    def vface(i, j):
        return ('v', i, j)

    for j in range(n + 1):
        for i in range(n):
            faces[hface(i, j)] = {'A': P(i, j), 'B': P(i + 1, j), 'n': None}
    for j in range(n):
        for i in range(n + 1):
            faces[vface(i, j)] = {'A': P(i, j), 'B': P(i, j + 1), 'n': None}
    for f in faces.values():
        d = f['B'] - f['A']
        f['n'] = np.array([d[1], -d[0]]) / np.linalg.norm(d)
    if kind == 'quad':
        for j in range(n):
            for i in range(n):
                cells.append(make_cell('quad', P(i, j), e1, e2))
                K = len(cells) - 1
                cells[K]['faces'] = [
                    (hface(i, j), 0), (vface(i + 1, j), 1),
                    (hface(i, j + 1), 2), (vface(i, j), 3),
                ]
    else:
        dface = lambda i, j: ('d', i, j)
        for j in range(n):
            for i in range(n):
                faces[dface(i, j)] = {'A': P(i, j), 'B': P(i + 1, j + 1), 'n': None}
                d = faces[dface(i, j)]['B'] - faces[dface(i, j)]['A']
                faces[dface(i, j)]['n'] = np.array([d[1], -d[0]]) / np.linalg.norm(d)
        for j in range(n):
            for i in range(n):
                p00, p10, p11, p01 = P(i, j), P(i + 1, j), P(i + 1, j + 1), P(i, j + 1)
                cells.append(make_cell('tri', p00, p10 - p00, p11 - p00))
                cells[-1]['faces'] = [(hface(i, j), 0), (vface(i + 1, j), 1), (dface(i, j), 2)]
                cells.append(make_cell('tri', p00, p11 - p00, p01 - p00))
                cells[-1]['faces'] = [(dface(i, j), 0), (hface(i, j + 1), 1), (vface(i, j), 2)]
    return cells, faces


def build_quad_mesh(n, Lx=1.0, Ly=1.0):
    return build_par_mesh(n, [Lx / n, 0.0], [0.0, Ly / n], 'quad')


def build_tri_mesh(n, Lx=1.0, Ly=1.0):
    return build_par_mesh(n, [Lx / n, 0.0], [0.0, Ly / n], 'tri')


def finalize_mesh(cells, faces, ref):
    """面-胞关联：eps（全局法向 vs 胞外法向）、chi（参数方向翻转 (−1)^i）"""
    r = ref['r']
    for f in faces.values():
        f['inc'] = []
        f['boundary'] = False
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
    for f in faces.values():
        if len(f['inc']) == 1:
            f['boundary'] = True
    return cells, faces


# ============================================================================
# 3. 装配 + 求解
# ============================================================================

GT, GW = np.polynomial.legendre.leggauss(12)
GT = 0.5 * (GT + 1.0)
GW = 0.5 * GW


def edge_integral_g(gfun, fid, faces, i, r):
    """(2i+1)∫_0^1 g(x(t)) L_i(2t−1) dt（t 沿全局面 A→B）= <g, τ_(σ,i)·n_σ>"""
    face = faces[fid]
    A, B = face['A'], face['B']
    pts = A[None, :] + GT[:, None] * (B - A)[None, :]
    gvals = np.array([gfun(px, py) for px, py in pts])
    Li = np.polynomial.legendre.legval(2 * GT - 1, np.eye(r + 1)[i])
    return (2 * i + 1) * float(np.sum(GW * gvals * Li))


def face_moments_qex(qex, fid, faces, r):
    """q_σ^i = ∫_σ q_ex·n_σ L_i(2t−1) ds（n_σ = 全局面法向）"""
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


def cell_quad(cell, ref, nq=None):
    """物理胞求积点（Duffy/张量），返回 (pts_phys, xi_eta, w*detJ)"""
    if nq is None:
        nq = ref['r'] + 4
    xg, wg = np.polynomial.legendre.leggauss(nq)
    pts_t = 0.5 * (xg + 1.0)
    ws = 0.5 * wg
    detJ = cell['detJ']
    X, S, Wq = [], [], []
    if ref['kind'] == 'tri':
        for a, wa in zip(pts_t, ws):
            for b, wb in zip(pts_t, ws):
                xi, eta = a, b * (1 - a)
                X.append(cell['v0'] + cell['J'] @ np.array([xi, eta]))
                S.append((xi, eta))
                Wq.append(wa * wb * (1 - a) * detJ)
    else:
        for a, wa in zip(pts_t, ws):
            for b, wb in zip(pts_t, ws):
                X.append(cell['v0'] + cell['J'] @ np.array([a, b]))
                S.append((a, b))
                Wq.append(wa * wb * detJ)
    return np.array(X), np.array(S), np.array(Wq)


def moments_f(cell, ref, ffun, nq=None):
    """(f, χ̂_j)_K = detJ ∫_ref f(F(ξ)) χ̂_j dξ"""
    X, S, Wq = cell_quad(cell, ref, nq)
    fv = np.array([ffun(px, py) for px, py in X])
    out = np.zeros(ref['nq'])
    for j, (qa, qb) in enumerate(ref['Qmons']):
        out[j] = float(np.sum(Wq * fv * (S[:, 0] ** qa) * (S[:, 1] ** qb)))
    return out


def moments_uex(cell, ref, uex, nq=None):
    X, S, Wq = cell_quad(cell, ref, nq)
    uv = np.array([uex(px, py) for px, py in X])
    out = np.zeros(ref['nq'])
    for j, (qa, qb) in enumerate(ref['Qmons']):
        out[j] = float(np.sum(Wq * uv * (S[:, 0] ** qa) * (S[:, 1] ** qb)))
    return out


def norm_uex_sq(cell, ref, uex, nq=None):
    X, S, Wq = cell_quad(cell, ref, nq)
    uv = np.array([uex(px, py) for px, py in X])
    return float(np.sum(Wq * uv * uv))


def cell_int(f, cell, ref, nq=None):
    X, S, Wq = cell_quad(cell, ref, nq)
    return float(np.sum(Wq * np.array([f(px, py) for px, py in X])))


class System:
    """全局装配：dofs = 面矩（共享）+ 胞内部矩（局部）；u = Q 矩（乘子）
       KKT: [W −B; Bᵀ 0][c; u] = [−G; f_r]，A = BᵀW⁻¹B"""

    def __init__(self, cells, faces, ref, Lam=None, beta=0.0, drop_basis=None,
                 multiplier='full', drop_rows=None, qspace=None):
        self.cells, self.faces, self.ref = cells, faces, ref
        r = ref['r']
        self.r = r
        self.nf = len(faces)
        self.nc = len(cells)
        self.nfdof = (r + 1) * self.nf
        self.ni = ref['ni']
        self.ndof = self.nfdof + self.nc * self.ni
        Lam = np.eye(2) if Lam is None else np.asarray(Lam, float)
        Lam_inv = np.linalg.inv(Lam)
        self.face_ids = list(faces.keys())
        self.fidx = {fid: k for k, fid in enumerate(self.face_ids)}
        drop_rows = set(drop_rows or [])
        if multiplier == 'p0':
            self.active = [j for j in range(ref['nq']) if j == 0]
        else:
            self.active = [j for j in range(ref['nq']) if j not in drop_rows]
        self.nq_u = len(self.active)
        self.nu = self.nc * self.nq_u

        rows, cols, vals = [], [], []
        brows, bcols, bvals = [], [], []
        self.cell_Wloc = []
        for K, c in enumerate(cells):
            W, detJ = local_W(ref, c['J'], Lam_inv)
            if beta != 0.0:
                W = W * (1.0 + beta)
                PARAM_REGISTRY['beta'] = beta
            if drop_basis is not None:
                W = W.copy()
                W[drop_basis, :] = 0.0
                W[:, drop_basis] = 0.0
                W[drop_basis, drop_basis] = 1.0
            c['detJ'] = detJ
            self.cell_Wloc.append(W)
            # local→global: (g, s)
            loc = []
            for (fid, lf) in c['faces']:
                d = [d for d in faces[fid]['inc'] if d['cell'] == K][0]
                for i in range(r + 1):
                    g = self.fidx[fid] * (r + 1) + i
                    loc.append((g, float(d['chi'][i]) * float(d['eps'])))
            for ii in range(self.ni):
                loc.append((self.nfdof + K * self.ni + ii, 1.0))
            for a in range(ref['m']):
                ga, sa = loc[a]
                for b in range(ref['m']):
                    gb, sb = loc[b]
                    v = sa * sb * W[a, b]
                    if v != 0.0:
                        rows.append(ga); cols.append(gb); vals.append(v)
                for jj, j in enumerate(self.active):
                    bc = K * self.nq_u + jj
                    v2 = sa * ref['Cq'][j, a]
                    if v2 != 0.0:
                        brows.append(ga); bcols.append(bc); bvals.append(v2)
        self.W = ssp.csc_matrix((vals, (rows, cols)), shape=(self.ndof, self.ndof))
        self.B = ssp.csc_matrix((bvals, (brows, bcols)), shape=(self.ndof, self.nu))

    def build_rhs(self, gfun, ffun, nq=None):
        G = np.zeros(self.ndof)
        if gfun is not None:
            for fid, f in self.faces.items():
                if f['boundary']:
                    d = f['inc'][0]   # 边界面唯一胞；⟨g,τ·n⟩ 用域外法向 = ε·n_σ
                    for i in range(self.r + 1):
                        val = edge_integral_g(gfun, fid, self.faces, i, self.r)
                        G[self.fidx[fid] * (self.r + 1) + i] += float(d['eps']) * val
        fvec = np.zeros(self.nu)
        for K, c in enumerate(self.cells):
            mf = moments_f(c, self.ref, ffun, nq)
            for jj, j in enumerate(self.active):
                fvec[K * self.nq_u + jj] = mf[j]
        return G, fvec

    def solve(self, gfun, ffun, nq=None, direct=True, rtol=1e-10):
        G, fvec = self.build_rhs(gfun, ffun, nq)
        if direct:
            S = ssp.bmat([[self.W, -self.B], [self.B.T, None]], format='csc')
            rhs = np.concatenate([-G, fvec])
            sol = spla.spsolve(S, rhs)
            c, u = sol[:self.ndof], sol[self.ndof:]
            return c, u, G, fvec
        luW = spla.splu(self.W.tocsc())
        b = fvec + self.B.T @ luW.solve(G)

        def A_mv(uk):
            return self.B.T @ luW.solve(self.B @ uk)

        Aop = spla.LinearOperator((self.nu, self.nu), matvec=A_mv)
        u, info = spla.cg(Aop, b, rtol=rtol, maxiter=20000)
        if info != 0:
            log(f'[warn] CG info={info}')
        c = luW.solve(self.B @ u - G)
        return c, u, G, fvec

    def matvec_A(self, u, luW=None):
        if luW is None:
            luW = spla.splu(self.W.tocsc())
        return self.B.T @ luW.solve(self.B @ u)

    def dense_A(self, luW=None):
        if luW is None:
            luW = spla.splu(self.W.tocsc())
        A = np.zeros((self.nu, self.nu))
        for k in range(self.nu):
            e = np.zeros(self.nu); e[k] = 1.0
            A[:, k] = self.matvec_A(e, luW)
        return A

    def mass_matrix(self):
        """M[u,u'] = (u, u')_Ω 在乘子矩坐标：块对角 detJ·Mq（'div' Q 时）"""
        M = np.zeros((self.nu, self.nu))
        for K, c in enumerate(self.cells):
            blk = c['detJ'] * self.ref['Mq'][np.ix_(self.active, self.active)]
            i0 = K * self.nq_u
            M[i0:i0 + self.nq_u, i0:i0 + self.nq_u] = blk
        return M

    def restrict(self, keep_dofs):
        """纯 Neumann：去掉边界面自由度（固定为 0）"""
        sub = System.__new__(System)
        sub.__dict__.update(self.__dict__)
        sub.W = self.W[keep_dofs][:, keep_dofs]
        sub.B = self.B[keep_dofs, :]
        sub.ndof = int(np.sum(keep_dofs))
        sub.keep_dofs = keep_dofs
        return sub


def free_interior_face_mask(sysobj):
    """所有自由度除边界面矩外"""
    keep = np.ones(sysobj.ndof, bool)
    for fid, f in sysobj.faces.items():
        if f['boundary']:
            g0 = sysobj.fidx[fid] * (sysobj.r + 1)
            keep[g0:g0 + sysobj.r + 1] = False
    return keep


def manufactured_dofs(sysobj, uex, qex):
    """c*（q_ex 的精确自由度：面矩 + 内部矩）、m_ex（(u_ex, χ_j)_K）"""
    ref = sysobj.ref
    r = sysobj.r
    c = np.zeros(sysobj.ndof)
    for fid, f in sysobj.faces.items():
        qm = face_moments_qex(qex, fid, sysobj.faces, r)
        for i in range(r + 1):
            c[sysobj.fidx[fid] * (r + 1) + i] = qm[i]
    m_ex = np.zeros(sysobj.nu)
    for K, cl in enumerate(sysobj.cells):
        detJ = cl['detJ']
        Jinv = np.linalg.inv(cl['J'])
        X, S, Wq = cell_quad(cl, ref)
        # 内部矩：∫_ref ξ^a η^b q̂_comp dξ，q̂ = detJ J^{-1} q_ex(F(ξ))
        qhat = np.array([detJ * (Jinv @ qex(px, py)) for px, py in X])
        for ii, (a, b, comp) in enumerate(ref['interior_mons']):
            c[sysobj.nfdof + K * sysobj.ni + ii] = float(
                np.sum((Wq / detJ) * qhat[:, comp] * (S[:, 0] ** a) * (S[:, 1] ** b)))
        # u 未知量 = χ 基系数（KKT 乘子）：λ = M_phys^{-1}·矩；矩 = (u_ex, χ_j)_K
        me_full = moments_uex(cl, ref, uex)
        me = me_full[sysobj.active]
        M = detJ * ref['Mq'][np.ix_(sysobj.active, sysobj.active)]
        lam = np.linalg.solve(M, me)
        for jj, j in enumerate(sysobj.active):
            m_ex[K * sysobj.nq_u + jj] = lam[jj]
    return c, m_ex


def pair_residual(sysobj, c_star, m_ex, G, fvec):
    """制造对 (q*, Πu_ex) 代入离散方程的残差（复现缺陷，纯代数）"""
    r1 = sysobj.W @ c_star + G - sysobj.B @ m_ex
    r2 = sysobj.B.T @ c_star - fvec
    return float(np.max(np.abs(r1))) if r1.size else 0.0, float(np.max(np.abs(r2))) if r2.size else 0.0


# ============================================================================
# 4. P1：sympy 精确（∂E/∂u 系数、非面局部项=0、反号恒等）+ 数值
# ============================================================================

def _exact_W_quad_r1():
    """quad r=1 单位胞精确 W（Λ=I）"""
    kind, r = 'quad', 1
    ref = build_reference(kind, r)
    C = ref['C_exact']
    vecs = ref['vecs']
    m = ref['m']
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
                            if k1 != k2:
                                continue
                            for (a1, b1), c1 in dic1.items():
                                for (a2, b2), c2 in dic2.items():
                                    I = _cell_monomial_integral(kind, a1 + a2, b1 + b2)
                                    s += ci * cj * c1 * c2 * sp.Rational(I.numerator, I.denominator)
            Wex[i, j] = sp.simplify(s)
    return ref, Wex


def Cq_independent(ref):
    """独立路径：sympy 对 ψ̂_a 符号求导 + sp.integrate 逐元积分 (div ψ̂_a, χ̂_j)"""
    kind = ref['kind']
    x, y = sp.symbols('x y')
    m, nq = ref['m'], ref['nq']
    C = ref['C_exact']
    vecs = ref['vecs']
    out = sp.zeros(nq, m)
    basis = []
    for a in range(m):
        vx = sp.Integer(0)
        vy = sp.Integer(0)
        for iv, (dx, dy) in enumerate(vecs):
            cv = C[iv, a]
            if cv == 0:
                continue
            for (p, q), c in dx.items():
                vx += cv * c * x ** p * y ** q
            for (p, q), c in dy.items():
                vy += cv * c * x ** p * y ** q
        basis.append((sp.expand(vx), sp.expand(vy)))
    for a in range(m):
        vx, vy = basis[a]
        div = sp.expand(sp.diff(vx, x) + sp.diff(vy, y))
        for j, (qa, qb) in enumerate(ref['Qmons']):
            integ = div * x ** qa * y ** qb
            if kind == 'tri':
                val = sp.integrate(sp.integrate(integ, (y, 0, 1 - x)), (x, 0, 1))
            else:
                val = sp.integrate(sp.integrate(integ, (y, 0, 1)), (x, 0, 1))
            out[j, a] = sp.simplify(val)
    return out


def p1_sympy():
    """2 胞 patch（[0,1]² + [1,2]×[0,1]，quad r=1，全精确有理）：
       (s1) A = BᵀW⁻¹B 对称精确（Ê Hessian 恒等）；
       (s2) Cq 行 = 独立 sympy 积分 (div τ̂_a, χ̂_j)（胞行 = 散度矩；全 kind×r 核对）；
       (s3) 非面局部项 = 0：通量泛函 F̂ 对内部矩自由度系数全 0（通量全挂面矩）；
       (s4) F̂(K,σ)+F̂(L,σ) ≡ 0（反号线性型恒等）；
       (s5) χ=1 行 = 纯面项 Σ_σ ε q_σ^0（守恒行恒等）。"""
    kind, r = 'quad', 1
    ref, Wloc = _exact_W_quad_r1()
    m = ref['m']
    nq = ref['nq']

    # 2 胞 patch
    cells = [make_cell('quad', [0, 0], [1, 0], [0, 1]),
             make_cell('quad', [1, 0], [1, 0], [0, 1])]
    faces = {
        'b0': {'A': np.array([0., 0.]), 'B': np.array([1., 0.]), 'n': np.array([0., -1.])},
        'b1': {'A': np.array([1., 0.]), 'B': np.array([2., 0.]), 'n': np.array([0., -1.])},
        't0': {'A': np.array([0., 1.]), 'B': np.array([1., 1.]), 'n': np.array([0., 1.])},
        't1': {'A': np.array([1., 1.]), 'B': np.array([2., 1.]), 'n': np.array([0., 1.])},
        'l0': {'A': np.array([0., 0.]), 'B': np.array([0., 1.]), 'n': np.array([-1., 0.])},
        'mid': {'A': np.array([1., 0.]), 'B': np.array([1., 1.]), 'n': np.array([1., 0.])},
        'r1': {'A': np.array([2., 0.]), 'B': np.array([2., 1.]), 'n': np.array([1., 0.])},
    }
    cells[0]['faces'] = [('b0', 0), ('mid', 1), ('t0', 2), ('l0', 3)]
    cells[1]['faces'] = [('b1', 0), ('r1', 1), ('t1', 2), ('mid', 3)]
    cells, faces = finalize_mesh(cells, faces, ref)

    nf = len(faces)
    face_ids = list(faces.keys())
    fidx = {f: k for k, f in enumerate(face_ids)}
    nfdof = nf * (r + 1)
    ni = ref['ni']
    nc = len(cells)
    ndof = nfdof + nc * ni
    nu = nc * nq

    Wg = sp.zeros(ndof, ndof)
    B = sp.zeros(ndof, nu)
    for K, c in enumerate(cells):
        loc = []
        for (fid, lf) in c['faces']:
            d = [d for d in faces[fid]['inc'] if d['cell'] == K][0]
            for i in range(r + 1):
                g = fidx[fid] * (r + 1) + i
                s = sp.Integer(1) if (d['chi'][i] * d['eps']) > 0 else sp.Integer(-1)
                loc.append((g, s))
        for ii in range(ni):
            loc.append((nfdof + K * ni + ii, sp.Integer(1)))
        for a in range(m):
            ga, sa = loc[a]
            for b in range(m):
                gb, sb = loc[b]
                Wg[ga, gb] += sa * sb * Wloc[a, b]
            for j in range(nq):
                B[ga, K * nq + j] += sa * ref['Cq_exact'][j, a]

    A = sp.simplify(B.T * Wg.inv() * B)
    s1 = all(A[i, j] == A[j, i] for i in range(nu) for j in range(nu))

    # (s2) 全 (kind,r)：Cq 与独立 sympy 积分逐元相等
    s2 = True
    s2_detail = []
    for kd in ['quad', 'tri']:
        for rr in [1, 2]:
            rfr = build_reference(kd, rr)
            Cq_ind = Cq_independent(rfr)
            ok = all(sp.simplify(Cq_ind[j, a] - rfr['Cq_exact'][j, a]) == 0
                     for j in range(rfr['nq']) for a in range(rfr['m']))
            s2 = s2 and ok
            s2_detail.append(f'{kd}r{rr}:{int(ok)}')

    # (s3) 非面局部项 = 0：参考元面矩泛函在内部矩对偶基函数上全 0（精确）
    Ddof = build_dof_matrix(ref)
    s3 = all(sp.simplify(Ddof[k, a]) == 0
             for k in range(ref['nf'] * (r + 1)) for a in range(ref['nf'] * (r + 1), m))

    # (s4) F̂(K,σ)+F̂(L,σ) ≡ 0（ε 反号恒等）
    s4 = True
    for fid, f in faces.items():
        if len(f['inc']) == 2:
            d0, d1 = f['inc']
            if abs(d0['eps'] + d1['eps']) > 0:
                s4 = False

    # (s5) χ=1 行 = 纯面项：B 的 (K,1) 列对内部矩行系数 = 0
    s5 = True
    for K in range(nc):
        for ii in range(ni):
            a_int = nfdof + K * ni + ii
            if sp.simplify(B[a_int, K * nq + 0]) != 0:
                s5 = False
    log(f'  s2 明细：{" ".join(s2_detail)}')
    return s1, s2, s3, s4, s5


def build_dof_matrix(ref):
    """面矩 DOF 泛函在对偶基上的取值矩阵（精确）：nf*(r+1) × m"""
    m = ref['m']
    r = ref['r']
    nf = ref['nf']
    D = sp.zeros(nf * (r + 1), m)
    verts, edges = ref['verts'], ref['edges']
    C = ref['C_exact']
    vecs = ref['vecs']
    for a in range(m):
        col = []
        for (ea, eb, n, length) in edges:
            pa, pb = verts[ea], verts[eb]
            px = pa[0] + T * (pb[0] - pa[0])
            py = pa[1] + T * (pb[1] - pa[1])
            dx = {}
            dy = {}
            for iv, (ddx, ddy) in enumerate(vecs):
                cv = C[iv, a]
                if cv == 0:
                    continue
                for (p, q), c in ddx.items():
                    dx[(p, q)] = dx.get((p, q), sp.Integer(0)) + cv * c
                for (p, q), c in ddy.items():
                    dy[(p, q)] = dy.get((p, q), sp.Integer(0)) + cv * c
            vx = sp.expand(sum(c * px ** p * py ** q for (p, q), c in dx.items())) if dx else sp.Integer(0)
            vy = sp.expand(sum(c * px ** p * py ** q for (p, q), c in dy.items())) if dy else sp.Integer(0)
            integ = sp.expand(vx * n[0] + vy * n[1])
            for i in range(r + 1):
                val = length * sp.integrate(sp.expand(integ * sp.legendre(i, 2 * T - 1)), (T, 0, 1))
                col.append(sp.simplify(val))
        for k, val in enumerate(col):
            D[k, a] = val
    return D


def p1_checks():
    t0 = time.time()
    s1, s2, s3, s4, s5 = p1_sympy()
    record('checks', 'P1-face-locality',
           'sympy 精确（2×2 quad r=1 有理）：A=Aᵀ / 行=散度矩恒等 / 非面局部项=0 / 反号恒等 / χ=1纯面项',
           f'{s1}/{s2}/{s3}/{s4}/{s5}', 'True/True/True/True/True',
           'green' if (s1 and s2 and s3 and s4 and s5) else 'red')
    log(f'  sympy 段耗时 {time.time() - t0:.1f}s')

    for kind, n in [('quad', 3), ('tri', 2)]:
        r = 1
        ref = build_reference(kind, r)
        cells, faces = build_quad_mesh(n) if kind == 'quad' else build_tri_mesh(n)
        cells, faces = finalize_mesh(cells, faces, ref)
        sysobj = System(cells, faces, ref)
        A = sysobj.dense_A()
        asym = float(np.max(np.abs(A - A.T)))
        record('checks', 'P1-face-locality', f'{kind} r=1 max|A−Aᵀ|', f'{asym:.3e}', '<1e-12',
               'green' if asym < 1e-12 else 'red')
        uex = lambda x, y: 1.0 + 2 * x - 3 * y + x * x + x * y + y * y
        ffun = lambda x, y: -4.0
        c, u, G, fvec = sysobj.solve(uex, ffun)
        # 约束残差（全部 χ 行）+ 守恒行（χ=1）
        cons_all = float(np.max(np.abs(sysobj.B.T @ c - fvec)))
        j1 = 0  # Qmons[0] = (0,0) = 1
        cons_mean = 0.0
        for K in range(sysobj.nc):
            cons_mean = max(cons_mean, abs((sysobj.B.T @ c - fvec)[K * sysobj.nq_u + j1]))
        anti = 0.0
        for fid, ff in faces.items():
            if len(ff['inc']) == 2:
                d0, d1 = ff['inc']
                for i in range(r + 1):
                    g = sysobj.fidx[fid] * (r + 1) + i
                    # F̂_{K,σ}^i = ε_K q_σ^i（同一共享自由度）；M4 变异（两套 dof）应使此项红
                    anti = max(anti, abs(d0['eps'] * c[g] + d1['eps'] * c[g]))
        record('checks', 'P1-face-locality', f'{kind} max|约束残差(全部χ)/守恒行(χ=1)/F̂_K+F̂_L',
               f'{cons_all:.3e}/{cons_mean:.3e}/{anti:.3e}', '<1e-12',
               'green' if (cons_all < 1e-12 and cons_mean < 1e-12 and anti < 1e-12) else 'red')


# ============================================================================
# 5. 死因回归（falsifiable #1）+ OP-1 判决（#5）
# ============================================================================

def death_regression():
    """单胞 [0,1]²、RT₁、Λ=I、u_ex=x、见证 τ₀=((x²−x)/2,0)：
       复现缺陷 = residual(q*, Π_r u_ex; τ₀) = (q*,τ₀)+<g,τ₀·n>−(Πu,div τ₀)
       P_r 乘子：0（精确 ℚ）；P₀ 乘子（M1 变异）：恰 1/12。"""
    q = Fraction
    tau0x = [q(0), q(-1, 2), q(1, 2)]           # (x²−x)/2 系数 [1, x, x²]
    flux_term = -_poly_int_01(tau0x)             # ∫∫ q*·τ₀ = −∫₀¹τ₀x dx = 1/12
    bnd_term = q(0)                              # τ₀·n|∂K ≡ 0
    assert (q(0) ** 2 - q(0)) / 2 == 0 and (q(1) ** 2 - q(1)) / 2 == 0
    div_tau0 = [q(-1, 2), q(1)]                  # x − 1/2 系数 [1, x]
    # (Π_r x, div τ₀)：div τ₀ = x−1/2 ∈ P_1 ⊂ Q ⇒ Π_1 x = x（unit 胞 ∫∫ x(x−1/2) = 1/12）
    u_full = q(1, 12)                            # (x, x−1/2) = 1/12
    # P₀：(ū, div τ₀) = (1/2)∫(x−1/2) = 0
    u_p0 = q(0)
    defect_full = flux_term + bnd_term - u_full
    defect_p0 = flux_term + bnd_term - u_p0
    record('checks', 'P3-reproduction',
           '死因回归 #1：复现缺陷 residual(q*,Π₁x;τ₀)（精确 ℚ，mimetic-flux=1/12）',
           str(defect_full), '<1e-12', 'green' if abs(defect_full) < q(1, 10 ** 12) else 'red')
    record('mutation', 'M1-multiplier-P0',
           'M1 乘子降 P₀：缺陷 residual(q*,Π₀x;τ₀)（精确 ℚ）',
           str(defect_p0), '=0 才绿（实测应=1/12）', 'red' if defect_p0 != 0 else 'green')

    # float 单胞路：全 RT₁ dof 见证集上的最大缺陷 + 求解复现
    kind, r = 'quad', 1
    ref = build_reference(kind, r)
    cells, faces = build_quad_mesh(1)
    cells, faces = finalize_mesh(cells, faces, ref)
    uex = lambda x, y: x
    qex = lambda x, y: np.array([-1.0, 0.0])
    ffun = lambda x, y: 0.0
    sysobj = System(cells, faces, ref)
    G, fvec = sysobj.build_rhs(uex, ffun)
    c_star, m_ex = manufactured_dofs(sysobj, uex, qex)
    r1, r2 = pair_residual(sysobj, c_star, m_ex, G, fvec)
    record('checks', 'P3-reproduction',
           '死因回归 #1（float）：制造对残差 max|式1|/|式2|（单胞 RT₁）',
           f'{r1:.3e}/{r2:.3e}', '<1e-12', 'green' if max(r1, r2) < 1e-12 else 'red')
    c, u, G2, fv2 = sysobj.solve(uex, ffun)
    err = max(float(np.max(np.abs(c - c_star))), float(np.max(np.abs(u - m_ex))))
    record('checks', 'P3-reproduction',
           '死因回归 #1（float）：求解 vs 制造对 max|Δc|,|Δu|', f'{err:.3e}', '<1e-12',
           'green' if err < 1e-12 else 'red')

    # OP-1 判决（falsifiable #5）：P₀ 压回是否仍复现 P₂？
    sysp0 = System(cells, faces, ref, multiplier='p0')
    Gp, fvp = sysp0.build_rhs(uex, ffun)
    cs, ms = manufactured_dofs(sysp0, uex, qex)
    r1p, r2p = pair_residual(sysp0, cs, ms, Gp, fvp)
    record('mutation', 'M1-multiplier-P0',
           'OP-1 判决：P₀ 乘子单胞制造对残差（复现 x∈P₂？）', f'{max(r1p, r2p):.3e}',
           '<1e-9 才算复现（预期崩回 1/12 型）',
           'green' if max(r1p, r2p) < 1e-9 else 'red')


def _poly_int_01(coeffs):
    return sum((Fraction(c) / (m + 1) for m, c in enumerate(coeffs)), Fraction(0))


# ============================================================================
# 6. P3-reproduction：r=1 复现 P₂、r=2 复现 P₃（quad/tri）
# ============================================================================

def poly_fields(deg):
    """总次数 ≤ deg 的单项式场 (u, q=−∇u, f=−Δu)"""
    flds = {}
    for a in range(deg + 1):
        for b in range(deg + 1 - a):
            name = f'x{a}y{b}'
            def u(x, y, a=a, b=b):
                return (x ** a) * (y ** b)
            def qe(x, y, a=a, b=b):
                gx = -a * x ** (a - 1) * y ** b if a >= 1 else 0.0
                gy = -b * x ** a * y ** (b - 1) if b >= 1 else 0.0
                return np.array([float(gx), float(gy)])
            def f(x, y, a=a, b=b):
                lap = 0.0
                if a >= 2:
                    lap += a * (a - 1) * x ** (a - 2) * y ** b
                if b >= 2:
                    lap += b * (b - 1) * x ** a * y ** (b - 2)
                return float(-lap)
            flds[name] = (u, qe, f)
    return flds


def p3_reproduction():
    # (a) div 匹配核验：rank(Cq) = dim Q = dim span(div RT_r)
    for kind in ['quad', 'tri']:
        for r in [1, 2]:
            ref = build_reference(kind, r)
            rk = int(np.linalg.matrix_rank(ref['Cq']))
            record('checks', 'P3-reproduction',
                   f'div 匹配核验 {kind} r={r}：rank(Cq)/dim Q/行数',
                   f'{rk}/{ref["nq"]}/{ref["nq"]}', f'rank=dim Q={ref["nq"]}',
                   'green' if rk == ref['nq'] else 'red')

    # (b) W_K 构造 vs 精确有理真值（r=1,2；J 有理）
    for kind in ['quad', 'tri']:
        for r in [1, 2]:
            ref = build_reference(kind, r)
            J = np.array([[1.0, 0.25], [0.0, 1.0]]) if kind == 'quad' else np.array([[1.0, 0.3], [0.0, 0.8]])
            Wq, _ = local_W(ref, J, np.eye(2))
            Wex = local_W_exact(kind, r, J)
            d = float(np.max(np.abs(Wq - np.array(Wex.tolist(), float))))
            record('checks', 'P3-reproduction',
                   f'W_K 求积构造 vs 精确有理真值 {kind} r={r}', f'{d:.3e}', '<1e-12',
                   'green' if d < 1e-12 else 'red')

    # (c) 多项式复现：r=1 复现 P₂、r=2 复现 P₃
    for kind, n in [('quad', 3), ('tri', 2)]:
        for r, deg in [(1, 2), (2, 3)]:
            ref = build_reference(kind, r)
            cells, faces = build_quad_mesh(n) if kind == 'quad' else build_tri_mesh(n)
            cells, faces = finalize_mesh(cells, faces, ref)
            sysobj = System(cells, faces, ref)
            flds = poly_fields(deg)
            flds['combo'] = (
                lambda x, y: sum((k + 1) * v[0](x, y) for k, v in enumerate(poly_fields(deg).values())),
                lambda x, y: sum((k + 1) * v[1](x, y) for k, v in enumerate(poly_fields(deg).values())),
                lambda x, y: sum((k + 1) * v[2](x, y) for k, v in enumerate(poly_fields(deg).values())),
            )
            worst = 0.0
            worst_name = ''
            for fname, (uex, qex, ffun) in flds.items():
                G, fvec = sysobj.build_rhs(uex, ffun)
                c_star, m_ex = manufactured_dofs(sysobj, uex, qex)
                r1, r2 = pair_residual(sysobj, c_star, m_ex, G, fvec)
                c, u, _, _ = sysobj.solve(uex, ffun)
                d1 = max(r1, r2)
                d2 = max(float(np.max(np.abs(c - c_star))), float(np.max(np.abs(u - m_ex))))
                d = max(d1, d2)
                if d > worst:
                    worst, worst_name = d, fname
            record('checks', 'P3-reproduction',
                   f'{kind} r={r} 复现 P{deg}（{len(flds)} 场，u∈P_{r+1}）：max 复现残差（对/解）@最差场',
                   f'{worst:.3e} [{worst_name}]', '<1e-9',
                   'green' if worst < 1e-9 else 'red')

    # (d) 补充：quad 严格『总次数 P_r』读法缺陷（spec 措辞对照，非裁决行）
    for r in [1, 2]:
        ref_t = build_reference('quad', r, qspace='total')
        ref_d = build_reference('quad', r)
        cells, faces = build_quad_mesh(1)
        cells, faces = finalize_mesh(cells, faces, ref_t)
        sysobj = System(cells, faces, ref_t)
        deg = 2 if r == 1 else 3
        worst = 0.0
        for fname, (uex, qex, ffun) in poly_fields(deg).items():
            G, fvec = sysobj.build_rhs(uex, ffun)
            c_star, m_ex = manufactured_dofs(sysobj, uex, qex)
            r1, r2 = pair_residual(sysobj, c_star, m_ex, G, fvec)
            worst = max(worst, r1, r2)
        record('notes', 'quad-total-P_r-reading',
               f'补充：quad 严格总次数 P_{r} 乘子读法（非 div 匹配）单胞复现缺陷 max',
               f'{worst:.3e}', '（读法缺陷实录，不入裁决）', 'n.a.')


# ============================================================================
# 7. P2：纯 Neumann ker A = 1、λ_min、棋盘模、畸变族
# ============================================================================

def p2_checks():
    # (a) 纯 Neumann：ker A 维数 = 1（常数模），λ_min⁺>0，无棋盘模
    traj = []
    for kind in ['quad', 'tri']:
        for n in [2, 4, 8, 16]:
            r = 1
            ref = build_reference(kind, r)
            cells, faces = build_quad_mesh(n) if kind == 'quad' else build_tri_mesh(n)
            cells, faces = finalize_mesh(cells, faces, ref)
            sysobj = System(cells, faces, ref)
            keep = free_interior_face_mask(sysobj)
            sub = sysobj.restrict(keep)
            luW = spla.splu(sub.W.tocsc())
            A = sub.dense_A(luW)
            A = 0.5 * (A + A.T)
            w, V = np.linalg.eigh(A)
            lmax = float(w[-1])
            tol = 1e-8 * lmax
            kern = int(np.sum(np.abs(w) < tol))
            # 常数函数在 χ 基系数坐标 = 每胞 (1,0,0,…)（χ_0 = 1）
            one_cell = np.zeros(sub.nq_u)
            one_cell[0] = 1.0
            const_vec = np.tile(one_cell, sub.nc)
            const_vec /= np.linalg.norm(const_vec)
            corr = float(abs(V[:, 0] @ const_vec))
            cb_cell = np.array([(-1.0) ** (i % n + i // n) for i in range(sysobj.nc)])
            cb = np.repeat(cb_cell, sysobj.nq_u)
            cb_corr = float(np.max(np.abs(V[:, :4].T @ (cb / np.linalg.norm(cb)))))
            lmin_pos = float(w[kern]) if kern < len(w) else 0.0
            traj.append((kind, n, lmin_pos, lmax, kern, corr, cb_corr))
            record('checks', 'P2-lambda-min',
                   f'纯Neumann {kind} r=1 n={n}：ker/λ_min⁺/λ_max/常数corr/棋盘corr(max低4模)',
                   f'{kern}/{lmin_pos:.4e}/{lmax:.4e}/{corr:.3f}/{cb_corr:.3f}',
                   'ker=1 且 λ_min⁺>0 且 常数corr>0.999',
                   'green' if (kern == 1 and lmin_pos > 0 and corr > 0.999) else 'red')
        # λ_min⁺ 对 h 的斜率（raw + 质量归一），如实记账
        sub_tr = [t for t in traj if t[0] == kind]
        ns = np.array([t[1] for t in sub_tr], float)
        lm = np.array([t[2] for t in sub_tr], float)
        p_raw = float(np.polyfit(np.log(1.0 / ns), np.log(lm), 1)[0])
        # 质量归一：M = 乘子质量阵；广义特征值 λ_gen = λ_min⁺(M^{-1/2}AM^{-1/2})
        gens = []
        for (kk, n, l1, l2, kern, corr, cbc) in sub_tr:
            ref = build_reference(kind, 1)
            cells, faces = build_quad_mesh(n) if kind == 'quad' else build_tri_mesh(n)
            cells, faces = finalize_mesh(cells, faces, ref)
            sysobj = System(cells, faces, ref)
            keep = free_interior_face_mask(sysobj)
            sub = sysobj.restrict(keep)
            luW = spla.splu(sub.W.tocsc())
            A = sub.dense_A(luW)
            A = 0.5 * (A + A.T)
            M = sysobj.mass_matrix()   # 限制只作用于 q 自由度，u 空间不变
            wgen = sla.eigh(A, M, eigvals_only=True)
            wgen = np.sort(np.abs(wgen))
            gens.append(float(wgen[1]))   # wgen[0] ≈ 常数核
        gens = np.array(gens)
        p_gen = float(np.polyfit(np.log(1.0 / ns), np.log(gens), 1)[0])
        record('checks', 'P2-lambda-min',
               f'{kind} λ_min⁺(h) 幂律：raw 指数 / 质量归一(M_Q)指数 / 归一值序列',
               f'{p_raw:.3f}/{p_gen:.3f}/[' + ','.join(f'{g:.3e}' for g in gens) + ']',
               '归一后无系统衰减（|p_gen|<0.5），raw 如实记账',
               'green' if abs(p_gen) < 0.5 else 'red')

    # (b) 畸变族（平行四边形剪切/纵横比）核维数不涨
    kern_max = 0
    rows = []
    for shear in [0.0, 0.5, 0.9]:
        for aspect in [1.0, 3.0, 7.0]:
            e1 = np.array([1.0 / 4, 0.0])
            e2 = np.array([shear / 4, aspect / 4])
            for kind in ['quad', 'tri']:
                ref = build_reference(kind, 1)
                cells, faces = build_par_mesh(4, e1, e2, kind)
                cells, faces = finalize_mesh(cells, faces, ref)
                sysobj = System(cells, faces, ref)
                keep = free_interior_face_mask(sysobj)
                sub = sysobj.restrict(keep)
                luW = spla.splu(sub.W.tocsc())
                A = sub.dense_A(luW)
                A = 0.5 * (A + A.T)
                w = np.linalg.eigvalsh(A)
                tol = 1e-8 * w[-1]
                kern = int(np.sum(np.abs(w) < tol))
                kern_max = max(kern_max, kern)
                rows.append((shear, aspect, kind, kern))
    record('checks', 'P2-lambda-min',
           f'畸变族（剪切 0/0.5/0.9 × 纵横 1/3/7 × quad/tri）ker A 维数 max/明细',
           f'{kern_max}/[' + '; '.join(f's{sa}a{as_}{k}:{kk}' for sa, as_, k, kk in rows) + ']',
           '全部=1（不涨）', 'green' if kern_max == 1 else 'red')


def _kern_dim(sysobj, keep):
    sub = sysobj.restrict(keep)
    luW = spla.splu(sub.W.tocsc())
    A = sub.dense_A(luW)
    A = 0.5 * (A + A.T)
    w = np.linalg.eigvalsh(A)
    tol = 1e-8 * w[-1]
    return int(np.sum(np.abs(w) < tol))


def p2_mutation():
    """M6（P2 断言可红性）：
       M6a 删 χ=1 守恒行（乘子去掉常数）→ ker(A)=0（≠1）红；
       M6b 人为断连（冻结一条内部面自由度）→ ker(A)=2（涨）红。
       另记：删非恒定行 χ=x 不涨核（内部矩测试已把 u 钉到逐胞常数）——结构性稳健，如实入账。"""
    n, r = 4, 1
    ref = build_reference('quad', r)
    # M6a
    cells, faces = build_quad_mesh(n)
    cells, faces = finalize_mesh(cells, faces, ref)
    sysobj = System(cells, faces, ref, drop_rows=[0])
    kern = _kern_dim(sysobj, free_interior_face_mask(sysobj))
    record('mutation', 'M6a-drop-chi1-row',
           'M6a 删 χ=1 守恒行：ker(A) 维数', f'{kern}', '=1 才绿',
           'red' if kern != 1 else 'green')
    # M6b：冻结一整条内部面线（网格真正断连成两块）
    cells, faces = build_quad_mesh(n)
    cells, faces = finalize_mesh(cells, faces, ref)
    sysobj = System(cells, faces, ref)
    keep = free_interior_face_mask(sysobj)
    cut = [fid for fid in faces if fid[0] == 'v' and fid[1] == n // 2]
    for fid in cut:
        g0 = sysobj.fidx[fid] * (r + 1)
        keep[g0:g0 + r + 1] = False
    kern = _kern_dim(sysobj, keep)
    record('mutation', 'M6b-freeze-interior-line',
           f'M6b 冻结整条内部面线（{len(cut)} 面，断连成两块）：ker(A) 维数（应涨到 2）',
           f'{kern}', '=1 才绿',
           'red' if kern != 1 else 'green')
    # 记录：删 χ=x 不涨核（结构稳健性）
    cells, faces = build_quad_mesh(n)
    cells, faces = finalize_mesh(cells, faces, ref)
    jdrop = ref['Qmons'].index((1, 0))
    sysobj = System(cells, faces, ref, drop_rows=[jdrop])
    kern = _kern_dim(sysobj, free_interior_face_mask(sysobj))
    record('notes', 'M6c-drop-chi-x',
           'M6c 删 χ=x 行（备选变异）：ker(A) 维数', f'{kern}',
           '（实录：非恒定行删去不涨核，内部矩测试钉死逐胞常数）', 'n.a.')


# ============================================================================
# 8. P3-rates：u1=sin(πx)sin(πy)，quad/tri n=8..64，L² 压强
# ============================================================================

def p3_rates():
    out = {}
    uex = lambda x, y: math.sin(math.pi * x) * math.sin(math.pi * y)
    ffun = lambda x, y: 2 * math.pi ** 2 * math.sin(math.pi * x) * math.sin(math.pi * y)
    gfun = lambda x, y: 0.0
    for kind in ['quad', 'tri']:
        for r in [1, 2]:
            nominal = r + 1
            thr = nominal - 0.15
            errs = []
            for n in [8, 16, 32, 64]:
                t0 = time.time()
                ref = build_reference(kind, r)
                cells, faces = build_quad_mesh(n) if kind == 'quad' else build_tri_mesh(n)
                cells, faces = finalize_mesh(cells, faces, ref)
                sysobj = System(cells, faces, ref)
                direct = sysobj.nu <= 12000
                c, u, G, fvec = sysobj.solve(gfun, ffun, direct=direct, rtol=1e-11)
                cons = float(np.max(np.abs(sysobj.B.T @ c - fvec)))
                err2 = 0.0
                for K, cl in enumerate(cells):
                    M = cl['detJ'] * ref['Mq'][np.ix_(sysobj.active, sysobj.active)]
                    i0 = K * sysobj.nq_u
                    lam = u[i0:i0 + sysobj.nq_u]
                    me = moments_uex(cl, ref, uex)[sysobj.active]     # 物理矩
                    n2 = norm_uex_sq(cl, ref, uex)
                    # ||u_ex−u_h||² = ||u_ex||² − 2λ·m + λᵀM_physλ（λ=χ 基系数）
                    err2 += n2 - 2.0 * float(lam @ me) + float(lam @ M @ lam)
                errs.append(math.sqrt(max(err2, 0.0)))
                log(f'  rates {kind} r={r} n={n}: L2={errs[-1]:.6e} cons={cons:.2e} {time.time() - t0:.0f}s')
                flush_csv()
            slopes = [math.log(errs[i] / errs[i + 1], 2) for i in range(len(errs) - 1)]
            last = slopes[-1]
            out[(kind, r)] = (errs, slopes)
            record('checks', 'P3-rates',
                   f'{kind} r={r} L²(压强) err n=8..64',
                   ','.join(f'{e:.4e}' for e in errs), f'末段斜率≥{thr:.2f}（名义阶 {nominal}）',
                   'green' if last >= thr else 'red')
            record('checks', 'P3-rates',
                   f'{kind} r={r} 逐段斜率',
                   ','.join(f'{s:.3f}' for s in slopes), f'末段 {last:.3f} vs {thr:.2f}',
                   'green' if last >= thr else 'red')
            flush_csv()
    return out


def rates_mutation():
    """M1 变异（P₀ 乘子）在 rates 口径下应红：quad r=1 n=8..32 斜率崩"""
    uex = lambda x, y: math.sin(math.pi * x) * math.sin(math.pi * y)
    ffun = lambda x, y: 2 * math.pi ** 2 * math.sin(math.pi * x) * math.sin(math.pi * y)
    gfun = lambda x, y: 0.0
    errs = []
    for n in [8, 16, 32]:
        ref = build_reference('quad', 1)
        cells, faces = build_quad_mesh(n)
        cells, faces = finalize_mesh(cells, faces, ref)
        sysobj = System(cells, faces, ref, multiplier='p0')
        c, u, G, fvec = sysobj.solve(gfun, ffun, direct=True)
        err2 = 0.0
        for K, cl in enumerate(cells):
            M = cl['detJ'] * ref['Mq'][np.ix_(sysobj.active, sysobj.active)]
            i0 = K * sysobj.nq_u
            lam = u[i0:i0 + sysobj.nq_u]
            me = moments_uex(cl, ref, uex)[sysobj.active]
            n2 = norm_uex_sq(cl, ref, uex)
            err2 += n2 - 2.0 * float(lam @ me) + float(lam @ M @ lam)
        errs.append(math.sqrt(max(err2, 0.0)))
    slopes = [math.log(errs[i] / errs[i + 1], 2) for i in range(len(errs) - 1)]
    record('mutation', 'M1-multiplier-P0',
           'M1 P₀ 乘子 rates：L² err n=8..32 / 末段斜率（名义 2，阈 1.85）',
           f'{",".join(f"{e:.3e}" for e in errs)}/{slopes[-1]:.3f}', '末段≥1.85 才绿',
           'green' if slopes[-1] >= 1.85 else 'red')


# ============================================================================
# 9. P4：参数清单为空 + 几何定标 + 求积无关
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

    # 求积无关（无隐藏求积旋钮）：阶数 bump 后解不变
    ref = build_reference('quad', 1)
    cells, faces = build_quad_mesh(2)
    cells, faces = finalize_mesh(cells, faces, ref)
    sysobj = System(cells, faces, ref)
    uex = lambda x, y: 1.0 + x - 2 * y + x * x * y
    ffun = lambda x, y: -2.0 * x
    c1, u1, _, _ = sysobj.solve(uex, ffun, nq=7)
    c2, u2, _, _ = sysobj.solve(uex, ffun, nq=11)
    dq = max(float(np.max(np.abs(c1 - c2))), float(np.max(np.abs(u1 - u2))))
    record('checks', 'P4-params', '求积阶无关性 max|Δ解|（nq=7 vs 11）',
           f'{dq:.3e}', '<1e-12', 'green' if dq < 1e-12 else 'red')

    n_params = len(PARAM_REGISTRY)
    record('checks', 'P4-params', '自由参数清单',
           f'{n_params} 个' + ('' if n_params == 0 else f'：{sorted(PARAM_REGISTRY)}'),
           '0（仅几何+Λ+求积阶）', 'green' if n_params == 0 else 'red')


def p4_mutation():
    """M7：隐藏参数 (1+β)W，β=1e-3 → 参数清单非空 + 复现红"""
    ref = build_reference('quad', 1)
    cells, faces = build_quad_mesh(2)
    cells, faces = finalize_mesh(cells, faces, ref)
    sysobj = System(cells, faces, ref, beta=1e-3)
    uex = lambda x, y: 1.0 + 2 * x - 3 * y + x * x + x * y + y * y
    ffun = lambda x, y: -4.0
    G, fvec = sysobj.build_rhs(uex, ffun)
    c_star, m_ex = manufactured_dofs(sysobj, uex, qex_poly)
    r1, r2 = pair_residual(sysobj, c_star, m_ex, G, fvec)
    record('mutation', 'M7-hidden-beta',
           'M7 隐藏参数 β=1e-3：复现残差 / 参数清单',
           f'{max(r1, r2):.3e}/{len(PARAM_REGISTRY)} 个', '<1e-9 且 0 个才绿',
           'red' if (max(r1, r2) >= 1e-9 or len(PARAM_REGISTRY) != 0) else 'green')
    PARAM_REGISTRY.clear()   # 变异后清理，P4 审计须在干净注册表上进行


def qex_poly(x, y):
    return np.array([-(2 * x + y), -(x + 2 * y)])


# ============================================================================
# 10. 其余变异（M2–M5）
# ============================================================================

def mutations_p1():
    # M2：W 非对称扰动 → ‖A−Aᵀ‖>0
    ref = build_reference('quad', 1)
    cells, faces = build_quad_mesh(2)
    cells, faces = finalize_mesh(cells, faces, ref)
    sysobj = System(cells, faces, ref)
    Wf = sysobj.W.toarray()
    Wf[0, 1] += 1e-3
    Bm = sysobj.B.toarray()
    A = Bm.T @ np.linalg.solve(Wf, Bm)
    asym = float(np.max(np.abs(A - A.T)))
    record('mutation', 'M2-W-asym-perturb', 'M2 W 非对称扰动 1e-3：‖A−Aᵀ‖∞',
           f'{asym:.3e}', '=0 才绿', 'red' if asym > 0 else 'green')

    # M3：约束丢一个面（B 少一列）→ 守恒红
    r = 1
    ref = build_reference('quad', r)
    cells, faces = build_quad_mesh(3)
    cells, faces = finalize_mesh(cells, faces, ref)
    sysobj = System(cells, faces, ref)
    ffun = lambda x, y: 1.0
    gfun = lambda x, y: 0.0
    G, fvec = sysobj.build_rhs(gfun, ffun)
    Bm = sysobj.B.toarray().copy()
    fid0 = cells[0]['faces'][0][0]
    g0 = sysobj.fidx[fid0] * (r + 1)
    Bm[g0:g0 + r + 1, :] = 0.0
    S = np.block([[sysobj.W.toarray(), -Bm], [Bm.T, np.zeros((sysobj.nu, sysobj.nu))]])
    sol = np.linalg.solve(S, np.concatenate([-G, fvec]))
    c = sol[:sysobj.ndof]
    res_full = sysobj.B.T @ c - fvec
    record('mutation', 'M3-drop-face-in-B', 'M3 约束丢一面后 max|Σ±q−(f,χ)|（真 B 计）',
           f'{float(np.max(np.abs(res_full))):.3e}', '<1e-12 才绿',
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
    record('mutation', 'M4-per-cell-face-dofs', 'M4 两套面 DOF：max|F̂_K+F̂_L|（随机驱动）',
           f'{anti:.3e}', '<1e-12 才绿', 'red' if anti > 1e-12 else 'green')

    # M5：W 删一个基函数（伪逆少一项）→ 矩残差 + 复现红
    r = 1
    ref = build_reference('quad', r)
    J = np.array([[1.0, 0.2], [0.0, 1.0]])
    Wc, detJ = local_W(ref, J, np.eye(2))
    Wm = Wc.copy()
    Wm[-4, :] = 0
    Wm[:, -4] = 0
    diff = float(np.max(np.abs(Wm - Wc)))
    record('mutation', 'M5-drop-basis-fn', 'M5 删一基函数：矩残差 max|W_mut−W_exact|',
           f'{diff:.3e}', '<1e-12 才绿', 'red' if diff > 1e-12 else 'green')
    cells, faces = build_quad_mesh(2)
    cells, faces = finalize_mesh(cells, faces, ref)
    sysobj = System(cells, faces, ref, drop_basis=ref['m'] - 4)
    uex = lambda x, y: x
    qex = lambda x, y: np.array([-1.0, 0.0])
    ffun = lambda x, y: 0.0
    G, fvec = sysobj.build_rhs(uex, ffun)
    c_star, m_ex = manufactured_dofs(sysobj, uex, qex)
    r1, r2 = pair_residual(sysobj, c_star, m_ex, G, fvec)
    record('mutation', 'M5-drop-basis-fn', 'M5 删一基函数后 复现残差 max|式1|,|式2|（u_ex=x）',
           f'{max(r1, r2):.3e}', '<1e-9 才绿', 'red' if max(r1, r2) >= 1e-9 else 'green')


# ============================================================================
# 11. main
# ============================================================================

ASSERT_PHASES = {
    'P1-face-locality': ['mut-p1', 'p1'],
    'P2-lambda-min': ['mut-p2', 'p2'],
    'P3-reproduction': ['mut-repro', 'repro'],
    'P3-rates': ['rates'],
    'P4-params': ['mut-p4', 'p4'],
}


def run_phase(phase):
    if phase == 'mut-p1':
        mutations_p1()
    elif phase == 'mut-p2':
        p2_mutation()
    elif phase == 'mut-repro':
        death_regression()
        mutations_p1()   # M5 也在内
    elif phase == 'mut-p4':
        p4_mutation()
    elif phase == 'p1':
        p1_checks()
    elif phase == 'p2':
        p2_checks()
    elif phase == 'repro':
        p3_reproduction()
    elif phase == 'rates':
        p3_rates()
        rates_mutation()
    elif phase == 'p4':
        p4_checks()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--phase', default='all',
                    choices=['all', 'mut', 'checks', 'rates', 'mut-p1', 'mut-p2', 'mut-repro',
                             'mut-p4', 'p1', 'p2', 'repro', 'p4'])
    ap.add_argument('--assert', dest='assert_check', default=None, choices=list(ASSERT_PHASES))
    args = ap.parse_args()
    t0 = time.time()
    if args.assert_check:
        phases = ASSERT_PHASES[args.assert_check]
    elif args.phase == 'all':
        phases = ['mut-p1', 'mut-p2', 'mut-repro', 'mut-p4', 'p1', 'p2', 'repro', 'rates', 'p4']
    elif args.phase == 'mut':
        phases = ['mut-p1', 'mut-p2', 'mut-repro', 'mut-p4']
    elif args.phase == 'checks':
        phases = ['p1', 'p2', 'repro', 'p4']
    else:
        phases = [args.phase]
    for ph in phases:
        log(f'=== 阶段 {ph} ===')
        run_phase(ph)
        flush_csv()
    log(f'总耗时 {time.time() - t0:.1f}s')
    flush_csv()
    if args.assert_check:
        bad = [row for row in RESULTS if row[1] == args.assert_check and row[5] == 'red'
               and row[0] != 'mutation']
        muts = [row for row in RESULTS if row[0] == 'mutation' and row[5] == 'green']
        if muts:
            log(f'[assert] 警告：变异行未见红：{muts}')
        if bad:
            log(f'[assert] {args.assert_check} RED')
            sys.exit(1)
        log(f'[assert] {args.assert_check} GREEN')
        sys.exit(0)


if __name__ == '__main__':
    main()
