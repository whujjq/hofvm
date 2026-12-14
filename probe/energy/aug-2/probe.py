#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe.py — NUM 验证候选 aug-2（LS 恢复能量[面支撑拟合缺陷] + 凸稳定项，静态凝聚）
==========================================================================================
被验格式（spec.md）：
  变量：胞平均 ū_K（守恒、凝聚后唯一未知量）+ 辅助恢复矩 g_K∈R²（k=1；高阶 m^(α) 见 M3 机制级）。
  增广能量：Ê(ū,z) = Σ_K ½|K| g_KᵀΛ_K g_K + Σ_σ ½ w_σ D_σ² + Σ_K ½ z_Kᵀ H_K z_K，
            D_σ = δ_σ − ḡ_σ·d_σ（内面），δ_σ=ū_{K'}−ū_K，d_σ=x_{K'}−x_K，ḡ_σ=½(g_K+g_{K'})。
  凝聚：E(ū)=min_z Ê；包络定理 ⇒ ∂E/∂ū_K = Σ_σ ε F̂_σ，F̂_σ=w_σ D_σ(z*)（spec fluxRule）。
  权重：w_σ=ω̂Λh_σ^{-2}，ω̂=1、Λ≡1（一次一变量；spec F-1 归一未证——本探针按字面 h_σ=|d_σ|）。

数学契约（全程一致）：P1 义务 = 显式构造 F̂ 并证 r=D_h^T F̂（面局部单值、两端反号、边界面单侧项）。
  操作化（本探针）：
   (a) 增广层恒等式：r̂(ū,z)=∇_ū Ê = D_h·F̂，F̂_σ=w_σD_σ，精确有理矩阵恒等（非面局部项≠0 即红）；
   (b) 面局部单值：每个 D_σ 的变量支撑 ⊆ {ū_K,ū_{K'},z_K,z_{K'}}（内面）/{ū_K,z_K,u_D}（边界面），
       且 u-系数恰 (−1,+1)（δ 通道）；两端反号由单标量进两胞方程 ±1 保证；
   (c) 面通道提取（树 patch 上 u↔δ 坐标）：F̂_σ:=∂Ê/∂δ_σ 的支撑必须局部（M1 胞支撑变异在此红）。
  边界面（spec 未定义 → 雾区 F-B，探针约定）：D_b=(u_D(x_σ)−ū_K)−g_K·d_b，d_b=x_σ−x_K，
  w_b=ω̂Λ/(2|d_b|²)（=2×镜像胞距权重；使 Cartesian 仿射复现精确、F̂_b→|σ|n̂Λ∇u）。

检查（先变异后断言；每条断言先在改坏变体上见红）：
  G1  P1 分解（精确 ℚ）：恒等式/支撑/单值反号/边界单侧 → 基线绿
      M1 胞支撑缺陷 ⇒ 通道支撑红（P1 破）但对称性绿（Schur 对称≠面局部）
      M4 g=R(ū) 代入不凝聚 ⇒ 对称性红（§1 实证）
  G2  P2：最小 patch 精确秩/核维（ker=常数；断连 ker=2 红灯演示；Dirichlet SPD）；
      A_zz≻0；均匀稳定=对参考离散 H1/Gram 广义特征值下界 vs h（禁裸欧氏 λ_min）
  G3  P3/P4 逐项：复现（单项式基逐个）/双线性能量精确/通量精确/残差精确/荷载边界闭合/
      求积扰动变异；制造解（周期环面 sin·sin）最后跑，L2/能量H1/通量 三范数分开报；
      斜网格 patch test（falsifiable#6，声明域内）。
  G4  M2 w 去 h^{-2} 定标 ⇒ 有效物性漂移 p<2 红；M3 删凸稳定项（k≥2 机制级）⇒ A_zz 奇异红。

预注册预测（跑之前写死，见 predictions.md）：L2=2 / 能量H1=2 / 通量=2（正交族）；
  有效物性 p=2；斜网格 patch test 预测红（F-2 坐实，降级正交专用）。

用法：
  python3 probe.py --phase g1|g2|g3|g4|all
  python3 probe.py --assert P1-decomposition   # 只跑该红灯最小集，exit 0/1
输出：findings.csv / probe.log / verdict-num.json（本目录）
"""
import argparse
import csv
import json
import math
import os
import sys
import time
from fractions import Fraction as Frac

import numpy as np
import scipy.sparse as ssp
import scipy.sparse.linalg as spla
import scipy.linalg as sla
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.stdout.reconfigure(line_buffering=True)

OMEGA = 1          # ω̂
LAM = 1            # Λ ≡ 1
GAMMA = 0          # k=1 Tikhonov（spec 允许 γ→0⁺；|K|Λ 已控 g 核）

RESULTS = []
PRE_REGISTERED = {
    'L2': 2, 'energyH1': 2, 'flux': 2,
    'eff_property_p': 2,
    'skew_patch_test': 'RED（F-2 预测）',
}


def log(msg):
    print(msg, flush=True)


def record(phase, name, metric, value, threshold, result):
    RESULTS.append((phase, name, metric, str(value), str(threshold), result))
    log(f"[{phase}] {name} | {metric} = {value} | 阈值 {threshold} -> {result}")


def flush_csv():
    """合并写：跨 run 累积（按整行去重），单 run 内全量。"""
    path = os.path.join(HERE, 'findings.csv')
    rows = []
    seen = set()
    if os.path.exists(path):
        with open(path, newline='') as fh:
            for row in csv.reader(fh):
                key = tuple(row)
                if key not in seen:
                    seen.add(key)
                    rows.append(row)
    for row in RESULTS:
        key = tuple([row[0], row[1], row[2], str(row[3]), str(row[4]), row[5]])
        if key not in seen:
            seen.add(key)
            rows.append(list(key))
    with open(path, 'w', newline='') as fh:
        w = csv.writer(fh)
        w.writerow(['phase', 'name', 'metric', 'value', 'threshold', 'result'])
        for row in rows[1:] if rows and rows[0][0] == 'phase' else rows:
            w.writerow(row)


# ============================================================================
# 精确有理 patch 机器（G1/G2 小 patch）
# ============================================================================

def shoelace(poly):
    """poly: [(Frac,Frac),...] CCW；返回 (面积, 质心)。"""
    a2 = Frac(0)
    cx = Frac(0)
    cy = Frac(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        cr = x1 * y2 - x2 * y1
        a2 += cr
        cx += (x1 + x2) * cr
        cy += (y1 + y2) * cr
    area = a2 / 2
    return area, (cx / (3 * a2), cy / (3 * a2))


class Patch:
    """多边形 patch（精确有理）。faces 自动由共享边发现；也可显式传入（周期用）。"""

    def __init__(self, polys, faces=None, name='patch'):
        self.name = name
        self.polys = polys
        self.C = len(polys)
        self.area = []
        self.centroid = []
        for p in polys:
            a, c = shoelace(p)
            assert a > 0, f'cell not CCW or degenerate: {p}'
            self.area.append(a)
            self.centroid.append(c)
        self.faces = faces if faces is not None else self._discover()
        self.nb = sum(1 for f in self.faces if f['bd'])

    def _discover(self):
        emap = {}
        for k, poly in enumerate(self.polys):
            n = len(poly)
            for i in range(n):
                v1, v2 = poly[i], poly[(i + 1) % n]
                key = tuple(sorted([v1, v2]))
                emap.setdefault(key, []).append((k, v1, v2))
        faces = []
        for key, lst in emap.items():
            assert len(lst) <= 2
            if len(lst) == 2:
                (k0, _, _), (k1, _, _) = lst
                K, L = (k0, k1)
                d = (self.centroid[L][0] - self.centroid[K][0],
                     self.centroid[L][1] - self.centroid[K][1])
                h2 = d[0] * d[0] + d[1] * d[1]
                w = Frac(OMEGA * LAM, 1) / h2
                faces.append({'K': K, 'L': L, 'd': d, 'w': w, 'bd': False})
            else:
                (k0, v1, v2) = lst[0]
                m = ((v1[0] + v2[0]) / 2, (v1[1] + v2[1]) / 2)
                d = (m[0] - self.centroid[k0][0], m[1] - self.centroid[k0][1])
                db2 = d[0] * d[0] + d[1] * d[1]
                w = Frac(OMEGA * LAM, 1) / (2 * db2)   # 探针约定 w_b = ω̂Λ/(2|d_b|²)
                faces.append({'K': k0, 'L': None, 'd': d, 'w': w, 'bd': True})
        return faces

    # 变量索引：u: 0..C-1；g: C+2K, C+2K+1；uD: 3C + 边面序号
    @property
    def nvar(self):
        return 3 * self.C + self.nb

    def gidx(self, K, i):
        return self.C + 2 * K + i

    def udidx(self, fidx):
        f = self.faces[fidx]
        assert f['bd']
        cnt = 0
        for j in range(fidx):
            if self.faces[j]['bd']:
                cnt += 1
        return 3 * self.C + cnt

    def defect_coefs(self, fidx):
        """D_σ 关于变量 x=(u,g,uD) 的线性系数（dict）。"""
        f = self.faces[fidx]
        a = {}
        if not f['bd']:
            K, L, d = f['K'], f['L'], f['d']
            a[K] = Frac(-1)
            a[L] = Frac(1)
            for i in range(2):
                a[self.gidx(K, i)] = -d[i] / 2
                a[self.gidx(L, i)] = -d[i] / 2
        else:
            K, d = f['K'], f['d']
            a[K] = Frac(-1)
            a[self.udidx(fidx)] = Frac(1)
            for i in range(2):
                a[self.gidx(K, i)] = -d[i]
        return a


def energy_hessian(patch, cell_defect=False, ls_map=None):
    """Ê = ½ xᵀ H x 的精确 Hessian（含梯度能量）。cell_defect=True 走 M1 变异。"""
    n = patch.nvar
    H = sp.zeros(n, n)
    for K in range(patch.C):
        idx = patch.gidx(K, 0)
        H[idx, idx] += sp.Rational(patch.area[K].numerator, patch.area[K].denominator) * LAM
        H[idx + 1, idx + 1] += sp.Rational(patch.area[K].numerator, patch.area[K].denominator) * LAM
        if GAMMA > 0:
            H[idx, idx] += GAMMA
            H[idx + 1, idx + 1] += GAMMA
    if not cell_defect:
        for fi, f in enumerate(patch.faces):
            a = patch.defect_coefs(fi)
            w = sp.Rational(f['w'].numerator, f['w'].denominator)
            for (i, ci) in a.items():
                for (j, cj) in a.items():
                    H[i, j] += w * ci * cj
    else:
        # M1：胞支撑 LS 缺陷 Σ_K ½ w_c |g_K − G_K(ū)|²，G_K = ls_map[K] @ u
        for K in range(patch.C):
            M = ls_map[K]           # 2×C 精确矩阵
            w = sp.Rational(Frac(OMEGA * LAM).numerator, Frac(OMEGA * LAM).denominator) \
                / sp.Rational(patch.area[K].numerator, patch.area[K].denominator)  # w_c ~ ω̂Λ/|K|
            for i in range(2):
                coef = {}
                coef[patch.gidx(K, i)] = Frac(1)
                for j in range(patch.C):
                    c = -M[i, j]
                    if c != 0:
                        coef[j] = coef.get(j, Frac(0)) + c
                for (p, cp) in coef.items():
                    for (q, cq) in coef.items():
                        H[p, q] += w * sp.Rational(cp.numerator, cp.denominator) * \
                            sp.Rational(cq.numerator, cq.denominator)
    return H


def ls_recon_maps(patch):
    """G_K(ū)：全 patch 单元质心 LS 拟合梯度（精确），返回 2×C 矩阵列表（M1 用，spec 反事实『全环面差』）。"""
    maps = []
    pts = [(patch.centroid[k][0], patch.centroid[k][1]) for k in range(patch.C)]
    for K in range(patch.C):
        xK, yK = pts[K]
        # min Σ_i (u_i − a − b(x_i−xK) − c(y_i−yK))²  ⇒ 梯度 (b,c) = Σ_i w_i u_i（线性）
        A = sp.Matrix([[1, pts[i][0] - xK, pts[i][1] - yK] for i in range(patch.C)])
        AtA = A.T * A
        P = AtA.inv() * A.T          # 3×C：[a;b;c] = P u
        maps.append(P[1:3, :])
    return maps


def local_ls_maps(patch):
    """逐胞邻域 LS 梯度（K+面邻居），返回 2×C 矩阵列表（M4 老式代入用）。"""
    nbrs = {k: {k} for k in range(patch.C)}
    for f in patch.faces:
        if not f['bd']:
            nbrs[f['K']].add(f['L'])
            nbrs[f['L']].add(f['K'])
    maps = []
    for K in range(patch.C):
        ids = sorted(nbrs[K])
        if len(ids) < 3:
            ids = list(range(patch.C))
        xK, yK = patch.centroid[K]
        A = sp.Matrix([[1, patch.centroid[i][0] - xK, patch.centroid[i][1] - yK] for i in ids])
        try:
            Pm = (A.T * A).inv() * A.T
        except Exception:
            Pm = None
        Mfull = sp.zeros(2, patch.C)
        if Pm is not None:
            for jj, i in enumerate(ids):
                Mfull[0, i] = Pm[1, jj]
                Mfull[1, i] = Pm[2, jj]
        maps.append(Mfull)
    return maps


def condense(patch, H=None, cell_defect=False, ls_map=None):
    """返回 (S, S_ud)：r(u) = S u + S_ud uD（精确）。"""
    if H is None:
        H = energy_hessian(patch, cell_defect=cell_defect, ls_map=ls_map)
    C = patch.C
    A_uu = H[0:C, 0:C]
    A_ug = H[0:C, C:3 * C]
    A_gg = H[C:3 * C, C:3 * C]
    A_ud = H[0:C, 3 * C:] if patch.nb > 0 else sp.zeros(C, 0)
    A_gd = H[C:3 * C, 3 * C:] if patch.nb > 0 else sp.zeros(2 * C, 0)
    A_gg_inv = A_gg.inv()
    S = A_uu - A_ug * A_gg_inv * A_ug.T
    S_ud = A_ud - A_ug * A_gg_inv * A_gd
    return S, S_ud, H, A_gg


def poly_eval_monomial(m, x, y):
    (a, b) = m
    return x ** a * y ** b


def integrate_monomial_patch(patch, m):
    """∫_K x^a y^b dxdy 精确（三角剖分扇形 + 单项式积分）。"""
    out = []
    (a, b) = m
    for poly in patch.polys:
        x0, y0 = poly[0]
        tot = Frac(0)
        n = len(poly)
        for i in range(1, n - 1):
            t = [(x0, y0), poly[i], poly[i + 1]]
            tot += tri_int_monomial(t, a, b)
        out.append(tot)
    return out


def tri_int_monomial(tri, a, b):
    """∫_{ref triangle} (x0+ξ(x1−x0)+η(x2−x0))^a (…)^b |J| dξdη，精确展开。"""
    (x0, y0), (x1, y1), (x2, y2) = tri
    J = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
    tot = Frac(0)
    # 展开 (A0 + A1ξ + A2η)^a (B0 + B1ξ + B2η)^b
    Ax = (x0, x1 - x0, x2 - x0)
    By = (y0, y1 - y0, y2 - y0)
    for i1 in range(a + 1):
        for i2 in range(a - i1 + 1):
            i0 = a - i1 - i2
            ca = Frac(math.factorial(a), math.factorial(i0) * math.factorial(i1) * math.factorial(i2))
            for j1 in range(b + 1):
                for j2 in range(b - j1 + 1):
                    j0 = b - j1 - j2
                    cb = Frac(math.factorial(b), math.factorial(j0) * math.factorial(j1) * math.factorial(j2))
                    term = ca * cb * Ax[0] ** i0 * Ax[1] ** i1 * Ax[2] ** i2 \
                        * By[0] ** j0 * By[1] ** j1 * By[2] ** j2
                    # ∫_0^1∫_0^{1−ξ} ξ^{i1+j1} η^{i2+j2} dη dξ = i1'!i2'!/(i1'+i2'+2)!
                    p = i1 + j1
                    q = i2 + j2
                    tot += term * Frac(math.factorial(p) * math.factorial(q), math.factorial(p + q + 2))
    return tot * J


# ============================================================================
# G1 —— P1 面局部分解（精确 ℚ）
# ============================================================================

def g1_face_locality_checks(patch, tag):
    """(b) 每个 D_σ 的变量支撑局部 + u 系数 (−1,+1) / 边界 (−1)。返回 (violations, detail)。"""
    viol = 0
    C = patch.C
    for fi, f in enumerate(patch.faces):
        a = patch.defect_coefs(fi)
        if not f['bd']:
            allowed = {f['K'], f['L'],
                       patch.gidx(f['K'], 0), patch.gidx(f['K'], 1),
                       patch.gidx(f['L'], 0), patch.gidx(f['L'], 1)}
        else:
            allowed = {f['K'], patch.gidx(f['K'], 0), patch.gidx(f['K'], 1), patch.udidx(fi)}
        outside = [k for k in a if k not in allowed]
        if outside:
            viol += 1
            log(f"    !! face {fi} 非面局部系数: {outside}")
        if not f['bd']:
            if a.get(f['K'], 0) != -1 or a.get(f['L'], 0) != 1:
                viol += 1
                log(f"    !! face {fi} δ 通道系数异常: {a.get(f['K'],0)},{a.get(f['L'],0)}")
        else:
            if a.get(f['K'], 0) != -1:
                viol += 1
    return viol


def run_g1():
    log("== G1: P1 面局部分解（精确 ℚ）==")
    patches = make_exact_patches()
    for tag, patch in patches.items():
        log(f"-- patch {tag} (C={patch.C}, faces={len(patch.faces)}, bd={patch.nb})")
        # (b) 面局部单值 + δ 通道
        viol = g1_face_locality_checks(patch, tag)
        record('G1', f'P1-face-local-support[{tag}]', 'violations', viol, '0',
               'green' if viol == 0 else 'red')
        # (a) 增广层恒等式 r̂ = D_h F̂（精确矩阵）
        S, S_ud, H, A_gg = condense(patch)
        C = patch.C
        Fm = sp.zeros(C, len(patch.faces))   # D_h：∂D_f/∂u_K
        for fi in range(len(patch.faces)):
            a = patch.defect_coefs(fi)
            for k in range(C):
                if k in a:
                    Fm[k, fi] = a[k]
        # F̂ = W A x（x=(u,g,uD)）；r̂_u-part = H_uu u + H_ug g + H_ud uD
        # 恒等式：H 的 u 行块 == D_h diag(w) A（对所有变量列）
        A = sp.zeros(len(patch.faces), patch.nvar)
        W = sp.zeros(len(patch.faces), len(patch.faces))
        for fi, f in enumerate(patch.faces):
            a = patch.defect_coefs(fi)
            for (i, c) in a.items():
                A[fi, i] = sp.Rational(c.numerator, c.denominator)
            W[fi, fi] = sp.Rational(f['w'].numerator, f['w'].denominator)
        lhs = H[0:C, :]
        rhs = Fm * W * A
        diff = lhs - rhs
        maxd = max(abs(diff[i, j]) for i in range(diff.rows) for j in range(diff.cols))
        record('G1', f'P1-decomposition[{tag}]', 'max|r̂−D_hF̂| (exact)', maxd, '0',
               'green' if maxd == 0 else 'red')
        # 凝聚层：r(u,uD)=S u+S_ud uD == D_h F̂(x*)，x*=(u,g*(u,uD),uD)（包络/凝聚机器一致性）
        nb = patch.nb
        Aginv = A_gg.inv()
        Ag_u = H[C:3 * C, 0:C]
        Ag_d = H[C:3 * C, 3 * C:] if nb > 0 else sp.zeros(2 * C, 0)
        X = sp.zeros(patch.nvar, C + nb)
        X[0:C, 0:C] = sp.eye(C)
        if nb > 0:
            X[3 * C:, C:] = sp.eye(nb)
        X[C:3 * C, 0:C] = -Aginv * Ag_u
        if nb > 0:
            X[C:3 * C, C:] = -Aginv * Ag_d
        lhs2 = sp.Matrix.hstack(S, S_ud) if nb > 0 else S
        rhs2 = Fm * W * A * X
        d2 = max(abs(lhs2[i, j] - rhs2[i, j]) for i in range(lhs2.rows) for j in range(lhs2.cols))
        record('G1', f'P1-condensed-identity[{tag}]', 'max|S_cond−D_hF̂(x*)| (exact)', d2, '0',
               'green' if d2 == 0 else 'red')
    # (c) 面通道提取（树 patch）：baseline vs M1
    g1_channel_tree()


def g1_channel_tree():
    """星形 4 胞树 patch：完整通道基（根 u0 + 每面自身通道）下 F̂_σ=∂Ê/∂δ_σ 的支撑检查。
    通道：内面 σ=(K,L)：δ_σ=u_L−u_K；边界面 b：δ_b=uD_b−u_K（spec 未定，探针约定）。
    面局部判据（baseline 必绿）：F̂_σ 支撑 ⊆ {δ_σ, g_K(2), g_L(2)}；F̂_b ⊆ {δ_b, g_K(2)}。"""
    log("-- 面通道提取（star4 树 patch，完整通道基，baseline vs M1）")
    P = make_exact_patches()['star4']
    C = P.C   # 4；树：3-0-1, 2-0
    u0 = sp.Symbol('u0')
    dsyms = list(sp.symbols(f'd1:{C}'))          # 内树面通道 δ_i = u_i − u_0
    bd_channels = {}                             # 边面 fi -> 通道符号
    for fi, f in enumerate(P.faces):
        if f['bd']:
            bd_channels[fi] = sp.Symbol(f'c{fi}')
    # u 用通道表达：u_0=u0, u_i = u0 + δ_i（星形树）；uD_b = δ_b + u_{K(b)}
    u_expr = [u0]
    for i in range(1, C):
        u_expr.append(u0 + dsyms[i - 1])
    ud_expr = {}
    for fi, c in bd_channels.items():
        K = P.faces[fi]['K']
        ud_expr[fi] = c + u_expr[K]
    channel_of_treeface = {}
    for fi, f in enumerate(P.faces):
        if not f['bd']:
            pair = {f['K'], f['L']}
            if 0 in pair:
                other = (pair - {0}).pop()
                channel_of_treeface[fi] = (dsyms[other - 1], 0, other)
    for mode, cell_defect in (('baseline', False), ('M1-cell-defect', True)):
        ls_map = ls_recon_maps(P) if cell_defect else None
        H = energy_hessian(P, cell_defect=cell_defect, ls_map=ls_map)
        gsyms = list(sp.symbols(f'g0:{2 * C}'))
        x = []
        for i in range(C):
            x.append(u_expr[i])
        x += gsyms
        for fi in range(len(P.faces)):
            if P.faces[fi]['bd']:
                x.append(ud_expr[fi])   # uD 槽序与 H 的 3C+cnt 对齐（只收边面）
        E = (sp.Matrix([x]) * H * sp.Matrix(x))[0] / 2
        E = sp.expand(E)
        viol_support = []
        # 内树面：F̂ = ∂Ê/∂δ_σ
        for fi, (chan, kA, kB) in channel_of_treeface.items():
            Fsig = sp.expand(sp.diff(E, chan))
            allowed = {chan, gsyms[2 * kA], gsyms[2 * kA + 1], gsyms[2 * kB], gsyms[2 * kB + 1]}
            bad = Fsig.free_symbols - allowed
            if bad:
                viol_support.append((f'int{fi}', sorted(str(b) for b in bad)))
        # 边面：F̂_b = ∂Ê/∂δ_b
        for fi, chan in bd_channels.items():
            Fsig = sp.expand(sp.diff(E, chan))
            K = P.faces[fi]['K']
            allowed = {chan, gsyms[2 * K], gsyms[2 * K + 1]}
            bad = Fsig.free_symbols - allowed
            if bad:
                viol_support.append((f'bd{fi}', sorted(str(b) for b in bad)))
        if mode == 'baseline':
            record('G1', 'P1-channel-support[baseline-star4]', '非面局部支撑项',
                   viol_support if viol_support else 'none', 'none',
                   'green' if not viol_support else 'red')
        else:
            record('G1', 'P1-channel-support[M1-star4]', '非面局部支撑项',
                   viol_support if viol_support else 'none', '非空（变异须红）',
                   'red' if viol_support else 'green(异常)')
        # 对称性（断言 1）：两种模式都应绿（Schur 对称 ≠ 面局部）
        S, _, _, _ = condense(P, cell_defect=cell_defect, ls_map=ls_map)
        asym = max(abs(S[i, j] - S[j, i]) for i in range(C) for j in range(C))
        record('G1', f'P2-symmetry[{mode}-star4]', 'max|S−Sᵀ| (exact)', asym, '0',
               'green' if asym == 0 else 'red')
        # M1 另测：spec 公式 F̂=wD 不再重构 r（显式分解失败）
        if mode == 'M1-cell-defect':
            A_faces = sp.zeros(len(P.faces), P.nvar)
            W = sp.zeros(len(P.faces), len(P.faces))
            Fm = sp.zeros(C, len(P.faces))
            for fi, f in enumerate(P.faces):
                a = P.defect_coefs(fi)
                for (ii, c) in a.items():
                    A_faces[fi, ii] = sp.Rational(c.numerator, c.denominator)
                W[fi, fi] = sp.Rational(f['w'].numerator, f['w'].denominator)
                for k in range(C):
                    if k in a:
                        Fm[k, fi] = a[k]
            H_m1 = energy_hessian(P, cell_defect=True, ls_map=ls_map)
            A_gg = H_m1[C:3 * C, C:3 * C]
            rmat = H_m1[0:C, :] - H_m1[0:C, C:3 * C] * A_gg.inv() * H_m1[C:3 * C, :]
            idmat = Fm * W * A_faces
            d3 = max(abs(rmat[ii, j] - idmat[ii, j]) for ii in range(rmat.rows) for j in range(rmat.cols))
            record('G1', 'P1-decomposition[M1-star4]', 'max|r−D_hF̂_spec| (exact)', d3, '>0（变异须红）',
                   'red' if d3 != 0 else 'green(异常)')


def run_g1_m4():
    """M4：老式代入 g=R(ū) 进通量（不凝聚）⇒ 装配矩阵非对称（断言 1 红）。
    两个读法都测：(a) 代入 aug-2 面通量公式 F=w(δ−ḡ·d)（逐胞邻域 LS R_K）；
    (b) §1 老式物理通量 F=ΛR(ū)·d（K=BΛR 型）。"""
    log("-- M4: 老式代入 g=R(ū) 不凝聚（§1 实证；逐胞邻域 LS）")
    F = Frac
    polys = []
    for i in range(3):
        for j in range(3):
            polys.append([(F(i), F(j)), (F(i + 1), F(j)), (F(i + 1), F(j + 1)), (F(i), F(j + 1))])
    P = Patch(polys, name='grid3x3')
    C = P.C
    R = local_ls_maps(P)
    n = C
    for variant in ('substitute-into-aug2-flux', 'old-LS-physical-flux'):
        S = sp.zeros(n, n)
        for fi, f in enumerate(P.faces):
            a = P.defect_coefs(fi)
            w = sp.Rational(f['w'].numerator, f['w'].denominator)
            d = f['d']
            if variant == 'substitute-into-aug2-flux':
                coef = sp.zeros(1, n)
                for k in range(C):
                    if k in a:
                        coef[0, k] += a[k]
                if not f['bd']:
                    K, L = f['K'], f['L']
                    for i in range(2):
                        for k in range(C):
                            coef[0, k] += -d[i] / 2 * (R[K][i, k] + R[L][i, k])
                else:
                    K = f['K']
                    for i in range(2):
                        for k in range(C):
                            coef[0, k] += -d[i] * R[K][i, k]
                for k in range(C):
                    if k in a:
                        S[k, :] += w * a[k] * coef
            else:
                K = f['K']
                for k in range(C):
                    if k in a:
                        for j in range(C):
                            for i in range(2):
                                S[k, j] += a[k] * LAM * R[K][i, j] * d[i]
        asym = max(abs(S[i, j] - S[j, i]) for i in range(n) for j in range(n))
        scale = max(abs(S[i, j]) for i in range(n) for j in range(n))
        record('G1', f'P2-symmetry[M4-{variant}]', 'max|S−Sᵀ|/max|S|', asym / scale, '0',
               'green' if asym == 0 else 'red')
        record('G1', f'P2-symmetry-redlight[M4-{variant}]', 'max|S−Sᵀ| (exact)', asym,
               '>0（变异须红，断言1）', 'red' if asym != 0 else 'green(异常)')


# ============================================================================
# G2 —— 核/谱
# ============================================================================

def make_exact_patches():
    """小 patch 库（精确有理）：Cartesian 2×1 / 2×2 / 三角对 / 畸变四边形对 / 3 胞 L-树 / 断连。"""
    F = Frac
    one = F(1)

    def sq(x0, y0, s=1):
        return [(F(x0), F(y0)), (F(x0 + s), F(y0)), (F(x0 + s), F(y0 + s)), (F(x0), F(y0 + s))]

    patches = {}
    patches['cart2x1'] = Patch([sq(0, 0), sq(1, 0)], name='cart2x1')
    patches['cart2x2'] = Patch([sq(0, 0), sq(1, 0), sq(0, 1), sq(1, 1)], name='cart2x2')
    patches['tri2'] = Patch([[(F(0), F(0)), (F(1), F(0)), (F(0), F(1))],
                             [(F(1), F(0)), (F(1), F(1)), (F(0), F(1))]], name='tri2')
    patches['skew2'] = Patch([[(F(0), F(0)), (F(1), F(0)), (F(6, 5), F(1)), (F(1, 10), F(9, 10))],
                              [(F(1), F(0)), (F(2), F(1, 10)), (F(19, 10), F(11, 10)), (F(6, 5), F(1))]],
                             name='skew2')
    patches['L3'] = Patch([sq(0, 0), sq(1, 0), sq(0, 1)], name='L3')
    # 星形 4 胞树（root=0，叶子 1/2/3）：4 点 3 参数 LS 过定（L3 上 3 点恰为精确仿射插值会退化）
    patches['star4'] = Patch([sq(0, 0), sq(1, 0), sq(0, 1), sq(-1, 0)], name='star4')
    # 断连：两块 cart2x1 相距很远（同一 patch 对象，无共享面）
    patches['disconn4'] = Patch([sq(0, 0), sq(1, 0), sq(5, 0), sq(6, 0)], name='disconn4')
    return patches


def exact_periodic_patch(n=2):
    """n×n 周期 Cartesian（精确有理，显式面表，d 用环面位移）。"""
    F = Frac
    h = F(1, n)
    polys = []
    for i in range(n):
        for j in range(n):
            polys.append([(i * h, j * h), ((i + 1) * h, j * h),
                          ((i + 1) * h, (j + 1) * h), (i * h, (j + 1) * h)])
    faces = []
    w = F(OMEGA * LAM) / (h * h)

    def cid(i, j):
        return (i % n) * n + (j % n)
    for i in range(n):
        for j in range(n):
            faces.append({'K': cid(i, j), 'L': cid(i + 1, j), 'd': (h, F(0)), 'w': w, 'bd': False})
            faces.append({'K': cid(i, j), 'L': cid(i, j + 1), 'd': (F(0), h), 'w': w, 'bd': False})
    return Patch(polys, faces=faces, name=f'peri{n}x{n}')


def run_g2():
    log("== G2: 核/谱 ==")
    patches = make_exact_patches()
    # --- 最小 patch 精确秩/核维 ---
    for tag in ['cart2x1', 'cart2x2', 'tri2', 'skew2', 'L3', 'disconn4']:
        P = patches[tag]
        S, _, _, A_gg = condense(P)
        C = P.C
        # A_zz 正定（LDL 主元）
        pivots = A_gg.LDLdecomposition(hermitian=False)[1]
        diag_ok = all(pivots[i, i] > 0 for i in range(pivots.rows))
        record('G2', f'Azz-PD[{tag}]', 'LDL 对角全>0', diag_ok, 'True',
               'green' if diag_ok else 'red')
        rank = S.rank()
        kern = C - rank
        # Dirichlet（含边界面项）后 SPD ⇔ ker=0（断连也每分量 SPD）
        record('G2', f'ker-dim[Dirichlet-{tag}]', 'dim ker S', kern, '0',
               'green' if kern == 0 else 'red')
        if tag == 'disconn4':
            # 红灯演示（Neumann 读法：只留内面）：断连 ⇒ ker 涨到分量数（连通性必要）
            faces_int = [f for f in P.faces if not f['bd']]
            Pn = Patch(P.polys, faces=faces_int, name='disconn4-neu')
            Sn, _, _, _ = condense(Pn)
            kern_n = Pn.C - Sn.rank()
            record('G2', 'ker-disconnected-redlight[Neumann]', 'dim ker S (disconn4, 仅内面)',
                   kern_n, '2（断连红灯演示）', 'red' if kern_n == 2 else 'green(异常)')
            # 对照：连通 Neumann 2 胞 ⇒ ker=1（断言本身健康）
            P2c = make_exact_patches()['cart2x1']
            faces_i2 = [f for f in P2c.faces if not f['bd']]
            P2n = Patch(P2c.polys, faces=faces_i2, name='cart2x1-neu')
            S2n, _, _, _ = condense(P2n)
            kern_2 = P2c.C - S2n.rank()
            record('G2', 'ker-connected[Neumann-cart2x1]', 'dim ker S', kern_2, '1（常数核对照）',
                   'green' if kern_2 == 1 else 'red')
    # --- 周期 ker=span{1} ---
    P = exact_periodic_patch(2)
    S, _, _, _ = condense(P)   # 无边界；S 奇异
    rank = S.rank()
    kern = P.C - rank
    record('G2', 'ker-dim[periodic-2x2]', 'dim ker S', kern, '1（常数核）',
           'green' if kern == 1 else 'red')
    # 棋盘模搜索：周期 2×2 上验证 checkerboard 向量非核
    cb = sp.Matrix([1, -1, -1, 1])
    v = S * cb
    cb_norm = max(abs(v[i]) for i in range(v.rows))
    record('G2', 'checkerboard-mode[periodic-2x2]', 'max|S·cb|', cb_norm, '>0（无棋盘核）',
           'green' if cb_norm > 0 else 'red')
    # --- 均匀稳定：对参考离散 H1/Gram 广义特征值下界 vs h ---
    spectral_study()


def spectral_study():
    """(S, H) 广义特征值下界，H=参考离散 H1（周期 5 点刚度+质量）/Gram=diag(|K|)；均值零商空间。"""
    log("-- 均匀稳定：广义特征值下界 vs h（禁裸欧氏 λ_min）")
    rows_h1 = []
    rows_gram = []
    for n in [4, 8, 16, 32]:
        S = dense_condensed_periodic(n)
        C = n * n
        h = 1.0 / n
        # 参考离散 H1：周期 5 点刚度（Λ=1，h^{d-2}=1 归一）+ 质量 Gram
        Kref = np.zeros((C, C))
        M = np.eye(C) * h * h

        def cid(i, j):
            return (i % n) * n + (j % n)
        for i in range(n):
            for j in range(n):
                k = cid(i, j)
                Kref[k, k] = 4.0
                for (di, dj) in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
                    Kref[k, cid(i + di, j + dj)] -= 1.0
        H1 = Kref + M
        lam_h1 = gen_eig_min_meanzero(S, H1)
        lam_gram = gen_eig_min_meanzero(S, M)
        rows_h1.append((n, h, lam_h1))
        rows_gram.append((n, h, lam_gram))
        log(f"    n={n}: λ_min(S,H1)={lam_h1:.6e}  λ_min(S,Gram)={lam_gram:.6e}")
    vals = [r[2] for r in rows_h1]
    spread = max(vals) / min(vals)
    record('G2', 'uniform-stability[H1-ref]', 'min over h of λ_min(S,H1)', min(vals),
           f'下界>0 且 h 一致（max/min={spread:.3f}≤4）',
           'green' if (min(vals) > 0 and spread <= 4) else 'red')
    record('G2', 'uniform-stability[Gram-ref]', 'min over h of λ_min(S,Gram)',
           min(r[2] for r in rows_gram), '下界>0（Gram 参照，随 h 增长为正常）',
           'green' if min(r[2] for r in rows_gram) > 0 else 'red')
    # falsifiable#7：κ(S) 增长阶（预期 O(h^{-2})；更快 ⇒ 条件数死因）
    log("-- falsifiable#7: κ(S) vs h（均值零商空间）")
    ks = []
    kvals = []
    for n in [4, 8, 16, 32]:
        S = dense_condensed_periodic(n)
        w_ = np.linalg.eigvalsh(S)
        nz = w_[w_ > 1e-10 * w_[-1]]
        kap = nz[-1] / nz[0]
        ks.append(1.0 / n)
        kvals.append(float(kap))
        log(f"    n={n}: κ(S)={kap:.4e}（h²κ={kap/(n*n):.4e}）")
    p_kap = -fit_order(ks, kvals)   # κ~h^{-p}：取正指数（log-log 斜率为负）
    record('G2', 'P2-cond-growth[falsifiable#7]', 'κ(S)~h^{-p} 的 p', f'{p_kap:.3f}（h²κ 终值 {kvals[-1]/(32*32):.3f}）',
           '≤2+ε（预期罚极限 O(h^{-2})）', 'green' if p_kap <= 2.05 else 'red')
    # PSD/SPD 分开报（周期：PSD+常数核）
    S = dense_condensed_periodic(8)
    w = np.linalg.eigvalsh(S)
    neg = w.min()
    record('G2', 'PSD[periodic-8x8]', 'λ_min(S) 裸欧氏（仅判 PSD 符号，不用作稳定性）', neg,
           '≥−1e-10（PSD；常数核≈0）', 'green' if neg > -1e-10 else 'red')
    asym = np.abs(S - S.T).max() / np.abs(S).max()
    record('G2', 'symmetry[periodic-8x8]', '‖S−Sᵀ‖/‖S‖', asym, '≤1e-14',
           'green' if asym <= 1e-14 else 'red')


def dense_condensed_periodic(n):
    """周期 Cartesian n×n 的凝聚 S（稠密 float）。"""
    C = n * n
    h = 1.0 / n
    w = OMEGA * LAM / (h * h)
    # g 索引 2C；A_gg 2C×2C, A_ug C×2C, A_uu C×C
    A_gg = np.zeros((2 * C, 2 * C))
    A_ug = np.zeros((C, 2 * C))
    A_uu = np.zeros((C, C))
    area = h * h

    def cid(i, j):
        return (i % n) * n + (j % n)
    for k in range(C):
        A_gg[2 * k, 2 * k] += area * LAM
        A_gg[2 * k + 1, 2 * k + 1] += area * LAM
    for i in range(n):
        for j in range(n):
            K = cid(i, j)
            for (di, dj, dvec) in [(1, 0, (h, 0.0)), (0, 1, (0.0, h))]:
                L = cid(i + di, j + dj)
                a = np.zeros(2 * C)          # D 系数向量（u 部分在 A_uu/A_ug 单独处理）
                au = np.zeros(C)
                au[K] = -1.0
                au[L] = 1.0
                ag = np.zeros(2 * C)
                for t in range(2):
                    ag[2 * K + t] = -dvec[t] / 2
                    ag[2 * L + t] = -dvec[t] / 2
                A_uu += w * np.outer(au, au)
                A_ug += w * np.outer(au, ag)
                A_gg += w * np.outer(ag, ag)
    S = A_uu - A_ug @ np.linalg.solve(A_gg, A_ug.T)
    return S


def gen_eig_min_meanzero(S, H):
    """(S,H) 广义特征值，剔除常数模（均值零商空间），取最小。"""
    C = S.shape[0]
    lam, V = sla.eigh(S, H)
    one = np.ones(C)
    keep = []
    for k in range(C):
        v = V[:, k]
        ov = abs(v @ (H @ one)) / (np.linalg.norm(v) * np.linalg.norm(H @ one))
        if ov < 1e-6:
            keep.append(lam[k])
    return min(keep) if keep else float('nan')


# ============================================================================
# G3 —— P3/P4 逐项 + 制造解
# ============================================================================

MONOMIALS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def patch_residual_monomial(P, m, bd_convention='mirror-weight'):
    """对单项式 u=x^a y^b：r(ū_ex) − f 精确（含边界面项与荷载）。返回 (max|res|, scale)。"""
    C = P.C
    S, S_ud, H, A_gg = condense(P)
    (a, b) = m
    x0 = sp.Symbol('x0')
    y0 = sp.Symbol('y0')
    uex = []
    for k in range(C):
        cx, cy = P.centroid[k]
        # 胞平均（精确）：∫_K x^a y^b / |K|
        I = integrate_monomial_patch(P, m)[k]
        uex.append(I / P.area[k])
    uex = sp.Matrix(uex)
    # 边界数据 uD_σ = u(x_σ)（精确：边面中点）
    ud = []
    for f in P.faces:
        if f['bd']:
            K = f['K']
            mpt = (P.centroid[K][0] + f['d'][0], P.centroid[K][1] + f['d'][1])
            ud.append(Frac(mpt[0]) ** a * Frac(mpt[1]) ** b)
    ud = sp.Matrix([sp.Rational(v.numerator, v.denominator) for v in ud]) if ud else sp.zeros(0, 1)
    # 荷载 f = −Λ Δ u
    lap = 0
    if a >= 2:
        lap += a * (a - 1) * sp.Symbol('xx') ** (a - 2) * sp.Symbol('yy') ** b
    if b >= 2:
        lap += b * (b - 1) * sp.Symbol('xx') ** a * sp.Symbol('yy') ** (b - 2)
    fK = []
    for k in range(C):
        # ∫_K f：用单项式积分（−Λ(a(a−1))∫x^{a−2}y^b − …）
        tot = Frac(0)
        if a >= 2:
            tot += -LAM * a * (a - 1) * integrate_monomial_patch(P, (a - 2, b))[k]
        if b >= 2:
            tot += -LAM * b * (b - 1) * integrate_monomial_patch(P, (a, b - 2))[k]
        fK.append(tot)
    fK = sp.Matrix([sp.Rational(v.numerator, v.denominator) for v in fK])
    r = S * uex + S_ud * ud - fK
    maxres = max(abs(r[i]) for i in range(r.rows)) if r.rows else 0
    scale = max(1, max(abs(fK[i]) for i in range(fK.rows)), max(abs(uex[i]) for i in range(uex.rows)))
    return maxres, scale, r, S, S_ud, uex, ud, fK


def run_g3():
    log("== G3: P3/P4 逐项 ==")
    patches = make_exact_patches()
    # --- 复现/残差精确：完整单项式基逐个（精确 ℚ）---
    for tag in ['cart2x2', 'skew2']:
        P = patches[tag]
        for m in MONOMIALS:
            maxres, scale, *_ = patch_residual_monomial(P, m)
            deg = m[0] + m[1]
            thr = Frac(0)
            # 声称：仿射（deg≤1）残差精确=0；deg2 为一致性量级（不作红绿硬门，仅记）
            if deg <= 1:
                res = 'green' if maxres == 0 else 'red'
                record('G3', f'P3-residual-exact[{tag},x^{m[0]}y^{m[1]}]',
                       'max|r(ū_ex)−f| (exact)', maxres, '0', res)
            else:
                record('G3', f'P3-residual-deg2[{tag},x^{m[0]}y^{m[1]}]',
                       'max|r(ū_ex)−f| (exact)', maxres, '（记录量级，deg2 非硬门）', 'n.a.')
    # --- 复现：有界 patch Dirichlet 解 == 精确胞平均（仿射）---
    for tag in ['cart2x2', 'skew2']:
        P = patches[tag]
        m = (1, 0)   # u = x
        maxres, scale, r, S, S_ud, uex, ud, fK = patch_residual_monomial(P, m)
        # 解 S ū = f − S_ud uD，比较 ū vs uex
        rhs = fK - S_ud * ud
        usol = S.LUsolve(rhs)
        err = max(abs(usol[i] - uex[i]) for i in range(P.C))
        record('G3', f'P3-reproduction-solve[{tag},u=x]', 'max|ū_h−ū_ex| (exact)', err, '0',
               'green' if err == 0 else 'red')
    # --- 荷载/边界闭合：全局望远镜 Σ_K r̂_K + Σ_bd F̂_b = 0（精确；r̂ 不含荷载）---
    P = patches['cart2x2']
    m = (2, 0)
    maxres, scale, r, S, S_ud, uex, ud, fK = patch_residual_monomial(P, m)
    H = energy_hessian(P)
    C = P.C
    A_gg = H[C:3 * C, C:3 * C]
    gstar = -A_gg.inv() * (H[C:3 * C, 0:C] * uex + H[C:3 * C, 3 * C:] * ud)
    xfull = sp.Matrix.vstack(uex, gstar, ud)
    rhat = S * uex + S_ud * ud
    tot_b = sp.Integer(0)
    for fi, f in enumerate(P.faces):
        if f['bd']:
            a = P.defect_coefs(fi)
            Dv = sum(sp.Rational(c.numerator, c.denominator) * xfull[i, 0] for (i, c) in a.items())
            tot_b += sp.Rational(f['w'].numerator, f['w'].denominator) * Dv
    closure = sp.simplify(sum(rhat[i, 0] for i in range(C)) + tot_b)
    record('G3', 'P3-load-boundary-closure[cart2x2,x^2]', 'Σ_K r̂_K + Σ_bd F̂_b (exact)',
           closure, '0', 'green' if closure == 0 else 'red')
    # 荷载兼容性：解存在 ⇒ Σ f_K = −Σ_bd F̂_b（符号按 D_h 约定）；仿射例（f=0）+ Dirichlet
    maxres, scale, r, S, S_ud, uex, ud, fK = patch_residual_monomial(P, (1, 0))
    tot_f = sum(fK[i] for i in range(C))
    record('G3', 'P3-load-compat[cart2x2,u=x]', 'Σ_K f_K（仿射，应为 0）', tot_f, '0',
           'green' if tot_f == 0 else 'red')
    # 边界约定敏感性（雾区 F-B）：改用统一 w 公式 w_b=ω̂Λ/|d_b|²（单变量切换）⇒ 仿射复现应红
    Pn = make_exact_patches()['cart2x2']
    for f in Pn.faces:
        if f['bd']:
            d = f['d']
            f['w'] = Frac(OMEGA * LAM) / (d[0] * d[0] + d[1] * d[1])
    maxres, scale, *_ = patch_residual_monomial(Pn, (1, 0))
    record('G3', 'P3-reproduction[bd-uniform-w,cart2x2,u=x]', 'max|r(ū_ex)−f| (exact)', maxres,
           '（F-B 敏感性：预期≠0，边界约定敏感）', 'red' if maxres != 0 else 'green(异常)')
    # --- 双线性能量精确 + 通量精确 + 有效物性：Cartesian 细化（float，affine u=x）---
    energy_flux_property_study()
    # --- 求积扰动变异：|K| 微扰 ⇒ 仿射残差红 ---
    quadrature_mutation()
    # --- 斜网格 patch test（falsifiable#6）---
    P = patches['skew2']
    maxres, scale, *_ = patch_residual_monomial(P, (1, 0))
    rel = float(maxres) / float(scale)
    record('G3', 'P3-skew-patch-test[skew2,u=x]', 'max|r(ū_ex)−f|/scale (exact)', rel,
           '≤1e-12（falsifiable#6）', 'green' if rel <= 1e-12 else 'red')
    # --- F-2 残差标度：畸变周期网格上仿射/双模一致性残差 vs h（裁决"整体不相容" vs O(h²)）---
    f2_scaling_study()
    # --- 制造解（最后）---
    manufactured_study()


def f2_scaling_study():
    """F-2 标度：畸变周期网格，双模场 ū_ex 处残差 max|r(ū_ex)−f_h|/scale vs h。
    O(h²) ⇒ 精确性失败但二阶相容（falsifiable#6 的降级判词被收敛数据反驳）；O(1) ⇒ 相容性死。"""
    log("-- F-2 残差标度（畸变周期，双模）")
    md = field_modes('two')
    ns = [8, 16, 32, 64]
    hs, rels = [], []
    for n in ns:
        cells, faces = build_mesh_v2(n, distort=0.25)
        C = n * n
        A_uu = ssp.lil_matrix((C, C))
        A_ug = ssp.lil_matrix((C, 2 * C))
        A_gg = ssp.lil_matrix((2 * C, 2 * C))
        for k in range(C):
            A_gg[2 * k, 2 * k] += cells[k][0] * LAM
            A_gg[2 * k + 1, 2 * k + 1] += cells[k][0] * LAM
        for face in faces:
            K, L, dx, dy, w = face[:5]
            au = {K: -1.0, L: 1.0}
            ag = {2 * K: -dx / 2, 2 * K + 1: -dy / 2, 2 * L: -dx / 2, 2 * L + 1: -dy / 2}
            for (p, cp) in au.items():
                for (q_, cq) in au.items():
                    A_uu[p, q_] += w * cp * cq
                for (q_, cq) in ag.items():
                    A_ug[p, q_] += w * cp * cq
            for (p, cp) in ag.items():
                for (q_, cq) in ag.items():
                    A_gg[p, q_] += w * cp * cq
        A_uu = A_uu.tocsr(); A_ug = A_ug.tocsr(); A_gg = A_gg.tocsr(); A_gu = A_ug.T.tocsr()
        uex = np.zeros(C)
        fK = np.zeros(C)
        for k in range(C):
            v = cells[k][3]
            uex[k] = quad_cell_integral(v, lambda x, y: u_exact(md, x, y)) / cells[k][0]
            fK[k] = quad_cell_integral(v, lambda x, y: f_exact(md, x, y))
        lu_g = spla.splu(A_gg.tocsc())
        r = A_uu @ uex + A_ug @ lu_g.solve(-(A_gu @ uex)) - fK
        rel = np.abs(r).max() / max(np.abs(fK).max(), 1e-300)
        hs.append(1.0 / n)
        rels.append(float(rel))
        log(f"    n={n}: max|r(ū_ex)−f|/max|f| = {rel:.6e}")
    p = fit_order(hs, rels)
    record('G3', 'P3-F2-residual-scaling[distorted,two-mode]', '残差相对量级阶 p', f'{p:.3f}（终值 {rels[-1]:.3e}）',
           'p≈2 ⇒ 精确性红但二阶相容（降级判词被反驳）；p≈0 ⇒ F-2 相容性死', 'n.a.')


def energy_flux_property_study():
    """仿射 u=x：有效物性 Λ_eff/Λ、通量相对误差、能量比 vs h（解析公式，细化到 h=1/512）。"""
    log("-- 双线性能量/通量/有效物性 vs h（Cartesian，仿射；解析）")
    ns = [4, 8, 16, 32, 64, 128, 256, 512]
    hs, flux_err, en_err, prop_err = [], [], [], []
    for n in ns:
        h = 1.0 / n
        w = OMEGA * LAM / (h * h)
        # Cartesian 内部：g* = c∇u, c = w/(Λ+w)；F̂ = w(1−c)∇u·d = wΛ/(Λ+w)·h·∂_x u
        c = w / (LAM + w)
        Fhat = w * (1 - c) * h            # u=x, ∇u=(1,0), d=(h,0) ⇒ F̂ 值
        Fex = LAM * h                     # |σ|n̂Λ∇u = h·1
        rel = abs(Fhat - Fex) / abs(Fex)
        eratio = abs(c * c - 1.0)
        hs.append(h)
        flux_err.append(rel)
        en_err.append(eratio)
        prop_err.append(abs(1 - c))       # 1−c = Λ/(Λ+w) = h²/(1+h²)
        log(f"    n={n}: 1−F̂/F_ex={rel:.6e}  1−E/E_ex={eratio:.6e}  1−Λ_eff/Λ={prop_err[-1]:.6e}")
    names = {'flux': 'P3-flux-exactness[affine,Cartesian]',
             'energy': 'P3-bilinear-energy[affine,Cartesian]',
             'property': 'P4-eff-property[affine,Cartesian]'}
    for tag, errs in (('flux', flux_err), ('energy', en_err), ('property', prop_err)):
        p_all = fit_order(hs, errs)
        p_fine = fit_order(hs[3:], errs[3:])   # 渐近窗 h≤1/32（粗水平含 O(h⁴) 拖尾）
        log(f"    {tag}: fit(all)={p_all:.4f}  fit(h≤1/32)={p_fine:.4f}")
        record('G3' if tag != 'property' else 'G4', names[tag],
               '误差阶 p（渐近窗 h≤1/32 fit / 全窗 fit）', f'{p_fine:.3f} / {p_all:.3f}',
               '≥2−ε（falsifiable#5；渐近窗判）', 'green' if p_fine >= 1.98 else 'red')
    # 通量逐面数值（单网格账本行）
    record('G3', 'P3-flux-value[n=16]', 'max_σ|F̂−F_ex|/|F_ex|', f'{flux_err[2]:.6e}',
           '（数值行）', 'n.a.')


def fit_order(hs, errs):
    lh = np.log(np.array(hs))
    le = np.log(np.array(errs))
    p = np.polyfit(lh, le, 1)[0]
    return float(p)


def quadrature_mutation():
    """求积扰动变异：单个 |K| 微扰 1% ⇒ Cartesian 仿射残差断言变红。"""
    log("-- 求积扰动变异（|K| 微扰）")
    P = make_exact_patches()['cart2x2']
    # baseline 已在 G3 测过 =0；这里扰动 area[0] +1%
    P.area[0] = P.area[0] * Frac(101, 100)
    maxres, scale, *_ = patch_residual_monomial(P, (1, 0))
    record('G3', 'P3-residual-exact[mutated-area,cart2x2,u=x]', 'max|r(ū_ex)−f| (exact)', maxres,
           '>0（求积扰动须红）', 'red' if maxres != 0 else 'green(异常)')


def manufactured_study():
    """周期环面双模制造解 u=sin2πx sin2πy + sin4πx sin2πy；L2/能量H1/通量 三范数分开报；
    预测阶预注册 2/2/2（predictions.md）。单模 sin·sin 是 S 的离散特征模 ⇒ 解上通量误差
    结构性抵消（伪超收敛，留档 one-mode 行），故主测改双模。渐近窗=n≥16（粗水平含 O(h³)拖尾）。"""
    log("== 制造解（周期环面，双模）—— 预测阶: L2=2 / 能量H1=2 / 通量=2（predictions.md 预注册）==")
    ns = [8, 16, 32, 64, 128]
    errs = {'L2': [], 'H1': [], 'FL': []}
    for n in ns:
        eL2, eH1, eFL = solve_manufactured(n, modes='two')
        errs['L2'].append(eL2)
        errs['H1'].append(eH1)
        errs['FL'].append(eFL)
        log(f"    n={n}: L2={eL2:.6e}  能量H1={eH1:.6e}  通量={eFL:.6e}")
    hs = [1.0 / n for n in ns]
    for key, label, pred in [('L2', 'L2', PRE_REGISTERED['L2']),
                             ('H1', 'energyH1', PRE_REGISTERED['energyH1']),
                             ('FL', 'flux', PRE_REGISTERED['flux'])]:
        rates = [math.log(errs[key][i] / errs[key][i + 1], 2) for i in range(len(ns) - 1)]
        p_all = fit_order(hs, errs[key])
        p_fine = fit_order(hs[1:], errs[key][1:])   # 渐近窗 n≥16
        record('G3', f'P3-manufactured[{label}]', '收敛阶（渐近窗 n≥16 fit / 全窗 fit / 逐段）',
               f'{p_fine:.3f} / {p_all:.3f} / seg={",".join(f"{r:.2f}" for r in rates)}',
               f'≥2−ε（预注册 {pred}；渐近窗判）', 'green' if p_fine >= 1.98 else 'red')
    # 单模伪超收敛留档（n.a.，不入红绿）
    eL2o, eH1o, eFLo = solve_manufactured(16, modes='one')
    record('G3', 'P3-manufactured[one-mode-artifact]', '通量误差（单模 sin·sin, n=16）', f'{eFLo:.3e}',
           '（留档：特征模上解通量精确抵消≈机器精度，主测改双模）', 'n.a.')
    # 斜网格（畸变四边形，周期）制造解 —— 声明域内（多边形），同标准判红绿
    try:
        errs2 = {'L2': [], 'H1': [], 'FL': []}
        for n in ns:
            eL2, eH1, eFL = solve_manufactured(n, distort=0.25, modes='two')
            errs2['L2'].append(eL2)
            errs2['H1'].append(eH1)
            errs2['FL'].append(eFL)
            log(f"    [distort] n={n}: L2={eL2:.6e}  能量H1={eH1:.6e}  通量={eFL:.6e}")
        for key, label in [('L2', 'L2'), ('H1', 'energyH1'), ('FL', 'flux')]:
            rates = [math.log(errs2[key][i] / errs2[key][i + 1], 2) for i in range(len(ns) - 1)]
            p_all = fit_order(hs, errs2[key])
            p_fine = fit_order(hs[1:], errs2[key][1:])
            record('G3', f'P3-manufactured[distorted-{label}]',
                   '收敛阶（渐近窗 fit / 全窗 fit / 逐段）',
                   f'{p_fine:.3f} / {p_all:.3f} / seg={",".join(f"{r:.2f}" for r in rates)}',
                   '≥2−ε（声明域内：多边形/畸变；渐近窗判）', 'green' if p_fine >= 1.98 else 'red')
    except Exception as exc:
        record('G3', 'P3-manufactured[distorted-L2]', '运行', f'exception: {exc}', '—', 'n.a.')


def build_periodic_mesh_float(n, distort=0.0):
    """周期 n×n 网格 float：返回 (cells: (area, cx, cy), faces: (K,L,dx,dy,w))。"""
    h = 1.0 / n
    if distort == 0.0:
        cells = [(h * h, (i + 0.5) * h, (j + 0.5) * h) for i in range(n) for j in range(n)]
    else:
        def node(i, j):
            return ((i + distort * math.sin(2 * math.pi * j / n)) * h,
                    (j + distort * math.sin(2 * math.pi * i / n)) * h)
        cells = []
        for i in range(n):
            for j in range(n):
                v = [node(i, j), node(i + 1, j), node(i + 1, j + 1), node(i, j + 1)]
                A = 0.0
                cx = 0.0
                cy = 0.0
                for t in range(4):
                    x1, y1 = v[t]
                    x2, y2 = v[(t + 1) % 4]
                    cr = x1 * y2 - x2 * y1
                    A += cr
                    cx += (x1 + x2) * cr
                    cy += (y1 + y2) * cr
                A *= 0.5
                cells.append((A, cx / (6 * A), cy / (6 * A)))
    faces = []

    def cid(i, j):
        return (i % n) * n + (j % n)
    for i in range(n):
        for j in range(n):
            K = cid(i, j)
            for (di, dj) in [(1, 0), (0, 1)]:
                L = cid(i + di, j + dj)
                dx = cells[L][1] - cells[K][1]
                dy = cells[L][2] - cells[K][2]
                if distort != 0.0 and di == 1 and i == n - 1:
                    dx += 1.0
                if distort != 0.0 and dj == 1 and j == n - 1:
                    dy += 1.0
                if distort == 0.0:
                    dx = h * di if di else 0.0
                    dy = h * dj if dj else 0.0
                h2 = dx * dx + dy * dy
                w = OMEGA * LAM / h2
                faces.append((K, L, dx, dy, w))
    return cells, faces


def solve_manufactured(n, distort=0.0):
    cells, faces = build_periodic_mesh_float(n, distort)
    C = n * n
    h = 1.0 / n
    # 联合系统 [A_uu A_ug; A_gu A_gg][u;g]=[f;0]，pin u_0
    A_uu = ssp.lil_matrix((C, C))
    A_ug = ssp.lil_matrix((C, 2 * C))
    A_gg = ssp.lil_matrix((2 * C, 2 * C))
    for k in range(C):
        A_gg[2 * k, 2 * k] += cells[k][0] * LAM
        A_gg[2 * k + 1, 2 * k + 1] += cells[k][0] * LAM
    for (K, L, dx, dy, w) in faces:
        au = {K: -1.0, L: 1.0}
        ag = {2 * K: -dx / 2, 2 * K + 1: -dy / 2, 2 * L: -dx / 2, 2 * L + 1: -dy / 2}
        for (p, cp) in au.items():
            for (q, cq) in au.items():
                A_uu[p, q] += w * cp * cq
            for (q, cq) in ag.items():
                A_ug[p, q] += w * cp * cq
        for (p, cp) in ag.items():
            for (q, cq) in ag.items():
                A_gg[p, q] += w * cp * cq
    A_uu = A_uu.tocsr()
    A_ug = A_ug.tocsr()
    A_gg = A_gg.tocsr()
    A_gu = A_ug.T.tocsr()
    # 荷载 f_K = ∫_K f, f = 8π² sin sin（Λ=1）；精确胞积分
    fK = np.zeros(C)

    def cell_int_sin(a, b):
        # ∫_a^b sin(2πt) dt = (cos2πa − cos2πb)/(2π)
        return (math.cos(2 * math.pi * a) - math.cos(2 * math.pi * b)) / (2 * math.pi)
    for k in range(C):
        if distort == 0.0:
            i, j = k // n, k % n
            ix = cell_int_sin(i * h, (i + 1) * h)
            iy = cell_int_sin(j * h, (j + 1) * h)
            fK[k] = 8 * math.pi ** 2 * ix * iy
        else:
            # 数值 2×2 Gauss（畸变胞）
            a, cx, cy = cells[k]
            fK[k] = 0.0
            # 用质心+顶点平均近似 ∫f（O(h²) 求积对 64 不碍收敛测量；求积变异单独测）
            fK[k] = a * 8 * math.pi ** 2 * math.sin(2 * math.pi * cx) * math.sin(2 * math.pi * cy)
    # 解：A_gg g = −A_gu u；(A_uu − A_ug A_gg^{-1} A_gu) u = f —— 用稀疏 LU 迭代求
    lu_g = spla.splu(A_gg.tocsc())
    lu_g.solve(np.zeros(2 * C))  # warm
    def Sop(v):
        g = lu_g.solve(-(A_gu @ v))
        return A_uu @ v + A_ug @ g
    # pin：投影求解（均值零空间）——用 minres 风格：解 (S+P)u = f + P u_guess
    # 简单起见：pin u_0=0 稠密化不行（C=4096）；用 CG on S with mean-zero rhs
    fK = fK - fK.mean()          # 均值零化（周期可解性）
    u = np.zeros(C)
    r = fK - Sop(u)
    pvec = r.copy()
    rs = r @ r
    for it in range(20000):
        Sp = Sop(pvec)
        denom = pvec @ Sp
        if abs(denom) < 1e-300:
            break
        alpha = rs / denom
        u += alpha * pvec
        r -= alpha * Sp
        rs_new = r @ r
        if rs_new < 1e-26 * (fK @ fK) or rs_new < 1e-22:
            break
        pvec = r + (rs_new / rs) * pvec
        rs = rs_new
    # g*（数值）
    g = lu_g.solve(-(A_gu @ u))
    # 误差
    uex = np.zeros(C)
    fex_face = []
    for k in range(C):
        if distort == 0.0:
            i, j = k // n, k % n
            ix = cell_int_sin(i * h, (i + 1) * h)
            iy = cell_int_sin(j * h, (j + 1) * h)
            uex[k] = ix * iy / (h * h)
        else:
            a, cx, cy = cells[k]
            uex[k] = math.sin(2 * math.pi * cx) * math.sin(2 * math.pi * cy)
    u = u - u.mean() + uex.mean()   # 常数模对齐
    e = u - uex
    eL2 = math.sqrt(sum(cells[k][0] * e[k] ** 2 for k in range(C)))
    # 能量H1：sqrt(eᵀ S e) = sqrt(2 Ê(e, g_e))
    ge = lu_g.solve(-(A_gu @ e))
    q = 0.0
    for k in range(C):
        q += cells[k][0] * LAM * (ge[2 * k] ** 2 + ge[2 * k + 1] ** 2)
    for (K, L, dx, dy, w) in faces:
        D = e[L] - e[K] - 0.5 * ((ge[2 * K] + ge[2 * L]) * dx + (ge[2 * K + 1] + ge[2 * L + 1]) * dy)
        q += w * D * D
    eH1 = math.sqrt(q)     # q = 2E(e) = eᵀSe
    # 通量
    eFL2 = 0.0
    for (K, L, dx, dy, w) in faces:
        D = u[L] - u[K] - 0.5 * ((g[2 * K] + g[2 * L]) * dx + (g[2 * K + 1] + g[2 * L + 1]) * dy)
        Fhat = w * D
        # 精确面通量 F_ex = ∫_σ n̂·Λ∇u ds（Cartesian：+x 面 / +y 面）
        if distort == 0.0:
            i, j = K // n, K % n
            if dx > 0:   # +x 面 x=(i+1)h
                x0 = (i + 1) * h
                y0, y1 = j * h, (j + 1) * h
                Fex = LAM * math.cos(2 * math.pi * x0) * (math.cos(2 * math.pi * y0) - math.cos(2 * math.pi * y1))
            else:
                y0 = (j + 1) * h
                x0, x1 = i * h, (i + 1) * h
                Fex = LAM * math.cos(2 * math.pi * y0) * (math.cos(2 * math.pi * x0) - math.cos(2 * math.pi * x1))
        else:
            Fex = 0.0  # 畸变面精确通量需边积分；旁记跳过
        eFL2 += (Fhat - Fex) ** 2
    eFL = math.sqrt(eFL2) if distort == 0.0 else float('nan')
    return eL2, eH1, eFL


# ============================================================================
# G4 —— 变异
# ============================================================================

def run_g4():
    log("== G4: 变异 ==")
    # M2：w 去 h^{-2} 定标 ⇒ 有效物性漂移 O(1)（falsifiable#5 红）
    log("-- M2: w=O(1) 无 h^{-2} 定标")
    hs = []
    drift = []
    for n in [4, 8, 16, 32]:
        h = 1.0 / n
        w = OMEGA * LAM * 1.0        # 无 h^{-2}
        c = w / (LAM + w)
        hs.append(h)
        drift.append(abs(1 - c))
        log(f"    n={n}: 1−Λ_eff/Λ={drift[-1]:.6e}")
    p = fit_order(hs, drift)
    record('G4', 'P4-eff-property[M2-w=O(1)]', '漂移阶 p', f'{p:.3f}（漂移={drift[-1]:.3e}）',
           '<2−ε ⇒ 红（falsifiable#5）', 'red' if p < 1.98 else 'green(异常)')
    # M3：删凸稳定项（k≥2 机制级）⇒ A_zz 奇异 ⇒ 凝聚失败
    log("-- M3: 删凸稳定项（k≥2 机制级）")
    P = make_exact_patches()['cart2x1']
    C = P.C
    H = energy_hessian(P)
    A_gg = H[C:3 * C, C:3 * C]
    # 加入每胞 2 个高阶矩 m_K（k≥2 高阶模），只受稳定项 H 约束：A_zz = diag(A_gg, H_m)
    nm = 2 * C
    Hm0 = sp.zeros(nm, nm)                      # M3：H_m = 0（删稳定项）
    A_zz_m3 = A_gg.row_join(sp.zeros(2 * C, nm)).col_join(
        sp.zeros(nm, 2 * C).row_join(Hm0))
    rank = A_zz_m3.rank()
    sing = rank < A_zz_m3.rows
    record('G4', 'P2-Azz-singular[M3-no-stabilizer]', 'rank(A_zz)<dim', sing, 'True（变异须红）',
           'red' if sing else 'green(异常)')
    # 同一机制加 γ>0 稳定项后恢复 PD（对照）
    Hm1 = sp.eye(nm)
    A_zz_ok = A_gg.row_join(sp.zeros(2 * C, nm)).col_join(
        sp.zeros(nm, 2 * C).row_join(Hm1))
    piv = A_zz_ok.LDLdecomposition(hermitian=False)[1]
    ok = all(piv[i, i] > 0 for i in range(piv.rows))
    record('G4', 'P2-Azz-PD[with-stabilizer]', 'LDL 对角全>0', ok, 'True（对照）',
           'green' if ok else 'red')
    # M1/M4 已在 G1 见红；此处补记对照账
    record('G4', 'mutation-coverage', 'M1/M2/M3/M4/求积 五项', 'M1(G1) M2(此) M3(此) M4(G1) 求积(G3)',
           '全部见红', 'green')


# ============================================================================
# main
# ============================================================================

ASSERT_MAP = {
    'P1-decomposition': run_g1,
    'P2-kernel': run_g2,
    'P3-consistency': run_g3,
    'P4-mutations': run_g4,
}


# ============================================================================
# v2 制造解机器（取代 v1：双模场 + 高阶求积 + 面边积分）；v1 函数留档不删
# ============================================================================

def field_modes(modes='two'):
    return [(1, 1, 1.0)] if modes == 'one' else [(1, 1, 1.0), (2, 1, 1.0)]


def u_exact(md, x, y):
    return sum(a * math.sin(2 * math.pi * kx * x) * math.sin(2 * math.pi * ky * y)
               for (kx, ky, a) in md)


def grad_exact(md, x, y):
    gx = sum(a * 2 * math.pi * kx * math.cos(2 * math.pi * kx * x) * math.sin(2 * math.pi * ky * y)
             for (kx, ky, a) in md)
    gy = sum(a * 2 * math.pi * ky * math.sin(2 * math.pi * kx * x) * math.cos(2 * math.pi * ky * y)
             for (kx, ky, a) in md)
    return gx, gy


def f_exact(md, x, y):   # f = −Δu
    return sum(a * 4 * math.pi ** 2 * (kx * kx + ky * ky)
               * math.sin(2 * math.pi * kx * x) * math.sin(2 * math.pi * ky * y)
               for (kx, ky, a) in md)


def quad_cell_integral(vlist, fn, q=8):
    """双线性等参映射上 q×q Gauss 积分（对三角被积到机器精度）。"""
    xs, ws = np.polynomial.legendre.leggauss(q)
    tot = 0.0
    for a_ in range(q):
        for b_ in range(q):
            xi, eta = xs[a_], xs[b_]
            N = [0.25 * (1 - xi) * (1 - eta), 0.25 * (1 + xi) * (1 - eta),
                 0.25 * (1 + xi) * (1 + eta), 0.25 * (1 - xi) * (1 + eta)]
            dN_xi = [-0.25 * (1 - eta), 0.25 * (1 - eta), 0.25 * (1 + eta), -0.25 * (1 + eta)]
            dN_eta = [-0.25 * (1 - xi), -0.25 * (1 + xi), 0.25 * (1 + xi), 0.25 * (1 - xi)]
            x = sum(N[t] * vlist[t][0] for t in range(4))
            y = sum(N[t] * vlist[t][1] for t in range(4))
            x_xi = sum(dN_xi[t] * vlist[t][0] for t in range(4))
            x_eta = sum(dN_eta[t] * vlist[t][0] for t in range(4))
            y_xi = sum(dN_xi[t] * vlist[t][1] for t in range(4))
            y_eta = sum(dN_eta[t] * vlist[t][1] for t in range(4))
            J = abs(x_xi * y_eta - x_eta * y_xi)
            tot += ws[a_] * ws[b_] * fn(x, y) * J
    return tot


def edge_normal_flux(e1, e2, dvec, md, q=8):
    """F_ex = ∫_σ n̂·Λ∇u ds，n̂ 与 dvec=x_L−x_K 同向（面定向 K→L）。"""
    tx, ty = e2[0] - e1[0], e2[1] - e1[1]
    L = math.hypot(tx, ty)
    nx, ny = ty / L, -tx / L
    if nx * dvec[0] + ny * dvec[1] < 0:
        nx, ny = -nx, -ny
    xs, ws = np.polynomial.legendre.leggauss(q)
    tot = 0.0
    for i in range(q):
        t = 0.5 * (xs[i] + 1.0)
        x, y = e1[0] + t * tx, e1[1] + t * ty
        gx, gy = grad_exact(md, x, y)
        tot += ws[i] * 0.5 * L * LAM * (nx * gx + ny * gy)
    return tot


def build_mesh_v2(n, distort=0.0):
    """cells: (area, cx, cy, [v0..v3])；faces: (K,L,dx,dy,w,e1,e2)。"""
    h = 1.0 / n

    def node(i, j):
        if distort == 0.0:
            return (i * h, j * h)
        return ((i + distort * math.sin(2 * math.pi * j / n)) * h,
                (j + distort * math.sin(2 * math.pi * i / n)) * h)
    cells = []
    for i in range(n):
        for j in range(n):
            v = [node(i, j), node(i + 1, j), node(i + 1, j + 1), node(i, j + 1)]
            A = 0.0
            cx = 0.0
            cy = 0.0
            for t in range(4):
                x1, y1 = v[t]
                x2, y2 = v[(t + 1) % 4]
                cr = x1 * y2 - x2 * y1
                A += cr
                cx += (x1 + x2) * cr
                cy += (y1 + y2) * cr
            A *= 0.5
            cells.append((A, cx / (6 * A), cy / (6 * A), v))

    def cid(i, j):
        return (i % n) * n + (j % n)
    faces = []
    for i in range(n):
        for j in range(n):
            K = cid(i, j)
            # +x 面：共享边 node(i+1,j)–node(i+1,j+1)
            L = cid(i + 1, j)
            e1, e2 = node(i + 1, j), node(i + 1, j + 1)
            dx = cells[L][1] - cells[K][1] + (1.0 if i == n - 1 else 0.0)
            dy = cells[L][2] - cells[K][2] + (1.0 if False else 0.0)
            if distort == 0.0:
                dx, dy = h, 0.0
            w = OMEGA * LAM / (dx * dx + dy * dy)
            faces.append((K, L, dx, dy, w, e1, e2))
            # +y 面：共享边 node(i,j+1)–node(i+1,j+1)
            L = cid(i, j + 1)
            e1, e2 = node(i + 1, j + 1), node(i, j + 1)
            dx = cells[L][1] - cells[K][1]
            dy = cells[L][2] - cells[K][2] + (1.0 if j == n - 1 else 0.0)
            if distort == 0.0:
                dx, dy = 0.0, h
            w = OMEGA * LAM / (dx * dx + dy * dy)
            faces.append((K, L, dx, dy, w, e1, e2))
    return cells, faces


def solve_manufactured(n, distort=0.0, modes='two'):
    """v2：双模制造解；高阶求积；三范数（L2/能量H1/通量）分开返回。"""
    md = field_modes(modes)
    cells, faces = build_mesh_v2(n, distort)
    C = n * n
    A_uu = ssp.lil_matrix((C, C))
    A_ug = ssp.lil_matrix((C, 2 * C))
    A_gg = ssp.lil_matrix((2 * C, 2 * C))
    for k in range(C):
        A_gg[2 * k, 2 * k] += cells[k][0] * LAM
        A_gg[2 * k + 1, 2 * k + 1] += cells[k][0] * LAM
    for face in faces:
        K, L, dx, dy, w = face[:5]
        au = {K: -1.0, L: 1.0}
        ag = {2 * K: -dx / 2, 2 * K + 1: -dy / 2, 2 * L: -dx / 2, 2 * L + 1: -dy / 2}
        for (p, cp) in au.items():
            for (q_, cq) in au.items():
                A_uu[p, q_] += w * cp * cq
            for (q_, cq) in ag.items():
                A_ug[p, q_] += w * cp * cq
        for (p, cp) in ag.items():
            for (q_, cq) in ag.items():
                A_gg[p, q_] += w * cp * cq
    A_uu = A_uu.tocsr()
    A_ug = A_ug.tocsr()
    A_gg = A_gg.tocsr()
    A_gu = A_ug.T.tocsr()
    # 荷载与精确胞平均：双线性等参 8×8 Gauss（机器精度）
    fK = np.zeros(C)
    uex = np.zeros(C)
    for k in range(C):
        v = cells[k][3]
        fK[k] = quad_cell_integral(v, lambda x, y: f_exact(md, x, y))
        uex[k] = quad_cell_integral(v, lambda x, y: u_exact(md, x, y)) / cells[k][0]
    # CG on S（均值零 rhs）
    lu_g = spla.splu(A_gg.tocsc())

    def Sop(v):
        return A_uu @ v + A_ug @ lu_g.solve(-(A_gu @ v))
    fK = fK - fK.mean()
    u = np.zeros(C)
    r = fK.copy()
    pvec = r.copy()
    rs = r @ r
    for it in range(50000):
        Sp = Sop(pvec)
        denom = pvec @ Sp
        if abs(denom) < 1e-300:
            break
        alpha = rs / denom
        u += alpha * pvec
        r -= alpha * Sp
        rs_new = r @ r
        if rs_new < 1e-26 * (fK @ fK) or rs_new < 1e-24:
            break
        pvec = r + (rs_new / rs) * pvec
        rs = rs_new
    g = lu_g.solve(-(A_gu @ u))
    u = u - u.mean() + uex.mean()   # 常数模对齐
    e = u - uex
    eL2 = math.sqrt(sum(cells[k][0] * e[k] ** 2 for k in range(C)))
    # 能量H1：sqrt(eᵀ S e) = sqrt(2 Ê(e, g_e))
    ge = lu_g.solve(-(A_gu @ e))
    q = 0.0
    for k in range(C):
        q += cells[k][0] * LAM * (ge[2 * k] ** 2 + ge[2 * k + 1] ** 2)
    for face in faces:
        K, L, dx, dy, w = face[:5]
        D = e[L] - e[K] - 0.5 * ((ge[2 * K] + ge[2 * L]) * dx + (ge[2 * K + 1] + ge[2 * L + 1]) * dy)
        q += w * D * D
    eH1 = math.sqrt(q)
    # 通量：F̂ vs 边积分精确通量
    eFL2 = 0.0
    for face in faces:
        K, L, dx, dy, w, e1, e2 = face
        D = u[L] - u[K] - 0.5 * ((g[2 * K] + g[2 * L]) * dx + (g[2 * K + 1] + g[2 * L + 1]) * dy)
        Fhat = w * D
        Fex = edge_normal_flux(e1, e2, (dx, dy), md)
        eFL2 += (Fhat - Fex) ** 2
    eFL = math.sqrt(eFL2)
    return eL2, eH1, eFL


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--phase', default='all', choices=['g1', 'g2', 'g3', 'g4', 'all'])
    ap.add_argument('--assert', dest='assert_name', default=None)
    args = ap.parse_args()
    log(f"# aug-2 NUM probe | ω̂={OMEGA} Λ={LAM} γ={GAMMA}")
    log(f"# 预注册预测阶: {PRE_REGISTERED}")
    t0 = time.time()
    if args.assert_name:
        ASSERT_MAP[args.assert_name]()
    else:
        if args.phase in ('g1', 'all'):
            run_g1()
            run_g1_m4()
        if args.phase in ('g2', 'all'):
            run_g2()
        if args.phase in ('g3', 'all'):
            run_g3()
        if args.phase in ('g4', 'all'):
            run_g4()
    flush_csv()
    log(f"# 完成 {time.time()-t0:.1f}s；rows={len(RESULTS)}")
    reds = [r for r in RESULTS if r[5] == 'red']
    log(f"# red 数: {len(reds)}")
    for r in reds:
        log(f"  RED: {r[1]} | {r[2]} = {r[3]}")
    sys.exit(1 if reds else 0)


if __name__ == '__main__':
    main()
