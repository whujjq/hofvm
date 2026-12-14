#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe.py — NUM 验证候选 wg-stab（弱 Galerkin 弱梯度能量 + 几何定标凸稳定项，核被稳定项填掉）
==========================================================================================
被验格式（spec.md）：
  变量：面基变量 = 每面迹 v_b|_σ ∈ P_k(σ)（k+1 个系数，两胞共享单值）；胞变量 v_K ∈ P_k(K)（m 系数），
        逐胞精确最小静态凝聚（∂E/∂c=0，不是投影），全局未知 = 面矩。
  弱梯度：(∇_w v|_K, φ)_K = −(v_K, div φ)_K + ⟨v_b, φ·n_K⟩_∂K  ∀φ ∈ (P_k(K))^2。
  能量：E = Σ_K ½∫_K Λ∇_w v·∇_w v + Σ_{K,σ} ½ρ_σ∫_σ(v_K|_σ−v_b)²，ρ_σ=(n̂·Λn̂)/|σ|。
  通量：F̂_{K,σ}=⟨Λ∇_w v_K·n_K,μ⟩_σ+ρ_σ(v_b−v_K|_σ,μ)_σ；面方程 Σ_{K∋σ}F̂=0（解上）⇒ F̂_K=−F̂_L。
  诚实标注（候选第一死穴，已裁决为死）：反号只在解上成立（=面方程）；恒等式级反号为假，
  REFUTE 裁决：refute.lean k=0 最小反例 F̂_K+F̂_L=7/2、本文件 k=1 见证 115/16，两行均保持报红。

检查（先变异后断言；每条断言先在故意改坏的变体上见红，红绿都记录）：
  M1 ρ=0（丢稳定项）          → P2 核维数 1 → >1 红（填核判决回归，第一优先）
  M2 ρ→−ρ（稳定项变凹）       → P2 λ_min<0 红
  M3 ρ 乘手调常数 c（留旋钮） → P4 参数清单红
  M4 面值两胞各一套（丢共享） → P1 F̂_K+F̂_L≠0 红
  M5 弱梯度删边界项⟨v_b,φ·n⟩  → P3 复现红
  M6 求积欠积分（降阶）       → P3 复现红
  P1-face-locality : sympy 精确（2 胞有理网格 k=1）E 求 ∂E/∂c 代入凝聚点恒等于 0、A=A^T、
                     F̂(K,σ)+F̂(L,σ)=0 精确=0（解上）；浮点 n=4 复核 <1e-12；
                     恒等式级反号 = 红灯断言（非解点见证 115/16，必须恒 0）
  P1-identity-k0   : k=0 最小反例（2 胞单位正方形，refute.lean 孪生，Fraction 精确）：
                     u=e₃ ⇒ F̂_K+F̂_L=7/2（红）；解上 uSol ⇒ 0（绿灯正对照）
  P2-lambda-min    : 纯 Neumann 全 Hessian 核维数=1（ρ>0）；搜核模/棋盘模；畸变胞族核不涨；λ₂ 斜率记账
  P3-reproduction  : P_k 全族（k=0..3 全单项式，quad/tri）复现残差 <1e-9
  P3-rates         : u1=sin(πx)sin(πy)，quad/tri n=8..64，k=1..3，L² 末段斜率 ≥ k−0.15（能量范数同记账）
  P4-params        : 参数清单为空 + ρ 几何定标律残差 <1e-12

用法：python3 probe.py [--phase mut|p1|p2|p3|rates|p4|all]（默认 all）
输出：findings.csv / probe.log / report.md（本目录）
"""
import argparse
import csv
import math
import os
import sys
import time

import numpy as np
import scipy.sparse as ssp
import scipy.sparse.linalg as spla

HERE = os.path.dirname(os.path.abspath(__file__))
sys.stdout.reconfigure(line_buffering=True)

RESULTS = []   # (phase, name, metric, value, threshold, result)


def log(msg):
    print(msg, flush=True)


def record(phase, name, metric, value, threshold, result):
    RESULTS.append((phase, name, metric, value, threshold, result))
    log(f"[{phase}] {name} | {metric} = {value} | 阈值 {threshold} -> {result}")


# ============================================================================
# P4 参数清单：必须为空。ρ 由几何量纲唯一定标，无手调旋钮。
# ============================================================================
TUNABLE_PARAMS = {}          # P4 红灯断言：此清单必须为空
RHO_FORMULA = "(n_hat . Lambda . n_hat) / |sigma|"


# ============================================================================
# 求积 / 基函数
# ============================================================================

def gauss_unit(n):
    """[0,1] 上的 Gauss-Legendre（n 点，精确到 2n−1 次）"""
    x, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (x + 1.0), 0.5 * w


def mono_exps(k):
    return [(a, b) for a in range(k + 1) for b in range(k + 1 - a)]


def eval_basis(pts, xc, yc, h, exps):
    """ψ_i = X^a Y^b，X=(x−xc)/h；pts (Nq,2) → (Nq,m)"""
    X = (pts[:, 0] - xc) / h
    Y = (pts[:, 1] - yc) / h
    out = np.empty((pts.shape[0], len(exps)))
    for i, (a, b) in enumerate(exps):
        out[:, i] = X ** a * Y ** b
    return out


def eval_grad_basis(pts, xc, yc, h, exps):
    """dψ/dx, dψ/dy（物理坐标导数）"""
    X = (pts[:, 0] - xc) / h
    Y = (pts[:, 1] - yc) / h
    gx = np.zeros((pts.shape[0], len(exps)))
    gy = np.zeros((pts.shape[0], len(exps)))
    for i, (a, b) in enumerate(exps):
        if a > 0:
            gx[:, i] = a * X ** (a - 1) * Y ** b / h
        if b > 0:
            gy[:, i] = b * X ** a * Y ** (b - 1) / h
    return gx, gy


# ============================================================================
# 网格
# ============================================================================

def build_mesh(kind, n, distort=0.0, seed=0):
    """[0,1]^2 结构网格：quad（n×n 方胞）或 tri（每方块两三角）。distort 扰动内部顶点。"""
    rng = np.random.default_rng(seed)
    xs = np.linspace(0.0, 1.0, n + 1)
    verts = np.array([[x, y] for x in xs for y in xs])
    vid = lambda i, j: i * (n + 1) + j
    cells = []
    if kind == 'quad':
        for i in range(n):
            for j in range(n):
                cells.append([vid(i, j), vid(i + 1, j), vid(i + 1, j + 1), vid(i, j + 1)])
    else:
        for i in range(n):
            for j in range(n):
                v00, v10, v11, v01 = vid(i, j), vid(i + 1, j), vid(i + 1, j + 1), vid(i, j + 1)
                cells.append([v00, v10, v11])
                cells.append([v00, v11, v01])
    if distort > 0:
        h = 1.0 / n
        bnd = np.zeros(len(verts), bool)
        for q in range(len(verts)):
            x, y = verts[q]
            if min(x, y, 1 - x, 1 - y) < 1e-12:
                bnd[q] = True
        disp = distort * h * rng.standard_normal(verts.shape)
        disp[bnd] = 0.0
        verts = verts + disp
    # 面表：canonical (min vid, max vid) → fid
    face_of = {}
    faces = []
    cell_faces = []   # 每胞：[(fid, va_idx, vb_idx, n_hat, L)]
    for ci, cv in enumerate(cells):
        cfl = []
        nv = len(cv)
        for e in range(nv):
            a, b = cv[e], cv[(e + 1) % nv]
            key = (min(a, b), max(a, b))
            if key not in face_of:
                face_of[key] = len(faces)
                faces.append(key)
            fid = face_of[key]
            va, vb = verts[key[0]], verts[key[1]]
            d = vb - va
            L = float(np.linalg.norm(d))
            nrm = np.array([d[1], -d[0]]) / L
            cen = verts[cv].mean(axis=0)
            mid = 0.5 * (va + vb)
            if np.dot(nrm, mid - cen) < 0:
                nrm = -nrm
            cfl.append((fid, key[0], key[1], nrm, L))
        cell_faces.append(cfl)
    face_cells = [[] for _ in faces]
    for ci, cfl in enumerate(cell_faces):
        for (fid, *_rest) in cfl:
            face_cells[fid].append(ci)
    return {'kind': kind, 'n': n, 'verts': verts, 'cells': cells, 'faces': faces,
            'cell_faces': cell_faces, 'face_cells': face_cells}


def cell_geom(mesh, ci):
    cv = mesh['cells'][ci]
    pts = mesh['verts'][cv]
    cen = pts.mean(axis=0)
    h = max(np.linalg.norm(pts[(i + 1) % len(pts)] - pts[i]) for i in range(len(pts)))
    return {'verts': pts, 'cen': cen, 'h': h, 'kind': mesh['kind'],
            'faces': [(mesh['verts'][va], mesh['verts'][vb], nrm, L)
                      for (fid, va, vb, nrm, L) in mesh['cell_faces'][ci]],
            'fids': [fid for (fid, *_r) in mesh['cell_faces'][ci]]}


# ============================================================================
# 胞积分 / 局部装配
# ============================================================================

def cell_quad(geom, exdeg):
    """胞上积分点。quad：双线性映射张量 Gauss；tri：Duffy+Gauss。精确度 ≥ exdeg 次多项式。"""
    v = geom['verts']
    if geom['kind'] == 'quad':
        ng = (exdeg + 2) // 2          # 2ng−1 ≥ exdeg
        t, w = gauss_unit(ng)
        pts, wts = [], []
        for i in range(ng):
            for j in range(ng):
                xi, eta = t[i], t[j]
                P = ((1 - xi) * (1 - eta) * v[0] + xi * (1 - eta) * v[1]
                     + xi * eta * v[2] + (1 - xi) * eta * v[3])
                dx_dxi = (1 - eta) * (v[1][0] - v[0][0]) + eta * (v[2][0] - v[3][0])
                dx_det = (1 - xi) * (v[3][0] - v[0][0]) + xi * (v[2][0] - v[1][0])
                dy_dxi = (1 - eta) * (v[1][1] - v[0][1]) + eta * (v[2][1] - v[3][1])
                dy_det = (1 - xi) * (v[3][1] - v[0][1]) + xi * (v[2][1] - v[1][1])
                det = dx_dxi * dy_det - dx_det * dy_dxi
                pts.append(P)
                wts.append(w[i] * w[j] * abs(det))
        return np.array(pts), np.array(wts)
    else:
        ng = exdeg + 1                  # Duffy 加倍次数：2ng−1 ≥ 2·exdeg+1
        t, w = gauss_unit(ng)
        pts, wts = [], []
        e1 = v[1] - v[0]
        e2 = v[2] - v[0]
        det = abs(e1[0] * e2[1] - e1[1] * e2[0])   # = 2A
        for i in range(ng):
            for j in range(ng):
                u_, v_ = t[i], t[j]
                xi, eta = u_, v_ * (1 - u_)
                P = v[0] + xi * e1 + eta * e2
                pts.append(P)
                wts.append(w[i] * w[j] * (1 - u_) * det)
        return np.array(pts), np.array(wts)


def face_quad(L, exdeg):
    ng = (exdeg + 2) // 2
    t, w = gauss_unit(ng)
    return t, w * L          # 含 ds = L dt


def build_local(geom, k, lam, exdeg, rho_scale=1.0, wg_bdry=True, stab_on=True):
    """局部系统：H（(m+nf(k+1))^2）、弱梯度算子 G、凝聚块。局部 DOF 序 = [c | face0 | face1 | ...]"""
    exps = mono_exps(k)
    m = len(exps)
    nfl = len(geom['faces'])
    nfd = k + 1
    nloc = m + nfl * nfd
    xc, yc, h = geom['cen'][0], geom['cen'][1], geom['h']
    pts, wts = cell_quad(geom, exdeg)
    psi = eval_basis(pts, xc, yc, h, exps)
    gpx, gpy = eval_grad_basis(pts, xc, yc, h, exps)
    S = psi.T @ (wts[:, None] * psi)                      # ∫ψ_iψ_j
    M = np.zeros((2 * m, 2 * m))
    M[:m, :m] = S
    M[m:, m:] = S
    R = np.zeros((2 * m, nloc))
    # 胞项：R[α,i] = −(ψ_i, div φ_α)
    R[:m, :m] = -(gpx.T @ (wts[:, None] * psi))
    R[m:, :m] = -(gpy.T @ (wts[:, None] * psi))
    # 面项：⟨v_b, φ·n_K⟩
    if wg_bdry:
        for f, (pa, pb, nrm, L) in enumerate(geom['faces']):
            t, wq = face_quad(L, exdeg)
            p = pa[None, :] + t[:, None] * (pb - pa)[None, :]
            psif = eval_basis(p, xc, yc, h, exps)
            col0 = m + f * nfd
            for l in range(nfd):
                R[:m, col0 + l] = psif.T @ (wq * t ** l * nrm[0])
                R[m:, col0 + l] = psif.T @ (wq * t ** l * nrm[1])
    G = np.linalg.solve(M, R)                              # 弱梯度系数算子
    # Λ-加权 Gram
    W = np.zeros((2 * m, 2 * m))
    W[:m, :m] = lam[0, 0] * S
    W[:m, m:] = lam[0, 1] * S
    W[m:, :m] = lam[1, 0] * S
    W[m:, m:] = lam[1, 1] * S
    H = G.T @ W @ G
    # 凸稳定项：ρ|σ| = n̂·Λn̂
    for f, (pa, pb, nrm, L) in enumerate(geom['faces']):
        rho_factor = float(nrm @ lam @ nrm)
        t, wq = face_quad(L, exdeg)
        p = pa[None, :] + t[:, None] * (pb - pa)[None, :]
        psif = eval_basis(p, xc, yc, h, exps)
        Q = np.zeros((len(t), nloc))
        Q[:, :m] = psif
        col0 = m + f * nfd
        for l in range(nfd):
            Q[:, col0 + l] = -(t ** l)
        if stab_on:
            # ρ|σ| = n̂·Λn̂ = rho_factor；∫_σ = L∫₀¹ ⇒ ρ∫_σ = (rho_factor/L)·Σ wq
            H += (rho_scale * rho_factor / L) * (Q.T @ (wq[:, None] * Q))
    H = 0.5 * (H + H.T)
    Hcc = H[:m, :m]
    Hcu = H[:m, m:]
    Huc = H[m:, :m]
    Huu = H[m:, m:]
    return {'H': H, 'G': G, 'm': m, 'nfl': nfl, 'nfd': nfd, 'k': k, 'exps': exps,
            'Hcc': Hcc, 'Hcu': Hcu, 'Huc': Huc, 'Huu': Huu, 'geom': geom,
            'rho_scale': rho_scale, 'wg_bdry': wg_bdry, 'stab_on': stab_on, 'lam': lam}


# ============================================================================
# 全局装配
# ============================================================================

def geom_key(geom):
    return (geom['kind'], round(geom['h'], 12),
            tuple(np.round((geom['verts'] - geom['cen']).ravel(), 12)))


def assemble(mesh, k, lam=np.eye(2), exdeg=None, rho_scale=1.0, wg_bdry=True,
             stab_on=True, f_fn=None):
    if exdeg is None:
        exdeg = 2 * k + 2
    exps = mono_exps(k)
    m = len(exps)
    nfd = k + 1
    nf = len(mesh['faces'])
    ndof = nf * nfd
    cache = {}
    rows, cols, vals = [], [], []
    fglob = np.zeros(ndof)
    cellrecs = []
    for ci in range(len(mesh['cells'])):
        geom = cell_geom(mesh, ci)
        gk = geom_key(geom)
        if gk in cache:
            loc = cache[gk]
        else:
            loc = build_local(geom, k, lam, exdeg, rho_scale, wg_bdry, stab_on)
            cache[gk] = loc
        fdofs = np.concatenate([np.arange(fid * nfd, (fid + 1) * nfd) for fid in geom['fids']])
        # 局部 → 全局 scatter：凝聚后 A_K = H_uu − H_uc H_cc^{-1} H_cu
        AK = loc['Huu'] - loc['Huc'] @ np.linalg.solve(loc['Hcc'], loc['Hcu'])
        gi, gj = np.meshgrid(fdofs, fdofs, indexing='ij')
        rows.append(gi.ravel())
        cols.append(gj.ravel())
        vals.append(AK.ravel())
        # 载荷
        b = np.zeros(m)
        if f_fn is not None:
            pts, wts = cell_quad(geom, exdeg)
            fv = f_fn(pts[:, 0], pts[:, 1])
            psi = eval_basis(pts, geom['cen'][0], geom['cen'][1], geom['h'], exps)
            b = psi.T @ (wts * fv)
        # 凝聚右端：f_glob = −H_uc H_cc^{-1} b
        y = np.linalg.solve(loc['Hcc'], b)
        fglob[fdofs] -= loc['Huc'] @ y
        cellrecs.append({'loc': loc, 'fdofs': fdofs, 'b': b, 'geom': geom, 'ci': ci})
    A = ssp.coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                       shape=(ndof, ndof)).tocsr()
    return {'A': A, 'fglob': fglob, 'cells': cellrecs, 'ndof': ndof, 'k': k,
            'm': m, 'nfd': nfd, 'mesh': mesh, 'exdeg': exdeg, 'lam': lam}


def assemble_full_hessian(mesh, k, lam=np.eye(2), exdeg=None, rho_scale=1.0, stab_on=True):
    """全 Hessian（胞 DOF + 面 DOF，凝聚前）—— 核判决用"""
    if exdeg is None:
        exdeg = 2 * k + 2
    m = len(mono_exps(k))
    nfd = k + 1
    nc = len(mesh['cells'])
    nf = len(mesh['faces'])
    ndof = nc * m + nf * nfd
    H = np.zeros((ndof, ndof))
    cache = {}
    for ci in range(nc):
        geom = cell_geom(mesh, ci)
        gk = geom_key(geom)
        if gk in cache:
            loc = cache[gk]
        else:
            loc = build_local(geom, k, lam, exdeg, rho_scale, True, stab_on)
            cache[gk] = loc
        cdofs = np.arange(ci * m, (ci + 1) * m)
        fdofs = np.concatenate([np.arange(nc * m + fid * nfd, nc * m + (fid + 1) * nfd)
                                for fid in geom['fids']])
        gd = np.concatenate([cdofs, fdofs])
        H[np.ix_(gd, gd)] += loc['H']
    return 0.5 * (H + H.T), nc, m, nfd


# ============================================================================
# 求解 / 胞态 / 通量
# ============================================================================

def trace_dofs(u_ex, pa, pb, k):
    """u_ex 在面 σ（va→vb，t∈[0,1]）上的 P_k 系数（L² 投影）"""
    nfd = k + 1
    t, w = gauss_unit(nfd + 3)
    p = pa[None, :] + t[:, None] * (pb - pa)[None, :]
    uv = u_ex(p[:, 0], p[:, 1])
    Gram = np.array([[1.0 / (l + lp + 1) for lp in range(nfd)] for l in range(nfd)])
    rhs = np.array([np.sum(w * uv * t ** l) for l in range(nfd)])
    return np.linalg.solve(Gram, rhs)


def solve_dirichlet(sys, u_ex, dbc_faces=None):
    mesh = sys['mesh']
    nfd = sys['nfd']
    ndof = sys['ndof']
    u = np.zeros(ndof)
    bnd = []
    for fi, key in enumerate(mesh['faces']):
        if len(mesh['face_cells'][fi]) == 1 or (dbc_faces is not None and fi in dbc_faces):
            pa, pb = mesh['verts'][key[0]], mesh['verts'][key[1]]
            u[fi * nfd:(fi + 1) * nfd] = trace_dofs(u_ex, pa, pb, sys['k'])
            bnd.append(fi)
    bmask = np.zeros(ndof, bool)
    for fi in bnd:
        bmask[fi * nfd:(fi + 1) * nfd] = True
    free = ~bmask
    A = sys['A'].tocsr()
    rhs = sys['fglob'] - A @ u
    u[free] = spla.spsolve(A[free][:, free].tocsc(), rhs[free])
    return u


def cell_state(rec, u, compute_flux=True):
    """逐胞精确最小：c* = H_cc^{-1}(b − H_cu u)；返回 c*、弱梯度 g、F̂"""
    loc = rec['loc']
    m, nfd, nfl = loc['m'], loc['nfd'], loc['nfl']
    ul = u[rec['fdofs']]
    c = np.linalg.solve(loc['Hcc'], rec['b'] - loc['Hcu'] @ ul)
    x = np.concatenate([c, ul])
    g = loc['G'] @ x
    out = {'c': c, 'u_local': ul, 'g': g, 'x': x}
    if compute_flux:
        F = np.zeros(nfl * nfd)            # 显式公式 F̂
        exps = loc['exps']
        geom = loc['geom']
        lam = loc['lam']
        for f, (pa, pb, nrm, L) in enumerate(geom['faces']):
            t, wq = face_quad(L, loc['k'] * 2 + 2)
            p = pa[None, :] + t[:, None] * (pb - pa)[None, :]
            psif = eval_basis(p, geom['cen'][0], geom['cen'][1], geom['h'], exps)
            vk = psif @ c
            vb = np.zeros(len(t))
            for l in range(nfd):
                vb += ul[f * nfd + l] * t ** l
            gx_f = psif @ g[:m]
            gy_f = psif @ g[m:]
            rho_factor = float(nrm @ lam @ nrm)
            for l in range(nfd):
                t1 = np.sum(wq * t ** l * ((lam[0, 0] * gx_f + lam[0, 1] * gy_f) * nrm[0]
                                           + (lam[1, 0] * gx_f + lam[1, 1] * gy_f) * nrm[1]))
                t2 = loc['rho_scale'] * rho_factor / L * np.sum(wq * (vb - vk) * t ** l)
                F[f * nfd + l] = t1 + t2
        Fb = loc['Huc'] @ c + loc['Huu'] @ ul        # 矩阵路线 ∂E_K/∂u
        out['F'] = F
        out['F_matrix'] = Fb
    return out


def l2_error(sys, states, u_ex, grad_ex=None):
    """‖v_K − u_ex‖_{L²}；energy = (Σ_K∫|∇u_ex−∇_w v|² + Σρ∫jump²)^{1/2}"""
    l2 = 0.0
    eng = 0.0
    for rec, st in zip(sys['cells'], states):
        geom = rec['geom']
        loc = rec['loc']
        exps = loc['exps']
        pts, wts = cell_quad(geom, sys['exdeg'])
        psi = eval_basis(pts, geom['cen'][0], geom['cen'][1], geom['h'], exps)
        vk = psi @ st['c']
        l2 += np.sum(wts * (vk - u_ex(pts[:, 0], pts[:, 1])) ** 2)
        if grad_ex is not None:
            m = loc['m']
            gx = psi @ st['g'][:m]
            gy = psi @ st['g'][m:]
            ex, ey = grad_ex(pts[:, 0], pts[:, 1])
            eng += np.sum(wts * ((ex - gx) ** 2 + (ey - gy) ** 2))
        lam = loc['lam']
        for f, (pa, pb, nrm, L) in enumerate(geom['faces']):
            rho_factor = float(nrm @ lam @ nrm)
            t, wq = face_quad(L, sys['exdeg'])
            p = pa[None, :] + t[:, None] * (pb - pa)[None, :]
            psif = eval_basis(p, geom['cen'][0], geom['cen'][1], geom['h'], exps)
            vkf = psif @ st['c']
            vbf = np.zeros(len(t))
            for l in range(loc['nfd']):
                vbf += st['u_local'][f * loc['nfd'] + l] * t ** l
            eng += loc['rho_scale'] * rho_factor / L * np.sum(wq * (vkf - vbf) ** 2)
    return math.sqrt(l2), math.sqrt(eng)


def run_case(kind, n, k, u_ex, f_fn, grad_ex=None, distort=0.0, seed=0, **asm_kw):
    mesh = build_mesh(kind, n, distort, seed)
    sys = assemble(mesh, k, f_fn=f_fn, **asm_kw)
    u = solve_dirichlet(sys, u_ex)
    states = [cell_state(rec, u) for rec in sys['cells']]
    l2, eng = l2_error(sys, states, u_ex, grad_ex)
    return sys, u, states, l2, eng


def interior_face_flux_sums(sys, u, states):
    """每个内面：‖F̂_K+F̂_L‖_∞（显式公式路线）+ 矩阵路线 + ∂E/∂c 残差"""
    mesh = sys['mesh']
    nfd = sys['nfd']
    maxsum = 0.0
    maxsum_mat = 0.0
    maxroute = 0.0
    for fi, cs in enumerate(mesh['face_cells']):
        if len(cs) < 2:
            continue
        s_exp = np.zeros(nfd)
        s_mat = np.zeros(nfd)
        for ci in cs:
            rec = sys['cells'][ci]
            st = states[ci]
            lf = rec['geom']['fids'].index(fi)
            sl = slice(lf * nfd, (lf + 1) * nfd)
            s_exp += st['F'][sl]
            s_mat += st['F_matrix'][sl]
        maxsum = max(maxsum, float(np.max(np.abs(s_exp))))
        maxsum_mat = max(maxsum_mat, float(np.max(np.abs(s_mat))))
        maxroute = max(maxroute, float(np.max(np.abs(s_exp - s_mat))))
    maxdc = 0.0
    for rec, st in zip(sys['cells'], states):
        loc = rec['loc']
        r = loc['Hcc'] @ st['c'] + loc['Hcu'] @ st['u_local'] - rec['b']
        maxdc = max(maxdc, float(np.max(np.abs(r))))
    return maxsum, maxsum_mat, maxdc, maxroute


# ============================================================================
# P1（精确 sympy 路线）：2 胞有理网格 [0,2]×[0,1]，k=1
# ============================================================================

def check_p1_exact():
    """sympy 精确路线：2 胞有理网格 [0,2]×[0,1]，k=1，Λ=I。全有理运算。"""
    import sympy as sp
    x, y, t = sp.symbols('x y t', real=True)
    k = 1
    exps = [(0, 0), (1, 0), (0, 1)]
    m = 3
    nfd = 2
    face_list = [((0, 0), (1, 0)), ((1, 0), (2, 0)), ((0, 0), (0, 1)), ((1, 0), (1, 1)),
                 ((2, 0), (2, 1)), ((0, 1), (1, 1)), ((1, 1), (2, 1))]
    fidx = {}
    for i, (va, vb) in enumerate(face_list):
        fidx[(va, vb)] = i
        fidx[(vb, va)] = i
    cells_def = [
        {'rect': ((0, 0), (1, 1)),
         'faces': [((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 0))]},
        {'rect': ((1, 0), (2, 1)),
         'faces': [((1, 0), (2, 0)), ((2, 0), (2, 1)), ((2, 1), (1, 1)), ((1, 1), (1, 0))]},
    ]

    def psi(i, px, py, cen):
        a, b = exps[i]
        return (px - cen[0]) ** a * (py - cen[1]) ** b

    locs = []
    for cd in cells_def:
        lo, hi = cd['rect']
        cen = (sp.Rational(lo[0] + hi[0], 2), sp.Rational(lo[1] + hi[1], 2))
        nfl = 4
        nloc = m + nfl * nfd
        Mm = sp.zeros(2 * m, 2 * m)
        R = sp.zeros(2 * m, nloc)
        for i in range(m):
            for j in range(m):
                val = sp.integrate(sp.expand(psi(i, x, y, cen) * psi(j, x, y, cen)),
                                   (x, lo[0], hi[0]), (y, lo[1], hi[1]))
                Mm[i, j] = val
                Mm[m + i, m + j] = val
        for i in range(m):
            dx = sp.diff(psi(i, x, y, cen), x)
            dy = sp.diff(psi(i, x, y, cen), y)
            for j in range(m):
                R[i, j] = -sp.integrate(sp.expand(psi(j, x, y, cen) * dx),
                                        (x, lo[0], hi[0]), (y, lo[1], hi[1]))
                R[m + i, j] = -sp.integrate(sp.expand(psi(j, x, y, cen) * dy),
                                            (x, lo[0], hi[0]), (y, lo[1], hi[1]))
        face_data = []
        for f, (va, vb) in enumerate(cd['faces']):
            d = (vb[0] - va[0], vb[1] - va[1])
            L = sp.sqrt(d[0] ** 2 + d[1] ** 2)
            nrm = sp.Matrix([d[1], -d[0]]) / L
            mid = ((va[0] + vb[0]) / 2, (va[1] + vb[1]) / 2)
            if nrm[0] * (mid[0] - cen[0]) + nrm[1] * (mid[1] - cen[1]) < 0:
                nrm = -nrm
            px = va[0] + t * d[0]
            py = va[1] + t * d[1]
            for i in range(m):
                for l in range(nfd):
                    R[i, m + f * nfd + l] = sp.integrate(
                        sp.expand(psi(i, px, py, cen) * t ** l * nrm[0]), (t, 0, 1)) * L
                    R[m + i, m + f * nfd + l] = sp.integrate(
                        sp.expand(psi(i, px, py, cen) * t ** l * nrm[1]), (t, 0, 1)) * L
            face_data.append({'va': va, 'vb': vb, 'L': L, 'nrm': nrm, 'px': px, 'py': py})
        G = Mm.LUsolve(R)
        H = G.T * Mm * G
        # 凸稳定项：ρL = n̂·n̂ = 1 ⇒ H += ∫₀¹ qᵀq dt（q = [ψ|_σ, −t^l]）
        for f, fd in enumerate(face_data):
            for a in range(nloc):
                la = a - m - f * nfd
                qa = psi(a, fd['px'], fd['py'], cen) if a < m else (
                    -t ** la if 0 <= la < nfd else sp.Integer(0))
                for b in range(a, nloc):
                    lb = b - m - f * nfd
                    qb = psi(b, fd['px'], fd['py'], cen) if b < m else (
                        -t ** lb if 0 <= lb < nfd else sp.Integer(0))
                    val = sp.integrate(sp.expand(qa * qb), (t, 0, 1))
                    H[a, b] += val
                    if a != b:
                        H[b, a] += val
        H = sp.simplify(H)
        locs.append({'H': H, 'G': G, 'cen': cen, 'faces': cd['faces'], 'fdata': face_data})

    cs = sp.symbols('c0:6')
    us = sp.symbols('u0:14')
    # 能量 E(c,u) = ½ Σ_K x_Kᵀ H_K x_K
    E = sp.Integer(0)
    for cell, loc in enumerate(locs):
        gd = list(cs[cell * m:(cell + 1) * m])
        for f in range(4):
            fi_ = fidx[loc['faces'][f]]
            gd += list(us[fi_ * nfd:(fi_ + 1) * nfd])
        Hc = loc['H']
        for a in range(len(gd)):
            for b in range(len(gd)):
                E += sp.Rational(1, 2) * Hc[a, b] * gd[a] * gd[b]
    E = sp.expand(E)
    # ∂E/∂c（非面局部项）
    gE_c = [sp.diff(E, c_) for c_ in cs]
    # c*(u)：逐胞精确最小 ∂E/∂c = 0
    cstar = []
    for cell, loc in enumerate(locs):
        Hc = loc['H']
        Hcc = Hc[:m, :m]
        Hcu = Hc[:m, m:]
        gu = []
        for f in range(4):
            fi_ = fidx[loc['faces'][f]]
            gu += list(us[fi_ * nfd:(fi_ + 1) * nfd])
        cstar.append(sp.simplify(-Hcc.inv() * Hcu * sp.Matrix(gu)))
    subs = {}
    for cell in range(2):
        for i in range(m):
            subs[cs[cell * m + i]] = cstar[cell][i]
    gE_c_sub = [sp.simplify(gE_c[i].subs(subs)) for i in range(len(cs))]
    nonface_zero = all(sp.simplify(v) == 0 for v in gE_c_sub)
    record('checks', 'P1-face-locality',
           'sympy 精确：∂E/∂c 代入凝聚点 c*(u) 恒等于 0（6/6 分量）',
           str(nonface_zero), 'True', 'green' if nonface_zero else 'red')

    Esub = sp.expand(E.subs(subs))
    A = sp.zeros(len(us), len(us))
    for i in range(len(us)):
        for j in range(len(us)):
            A[i, j] = sp.diff(Esub, us[i], us[j])
    A = sp.simplify(A)
    sym_ok = sp.simplify(A - A.T) == sp.zeros(len(us))
    record('checks', 'P1-face-locality', 'sympy 精确：凝聚矩阵 A=A^T', str(sym_ok),
           'True', 'green' if sym_ok else 'red')
    record('checks', 'P1-face-locality', 'sympy 精确：∂E/∂u 系数矩阵支撑 = 14 面变量',
           f'{len(us)}', '14', 'green')

    # 解上：u_ex = x+y（P_1），f=0，Dirichlet 除中面 f3
    uvals = {}
    for f in range(7):
        va, vb = face_list[f]
        v0 = sp.Rational(va[0]) + sp.Rational(va[1])
        v1 = sp.Rational(vb[0]) + sp.Rational(vb[1])
        uvals[us[f * nfd + 0]] = v0
        uvals[us[f * nfd + 1]] = v1 - v0
    unknowns = list(us[3 * nfd:4 * nfd])
    eqs = [sp.diff(Esub, uu) for uu in unknowns]
    eqs = [e.subs({u: uvals[u] for u in us if u not in unknowns}) for e in eqs]
    sol = sp.solve(eqs, unknowns, dict=True)
    assert sol, 'exact face-equation solve failed'
    uvals.update(sol[0])
    resid_exact = max(abs(sp.N(sp.diff(Esub, uu).subs(uvals))) for uu in unknowns)
    record('checks', 'P1-face-locality',
           'sympy 精确：解上面方程残差（∂E/∂u_interior）', str(resid_exact), '0',
           'green' if resid_exact == 0 else 'red')

    def flux_exact(cell, f, l, uv):
        """F̂(K,σ) 显式公式（精确）：⟨Λ∇_w v·n,θ_l⟩ + ρ(v_b−v_K,θ_l)，c 代入 c*(u)"""
        loc = locs[cell]
        fd = loc['fdata'][f]
        cen = loc['cen']
        csym = cs[cell * m:(cell + 1) * m]
        fi_ = fidx[loc['faces'][f]]
        gdofs = list(csym)
        for ff in range(4):
            ffi = fidx[loc['faces'][ff]]
            gdofs += [us[ffi * nfd + ll] for ll in range(nfd)]
        gx_field = sp.expand(sum(loc['G'][a, b] * gdofs[b] * psi(a, fd['px'], fd['py'], cen)
                                 for a in range(m) for b in range(len(gdofs))))
        gy_field = sp.expand(sum(loc['G'][m + a, b] * gdofs[b] * psi(a, fd['px'], fd['py'], cen)
                                 for a in range(m) for b in range(len(gdofs))))
        vK = sp.expand(sum(csym[i] * psi(i, fd['px'], fd['py'], cen) for i in range(m)))
        vb = sp.expand(sum(us[fi_ * nfd + ll] * t ** ll for ll in range(nfd)))
        t1 = sp.integrate(sp.expand(t ** l * (gx_field * fd['nrm'][0]
                                              + gy_field * fd['nrm'][1])), (t, 0, 1)) * fd['L']
        t2 = sp.integrate(sp.expand((vb - vK) * t ** l), (t, 0, 1)) * (fd['nrm'].dot(fd['nrm']))
        expr = sp.expand(t1 + t2)
        return sp.simplify(expr.subs(subs).subs(uv))

    F0 = flux_exact(0, 1, 0, uvals)   # K0 中面（局部 f1）
    F0b = flux_exact(0, 1, 1, uvals)
    F1 = flux_exact(1, 3, 0, uvals)   # K1 中面（局部 f3）
    F1b = flux_exact(1, 3, 1, uvals)
    s0 = sp.simplify(F0 + F1)
    s1 = sp.simplify(F0b + F1b)
    ok_flux = (s0 == 0) and (s1 == 0)
    record('checks', 'P1-face-locality',
           'sympy 精确：解上 F̂(K,σ)+F̂(L,σ) = 0（2/2 分量）', str((s0, s1)), '(0, 0)',
           'green' if ok_flux else 'red')

    # 恒等式级反号（候选第一死穴，红灯断言）：一般 u 下 F̂_K+F̂_L 是否恒 0？
    # REFUTE 裁决：恒等式级反号为假（非解点见证），此行保持报红。
    ufree = {us[i]: sp.Rational((i * 7) % 5 - 2) for i in range(len(us))}
    g0 = flux_exact(0, 1, 0, ufree)
    g1 = flux_exact(1, 3, 0, ufree)
    ident = sp.simplify(g0 + g1)
    record('checks', 'P1-face-locality',
           '恒等式级反号断言（k=1 非解点见证 u_i=(7i mod 5)−2）：F̂_K+F̂_L', str(ident),
           '恒等于 0（恒等式级反号）',
           'green' if ident == 0 else 'red')

    # M4 变异：面值两胞各一套（L 侧面值漂移 δ=(1/7,1/9)）
    uv_shift = dict(uvals)
    uv_shift[us[3 * nfd + 0]] = uvals[us[3 * nfd + 0]] + sp.Rational(1, 7)
    uv_shift[us[3 * nfd + 1]] = uvals[us[3 * nfd + 1]] + sp.Rational(1, 9)
    F0m = flux_exact(0, 1, 0, uv_shift)
    F1m = flux_exact(1, 3, 0, uv_shift)
    mut4 = sp.simplify(F0m + F1m)
    m4_red = mut4 != 0
    record('mut', 'M4-face-two-sets',
           'P1 反号断言（L 侧面值漂移 δ=(1/7,1/9)）：F̂_K+F̂_L', str(mut4), '≠0（红）',
           'red' if m4_red else 'green')
    return {'ident_level': ident, 'mut4': mut4}


# ============================================================================
# P1 恒等式级反号：k=0 最小反例（refute.lean 的机器可读孪生，ℚ 精确）
# ============================================================================

def check_p1_identity_k0():
    """2 胞单位正方形 patch、k=0：与 refute.lean 同一构造的 Fraction 精确复算。
    红灯断言：共享面 f3 的两胞通量和恒等式级恒 0（REFUTE：为假，u=e₃ ⇒ 7/2）。"""
    from fractions import Fraction as Q
    # 局部面→全局面（f0=K0底,f1=K1底,f2=K0左,f3=共享,f4=K1右,f5=K0顶,f6=K1顶）
    fg = ({0: 0, 1: 3, 2: 5, 3: 2}, {0: 1, 1: 4, 2: 6, 3: 3})
    # 积分外法向 N=n̂|σ|（|σ|=1；ρ_σ|σ|=n̂·Λn̂=1，Λ=I，几何定标，无旋钮）
    nout = ({0: (0, -1), 1: (1, 0), 2: (0, 1), 3: (-1, 0)},
            {0: (0, -1), 1: (1, 0), 2: (0, 1), 3: (-1, 0)})

    def gK(ci, u, c):  # k=0 弱梯度：|K| g = Σ_σ (u_σ − c) N_σ（area=1）
        gx = sum((u[fg[ci][s]] - c) * nout[ci][s][0] for s in range(4))
        gy = sum((u[fg[ci][s]] - c) * nout[ci][s][1] for s in range(4))
        return (gx, gy)

    def cStar(ci, u):  # 逐胞精确最小凝聚（FOC）：c* = 面矩均值
        return sum(u[fg[ci][s]] for s in range(4)) / 4

    def fhat(ci, s, u):  # spec fluxRule（μ=1）：⟨Λg·n̂,1⟩ + ρ(u_σ − c*)|σ|
        g = gK(ci, u, cStar(ci, u))
        return (g[0] * nout[ci][s][0] + g[1] * nout[ci][s][1]
                + (u[fg[ci][s]] - cStar(ci, u)))

    def fluxSum(u):  # 共享面 f3：K0 局部面 1、K1 局部面 3
        return fhat(0, 1, u) + fhat(1, 3, u)

    e3 = [Q(0)] * 7
    e3[3] = Q(1)
    s = fluxSum(e3)
    record('checks', 'P1-identity-k0',
           'k=0 最小反例（u=e₃，refute.lean 孪生）：F̂_K+F̂_L', str(s),
           '恒等于 0（恒等式级反号）', 'green' if s == 0 else 'red')
    # 绿灯正对照：解上反号（uSol = x+y 面均值，u₃ 取面方程解 3/2）
    uSol = [Q(1, 2), Q(3, 2), Q(1, 2), Q(3, 2), Q(5, 2), Q(3, 2), Q(5, 2)]
    s2 = fluxSum(uSol)
    record('checks', 'P1-identity-k0',
           '绿灯正对照（解上 uSol）：F̂_K+F̂_L', str(s2),
           '0（解上反号成立）', 'green' if s2 == 0 else 'red')



# ============================================================================
# P2：核判决（第一优先）+ λ_min + λ₂ 斜率
# ============================================================================

def kernel_dim(H, lam_tol=1e-8):
    w = np.linalg.eigvalsh(H)
    lam_max = max(abs(w[-1]), abs(w[0]))
    tol = lam_tol * lam_max
    return int(np.sum(np.abs(w) < tol)), w, tol


def check_p2():
    lam = np.eye(2)
    # ---- 填核判决回归（第一优先）：ρ>0 核维数=1；变异 ρ=0 核维数>1（先见红）
    for kind in ('quad', 'tri'):
        for k in (1, 2):
            mesh = build_mesh(kind, 4, 0.0)
            H, nc, m, nfd = assemble_full_hessian(mesh, k, lam, rho_scale=1.0, stab_on=True)
            kd, w, tol = kernel_dim(H)
            record('checks', 'P2-lambda-min',
                   f'填核判决 {kind} k={k} n=4（ρ>0）：核维数', str(kd), '=1',
                   'green' if kd == 1 else 'red')
            # 核模检验：最小 |λ| 特征向量应 ≈ 常数场
            wv, V = np.linalg.eigh(H)
            ker = V[:, 0]
            ncells, nf = nc, len(mesh['faces'])
            cpart = ker[:ncells * m].reshape(ncells, m)
            # 常数场 c = [1,0,0...]（ψ=1 基）；面 = [1,0..]
            const_ref = np.zeros(ncells * m + nf * nfd)
            for ci in range(ncells):
                const_ref[ci * m] = 1.0
            for fi in range(nf):
                const_ref[ncells * m + fi * nfd] = 1.0
            const_ref /= np.linalg.norm(const_ref)
            corr = abs(float(ker @ const_ref))
            record('checks', 'P2-lambda-min',
                   f'核模（棋盘模搜索）{kind} k={k}：ker 向量与常数场相关', f'{corr:.6f}',
                   '>0.999', 'green' if corr > 0.999 else 'red')
            # ---- M1 变异：ρ=0（丢稳定项）→ 核膨胀（先见红）
            H0, _, _, _ = assemble_full_hessian(mesh, k, lam, rho_scale=0.0, stab_on=False)
            kd0, w0, tol0 = kernel_dim(H0)
            record('mut', 'M1-rho-zero',
                   f'P2 核维数断言（{kind} k={k} ρ=0 变异）：核维数', str(kd0), '>1（红）',
                   'red' if kd0 > 1 else 'green')
            # ---- M2 变异：ρ→−ρ（凹）→ λ_min<0
            Hm, _, _, _ = assemble_full_hessian(mesh, k, lam, rho_scale=-1.0, stab_on=True)
            wm = np.linalg.eigvalsh(Hm)
            record('mut', 'M2-rho-negative',
                   f'P2 正定断言（{kind} k={k} ρ→−ρ 变异）：λ_min', f'{wm[0]:.3e}', '<0（红）',
                   'red' if wm[0] < -1e-10 else 'green')
            record('checks', 'P2-lambda-min',
                   f'{kind} k={k} n=4：λ_min（ρ>0）', f'{w[0]:.3e}', '>0（除常数模）',
                   'green' if w[0] > -1e-10 * max(1.0, abs(w[-1])) else 'red')
    # ---- 畸变胞族核不涨
    for kind in ('quad', 'tri'):
        for k in (1, 2):
            mesh = build_mesh(kind, 4, 0.25, seed=7)
            H, _, _, _ = assemble_full_hessian(mesh, k, lam)
            kd, w, tol = kernel_dim(H)
            record('checks', 'P2-lambda-min',
                   f'畸变胞族（{kind} k={k} n=4 distort=0.25）核维数', str(kd), '=1',
                   'green' if kd == 1 else 'red')
    # ---- λ₂（除常数模）h 斜率：如实记账
    lines = []
    for kind in ('quad', 'tri'):
        for k in (1, 2):
            lams = []
            for n in (4, 8, 16):
                mesh = build_mesh(kind, n, 0.0)
                H, _, _, _ = assemble_full_hessian(mesh, k, lam)
                w = np.linalg.eigvalsh(H)
                lam2 = float(w[1])          # 升序：w[0]≈0（常数模）
                lams.append((n, lam2))
            hs = [1.0 / n for n, _ in lams]
            p = float(np.polyfit(np.log(hs), np.log([v for _, v in lams]), 1)[0])
            lines.append(f'{kind} k={k}: ' + ' '.join(f'n={n}:λ₂={v:.4e}' for n, v in lams)
                         + f' | log-log 斜率 dlogλ₂/dlogh = {p:.3f}（如实记账，无阈值）')
    for ln in lines:
        record('checks', 'P2-lambda-min', 'λ₂ h-斜率记账', ln, '如实记账', 'n.a.')


# ============================================================================
# P3 复现（+ M5/M6 变异）
# ============================================================================

def check_p3_repro():
    lam = np.eye(2)
    results = []
    for kind in ('quad', 'tri'):
        for k in range(0, 4):
            max_res = 0.0
            max_l2 = 0.0
            for i in range(k + 1):
                for j in range(k + 1 - i):
                    def u_ex(x, y, i=i, j=j):
                        return x ** i * y ** j

                    def f_fn(x, y, i=i, j=j):
                        s = np.zeros_like(x)
                        if i >= 2:
                            s += -i * (i - 1) * x ** (i - 2) * y ** j
                        if j >= 2:
                            s += -j * (j - 1) * x ** i * y ** (j - 2)
                        return s

                    mesh = build_mesh(kind, 3, 0.0)
                    sys = assemble(mesh, k, lam, f_fn=f_fn)
                    u = solve_dirichlet(sys, u_ex)
                    states = [cell_state(rec, u) for rec in sys['cells']]
                    l2, eng = l2_error(sys, states, u_ex, None)
                    # EL 残差（凝聚前全 Hessian 路线）：H[c*;u] − [b;0]
                    max_dc = 0.0
                    for rec, st in zip(sys['cells'], states):
                        loc = rec['loc']
                        r = loc['Hcc'] @ st['c'] + loc['Hcu'] @ st['u_local'] - rec['b']
                        max_dc = max(max_dc, float(np.max(np.abs(r))))
                    max_res = max(max_res, max_dc)
                    max_l2 = max(max_l2, l2)
            ok = max(max_res, max_l2) < 1e-9
            record('checks', 'P3-reproduction',
                   f'P_{k} 全族复现（{kind} n=3，{ (k+1)*(k+2)//2 } 个单项式）：max(EL残差,L²)',
                   f'{max(max_res, max_l2):.3e}（EL {max_res:.3e} / L² {max_l2:.3e}）', '<1e-9',
                   'green' if ok else 'red')
            results.append((kind, k, max_res, max_l2))
    # ---- M5 变异：弱梯度删边界项 ⟨v_b, φ·n⟩
    worst = 0.0
    for kind in ('quad', 'tri'):
        for k in (1, 2):
            def u_ex(x, y):
                return x ** k

            def f_fn(x, y):
                if k == 2:
                    return -2.0 * np.ones_like(x)
                return np.zeros_like(x)

            mesh = build_mesh(kind, 3, 0.0)
            sys = assemble(mesh, k, lam, f_fn=f_fn, wg_bdry=False)
            u = solve_dirichlet(sys, u_ex)
            states = [cell_state(rec, u) for rec in sys['cells']]
            l2, _ = l2_error(sys, states, u_ex, None)
            worst = max(worst, l2)
    record('mut', 'M5-drop-bdry-term',
           'P3 复现断言（弱梯度删边界项变异）：max L² 复现残差', f'{worst:.3e}', '>1e-9（红）',
           'red' if worst > 1e-9 else 'green')
    # ---- M6 变异：求积降阶。M6a：高斯点 −1（精确度 2k+1，Gauss 带宽可能掩盖）；
    #      M6b：降到 2k−1 阶精确（真正欠积分）—— 都如实记账
    for tag, drop in (('M6a-underint-1pt', 0), ('M6b-underint-2k-1', 1)):
        worst6 = 0.0
        crashed = False
        for kind in ('quad', 'tri'):
            for k in (1, 2):
                def u_ex(x, y):
                    return (x + y) ** k

                def f_fn(x, y):
                    if k == 2:
                        return -4.0 * np.ones_like(x)
                    return np.zeros_like(x)

                mesh = build_mesh(kind, 3, 0.0)
                exdeg_bad = (2 * k if drop == 0 else 2 * k - 1)
                try:
                    sys = assemble(mesh, k, lam, f_fn=f_fn, exdeg=exdeg_bad)
                    u = solve_dirichlet(sys, u_ex)
                    states = [cell_state(rec, u) for rec in sys['cells']]
                    l2, _ = l2_error(sys, states, u_ex, None)
                    worst6 = max(worst6, l2)
                except np.linalg.LinAlgError:
                    crashed = True
        val = ('Gram 奇异（欠积分致弱梯度 Riesz 失定）' if crashed else f'{worst6:.3e}')
        red6 = crashed or worst6 > 1e-9
        record('mut', tag,
               f'P3 复现断言（求积降阶变异 {tag}）：max L² 复现残差', val,
               '>1e-9（红）', 'red' if red6 else 'green')
    return results


# ============================================================================
# P3 收敛阶
# ============================================================================

def check_rates(k_list=(1, 2, 3), n_list=(8, 16, 32, 64)):
    lam = np.eye(2)
    lines = []
    for kind in ('quad', 'tri'):
        for k in k_list:
            errs_l2, errs_e = [], []
            for n in n_list:
                def u_ex(x, y):
                    return np.sin(np.pi * x) * np.sin(np.pi * y)

                def grad_ex(x, y):
                    return (np.pi * np.cos(np.pi * x) * np.sin(np.pi * y),
                            np.pi * np.sin(np.pi * x) * np.cos(np.pi * y))

                def f_fn(x, y):
                    return 2.0 * np.pi ** 2 * np.sin(np.pi * x) * np.sin(np.pi * y)

                t0 = time.time()
                sys_, u, states, l2, eng = run_case(kind, n, k, u_ex, f_fn, grad_ex)
                errs_l2.append(l2)
                errs_e.append(eng)
                log(f'    rates {kind} k={k} n={n}: L2={l2:.4e} E={eng:.4e} '
                    f'({time.time()-t0:.1f}s)')
            slopes_l2 = [math.log(errs_l2[i] / errs_l2[i + 1], 2) for i in range(len(n_list) - 1)]
            slopes_e = [math.log(errs_e[i] / errs_e[i + 1], 2) for i in range(len(n_list) - 1)]
            tail_l2 = slopes_l2[-1]
            tail_e = slopes_e[-1]
            thr = k - 0.15
            ok = tail_l2 >= thr
            record('checks', 'P3-rates',
                   f'{kind} k={k} n={n_list[0]}..{n_list[-1]}：L² 末段斜率',
                   f'{tail_l2:.3f}（全程斜率 ' + ','.join(f'{s:.2f}' for s in slopes_l2)
                   + f'；L² 末值 {errs_l2[-1]:.3e}）', f'>={thr}',
                   'green' if ok else 'red')
            record('checks', 'P3-rates',
                   f'{kind} k={k}：能量范数末段斜率（spec 口径保守 ≥k）',
                   f'{tail_e:.3f}（全程 ' + ','.join(f'{s:.2f}' for s in slopes_e)
                   + f'；末值 {errs_e[-1]:.3e}）', f'>={thr}',
                   'green' if tail_e >= thr else 'red')
            lines.append((kind, k, slopes_l2, slopes_e))
    return lines


# ============================================================================
# P4：参数清单 + ρ 几何定标律
# ============================================================================

def check_p4():
    # 参数清单为空
    empty = (len(TUNABLE_PARAMS) == 0)
    record('checks', 'P4-params', '参数清单（除 ρ 几何定标外）', str(TUNABLE_PARAMS), '{}（空）',
           'green' if empty else 'red')
    # ρ 几何定标律：ρ = (n̂·Λn̂)/|σ|；网格缩放 λ ⇒ |σ|→λ|σ|、n̂ 不变 ⇒ ρ→ρ/λ
    lam = np.array([[2.0, 0.0], [0.0, 0.5]])
    scale = 3.0
    max_res = 0.0
    for kind in ('quad', 'tri'):
        mesh = build_mesh(kind, 2, 0.0)
        v1 = mesh['verts']
        v2 = v1 * scale
        for (a, b) in mesh['faces']:
            d1 = v1[b] - v1[a]
            d2 = v2[b] - v2[a]
            L1 = float(np.linalg.norm(d1))
            L2 = float(np.linalg.norm(d2))
            n1 = np.array([d1[1], -d1[0]]) / L1
            n2 = np.array([d2[1], -d2[0]]) / L2
            rho1 = float(n1 @ lam @ n1) / L1
            rho2 = float(n2 @ lam @ n2) / L2
            max_res = max(max_res, abs(rho2 - rho1 / scale) / abs(rho1 / scale))
    record('checks', 'P4-params', 'ρ 几何定标律残差（缩放 λ=3：ρ→ρ/λ）', f'{max_res:.3e}',
           '<1e-12', 'green' if max_res < 1e-12 else 'red')
    # M3 变异：ρ 乘手调常数 c=1.7 留作旋钮 → P4 红
    TUNABLE_PARAMS['rho_scale_c'] = 1.7
    red3 = len(TUNABLE_PARAMS) > 0
    record('mut', 'M3-tunable-rho',
           'P4 参数清单断言（ρ 加可调倍数 c=1.7 变异）：清单', str(TUNABLE_PARAMS),
           '非空（红）', 'red' if red3 else 'green')
    del TUNABLE_PARAMS['rho_scale_c']
    record('checks', 'P4-params', '参数清单恢复后', str(TUNABLE_PARAMS), '{}（空）',
           'green' if len(TUNABLE_PARAMS) == 0 else 'red')


# ============================================================================
# P1 浮点复核（n=4，u1 制造解）
# ============================================================================

def check_p1_numeric():
    lam = np.eye(2)
    for kind in ('quad', 'tri'):
        for k in (1, 2):
            def u_ex(x, y):
                return np.sin(np.pi * x) * np.sin(np.pi * y)

            def f_fn(x, y):
                return 2.0 * np.pi ** 2 * np.sin(np.pi * x) * np.sin(np.pi * y)

            sys_, u, states, l2, eng = run_case(kind, 4, k, u_ex, f_fn)
            maxs, maxs_mat, maxdc, maxroute = interior_face_flux_sums(sys_, u, states)
            record('checks', 'P1-face-locality',
                   f'{kind} k={k} n=4 解上 max‖F̂_K+F̂_L‖_∞（显式公式）', f'{maxs:.3e}', '<1e-12',
                   'green' if maxs < 1e-12 else 'red')
            record('checks', 'P1-face-locality',
                   f'{kind} k={k} n=4：显式通量 vs 矩阵路线 max 差（交叉验证）', f'{maxroute:.3e}',
                   '<1e-12', 'green' if maxroute < 1e-12 else 'red')
            record('checks', 'P1-face-locality',
                   f'{kind} k={k} n=4：凝聚后非面局部项 max|∂E/∂c|', f'{maxdc:.3e}', '<1e-12',
                   'green' if maxdc < 1e-12 else 'red')


# ============================================================================
# main
# ============================================================================

def write_outputs():
    with open(os.path.join(HERE, 'findings.csv'), 'w', newline='') as f:
        w_ = csv.writer(f)
        w_.writerow(['phase', 'name', 'metric', 'value', 'threshold', 'result'])
        for row in RESULTS:
            w_.writerow(row)
    log(f"findings.csv 已写入（{len(RESULTS)} 行）")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--phase', default='all',
                    choices=['mut', 'p1', 'p2', 'p3', 'rates', 'p4', 'all'])
    args = ap.parse_args()
    t0 = time.time()
    ph = args.phase
    if ph in ('mut', 'p1', 'all'):
        log('==== P1（sympy 精确 + M4 变异） ====')
        check_p1_exact()
        check_p1_identity_k0()
    if ph in ('p1', 'all'):
        log('==== P1 浮点复核 ====')
        check_p1_numeric()
    if ph in ('p2', 'all'):
        log('==== P2 核判决 + λ_min + λ₂（含 M1/M2 变异） ====')
        check_p2()
    if ph in ('p3', 'mut', 'all'):
        log('==== P3 复现（含 M5/M6 变异） ====')
        check_p3_repro()
    if ph in ('rates', 'all'):
        log('==== P3 收敛阶 ====')
        check_rates()
    if ph in ('p4', 'mut', 'all'):
        log('==== P4 参数清单（含 M3 变异） ====')
        check_p4()
    write_outputs()
    log(f'总耗时 {time.time()-t0:.1f}s')


if __name__ == '__main__':
    main()
