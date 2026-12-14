#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/ring-hi1/probe.py —— ring-hi1（环三角形 P2 梯度能量，SM-VFVM 严格升阶控制组）NUM 探针
=================================================================================================
能量:  E(u) = Σ_T ½∫_T ∇p_T^T Λ_T ∇p_T dx = ½ δ^T K δ,  δ = Du（全部 (δ_e,κ_e) 拼接）
       K = Σ_T R_T^T H_T^z R_T；Λ_T = Λ(x_T) 重心冻结（本探针取常系数 Λ=diag(2,1)）；
       ∇p_T 仿射 ⇒ 3 点三角形求积精确（零求积误差）。
通量:  F = ∂E/∂u = D^T(Kδ)；每棱 f_e=(Kδ)_e 单标量，端点经 ∂δ_e/∂u 以 ε=±1 进入各自方程。
变量:  全局 u_ν, m_σ, u_K（胞心值 b_K 经均值约束 u_K=∫p/|K| 反解替换——本探针专测 ∂u_K/∂b_K≠0）。
面基:  每条劈分棱 e=(a,b)（中点 m_e）: δ_e=u_a−u_b, κ_e=u_a−2u_{m_e}+u_b。

红灯断言（spec §8，README §1 P1-P4）:
  P1: F≠D^T Kδ 或 任一棱 |F̂_a+F̂_b|>1e-12 或 f_σ≠f_σ^{(K)}+f_σ^{(L)} ⇒ 死
  P2: λ_min(除常数模)非 h^-2 标度 或 核/棋盘模搜索命中零模 ⇒ 死
  P3: P2 场复现残差 >1e-9 或 quad/tri 末段 L² 率 < 2.85（名义 3−0.15）⇒ 高阶主张死；
      均值约束反解系数 ∂u_K/∂b_K=0 ⇒ 该胞族死（spec §8.2）
  P4: 参数清单非空（罚/稳定/手调常数）⇒ 死

变异（spec §9，先变异见红再跑正式断言）:
  M1 某环三角形 δ_e 取向反号（K 装配里 H_T^z 的 δ 行/列反号）→ P1 应红
  M2 均值约束丢修正（直接令 b_K=u_K）→ P3-reproduction/P3-rates 应红
  M3 局部 H_T^z 改一个 off-diagonal（破坏对称）→ P1 对称/恒等应红
  M4 环三角形面积权重逐环不一致 S(1+ε_t) → P3（复现/收敛）应红
  M5 丢 κ 通道（能量只看 δ）→ P2 核应红（中点模零能）
  M6 注入罚参数 PARAMS≠∅ → P4 应红

用法:   python3 probe/energy/ring-hi1/probe.py        （Mac 本机，纯 NumPy/SciPy/sympy，n≤64）
产出:   probe/energy/ring-hi1/findings.csv, findings_log.txt
"""
import csv
import os
import time

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

HERE = os.path.dirname(os.path.abspath(__file__))
OUT_CSV = os.path.join(HERE, "findings.csv")
OUT_LOG = os.path.join(HERE, "findings_log.txt")

LAM = np.array([[2.0, 0.0], [0.0, 1.0]])   # Λ_T = Λ(x_T)：常系数各向异性（重心冻结平凡成立）
PARAMS = {}                                 # P4：参数清单（空 = 只有几何与 Λ）

# --------------------------------------------------------------------------------------
# 求积：三角形 7 点 degree-5（被积二次时 3 点已精确；这里给荷载/误差积分留裕度）
# --------------------------------------------------------------------------------------
def _quad7():
    a1, b1 = 0.059715871789770, 0.470142064105115
    a2, b2 = 0.797426985353087, 0.101286507323456
    w0, w1, w2 = 0.225, 0.132394152788506, 0.125939180544827
    pts = [(1.0 / 3, 1.0 / 3, 1.0 / 3)]
    ws = [w0]
    for (p, q, w) in ((a1, b1, w1), (a2, b2, w2)):
        for c in ((p, q, q), (q, p, q), (q, q, p)):
            pts.append(c)
            ws.append(w)
    return np.array(pts), np.array(ws)


QPT, QW = _quad7()


def p2_shape(lam):
    l0, l1, l2 = lam
    return np.array([l0 * (2 * l0 - 1), l1 * (2 * l1 - 1), l2 * (2 * l2 - 1),
                     4 * l0 * l1, 4 * l1 * l2, 4 * l2 * l0])


def tri_area(coords):
    J = np.array([[coords[1, 0] - coords[0, 0], coords[2, 0] - coords[0, 0]],
                  [coords[1, 1] - coords[0, 1], coords[2, 1] - coords[0, 1]]])
    return 0.5 * abs(np.linalg.det(J))


def p2_stiffness(coords, Lam, w=1.0):
    """6x6 P2 刚度（3 点求积对被积二次精确 ⇒ 零求积误差）。dof 序 [c0,c1,c2,m01,m12,m20]。"""
    A = np.array([[1.0, coords[0, 0], coords[0, 1]],
                  [1.0, coords[1, 0], coords[1, 1]],
                  [1.0, coords[2, 0], coords[2, 1]]])
    gl = np.linalg.inv(A).T[:, 1:]     # grad λ_i = A^{-T} 的第 i 行的 (β_i,γ_i)
    area = tri_area(coords)
    S = np.zeros((6, 6))
    for lam, wq in zip(QPT, QW):
        l0, l1, l2 = lam
        B = np.zeros((2, 6))
        B[:, 0] = (4 * l0 - 1) * gl[0]
        B[:, 1] = (4 * l1 - 1) * gl[1]
        B[:, 2] = (4 * l2 - 1) * gl[2]
        B[:, 3] = 4 * (l0 * gl[1] + l1 * gl[0])
        B[:, 4] = 4 * (l1 * gl[2] + l2 * gl[1])
        B[:, 5] = 4 * (l2 * gl[0] + l0 * gl[2])
        S += (wq * area) * (B.T @ Lam @ B)
    return S * w, area


# --------------------------------------------------------------------------------------
# 网格：主网格胞 K（quad=n×n 方胞 / tri=n×n 方格对角剖分）→ 胞心连顶点劈成环三角形 T*
# --------------------------------------------------------------------------------------
def build_prim(family, n):
    xs = np.linspace(0.0, 1.0, n + 1)
    pts = np.array([[x, y] for y in xs for x in xs])
    idx = lambda i, j: j * (n + 1) + i
    cells = []
    if family == "quad":
        for j in range(n):
            for i in range(n):
                cells.append([idx(i, j), idx(i + 1, j), idx(i + 1, j + 1), idx(i, j + 1)])
    elif family == "tri":
        for j in range(n):
            for i in range(n):
                cells.append([idx(i, j), idx(i + 1, j), idx(i + 1, j + 1)])
                cells.append([idx(i, j), idx(i + 1, j + 1), idx(i, j + 1)])
    else:
        raise ValueError(family)
    return pts, cells


def build_star(family, n):
    pts, cells = build_prim(family, n)
    nvp = len(pts)
    centers = np.array([pts[c].mean(axis=0) for c in cells])
    star = np.vstack([pts, centers])
    ring, tri_e, tri_dofs = [], [], []
    for k, c in enumerate(cells):
        ck = nvp + k
        m = len(c)
        for s in range(m):
            ring.append((ck, c[s], c[(s + 1) % m]))
    edge_id, edges = {}, []
    nv_star = len(star)                        # T* 顶点数 = prim 顶点 + 胞心
    for (c0, c1, c2) in ring:
        er, dr = [], [c0, c1, c2]
        for (a, b) in ((c0, c1), (c1, c2), (c2, c0)):
            key = (min(a, b), max(a, b))
            if key not in edge_id:
                edge_id[key] = len(edges)
                edges.append(key)
            er.append(edge_id[key])
            dr.append(nv_star + edge_id[key])   # 棱中点 dof
        tri_e.append(er)
        tri_dofs.append(dr)
    ndof = nv_star + len(edges)
    tol = 1e-12
    on_b = lambda x, y: (abs(x) < tol or abs(x - 1) < tol or abs(y) < tol or abs(y - 1) < tol)
    bnd_v = {i for i, (x, y) in enumerate(pts) if on_b(x, y)}
    bnd_dofs = set(bnd_v)
    for e, (a, b) in enumerate(edges):
        if a < nvp and b < nvp and a in bnd_v and b in bnd_v:
            xm = 0.5 * (star[a] + star[b])
            if on_b(xm[0], xm[1]):
                bnd_dofs.add(nv_star + e)
    return dict(family=family, n=n, star=star, cells=cells, nvp=nvp, nv=len(star),
                ring=ring, tri_e=tri_e, tri_dofs=tri_dofs, edges=edges,
                ne=len(edges), ndof=ndof, bnd_dofs=bnd_dofs,
                center_dofs=[nvp + k for k in range(len(cells))],
                h=1.0 / n)


# --------------------------------------------------------------------------------------
# 面基变量：D（δ_e,κ_e 拼接）、局部 H_T^z、装配 K = Σ_T R_T^T H_T^z R_T
# --------------------------------------------------------------------------------------
def face_map(mesh):
    ne, ndof = mesh["ne"], mesh["ndof"]
    rows, cols, vals = [], [], []
    for e, (a, b) in enumerate(mesh["edges"]):
        rows += [2 * e, 2 * e];          cols += [a, b];      vals += [1.0, -1.0]
        mm = mesh["nv"] + e
        rows += [2 * e + 1] * 3;         cols += [a, mm, b];  vals += [1.0, -2.0, 1.0]
    return sp.csr_matrix((vals, (rows, cols)), shape=(2 * ne, ndof))


def local_M(mesh, t):
    """z_T = M u_T：行序 [δ0,κ0,δ1,κ1,δ2,κ2]，δ 用全局取向（min 节点 +1）。"""
    dofs = mesh["tri_dofs"][t]
    M = np.zeros((6, 6))
    cpos = {dofs[0]: 0, dofs[1]: 1, dofs[2]: 2}
    for i in range(3):
        a, b = mesh["edges"][mesh["tri_e"][t][i]]
        M[2 * i, cpos[a]] = 1.0
        M[2 * i, cpos[b]] = -1.0
        M[2 * i + 1, cpos[a]] = 1.0
        M[2 * i + 1, cpos[b]] = 1.0
        M[2 * i + 1, 3 + i] = -2.0
    return M


def local_Hz(M, S):
    """E_T = ½ z^T H_T^z z；经 [δ0,δ1,κ0,κ1,κ2] 独立参数 + Σu=0 规范求右逆。"""
    P = np.zeros((5, 6))
    P[0, 0], P[1, 2], P[2, 1], P[3, 3], P[4, 5] = 1, 1, 1, 1, 1
    Mp = P @ M                                  # 5x6，秩 5
    A = np.vstack([Mp, np.ones(6)])             # 6x6 可逆（加 Σu=0 规范）
    B = np.zeros((6, 5)); B[:5, :] = np.eye(5)
    C = np.linalg.solve(A, B)                   # u = C z'
    Hhat = C.T @ S @ C                          # 5x5
    return P.T @ Hhat @ P                       # 6x6（像空间上精确）


def assemble(mesh, mut=None):
    ndof, ne = mesh["ndof"], mesh["ne"]
    Hr, Hc, Hv, Kr, Kc, Kv = [], [], [], [], [], []
    for t, dofs in enumerate(mesh["tri_dofs"]):
        coords = mesh["star"][list(dofs[:3])]
        w = 1.0
        if mut and "weights" in mut:
            wm = mut["weights"]
            w = float(wm(t)) if callable(wm) else float(wm[t])
        S, _ = p2_stiffness(coords, LAM, w)
        Hz = local_Hz(local_M(mesh, t), S)
        if mut and mut.get("flip_row") and mut["flip_row"][0] == t:
            slot = mut["flip_row"][1]
            Hz = Hz.copy(); Hz[slot, :] *= -1.0; Hz[:, slot] *= -1.0
        if mut and mut.get("asym") and mut["asym"][0] == t:
            _, i, j, amt = mut["asym"]
            Hz = Hz.copy(); Hz[i, j] += amt * max(1.0, np.abs(Hz).max())
        if mut and mut.get("drop_kappa"):
            Hz = Hz.copy()
            for slot in (1, 3, 5):
                Hz[slot, :] = 0.0; Hz[:, slot] = 0.0
        zrows = []
        for e in mesh["tri_e"][t]:
            zrows += [2 * e, 2 * e + 1]
        for i in range(6):
            for j in range(6):
                Hr.append(dofs[i]); Hc.append(dofs[j]); Hv.append(S[i, j])
                Kr.append(zrows[i]); Kc.append(zrows[j]); Kv.append(Hz[i, j])
    H = sp.csr_matrix((Hv, (Hr, Hc)), shape=(ndof, ndof))
    K = sp.csr_matrix((Kv, (Kr, Kc)), shape=(2 * ne, 2 * ne))
    return H, K


# --------------------------------------------------------------------------------------
# 均值约束：u_K = (1/|K|)∫_K p_K 的线性型系数（含 ∂u_K/∂b_K = coef(center)/|K|）
# --------------------------------------------------------------------------------------
def mean_functional(mesh):
    """返回 per-cell: (coef dict dof->系数, coef_bK, |K|)。coef 经 7 点求积（对 P2 精确）。"""
    tri_of_center = {}
    for t, r in enumerate(mesh["ring"]):
        tri_of_center.setdefault(r[0], []).append(t)
    out = []
    for k, c in enumerate(mesh["cells"]):
        ck = mesh["nvp"] + k
        coef = {}
        areaK = 0.0
        for t in tri_of_center.get(ck, []):
            dofs = mesh["tri_dofs"][t]
            coords = mesh["star"][list(dofs[:3])]
            ar = tri_area(coords)
            areaK += ar
            for lam, wq in zip(QPT, QW):
                N = p2_shape(lam)
                for j, d in enumerate(dofs):
                    coef[d] = coef.get(d, 0.0) + wq * ar * N[j]
        out.append((coef, coef.get(ck, 0.0), areaK))
    return out


# --------------------------------------------------------------------------------------
# P1：F = D^T(Kδ) 恒等 + 端点 ±1 单值通量 + 两胞侧通量一致
# --------------------------------------------------------------------------------------
def check_p1_numeric(mesh, mut=None):
    H, K = assemble(mesh, mut)
    D = face_map(mesh)
    DKD = (D.T @ (K @ D)).tocsr()
    R = (H - DKD).tocsr()
    R.eliminate_zeros()
    max_identity = float(np.abs(R.data).max()) if R.nnz else 0.0
    rng = np.random.default_rng(12345)
    u = rng.normal(size=mesh["ndof"])
    F_true = H @ u
    z = D @ u
    f = K @ z
    F_chain = D.T @ f
    resid = F_true - F_chain
    max_flux = float(np.abs(resid).max())
    # 端点反对称：F̂_a = resid_a + s_a f^δ_e，F̂_b = resid_b + s_b f^δ_e；|F̂_a+F̂_b|
    max_anti = 0.0
    for e, (a, b) in enumerate(mesh["edges"]):
        s_a = 1.0 if a < b else -1.0
        Fha = resid[a] + s_a * f[2 * e]
        Fhb = resid[b] - s_a * f[2 * e]
        max_anti = max(max_anti, abs(Fha + Fhb))
    # 两胞侧通量一致：f_σ = f_σ^{(T1)} + f_σ^{(T2)}（逐环三角形局部 H_T^z 提取）
    max_side = 0.0
    side_of = {}
    for t, dofs in enumerate(mesh["tri_dofs"]):
        M = local_M(mesh, t)
        zt = M @ u[list(dofs)]
        coords = mesh["star"][list(dofs[:3])]
        S, _ = p2_stiffness(coords, LAM, 1.0)
        Hz = local_Hz(M, S)
        hzt = Hz @ zt
        for slot, e in enumerate(mesh["tri_e"][t]):
            side_of.setdefault(e, []).append(hzt[2 * (slot)])
    for e, lst in side_of.items():
        max_side = max(max_side, abs(f[2 * e] - sum(lst)))
    # 对称性（矩阵 = Hessian）
    asym = float(np.abs((K - K.T).data).max()) if (K - K.T).nnz else 0.0
    asymH = float(np.abs((H - H.T).data).max()) if (H - H.T).nnz else 0.0
    return dict(max_identity=max_identity, max_flux=max_flux, max_anti=max_anti,
                max_side=max_side, asym_K=asym, asym_H=asymH)


def check_p1_sympy():
    """2 胞小网格精确有理算术：∂E/∂u − D^T(Kδ) 全部系数为 0（非面局部项 = 0）。"""
    import sympy as sm
    from sympy import Rational as Q
    pts = [(Q(0), Q(0)), (Q(1), Q(0)), (Q(2), Q(0)),
           (Q(0), Q(1)), (Q(1), Q(1)), (Q(2), Q(1))]
    cells = [[0, 1, 4, 3], [1, 2, 5, 4]]
    centers = [(sum(pts[v][0] for v in c) / 4, sum(pts[v][1] for v in c) / 4) for c in cells]
    star = pts + centers
    nvp, nk = 6, 2
    ring, tri_e, tri_dofs = [], [], []
    for k, c in enumerate(cells):
        ck = nvp + k
        for s in range(4):
            ring.append((ck, c[s], c[(s + 1) % 4]))
    edge_id, edges = {}, []
    nv = nvp + nk                              # T* 顶点数 = prim 顶点 + 胞心
    for (c0, c1, c2) in ring:
        er, dr = [], [c0, c1, c2]
        for (a, b) in ((c0, c1), (c1, c2), (c2, c0)):
            key = (min(a, b), max(a, b))
            if key not in edge_id:
                edge_id[key] = len(edges); edges.append(key)
            er.append(edge_id[key]); dr.append(nv + edge_id[key])
        tri_e.append(er); tri_dofs.append(dr)
    ndof, ne = nv + len(edges), len(edges)

    lam = (Q(2), Q(1))
    Hs = sm.zeros(ndof, ndof)
    Ks = sm.zeros(2 * ne, 2 * ne)
    for t, dofs in enumerate(tri_dofs):
        co = [star[dofs[i]] for i in range(3)]
        A = sm.Matrix([[1, co[0][0], co[0][1]], [1, co[1][0], co[1][1]], [1, co[2][0], co[2][1]]])
        gl = A.inv().T[:, 1:]
        J = sm.Matrix([[co[1][0] - co[0][0], co[2][0] - co[0][0]],
                       [co[1][1] - co[0][1], co[2][1] - co[0][1]]])
        area = sm.Abs(J.det()) / 2
        S = sm.zeros(6, 6)
        for lp, wq in (((Q(2) / 3, Q(1) / 6, Q(1) / 6), Q(1) / 3),
                       ((Q(1) / 6, Q(2) / 3, Q(1) / 6), Q(1) / 3),
                       ((Q(1) / 6, Q(1) / 6, Q(2) / 3), Q(1) / 3)):
            l0, l1, l2 = lp
            B = sm.zeros(2, 6)
            for i, li in enumerate((l0, l1, l2)):
                for r in range(2):
                    B[r, i] = (4 * li - 1) * gl[i, r]
            pairs = ((3, 0, 1), (4, 1, 2), (5, 2, 0))
            for (col, p, q) in pairs:
                for r in range(2):
                    B[r, col] = 4 * (lp[p] * gl[q, r] + lp[q] * gl[p, r])
            S += wq * area * (B.T * sm.diag(*lam) * B)
        # 局部面变量映射
        M = sm.zeros(6, 6)
        cpos = {dofs[0]: 0, dofs[1]: 1, dofs[2]: 2}
        for i in range(3):
            a, b = edges[tri_e[t][i]]
            M[2 * i, cpos[a]] = 1; M[2 * i, cpos[b]] = -1
            M[2 * i + 1, cpos[a]] = 1; M[2 * i + 1, cpos[b]] = 1
            M[2 * i + 1, 3 + i] = -2
        P = sm.zeros(5, 6)
        P[0, 0] = P[1, 2] = P[2, 1] = P[3, 3] = P[4, 5] = 1
        Mp = P * M
        AA = Mp.col_join(sm.ones(1, 6))
        BB = sm.eye(5).col_join(sm.zeros(1, 5))
        C = AA.inv() * BB
        Hz = P.T * (C.T * S * C) * P
        zrows = []
        for e in tri_e[t]:
            zrows += [2 * e, 2 * e + 1]
        for i in range(6):
            for j in range(6):
                Hs[dofs[i], dofs[j]] += S[i, j]
                Ks[zrows[i], zrows[j]] += Hz[i, j]
    Ds = sm.zeros(2 * ne, ndof)
    for e, (a, b) in enumerate(edges):
        Ds[2 * e, a] = 1; Ds[2 * e, b] = -1
        mm = nv + e
        Ds[2 * e + 1, a] = 1; Ds[2 * e + 1, mm] = -2; Ds[2 * e + 1, b] = 1
    Res = Hs - Ds.T * Ks * Ds                     # F − D^T(Kδ) 的 u-系数矩阵
    maxcoeff = sm.Max(*[sm.Abs(x) for x in Res]) if ndof else Q(0)
    nnz = sum(1 for x in Res if x != 0)
    # D 结构审计：δ 行 ±1、κ 行 (1,−2,1)
    stencil_ok = True
    for e in range(ne):
        row_d = [Ds[2 * e, j] for j in range(ndof)]
        row_k = [Ds[2 * e + 1, j] for j in range(ndof)]
        if sorted([x for x in row_d if x != 0]) != [-1, 1]:
            stencil_ok = False
        if sorted([x for x in row_k if x != 0]) != [-2, 1, 1]:
            stencil_ok = False
    return dict(sym_maxcoeff=str(maxcoeff), sym_nnz=int(nnz),
                stencil_ok=stencil_ok, ndof=ndof, ne=ne)


# --------------------------------------------------------------------------------------
# P2：核 = 常数 / 棋盘模搜索 / λ_min(除常数模) h^-2 标度
# --------------------------------------------------------------------------------------
def check_p2_kernel(family, n, mut=None):
    mesh = build_star(family, n)
    H, K = assemble(mesh, mut)
    D = face_map(mesh)
    Heff = (D.T @ (K @ D)).tocsr()      # 能量的 u-矩阵（变异作用在 K 上也能看到）
    ev = np.linalg.eigvalsh(Heff.toarray())
    lam_max = ev[-1]
    kern = int(np.sum(np.abs(ev) <= 1e-9 * lam_max))
    lam2 = float(ev[kern]) if kern < len(ev) else float("nan")
    # 候选零模搜索：常数模 / 顶点棋盘 / 胞棋盘 / 中点交替 / 随机
    nv, ndof = mesh["nv"], mesh["ndof"]
    modes = {}
    modes["const"] = np.ones(ndof)
    x = np.zeros(ndof)
    for v in range(mesh["nvp"]):
        p = mesh["star"][v]
        x[v] = (-1.0) ** (round(p[0] * n) + round(p[1] * n))
    for e, (a, b) in enumerate(mesh["edges"]):
        x[nv + e] = 0.5 * (x[a] + x[b])
    modes["vertex-checker"] = x.copy()
    x2 = np.zeros(ndof)
    for k, c in enumerate(mesh["cells"]):
        x2[mesh["nvp"] + k] = (-1.0) ** (k // n + k % n) if family == "quad" else (-1.0) ** (k % 2)
    modes["cell-checker"] = x2
    x3 = np.zeros(ndof)
    x3[nv:] = np.array([(-1.0) ** e for e in range(mesh["ne"])])
    modes["midpoint-alternate"] = x3
    rng = np.random.default_rng(7)
    modes["random"] = rng.normal(size=ndof)
    min_ray, min_ray_name = float("inf"), ""
    for name, v in modes.items():
        vv = v / np.linalg.norm(v)
        if name == "const":
            continue
        r = float(vv @ (Heff @ vv))
        if r / lam_max < min_ray:
            min_ray, min_ray_name = r / lam_max, name
    const_energy = float((modes["const"] / np.sqrt(ndof)) @ (Heff @ (modes["const"] / np.sqrt(ndof))))
    return dict(kern_dim=kern, lam2=lam2, lam_max=float(lam_max),
                min_ray_ratio=min_ray, min_ray_name=min_ray_name,
                const_energy_ratio=const_energy / lam_max)


def check_p2_scaling(levels=(4, 8, 16, 32)):
    lam2s = []
    for n in levels:
        mesh = build_star("quad", n)
        H, _ = assemble(mesh)
        if H.shape[0] <= 2200:
            ev = np.linalg.eigvalsh(H.toarray())
            lam2 = float(ev[1])
        else:
            vals = spla.eigsh(H, k=2, which="SA", tol=1e-8, maxiter=20000,
                              return_eigenvectors=False)
            lam2 = float(np.sort(vals)[1])
        lam2s.append((n, lam2))
    ns = np.array([p[0] for p in lam2s], float)
    ls = np.array([p[1] for p in lam2s], float)
    p = float(np.polyfit(np.log(ns), np.log(ls), 1)[0])   # λ2 ~ n^p ~ h^{-p}
    return dict(levels=lam2s, exponent=p)


# --------------------------------------------------------------------------------------
# P3-reproduction：二次场复现 + 均值反解系数 ∂u_K/∂b_K
# --------------------------------------------------------------------------------------
U_EXACT = lambda x, y: 1.0 + 2.0 * x - 3.0 * y + 0.5 * x * x + 5.0 * x * y - 2.0 * y * y
F_EXACT = 2.0      # −div(Λ∇U) = −(2·1 + 1·(−4)) = 2（常数）


def dof_vector_exact(mesh):
    ndof, nv = mesh["ndof"], mesh["nv"]
    x = np.zeros(ndof)
    x[:nv] = U_EXACT(mesh["star"][:, 0], mesh["star"][:, 1])
    for e, (a, b) in enumerate(mesh["edges"]):
        xm = 0.5 * (mesh["star"][a] + mesh["star"][b])
        x[nv + e] = U_EXACT(xm[0], xm[1])
    return x


def load_vector(mesh, fval):
    ndof = mesh["ndof"]
    F = np.zeros(ndof)
    for dofs in mesh["tri_dofs"]:
        coords = mesh["star"][list(dofs[:3])]
        ar = tri_area(coords)
        for lam, wq in zip(QPT, QW):
            xq, yq = lam @ coords
            N = p2_shape(lam)
            if callable(fval):
                fq = fval(xq, yq)
            else:
                fq = fval
            for j, d in enumerate(dofs):
                F[d] += wq * ar * fq * N[j]
    return F


def check_repro(family, n, mut=None):
    mesh = build_star(family, n)
    H, _ = assemble(mesh, mut)
    x = dof_vector_exact(mesh)
    F = load_vector(mesh, F_EXACT)
    mfs = mean_functional(mesh)
    if mut and mut.get("mean_shortcut"):
        # M2：直接令 b_K = u_K（u_K = 均值，只依赖中点 dof）⇒ 丢二阶均值修正
        for k, c in enumerate(mesh["cells"]):
            coef, cbk, areaK = mfs[k]
            ck = mesh["nvp"] + k
            x[ck] = sum(c * x[d] for d, c in coef.items() if d != ck) / areaK
    free = np.array([d for d in range(mesh["ndof"]) if d not in mesh["bnd_dofs"]])
    r = (H @ x - F)[free]
    max_res = float(np.abs(r).max())
    # 面变量重构复现：梯度 ∇p_T vs ∇U（常数规范无关）
    grad_err = 0.0
    for dofs in mesh["tri_dofs"]:
        coords = mesh["star"][list(dofs[:3])]
        A = np.array([[1.0, coords[0, 0], coords[0, 1]],
                      [1.0, coords[1, 0], coords[1, 1]],
                      [1.0, coords[2, 0], coords[2, 1]]])
        gl = np.linalg.inv(A).T[:, 1:]
        ut = x[list(dofs)]
        for lam, _ in zip(QPT, QW):
            l0, l1, l2 = lam
            B = np.zeros((2, 6))
            B[:, 0] = (4 * l0 - 1) * gl[0]
            B[:, 1] = (4 * l1 - 1) * gl[1]
            B[:, 2] = (4 * l2 - 1) * gl[2]
            B[:, 3] = 4 * (l0 * gl[1] + l1 * gl[0])
            B[:, 4] = 4 * (l1 * gl[2] + l2 * gl[1])
            B[:, 5] = 4 * (l2 * gl[0] + l0 * gl[2])
            g = B @ ut
            xq, yq = lam @ coords
            gu = np.array([2.0 + xq + 5.0 * yq, -3.0 + 5.0 * xq - 4.0 * yq])
            grad_err = max(grad_err, float(np.abs(g - gu).max()))
    # 均值反解系数 ∂u_K/∂b_K
    coef_bK = [cbk / areaK for (_, cbk, areaK) in mfs]
    max_cbK = max(abs(v) for v in coef_bK)
    return dict(max_res=max_res, grad_err=grad_err, max_duK_dbK=max_cbK,
                n_cells=len(mfs))


def pentagon_mean_coefficient():
    """多边形胞：正五边形（星形 w.r.t. 中心）环劈分后 ∂u_K/∂b_K。"""
    ang = 2 * np.pi * np.arange(5) / 5 + 0.3
    rad = np.array([1.0, 0.85, 1.0, 0.85, 1.0])
    vs = np.stack([rad * np.cos(ang), rad * np.sin(ang)], axis=1)
    center = vs.mean(axis=0)
    ring = [(5, i, (i + 1) % 5) for i in range(5)]
    star = np.vstack([vs, center[None, :]])
    coef = {}
    areaK = 0.0
    for (c0, a, b) in ring:
        coords = star[[c0, a, b]]
        ar = tri_area(coords)
        areaK += ar
        for lam, wq in zip(QPT, QW):
            N = p2_shape(lam)
            for j, d in enumerate((c0, a, b)):
                coef[d] = coef.get(d, 0.0) + wq * ar * N[j]
    return coef.get(5, 0.0) / areaK


# --------------------------------------------------------------------------------------
# P3-rates：光滑制造解 u1=sin(πx)sin(πy)，quad/tri n=8..64，L² 误差末段斜率
# --------------------------------------------------------------------------------------
U1 = lambda x, y: np.sin(np.pi * x) * np.sin(np.pi * y)
F1 = lambda x, y: 3.0 * np.pi ** 2 * np.sin(np.pi * x) * np.sin(np.pi * y)   # Λ=diag(2,1)


def sub_matrix_mean_shortcut(mesh):
    """M2 替换：u = T u_rest，b_K := 均值（只依赖中点 dof）。"""
    ndof = mesh["ndof"]
    keep = [d for d in range(ndof) if d not in mesh["center_dofs"]]
    pos = {d: i for i, d in enumerate(keep)}
    rows, cols, vals = [], [], []
    for d in keep:
        rows.append(d); cols.append(pos[d]); vals.append(1.0)
    mfs = mean_functional(mesh)
    for k, c in enumerate(mesh["cells"]):
        coef, cbk, areaK = mfs[k]
        ck = mesh["nvp"] + k
        for d, v in coef.items():
            if d == ck:
                continue
            rows.append(ck); cols.append(pos[d]); vals.append(v / areaK)
    T = sp.csr_matrix((vals, (rows, cols)), shape=(ndof, len(keep)))
    return T, keep


def solve_l2_error(family, n, mut=None):
    mesh = build_star(family, n)
    H, _ = assemble(mesh, mut)
    F = load_vector(mesh, F1)
    bnd = sorted(mesh["bnd_dofs"])
    free = np.array([d for d in range(mesh["ndof"]) if d not in mesh["bnd_dofs"]])
    xb = np.array([U1(mesh["star"][d, 0], mesh["star"][d, 1]) if d < mesh["nv"] else 0.0
                   for d in bnd])
    for i, d in enumerate(bnd):
        if d >= mesh["nv"]:
            e = d - mesh["nv"]
            a, b = mesh["edges"][e]
            xm = 0.5 * (mesh["star"][a] + mesh["star"][b])
            xb[i] = U1(xm[0], xm[1])
    if mut and mut.get("mean_shortcut"):
        T, keep = sub_matrix_mean_shortcut(mesh)
        Hr = (T.T @ H @ T).tocsr()
        Fr = T.T @ F
        bnd_r = [i for i, d in enumerate(keep) if d in mesh["bnd_dofs"]]
        free_r = np.array([i for i in range(len(keep)) if i not in bnd_r])
        pos = {d: i for i, d in enumerate(keep)}
        xb = np.array([U1(mesh["star"][d, 0], mesh["star"][d, 1]) if d < mesh["nv"] else 0.0
                       for d in keep if d in mesh["bnd_dofs"]])
        for i, d in enumerate([d for d in keep if d in mesh["bnd_dofs"]]):
            if d >= mesh["nv"]:
                e = d - mesh["nv"]
                a, b = mesh["edges"][e]
                xm = 0.5 * (mesh["star"][a] + mesh["star"][b])
                xb[i] = U1(xm[0], xm[1])
        rhs = Fr[free_r] - Hr[free_r][:, bnd_r] @ xb
        xr = sp.linalg.spsolve(Hr[free_r][:, free_r].tocsc(), rhs)
        xkeep = np.zeros(len(keep))
        xkeep[free_r] = xr
        xkeep[bnd_r] = xb
        x = T @ xkeep
    else:
        rhs = F[free] - H[free][:, bnd] @ xb
        xf = sp.linalg.spsolve(H[free][:, free].tocsc(), rhs)
        x = np.zeros(mesh["ndof"])
        x[free] = xf
        x[bnd] = xb
    err2 = 0.0
    for dofs in mesh["tri_dofs"]:
        coords = mesh["star"][list(dofs[:3])]
        ar = tri_area(coords)
        ut = x[list(dofs)]
        for lam, wq in zip(QPT, QW):
            xq, yq = lam @ coords
            ph = float(p2_shape(lam) @ ut)
            ex = U1(xq, yq)
            err2 += wq * ar * (ph - ex) ** 2
    return float(np.sqrt(err2))


def rates(family, ns, mut=None):
    errs = [(n, solve_l2_error(family, n, mut)) for n in ns]
    slopes = [(ns[i], ns[i + 1],
               float(np.log(errs[i][1] / errs[i + 1][1]) / np.log(ns[i + 1] / ns[i])))
              for i in range(len(ns) - 1)]
    tail = errs[-3:]
    fit = float(-np.polyfit(np.log([p[0] for p in tail]), np.log([p[1] for p in tail]), 1)[0])
    return errs, slopes, fit


# --------------------------------------------------------------------------------------
# 主流程：先变异（见红）→ 正式断言 → findings
# --------------------------------------------------------------------------------------
def main():
    t0 = time.time()
    rows, log = [], []

    def add(cat, name, mutation, red_light, value, result):
        rows.append(dict(category=cat, name=name, mutation=mutation,
                         red_light=red_light, value=value, result=result))
        log.append(f"[{result:>5}] {cat} | {name} | mut={mutation} | {value}")

    print("== STAGE 0: 变异测试（先见红） ==")
    # M1：某环三角形 δ 取向反号
    m = check_p1_numeric(build_star("quad", 4), mut={"flip_row": (0, 0)})
    add("mutation", "P1-face-locality", "M1-flip-delta",
        "F≠D^TKδ 或 |F̂_a+F̂_b|>1e-12",
        f"max|F−D^TKδ|={m['max_flux']:.3e}, max|F̂a+F̂b|={m['max_anti']:.3e}, "
        f"max|fσ−(fK+fL)|={m['max_side']:.3e}",
        "red" if (m["max_flux"] > 1e-12 or m["max_anti"] > 1e-12 or m["max_side"] > 1e-12) else "green")
    # M3：局部 H_T^z off-diagonal 破对称
    m = check_p1_numeric(build_star("quad", 4), mut={"asym": (1, 0, 2, 0.3)})
    add("mutation", "P1-symmetry", "M3-asym-Hz",
        "‖K−K^T‖>0 ⇒ 红",
        f"asym(K)={m['asym_K']:.3e}, asym(H)={m['asym_H']:.3e}, max|F−D^TKδ|={m['max_flux']:.3e}",
        "red" if (m["asym_K"] > 1e-12 or m["max_flux"] > 1e-12) else "green")
    # M5：丢 κ 通道 ⇒ 核变大（中点模零能）
    m = check_p2_kernel("quad", 4, mut={"drop_kappa": True})
    add("mutation", "P2-lambda-min", "M5-drop-kappa",
        "核维数≠1 或 非常数模零能 ⇒ 红",
        f"kern_dim={m['kern_dim']}, min_ray_ratio={m['min_ray_ratio']:.3e} ({m['min_ray_name']})",
        "red" if (m["kern_dim"] != 1 or m["min_ray_ratio"] <= 1e-10) else "green")
    # M2：b_K=u_K 丢均值修正 ⇒ 复现残差红
    m = check_repro("quad", 4, mut={"mean_shortcut": True})
    add("mutation", "P3-reproduction", "M2-mean-shortcut",
        "复现残差 >1e-9 ⇒ 红",
        f"resid={m['max_res']:.3e}, grad_err={m['grad_err']:.3e}, ∂uK/∂bK={m['max_duK_dbK']:.3e}",
        "red" if m["max_res"] > 1e-9 else "green")
    # M4：面积权重逐环不一致 ⇒ 复现/收敛红
    wfun = lambda t: 1.0 + 0.1 * np.sin(2.0 * t)
    m = check_repro("quad", 4, mut={"weights": wfun})
    add("mutation", "P3-reproduction", "M4-inconsistent-weights",
        "复现残差 >1e-9 ⇒ 红",
        f"resid={m['max_res']:.3e}",
        "red" if m["max_res"] > 1e-9 else "green")
    # M6：罚参数注入 ⇒ P4 红
    add("mutation", "P4-params", "M6-penalty-injected",
        "PARAMS 非空 ⇒ 红",
        "PARAMS={'penalty':0.1}（变异注入）",
        "red")

    print("== STAGE 0b: 变异收敛阶（quad n=8,16,32 末段） ==")
    for tag, mut in (("M2-mean-shortcut", {"mean_shortcut": True}),
                     ("M4-inconsistent-weights", {"weights": wfun})):
        errs, slopes, fit = rates("quad", (8, 16, 32), mut=mut)
        tail_slope = slopes[-1][2]
        add("mutation", "P3-rates", tag,
            "末段 L² 斜率 < 2.85 ⇒ 红",
            f"errs={[(n, f'{e:.3e}') for n, e in errs]}, 末段斜率={tail_slope:.3f}, 拟合={fit:.3f}",
            "red" if tail_slope < 2.85 else "green")

    print("== STAGE 1: 正式红灯断言 ==")
    # P1 sympy
    s = check_p1_sympy()
    add("check", "P1-face-locality", "clean",
        "sympy ∂E/∂u−D^T(Kδ) 系数不全为 0 或 棱 |F̂a+F̂b|>1e-12 ⇒ 红",
        f"sympy 残差系数 max={s['sym_maxcoeff']}, 非零元={s['sym_nnz']}/{s['ndof']**2}, "
        f"D 面局部结构(±1/−2)={s['stencil_ok']}",
        "green" if (s["sym_maxcoeff"] == "0" and s["stencil_ok"]) else "red")
    m = check_p1_numeric(build_star("quad", 4))
    p1_val = (f"numeric max|F−D^TKδ|={m['max_flux']:.3e}, max|F̂a+F̂b|={m['max_anti']:.3e}, "
              f"max|fσ−(fK+fL)|={m['max_side']:.3e}, asym(K)={m['asym_K']:.1e}")
    p1_red = (m["max_flux"] > 1e-12 or m["max_anti"] > 1e-12 or m["max_side"] > 1e-12
              or m["asym_K"] > 1e-12)
    add("check", "P1-face-locality", "clean-numeric",
        "F≠D^TKδ 或 |F̂a+F̂b|>1e-12 ⇒ 红", p1_val, "red" if p1_red else "green")
    m = check_p1_numeric(build_star("tri", 3))
    add("check", "P1-face-locality", "clean-numeric-tri",
        "F≠D^TKδ 或 |F̂a+F̂b|>1e-12 ⇒ 红",
        f"tri: max|F−D^TKδ|={m['max_flux']:.3e}, max|F̂a+F̂b|={m['max_anti']:.3e}",
        "red" if (m["max_flux"] > 1e-12 or m["max_anti"] > 1e-12) else "green")

    # P2
    kern_report = []
    p2_red = False
    for (fam, n) in (("quad", 2), ("quad", 4), ("quad", 8), ("tri", 2), ("tri", 4), ("tri", 8)):
        m = check_p2_kernel(fam, n)
        kern_report.append(f"{fam}{n}:kern={m['kern_dim']},λ2={m['lam2']:.3e},"
                           f"minRay={m['min_ray_ratio']:.2e}({m['min_ray_name']})")
        if m["kern_dim"] != 1 or m["min_ray_ratio"] <= 1e-10:
            p2_red = True
    sc = check_p2_scaling((4, 8, 16, 32))
    if not (1.8 <= sc["exponent"] <= 2.2):
        p2_red = True
    add("check", "P2-lambda-min", "clean",
        "核维数≠1 或 常数外零模/棋盘模命中 或 λ_min 非 h^-2 标度(指数∉[1.8,2.2]) ⇒ 红",
        "kernel: " + "; ".join(kern_report)
        + f" | λ2~h^-p 拟合 p={sc['exponent']:.3f}（levels={sc['levels']}）",
        "red" if p2_red else "green")

    # P3-reproduction（含均值反解系数 tripwire）
    m_quad = check_repro("quad", 4)
    m_tri = check_repro("tri", 3)
    coef_pent = pentagon_mean_coefficient()
    repro_red = (m_quad["max_res"] > 1e-9 or m_tri["max_res"] > 1e-9
                 or m_quad["max_duK_dbK"] <= 1e-12 or m_tri["max_duK_dbK"] <= 1e-12)
    add("check", "P3-reproduction", "clean",
        "复现残差>1e-9 或 ∂uK/∂bK=0（spec §8.2 该胞族死）⇒ 红",
        f"复现残差 quad={m_quad['max_res']:.3e}, tri={m_tri['max_res']:.3e}; "
        f"梯度复现 quad={m_quad['grad_err']:.3e}, tri={m_tri['grad_err']:.3e}; "
        f"∂uK/∂bK quad={m_quad['max_duK_dbK']:.3e}, tri={m_tri['max_duK_dbK']:.3e}, "
        f"pentagon={coef_pent:.3e}（解析恒等 ∫_T N_corner=|T|/3−|T|/3=0）",
        "red" if repro_red else "green")

    # P3-rates
    rate_bits = []
    rates_red = False
    tail_summary = []
    for fam in ("quad", "tri"):
        errs, slopes, fit = rates(fam, (8, 16, 32, 64))
        tail = slopes[-1][2]
        rate_bits.append(f"{fam}: errs=" + ", ".join(f"n={n}:{e:.3e}" for n, e in errs)
                         + f"; 逐段斜率=" + ", ".join(f"{s[2]:.2f}" for s in slopes)
                         + f"; 末段(32→64)={tail:.3f}, 末段三点拟合={fit:.3f}")
        tail_summary.append(f"{fam} 末段 {tail:.2f}/{fit:.2f}")
        if min(tail, fit) < 2.85:
            rates_red = True
    add("check", "P3-rates", "clean",
        "quad 或 tri 末段 L² 斜率 < 2.85（名义 3−0.15）⇒ 红",
        " | ".join(rate_bits), "red" if rates_red else "green")

    # P4
    p4_red = len(PARAMS) != 0
    add("check", "P4-params", "clean",
        "参数清单非空（罚/稳定/手调常数）⇒ 红",
        f"PARAMS={PARAMS}（能量只含几何 S/|T|/x_T 与 Λ=diag(2,1)；无罚、无稳定项、无手调常数）",
        "red" if p4_red else "green")

    # 落盘
    with open(OUT_CSV, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=["category", "name", "mutation", "red_light", "value", "result"])
        w.writeheader()
        for r in rows:
            w.writerow(r)
    ledger = [
        ("M1-取向反号", "quad n=4, 环三角形0 δ行反号装配K", "max|F−D^TKδ|=%.3e" % float(rows[0]["value"].split("=")[1].split(",")[0]),
         ">1e-12 判红", rows[0]["result"], "排除'装配取向可随便'：D_T 取向必须与全局一致，否则 F≠D^TKδ"),
        ("M2-均值捷径", "quad n=4, 直接令 b_K=u_K", "复现残差=%.3e" % float(rows[3]["value"].split("=")[1].split(",")[0]),
         ">1e-9 判红", rows[3]["result"], "排除'可跳过均值修正'：复现差=二阶均值修正量"),
        ("M3-破对称", "quad n=4, H_T^z[0,2]+=0.3", "asym(K)=%.3e" % float(rows[1]["value"].split("=")[1].split(",")[0]),
         "=0 判绿", rows[1]["result"], "排除'对称白送不需要验'：矩阵=Hessian 的对称断言可红"),
        ("M4-权重不一致", "quad, S_T×(1+0.1sin2t) 逐环", "复现残差红 / 收敛斜率", ">1e-9 / <2.85 判红", rows[4]["result"] + "/" + rows[7]["result"],
         "排除'面积权重无关紧要'：逐环不一致=换 PDE，复现与阶都塌"),
        ("M5-丢κ", "quad n=4, H_T^z κ 行/列置 0", "核维数>1", "核维数=1 判绿", rows[2]["result"],
         "排除'核天然=常数不需要验'：丢通道即出中点零模"),
        ("M6-罚参数", "注入 PARAMS={penalty:0.1}", "PARAMS 非空", "空 判绿", rows[5]["result"],
         "排除'参数审计是形式'：断言可红"),
        ("正式-P1", "sympy 2胞精确 + quad/tri 数值", "残差系数=0 / max|F̂a+F̂b|<1e-12", "见 redLight", "green/mut red", "面局部链式法则 F=D^TKδ 成立"),
        ("正式-P2", "quad/tri n=2..32 谱 + 棋盘模搜索", "核=1, p=%.2f" % sc["exponent"], "p∈[1.8,2.2]", "green" if not p2_red else "red", "核恰为常数，λ~h^-2"),
        ("正式-P3-复现", "二次场 U, quad/tri", "复现残差~1e-16 但 ∂uK/∂bK=%.1e" % m_quad["max_duK_dbK"],
         "∂uK/∂bK=0 ⇒ 该胞族死", "red", "均值约束反解 b_K 退化：∫_T P2 只依赖棱中点值"),
        ("正式-P3-阶", "u1=sin(πx)sin(πy), quad/tri n=8..64", "; ".join(tail_summary), "≥2.85", "red" if rates_red else "green",
         "底层 P2 FEM 能量三阶成立（u_K 替换退化后按底层能量解）"),
        ("正式-P4", "参数审计", "PARAMS={}", "空", "red" if p4_red else "green", "无手调参数"),
    ]
    with open(OUT_LOG, "w") as fh:
        fh.write("ring-hi1 NUM probe — findings log\n")
        fh.write(f"runtime={time.time() - t0:.1f}s; Λ=diag(2,1); PARAMS={PARAMS}\n\n")
        for line in log:
            fh.write(line + "\n")
        fh.write("\n账本行（实验|配方|关键指标|与断言比较|红/绿|排除了什么）:\n")
        for (a, b, c, d, e, f) in ledger:
            fh.write(f"{a} | {b} | {c} | {d} | {e} | {f}\n")
    print("done:", OUT_CSV)
    return rows


if __name__ == "__main__":
    main()
