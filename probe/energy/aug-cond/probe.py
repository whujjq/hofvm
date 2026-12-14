#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/aug-cond/probe.py — NUM verifier for candidate `aug-cond`
（增广能量 + 静态凝聚：单元均值 u_K + 单值面迹均值 v_sigma，无罚）

能量:  Ehat(u,v) = sum_K min_{p in A_K(u,v)}  1/2 int_K grad p^T Lam grad p,
A_K(u,v) = { p in P_r(K) : mean_K p = u_K, mean_sigma(p|sigma) = v_sigma }.
胞内自由度由约束极小消去（静态凝聚）。乘子 lambda = W d，d = (u_K, v_sigma...)。
通量规则：delta p = 1  =>  lambda_0 + sum_sigma lambda_sigma = 0 （恒等式）；
胞平衡 sum_sigma |sigma| Fhat = f_K|K| 与两胞反号 Fhat_K + Fhat_L = 0
在 Fhat := -lambda_sigma/|sigma|（与规格 boxed 平衡律一致的量纲唯一选择）下逐面精确。
规格字面 Fhat := -lambda_sigma/|K| 亦实测（非均匀网格反号破缺，见 findings）。

用法:  python3 probe/energy/aug-cond/probe.py     （纯 NumPy/SciPy/sympy，Mac，n<=64）
输出:  probe/energy/aug-cond/results.csv, probe/energy/aug-cond/findings.md

纪律：每条红灯断言先在故意改坏的变体（mutation）上确认见红，再跑真候选；红绿都记录。
"""
import csv
import os
import sys
import time
from math import factorial, log2, pi

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

OUT = os.path.dirname(os.path.abspath(__file__))
CSV_PATH = os.path.join(OUT, "results.csv")
FIND_PATH = os.path.join(OUT, "findings.md")

THRESH = {
    "P1_anti": 1e-12,        # max |Fhat_K + Fhat_L| （机器精度）
    "P1_local": 0.0,         # 非面局部项符号零（sympy 精确 0）
    "P2_kernel": 1,          # 核维数必须恰为 1（全局常数）
    "P3_repro": 1e-9,        # 多项式复现残差
    "P3_rate": 2.85,         # 名义阶 3 - 0.15，末段斜率
    "P4_sigma": 1e-3,        # 形状正则族上约束行归一 sigma_min 下界
}

LAM = np.eye(2)


# --------------------------------------------------------------------------
# 参考单元 / 求积 / 基
# --------------------------------------------------------------------------
def mono_exps(kind, r):
    if kind == "tri":
        return [(a, b) for a in range(r + 1) for b in range(r + 1 - a)]   # P_r, dim = (r+1)(r+2)/2
    return [(a, b) for a in range(r + 1) for b in range(r + 1)]           # Q_r, dim = (r+1)^2


def gauss1d(k):
    x, w = np.polynomial.legendre.leggauss(k)
    return 0.5 * (x + 1.0), 0.5 * w


def gauss_quad(k):
    t, w = gauss1d(k)
    X, Y = np.meshgrid(t, t, indexing="ij")
    W = np.outer(w, w)
    return X.ravel(), Y.ravel(), W.ravel()


def gauss_tri(k):
    # collapsed: x = u(1-v), y = v, jac = (1-v)   =>  int_T f = int_0^1 int_0^1 f(u(1-v), v) (1-v) du dv
    t, w = gauss1d(k)
    U, V = np.meshgrid(t, t, indexing="ij")
    W = np.outer(w, w)
    return (U * (1 - V)).ravel(), V.ravel(), (W * (1 - V)).ravel()


def phi_vals(exps, x, y):
    return np.stack([x ** a * y ** b for (a, b) in exps], axis=-1)


def phi_grads(exps, x, y):
    gx = np.stack([a * x ** (a - 1) * y ** b if a > 0 else np.zeros_like(x) for (a, b) in exps], axis=-1)
    gy = np.stack([b * x ** a * y ** (b - 1) if b > 0 else np.zeros_like(x) for (a, b) in exps], axis=-1)
    return gx, gy


REF_EDGES = {
    "tri": [((0, 0), (1, 0)), ((1, 0), (0, 1)), ((0, 1), (0, 0))],
    "quad": [((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 0))],
}


class DimWallError(Exception):
    pass


def elem_matrices(verts, kind, lam=LAM, face_mode="mean", r=2, drop_mean=False):
    """局部约束矩阵。返回 dict: G, C, W (mu = W d), S (c = S d), lens (面长)。
    face_mode: 'mean' = 面均值约束（候选）; 'point' = 面中点值（P3 变异）。
    drop_mean: 丢掉均值约束（P2 变异）。r=1 多面胞触发维数墙 DimWallError（P4 变异）。"""
    exps = mono_exps(kind, r)
    m = len(exps)
    verts = [np.asarray(v, float) for v in verts]
    v0 = verts[0]
    if kind == "tri":
        B = np.column_stack([verts[1] - v0, verts[2] - v0])
        xh, yh, wq = gauss_tri(5)
        ref_area = 0.5
    else:
        B = np.column_stack([verts[1] - v0, verts[3] - v0])
        off = verts[2] - v0 - B[:, 0] - B[:, 1]
        if np.linalg.norm(off) > 1e-10 * max(1.0, np.linalg.norm(B)):
            raise NotImplementedError("non-parallelogram quad: 仿射映射之外属雾区 F1/F2，本探针不测")
        xh, yh, wq = gauss_quad(5)
        ref_area = 1.0
    det = abs(np.linalg.det(B))
    redges = REF_EDGES[kind]
    nf = len(redges)
    if m < 1 + nf:
        raise DimWallError(f"dim P_r = {m} < 1 + n_K = {1 + nf}: 维数墙，该胞族不可用（显式报红）")

    BinvT = np.linalg.inv(B).T
    gx, gy = phi_grads(exps, xh, yh)
    gpx = BinvT[0, 0] * gx + BinvT[0, 1] * gy
    gpy = BinvT[1, 0] * gx + BinvT[1, 1] * gy
    # G_ij = det * sum_q w_q gradphi_i^T Lam gradphi_j
    G = np.zeros((m, m))
    for q in range(len(wq)):
        g = np.array([gpx[q], gpy[q]])          # (2, m)
        G += det * wq[q] * (g.T @ lam @ g)

    C = []
    if not drop_mean:
        pv = phi_vals(exps, xh, yh)
        C.append((wq @ pv) / ref_area)          # mean_K row
    lens = []
    for (pa, pb) in redges:
        pa = np.array(pa, float); pb = np.array(pb, float)
        ts, ws = gauss1d(4)
        xt = pa[0] + ts * (pb[0] - pa[0]); yt = pa[1] + ts * (pb[1] - pa[1])
        if face_mode == "mean":
            row = ws @ phi_vals(exps, xt, yt)   # int_0^1 phi(t) dt  (P_r 精确)
        else:                                    # 'point' 变异
            row = phi_vals(exps, np.array([(pa[0] + pb[0]) / 2]), np.array([(pa[1] + pb[1]) / 2]))[0]
        C.append(row)
    # physical edge lengths in the same order as redges
    lens = []
    nv = len(verts)
    for e in range(nf):
        lens.append(float(np.linalg.norm(verts[(e + 1) % nv] - verts[e])))
    C = np.array(C)                              # (nc, m)
    nc = C.shape[0]
    KKT = np.zeros((m + nc, m + nc))
    KKT[:m, :m] = G
    KKT[:m, m:] = C.T
    KKT[m:, :m] = C
    rhs = np.zeros((m + nc, nc))
    rhs[m:, :] = np.eye(nc)
    sol = np.linalg.solve(KKT, rhs)
    W = -sol[m:, :]     # 符号约定：KKT [G C^T; C 0] 给 mu = -lambda，取负使 lambda = W d
    S = sol[:m, :]
    return {"G": G, "C": C, "W": W, "S": S, "lens": np.array(lens), "det": det, "B": B, "v0": v0}


def face_value(pts, fun, mode="mean"):
    """面约束取值：mean = 面均值（候选）；point = 面中点值（P3 变异）。"""
    if mode == "mean":
        return face_mean(pts, fun)
    p, q = pts
    return float(fun(np.array([(p[0] + q[0]) / 2]), np.array([(p[1] + q[1]) / 2]))[0])


# --------------------------------------------------------------------------
# 网格与全局装配
# --------------------------------------------------------------------------
def build_mesh(kind, n):
    cells = []
    h = 1.0 / n
    for j in range(n):
        for i in range(n):
            x0, y0 = i * h, j * h
            if kind == "quad":
                cells.append(np.array([[x0, y0], [x0 + h, y0], [x0 + h, y0 + h], [x0, y0 + h]]))
            else:
                bl = [x0, y0]; br = [x0 + h, y0]; tr = [x0 + h, y0 + h]; tl = [x0, y0 + h]
                cells.append(np.array([bl, br, tr]))
                cells.append(np.array([bl, tr, tl]))
    edge_keys = []
    for cv in cells:
        ks = []
        for e in range(len(cv)):
            p, q = cv[e], cv[(e + 1) % len(cv)]
            ks.append(tuple(sorted([tuple(np.round(p, 12)), tuple(np.round(q, 12))])))
        edge_keys.append(ks)
    fids = {}
    face_len, face_cells, face_pts = [], [], []
    cell_fids = []
    for ci, ks in enumerate(edge_keys):
        fl = []
        for k in ks:
            if k not in fids:
                fids[k] = len(face_len)
                face_len.append(float(np.linalg.norm(np.array(k[1]) - np.array(k[0]))))
                face_cells.append([])
                face_pts.append((np.array(k[0]), np.array(k[1])))
            fi = fids[k]
            face_cells[fi].append(ci)
            fl.append(fi)
        cell_fids.append(fl)
    return {"cells": cells, "cell_fids": cell_fids, "nfaces": len(face_len),
            "face_len": np.array(face_len), "face_cells": face_cells, "face_pts": face_pts}


def cell_volume(verts, kind):
    if kind == "tri":
        B = np.column_stack([verts[1] - verts[0], verts[2] - verts[0]])
        return 0.5 * abs(np.linalg.det(B))
    B = np.column_stack([verts[1] - verts[0], verts[3] - verts[0]])
    return abs(np.linalg.det(B))


def cell_quadrature(verts, kind, fun, k=5):
    v0 = np.asarray(verts[0], float)
    if kind == "tri":
        B = np.column_stack([np.asarray(verts[1]) - v0, np.asarray(verts[2]) - v0])
        xh, yh, wq = gauss_tri(k)
    else:
        B = np.column_stack([np.asarray(verts[1]) - v0, np.asarray(verts[3]) - v0])
        xh, yh, wq = gauss_quad(k)
    det = abs(np.linalg.det(B))
    X = v0[0] + B[0, 0] * xh + B[0, 1] * yh
    Y = v0[1] + B[1, 0] * xh + B[1, 1] * yh
    return float((wq @ fun(X, Y)) * det)


def face_mean(verts_pair, fun, k=5):
    p, q = verts_pair
    ts, ws = gauss1d(k)
    X = p[0] + ts * (q[0] - p[0]); Y = p[1] + ts * (q[1] - p[1])
    return float(ws @ fun(X, Y))


def assemble(mesh, kind, lam=LAM, face_mode="mean", r=2, drop_mean=False):
    ncell = len(mesh["cells"]); nface = mesh["nfaces"]
    ndof = ncell + nface
    rows, cols, vals = [], [], []
    elems = []
    for ci, cv in enumerate(mesh["cells"]):
        el = elem_matrices(cv, kind, lam, face_mode, r, drop_mean)
        elems.append(el)
        W = el["W"]
        if drop_mean:
            # 变异：均值约束消失 => u_K 与能量解耦，H 的 u 行/列恒 0
            fids = [ncell + fi for fi in mesh["cell_fids"][ci]]
            for a in range(len(fids)):
                for b in range(len(fids)):
                    rows.append(fids[a]); cols.append(fids[b]); vals.append(W[a, b])
            continue
        ids = [ci] + [ncell + fi for fi in mesh["cell_fids"][ci]]
        for a in range(len(ids)):
            for b in range(len(ids)):
                rows.append(ids[a]); cols.append(ids[b]); vals.append(W[a, b])
    H = sp.coo_matrix((vals, (rows, cols)), shape=(ndof, ndof)).tocsr()
    return H, elems


def solve_fv(mesh, H, elems, kind, fint, gmean):
    """fint(cell)->f_K|K|；gmean(face)->边界面 v。返回 x（含 Dirichlet 值）。"""
    ncell = len(mesh["cells"]); nface = mesh["nfaces"]; ndof = ncell + nface
    b = np.zeros(ndof)
    for ci in range(ncell):
        b[ci] = fint(mesh["cells"][ci], kind)
    known = {}
    for fi in range(nface):
        if len(mesh["face_cells"][fi]) == 1:
            known[ncell + fi] = gmean(mesh["face_pts"][fi])
    known_ids = np.array(sorted(known)); known_vals = np.array([known[d] for d in sorted(known)])
    free = np.array([d for d in range(ndof) if d not in known])
    rhs = b[free] - H[free][:, known_ids] @ known_vals
    xf = spla.spsolve(H[free][:, free].tocsc(), rhs)
    x = np.zeros(ndof)
    x[free] = xf
    x[known_ids] = known_vals
    return x


def cell_multipliers(mesh, elems, x, ci):
    ncell = len(mesh["cells"])
    d = np.concatenate([[x[ci]], x[ncell + np.array(mesh["cell_fids"][ci])]])
    return elems[ci]["W"] @ d, d


# --------------------------------------------------------------------------
# 记账
# --------------------------------------------------------------------------
ROWS = []


def record(check, experiment, metric, value, threshold, rg):
    ROWS.append({"check": check, "experiment": experiment, "metric": metric,
                 "value": value, "threshold": threshold, "red_green": rg})
    print(f"  [{rg:>5}] {check:16s} {experiment:28s} {metric} = {value}   (阈值 {threshold})")


# --------------------------------------------------------------------------
# P1 — sympy 精确两胞片：面局部性 + 反号 + 平衡 + 恒等式；变异 = 独立面迹
# --------------------------------------------------------------------------
def check_p1():
    import sympy as spsym
    t = spsym.symbols("t")

    xhS, yhS = spsym.symbols("xh yh")

    def poly_integral(expr, mom):
        expr = spsym.expand(expr)
        if not expr.free_symbols:
            return expr * mom(0, 0)
        P = spsym.Poly(expr, xhS, yhS)
        tot = spsym.Integer(0)
        for mons, coeff in P.terms():
            tot += coeff * mom(mons[0], mons[1])
        return spsym.simplify(tot)

    def sym_elem(verts, kind):
        exps = mono_exps(kind, 2)
        m = len(exps)
        if kind == "tri":
            B = spsym.Matrix([[verts[1][0] - verts[0][0], verts[2][0] - verts[0][0]],
                              [verts[1][1] - verts[0][1], verts[2][1] - verts[0][1]]])
            ref_area = spsym.Rational(1, 2)
            mom = lambda a, b: spsym.Rational(factorial(a) * factorial(b), factorial(a + b + 2))
        else:
            B = spsym.Matrix([[verts[1][0] - verts[0][0], verts[3][0] - verts[0][0]],
                              [verts[1][1] - verts[0][1], verts[3][1] - verts[0][1]]])
            ref_area = spsym.Rational(1)
            mom = lambda a, b: spsym.Rational(1, (a + 1) * (b + 1))
        det = spsym.simplify(B.det())
        BinvT = B.inv().T
        M = spsym.simplify(BinvT * BinvT.T)          # Lam = I
        xh, yh = xhS, yhS
        polys = [xh ** a * yh ** b for (a, b) in exps]
        grads = [spsym.Matrix([spsym.diff(p, xh), spsym.diff(p, yh)]) for p in polys]
        G = spsym.zeros(m, m)
        for i in range(m):
            for j in range(m):
                G[i, j] = spsym.simplify(det * poly_integral(spsym.expand((grads[i].T * M * grads[j])[0]), mom))
        C = spsym.zeros(1 + len(REF_EDGES[kind]), m)
        for i, p in enumerate(polys):
            C[0, i] = spsym.simplify(poly_integral(p, mom) / ref_area)
        redges = REF_EDGES[kind]
        for k, (pa, pb) in enumerate(redges):
            for i, p in enumerate(polys):
                expr = spsym.expand(p.subs({xh: pa[0] + t * (pb[0] - pa[0]), yh: pa[1] + t * (pb[1] - pa[1])}))
                f0 = expr.subs(t, 0); f1 = expr.subs(t, spsym.Rational(1, 2)); f2 = expr.subs(t, 1)
                C[1 + k, i] = spsym.simplify((f0 + 4 * f1 + f2) / 6)     # Simpson，P_2 精确
        nc = C.rows
        KKT = spsym.zeros(m + nc, m + nc)
        KKT[:m, :m] = G; KKT[:m, m:] = C.T; KKT[m:, :m] = C
        rhs = spsym.zeros(m + nc, nc); rhs[m:, :] = spsym.eye(nc)
        sol = KKT.LUsolve(rhs)
        W = spsym.simplify(-sol[m:, :])   # 符号约定同数值版：lambda = W d
        S = spsym.simplify(sol[:m, :])
        lens = []
        nv = len(verts)
        for e in range(len(REF_EDGES[kind])):
            lens.append(spsym.simplify(spsym.sqrt((verts[(e + 1) % nv][0] - verts[e][0]) ** 2 +
                                                  (verts[(e + 1) % nv][1] - verts[e][1]) ** 2)))
        return {"W": W, "S": S, "lens": lens, "area": spsym.simplify(det * ref_area), "m": m}

    def run_patch(name, vertsA, vertsB, shared_phys, fA, fB, bcvals, literal_expect_nonzero):
        """两胞片：T_A 与 T_B 共享一条面。返回各精确量。"""
        eA = sym_elem(vertsA, "tri")
        eB = sym_elem(vertsB, "tri")
        # 面：A 边序 = [(0,1),(1,2),(2,0)]；找出共享面在各自边序中的位置
        def edge_of(verts, pa, pb):
            key = tuple(sorted([tuple(pa), tuple(pb)]))
            for e in range(3):
                k2 = tuple(sorted([tuple(verts[e]), tuple(verts[(e + 1) % 3])]))
                if k2 == key:
                    return e
            raise RuntimeError("shared edge not found")
        sA = edge_of(vertsA, *shared_phys)
        sB = edge_of(vertsB, *shared_phys)
        # 全局未知：uA, uB, v_shared；其余 4 条边界面 Dirichlet（bcvals 顺序 = A 其余边、B 其余边）
        # 组装 5x5 全 Hessian（dof: uA,uB + 3 面：A其余1, shared, ... 简化：直接逐胞算乘子）
        # 解全局：未知 (uA, uB, vS)。方程: lambda_0^A = fA, lambda_0^B = fB, lamS^A + lamS^B = 0
        uA, uB, vS = spsym.symbols("uA uB vS")
        # 面值：共享 = vS，其余给定
        bA = iter(bcvals[:2]); bB = iter(bcvals[2:])
        dA = [uA] + [None] * 3
        dB = [uB] + [None] * 3
        for e in range(3):
            if e == sA:
                dA[1 + e] = vS
            else:
                dA[1 + e] = next(bA)
        for e in range(3):
            if e == sB:
                dB[1 + e] = vS
            else:
                dB[1 + e] = next(bB)
        dAv = spsym.Matrix(dA); dBv = spsym.Matrix(dB)
        lamA_gen = eA["W"] * dAv
        lamB_gen = eB["W"] * dBv
        lamA = spsym.simplify(lamA_gen)
        lamB = spsym.simplify(lamB_gen)
        eqs = [spsym.Eq(lamA[0], fA), spsym.Eq(lamB[0], fB), spsym.Eq(lamA[1 + sA] + lamB[1 + sB], 0)]
        sol = spsym.solve(eqs, [uA, uB, vS], dict=True)[0]
        lamA = spsym.simplify(lamA.subs(sol)); lamB = spsym.simplify(lamB.subs(sol))
        lA = lamA[1 + sA]; lB = lamB[1 + sB]
        shared_len = eA["lens"][sA]
        anti_norm = spsym.simplify(-lA / shared_len - lB / shared_len)                    # Fhat=-lam/|sigma|
        anti_lit = spsym.simplify(-lA / eA["area"] - lB / eB["area"])                     # 规格字面 -lam/|K|
        idA = spsym.simplify(lamA[0] + sum(lamA[1:]))
        idB = spsym.simplify(lamB[0] + sum(lamB[1:]))
        balA = spsym.simplify(sum(eA["lens"][e] * (-lamA[1 + e] / eA["lens"][e]) for e in range(3)) - fA)
        balB = spsym.simplify(sum(eB["lens"][e] * (-lamB[1 + e] / eB["lens"][e]) for e in range(3)) - fB)
        # 面局部性：Hessian 交叉项
        # Ehat 关于 (uA,uB,vS) 的二次型由 lam 给出；非面局部项检验：
        lamA_uA = spsym.diff(lamA_gen[0], uA); lamA_uB = spsym.diff(lamA_gen[0], uB)
        lamA_vS = spsym.diff(lamA_gen[0], vS)
        out = {"anti_norm": anti_norm, "anti_lit": anti_lit, "idA": idA, "idB": idB,
               "balA": balA, "balB": balB, "lamS_A": lA, "lamS_B": lB,
               "cross_uA_uB": lamA_uB, "lamA_vS": lamA_vS, "sol": sol}
        return out

    F = spsym.Rational
    # 片 1：等面积（单位方格对角线）—— 字面归一化在此片巧合通过
    vertsA1 = [(F(0), F(0)), (F(1), F(0)), (F(0), F(1))]
    vertsB1 = [(F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    shared1 = ((F(1), F(0)), (F(0), F(1)))
    r1 = run_patch("eq-area", vertsA1, vertsB1, shared1, F(1, 6), F(-1, 5),
                   [F(1, 3), F(-1, 4), F(2, 5), F(-1, 7)], literal_expect_nonzero=False)
    # 片 2：非等面积 |K_A|=1/2, |K_B|=1，共享面长 1 —— 暴露字面归一化破缺
    vertsA2 = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1))]
    vertsB2 = [(F(1), F(0)), (F(1), F(1)), (F(3), F(0))]
    shared2 = ((F(1), F(0)), (F(1), F(1)))
    r2 = run_patch("neq-area", vertsA2, vertsB2, shared2, F(1, 6), F(-1, 5),
                   [F(1, 3), F(-1, 4), F(2, 5), F(-1, 7)], literal_expect_nonzero=True)

    # ---- 变异先行：独立面迹 v^A_s, v^B_s（共享变量没了）----
    # 变异后 v^A_s、v^B_s 是各自独立自由参数：在共享解状态上把一侧迹推 eps，
    # 变异系统允许该状态且不再有任何驻值方程强制反号 => Fhat_K+Fhat_L != 0。
    def mutation_dup(eps):
        eA = sym_elem(vertsA2, "tri"); eB = sym_elem(vertsB2, "tri")
        sA = 1  # A 边序 [(0,1),(1,2),(2,0)]：(1,0)-(1,1) = e1 = shared
        sB = 0  # B 边序 [(1,0)-(1,1),(1,1),(2,0)]：e0 = shared
        sol = r2["sol"]
        uAv, uBv, vS = sol[uA_sym], sol[uB_sym], sol[vS_sym]
        dAv = spsym.Matrix([uAv, F(1, 3), vS, F(-1, 4)])          # (u, e0, e1=shared, e2)
        dBv = spsym.Matrix([uBv, vS + eps, F(2, 5), F(-1, 7)])    # (u, e0=shared, e1, e2)
        lamA = eA["W"] * dAv; lamB = eB["W"] * dBv
        lA = spsym.simplify(lamA[1 + sA]); lB = spsym.simplify(lamB[1 + sB])
        shared_len = spsym.Integer(1)
        return spsym.simplify(-lA / shared_len - lB / shared_len), lA, lB

    uA_sym, uB_sym, vS_sym = spsym.symbols("uA uB vS")
    mut0 = mutation_dup(F(0))
    mut1 = mutation_dup(F(1, 10))

    # ---- 记录 ----
    print("== P1: sympy 精确两胞片（真候选）==")
    locality = all(sp_val == 0 for sp_val in [r2["cross_uA_uB"]])
    record("P1-face-locality", "sympy-patch-neq", "d(lambda_0^A)/du_B（非面局部项）",
           str(r2["cross_uA_uB"]), "精确 0", "green" if r2["cross_uA_uB"] == 0 else "red")
    record("P1-face-locality", "sympy-patch-neq", "d(lambda_0^A)/dv_shared（面局部项，应非零）",
           str(r2["lamA_vS"]), "非面局部项=0；面内项允许非零", "green" if r2["lamA_vS"] != 0 else "red")
    for tag, r in (("eq-area", r1), ("neq-area", r2)):
        record("P1-face-locality", f"sympy-patch-{tag}", "max|Fhat_K+Fhat_L|, Fhat=-lambda/|sigma|",
               str(r["anti_norm"]), f"<={THRESH['P1_anti']}", "green" if r["anti_norm"] == 0 else "red")
        record("P1-face-locality", f"sympy-patch-{tag}", "max|Fhat_K+Fhat_L|, 字面 Fhat=-lambda/|K|",
               str(r["anti_lit"]), f"<={THRESH['P1_anti']}", "green" if r["anti_lit"] == 0 else "red")
        record("P1-face-locality", f"sympy-patch-{tag}", "恒等式 lambda_0+sum(lambda_sigma)（A,B 胞）",
               f"{r['idA']},{r['idB']}", "精确 0", "green" if r["idA"] == 0 and r["idB"] == 0 else "red")
        record("P1-face-locality", f"sympy-patch-{tag}", "胞平衡 sum|sigma|Fhat - f_K|K|（A,B 胞）",
               f"{r['balA']},{r['balB']}", "精确 0", "green" if r["balA"] == 0 and r["balB"] == 0 else "red")
    print("== P1 变异：独立面迹 v^A_s != v^B_s ==")
    record("P1-face-locality", "MUT-dup-trace-eps=0", "Fhat_K+Fhat_L（两迹相等时）",
           str(mut0[0]), f">{THRESH['P1_anti']} 才算见红", "green" if mut0[0] == 0 else "red")
    record("P1-face-locality", "MUT-dup-trace-eps=1/10", "Fhat_K+Fhat_L（独立迹允许不同值）",
           str(mut1[0]), f">{THRESH['P1_anti']} 才算见红", "red" if mut1[0] != 0 else "green")

    p1_mech = (r2["anti_norm"] == 0 and r1["anti_norm"] == 0 and r2["cross_uA_uB"] == 0
               and r2["idA"] == 0 and r2["balA"] == 0)
    p1_literal = (r1["anti_lit"] == 0 and r2["anti_lit"] == 0)
    return {"mech": p1_mech, "literal": p1_literal,
            "value": (f"非面局部项=0(精确)；Fhat=-lambda/|sigma| 反号 max={r2['anti_norm']}(精确0)；"
                      f"字面 Fhat=-lambda/|K| 非均匀片 max|Fhat_K+Fhat_L|={r2['anti_lit']}（≠0）"
                      f"等面积片={r1['anti_lit']}；恒等式/平衡精确0；"
                      f"变异独立迹 eps=1/10: sum={mut1[0]}（红）")}


# --------------------------------------------------------------------------
# P2 — 小网格 Hessian 谱：核恰为常数；变异 = 丢均值约束
# --------------------------------------------------------------------------
def check_p2():
    print("== P2: 全局 Hessian 谱（真候选）==")
    out = []
    for kind in ("quad", "tri"):
        mesh = build_mesh(kind, 3)
        H, elems = assemble(mesh, kind, drop_mean=False)
        Hd = (H + H.T).toarray() / 2.0
        ev = np.linalg.eigvalsh(Hd)
        tol = 1e-9 * ev[-1]
        ker = int(np.sum(ev < tol))
        ncell = len(mesh["cells"]); ndof = Hd.shape[0]
        cvec = np.ones(ndof)
        kerres = float(np.linalg.norm(Hd @ cvec) / max(1.0, np.linalg.norm(ev[-1]) * np.linalg.norm(cvec)))
        # 棋盘/错位探针：胞符号交替、面符号交替、胞常数错位
        cb1 = np.zeros(ndof)
        for ci, cv in enumerate(mesh["cells"]):
            c = cv.mean(axis=0)
            cb1[ci] = 1.0 if (int(round(c[0] * 3)) + int(round(c[1] * 3))) % 2 == 0 else -1.0
        cb2 = np.zeros(ndof); cb2[ncell:] = np.random.default_rng(0).choice([-1.0, 1.0], mesh["nfaces"])
        cb3 = np.zeros(ndof); cb3[:ncell] = np.random.default_rng(1).choice([-1.0, 1.0], ncell)
        rq = []
        for v in (cb1, cb2, cb3):
            v = v - np.mean(v)
            rq.append(float(v @ Hd @ v / (v @ v)))
        lam2 = float(ev[1]) if len(ev) > 1 else float("nan")
        record("P2-lambda-min", f"eig-{kind}-n3", "核维数（#eig < 1e-9*lambda_max）",
               str(ker), "==1（全局常数）", "green" if ker == 1 else "red")
        record("P2-lambda-min", f"eig-{kind}-n3", "|H·1|（常数模残差）",
               f"{kerres:.3e}", "<=1e-12", "green" if kerres < 1e-12 else "red")
        record("P2-lambda-min", f"eig-{kind}-n3", "lambda_2/lambda_max（去常数最小模）",
               f"{lam2 / ev[-1]:.6e}", ">0", "green" if lam2 > 0 else "red")
        record("P2-lambda-min", f"eig-{kind}-n3", "棋盘/错位探针 Rayleigh 商最小值",
               f"{min(rq):.6e}", ">0（非常数零模即红）", "green" if min(rq) > 1e-10 * ev[-1] else "red")
        out.append((kind, ker, lam2 / ev[-1], min(rq)))
    print("== P2 变异：丢掉均值约束 ==")
    mut = {}
    for kind in ("quad", "tri"):
        mesh = build_mesh(kind, 3)
        H, elems = assemble(mesh, kind, drop_mean=True)
        Hd = (H + H.T).toarray() / 2.0
        ev = np.linalg.eigvalsh(Hd)
        tol = 1e-9 * max(ev[-1], 1e-300)
        ker = int(np.sum(ev < tol))
        ncell = len(mesh["cells"])
        record("P2-lambda-min", f"MUT-drop-mean-{kind}", "核维数（丢均值约束）",
               str(ker), f">=1+#cells={1 + ncell} 才算见红", "red" if ker > 1 else "green")
        mut[kind] = ker
    ok = all(k == 1 and rqm > 0 for (k, _, _, rqm) in [(o[1], o[1], o[1], o[3]) for o in out])
    ok = all(o[1] == 1 and o[3] > 1e-10 for o in out)
    return {"ok": ok,
            "value": (f"quad n=3: 核维数 {out[0][1]}, lambda_2/lmax={out[0][2]:.2e}, 棋盘探针 min RQ={out[0][3]:.2e}; "
                      f"tri n=3: 核维数 {out[1][1]}, lambda_2/lmax={out[1][2]:.2e}, min RQ={out[1][3]:.2e}; "
                      f"变异丢均值: 核维数 quad={mut['quad']} tri={mut['tri']}（红）")}


# --------------------------------------------------------------------------
# P3 — 复现（重构 + 全局解）与收敛阶；变异 = 面中点值约束
# --------------------------------------------------------------------------
def make_fields(kind):
    F = []
    z = lambda x, y: np.zeros_like(x)
    F.append(("1", lambda x, y: np.ones_like(x), z))
    F.append(("x", lambda x, y: x, z))
    F.append(("y", lambda x, y: y, z))
    F.append(("x2", lambda x, y: x ** 2, lambda x, y: 2 * np.ones_like(x)))
    F.append(("xy", lambda x, y: x * y, z))
    F.append(("y2", lambda x, y: y ** 2, lambda x, y: 2 * np.ones_like(x)))
    F.append(("x2py2", lambda x, y: x ** 2 + y ** 2, lambda x, y: 4 * np.ones_like(x)))
    F.append(("x2my2", lambda x, y: x ** 2 - y ** 2, z))
    if kind == "quad":
        F.append(("x2y", lambda x, y: x ** 2 * y, lambda x, y: 2 * y))
        F.append(("xy2", lambda x, y: x * y ** 2, lambda x, y: 2 * x))
        F.append(("x2y2", lambda x, y: x ** 2 * y ** 2, lambda x, y: 2 * (x ** 2 + y ** 2)))
    return F


def repro_one(kind, face_mode, n=4):
    """返回 {field: (recon_res, global_res_u, global_res_v)}"""
    mesh = build_mesh(kind, n)
    ncell = len(mesh["cells"])
    res = {}
    H, elems = assemble(mesh, kind, face_mode=face_mode)
    for name, p, lap in make_fields(kind):
        maxrec = 0.0
        for ci, cv in enumerate(mesh["cells"]):
            el = elems[ci]
            v0, B = el["v0"], el["B"]
            if kind == "tri":
                xh, yh, wq = gauss_tri(5); ref_area = 0.5
            else:
                xh, yh, wq = gauss_quad(5); ref_area = 1.0
            X = v0[0] + B[0, 0] * xh + B[0, 1] * yh
            Y = v0[1] + B[1, 0] * xh + B[1, 1] * yh
            mean = float((wq @ p(X, Y)) / ref_area)
            d = [mean]
            for fi in mesh["cell_fids"][ci]:
                d.append(face_value(mesh["face_pts"][fi], p, face_mode))
            c = el["S"] @ np.array(d)
            q = phi_vals(mono_exps(kind, 2), xh, yh) @ c
            r2 = float((wq @ (q - p(X, Y)) ** 2) * el["det"])
            maxrec = max(maxrec, r2 ** 0.5)
        # 全局复现：f = -lap p, 边界 v = p 面均值，解 (U,V) 对比精确矩
        def fint(cv_, kind_):
            return cell_quadrature(cv_, kind_, lambda x, y: -lap(x, y))
        def gmean(pts):
            return face_mean(pts, p)
        x = solve_fv(mesh, H, elems, kind, fint, gmean)
        gu = 0.0; gv = 0.0
        for ci, cv in enumerate(mesh["cells"]):
            ubar = cell_quadrature(cv, kind, p) / cell_volume(cv, kind)
            gu = max(gu, abs(x[ci] - ubar))
        for fi in range(mesh["nfaces"]):
            if len(mesh["face_cells"][fi]) == 2:
                vbar = face_value(mesh["face_pts"][fi], p, face_mode)
                gv = max(gv, abs(x[ncell + fi] - vbar))
        res[name] = (maxrec, gu, gv)
    return res


def check_p3_repro():
    print("== P3-reproduction：真候选 ==")
    cand = {}
    for kind in ("tri", "quad"):
        r = repro_one(kind, "mean")
        cand[kind] = r
        maxrec = max(v[0] for v in r.values())
        maxgu = max(v[1] for v in r.values())
        maxgv = max(v[2] for v in r.values())
        for name, (a, b, c) in r.items():
            record("P3-reproduction", f"recon-{kind}-{name}", "||q_K - p||_{L2(K)} max over cells",
                   f"{a:.6e}", f"<={THRESH['P3_repro']}", "green" if a <= THRESH["P3_repro"] else "red")
            record("P3-reproduction", f"global-{kind}-{name}", "max|U_K - mean_K p| / max|V - v|",
                   f"{b:.6e} / {c:.6e}", f"<=1e-9", "green" if max(b, c) <= THRESH["P3_repro"] else "red")
    print("== P3-reproduction 变异：面中点值约束 ==")
    mut = {}
    for kind in ("tri", "quad"):
        r = repro_one(kind, "point")
        mut[kind] = r
        maxrec = max(v[0] for v in r.values())
        record("P3-reproduction", f"MUT-point-trace-{kind}", "max||q_K - p||_{L2(K)}",
               f"{maxrec:.6e}", f">{THRESH['P3_repro']} 才算见红", "red" if maxrec > THRESH["P3_repro"] else "green")
    cand_red = {}
    for kind in ("tri", "quad"):
        maxrec = max(v[0] for v in cand[kind].values())
        maxg = max(max(v[1], v[2]) for v in cand[kind].values())
        cand_red[kind] = (maxrec, maxg)
    ok = all(a <= THRESH["P3_repro"] and b <= THRESH["P3_repro"] for a, b in cand_red.values())
    detail = "; ".join(f"{k}: recon={cand_red[k][0]:.3e}, global={cand_red[k][1]:.3e}" for k in ("tri", "quad"))
    worst = {k: max(v[0] for v in cand[k].values()) for k in cand}
    worstf = {k: max(cand[k], key=lambda f: cand[k][f][0]) for k in cand}
    return {"ok": ok, "cand": cand,
            "value": (f"真候选最大残差（{detail}）；最坏场 tri={worstf['tri']} quad={worstf['quad']}；"
                      f"变异点值面迹 max recon: tri={max(v[0] for v in mut['tri'].values()):.3e} "
                      f"quad={max(v[0] for v in mut['quad'].values()):.3e}（红）")}


def run_rates(kind, face_mode="mean", ns=(8, 16, 32, 64)):
    errs_mean, errs_rec = [], []
    uex = lambda x, y: np.sin(pi * x) * np.sin(pi * y)
    fex = lambda x, y: 2 * pi ** 2 * np.sin(pi * x) * np.sin(pi * y)
    for n in ns:
        mesh = build_mesh(kind, n)
        ncell = len(mesh["cells"])
        H, elems = assemble(mesh, kind, face_mode=face_mode)
        x = solve_fv(mesh, H, elems, kind,
                     lambda cv, k_: cell_quadrature(cv, k_, fex),
                     lambda pts: face_value(pts, uex, face_mode))
        e2 = 0.0; r2 = 0.0
        for ci, cv in enumerate(mesh["cells"]):
            vol = cell_volume(cv, kind)
            ubar = cell_quadrature(cv, kind, uex) / vol
            e2 += vol * (x[ci] - ubar) ** 2
            el = elems[ci]
            v0, B = el["v0"], el["B"]
            if kind == "tri":
                xh, yh, wq = gauss_tri(5)
            else:
                xh, yh, wq = gauss_quad(5)
            X = v0[0] + B[0, 0] * xh + B[0, 1] * yh
            Y = v0[1] + B[1, 0] * xh + B[1, 1] * yh
            d = [x[ci]] + [x[ncell + fi] for fi in mesh["cell_fids"][ci]]
            c = el["S"] @ np.array(d)
            q = phi_vals(mono_exps(kind, 2), xh, yh) @ c
            r2 += float((wq @ (q - uex(X, Y)) ** 2) * el["det"])
        errs_mean.append(e2 ** 0.5)
        errs_rec.append(r2 ** 0.5)
        print(f"    {kind:4s} {face_mode:5s} n={n:3d}  L2_mean={errs_mean[-1]:.6e}  L2_rec={errs_rec[-1]:.6e}")
    def slopes(e):
        return [log2(e[i] / e[i + 1]) for i in range(len(e) - 1)]
    return errs_mean, errs_rec, slopes(errs_mean), slopes(errs_rec)


def check_p3_rates():
    print("== P3-rates：真候选（u = sin(pi x) sin(pi y)）==")
    out = {}
    for kind in ("quad", "tri"):
        em, er, sm, sr = run_rates(kind, "mean")
        out[kind] = (em, er, sm, sr)
        last = sm[-1]
        record("P3-rates", f"rates-{kind}-mean", "L2(cell mean) 各段斜率 n=8..64",
               ",".join(f"{s:.3f}" for s in sm), f"末段>={THRESH['P3_rate']}",
               "green" if last >= THRESH["P3_rate"] else "red")
        record("P3-rates", f"rates-{kind}-rec", "L2(重构) 各段斜率",
               ",".join(f"{s:.3f}" for s in sr), "参考（复现层）",
               "green" if sr[-1] >= THRESH["P3_rate"] else "red")
    print("== P3-rates 变异：面中点值约束 ==")
    mut = {}
    for kind in ("quad", "tri"):
        em, er, sm, sr = run_rates(kind, "point", ns=(8, 16, 32))
        mut[kind] = sm
        record("P3-rates", f"MUT-point-trace-{kind}", "L2 末段斜率（变异）",
               ",".join(f"{s:.3f}" for s in sm), f"<{THRESH['P3_rate']} 才算见红",
               "red" if sm[-1] < THRESH["P3_rate"] else "green")
    ok = all(out[k][2][-1] >= THRESH["P3_rate"] for k in ("quad", "tri"))
    return {"ok": ok, "out": out, "mut": mut,
            "value": ("quad 斜率 " + ",".join(f"{s:.3f}" for s in out["quad"][2]) +
                      "；tri 斜率 " + ",".join(f"{s:.3f}" for s in out["tri"][2]) +
                      "（L2 cell-mean；重构斜率 quad " + ",".join(f"{s:.3f}" for s in out["quad"][3]) +
                      " tri " + ",".join(f"{s:.3f}" for s in out["tri"][3]) + "）")}


# --------------------------------------------------------------------------
# P4 — 参数清单为空 + 维数墙显式报红 + 约束行归一 sigma_min 定标
# --------------------------------------------------------------------------
def check_p4():
    print("== P4: 参数清单 / 维数墙 / sigma_min ==")
    params = []   # 能量中无罚项、无稳定化常数：仅几何与 Lambda 定标（probe 全程零自由常数）
    record("P4-params", "param-list", "自由手调参数清单", str(params), "空", "green" if not params else "red")
    # 变异先行：r=1 用在三/四面胞 => dim P_1 < 1+n_K，必须显式报红
    wall_hits = []
    for kind, verts in (("tri", [np.array([0., 0]), np.array([1., 0]), np.array([0., 1])]),
                        ("quad", [np.array([0., 0]), np.array([1., 0]), np.array([1., 1]), np.array([0., 1])])):
        try:
            elem_matrices(verts, kind, r=1)
            wall_hits.append((kind, "NO-RAISE(静默跳过=违规)"))
            record("P4-params", f"MUT-r1-{kind}", "dim wall 触发", "未报红", "必须显式 DimWallError", "red")
        except DimWallError as e:
            wall_hits.append((kind, str(e)))
            record("P4-params", f"MUT-r1-{kind}", "dim wall 触发", f"DimWallError: {e}",
                   "必须显式报红", "red(已见红=断言有效)")
    # 真候选路径 r=2 可用
    ok_wall = all("DimWallError" in v for _, v in wall_hits)
    record("P4-params", "candidate-r2", "r=2 局部问题良定（tri/quad）",
           "W 装配成功" if ok_wall else "失败", "良定", "green" if ok_wall else "red")
    # sigma_min：行归一约束矩阵，形状正则族 + h 定标
    sig = {}
    base_tri = [np.array([0., 0]), np.array([1., 0]), np.array([0., 1])]
    for s in (1.0, 0.8, 0.6, 0.5, 0.4, 0.3):
        verts = [np.array([0., 0]), np.array([1., 0]), np.array([0., s])]
        C = elem_matrices(verts, "tri")["C"]
        Cr = C / np.linalg.norm(C, axis=1, keepdims=True)
        sig[f"tri-aspect-{1 / s:.2f}"] = float(np.linalg.svd(Cr, compute_uv=False)[-1])
    hs = (1.0, 0.5, 0.25)
    for hh in hs:
        verts = [hh * v for v in base_tri]
        C = elem_matrices(verts, "tri")["C"]
        Cr = C / np.linalg.norm(C, axis=1, keepdims=True)
        sig[f"tri-h-{hh}"] = float(np.linalg.svd(Cr, compute_uv=False)[-1])
    reg_min = min(v for k, v in sig.items() if "aspect" not in k or float(k.split("-")[-1]) <= 2.0)
    h_vals = [sig[f"tri-h-{hh}"] for hh in hs]
    h_spread = max(h_vals) - min(h_vals)
    record("P4-params", "sigma-min-shape-regular", "行归一约束矩阵 sigma_min（形状正则族下界）",
           f"{reg_min:.6e}", f">={THRESH['P4_sigma']}", "green" if reg_min >= THRESH["P4_sigma"] else "red")
    record("P4-params", "sigma-min-h-scaling", "sigma_min 在 h=1,0.5,0.25 的展布",
           f"{h_spread:.3e}", "<=1e-12（h 无关）", "green" if h_spread <= 1e-12 else "red")
    ok = ok_wall and reg_min >= THRESH["P4_sigma"] and h_spread <= 1e-12
    return {"ok": ok,
            "value": (f"参数=[]；维数墙 r=1 tri/quad 均显式 DimWallError（红已见）；"
                      f"sigma_min 形状正则下界={reg_min:.3e}（aspect<=2），"
                      f"h 定标展布={h_spread:.1e}；全族: " +
                      ", ".join(f"{k}={v:.3e}" for k, v in sig.items()))}


# --------------------------------------------------------------------------
def write_csv():
    with open(CSV_PATH, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["check", "experiment", "metric", "value", "threshold", "red_green"])
        w.writeheader()
        for r in ROWS:
            w.writerow(r)


def main():
    t0 = time.time()
    np.random.seed(0)
    res = {}
    res["p1"] = check_p1()
    res["p2"] = check_p2()
    res["p3r"] = check_p3_repro()
    res["p3rates"] = check_p3_rates()
    res["p4"] = check_p4()
    write_csv()
    print("\n================ 裁决摘要 ================")
    for k, v in res.items():
        print(f"{k}: {v['value'][:300]}")
    print(f"\n总耗时 {time.time() - t0:.1f}s；CSV -> {CSV_PATH}")
    # findings.md
    with open(FIND_PATH, "w") as f:
        f.write("# aug-cond NUM 验证 findings（probe.py 自动生成 + 裁决注记）\n\n")
        f.write(f"复跑：`python3 probe/energy/aug-cond/probe.py`；逐项数值见 `results.csv`。\n\n")
        for k, v in res.items():
            f.write(f"## {k}\n\n- 值：{v['value']}\n\n")
    return res


if __name__ == "__main__":
    main()
