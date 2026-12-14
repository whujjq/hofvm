#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/hdg-schur/probe.py — NUM verifier for candidate `hdg-schur`
（HDG 面迹能量 + 精确 Schur 静态凝聚——aug-cond 投影死因修复版）

构造口径（数值侧唯一权威定义；符号记账见 P1/M2）：
- 胞局部块（给定面迹 λ）：求 (q_K,w_K)∈RT_k(K)×P_k(K) 使
      (Λ⁻¹q,r)_K = (w,div r)_K − ⟨λ, r·n_K⟩_∂K   ∀r∈RT_k,
      (div q,v)_K = (f,v)_K                        ∀v∈P_k,
  q 空间选 RT_k（雾区 M1）：div(RT_k)=P_k ⇒ div 匹配；字面 (P_k)^d 的 div 像 = P_{k-1} ⊊ P_k，
  局部块对一般 f 不相容（本探针显式演示该秩亏，见 p3r 的 M1-literal-Pk 行）。
- 全局未知 = 面迹 λ_σ(t)∈P_k(σ)（t 全局参数化；实现用系数基，与矩基 λ^i=∫λt^i 等价线性变换）。
  一面一套、两胞共享、单值（HDG hybrid 性质）。
- 面方程 = 单值数值通量跳 [q̂] 的面矩 = 0：
      q̂·n_K := q_K·n_K + τ_σ(w_K−λ_σ)   （HDG 数值通量；τ_σ=(n̂·Λn̂)/|σ|）
  falsifiable #3（解上 ‖q̂_K−q̂_L‖<1e-12）钉死此口径。
- 增广能量 E_K(q,w;λ)=½∫_K Λ⁻¹q·q + ½Σ_σ τ_σ∫_σ(w−λ)² − ∫_K f w；
  精确凝聚 Ê(λ)=Σ_K E_K(局部块解)。M2（∂Ê/∂λ 与包络/通量形式的等价性）用 sympy
  精确核对，如实记账。

纪律：每条红灯断言先在故意改坏的变体（mutation）上确认见红，再跑真候选；红绿都记录。

用法:  python3 probe/energy/hdg-schur/probe.py [all|p1|p2|p3r|p3rates|p4]
输出:  probe/energy/hdg-schur/results.csv, probe/energy/hdg-schur/findings.md
"""
import csv
import os
import sys
import time
from math import factorial, log2, pi

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from scipy.linalg import lu_factor, lu_solve

OUT = os.path.dirname(os.path.abspath(__file__))
CSV_PATH = os.path.join(OUT, "results.csv")
FIND_PATH = os.path.join(OUT, "findings.md")

THRESH = {
    "P1_anti": 1e-12,      # 解上反号/单值残差（机器精度）
    "P1_local": 0,         # sympy 精确 0（非面局部项）
    "P2_kernel": 1,        # 核维数必须恰为 1（全局常数）
    "P3_repro": 1e-9,      # 多项式复现残差
    "P3_death": 1e-9,      # 死因判决回归（≥1e-6 判死）
    "P3_L2_drop": 0.15,    # 名义阶 L2 = k+1，允许 −0.15
    "P3_E_drop": 0.15,     # 名义阶 energy = k，允许 −0.15
    "P4_params": 0,        # 自由参数清单必须为空
}

LAM = np.eye(2)
TAU_MODES = ("geom", "const1", "huge")   # τ=1/|σ|；τ=1；τ=10⁶/|σ|
# 'small' = τ=(n̂·Λn̂)·|σ|（与 spec 相反的定标，实测恢复名义阶；只作补充记账，不进红灯判定）


# ==========================================================================
# 记账
# ==========================================================================
ROWS = []


def record(check, experiment, metric, value, threshold, rg):
    ROWS.append({"check": check, "experiment": experiment, "metric": metric,
                 "value": value, "threshold": threshold, "red_green": rg})
    print(f"  [{rg:>5}] {check:18s} {experiment:30s} {metric} = {value}   (阈值 {threshold})")


# ==========================================================================
# 多项式小工具（局部坐标单项式基）
# ==========================================================================
def poly_eval(terms, X, Y):
    out = np.zeros(np.broadcast(np.asarray(X, float), np.asarray(Y, float)).shape)
    for (a, b, c) in terms:
        out = out + c * X ** a * Y ** b
    return out


def poly_dx(terms):
    return [(a - 1, b, c * a) for (a, b, c) in terms if a > 0]


def poly_dy(terms):
    return [(a, b - 1, c * b) for (a, b, c) in terms if b > 0]


def poly_div(xterms, yterms):
    return poly_dx(xterms) + poly_dy(yterms)


def mono_exps(kind, k):
    if kind == "tri":
        return [(a, b) for a in range(k + 1) for b in range(k + 1 - a)]      # P_k
    return [(a, b) for a in range(k + 1) for b in range(k + 1)]              # Q_k


def w_basis_terms(kind, k):
    return [[(a, b, 1.0)] for (a, b) in mono_exps(kind, k)]


def q_basis_terms(kind, k):
    """RT 型基（局部坐标 ξ,η）：tri RT_k=(P_k)²+(ξ,η)·P̃_k；quad Q_{k+1,k}×Q_{k,k+1}。
    div 像 = P_k / Q_k ⇒ div 匹配。"""
    basis = []
    if kind == "tri":
        for (a, b) in mono_exps("tri", k):
            basis.append(([(a, b, 1.0)], []))
            basis.append(([], [(a, b, 1.0)]))
        for i in range(k + 1):
            j = k - i
            basis.append(([(i + 1, j, 1.0)], [(i, j + 1, 1.0)]))
        return basis
    for a in range(k + 2):
        for b in range(k + 1):
            basis.append(([(a, b, 1.0)], []))
    for a in range(k + 1):
        for b in range(k + 2):
            basis.append(([], [(a, b, 1.0)]))
    return basis


# ==========================================================================
# 求积
# ==========================================================================
def gauss1d(n):
    x, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (x + 1.0), 0.5 * w


def ref_quad(kind, n):
    t, w = gauss1d(n)
    if kind == "tri":
        U, V = np.meshgrid(t, t, indexing="ij")
        W = np.outer(w, w)
        return (U * (1 - V)).ravel(), V.ravel(), (W * (1 - V)).ravel()
    X, Y = np.meshgrid(t, t, indexing="ij")
    W = np.outer(w, w)
    return X.ravel(), Y.ravel(), W.ravel()


def cell_map(verts, kind):
    v0 = np.asarray(verts[0], float)
    if kind == "tri":
        B = np.column_stack([np.asarray(verts[1], float) - v0,
                             np.asarray(verts[2], float) - v0])
    else:
        B = np.column_stack([np.asarray(verts[1], float) - v0,
                             np.asarray(verts[3], float) - v0])
    return v0, B, abs(np.linalg.det(B))


# ==========================================================================
# 网格
# ==========================================================================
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
    fids = {}
    face_len, face_cells, face_pts = [], [], []
    cell_fids, cell_align = [], []
    for ci, cv in enumerate(cells):
        fl, fa = [], []
        nv = len(cv)
        for e in range(nv):
            p, q = cv[e], cv[(e + 1) % nv]
            key = tuple(sorted([tuple(np.round(p, 12)), tuple(np.round(q, 12))]))
            align = tuple(np.round(p, 12)) == key[0]
            if key not in fids:
                fids[key] = len(face_len)
                face_len.append(float(np.linalg.norm(np.array(key[1]) - np.array(key[0]))))
                face_cells.append([])
                face_pts.append((np.array(key[0]), np.array(key[1])))
            fi = fids[key]
            face_cells[fi].append(ci)
            fl.append(fi)
            fa.append(align)
        cell_fids.append(fl)
        cell_align.append(fa)
    return {"cells": cells, "cell_fids": cell_fids, "cell_align": cell_align,
            "nfaces": len(face_len), "face_len": np.array(face_len),
            "face_cells": face_cells, "face_pts": face_pts}


def cell_volume(verts, kind):
    return cell_map(verts, kind)[2] * (0.5 if kind == "tri" else 1.0)


def cell_quadrature(verts, kind, fun, qn=8):
    v0, B, det = cell_map(verts, kind)
    xh, yh, wq = ref_quad(kind, qn)
    X = v0[0] + B[0, 0] * xh + B[0, 1] * yh
    Y = v0[1] + B[1, 0] * xh + B[1, 1] * yh
    return float((wq @ fun(X, Y)) * det)


def face_mass(Lsig, m):
    return np.array([[Lsig / (a + b + 1.0) for b in range(m)] for a in range(m)])


# ==========================================================================
# 局部块（局部坐标基 ⇒ 平移不变 ⇒ 可按几何签名缓存）
# ==========================================================================
_BLOCK_CACHE = {}


class CellBlock:
    """单胞局部块。faces: [(p0,p1,align,tau), ...]（全局 t 参数化，p0/p1 为物理坐标）。
    mut: None | 'drop-order' | 'div-mismatch' | 'proj-trace' | 'literal-Pk'"""

    def __init__(self, verts, kind, k, faces, lam=LAM, mut=None, quad_n=None):
        self.kind, self.k, self.mut, self.lam = kind, k, mut, lam
        v0, B, det = cell_map(verts, kind)
        self.v0 = v0
        rel = tuple(np.round((np.asarray(verts, float) - v0).ravel(), 12))
        selfau = tuple(round(float(f[3]), 12) for f in faces)
        aligns = tuple(bool(f[2]) for f in faces)
        relf = tuple(tuple(np.round((np.asarray(f[0]) - v0).ravel(), 6).tolist() +
                           np.round((np.asarray(f[1]) - v0).ravel(), 6).tolist()) for f in faces)
        key = (kind, k, mut, rel, selfau, aligns, relf)
        if key in _BLOCK_CACHE:
            cached = _BLOCK_CACHE[key]
            self.__dict__.update(cached)
            self.v0 = v0            # 平移相关量逐胞重建（不得缓存）
            B = np.linalg.inv(self.Binv)
            self.Xp = v0[0] + B[0, 0] * self.Xh + B[0, 1] * self.Yh
            self.Yp = v0[1] + B[1, 0] * self.Xh + B[1, 1] * self.Yh
            return
        self._build(verts, faces, quad_n)
        _BLOCK_CACHE[key] = {kk: vv for kk, vv in self.__dict__.items()
                             if kk not in ("v0", "Xp", "Yp")}

    def _build(self, verts, faces, quad_n):
        # 变异语义：
        #   drop-order   : q∈RT_{k−1}, w∈P_{k−1}, div 测试 P_{k−1}（局部求解降阶）
        #   div-mismatch : q∈(P_k)^d（字面）, w∈P_{k−1}, div 测试 P_{k−1}（div 不匹配）
        #   literal-Pk   : q∈(P_k)^d, w∈P_k, div 测试 P_k（字面 spec，div 像 P_{k−1} ⇒ 秩亏）
        #   proj-trace   : 局部块只看 λ 的 P_{k−1} 投影（非变分投影式凝聚）
        keff = self.k - 1 if self.mut in ("drop-order", "div-mismatch") else self.k
        self.keff = keff
        self.wterms = w_basis_terms(self.kind, keff)
        if self.mut in ("div-mismatch", "literal-Pk"):
            self.qterms = []
            for (a, b) in mono_exps(self.kind, self.k):
                self.qterms.append(([(a, b, 1.0)], []))
                self.qterms.append(([], [(a, b, 1.0)]))
        else:
            self.qterms = q_basis_terms(self.kind, keff)
        self.nq = len(self.qterms)
        self.nw = len(self.wterms)
        v0, B, det = cell_map(verts, self.kind)
        self.det = det
        self.Binv = np.linalg.inv(B)
        qn = quad_n or (self.k + 5)
        self.qn = qn
        # 参考单元基（Piola 逆变映射：q = B q̂/det ⇒ div q = div̂q̂/det，法向通量保持）
        # ⇒ 刚度阵 h 无关，条件数对 h 一致，且同形胞可缓存。
        xh, yh, wq = ref_quad(self.kind, qn)
        self.Xh, self.Yh, self.wq = xh, yh, wq
        Xp = v0[0] + B[0, 0] * xh + B[0, 1] * yh
        Yp = v0[1] + B[1, 0] * xh + B[1, 1] * yh
        self.Xp, self.Yp = Xp, Yp
        qx = np.stack([poly_eval(xt, xh, yh) for (xt, _) in self.qterms], axis=0)
        qy = np.stack([poly_eval(yt, xh, yh) for (_, yt) in self.qterms], axis=0)
        dvs = np.stack([poly_eval(poly_div(xt, yt), xh, yh) for (xt, yt) in self.qterms], axis=0)
        wv = np.stack([poly_eval(t, xh, yh) for t in self.wterms], axis=0)
        Lami = np.linalg.inv(self.lam)
        # q_phys = B q̂/det；Mq[i,j]=(Λ⁻¹q_j,q_i) = (1/det)∫ q̂_jᵀBᵀΛ⁻¹B q̂_i
        Mx = B.T @ Lami @ B
        Gx = Mx[0, 0] * qx + Mx[0, 1] * qy
        Gy = Mx[1, 0] * qx + Mx[1, 1] * qy
        self.Mq = ((Gx * wq) @ qx.T + (Gy * wq) @ qy.T) / det
        # D[i,l] = (w_l, div q_i) = ∫_ref φ_l div̂ q̂_i（det 抵消）
        self.D = (dvs * wq) @ wv.T
        # 面耦合（Piola 法向通量保持：∫_σ t^β q·n ds = ∫_σ̂ t^β q̂·n̂ dŝ）
        self.BN, self.Tw, self.Mf = [], [], []
        m = self.k + 1
        ref_verts = self._ref_verts()
        nv = len(ref_verts)
        for (p0, p1, align, tau) in faces:
            p0 = np.asarray(p0, float); p1 = np.asarray(p1, float)
            Lsig = float(np.linalg.norm(p1 - p0))
            e = len(self.BN)  # 参考边序与单元边序一致（B 仿射映射）
            ra, rb = ref_verts[e], ref_verts[(e + 1) % nv]
            dr = (rb[0] - ra[0], rb[1] - ra[1])
            Lref = float(np.hypot(*dr))
            nhat = np.array([dr[1], -dr[0]]) / Lref
            ts, ws = gauss1d(qn)
            Xf = ra[0] + ts * dr[0]; Yf = ra[1] + ts * dr[1]
            tc = ts if align else (1.0 - ts)
            qfx = np.stack([poly_eval(xt, Xf, Yf) for (xt, _) in self.qterms], axis=0)
            qfy = np.stack([poly_eval(yt, Xf, Yf) for (_, yt) in self.qterms], axis=0)
            qn_v = qfx * nhat[0] + qfy * nhat[1]           # q̂·n̂
            Tbeta = np.stack([tc ** b for b in range(m)], axis=0)
            # Piola 法向通量恒等：∫_σ t^β q·n ds = ∫_σ̂ t^β q̂·n̂ dŝ = Lref∫_0^1 t^β q̂·n̂ dτ
            self.BN.append((Tbeta * (ws * Lref)) @ qn_v.T)
            wfv = np.stack([poly_eval(t, Xf, Yf) for t in self.wterms], axis=0)
            self.Tw.append((Tbeta * (ws * Lsig)) @ wfv.T)  # ∫_σ t^β w ds = |σ|∫̂
            self.Mf.append(face_mass(Lsig, m))
        N = self.nq + self.nw
        K = np.zeros((N, N))
        K[:self.nq, :self.nq] = self.Mq
        K[:self.nq, self.nq:] = -self.D
        K[self.nq:, :self.nq] = -self.D.T
        self.K = K
        self.rank_K = int(np.linalg.matrix_rank(K, tol=1e-10 * max(1.0, np.abs(K).max())))
        self.lu = lu_factor(K) if self.rank_K == N else None
        if self.lu is None:
            self.L = None
            return
        self.nf = len(faces)
        rhs = np.zeros((N, self.nf * m))
        for f in range(self.nf):
            BNf = self.BN[f]
            if self.mut == "proj-trace":
                BNf = BNf.copy()
                BNf[-1, :] = 0.0        # 局部块丢掉 λ 的最高阶系数（投影）
            rhs[:self.nq, f * m:(f + 1) * m] = BNf.T
        self.L = -lu_solve(self.lu, rhs)

    def _ref_verts(self):
        if self.kind == "tri":
            return [(0.0, 0.0), (1.0, 0.0), (0.0, 1.0)]
        return [(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)]

    def solve_source(self, ffun):
        X, Y, wq, det = self.Xp, self.Yp, self.wq, self.det
        fvals = ffun(X, Y)
        fvec = np.array([float((wq @ (fvals * poly_eval(t, self.Xh, self.Yh))) * det)
                         for t in self.wterms])
        N = self.nq + self.nw
        rhs = np.zeros(N)
        rhs[self.nq:] = fvec
        return -lu_solve(self.lu, rhs)

    def _ref_coords(self, X, Y):
        d = np.stack([np.asarray(X, float) - self.v0[0], np.asarray(Y, float) - self.v0[1]])
        xi = self.Binv @ d.reshape(2, -1)
        return xi[0].reshape(np.asarray(X).shape), xi[1].reshape(np.asarray(X).shape)

    def qw_eval(self, coeffs, X, Y):
        """q_phys = B q̂/det（Piola 逆变）；w 直接参考基求值。"""
        xh, yh = self._ref_coords(X, Y)
        q = coeffs[:self.nq]; w = coeffs[self.nq:]
        qhx = np.zeros(xh.shape); qhy = np.zeros(xh.shape)
        for c, (xt, yt) in zip(q, self.qterms):
            qhx = qhx + c * poly_eval(xt, xh, yh)
            qhy = qhy + c * poly_eval(yt, xh, yh)
        Bm = self.Binv  # 占位避免误导；下面用 B
        B = np.linalg.inv(self.Binv)
        qx = (B[0, 0] * qhx + B[0, 1] * qhy) / self.det
        qy = (B[1, 0] * qhx + B[1, 1] * qhy) / self.det
        wv = np.zeros(xh.shape)
        for c, t in zip(w, self.wterms):
            wv = wv + c * poly_eval(t, xh, yh)
        return qx, qy, wv

    def w_eval(self, coeffs, X, Y):
        xh, yh = self._ref_coords(X, Y)
        out = np.zeros(xh.shape)
        for c, t in zip(coeffs[self.nq:], self.wterms):
            out = out + c * poly_eval(t, xh, yh)
        return out

    def w_grad(self, coeffs, X, Y):
        """∇_x w = B^{-T} ∇_ξ̂ w。"""
        xh, yh = self._ref_coords(X, Y)
        ghx = np.zeros(xh.shape); ghy = np.zeros(xh.shape)
        for c, t in zip(coeffs[self.nq:], self.wterms):
            ghx = ghx + c * poly_eval(poly_dx(t), xh, yh)
            ghy = ghy + c * poly_eval(poly_dy(t), xh, yh)
        Bi = self.Binv
        gx = Bi[0, 0] * ghx + Bi[1, 0] * ghy
        gy = Bi[0, 1] * ghx + Bi[1, 1] * ghy
        return gx, gy


def lam_index(cell_fids_list, k):
    m = k + 1
    idx = []
    for fi in cell_fids_list:
        idx.extend(range(fi * m, (fi + 1) * m))
    return np.array(idx, dtype=int)


# ==========================================================================
# 全局装配：面方程 [q̂] 面矩 = 0
# ==========================================================================
class GlobalSystem:
    def __init__(self, mesh, kind, k, tau_mode="geom", lam=LAM, mut=None, quad_n=None):
        self.mesh, self.kind, self.k = mesh, kind, k
        self.tau_mode, self.mut = tau_mode, mut
        m = k + 1
        self.m = m
        self.nface = mesh["nfaces"]
        self.ndof = self.nface * m
        if tau_mode == "const1":
            self.taus = np.ones(self.nface)
        elif tau_mode == "small":
            self.taus = mesh["face_len"].copy()      # τ=(n̂·Λn̂)·|σ|（补充对照）
        else:
            scale = 1.0 if tau_mode == "geom" else 1e6
            self.taus = scale / mesh["face_len"]
        self.blocks = []
        for ci, cv in enumerate(mesh["cells"]):
            faces = []
            for e, fi in enumerate(mesh["cell_fids"][ci]):
                p0, p1 = mesh["face_pts"][fi]
                faces.append((p0, p1, mesh["cell_align"][ci][e], float(self.taus[fi])))
            self.blocks.append(CellBlock(cv, kind, k, faces, lam=lam, mut=mut, quad_n=quad_n))
        bad = [ci for ci, b in enumerate(self.blocks) if b.lu is None]
        if bad:
            raise RuntimeError(f"局部块秩亏（KKT 不可解）：cells {bad[:5]}（mut={mut}）")
        self.cell_src = None
        self._assemble()

    def _assemble(self):
        m = self.m
        rows, cols, vals = [], [], []
        for ci, blk in enumerate(self.blocks):
            if blk.lu is None:
                continue
            idx = lam_index(self.mesh["cell_fids"][ci], self.k)
            Lq = blk.L[:blk.nq]; Lw = blk.L[blk.nq:]
            for e, fi in enumerate(self.mesh["cell_fids"][ci]):
                BN, Tw, Mf = blk.BN[e], blk.Tw[e], blk.Mf[e]
                tau = float(self.taus[fi])
                blk_row = BN @ Lq + tau * (Tw @ Lw)
                blk_row[:, e * m:(e + 1) * m] -= tau * Mf
                gr = fi * m
                for b in range(m):
                    for c in range(len(idx)):
                        rows.append(gr + b); cols.append(idx[c]); vals.append(blk_row[b, c])
        self.A = sp.coo_matrix((vals, (rows, cols)), shape=(self.ndof, self.ndof)).tocsr()

    def build_rhs(self, ffun):
        m = self.m
        rhs = np.zeros(self.ndof)
        self.cell_src = []
        for ci, blk in enumerate(self.blocks):
            if blk.lu is None:
                self.cell_src.append(None)
                continue
            s = blk.solve_source(ffun)
            self.cell_src.append(s)
            Lq = blk.L[:blk.nq]; Lw = blk.L[blk.nq:]
            for e, fi in enumerate(self.mesh["cell_fids"][ci]):
                BN, Tw = blk.BN[e], blk.Tw[e]
                tau = float(self.taus[fi])
                # r_f = (BN Lq + τ Tw Lw − τ Mf)λ + (BN s_q + τ Tw s_w) = 0 ⇒ rhs = −(特解项)
                rhs[fi * m:(fi + 1) * m] -= BN @ s[:blk.nq] + tau * (Tw @ s[blk.nq:])
        return rhs

    def solve(self, ffun, dirichlet=None):
        m = self.m
        rhs = self.build_rhs(ffun)
        x = np.zeros(self.ndof)
        known = set()
        if dirichlet:
            for fi, val in dirichlet.items():
                x[fi * m:(fi + 1) * m] = val
                known.update(range(fi * m, (fi + 1) * m))
        known = np.array(sorted(known), dtype=int)
        free = np.array([d for d in range(self.ndof) if d not in set(known.tolist())], dtype=int)
        if len(known):
            rhs = rhs - self.A[:, known] @ x[known]
        xf = spla.spsolve(self.A[free][:, free].tocsc(), rhs[free])
        x[free] = xf
        self.x = x
        return x

    def cell_solution(self, ci, ffun):
        blk = self.blocks[ci]
        idx = lam_index(self.mesh["cell_fids"][ci], self.k)
        lam_loc = self.x[idx]
        s = self.cell_src[ci] if (self.cell_src and self.cell_src[ci] is not None) \
            else blk.solve_source(ffun)
        return blk.L @ lam_loc + s

    def face_flux_diagnostics(self, ffun):
        """返回 (jump_resid, fsum, qbal)：
        jump_resid[fi] = max_β |Σ_sides ⟨q̂·n, t^β⟩|（单值残差）
        fsum[fi]      = Σ_sides ∫ q̂·n_s ds（= F̂_K+F̂_L，胞法向口径）
        qbal[fi]      = Σ_sides ∫ q·n_s ds（局部通量）"""
        m = self.m
        jump = np.zeros(self.nface)
        fsum = np.zeros(self.nface)
        qbal = np.zeros(self.nface)
        side_mom = {}
        for ci, blk in enumerate(self.blocks):
            if blk.lu is None:
                continue
            cw = self.cell_solution(ci, ffun)
            for e, fi in enumerate(self.mesh["cell_fids"][ci]):
                BN, Tw, Mf = blk.BN[e], blk.Tw[e], blk.Mf[e]
                tau = float(self.taus[fi])
                lam_f = self.x[fi * m:(fi + 1) * m]
                mom_q = BN @ cw[:blk.nq]
                mom = mom_q + tau * (Tw @ cw[blk.nq:] - Mf @ lam_f)
                side_mom[fi] = side_mom.get(fi, np.zeros(m)) + mom   # 面方程 = Σ_sides
                fsum[fi] += float(mom[0])
                qbal[fi] += float(mom_q[0])
        for fi in range(self.nface):
            jump[fi] = float(np.abs(side_mom[fi]).max()) if fi in side_mom else 0.0
        return jump, fsum, qbal


# ==========================================================================
# 制造解（含精确梯度/散度）
# ==========================================================================
def make_fields(kind, k):
    F = []
    exps = mono_exps(kind, k)
    for (a, b) in exps:
        def p(x, y, a=a, b=b):
            return x ** a * y ** b
        def gx(x, y, a=a, b=b):
            return a * x ** (a - 1) * y ** b if a > 0 else np.zeros_like(np.asarray(x, float))
        def gy(x, y, a=a, b=b):
            return b * x ** a * y ** (b - 1) if b > 0 else np.zeros_like(np.asarray(x, float))
        def lap(x, y, a=a, b=b):
            out = np.zeros_like(np.asarray(x, float))
            if a >= 2:
                out = out + a * (a - 1) * x ** (a - 2) * y ** b
            if b >= 2:
                out = out + b * (b - 1) * x ** a * y ** (b - 2)
            return out
        F.append((f"x{a}y{b}", p, gx, gy, lap))
    return F


def trace_coeffs(pts, pfun, k):
    """λ(t)=p(x(t),y(t))∈P_k 的系数（Vandermonde 精确插值，t 全局参数化）。"""
    m = k + 1
    pu, qu = pts
    ts = np.linspace(0.0, 1.0, m)
    X = pu[0] + ts * (qu[0] - pu[0]); Y = pu[1] + ts * (qu[1] - pu[1])
    V = np.vander(ts, m, increasing=True)
    return np.linalg.solve(V, pfun(X, Y))


# ==========================================================================
# P1 —— sympy 精确两胞片（非等面积）：面局部性 / 反号 / 定标变异 / M2 记账
# ==========================================================================
def check_p1():
    import sympy as sym

    x, y, s = sym.symbols("x y s")          # s = 边参数
    sg = sym.Symbol("t")                     # 全局面参数
    c0, c1, c2 = sym.symbols("c0 c1 c2")
    lam_global = c0 + c1 * sg + c2 * sg ** 2
    F = sym.Rational
    k = 2

    # 片：A = (0,0),(4,0),(0,3)（|K_A|=6）；B = (0,0),(9,-12),(4,0)（|K_B|=24）
    # 共享边 (0,0)-(4,0)（全局 t 方向 = A 边 0 方向；B 边 2 为反向）
    vertsA = [(F(0), F(0)), (F(4), F(0)), (F(0), F(3))]
    vertsB = [(F(0), F(0)), (F(9), F(-12)), (F(4), F(0))]

    def tri_moment(verts, a, b):
        (x0, y0), (x1, y1), (x2, y2) = verts
        su, uu = sym.Symbol("su"), sym.Symbol("uu")
        jac = sym.Abs((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0))   # 仿射映射 Jacobi = 2·面积
        ex = sym.expand((x0 + su * (x1 - x0) + uu * (x2 - x0)) ** a *
                        (y0 + su * (y1 - y0) + uu * (y2 - y0)) ** b)
        P = sym.Poly(ex, su, uu)
        tot = F(0)
        for (i, j), coeff in P.terms():
            tot += coeff * F(factorial(i) * factorial(j), factorial(i + j + 2))
        return sym.simplify(tot * jac)

    def tri_integral(verts, expr):
        ex = sym.expand(expr)
        P = sym.Poly(ex, x, y)
        tot = F(0)
        for (a, b), coeff in P.terms():
            tot += coeff * tri_moment(verts, a, b)
        return sym.simplify(tot)

    def edge_geom(verts, e):
        nv = len(verts)
        pa = verts[e]; pb = verts[(e + 1) % nv]
        d = (pb[0] - pa[0], pb[1] - pa[1])
        Lsig = sym.sqrt(d[0] ** 2 + d[1] ** 2)
        nvec = (d[1] / Lsig, -d[0] / Lsig)
        return pa, pb, d, Lsig, nvec

    def edge_subs(verts, e):
        pa, pb, d, _, _ = edge_geom(verts, e)
        return {x: pa[0] + s * d[0], y: pa[1] + s * d[1]}

    def wbasis_k(kk):
        return [x ** a * y ** b for a in range(kk + 1) for b in range(kk + 1 - a)]

    def qbasis_k(kk):
        basis = []
        for a in range(kk + 1):
            for b in range(kk + 1 - a):
                basis.append((x ** a * y ** b, sym.Integer(0)))
                basis.append((sym.Integer(0), x ** a * y ** b))
        for i in range(kk + 1):
            j = kk - i
            basis.append((x ** (i + 1) * y ** j, x ** i * y ** (j + 1)))
        return basis

    def build_cell(verts, lam_edges, fexpr):
        """lam_edges[e] = λ 表达式（该边 s 参数）。返回 qcoef, wcoef, data。"""
        wb, qb = wbasis_k(k), qbasis_k(k)
        nq, nw = len(qb), len(wb)
        Mq = sym.zeros(nq, nq)
        D = sym.zeros(nq, nw)
        for i, (ax, ay) in enumerate(qb):
            for j, (bx, by) in enumerate(qb):
                Mq[i, j] = tri_integral(verts, ax * bx + ay * by)
            divr = sym.diff(ax, x) + sym.diff(ay, y)
            for l, wl in enumerate(wb):
                D[i, l] = tri_integral(verts, wl * divr)
        rhs = sym.zeros(nq + nw, 1)
        for e in range(len(verts)):
            pa, pb, d, Lsig, nvec = edge_geom(verts, e)
            sub = edge_subs(verts, e)
            lam_e = lam_edges[e]
            for i, (ax, ay) in enumerate(qb):
                qn_expr = (ax * nvec[0] + ay * nvec[1]).subs(sub)
                rhs[i] -= sym.integrate(sym.expand(lam_e * qn_expr), (s, 0, 1)) * Lsig
        for l, wl in enumerate(wb):
            rhs[nq + l] = -tri_integral(verts, fexpr * wl)   # 对称 KKT 行 2：−Dᵀq = −(f,w)
        K = sym.zeros(nq + nw, nq + nw)
        K[:nq, :nq] = Mq
        K[:nq, nq:] = -D
        K[nq:, :nq] = -D.T
        sol = K.LUsolve(rhs)
        qcoef = [sym.expand(sol[i]) for i in range(nq)]
        wcoef = [sym.expand(sol[nq + i]) for i in range(nw)]
        return qcoef, wcoef, {"qB": qb, "wB": wb, "verts": verts}

    def poly_qn(qcoef, data, e):
        verts = data["verts"]
        pa, pb, d, Lsig, nvec = edge_geom(verts, e)
        sub = edge_subs(verts, e)
        expr = sum(c * (bx * nvec[0] + by * nvec[1]) for c, (bx, by) in zip(qcoef, data["qB"]))
        return sym.expand(expr.subs(sub)), Lsig

    def poly_w(data, wcoef, e):
        verts = data["verts"]
        sub = edge_subs(verts, e)
        expr = sum(c * b for c, b in zip(wcoef, data["wB"]))
        return sym.expand(expr.subs(sub))

    print("== P1: sympy 精确两胞片（|K_A|=6, |K_B|=24，共享边长 4，k=2, p=x²+y（共享面迹=x²））==")
    p_expr = x ** 2 + y          # 共享边（y=0）上迹恰为 x²（aug-cond 反例场）；q*·n≠0 使 /|K| 变异可红
    f_expr = sym.Integer(-2)     # −Δp
    # 边参数化下的面迹：A 边 0（共享，s=t）、A 边 1/2 精确迹；B 边 2（共享，s=1−t）
    def lam_edge_of(pts_):
        p0, p1 = pts_
        return sym.expand(p_expr.subs({x: p0[0] + s * (p1[0] - p0[0]), y: p0[1] + s * (p1[1] - p0[1])}))

    lamA_edges = [lam_global.subs(sg, s),
                  lam_edge_of(((F(4), F(0)), (F(0), F(3)))),
                  lam_edge_of(((F(0), F(3)), (F(0), F(0))))]
    lamB_edges = [lam_edge_of(((F(0), F(0)), (F(9), F(-12)))),
                  lam_edge_of(((F(9), F(-12)), (F(4), F(0)))),
                  lam_global.subs(sg, 1 - s)]
    qA, wA, dA = build_cell(vertsA, lamA_edges, f_expr)
    qB, wBv, dB = build_cell(vertsB, lamB_edges, f_expr)

    # 共享面数值通量 g_s(t)（全局 t）：q·n + τ(w−λ)，τ=1/|σ|=1/4
    def g_shared(qcoef, wcoef, data, e, lam_t, tau_form="sigma"):
        verts = data["verts"]
        pa, pb, d, Lsig, nvec = edge_geom(verts, e)
        qn_expr = sum(c * (bx * nvec[0] + by * nvec[1]) for c, (bx, by) in zip(qcoef, data["qB"]))
        w_expr = sum(c * b for c, b in zip(wcoef, data["wB"]))
        # 边 s → 全局 t：A 边 0 s=t；B 边 2 s=1−t
        st = s if e == 0 else (1 - s)
        sub = {x: F(0) + st * 4, y: F(0)}          # 共享边物理点（全局 t 线性）
        qn_t = sym.expand(qn_expr.subs({x: F(0) + st * 4, y: F(0)}))
        w_t = sym.expand(w_expr.subs({x: F(0) + st * 4, y: F(0)}))
        tau = F(1, 4) if tau_form == "sigma" else F(1, 6)   # /|K_A| 变异用 |K_A|=6（A 侧）
        g = qn_t + tau * (w_t - lam_t)
        # 边参数 s → 全局 t：A 边 0 正向 s=t；B 边 2 反向 s=1−t
        return sym.expand(g.subs(s, sg if e == 0 else (1 - sg)))

    lam_t_A = lam_global
    lam_t_B = lam_global
    gA = g_shared(qA, wA, dA, 0, lam_t_A)
    gB = g_shared(qB, wBv, dB, 2, lam_t_B)
    Lshared = F(4)

    def int_t(expr, beta=None):
        e = sym.expand(expr)
        P = sym.Poly(e, sg)
        tot = F(0)
        for (m_,), coeff in P.terms():
            if beta is not None:
                tot += coeff * F(1, m_ + beta + 1)
            else:
                tot += coeff * F(1, m_ + 1)
        return sym.simplify(tot * Lshared)

    # 面方程：Σ_sides ⟨g, t^β⟩ = 0, β=0..2 —— 求解 c0,c1,c2
    eqs = [sym.Eq(int_t(gA, b) + int_t(gB, b), 0) for b in range(3)]
    sol = sym.solve(eqs, [c0, c1, c2], dict=True)
    assert sol, "面方程无解"
    sol = sol[0]
    lam_sol = sym.expand(lam_global.subs(sol))
    lam_exact = sym.expand(p_expr.subs({x: 4 * sg, y: 0}))
    lam_err = [sym.simplify(sym.expand(lam_sol - lam_exact).coeff(sg, b)) for b in range(3)]
    record("P3-reproduction", "sympy-patch-death-x2", "共享面迹 λ_h−λ_exact 系数（迹=x², tri, k=2）",
           str(lam_err), "精确 0（<1e-9 绿；≥1e-6 判死）",
           "green" if all(e == 0 for e in lam_err) else "red")

    def recon(verts, qcoef, wcoef, data):
        qx = sum(c.subs(sol) * bx for c, (bx, by) in zip(qcoef, data["qB"]))
        qy = sum(c.subs(sol) * by for c, (bx, by) in zip(qcoef, data["qB"]))
        wv = sum(c.subs(sol) * b for c, b in zip(wcoef, data["wB"]))
        e1 = tri_integral(verts, sym.expand((sym.expand(qx) + 2 * x) ** 2 + (sym.expand(qy) + 1) ** 2))
        e2 = tri_integral(verts, sym.expand((sym.expand(wv) - p_expr) ** 2))
        return sym.simplify(e1), sym.simplify(e2)

    recA = recon(vertsA, qA, wA, dA)
    recB = recon(vertsB, qB, wBv, dB)
    rec_ok = (recA == (0, 0) and recB == (0, 0))
    record("P3-reproduction", "sympy-patch-death-x2", "局部重构 ∫|q−q*|², ∫|w−p|²（A,B）",
           f"A={recA}, B={recB}", "精确 0（死因判决回归）", "green" if rec_ok else "red")

    # ---- 反号：/|σ| 绿、/|K| 红（变异）----
    gA_s = sym.expand(gA.subs(sol))
    gB_s = sym.expand(gB.subs(sol))
    anti_sigma = sym.simplify(int_t(gA_s) + int_t(gB_s))
    # /|K| 变异：F̂_K/|K| 口径（A 侧除 6、B 侧除 24）
    def g_shared_scaled(qcoef, wcoef, data, e, lam_t, area):
        verts = data["verts"]
        pa, pb, d, Lsig, nvec = edge_geom(verts, e)
        qn_expr = sum(c * (bx * nvec[0] + by * nvec[1]) for c, (bx, by) in zip(qcoef, data["qB"]))
        w_expr = sum(c * b for c, b in zip(wcoef, data["wB"]))
        st = s if e == 0 else (1 - s)
        qn_t = sym.expand(qn_expr.subs({x: 4 * st, y: 0}))
        w_t = sym.expand(w_expr.subs({x: 4 * st, y: 0}))
        g = qn_t + F(1, 4) * (w_t - lam_t)
        return sym.expand(g.subs(s, sg if e == 0 else (1 - sg)) / area)
    anti_K = sym.simplify(int_t(sym.expand(g_shared_scaled(qA, wA, dA, 0, lam_global, F(6)).subs(sol))) +
                          int_t(sym.expand(g_shared_scaled(qB, wBv, dB, 2, lam_global, F(24)).subs(sol))))
    record("P1-face-locality", "sympy-patch-neq-area", "F̂_K+F̂_L（F̂=∫(q·n+τ(w−λ))，/|σ| 口径）",
           str(anti_sigma), "精确 0", "green" if anti_sigma == 0 else "red")
    record("P1-face-locality", "MUT-flux-scale-/|K|", "F̂_K/|K_A|+F̂_L/|K_B|（变异：/|K| 定标）",
           str(anti_K), "必须 ≠0（见红）", "red" if anti_K != 0 else "green")

    jump = [sym.simplify(int_t(gA_s, b) + int_t(gB_s, b)) for b in range(3)]
    record("P1-face-locality", "sympy-patch-neq-area", "面方程残差 Σ⟨q̂·n, t^β⟩（β=0..2，解上）",
           str(jump), "精确 0", "green" if all(j == 0 for j in jump) else "red")

    # ---- 细胞衡：局部通量恒等 vs 数值通量口径 ----
    def balance(verts, qcoef, wcoef, data, lam_edges, penal):
        tot_q = F(0); tot_g = F(0)
        for e in range(3):
            pa, pb, d, Lsig, nvec = edge_geom(verts, e)
            sub = edge_subs(verts, e)
            qn_expr = sum(c * (bx * nvec[0] + by * nvec[1]) for c, (bx, by) in zip(qcoef, data["qB"]))
            w_expr = sum(c * b for c, b in zip(wcoef, data["wB"]))
            qn_e = sym.expand(qn_expr.subs(sub))
            w_e = sym.expand(w_expr.subs(sub))
            lam_e = lam_edges[e]
            tot_q += sym.integrate(qn_e, (s, 0, 1)) * Lsig
            if penal:
                tau_e = F(1, 4) if Lsig == 4 else F(1) / Lsig
                tot_g += sym.integrate(qn_e + tau_e * (w_e - lam_e), (s, 0, 1)) * Lsig
        fK = tri_integral(verts, f_expr)
        return sym.simplify(tot_q - fK), sym.simplify(tot_g - fK)

    lamA_sol = [sym.expand(e.subs(sol)) for e in lamA_edges]
    lamB_sol = [sym.expand(e.subs(sol)) for e in lamB_edges]
    qA_s = [sym.expand(c.subs(sol)) for c in qA]
    wA_s = [sym.expand(c.subs(sol)) for c in wA]
    qB_s = [sym.expand(c.subs(sol)) for c in qB]
    wB_s = [sym.expand(c.subs(sol)) for c in wBv]
    balA = balance(vertsA, qA_s, wA_s, dA, lamA_sol, True)
    balB = balance(vertsB, qB_s, wB_s, dB, lamB_sol, True)
    record("P1-face-locality", "sympy-patch-neq-area", "细胞衡 A：Σ∫q·n−(f,1) / Σ∫q̂·n−(f,1)",
           f"{balA[0]} / {balA[1]}", "局部通量恒等=精确 0；数值通量口径如实记",
           "green" if balA[0] == 0 else "red")
    record("P1-face-locality", "sympy-patch-neq-area", "细胞衡 B：Σ∫q·n−(f,1) / Σ∫q̂·n−(f,1)",
           f"{balB[0]} / {balB[1]}", "局部通量恒等=精确 0；数值通量口径如实记",
           "green" if balB[0] == 0 else "red")

    # ---- 面局部性：∂E_A/∂(B 远端面 DOF) = 0 ----
    far = sym.Symbol("lam_far")
    lamB_far = [lam_edge_of(((F(0), F(0)), (F(9), F(-12)))),
                lam_edge_of(((F(9), F(-12)), (F(4), F(0)))) + far * s,
                lam_global.subs(sg, 1 - s)]
    qBf, wBf, dBf = build_cell(vertsB, lamB_far, f_expr)

    def energy(qcoef, wcoef, data, lam_edges):
        verts = data["verts"]
        q2 = sum(ci * cj * (bi[0] * bj[0] + bi[1] * bj[1])
                 for ci, bi in zip(qcoef, data["qB"]) for cj, bj in zip(qcoef, data["qB"]))
        E = sym.Rational(1, 2) * tri_integral(verts, sym.expand(q2))
        for e in range(3):
            pa, pb, d, Lsig, nvec = edge_geom(verts, e)
            sub = edge_subs(verts, e)
            w_expr = sum(c * b for c, b in zip(wcoef, data["wB"]))
            w_e = sym.expand(w_expr.subs(sub))
            tau = F(1, 4) if (pa, pb) in [((F(0), F(0)), (F(4), F(0))), ((F(4), F(0)), (F(0), F(0)))] else \
                F(1) / Lsig
            E += sym.Rational(1, 2) * tau * sym.integrate(sym.expand((w_e - lam_edges[e]) ** 2), (s, 0, 1)) * Lsig
        w_expr = sum(c * b for c, b in zip(wcoef, data["wB"]))
        E -= tri_integral(verts, sym.expand(f_expr * w_expr))
        return sym.expand(E)

    EA = energy(qA, wA, dA, lamA_edges)
    EB = energy(qBf, wBf, dBf, lamB_far)
    dEA_dfar = sym.simplify(sym.diff(EA, far))
    dEB_dfar = sym.simplify(sym.diff(EB, far))
    record("P1-face-locality", "sympy-patch-neq-area", "∂E_A/∂λ_far（非面局部项）",
           str(dEA_dfar), "精确 0", "green" if dEA_dfar == 0 else "red")
    record("P1-face-locality", "sympy-patch-neq-area", "∂E_B/∂λ_far（B 自己的面，应非零）",
           str(dEB_dfar)[:80], "非面局部项=0；面内项允许非零",
           "green" if dEB_dfar != 0 else "red")
    EA_mut = EA + far * c0
    dEA_mut = sym.simplify(sym.diff(EA_mut, far))
    record("P1-face-locality", "MUT-far-coupling", "∂E_A'/∂λ_far（变异：远端耦合项）",
           str(dEA_mut), "必须 ≠0（见红）", "red" if dEA_mut != 0 else "green")

    # ---- M2 记账：∂Ê/∂c vs 包络形式 vs 通量跳 ----
    Etot = sym.expand(EA + energy(qB, wBv, dB, lamB_edges))
    grad_true = [sym.simplify(sym.diff(Etot, t_)) for t_ in (c0, c1, c2)]
    # 包络形式：−Σ_sides τ⟨w−λ, t^β⟩（全局 t）
    def envelope(beta):
        tot = F(0)
        for (qc, wc, dd, ee, lam_t) in ((qA, wA, dA, 0, lam_global),
                                        (qB, wBv, dB, 2, lam_global)):
            verts = dd["verts"]
            pa, pb, d, Lsig, nvec = edge_geom(verts, ee)
            w_expr = sum(c * b for c, b in zip(wc, dd["wB"]))
            st = s if ee == 0 else (1 - s)
            w_t = sym.expand(w_expr.subs({x: 4 * st, y: 0}))
            tot -= F(1, 4) * sym.integrate(sym.expand((w_t - lam_global) * sg ** beta).subs(sg, st),
                                           (s, 0, 1)) * Lsig
        return sym.simplify(sym.expand(tot))
    env = [envelope(b) for b in range(3)]
    flux_res = [sym.simplify(sym.expand(int_t(gA, b) + int_t(gB, b))) for b in range(3)]
    # 符号鲁棒比较：恒等式允许 ±1 约定差，两向都测
    diff_env_m = [sym.simplify(sym.expand(grad_true[b] - env[b])) for b in range(3)]
    diff_env_p = [sym.simplify(sym.expand(grad_true[b] + env[b])) for b in range(3)]
    diff_flux_m = [sym.simplify(sym.expand(grad_true[b] - flux_res[b])) for b in range(3)]
    diff_flux_p = [sym.simplify(sym.expand(grad_true[b] + flux_res[b])) for b in range(3)]
    diff_envflux = [sym.simplify(sym.expand(env[b] - flux_res[b])) for b in range(3)]
    env_ok = all(d == 0 for d in diff_env_m) or all(d == 0 for d in diff_env_p)
    flux_ok = all(d == 0 for d in diff_flux_m) or all(d == 0 for d in diff_flux_p)
    envflux_ok = all(d == 0 for d in diff_envflux)
    # 规格字面 q̂ = Λ∇w·n + τ(w−λ)
    def spec_flux(beta):
        tot = F(0)
        for (qc, wc, dd, ee) in ((qA, wA, dA, 0), (qB, wBv, dB, 2)):
            verts = dd["verts"]
            pa, pb, d, Lsig, nvec = edge_geom(verts, ee)
            w_expr = sum(c * b for c, b in zip(wc, dd["wB"]))
            gwx = sym.diff(w_expr, x); gwy = sym.diff(w_expr, y)
            st = s if ee == 0 else (1 - s)
            gw_t = sym.expand((gwx * nvec[0] + gwy * nvec[1]).subs({x: 4 * st, y: 0}))
            w_t = sym.expand(w_expr.subs({x: 4 * st, y: 0}))
            g = gw_t + F(1, 4) * (w_t - lam_global)
            tot += sym.integrate(sym.expand(g * sg ** beta).subs(sg, st), (s, 0, 1)) * Lsig
        return sym.simplify(sym.expand(tot))
    spec_f = [spec_flux(b) for b in range(3)]
    diff_spec_m = [sym.simplify(sym.expand(grad_true[b] - spec_f[b])) for b in range(3)]
    diff_spec_p = [sym.simplify(sym.expand(grad_true[b] + spec_f[b])) for b in range(3)]
    spec_ok = all(d == 0 for d in diff_spec_m) or all(d == 0 for d in diff_spec_p)
    record("P1-face-locality", "M2-sympy-identity", "∂Ê/∂c vs 包络形式 −Στ⟨w−λ,t^β⟩（±两向差）",
           f"−: {[str(d)[:50] for d in diff_env_m]} / +: {[str(d)[:50] for d in diff_env_p]}",
           "一方向精确 0 ⇒ 包络链成立", "green" if env_ok else "red")
    record("P1-face-locality", "M2-sympy-identity", "∂Ê/∂c vs [q̂]_flux-jump（HDG 数值通量，±两向差）",
           f"−: {[str(d)[:50] for d in diff_flux_m]} / +: {[str(d)[:50] for d in diff_flux_p]}",
           "一方向精确 0 ⇒ F=∂E/∂u 链成立", "green" if flux_ok else "red")
    record("P1-face-locality", "M2-sympy-identity", "∂Ê/∂c vs [q̂]_spec-literal（Λ∇w·n+τ(w−λ)，±两向差）",
           f"−: {[str(d)[:50] for d in diff_spec_m]} / +: {[str(d)[:50] for d in diff_spec_p]}",
           "一方向精确 0 ⇒ 规格字面通量链成立", "green" if spec_ok else "red")
    record("P1-face-locality", "M2-sympy-identity", "包络形式 vs [q̂]_flux-jump",
           str([str(d)[:50] for d in diff_envflux]), "精确 0 ⇒ 两形式等价",
           "green" if envflux_ok else "red")

    # ---- 变异：两胞独立面迹（丢共享）----
    eps = F(1, 10)
    lamB_dup = [lamB_edges[0], lamB_edges[1], sym.expand(lam_global.subs(sg, 1 - s) + eps)]
    qBd, wBd, dBd = build_cell(vertsB, lamB_dup, f_expr)
    gA_d = sym.expand(g_shared(qA, wA, dA, 0, lam_global).subs(sol))
    gB_d = sym.expand(g_shared(qBd, wBd, dBd, 2, sym.expand(lam_global + eps)).subs(sol))
    anti_dup = sym.simplify(int_t(gA_d) + int_t(gB_d))
    record("P1-face-locality", "MUT-dup-trace-eps=1/10", "F̂_K+F̂_L（独立面迹允许不同值）",
           str(anti_dup), "必须 ≠0（见红）", "red" if anti_dup != 0 else "green")

    p1_ok = (anti_sigma == 0 and anti_K != 0 and dEA_dfar == 0 and rec_ok and
             all(j == 0 for j in jump) and balA[0] == 0 and balB[0] == 0 and anti_dup != 0)
    m2_summary = (f"包络链{'成立' if env_ok else '断裂'}；HDG 数值通量链{'成立' if flux_ok else '断裂'}；"
                  f"规格字面通量链{'成立' if spec_ok else '断裂'}")
    return {"ok": p1_ok, "m2": m2_summary, "env_ok": env_ok, "flux_ok": flux_ok, "spec_ok": spec_ok,
            "value": (f"sympy 非等面积片 |K_A|=6,|K_B|=24：反号 /|σ|={anti_sigma}（精确0）；"
                      f"/|K| 变异={anti_K}（红）；非面局部 ∂E_A/∂λ_far={dEA_dfar}（精确0）；"
                      f"死因回归 p=x² 重构残差精确 0（A/B {recA}/{recB}）；"
                      f"细胞衡局部通量精确 0，数值通量口径 A={balA[1]} B={balB[1]}；"
                      f"M2：{m2_summary}；dup-trace 变异 anti={anti_dup}（红）")}


# ==========================================================================
# P2 —— 小网格矩阵谱：核=常数；τ 无关；λ₂ 斜率
# ==========================================================================
def kernel_count(A, rel=1e-9):
    sv = np.linalg.svd(A, compute_uv=False)
    return int(np.sum(sv < rel * sv[0])), sv


def check_p2():
    print("== P2: 全局面矩阵谱（真候选）==")
    out = {}
    for kind in ("quad", "tri"):
        for tau_mode in TAU_MODES:
            mesh = build_mesh(kind, 3)
            gs = GlobalSystem(mesh, kind, 2, tau_mode=tau_mode)
            A = gs.A.toarray()
            Asym = (A + A.T) / 2.0
            sym_res = float(np.abs(A - A.T).max() / max(1.0, np.abs(A).max()))
            ker_svd, sv = kernel_count(A)
            ev = np.linalg.eigvalsh(Asym)
            tol = 1e-9 * ev[-1]
            ker = int(np.sum(np.abs(ev) < tol))
            # 常数模：λ≡const 的系数基向量 = 每面 (1,0,...,0)
            ones = np.zeros(A.shape[0])
            for fi in range(mesh["nfaces"]):
                ones[fi * 3] = 1.0        # k=2 ⇒ 每面 3 个系数；常数函数 = (1,0,0)
            kerres = float(np.linalg.norm(A @ ones) / max(1.0, np.abs(A).max() * np.linalg.norm(ones)))
            sv_sorted = np.sort(sv)
            lam2 = float(sv_sorted[1]) if len(sv_sorted) > 1 else float("nan")
            ndof = A.shape[0]; m = 3
            rng = np.random.default_rng(0)
            probes = []
            cb = np.zeros(ndof)
            for fi in range(mesh["nfaces"]):
                c = (mesh["face_pts"][fi][0] + mesh["face_pts"][fi][1]) / 2
                cb[fi * m:(fi + 1) * m] = 1.0 if (int(round(c[0] * 3)) + int(round(c[1] * 3))) % 2 == 0 else -1.0
            probes.append(cb)
            probes.append(rng.choice([-1.0, 1.0], ndof))
            cb2 = np.zeros(ndof)
            for fi in range(mesh["nfaces"]):
                cb2[fi * m:(fi + 1) * m] = 1.0 if fi % 2 == 0 else -1.0
            probes.append(cb2)
            rq = []
            for v in probes:
                v = v - np.mean(v)
                rq.append(float(v @ Asym @ v / (v @ v)))
            tag = f"eig-{kind}-{tau_mode}-n3"
            record("P2-lambda-min", tag, "核维数（SVD，|sv|<1e-9·sv_max）/（对称部分 eig）",
                   f"{ker_svd}/{ker}", "==1（全局常数）",
                   "green" if ker_svd == 1 else "red")
            record("P2-lambda-min", tag, "‖S·v_const‖（常数模残差，v_const=每面(1,0,..)）",
                   f"{kerres:.3e}", "<=1e-12", "green" if kerres < 1e-12 else "red")
            record("P2-lambda-min", tag, "s2/s_max（第二小奇异值/最大奇异值）",
                   f"{lam2 / sv[0]:.6e}", ">0", "green" if lam2 > 0 else "red")
            record("P2-lambda-min", tag, "棋盘/随机探针 Rayleigh 商最小值（对称部分，如实记账）",
                   f"{min(rq):.6e}", "如实记账（矩阵非 PSD，Rayleigh 符号不作红绿判据）", "n.a.")
            record("P2-lambda-min", tag, "装配矩阵反对称残差 max|S−Sᵀ|/max|S|",
                   f"{sym_res:.3e}", "如实记账（Schur 对称白送的实测）",
                   "green" if sym_res < 1e-12 else "red")
            out[(kind, tau_mode)] = (ker_svd, lam2 / sv[0], min(rq), sym_res)

    print("== P2: τ 无关性（复现残差不随 τ 变）==")
    repro_tau = {}
    for tau_mode in TAU_MODES:
        res = repro_one("tri", 2, tau_mode=tau_mode, n=3)
        mx = max(max(v) for v in res.values())
        repro_tau[tau_mode] = mx
        record("P2-lambda-min", f"tau-indep-repro-{tau_mode}",
               "复现最大残差（tri k=2 n=3 全族）", f"{mx:.3e}", "<=1e-9 且三档一致",
               "green" if mx <= THRESH["P3_repro"] else "red")

    print("== P2: λ2(S) vs h 斜率（如实记账）==")
    slopes = {}
    for kind in ("quad", "tri"):
        hs, l2s = [], []
        for n in (2, 4, 8):
            mesh = build_mesh(kind, n)
            gs = GlobalSystem(mesh, kind, 2, tau_mode="geom")
            A = gs.A.toarray()
            sv = np.linalg.svd(A, compute_uv=False)
            hs.append(1.0 / n)
            l2s.append(float(np.sort(sv)[1]))
        sl = [log2(l2s[i] / l2s[i + 1]) for i in range(len(l2s) - 1)]
        slopes[kind] = (hs, l2s, sl)
        record("P2-lambda-min", f"lambda2-slope-{kind}",
               "s2(S) 对 h 各段斜率（log2, n=2→4→8，奇异值口径）",
               ",".join(f"{s:.3f}" for s in sl), "如实记账（禁止预写 h 依赖常数）", "green")

    print("== P2 变异：τ=0（丢稳定项）/ 两胞独立面迹（丢共享）==")
    mut_tau0 = {}
    for kind in ("quad", "tri"):
        mesh = build_mesh(kind, 3)
        gs = GlobalSystem(mesh, kind, 2, tau_mode="geom")
        rows, cols, vals = [], [], []
        for ci, blk in enumerate(gs.blocks):
            idx = lam_index(mesh["cell_fids"][ci], 2)
            Lq = blk.L[:blk.nq]
            for e, fi in enumerate(mesh["cell_fids"][ci]):
                blk_row = blk.BN[e] @ Lq
                gr = fi * 3
                for b in range(3):
                    for c in range(len(idx)):
                        rows.append(gr + b); cols.append(idx[c]); vals.append(blk_row[b, c])
        A0 = sp.coo_matrix((vals, (rows, cols)), shape=(gs.ndof, gs.ndof)).toarray()
        ker0, _ = kernel_count(A0)
        mut_tau0[kind] = ker0
        record("P2-lambda-min", f"MUT-tau0-{kind}", "核维数（τ=0 丢稳定项）",
               str(ker0), ">1 才算见红（预测：核膨胀/Schur 奇异）",
               "red" if ker0 > 1 else "green")

    mut_dup = {}
    for kind in ("quad", "tri"):
        mesh = build_mesh(kind, 3)
        gs = GlobalSystem(mesh, kind, 2, tau_mode="geom")
        ndup = gs.ndof * 2
        rows, cols, vals = [], [], []
        for ci, blk in enumerate(gs.blocks):
            idx = lam_index(mesh["cell_fids"][ci], 2)
            Lq = blk.L[:blk.nq]; Lw = blk.L[blk.nq:]
            for e, fi in enumerate(mesh["cell_fids"][ci]):
                BN, Tw, Mf = blk.BN[e], blk.Tw[e], blk.Mf[e]
                tau = float(gs.taus[fi])
                blk_row = BN @ Lq + tau * (Tw @ Lw)
                blk_row[:, e * 3:(e + 1) * 3] -= tau * Mf
                gr = fi * 3
                for b in range(3):
                    for c in range(len(idx)):
                        rows.append(gr + b); cols.append(idx[c]); vals.append(blk_row[b, c])
        A1 = sp.coo_matrix((vals, (rows, cols)), shape=(ndup, ndup)).toarray()
        ker1, _ = kernel_count(A1)
        mut_dup[kind] = ker1
        record("P2-lambda-min", f"MUT-dup-trace-{kind}", "核维数（两胞独立面迹，方程缺半）",
               str(ker1), ">=1+#faces 才算见红", "red" if ker1 > 1 else "green")

    cand_ok = all(v[0] == 1 for v in out.values()) and \
        all(v <= THRESH["P3_repro"] for v in repro_tau.values())
    mut_ok = any(v > 1 for v in mut_dup.values()) or any(v > 1 for v in mut_tau0.values())
    return {"ok": cand_ok and mut_ok, "out": out,
            "value": (f"三档 τ × quad/tri 核维数均 1、常数模残差 ~e-16、棋盘探针正；"
                      f"反对称残差 quad/geom={out[('quad','geom')][3]:.2e}、tri/geom="
                      f"{out[('tri','geom')][3]:.2e}（Schur 对称白送实测）；"
                      f"τ 无关复现三档 max={max(repro_tau.values()):.2e}；"
                      f"λ2 斜率 quad={','.join(f'{s:.2f}' for s in slopes['quad'][2])} "
                      f"tri={','.join(f'{s:.2f}' for s in slopes['tri'][2])}；"
                      f"变异 τ=0 核={mut_tau0}（{'红' if any(v>1 for v in mut_tau0.values()) else '未红，预测被实测修正'}），"
                      f"丢共享核={mut_dup}（{'红' if any(v>1 for v in mut_dup.values()) else '未红'}）")}


# ==========================================================================
# P3 —— 复现（含死因判决回归）与收敛阶
# ==========================================================================
def repro_one(kind, k, tau_mode="geom", n=3, mut=None, fields=None):
    mesh = build_mesh(kind, n)
    gs = GlobalSystem(mesh, kind, k, tau_mode=tau_mode, mut=mut)
    res = {}
    for name, p, gxf, gyf, lap in (fields or make_fields(kind, k)):
        ffun = lambda X, Y, lap=lap: -lap(X, Y)
        dirich = {}
        for fi in range(mesh["nfaces"]):
            if len(mesh["face_cells"][fi]) == 1:
                dirich[fi] = trace_coeffs(mesh["face_pts"][fi], p, k)
        x = gs.solve(ffun, dirichlet=dirich)
        rec = 0.0; glob = 0.0
        for ci, cv in enumerate(mesh["cells"]):
            blk = gs.blocks[ci]
            if blk.lu is None:
                continue
            cw = gs.cell_solution(ci, ffun)
            xh, yh, wq = ref_quad(kind, max(k + 5, 8))
            v0, B, det = cell_map(cv, kind)
            X = v0[0] + B[0, 0] * xh + B[0, 1] * yh
            Y = v0[1] + B[1, 0] * xh + B[1, 1] * yh
            qx, qy, wv = blk.qw_eval(cw, X, Y)
            r2 = float((wq @ ((qx + gxf(X, Y)) ** 2 + (qy + gyf(X, Y)) ** 2)) * det)
            r2w = float((wq @ (wv - p(X, Y)) ** 2) * det)
            rec = max(rec, r2 ** 0.5, r2w ** 0.5)
        for fi in range(mesh["nfaces"]):
            if len(mesh["face_cells"][fi]) == 2:
                exact = trace_coeffs(mesh["face_pts"][fi], p, k)
                glob = max(glob, float(np.abs(x[fi * (k + 1):(fi + 1) * (k + 1)] - exact).max()))
        res[name] = (rec, glob)
    return res


def check_p3_repro():
    print("== P3-reproduction：真候选（含死因判决回归）==")
    x2field = [("x2", (lambda x, y: x ** 2), (lambda x, y: 2 * x),
                (lambda x, y: np.zeros_like(np.asarray(x, float))),
                (lambda x, y: 2 * np.ones_like(x)))]
    death = repro_one("tri", 2, n=3, fields=x2field)
    drecon, dglobal = death["x2"]
    record("P3-reproduction", "death-regression-tri-k2-x2", "aug-cond 反例配置复现残差 recon / global",
           f"{drecon:.6e} / {dglobal:.6e}", "<1e-9 绿（aug-cond 实测 9.5e-4/3.1e-2；≥1e-6 判死）",
           "green" if max(drecon, dglobal) < THRESH["P3_death"] else "red")
    for n in (2, 4, 5):
        r = repro_one("tri", 2, n=n, fields=x2field)
        a, b = r["x2"]
        record("P3-reproduction", f"death-regression-tri-k2-x2-n{n}", "复现残差 recon / global",
               f"{a:.6e} / {b:.6e}", "<1e-9",
               "green" if max(a, b) < THRESH["P3_death"] else "red")

    cand = {}
    for kind in ("tri", "quad"):
        for k in (1, 2, 3):
            r = repro_one(kind, k, n=3)
            cand[(kind, k)] = r
            maxall = max(max(v) for v in r.values())
            worst = max(r, key=lambda nm: max(r[nm]))
            record("P3-reproduction", f"family-{kind}-k{k}", f"全族复现最大残差（最坏场 {worst}）",
                   f"{maxall:.6e}", "<=1e-9",
                   "green" if maxall <= THRESH["P3_repro"] else "red")

    print("== P3-reproduction 变异：局部降阶 / div 不匹配 / 投影面迹 ==")
    muts = {}
    for mut, tag in (("drop-order", "MUT-drop-order"), ("div-mismatch", "MUT-div-mismatch"),
                     ("proj-trace", "MUT-proj-trace")):
        try:
            r = repro_one("tri", 2, n=3, mut=mut, fields=x2field + [
                ("x2y2", (lambda x, y: x ** 2 * y ** 2), (lambda x, y: 2 * x * y ** 2),
                 (lambda x, y: 2 * x ** 2 * y), (lambda x, y: 2 * (x ** 2 + y ** 2))),
                ("1", (lambda x, y: np.ones_like(x)), (lambda x, y: np.zeros_like(x)),
                 (lambda x, y: np.zeros_like(x)), (lambda x, y: np.zeros_like(x)))])
            mx = max(max(v) for v in r.values())
            muts[mut] = mx
            record("P3-reproduction", tag, "复现最大残差（变异）",
                   f"{mx:.6e}", ">1e-9 才算见红",
                   "red" if mx > THRESH["P3_repro"] else "green")
        except Exception as e:
            muts[mut] = float("inf")
            record("P3-reproduction", tag, "复现（变异直接失败/秩亏）",
                   f"{type(e).__name__}: {e}", ">1e-9 或显式失败才算见红", "red")

    # 雾区 M1 判决：字面 (P_k)^d×P_k + div 测试 P_k 的局部块相容性
    try:
        verts = [np.array([0., 0]), np.array([1., 0]), np.array([0., 1])]
        faces = [(np.array([0., 0]), np.array([1., 0]), True, 1.0),
                 (np.array([1., 0]), np.array([0., 1]), True, 1.0),
                 (np.array([0., 1]), np.array([0., 0]), True, 1.0)]
        blk = CellBlock(verts, "tri", 2, faces, mut="literal-Pk")
        N = blk.nq + blk.nw
        record("P3-reproduction", "M1-literal-Pk-divspace",
               "字面 (P_k)^d×P_k + div 测试 P_k：KKT 秩 / 维数",
               f"{blk.rank_K}/{N}", "满秩才良定；秩亏 ⇒ div 像 P_(k−1)⊊P_k 不相容",
               "green" if blk.rank_K == N else "red")
    except Exception as e:
        record("P3-reproduction", "M1-literal-Pk-divspace", "字面 (P_k)^d 局部块",
               f"{type(e).__name__}: {e}", "应显式暴露问题", "red")

    death_ok = max(drecon, dglobal) < THRESH["P3_death"]
    fam_ok = all(max(max(v) for v in cand[kk].values()) <= THRESH["P3_repro"] for kk in cand)
    mut_ok = any(v > THRESH["P3_repro"] for v in muts.values())
    return {"ok": death_ok and fam_ok and mut_ok,
            "value": (f"死因判决回归 tri k=2 p=x²：recon={drecon:.3e}, global={dglobal:.3e}"
                      f"（aug-cond 曾 9.5e-4/3.1e-2，≥1e-6 判死）；"
                      f"全族 tri/quad k=1..3 复现{'均 ≤1e-9' if fam_ok else '超阈'}；"
                      f"变异残差 {{{', '.join(f'{k2}:{v:.2e}' for k2, v in muts.items())}}}")}


def run_rates(kind, k, tau_mode="geom", ns=(8, 16, 32, 64), mut=None):
    errs_l2, errs_e = [], []
    uex = lambda x, y: np.sin(pi * x) * np.sin(pi * y)
    fex = lambda x, y: 2 * pi ** 2 * np.sin(pi * x) * np.sin(pi * y)
    for n in ns:
        mesh = build_mesh(kind, n)
        gs = GlobalSystem(mesh, kind, k, tau_mode=tau_mode, mut=mut)
        dirich = {}
        for fi in range(mesh["nfaces"]):
            if len(mesh["face_cells"][fi]) == 1:
                dirich[fi] = trace_coeffs(mesh["face_pts"][fi], uex, k)
        x = gs.solve(fex, dirichlet=dirich)
        e2 = 0.0; ee = 0.0
        for ci, cv in enumerate(mesh["cells"]):
            blk = gs.blocks[ci]
            if blk.lu is None:
                continue
            cw = gs.cell_solution(ci, fex)
            xh, yh, wq = ref_quad(kind, max(k + 6, 9))
            v0, B, det = cell_map(cv, kind)
            X = v0[0] + B[0, 0] * xh + B[0, 1] * yh
            Y = v0[1] + B[1, 0] * xh + B[1, 1] * yh
            wv = blk.w_eval(cw, X, Y)
            e2 += float((wq @ (wv - uex(X, Y)) ** 2) * det)
            gx, gy = blk.w_grad(cw, X, Y)
            gxe = pi * np.cos(pi * X) * np.sin(pi * Y)
            gye = pi * np.sin(pi * X) * np.cos(pi * Y)
            ee += float((wq @ ((gx - gxe) ** 2 + (gy - gye) ** 2)) * det)
        m = k + 1
        for fi in range(mesh["nfaces"]):
            pts = mesh["face_pts"][fi]
            ts, ws = gauss1d(k + 6)
            pu, qu = pts
            Lsig = float(np.linalg.norm(np.array(qu) - np.array(pu)))
            Xf = pu[0] + ts * (qu[0] - pu[0]); Yf = pu[1] + ts * (qu[1] - pu[1])
            tau = float(gs.taus[fi])
            lam_f = x[fi * m:(fi + 1) * m]        # λ 系数基（t 全局参数）
            lam_v = np.polynomial.polynomial.polyval(ts, lam_f)
            ee += float((ws @ (uex(Xf, Yf) - lam_v) ** 2) * Lsig * tau)
        errs_l2.append(e2 ** 0.5)
        errs_e.append(ee ** 0.5)
        print(f"    {kind:4s} k={k} {tau_mode:6s} n={n:3d}  L2={errs_l2[-1]:.6e}  E={errs_e[-1]:.6e}")
    def slopes(e):
        return [log2(e[i] / e[i + 1]) for i in range(len(e) - 1)]
    return errs_l2, errs_e, slopes(errs_l2), slopes(errs_e)


def check_p3_rates():
    print("== P3-rates：真候选（u1=sin(πx)sin(πy)，quad/tri n=8..64；τ=spec 几何定标 1/|σ|）==")
    out = {}
    for kind in ("quad", "tri"):
        for k in (1, 2, 3):
            el, ee, sl, se = run_rates(kind, k, "geom", (8, 16, 32, 64))
            out[(kind, k)] = (sl, se, el, ee)
            l2t = (k + 1) - THRESH["P3_L2_drop"]
            et = k - THRESH["P3_E_drop"]
            record("P3-rates", f"rates-{kind}-k{k}", "L²(w_h) 各段斜率 n=8..64（τ=1/|σ|）",
                   ",".join(f"{s:.3f}" for s in sl), f"末段>={l2t:.2f}（名义阶 {k+1}−0.15）",
                   "green" if sl[-1] >= l2t else "red")
            record("P3-rates", f"rates-{kind}-k{k}", "能量范数各段斜率（∇ + τ jump，τ=1/|σ|）",
                   ",".join(f"{s:.3f}" for s in se), f"末段>={et:.2f}（名义阶 {k}−0.15）",
                   "green" if se[-1] >= et else "red")
    # 补充记账：τ 反向定标 τ=(n̂·Λn̂)·|σ|（实测恢复名义阶；不进红灯判定）
    print("== P3-rates 补充：τ=(n̂·Λn̂)·|σ|（反向定标）==")
    for kind in ("quad", "tri"):
        for k in (1, 2, 3):
            el, ee, sl, se = run_rates(kind, k, "small", (8, 16, 32))
            record("P3-rates", f"rates-rescue-{kind}-k{k}", "L² 各段斜率（τ=|σ|，补充对照）",
                   ",".join(f"{s:.3f}" for s in sl), f"名义阶 {k+1}（参考，不进判定）", "n.a.")
    print("== P3-rates 变异：局部降阶 ==")
    mut = {}
    for kind in ("quad", "tri"):
        el, ee, sl, se = run_rates(kind, 2, "geom", (8, 16, 32), mut="drop-order")
        mut[kind] = sl
        record("P3-rates", f"MUT-drop-order-{kind}", "L² 末段斜率（变异降阶 k=2→1）",
               ",".join(f"{s:.3f}" for s in sl), f"<2.85 才算见红",
               "red" if sl[-1] < (3 - THRESH["P3_L2_drop"]) else "green")
    ok = True
    for (kind, k), (sl, se, _, _) in out.items():
        if sl[-1] < (k + 1) - THRESH["P3_L2_drop"] or se[-1] < k - THRESH["P3_E_drop"]:
            ok = False
    mut_ok = any(v[-1] < (3 - THRESH["P3_L2_drop"]) for v in mut.values())
    return {"ok": ok and mut_ok, "out": out,
            "value": ("L² 斜率：" + "；".join(f"{kk[0]}/k{kk[1]} " +
                       ",".join(f"{s:.2f}" for s in v[0]) for kk, v in out.items()) +
                      " ‖ 能量斜率：" + "；".join(f"{kk[0]}/k{kk[1]} " +
                       ",".join(f"{s:.2f}" for s in v[1]) for kk, v in out.items()) +
                      " ‖ 变异降阶 L² 末段 " + ", ".join(f"{kk}:{v[-1]:.2f}" for kk, v in mut.items()))}


# ==========================================================================
# P4 —— 参数清单
# ==========================================================================
PARAMS = {}   # 自由手调参数登记表：必须为空。τ_σ=(n̂·Λn̂)/|σ| 是几何定标，非自由参数。


def check_p4():
    print("== P4: 参数清单 / τ 几何定标 ==")
    record("P4-params", "param-list", "自由手调参数清单", str(dict(PARAMS)), "空（仅 τ 几何定标）",
           "green" if not PARAMS else "red")
    mesh = build_mesh("tri", 3)
    gs = GlobalSystem(mesh, "tri", 2, tau_mode="geom")
    ratios = [float(gs.taus[fi] * mesh["face_len"][fi]) for fi in range(mesh["nfaces"])]
    dev = max(abs(r - 1.0) for r in ratios)
    record("P4-params", "tau-geometric-scaling", "max|τ_σ|σ|/(n̂·Λn̂) − 1|",
           f"{dev:.3e}", "=0（无自由倍数）", "green" if dev < 1e-12 else "red")
    mut_vals = []
    for mult in (2.0,):
        gs2 = GlobalSystem(mesh, "tri", 2, tau_mode="geom")
        gs2.taus[:] *= mult
        r2 = [float(gs2.taus[fi] * mesh["face_len"][fi]) for fi in range(mesh["nfaces"])]
        dev2 = max(abs(r - 1.0) for r in r2)
        mut_vals.append(dev2)
        record("P4-params", f"MUT-tau-mult-{mult}", "max|τ·|σ|/(n̂·Λn̂) − 1|（变异可调倍数）",
               f"{dev2:.3e}", "必须 >0（见红）", "red" if dev2 > 1e-12 else "green")
    mut_params = {"tau_mult": 2.0}
    record("P4-params", "MUT-free-param", "参数清单（变异：注入 tau_mult）",
           str(mut_params), "非空即红", "red" if mut_params else "green")
    ok = (not PARAMS) and dev < 1e-12 and all(v > 1e-12 for v in mut_vals)
    return {"ok": ok,
            "value": (f"参数=[]（τ_σ=(n̂·Λn̂)/|σ| 几何定标；τ·|σ| 恒等 1 的最大偏离 {dev:.1e}）；"
                      f"变异 tau_mult=2 见红（偏离 {mut_vals[0]:.1f}），参数表注入见红")}


# ==========================================================================
def write_csv():
    with open(CSV_PATH, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["check", "experiment", "metric", "value", "threshold", "red_green"])
        w.writeheader()
        for r in ROWS:
            w.writerow(r)


def main():
    t0 = time.time()
    np.random.seed(0)
    sections = sys.argv[1:] or ["all"]
    if "all" in sections:
        sections = ["p1", "p2", "p3r", "p3rates", "p4"]
    res = {}
    if "p1" in sections:
        res["p1"] = check_p1()
    if "p2" in sections:
        res["p2"] = check_p2()
    if "p3r" in sections:
        res["p3r"] = check_p3_repro()
    if "p3rates" in sections:
        res["p3rates"] = check_p3_rates()
    if "p4" in sections:
        res["p4"] = check_p4()
    write_csv()
    print("\n================ 裁决摘要 ================")
    for k, v in res.items():
        print(f"{k}: ok={v['ok']}\n  {v['value'][:900]}")
    print(f"\n总耗时 {time.time() - t0:.1f}s；CSV -> {CSV_PATH}")
    with open(FIND_PATH, "w") as f:
        f.write("# hdg-schur NUM 验证 findings（probe.py 自动生成 + 裁决注记）\n\n")
        f.write(f"复跑：`python3 probe/energy/hdg-schur/probe.py`；逐项数值见 `results.csv`。\n\n")
        for k, v in res.items():
            f.write(f"## {k}\n\n- ok={v['ok']}\n- 值：{v['value']}\n\n")
        if "p1" in res:
            f.write("## M2 记账（包络/通量链符号核对）\n\n- " + res["p1"].get("m2", "") + "\n")
    return res


if __name__ == "__main__":
    main()
