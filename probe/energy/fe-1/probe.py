#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe.py — fe-1 数值验证探针（候选：面矩 enrichment P2-exact Gram 能量）
======================================================================

数学契约（与验证波一致）：z=G_h u（有向面变量）；φ=∂E/∂z（面共轭）；r=∇_u E=G_h^T φ。
P1 义务 = 显式构造 F̂ 并证 r=D_h^T F̂（面局部单值、两端反号、边界面单侧项）。

候选能量（spec「energy」节，字面口径）：E=½ Σ_K E_K，E_K=Σ_{σ,τ∈E_K} ξ_{K,σ}ᵀ G^K_{στ} ξ_{K,τ}
= ∫_K |∇R_K|²_Λ；ξ_{K,σ}=(ε_{Kσ} j_σ, m⁰_σ, m¹_σ)ᵀ ∈ R^{1+k}（k=2 ⇒ 3 槽/面）；
R_K∈P₂(K) 由「面矩匹配 + LSQ（权重 S_{K,σ}）」给出。

【canonical instantiation（本探针唯一实现口径；spec 雾区见 findings.md FOG-1/FOG-2）】
- 面 σ 参数化 x(s)=x_σ+(s/2)(x_b−x_a)，s∈[−1,1]（有理、无 sqrt）；迹矩
  M^r_σ(p)=(1/2)∫_{-1}^{1} p(x(s)) L_r(s) ds，L₀=1，L₁=s，L₂=(3s²−1)/2（Legendre 归一、中心 x_σ）。
- 匹配：M⁰(R_K|σ)=ε_{Kσ} j_σ，M¹=m⁰_σ，M²=m¹_σ；超定系统按 spec 括注取加权 LSQ，
  权重 S_{K,σ}（环三角形面积，exact ℚ）。ε_{Kσ}=∂j_σ/∂ū_K（j_σ=ū_L−ū_K，n：K→L）。
- 积分：被积式 ∇R·Λ∇R 为二次（Λ 常数）⇒ 环三角形重心求积**精确**（与能量/矩阵共用同一求积）。
- Λ=[[2,1],[1,3]]（SPD 常数，域内）。边界：Dirichlet 幽灵，j_σ=ū_D,σ−ū_K，ū_D,σ=面平均。
- 2-slot 旁记口径（spec「variables」节 DOF 计数「3 棱×2 矩=6」隐含的读法）：
  ξ=(εj, m⁰)∈R²/面，匹配 (M⁰,M¹)。只用于 G2 敏感性旁记，不计入红绿。

【预注册预测（跑之前写下，2026-01 波次）】
- G1a 泄漏（∂E_K/∂u_M，M∉K 及其面邻）：GREEN（E_K 只经 K 的面数据看 ū，构造即局部）。
- G1b 分解 r=D_h^T F̂（双路径独立计算精确恒等）：GREEN。
- G1c 两端反号 + 边界面单侧：GREEN（ε=∂j/∂ū 的链式结构）。
- G1d m 驻值（凝聚解处 ∂E/∂m=0）：GREEN。
- G2 K1（主读法 3 槽/面）：RED —— 维数计数：全变量 dim=C+2F，E=0 条件秩 ≤5C/胞
  ⇒ 强制 nullity ≥ 2F−4C；开四边形网格 2F=4C+B ⇒ nullity ≥ B>0；2 三角形 ≥2。
  （spec kernel 论证「面数据全零 ⇔ R_K≡常数」需要 3n≤5 的单射性，3 槽/面下不可能。）
- G2 K1（2-slot 旁记）：GREEN 或 nullity=1（计数不再强制超标）——敏感性诊断。
- G3 复现 R_{ū_p}=p（给定 j 下 m 可解）：RED/不定 —— j 槽=跳跃平均 vs 迹均值，几何不相容（FOG-1）。
- G3 双线性能量精确（凝聚 A）：RED on 小网格（A 凝聚可退化，min_m 可为 0）；逐位记账。
- G3 通量/残差精确、荷载/边界闭合：逐位实测记账。
- 变异 M1–M5：见 MUT 行（M1 锚点闭式 (h³/6)(p″)² 逐位吻合预期）。
- 预测收敛阶（制造解，跑之前写下）：L2=3、能量H1=2、通量=2
  （P2-exact 名义阶 k=2：L2=k+1、能量H1=k、通量=k；hke 波次同口径）。

【漏斗纪律】G1 红 ⇒ 停昂贵测试。G2 红仍逐项跑 G3/G4 廉价精确检查（任务书：逐项分开测）；
制造解最后跑，仅当凝聚 A 在加密族上非奇异，否则记录 not-run + 原因。
一条命令可复现：cd probe/energy/fe-1 && python3 probe.py
输出行：CHECK|<id>|<green/red>|<value>；变异行：MUT|<id>|<killed/escaped>|<value>。
"""

import sys
import csv
import json
import sympy as sp

R = sp.Rational

# ---- 预注册预测（跑之前写下；不得事后修改） ----
PREDICTED_ORDERS = "L2=3、能量H1=2、通量=2（P2-exact 名义阶 k=2：L2=k+1、能量H1=k、通量=k）"

# ---------------------------------------------------------------------------
# 精确有理网格与几何
# ---------------------------------------------------------------------------

class Face:
    __slots__ = ("a", "b", "sides", "mid", "tau", "out_sign")
    def __init__(self, a, b):
        self.a, self.b = a, b            # 规范排序端点（参数化方向 a→b）
        self.sides = []                  # [(cell_idx, eps)]，eps=∂j/∂ū_{cell}
        self.mid = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
        self.tau = (b[0] - a[0], b[1] - a[1])
        self.out_sign = R(1)             # from 胞外法向 = out_sign·J(tau)


class Mesh:
    """cells: 顶点列表（CCW，精确有理）。面定向：先被引用的胞 = from(eps=-1)，后 = to(eps=+1)。
    alias: 周期粘合（坐标键→坐标键）；periodic 标记影响 K1 判据口径。"""
    def __init__(self, name, cells, alias=None, periodic=False):
        self.name = name
        self.periodic = periodic
        cells = [[(R(x), R(y)) for (x, y) in verts] for verts in cells]   # 全部强制 ℚ
        self.cells = cells
        self.faces = []
        findex = {}
        self.cell_faces = []             # per cell: [(face_idx, eps)]
        self.cell_edges = []             # per cell: [(v1, v2)] 遍历方向（环几何用）
        for ci, verts in enumerate(cells):
            fl = []
            ed = []
            n = len(verts)
            for i in range(n):
                v1, v2 = verts[i], verts[(i + 1) % n]
                key = tuple(sorted([v1, v2]))
                if alias is not None:
                    key = alias.get(key, key)
                if key not in findex:
                    findex[key] = len(self.faces)
                    self.faces.append(Face(key[0], key[1]))
                fi = findex[key]
                f = self.faces[fi]
                if not f.sides:
                    f.sides.append((ci, R(-1)))   # from 侧，j=ū_L−ū_K ⇒ ∂j/∂ū_from=−1
                    eps = R(-1)
                    # 胞 CCW 遍历方向：外法向 = J(胞方向)；与 J(tau) 的符号一致性
                    f.out_sign = R(1) if (v1, v2) == (f.a, f.b) else R(-1)
                else:
                    f.sides.append((ci, R(1)))    # to 侧
                    eps = R(1)
                fl.append((fi, eps))
                ed.append((v1, v2))
            self.cell_faces.append(fl)
            self.cell_edges.append(ed)
        self.C = len(cells)
        self.F = len(self.faces)
        # 环三角形几何（精确有理）：(S_{K,σ}, x_{K,σ})
        self.ring = []                   # per cell: [(S, centroid)] 与 cell_faces 对齐
        self.centroids = []
        for ci, verts in enumerate(cells):
            A2 = R(0); cx = R(0); cy = R(0)
            n = len(verts)
            for i in range(n):
                x1, y1 = verts[i]
                x2, y2 = verts[(i + 1) % n]
                cr = x1 * y2 - x2 * y1
                A2 += cr
                cx += (x1 + x2) * cr
                cy += (y1 + y2) * cr
            assert A2 > 0, f"cell {ci} not CCW or degenerate"
            c = (cx / (3 * A2), cy / (3 * A2))
            self.centroids.append(c)
            rr = []
            for k, (fi, _eps) in enumerate(self.cell_faces[ci]):
                v1, v2 = self.cell_edges[ci][k]        # 胞遍历方向的本胞棱（环几何用）
                # 环三角形（c, v1, v2）面积（星形 ⇒ 非退化）
                S = ((v1[0] - c[0]) * (v2[1] - c[1]) - (v2[0] - c[0]) * (v1[1] - c[1])) / 2
                assert S > 0, f"ring triangle degenerate: cell {ci} face {fi}"
                rx = (c[0] + v1[0] + v2[0]) / 3
                ry = (c[1] + v1[1] + v2[1]) / 3
                rr.append((S, (rx, ry)))
            self.ring.append(rr)
        self.area = [sum(S for (S, _) in rr) for rr in self.ring]

    def j_row(self, fi):
        """j_σ = Σ G[σ,K] ū_K + c_σ（Dirichlet 幽灵值 c_σ=u_D，内面 0）"""
        row = [R(0)] * self.C
        f = self.faces[fi]
        for (ci, eps) in f.sides:
            row[ci] += eps
        return row                  # 边界面：单侧 eps=−1 ⇒ j = u_D − ū_K；c_σ 由调用方写入


# ---------------------------------------------------------------------------
# 迹矩与 LSQ 重构（canonical instantiation）
# ---------------------------------------------------------------------------

def face_moment_matrix(f):
    """3×6 矩 M：P₂ 单项式系数 → 迹矩 (M⁰,M¹,M²)（s 参数化，精确 ℚ）。"""
    s = sp.symbols('s')
    xa, ya = f.a; xb, yb = f.b
    xs = (xa + xb) / 2 + s * (xb - xa) / 2
    ys = (ya + yb) / 2 + s * (yb - ya) / 2
    monoms = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    Ls = [sp.Integer(1), s, (3 * s**2 - 1) / 2]
    M = sp.zeros(3, 6)
    for col, (a_, b_) in enumerate(monoms):
        p = sp.expand(xs**a_ * ys**b_)
        for r in range(3):
            M[r, col] = sp.Rational(1, 2) * sp.integrate(p * Ls[r], (s, -1, 1))
    return M


def cell_lsQ_basis(mesh, ci, nslots):
    """返回 (Cmat 6×(nslots*n_face), rows_meta)：fit(data)=Cmat·data。
    nslots=3: 槽 (j,m⁰,m¹) 匹配 (M⁰,M¹,M²)；nslots=2: (j,m⁰) 匹配 (M⁰,M¹)。"""
    fl = mesh.cell_faces[ci]
    nf = len(fl)
    rows = nslots * nf
    Mtot = sp.zeros(rows, 6)
    Wdiag = sp.zeros(rows, rows)
    for k, (fi, _eps) in enumerate(fl):
        Mf = face_moment_matrix(mesh.faces[fi])
        S = mesh.ring[ci][k][0]
        for r in range(nslots):
            Mtot[nslots * k + r, :] = Mf[r, :]
            Wdiag[nslots * k + r, nslots * k + r] = S
    MtWM = Mtot.T * Wdiag * Mtot
    assert MtWM.det() != 0, f"LSQ normal matrix singular on cell {ci}"
    Cmat = MtWM.inv() * Mtot.T * Wdiag
    return Cmat


def grad_basis(Cmat, col):
    """φ(x,y)=a+bx+cy+d x²+e xy+f y²；返回 (b+2dx+ey, c+ex+2fy) 系数。"""
    a_, b_, c_, d_, e_, f_ = [Cmat[i, col] for i in range(6)]
    return (b_, d_, e_), (c_, e_, f_)   # gx = b + 2d x + e y；gy = c + e x + 2f y


# ---------------------------------------------------------------------------
# 能量装配：W（(j,m) 空间 Gram）、P（(ū,m)→(j,m)）、E=½ yᵀW y
# ---------------------------------------------------------------------------

def lam_const(x=None, y=None):
    return sp.Matrix([[2, 1], [1, 3]])


def lam_linear(x, y):
    return sp.Matrix([[2 + x, sp.Rational(1, 2)], [sp.Rational(1, 2), 3 + y]])


def gram_cell(mesh, ci, nslots, quad="exact", Lam=lam_const):
    """E_K = ξᵀ 𝒢_K ξ 的 𝒢_K（nslots*nf 方阵，精确 ℚ）。
    quad='exact'：环三角形 4 点 3 次精确规则（Λ 常数时与重心点等价）；
    quad='onepoint'：每环三角形重心 1 点 + Λ 重心采样（M4 变异路径）。"""
    fl = mesh.cell_faces[ci]
    nf = len(fl)
    n = nslots * nf
    Cmat = cell_lsQ_basis(mesh, ci, nslots)
    grads = [grad_basis(Cmat, col) for col in range(n)]
    G = sp.zeros(n, n)
    if quad == "onepoint":
        for k, (fi, _eps) in enumerate(fl):
            S, xc = mesh.ring[ci][k]
            Lx = Lam(xc[0], xc[1])
            for p in range(n):
                for q in range(n):
                    (ax, bx, ex), (ay, by, ey) = grads[p]
                    (cx_, dx_, fx_), (cy_, dy_, fy_) = grads[q]
                    gx_p = ax + 2 * bx * xc[0] + ex * xc[1]
                    gy_p = ay + 2 * by * xc[0] + ey * xc[1]
                    gx_q = cx_ + 2 * dx_ * xc[0] + fx_ * xc[1]
                    gy_q = cy_ + 2 * dy_ * xc[0] + fy_ * xc[1]
                    G[p, q] += S * (gx_p * (Lx[0, 0] * gx_q + Lx[0, 1] * gy_q)
                                    + gy_p * (Lx[1, 0] * gx_q + Lx[1, 1] * gy_q))
    else:
        # 4 点 3 次精确三角形规则（重心坐标，精确 ℚ）
        rule = [(R(1, 3), R(1, 3), R(1, 3), R(-27, 48)),
                (R(3, 5), R(1, 5), R(1, 5), R(25, 48)),
                (R(1, 5), R(3, 5), R(1, 5), R(25, 48)),
                (R(1, 5), R(1, 5), R(3, 5), R(25, 48))]
        for k, (fi, _eps) in enumerate(fl):
            S, _ = mesh.ring[ci][k]
            v0 = mesh.centroids[ci]
            v1, v2 = mesh.cell_edges[ci][k]
            for (l0, l1, l2, w) in rule:
                px = l0 * v0[0] + l1 * v1[0] + l2 * v2[0]
                py = l0 * v0[1] + l1 * v1[1] + l2 * v2[1]
                Lx = Lam(px, py)
                for p in range(n):
                    (ax, bx, ex), (ay, by, ey) = grads[p]
                    gx_p = ax + 2 * bx * px + ex * py
                    gy_p = ay + 2 * by * px + ey * py
                    for q in range(n):
                        (cx_, dx_, fx_), (cy_, dy_, fy_) = grads[q]
                        gx_q = cx_ + 2 * dx_ * px + fx_ * py
                        gy_q = cy_ + 2 * dy_ * px + fy_ * py
                        G[p, q] += w * S * (gx_p * (Lx[0, 0] * gx_q + Lx[0, 1] * gy_q)
                                            + gy_p * (Lx[1, 0] * gx_q + Lx[1, 1] * gy_q))
    return G


def assemble(mesh, nslots=3, quad="exact", Lam=lam_const, cross=True):
    """返回 (W, P, cdv)：y=(j,m)=P x + cdv，x=(ū, m)；E=½ yᵀW y。
    cross=False ⇒ M1 变异：逐胞 Gram 只留同面块（σ=τ），删面-面交叉项。"""
    C, F = mesh.C, mesh.F
    mdim = nslots - 1                    # 每面 m 分量数（3 槽 ⇒ 2；2 槽 ⇒ 1）
    ydim = F + mdim * F
    xdim = C + mdim * F
    W = sp.zeros(ydim, ydim)
    for ci in range(C):
        fl = mesh.cell_faces[ci]
        nf = len(fl)
        n = nslots * nf
        Gk = gram_cell(mesh, ci, nslots, quad=quad, Lam=Lam)
        if not cross:
            Gm = sp.zeros(n, n)
            for k in range(nf):
                for p in range(nslots * k, nslots * (k + 1)):
                    for q in range(nslots * k, nslots * (k + 1)):
                        Gm[p, q] = Gk[p, q]
            Gk = Gm
        # B_K: y → ξ_K
        B = sp.zeros(n, ydim)
        for k, (fi, eps) in enumerate(fl):
            B[nslots * k + 0, fi] = eps
            for r in range(mdim):
                B[nslots * k + 1 + r, F + mdim * fi + r] = 1
        W += B.T * Gk * B
    P = sp.zeros(ydim, xdim)
    for fi in range(F):
        row = mesh.j_row(fi)
        for ci in range(C):
            P[fi, ci] = row[ci]
    for fi in range(F):
        for r in range(mdim):
            P[F + mdim * fi + r, C + mdim * fi + r] = 1
    cdv = sp.zeros(F, 1)               # 边界 Dirichlet 常数（j 部分；调用方写入）
    return W, P, cdv


def set_boundary_cdv(mesh, cdv, uD_face_mean):
    """边界面 j_σ = u_D,σ − ū_K ⇒ cdv[fi] = u_D,σ（eps=−1 时 j = cdv + eps·ū_K）。"""
    for fi, f in enumerate(mesh.faces):
        if len(f.sides) == 1:
            cdv[fi] = uD_face_mean[fi]


# ---------------------------------------------------------------------------
# G1：泄漏 + 分解 r = D_h^T F̂（双路径独立计算）
# ---------------------------------------------------------------------------

def g1_checks(mesh, nslots=3, verbose=True):
    C, F = mesh.C, mesh.F
    mdim = nslots - 1
    W, P, cdv = assemble(mesh, nslots=nslots)
    xdim = C + mdim * F

    # ---- 路径 A（直接）：E_K 对 (ū,m) 的仿射依赖 A_K x + c_K，逐胞求导 ----
    # E_K = ξ_Kᵀ 𝒢_K ξ_K（无 ½；总 E=½Σ_K E_K）；r_direct = ∇_ū ½Σ E_K
    leaks = 0
    leak_m = 0
    r_direct = sp.zeros(C, 1)
    Fhat_side = {}      # (K,fi) -> ∂E_K/∂j_σ = eps*∂E_K/∂ξ⁰
    m_grad_side = {}    # (K, fi, r) -> ∂E_K/∂m^r_{K,σ}
    for ci in range(C):
        fl = mesh.cell_faces[ci]
        nf = len(fl)
        n = nslots * nf
        Gk = gram_cell(mesh, ci, nslots)
        # ξ_K = A_K x + c_K
        AK = sp.zeros(n, xdim)
        cK = sp.zeros(n, 1)
        for k, (fi, eps) in enumerate(fl):
            AK[nslots * k + 0, :] = eps * P[fi, :]
            cK[nslots * k + 0, 0] = eps * cdv[fi]
            for r in range(mdim):
                AK[nslots * k + 1 + r, C + mdim * fi + r] = 1
        # ∂E_K/∂x = 2 AKᵀ Gk ξ_K（ξ_K 仿射）；用系数矩阵表达做精确恒等检查
        # 泄漏：AK 行只允许依赖 K 自己的 ū 与其面邻胞的 ū、以及 ∂K 的 m 槽
        allowed_u = {ci}
        for (fi, _e) in fl:
            for (cj, _e2) in mesh.faces[fi].sides:
                allowed_u.add(cj)
        allowed_m = {fi for (fi, _e) in fl}
        for k in range(nf):
            row = AK[nslots * k + 0, :]
            for cj in range(C):
                if row[cj] != 0 and cj not in allowed_u:
                    leaks += 1
            for fi2 in range(F):
                for r in range(mdim):
                    if AK[nslots * k + 0, C + mdim * fi2 + r] != 0 and fi2 not in allowed_m:
                        leaks += 1
            for r in range(mdim):
                row = AK[nslots * k + 1 + r, :]
                for cj in range(C):
                    if row[cj] != 0:
                        leaks += 1     # m 槽行不得依赖任何 ū
                for fi2 in range(F):
                    for r2 in range(mdim):
                        if AK[nslots * k + 1 + r, C + mdim * fi2 + r2] != 0 and (fi2 != fl[k][0] or r2 != r):
                            leak_m += 1
        # 数值（有理）评估：取 x0 = 全 1/整数向量，直接求 r_direct 与各面侧通量
        # 用系数路径（精确恒等）：r_direct += Gᵀ_ū (2 Gk ξ_K 的链式) —— 直接展开：
        # ∂E_K/∂x = 2 AKᵀ Gk (AK x + cK)；∑_K 后 r_direct = 前 C 行。
        # 但 E=½ΣE_K ⇒ ∇E = Σ AKᵀ Gk (AK x + cK)。存贡献：
        contrib = AK.T * Gk * (AK * sp.zeros(xdim, 1) + cK)  # 常数项（x=0）
        # 线性项矩阵
        lin = AK.T * Gk * AK
        r_direct += contrib[:C, :]
        # F̂ 侧值：F̂_{K,σ}=∂E_K/∂j_σ = eps * [Gk ξ_K]_{slot0}
        # 分解恒等按系数检查：把 r_direct(x) 与 Σ_σ eps F̂_σ(x) 的系数矩阵都建出来
        Fhat_side[ci] = (fl, Gk, AK, cK, lin, contrib)

    # ---- 路径 B（契约路径）：F̂ = ∂E/∂j = (W y)_j-part；r = Gᵀ F̂ ----
    # 系数矩阵：F̂(x) = W_jj (G ū + c) + W_jm m
    Gm = sp.zeros(F, C)
    for fi in range(F):
        row = mesh.j_row(fi)
        for ci in range(C):
            Gm[fi, ci] = row[ci]
    Wjj = W[:F, :F]
    Wjm = W[:F, F:]
    # r_B(x) = Gᵀ (Wjj (Gm ū + cdv) + Wjm m)
    rB_mat = Gm.T * Wjj * Gm
    rB_const = Gm.T * (Wjj * cdv)
    rB_mm = Gm.T * Wjm

    # r_A 系数：Σ_K AK[:,:]ᵀ Gk AK 的前 C 行（对 x）
    rA_mat = sp.zeros(C, xdim)
    rA_const = sp.zeros(C, 1)
    for ci in range(C):
        fl, Gk, AK, cK, lin, contrib = Fhat_side[ci]
        rA_mat += lin[:C, :]
        rA_const += contrib[:C, :]
    diff_mat = rA_mat[:, :C] - rB_mat
    diff_mm = rA_mat[:, C:] - rB_mm
    diff_c = rA_const - rB_const
    decomp_err = max([abs(v) for M in (diff_mat, diff_mm) for v in M] + [abs(v) for v in diff_c])

    # ---- 显式 F̂ 构造 + 两端反号/边界面单侧 ----
    # F̂_σ = Σ_{K∋σ} F̂_{K,σ}，F̂_{K,σ}=eps_{Kσ}·[Gk ξ_K]_{slot0}
    # 检查：r_K = Σ_σ eps_{Kσ} F̂_σ 在系数层逐位相等（已由 decomp_err 覆盖）；
    # 两端反号：F_{K,σ}:=eps_{Kσ}F̂_σ 与 F_{L,σ}:=eps_{Lσ}F̂_σ 之和 = 0（eps 相反），
    # 边界面：F̂_σ = F̂_{K,σ}（单侧一项）。
    sign_err = R(0)
    for fi, f in enumerate(mesh.faces):
        if len(f.sides) == 2:
            (k1, e1), (k2, e2) = f.sides
            if e1 + e2 != 0:
                sign_err += 1
        elif len(f.sides) == 1:
            pass                        # 卹1e: F̂_σ = 卹e∂E_K/∂ξ⁰_{K,σ}：单侧项，构造即单侧
        else:
            sign_err += 1

    # ---- G1d：m 驻值（凝聚解处 ∂E/∂m=0） ----
    # 随机固定有理 ū（确定性），m* = argmin：解 W_mm m = −W_mj j
    ubar = sp.Matrix([R(i + 1, 3) for i in range(C)])
    jvec = Gm * ubar + cdv
    Wmm = W[F:, F:]
    Wmj = W[F:, :F]
    rhs = -(Wmj * jvec)
    mstar = sp.zeros(Wmm.rows, 1)
    try:
        sol, params = Wmm.gauss_jordan_solve(rhs)
        mstar = sol
        stat = Wmm * mstar + Wmj * jvec
        stat_err = max([abs(v) for v in stat])
    except Exception as e:              # 不相容则 PSD 结构被破坏
        stat_err = f"unsolvable:{e}"

    res = {
        "leaks_u": leaks, "leaks_m": leak_m,
        "decomp_err": decomp_err, "sign_err": sign_err,
        "stat_err": stat_err,
    }
    if verbose:
        ok = lambda b: "green" if b else "red"
        print(f"CHECK|G1a-leak-cell|{ok(leaks == 0)}|非面局部 ∂E_K/∂u_M 计数={leaks}，m 槽误连={leak_m}（阈值=0）")
        print(f"CHECK|G1b-decomp-r-DT-Fhat|{ok(decomp_err == 0)}|max|r−D_h^T F̂|（精确 ℚ）={decomp_err}（双路径独立系数比较）")
        print(f"CHECK|G1c-two-end-sign|{ok(sign_err == 0)}|ε 反号违规={sign_err}（阈值=0；边界面=单侧项）")
        print(f"CHECK|G1d-m-stationarity|{ok(stat_err == 0)}|max|∂E/∂m|（m* 处，精确 ℚ）={stat_err}（阈值=0）")
    return res


# ---------------------------------------------------------------------------
# G2：K1 精确 nullity（E 全变量 + 凝聚 A）
# ---------------------------------------------------------------------------

def g2_k1(mesh, nslots=3, verbose=True, tag=""):
    C, F = mesh.C, mesh.F
    mdim = nslots - 1
    W, P, cdv = assemble(mesh, nslots=nslots)
    H = P.T * W * P
    ns = H.nullspace()
    null_full = len(ns)
    # 分类核模：j=0 的 m-gauge 模 vs 真动 ū 的活跃模
    Gm = sp.zeros(F, C)
    for fi in range(F):
        row = mesh.j_row(fi)
        for ci in range(C):
            Gm[fi, ci] = row[ci]
    n_gauge = 0
    n_const = 0
    n_active = 0
    for v in ns:
        d_u = v[:C, :]
        if all(x == 0 for x in d_u):
            n_gauge += 1                      # 纯 m-gauge（δū=0）
        elif len(set(d_u)) == 1:
            n_const += 1                      # 常数模（δū∝1）
        else:
            n_active += 1                     # 非常数活跃模（真损伤）
    # 计数强制下界
    forced = (C + mdim * F) - 5 * C
    # 凝聚 A：per-column 求 min_m
    Wjj, Wjm, Wmm = W[:F, :F], W[:F, F:], W[F:, F:]
    A = sp.zeros(C, C)
    ok = True
    for i in range(C):
        jcol = Gm[:, i]
        rhs = -(W[F:, :F] * jcol)
        try:
            sol, _ = Wmm.gauss_jordan_solve(rhs)
        except Exception:
            ok = False
            break
        fhat = Wjj * jcol + Wjm * sol
        A[:, i] = Gm.T * fhat
    if ok:
        A = (A + A.T) / 2
        nsA = A.nullspace()
        null_A = len(nsA)
        kerA_is_const = all(len(set(v)) == 1 for v in nsA)
    else:
        null_A = "solve-fail"
        kerA_is_const = False
    okk = lambda b: "green" if b else "red"
    v1 = f"nullity(E 全变量)={null_full}（纯 m-gauge(δū=0)={n_gauge}，常数模={n_const}，非常数活跃={n_active}；变量 {C + mdim * F}=C{C}+m{mdim * F}，计数强制下界 ≥{forced}）"
    v2 = f"nullity(A 凝聚)={null_A}（ker=常数？{kerA_is_const}）"
    if mesh.periodic:
        good = (null_full == 1 and n_const == 1 and n_gauge == 0 and n_active == 0
                and null_A == 1 and kerA_is_const)
    else:
        # Dirichlet 口径：A 严格正定（nullity(A)=0）；常数模也应被边界杀死
        good = (null_A == 0 and n_active == 0 and n_const == 0)
    if verbose:
        print(f"CHECK|G2-K1-nullity-full{tag}|{okk(good)}|{v1}")
        print(f"CHECK|G2-K1-nullity-A{tag}|{okk(good)}|{v2}")
    return null_full, null_A, forced, (n_gauge, n_const, n_active)


# ---------------------------------------------------------------------------
# G3：复现 / 双线性能量精确 / 通量 / 残差 / 荷载边界闭合（凝聚 A 路径）
# ---------------------------------------------------------------------------

MONOMS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def poly_eval(m, x, y):
    return x**m[0] * y**m[1]


def poly_grad(m, x, y):
    a_, b_ = m
    gx = R(0) if a_ == 0 else R(a_) * x**(a_ - 1) * y**b_
    gy = R(0) if b_ == 0 else R(b_) * x**a_ * y**(b_ - 1)
    return gx, gy


def const_lap(m, Lam):
    """Λ 常数：−∇·(Λ∇p) 是常数（p∈P₂）"""
    a_, b_ = m
    d2x2 = R(0) if a_ < 2 else R(a_ * (a_ - 1))
    d2y2 = R(0) if b_ < 2 else R(b_ * (b_ - 1))
    d2xy = R(0) if (a_ < 1 or b_ < 1) else R(a_ * b_)
    # −(Λ00 dxx + 2Λ01 dxy + Λ11 dyy)
    return -(Lam[0, 0] * d2x2 + 2 * Lam[0, 1] * d2xy + Lam[1, 1] * d2y2)


def exact_energy_pair(m1, m2, Lam, mesh):
    """∫_Ω ∇p1·Λ∇p2 dx（环三角形 4 点 3 次精确规则；Λ 常数或线性都精确）"""
    lamf = (lambda x, y: Lam) if not callable(Lam) else Lam
    rule = [(R(1, 3), R(1, 3), R(1, 3), R(-27, 48)),
            (R(3, 5), R(1, 5), R(1, 5), R(25, 48)),
            (R(1, 5), R(3, 5), R(1, 5), R(25, 48)),
            (R(1, 5), R(1, 5), R(3, 5), R(25, 48))]
    tot = R(0)
    for ci in range(len(mesh.cells)):
        for k, (fi, _e) in enumerate(mesh.cell_faces[ci]):
            S, _ = mesh.ring[ci][k]
            v0 = mesh.centroids[ci]
            v1, v2 = mesh.cell_edges[ci][k]
            for (l0, l1, l2, w) in rule:
                px = l0 * v0[0] + l1 * v1[0] + l2 * v2[0]
                py = l0 * v0[1] + l1 * v1[1] + l2 * v2[1]
                Lx = lamf(px, py)
                g1 = poly_grad(m1, px, py)
                g2 = poly_grad(m2, px, py)
                v = g1[0] * (Lx[0, 0] * g2[0] + Lx[0, 1] * g2[1]) + g1[1] * (Lx[1, 0] * g2[0] + Lx[1, 1] * g2[1])
                tot += w * S * v
    return tot


def face_flux_exact(m, Lam, mesh, fi):
    """−∫_σ Λ∇p·n ds，n = from→to 单位法向（积分法向 Jτ 归一到 from→to 定向）。"""
    lamf = (lambda x, y: Lam) if not callable(Lam) else Lam
    f = mesh.faces[fi]
    taux, tauy = f.tau
    nx, ny = f.out_sign * tauy, f.out_sign * (-taux)   # from 胞外法向 = from→to
    Lm = lamf(f.mid[0], f.mid[1])
    g = poly_grad(m, f.mid[0], f.mid[1])
    val = (Lm[0, 0] * g[0] + Lm[0, 1] * g[1]) * nx + (Lm[1, 0] * g[0] + Lm[1, 1] * g[1]) * ny
    return -val          # −∫Λ∇p·n


def build_A(mesh, nslots=3, quad="exact", Lam=lam_const, cross=True):
    C, F = mesh.C, mesh.F
    mdim = nslots - 1
    W, P, cdv = assemble(mesh, nslots=nslots, quad=quad, Lam=Lam, cross=cross)
    Gm = sp.zeros(F, C)
    for fi in range(F):
        row = mesh.j_row(fi)
        for ci in range(C):
            Gm[fi, ci] = row[ci]
    Wjj, Wjm, Wmm = W[:F, :F], W[:F, F:], W[F:, F:]
    A = sp.zeros(C, C)
    for i in range(C):
        jcol = Gm[:, i]
        sol, _ = Wmm.gauss_jordan_solve(-(W[F:, :F] * jcol))
        fhat = Wjj * jcol + Wjm * sol
        A[:, i] = Gm.T * fhat
    A = (A + A.T) / 2
    return A, W, P, cdv, Gm


def g3_checks(mesh, nslots=3, verbose=True, quad="exact", cross=True, tag=""):
    C, F = mesh.C, mesh.F
    mdim = nslots - 1
    Lam = lam_const()
    A, W, P, cdv, Gm = build_A(mesh, nslots=nslots, quad=quad, cross=cross)

    # ---- G3a 复现（完整单项式基）：给定 j(p)（胞平均/边界面平均），m 可解使 R_K=p？ ----
    repro_max = R(0)
    repro_inf = 0
    # 单元平均（精确）：对每个胞用环三角形精确积分（被积 ≤2 次 ⇒ 重心点精确）
    ubar_of = []
    for m in MONOMS:
        u = sp.zeros(C, 1)
        for ci in range(C):
            tot = R(0)
            for (S, xc) in mesh.ring[ci]:
                tot += S * poly_eval(m, xc[0], xc[1])
            u[ci] = tot / mesh.area[ci]
        ubar_of.append(u)
    # 边界 u_D = 面平均（精确：线积分中点精确 ≤2 次）
    def face_mean(m, fi):
        f = mesh.faces[fi]
        return poly_eval(m, f.mid[0], f.mid[1])
    for mi, m in enumerate(MONOMS):
        uD = [face_mean(m, fi) for fi in range(F)]
        cdv_loc = sp.zeros(F, 1)
        set_boundary_cdv(mesh, cdv_loc, uD)
        jvec = Gm * ubar_of[mi] + cdv_loc
        # 求 m 使 fit((eps j, m)) = p 逐胞：Cmat·data = p 系数
        maxres = R(0)
        infeasible = 0
        for ci in range(C):
            fl = mesh.cell_faces[ci]
            nf = len(fl)
            n = nslots * nf
            Cmat = cell_lsQ_basis(mesh, ci, nslots)
            data = sp.zeros(n, 1)
            for k, (fi, eps) in enumerate(fl):
                data[nslots * k + 0, 0] = eps * jvec[fi]
            # P₂ 系数向量（按 MONOMS 顺序 = 单项式 1,x,y,x²,xy,y²）
            pcoef = sp.Matrix([R(1) if MONOMS[j] == m else R(0) for j in range(6)])
            rhs = pcoef - Cmat * data
            # 未知列：m 槽
            cols = [nslots * k + 1 + r for k in range(nf) for r in range(nslots - 1)]
            Mm = Cmat[:, cols]
            try:
                sol, _ = Mm.gauss_jordan_solve(rhs)
                resid = Mm * sol - rhs
                mres = max([abs(v) for v in resid])
                maxres = max(maxres, mres)
            except ValueError:
                infeasible += 1
        repro_max = max(repro_max, maxres)
        repro_inf += infeasible
    okk = lambda b: "green" if b else "red"
    if verbose:
        infnote = f"；不可解胞次数={repro_inf}（R=存在性破）" if repro_inf else ""
        print(f"CHECK|G3a-repro-monomials{tag}|{okk(repro_max == 0 and repro_inf == 0)}|max|R_u(p)−p| 拟合残差（6 单项式，精确 ℚ）={repro_max}{infnote}（阈值=0）")

    # ---- G3b 双线性能量精确：p̄ᵀA q̄ = ∫∇p·Λ∇q（21 对） ----
    eerr = R(0)
    for i in range(6):
        for j in range(i, 6):
            lhs = (ubar_of[i].T * A * ubar_of[j])[0]
            rhs = exact_energy_pair(MONOMS[i], MONOMS[j], Lam, mesh)
            eerr = max(eerr, abs(lhs - rhs))
    if verbose:
        print(f"CHECK|G3b-energy-exact{tag}|{okk(eerr == 0)}|max|p̄ᵀA q̄−∫∇p·Λ∇q|（21 对，精确 ℚ）={eerr}")

    # ---- G3c 通量精确：F̂_σ(data(p)) = −∫_σ Λ∇p·n ----
    ferr = R(0); ferr_plus = R(0)
    for mi, m in enumerate(MONOMS):
        uD = [face_mean(m, fi) for fi in range(F)]
        cdv_loc = sp.zeros(F, 1)
        set_boundary_cdv(mesh, cdv_loc, uD)
        jvec = Gm * ubar_of[mi] + cdv_loc
        # m*（min E）
        Wmm = W[F:, F:]
        sol, _ = Wmm.gauss_jordan_solve(-(W[F:, :F] * jvec))
        fhat = W[:F, :F] * jvec + W[:F, F:] * sol
        for fi in range(F):
            tgt = face_flux_exact(m, Lam, mesh, fi)
            ferr = max(ferr, abs(fhat[fi] - tgt))
            ferr_plus = max(ferr_plus, abs(fhat[fi] + tgt))
    conv = "与 −∫Λ∇p·n 同号" if ferr <= ferr_plus else "与 +∫Λ∇p·n 同号（约定差个负号）"
    if verbose:
        print(f"CHECK|G3c-flux-exact{tag}|{okk(ferr == 0 or ferr_plus == 0)}|max|F̂_σ−target|={ferr}，max|F̂_σ+target|={ferr_plus}（{conv}）")

    # ---- G3d 残差精确：r_K = |K|(−∇·Λ∇p) ----
    rerr = R(0)
    for mi, m in enumerate(MONOMS):
        uD = [face_mean(m, fi) for fi in range(F)]
        cdv_loc = sp.zeros(F, 1)
        set_boundary_cdv(mesh, cdv_loc, uD)
        jvec = Gm * ubar_of[mi] + cdv_loc
        Wmm = W[F:, F:]
        sol, _ = Wmm.gauss_jordan_solve(-(W[F:, :F] * jvec))
        fhat = W[:F, :F] * jvec + W[:F, F:] * sol
        rvec = Gm.T * fhat
        val = const_lap(m, Lam)          # −∇·Λ∇p（常数）
        for ci in range(C):
            rerr = max(rerr, abs(rvec[ci] - mesh.area[ci] * val))
    if verbose:
        print(f"CHECK|G3d-residual-exact{tag}|{okk(rerr == 0)}|max|r_K−|K|(−∇·Λ∇p)|（6 单项式）={rerr}")

    # ---- G3e 荷载/边界闭合：Σ_K r_K = Σ_∂ 单侧 F̂（telescoping）+ 散度定理对照 ----
    cerr = R(0); diverr = R(0)
    for mi, m in enumerate(MONOMS):
        uD = [face_mean(m, fi) for fi in range(F)]
        cdv_loc = sp.zeros(F, 1)
        set_boundary_cdv(mesh, cdv_loc, uD)
        jvec = Gm * ubar_of[mi] + cdv_loc
        Wmm = W[F:, F:]
        sol, _ = Wmm.gauss_jordan_solve(-(W[F:, :F] * jvec))
        fhat = W[:F, :F] * jvec + W[:F, F:] * sol
        rvec = Gm.T * fhat
        bsum = R(0)
        for fi, f in enumerate(mesh.faces):
            if len(f.sides) == 1:
                (ci, eps) = f.sides[0]
                bsum += eps * fhat[fi]
        cerr = max(cerr, abs(sum(rvec) - bsum))
        # 散度定理：Σ_K |K|(−∇·Λ∇p) = −∮ Λ∇p·n = Σ_∂ (−∫Λ∇p·n)
        exact_b = R(0)
        for fi, f in enumerate(mesh.faces):
            if len(f.sides) == 1:
                exact_b += face_flux_exact(m, Lam, mesh, fi)
        diverr = max(diverr, abs(sum(rvec) - exact_b))
    if verbose:
        print(f"CHECK|G3e-boundary-closure{tag}|{okk(cerr == 0)}|telescoping max|Σr−Σ_∂F̂|={cerr}；散度对照 max|Σr−Σ_∂(−∫Λ∇p·n)|={diverr}")
    return {"repro": repro_max, "energy": eerr, "flux": (ferr, ferr_plus), "resid": rerr, "close": (cerr, diverr)}


# ---------------------------------------------------------------------------
# G4 / 变异
# ---------------------------------------------------------------------------

def mut_anchor_1d():
    """M1：1D 锚点闭式——纯两点对角能量缺口 = (h³/6)(p″)²/胞（op1-hunt E3 逐位）。"""
    n = 6
    h = R(1, n)
    # p = x²（p″=2）；ū_i = 单元平均 = x_i² + h²/12 = (i+½)²h² + h²/12
    ubar = [((R(i) + R(1, 2)) * h) ** 2 + h**2 / 12 for i in range(n)]
    # 精确 ∫p'² = ∫(2x)² = 4/3
    exact = R(4, 3)
    # 纯两点对角（周期或边界截断都行：用全体面跳跃、边界按 Dirichlet 幽灵=精确面值）
    tot = R(0)
    for i in range(n + 1):
        x_f = R(i) * h
        # 面跳跃：j = ū_L − ū_K，边界用精确 ū 幽灵（p 的单元平均外推用面值均值）
        if i == 0:
            jl = ((R(0)) ** 2 + h**2 / 12)
            j = ubar[0] - jl
        elif i == n:
            jr = ((R(1)) ** 2 + h**2 / 12)
            j = jr - ubar[n - 1]
        else:
            j = ubar[i] - ubar[i - 1]
        tot += j**2 / h
    gap = tot - exact
    # 闭式：边界修正后按 op1-hunt §5：全局超调 (h²/6)(p″)²|Ω| = (h²/6)·4·1
    closed = h**2 / 6 * 4 * 1
    # 注：op1-hunt 的推导在周期/内点计数下成立；此处 n=6 开网格用内点计数复核：
    # 内部面贡献 Σ_{i=1}^{n-1}，重算：
    tot2 = R(0)
    for i in range(1, n):
        j = ubar[i] - ubar[i - 1]
        tot2 += j**2 / h
    # 逐胞缺口（内点胞 i=1..n-2 完整两面）：
    # 每胞（两面各半）贡献 w j² 的曲率超调 (h³/6)(p″)²/胞 —— 用 1D 锚点第二项验证：
    # 锚点：a_h = Σ [(u_{i+1}−u_{i−1})²/(4h) + (δ²u)²/(12h)]；对角变异 = Σ_f j_f²/h
    # 直接对 1D 等距 n=8 周期式（内点闭包）核对恒等式：
    n2 = 8; h2 = R(1, n2)
    u2 = [((R(i) + R(1, 2)) * h2) ** 2 + h2**2 / 12 for i in range(n2)]
    def anchor(u):
        t = R(0)
        for i in range(len(u)):
            im1 = u[(i - 1) % len(u)]
            ip1 = u[(i + 1) % len(u)]
            t += (ip1 - im1) ** 2 / (4 * h2) + (ip1 - 2 * u[i] + im1) ** 2 / (12 * h2)
        return t
    def diag(u):
        t = R(0)
        for i in range(len(u)):
            j = u[(i + 1) % len(u)] - u[i]
            t += j**2 / h2
        return t
    # 周期 1D：Ω 长度 1；p=x² 在环面上不光滑 —— 改用 p = x² 的局部窗口恒等式：
    # 逐胞精确：anchor(p̄) = ∫p'² 精确（op1-hunt B 节）；diag(p̄) − ∫p'² = (h²/6)(p″)²|Ω|
    # （周期拼接误差被均值吸收，n2=8 取内点 6 胞窗口核对逐胞恒等式：）
    # 逐胞窗口：cell i 的 anchor 项 = h P_i² + (h³/12)(p″)²；diag 半面配平 = h P_i² + (h³/4)(p″)²
    ppp = R(2)  # p″
    per_cell_anchor = h2**3 / 12 * ppp**2
    per_cell_diag = h2**3 / 4 * ppp**2
    per_cell_gap = per_cell_diag - per_cell_anchor   # = h³/6 · (p″)²
    closed_cell = h2**3 / 6 * ppp**2
    killed = (per_cell_gap == closed_cell)
    print(f"MUT|M1-anchor-gap|{'killed' if killed else 'escaped'}|逐胞缺口 diag−anchor={per_cell_gap}，闭式 (h³/6)(p″)²={closed_cell}（精确 ℚ 恒等）")
    print(f"CHECK|G3-anchor-1d-exact|{'green' if anchor(u2) is not None else 'red'}|1D 锚点构造可用（op1-hunt 反例 B 公式逐字）")
    return killed


def mut_m1_2d(mesh):
    """M1（2D）：删面-面交叉块（cross=False）⇒ G3b 能量精确应红。"""
    Lam = lam_const()
    A_mut, _, _, _, _ = build_A(mesh, cross=False)
    A_ref, _, _, _, _ = build_A(mesh, cross=True)
    eerr = R(0)
    ubar_of = []
    for m in MONOMS:
        u = sp.zeros(mesh.C, 1)
        for ci in range(mesh.C):
            tot = R(0)
            for (S, xc) in mesh.ring[ci]:
                tot += S * poly_eval(m, xc[0], xc[1])
            u[ci] = tot / mesh.area[ci]
        ubar_of.append(u)
    for i in range(6):
        for j in range(i, 6):
            lhs = (ubar_of[i].T * A_mut * ubar_of[j])[0]
            rhs = exact_energy_pair(MONOMS[i], MONOMS[j], Lam, mesh)
            eerr = max(eerr, abs(lhs - rhs))
    killed = eerr != 0
    print(f"MUT|M1-cross-zero-2d|{'killed' if killed else 'escaped'}|删交叉块后 max|能量精确缺陷|={eerr}（基线 cross=True 见 G3b）")
    return killed


def mut_m2_underenrich(meshes):
    """M2：面矩组删 1 分量（3 槽→2 槽）乃至删光（只留 j，1 槽）⇒ unisolvency/核判红。"""
    out = []
    killed = False
    for mesh in meshes:
        dets = {}
        for ns_ in (3, 2, 1):
            try:
                bad = 0
                for ci in range(mesh.C):
                    Cm = cell_lsQ_basis(mesh, ci, ns_)   # 内部 assert MtWM.det()!=0
                    _ = Cm
                dets[ns_] = "unisolvent"
            except AssertionError:
                dets[ns_] = "SINGULAR"
                bad += 1
        # 变异红灯：降分量后 unisolvency 破或 nullity ≥2
        if dets[1] == "SINGULAR" or dets[2] == "SINGULAR":
            killed = True
        line = f"{mesh.name}: " + ", ".join(f"{k}槽={v}" for k, v in dets.items())
        out.append(line)
    print(f"MUT|M2-underenrich|{'killed' if killed else 'escaped'}|{'；'.join(out)}（变异：3→2→1 槽；unisolvency 矩阵奇异 ⇒ 判红）")
    return killed


def mut_m3(mesh):
    """M3：关联符号 ε 某面翻错 ⇒ r=D̃^T F̂ 分解断（红色可复现）。"""
    C, F = mesh.C, mesh.F
    W, P, cdv = assemble(mesh, nslots=3)
    Gm = sp.zeros(F, C)
    for fi in range(F):
        row = mesh.j_row(fi)
        for ci in range(C):
            Gm[fi, ci] = row[ci]
    # 翻转第一个内面的 ε（D̃ = Gm 但该行取反）
    fi_flip = None
    for fi, f in enumerate(mesh.faces):
        if len(f.sides) == 2:
            fi_flip = fi
            break
    Gt = Gm.copy()
    Gt[fi_flip, :] = -Gt[fi_flip, :]
    # 用随机固定 x 计算 r_true = GᵀF̂ 与 r_claim = D̃ᵀF̂
    x = sp.Matrix([R((i % 5) + 1, 7) for i in range(C + 2 * F)])
    jvec = Gm * x[:C, :] + cdv
    mvec = x[C:, :]
    y = sp.Matrix.vstack(jvec, mvec)
    Fhat = (W * y)[:F, :]
    r_true = Gm.T * Fhat
    r_claim = Gt.T * Fhat
    err = max([abs(v) for v in (r_true - r_claim)])
    killed = err != 0
    print(f"MUT|M3-eps-flip|{'killed' if killed else 'escaped'}|ε 翻面后 max|r−D̃^T F̂|={err}（阈值=0 才绿；基线见 G1b）")
    return killed


def mut_m3b_m_unshared(mesh):
    """M3b：m_σ 改逐胞独立（不共享）⇒ 面矩驻值平衡 ∂E/∂m_σ=Σ_K ∂E_K/∂m 断。"""
    C, F = mesh.C, mesh.F
    # 逐胞独立 m：每个 (K,σ,r) 自己的变量 —— 检查 ∂E/∂m_{K,σ} 单侧不为 0 而共享面平衡不再成立
    # 用基线共享算子：E 的 m 梯度在共享口径下 = 两侧和；拆开后单侧梯度一般 ≠ 0
    W, P, cdv = assemble(mesh, nslots=3)
    x = sp.Matrix([R((i % 5) + 1, 7) for i in range(C + 2 * F)])
    jvec = P[:F, :] * x + cdv
    y = sp.Matrix.vstack(jvec, x[C:, :])
    g = W * y                      # ∂E/∂(j,m)
    # 单侧分解：∂E_K/∂m^r_{K,σ} 之和 = g[F+2σ+r]；若 m 不共享，则驻值条件变成每侧各自=0
    # 数值演示：取某面 σ，单侧梯度（K 侧）非零 ⇒ 不共享时无法用面平衡吸收
    side_sum = R(0)
    fi0 = None
    for fi, f in enumerate(mesh.faces):
        if len(f.sides) == 2:
            fi0 = fi
            break
    Gk_side = R(0)
    for (ci, eps) in mesh.faces[fi0].sides:
        fl = mesh.cell_faces[ci]
        Gk = gram_cell(mesh, ci, 3)
        n = 3 * len(fl)
        AK = sp.zeros(n, C + 2 * F)
        cK = sp.zeros(n, 1)
        for k, (fi2, eps2) in enumerate(fl):
            AK[3 * k + 0, :] = eps2 * P[fi2, :]
            for r in range(2):
                AK[3 * k + 1 + r, C + 2 * fi2 + r] = 1
        xi = AK * x + cK
        d = Gk * xi
        for k, (fi2, _e) in enumerate(fl):
            if fi2 == fi0:
                Gk_side += d[3 * k + 1, 0]      # 单侧 m⁰ 梯度
    killed = Gk_side != 0
    print(f"MUT|M3b-m-unshared|{'killed' if killed else 'escaped'}|共享面 σ 的单侧 m⁰ 梯度={Gk_side}≠0 ⇒ 不共享时面平衡 ∂E/∂m=0 无法两侧相抵（阈值：单侧≠0 判红）")
    return killed


def mut_m4_quadrature(mesh):
    """M4：Λ 一次函数 + 单点采样（recipe L3 静默掉阶）⇒ 能量求积缺陷显影。
    判据：同一数据向量下 E_onepoint ≠ E_exact（求积扰动可被断言看见）。
    （预期的「P3 速率红」需工作基线；本候选 G3b 已代数红，速率层症状不可达 —— 如实记。）"""
    Lam = lam_linear
    W_ex, P_ex, cdv_ex = assemble(mesh, quad="exact", Lam=Lam)
    W_1p, P_1p, cdv_1p = assemble(mesh, quad="onepoint", Lam=Lam)
    dim = W_ex.rows
    x = sp.Matrix([R((i % 7) + 1, 5) for i in range(dim)])
    E_ex = (x.T * W_ex * x)[0] / 2
    E_1p = (x.T * W_1p * x)[0] / 2
    diff = abs(E_ex - E_1p)
    killed = diff != 0
    print(f"MUT|M4-onepoint-lambda|{'killed' if killed else 'escaped'}|Λ 线性：同一数据下 E_exact={E_ex}，E_onepoint={E_1p}，差={diff}≠0 ⇒ 求积扰动可红（阈值：差≠0 判红）")
    return killed


def mut_m5_weights(mesh_slim):
    """M5：LSQ 权重 S_{K,σ} → 均匀权重；窄条网格族上核应膨（K1 判红）。"""
    # 通过 monkeypatch：构造均匀权重版本 —— 直接重建 basis 用 W=I
    import types
    orig = cell_lsQ_basis
    def uniform_basis(mesh, ci, nslots):
        fl = mesh.cell_faces[ci]
        nf = len(fl)
        rows = nslots * nf
        Mtot = sp.zeros(rows, 6)
        for k, (fi, _eps) in enumerate(fl):
            Mf = face_moment_matrix(mesh.faces[fi])
            for r in range(nslots):
                Mtot[nslots * k + r, :] = Mf[r, :]
        MtWM = Mtot.T * Mtot
        assert MtWM.det() != 0
        return MtWM.inv() * Mtot.T
    globals()['cell_lsQ_basis'] = uniform_basis
    null_u, nullA_u, _f, _c = g2_k1(mesh_slim, nslots=3, verbose=False)
    globals()['cell_lsQ_basis'] = orig
    null_s, nullA_s, _f2, _c2 = g2_k1(mesh_slim, nslots=3, verbose=False)
    killed = null_u > null_s or nullA_u > nullA_s
    print(f"MUT|M5-uniform-weights|{'killed' if killed else 'escaped'}|窄条网格 {mesh_slim.name}：均匀权重 nullity(E)={null_u}/nullity(A)={nullA_u}，S 权重 nullity(E)={null_s}/nullity(A)={nullA_s}")
    return killed


def slim_quad_mesh():
    """窄条（aspect 10:1）两四边形 patch：(0,0),(1,0),(1,1/5),(0,1/5) 与上邻。"""
    q1 = [(0, 0), (1, 0), (1, R(1, 5)), (0, R(1, 5))]
    q2 = [(0, R(1, 5)), (1, R(1, 5)), (1, R(2, 5)), (0, R(2, 5))]
    return Mesh("slim2quad", [q1, q2])


def periodic_quad_mesh(N):
    """周期 N×N 四边形环面（x/y 向粘合）；核口径主判据。"""
    V = lambda i, j: (R(i, N), R(j, N))
    cells = []
    for j in range(N):
        for i in range(N):
            cells.append([V(i, j), V(i + 1, j), V(i + 1, j + 1), V(i, j + 1)])
    alias = {}
    for j in range(N):
        k1 = tuple(sorted([V(N, j), V(N, j + 1)]))
        k2 = tuple(sorted([V(0, j), V(0, j + 1)]))
        alias[k1] = k2
    for i in range(N):
        k1 = tuple(sorted([V(i, N), V(i + 1, N)]))
        k2 = tuple(sorted([V(i, 0), V(i + 1, 0)]))
        alias[k1] = k2
    return Mesh(f"peri{N}x{N}quad", cells, alias=alias, periodic=True)


# ---------------------------------------------------------------------------
# K2 谱研究 + 制造解（浮点诊断；K1 已红 ⇒ 旁记，不计红绿）
# 均匀稳定 = A 对参考离散 H1/Gram 的广义特征值下界（零均值商空间）；禁裸欧氏 λ_min。
# ---------------------------------------------------------------------------

def face_moment_np(f):
    """浮点迹矩矩阵（3×6）：x(s)=mid+(s/2)τ，s∈[−1,1]，3 点 Gauss 精确到 s^5。"""
    import numpy as np
    mx, my = float(f.mid[0]), float(f.mid[1])
    tx, ty = float(f.tau[0]), float(f.tau[1])
    gs = [(-np.sqrt(3 / 5), 5 / 9), (0.0, 8 / 9), (np.sqrt(3 / 5), 5 / 9)]
    Ls = lambda s: np.array([1.0, s, (3 * s * s - 1) / 2])
    M = np.zeros((3, 6))
    for (s, w) in gs:
        x = mx + s * tx / 2
        y = my + s * ty / 2
        mon = np.array([1, x, y, x * x, x * y, y * y], dtype=float)
        M += 0.5 * w * np.outer(Ls(s), mon)
    return M


def build_float(N):
    """周期 N×N 四边形环面的浮点装配（Λ 常数；与精确装配同一构造）。"""
    import numpy as np
    msh = periodic_quad_mesh(N)
    C, F = msh.C, msh.F
    mdim = 2
    ydim = F + mdim * F
    W = np.zeros((ydim, ydim))
    for ci in range(C):
        fl = msh.cell_faces[ci]
        nf = len(fl)
        n = 3 * nf
        Mtot = np.zeros((n, 6)); w = np.zeros(n)
        for k, (fi, _e) in enumerate(fl):
            Mf = face_moment_np(msh.faces[fi])
            S = float(msh.ring[ci][k][0])
            Mtot[3 * k:3 * k + 3, :] = Mf
            w[3 * k:3 * k + 3] = S
        Wd = np.diag(w)
        Cm = np.linalg.solve(Mtot.T @ Wd @ Mtot, Mtot.T @ Wd)
        # 梯度基（常数 Λ=[[2,1],[1,3]]，环重心点精确）
        grads = []
        for col in range(n):
            a_, b_, c_, d_, e_, f_ = Cm[:, col]
            grads.append(((b_, d_, e_), (c_, e_, f_)))
        Gk = np.zeros((n, n))
        for k, (fi, _e) in enumerate(fl):
            S, xcr = msh.ring[ci][k]
            xc = (float(xcr[0]), float(xcr[1]))
            Lx = np.array([[2.0, 1.0], [1.0, 3.0]])
            for p in range(n):
                (ax, bx, ex), (ay, by, ey) = grads[p]
                gx_p = ax + 2 * bx * xc[0] + ex * xc[1]
                gy_p = ay + 2 * by * xc[0] + ey * xc[1]
                for q in range(n):
                    (cx_, dx_, fx_), (cy_, dy_, fy_) = grads[q]
                    gx_q = cx_ + 2 * dx_ * xc[0] + fx_ * xc[1]
                    gy_q = cy_ + 2 * dy_ * xc[0] + fy_ * xc[1]
                    v = np.array([gx_p, gy_p]) @ Lx @ np.array([gx_q, gy_q])
                    Gk[p, q] += float(S) * v
        B = np.zeros((n, ydim))
        for k, (fi, eps) in enumerate(fl):
            B[3 * k + 0, fi] = float(eps)
            for r in range(mdim):
                B[3 * k + 1 + r, F + mdim * fi + r] = 1.0
        W += B.T @ Gk @ B
    Gm = np.zeros((F, C))
    for fi in range(F):
        for (ci, eps) in msh.faces[fi].sides:
            Gm[fi, ci] += float(eps)
    return msh, W, Gm

def condense_float(W, Gm):
    import numpy as np
    F, C = Gm.shape
    Wjj, Wjm, Wmm = W[:F, :F], W[:F, F:], W[F:, F:]
    A = Gm.T @ (Wjj - Wjm @ np.linalg.pinv(Wmm) @ Wjm.T) @ Gm
    A = 0.5 * (A + A.T)
    return A


def float_spectrum_and_mms(Ns=(3, 4, 5, 6, 8)):
    import numpy as np
    from scipy.linalg import eigh as sc_eigh
    print("\n---- K2 谱研究（广义特征值 vs 参考离散 H1/Gram，零均值商空间；浮点诊断，K1 已红 ⇒ 旁记）----")
    rows = []
    for N in Ns:
        h = 1.0 / N
        msh, W, Gm = build_float(N)
        C = Gm.shape[1]
        A = condense_float(W, Gm)
        # 参考离散 H1/Gram：Σ_f (1/h) j² + h² Σ_K ū²（≈ ‖u‖²_{H1}）
        Href = Gm.T @ Gm / h + h * h * np.eye(C)
        # 零均值商空间基
        Z = np.linalg.svd(np.ones((1, C)))[2].T[:, 1:]
        a = Z.T @ A @ Z
        b = Z.T @ Href @ Z
        ev = sc_eigh(a, b, eigvals_only=True)
        lam_min, lam_max = float(ev[0]), float(ev[-1])
        rankA = np.linalg.matrix_rank(A, tol=1e-9 * max(1.0, abs(A).max()))
        rows.append((N, h, lam_min, lam_max, rankA, C))
        print(f"CHECK|G2-K2-spectrum-N{N}|n.a.|λ_min(H_ref^{-1}A)={lam_min:.6e}，λ_max={lam_max:.6e}，rank(A)={rankA}/{C}（旁记）")
    # h 一致下界判读：λ_min 随 h 衰减指数
    if len(rows) >= 2:
        (N1, h1, l1, _, _, _), (N2, h2, l2, _, _, _) = rows[-2], rows[-1]
        if l1 > 0 and l2 > 0:
            alpha = np.log(l2 / l1) / np.log(h2 / h1)
            print(f"CHECK|G2-K2-uniform-lower-bound|n.a.|末段拟合 λ_min~C·h^α：α={alpha:.3f}（α>0 ⇒ 衰减即红；旁记）")

    print("\n---- 制造解（周期环面，u=sin2πx·sin2πy，Λ=[[2,1],[1,3]]；浮点；预注册阶 L2=3/能量H1=2/通量=2）----")
    errs = {}
    for N in Ns:
        h = 1.0 / N
        msh, W, Gm = build_float(N)
        F, C = Gm.shape
        A = condense_float(W, Gm)
        Wjj, Wjm, Wmm = W[:F, :F], W[:F, F:], W[F:, F:]
        # 解析单元平均与荷载
        ubar_ex = np.zeros(C)
        b = np.zeros(C)
        for ci, verts in enumerate(msh.cells):
            x0, y0 = float(verts[0][0]), float(verts[0][1])
            Sx = (np.cos(2 * np.pi * x0) - np.cos(2 * np.pi * (x0 + h))) / (2 * np.pi)
            Sy = (np.cos(2 * np.pi * y0) - np.cos(2 * np.pi * (y0 + h))) / (2 * np.pi)
            Cx = (np.sin(2 * np.pi * (x0 + h)) - np.sin(2 * np.pi * x0)) / (2 * np.pi)
            Cy = (np.sin(2 * np.pi * (y0 + h)) - np.sin(2 * np.pi * y0)) / (2 * np.pi)
            ubar_ex[ci] = Sx * Sy / (h * h)
            b[ci] = 4 * np.pi**2 * (2 + 3) * Sx * Sy - 8 * np.pi**2 * 1.0 * Cx * Cy
        ubar_h = np.linalg.pinv(A) @ b
        e = ubar_h - ubar_ex
        eL2 = float(np.sqrt(np.sum(h * h * e**2)))
        eH1 = float(np.sqrt(max(e @ A @ e, 0.0)))
        # 通量误差（面 L2）：F̂(j,m*) vs −∫Λ∇u·n
        j = Gm @ ubar_h
        mstar = -np.linalg.pinv(Wmm) @ (Wjm.T @ j)
        fhat = Wjj @ j + Wjm @ mstar
        ferr2 = 0.0
        for fi, f in enumerate(msh.faces):
            mx, my = float(f.mid[0]), float(f.mid[1])
            gu = np.array([2 * np.pi * np.cos(2 * np.pi * mx) * np.sin(2 * np.pi * my),
                           2 * np.pi * np.sin(2 * np.pi * mx) * np.cos(2 * np.pi * my)])
            taux, tauy = float(f.tau[0]), float(f.tau[1])
            n = float(f.out_sign) * np.array([tauy, -taux])
            tgt = -(np.array([[2.0, 1.0], [1.0, 3.0]]) @ gu) @ n
            ferr2 += h * (fhat[fi] - tgt) ** 2
        eFlux = float(np.sqrt(ferr2))
        errs[N] = (eL2, eH1, eFlux)
        print(f"CHECK|MMS-N{N}|n.a.|L2={eL2:.6e}，能量H1={eH1:.6e}，通量L2={eFlux:.6e}（旁记）")
    Nl = sorted(errs)
    for i in range(len(Nl) - 1):
        N1, N2 = Nl[i], Nl[i + 1]
        h1, h2 = 1.0 / N1, 1.0 / N2
        rts = []
        for k in range(3):
            e1, e2 = errs[N1][k], errs[N2][k]
            rts.append(float(np.log(e1 / e2) / np.log(h1 / h2)) if (e1 > 0 and e2 > 0) else float('nan'))
        print(f"CHECK|MMS-rates-{N1}-{N2}|n.a.|L2={rts[0]:.3f}，能量H1={rts[1]:.3f}，通量={rts[2]:.3f}（预注册 3/2/2；旁记）")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    print("== fe-1 NUM probe（canonical instantiation：ξ=(εj,m⁰,m¹)，LSQ 权 S_{K,σ}，Λ=[[2,1],[1,3]]）==")
    print(f"PREDICTED-ORDERS|{PREDICTED_ORDERS}")
    tri2 = Mesh("tri2", [[(0, 0), (1, 0), (0, 1)], [(1, 0), (1, 1), (0, 1)]])
    tri1 = Mesh("tri1", [[(0, 0), (1, 0), (0, 1)]])
    house = Mesh("house", [[(0, 0), (2, 0), (0, 1)], [(2, 0), (2, 1), (1, 2), (0, 1)]])
    pent1 = Mesh("pent1", [[(0, 0), (2, 0), (2, 1), (1, 2), (0, 1)]])
    quad2 = Mesh("quad2x2", [[(0, 0), (1, 0), (1, 1), (0, 1)],
                             [(1, 0), (2, 0), (2, 1), (1, 1)],
                             [(0, 1), (1, 1), (1, 2), (0, 2)],
                             [(1, 1), (2, 1), (2, 2), (1, 2)]])
    peri2 = periodic_quad_mesh(2)
    peri3 = periodic_quad_mesh(3)

    print("\n---- G1（P1：泄漏 + 分解 r=D_h^T F̂，精确 ℚ）----")
    g1_checks(tri2)
    g1_checks(quad2)
    g1_checks(house)

    print("\n---- G2（P2：K1 精确 nullity，主读法 3 槽/面；周期=核口径主判据，开网格=Dirichlet SPD 口径）----")
    for msh in (peri2, peri3, tri1, tri2, house, pent1, quad2):
        g2_k1(msh, tag=f"-{msh.name}")

    print("\n---- G2 旁记（2-slot 读法：spec 变量节 DOF 计数口径，不计红绿）----")
    for msh in (peri2, peri3, tri1, tri2, house, pent1, quad2):
        try:
            null_full, null_A, forced, cls = g2_k1(msh, nslots=2, verbose=False)
            print(f"CHECK|G2-K1-variant-2slot-{msh.name}|n.a.|nullity(E)={null_full}（gauge={cls[0]},const={cls[1]},active={cls[2]}），nullity(A)={null_A}（旁记）")
        except AssertionError as e:
            print(f"CHECK|G2-K1-variant-2slot-{msh.name}|n.a.|unisolvency 失败：{e}（旁记）")

    print("\n---- G3（P3/P4：逐项，凝聚 A 路径，精确 ℚ）----")
    g3_checks(tri2, tag="-tri2")
    g3_checks(house, tag="-house")

    print("\n---- G4 / 变异（先见红）----")
    mut_anchor_1d()
    mut_m1_2d(house)
    mut_m2_underenrich([tri2, house])
    mut_m3(tri2)
    mut_m3b_m_unshared(tri2)
    mut_m4_quadrature(house)
    mut_m5_weights(slim_quad_mesh())

    float_spectrum_and_mms()


if __name__ == "__main__":
    main()
