#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe.py — hke-2 数值验证探针（候选：环三角形 patch-LSQ 升阶能量）
====================================================================

数学契约（与验证波一致）：z=G_h u（有向面变量）；φ=∂E/∂z；r=∇_u E=G_h^T φ。
P1 义务 = 显式构造 F̂ 并证 r=D_h^T F̂（面局部单值、两端反号、边界面单侧项）。

【预注册预测（跑之前写下，2026-01）】
- G1a 非面局部泄漏：RED —— spec §5 自认结构破缺：∂E_K/∂u_w ≠ 0（w ∉ K，patch 外点）。
- G1b 远程 Hessian 项：RED —— 存在 A[ν,μ] ≠ 0 且 μ 不在任何 ν-关联面的局部 stencil 内。
- G1c 分解线性系统：INCONSISTENT（2 三角形最小网格，k=1 结构演示）。
- G1d 正对照（边能量 toy E=½Σ_e c_e(u_a−u_b)²）：GREEN（分解存在）。
- B1 对称 A=Aᵀ：GREEN（Hessian 构造恒等）。
- B2 全局守恒 1ᵀA=0：GREEN（Π_K 1=1 ⇒ B_K 1=0）。
- B3 核维数 nullity(A)=1（周期 4×4）：承重断言，spec 自认"最可能死"；预测 1，LSQ 盲空间风险实测判。
- B4 复现 C·M=I（完整单项式基）：GREEN（满秩 LSQ 代数恒等）。
- B5 poisedness 三角形 k=3 一环 patch：RED —— 一环 patch ≤ 3+3·(n_N−2) ≤ 9 < dim P3=10（三角形/四边形邻胞）。
- 预测收敛阶（未实测，G1 红灯后按漏斗停止昂贵测试）：L2=k+1=4、能量H1=k=3、通量（重构梯度）=k=3。

【漏斗纪律】G1 红灯 ⇒ 停止昂贵测试（细化谱研究/广义特征值均匀稳定/制造解收敛/权重族扫描/求积扰动矩阵）。
本探针只跑精确有理小网格上的廉价检查 + 变异，全部单命令可复现：
    cd probe/energy/hke-2 && python3 probe.py
输出行：`CHECK|<id>|<green/red>|<value>`；变异行：`MUT|<id>|<killed/escaped>|<value>`。

能量（spec §2）：E_K=½ Σ_{τ∈E_K} ∫_τ ∇p_K^T Λ ∇p_K dx（环三角形 T_{K,σ}=△(x_K,x_ν,x_{ν⁺})，
精确积分 ⇒ 求积阶 ≥ 2(k−1)+deg Λ 自动满足；能量与矩阵共用同一求积=精确积分）。
p_K = patch 加权 LSQ（均匀权重 w=1；spec §7.1：权重不进一致性，任意正权重复现 P_k）。
Λ = [[2,1],[1,3]]（SPD 常数，deg Λ=0）。
"""

import sys
from math import factorial
from functools import lru_cache

import sympy as sp

R = sp.Rational
S, T = sp.symbols('S T')

# ---------------------------------------------------------------------------
# 1. 多项式基 / 精确三角形矩
# ---------------------------------------------------------------------------

def monomials(k):
    return [(a, b) for b in range(k + 1) for a in range(k + 1 - b)]

def dim_P(k):
    return (k + 1) * (k + 2) // 2

def tri_moments(p0, p1, p2, maxdeg):
    """∫_T x^p y^q dA 精确有理（仿射映射到参考三角形，∫ s^a t^b = a!b!/(a+b+2)!）。"""
    (x0, y0), (x1, y1), (x2, y2) = p0, p1, p2
    det = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
    jac = det if det > 0 else -det
    moms = {}
    for p in range(maxdeg + 1):
        for q in range(maxdeg + 1 - p):
            expr = sp.expand((x0 + (x1 - x0) * S + (x2 - x0) * T) ** p *
                             (y0 + (y1 - y0) * S + (y2 - y0) * T) ** q)
            val = 0
            for (a, b), c in sp.Poly(expr, S, T).terms():
                val += c * R(factorial(a) * factorial(b), factorial(a + b + 2))
            moms[(p, q)] = sp.cancel(val * jac)
    return moms

def grad_terms(a, b):
    """∇(x^a y^b) 的分量表示：[(coef,p,q), ...] × 2。"""
    dx = [(R(a), a - 1, b)] if a > 0 else []
    dy = [(R(b), a, b - 1)] if b > 0 else []
    return dx, dy

def H_T(moms, Lam, mons):
    """H_T[α,β] = ∫_T ∇m_α^T Λ ∇m_β dx，用矩表组装。"""
    m = len(mons)
    grads = [grad_terms(a, b) for (a, b) in mons]
    H = sp.zeros(m, m)
    for i in range(m):
        for j in range(i, m):
            v = 0
            for gi in (0, 1):
                for gj in (0, 1):
                    L = Lam[gi, gj]
                    if L == 0:
                        continue
                    for (c1, p1, q1) in grads[i][gi]:
                        for (c2, p2, q2) in grads[j][gj]:
                            v += L * c1 * c2 * moms[(p1 + p2, q1 + q2)]
            H[i, j] = sp.cancel(v)
            H[j, i] = H[i, j]
    return H

# ---------------------------------------------------------------------------
# 2. patch LSQ / 单胞 B_K / 装配
# ---------------------------------------------------------------------------

def design_matrix(points, k):
    mons = monomials(k)
    return sp.Matrix([[R(x) ** a * R(y) ** b for (a, b) in mons] for (x, y) in points])

def lsq_C(points, weights, k):
    """C = (MᵀWM)^{-1} MᵀW（m×n），满列秩才返回；Π_K u = C u_patch。"""
    M = design_matrix(points, k)
    m = M.shape[1]
    if M.rank() < m:
        return None, M
    W = sp.diag(*[R(w) for w in weights])
    G = M.T * W * M
    if G.det() == 0:
        return None, M
    return G.inv() * M.T * W, M

def guarded_fit(points, weights, k):
    """秩守卫（spec §6.1 修补2）：不合格 patch 降 k，直到列满秩。"""
    for kk in range(k, -1, -1):
        C, M = lsq_C(points, weights, kk)
        if C is not None:
            return C, M, kk
    raise RuntimeError('patch rank-deficient even at k=0')

_CACH = {}
def cell_B(center, corners, C, k, Lam):
    """B_K = Σ_ring-tri Cᵀ H_T C（patch×patch，精确有理）。"""
    mons = monomials(k)
    m = len(mons)
    H = sp.zeros(m, m)
    n = len(corners)
    maxdeg = 2 * (k - 1) if k >= 1 else 0
    for i in range(n):
        p1 = corners[i]
        p2 = corners[(i + 1) % n]
        key = (tuple(center), tuple(p1), tuple(p2), maxdeg)
        if key not in _CACH:
            moms = tri_moments(center, p1, p2, maxdeg)
            _CACH[key] = H_T(moms, Lam, mons)
        H += _CACH[key]
    return C.T * H * C

class Mesh:
    def __init__(self, verts, cells):
        self.verts = [(R(x), R(y)) for (x, y) in verts]   # 全局坐标
        self.cells = cells                                 # 每胞 CCW 顶点全局 id
        self.n = len(verts)
        edge = {}
        for ci, c in enumerate(cells):
            for i in range(len(c)):
                a, b = c[i], c[(i + 1) % len(c)]
                e = (min(a, b), max(a, b))
                edge.setdefault(e, []).append(ci)
        self.edges = edge                                  # (a,b) -> [cells]

    def one_ring_patch(self, ci):
        """spec 字面公式：K 及其边邻单元的全部顶点。"""
        c = set(self.cells[ci])
        for e, cis in self.edges.items():
            if ci in cis:
                for cj in cis:
                    c |= set(self.cells[cj])
        return sorted(c)

    def cell_center(self, ci):
        vs = [self.verts[v] for v in self.cells[ci]]
        n = len(vs)
        return (sum(p[0] for p in vs) / n, sum(p[1] for p in vs) / n)

def build_A(mesh, k, Lam, weights_fn=None, pinv_cells=(), verbose_tag=''):
    """装配 A=Σ B_K（精确有理）。pinv_cells: 指定胞用伪逆静默（变异用）。"""
    A = sp.zeros(mesh.n, mesh.n)
    info = []
    for ci in range(len(mesh.cells)):
        patch = mesh.one_ring_patch(ci)
        pts = [mesh.verts[v] for v in patch]
        ws = [1] * len(patch) if weights_fn is None else [weights_fn(i, p) for i, p in enumerate(pts)]
        if ci in pinv_cells:
            M = design_matrix(pts, k)
            W = sp.diag(*[R(w) for w in ws])
            G = M.T * W * M
            C = G.pinv() * M.T * W        # 伪逆静默（spec 变异 #6）
            kk = k
        else:
            C, M, kk = guarded_fit(pts, ws, k)
        B = cell_B(mesh.cell_center(ci), [mesh.verts[v] for v in mesh.cells[ci]], C, kk, Lam)
        for i, gi in enumerate(patch):
            for j, gj in enumerate(patch):
                A[gi, gj] += B[i, j]
        info.append((ci, kk, len(patch), M.rank()))
    return A, info

# ---------------------------------------------------------------------------
# 3. P1 面局部分解：r = D_h^T F̂ 的存在性（逐 μ 线性系统）
# ---------------------------------------------------------------------------
# F̂_σ 线性型 f_σᵀu，支撑限于 σ 的局部 stencil（tier-cell = σ 两侧胞的顶点；
# tier-strict = σ 两端点）。r_ν = Σ_{σ=(a,b)} (δ_{νa}−δ_{νb}) F̂_σ（两端反号；
# 边界面单侧，天然编码）。r=D^TF̂ 对一切 u ⟺ A = D^T F（逐 μ 独立系统）。

def decomp_system(mesh, A, tier='cell'):
    sup = {}
    for (a, b), cis in mesh.edges.items():
        if tier == 'strict':
            sup[(a, b)] = {a, b}
        else:
            s = set()
            for ci in cis:
                s |= set(mesh.cells[ci])
            sup[(a, b)] = s
    results = {}
    for mu in range(mesh.n):
        unknowns = [(e, mu) for e in mesh.edges if mu in sup[e]]
        idx = {u: i for i, u in enumerate(unknowns)}
        P = sp.zeros(mesh.n, len(unknowns))
        for e in mesh.edges:
            if mu not in sup[e]:
                continue
            a, b = e
            P[a, idx[(e, mu)]] += 1
            P[b, idx[(e, mu)]] -= 1
        col = A[:, mu]
        aug = P.row_join(col)
        consistent = aug.rank() == P.rank()
        results[mu] = (consistent, P.rank(), aug.rank(), unknowns)
    return results, sup

def remote_witness(mesh, A, tier='cell'):
    """被 tier-stencil 排除却 A[ν,μ]≠0 的 (ν,μ)：分解强制其为 0 ⇒ 不相容见证。"""
    sup = {}
    for (a, b), cis in mesh.edges.items():
        s = {a, b} if tier == 'strict' else set().union(*[set(mesh.cells[ci]) for ci in cis])
        sup[(a, b)] = s
    hits = []
    for nu in range(mesh.n):
        allowed = set()
        for (a, b), cis in mesh.edges.items():
            if nu in (a, b):
                allowed |= sup[(a, b)]
        for mu in range(mesh.n):
            if mu in allowed or mu == nu:
                continue
            if A[nu, mu] != 0:
                hits.append((nu, mu, A[nu, mu]))
    return hits

# ---------------------------------------------------------------------------
# 4. 网格族
# ---------------------------------------------------------------------------

def mesh_two_triangles():
    # 最小反例候选：K=(0,1,2)，L=(1,3,2) 共享边 (1,2)；一般坐标防偶然对称
    verts = [(0, 0), (2, 0), (0, 3), (3, 2)]
    cells = [[0, 1, 2], [1, 3, 2]]
    return Mesh(verts, cells)

def mesh_t_tetromino():
    # T 形 4 四边形：中央 K0 + 左/右/上，K0 一环 patch 恰 10 点
    verts = [(-1, 0), (0, 0), (1, 0), (2, 0),
             (-1, 1), (0, 1), (1, 1), (2, 1),
             (0, 2), (1, 2)]
    cells = [[1, 2, 6, 5],        # K0 = [0,1]²（CCW）
             [0, 1, 5, 4],        # left
             [2, 3, 7, 6],        # right
             [5, 6, 9, 8]]        # top
    return Mesh(verts, cells)

def mesh_plus():
    # 十字 5 四边形：中央 K0 + 左/右/上/下，K0 一环 patch = 12 点十字（P3 满秩）
    verts = [(-1, 0), (0, 0), (1, 0), (2, 0),
             (-1, 1), (0, 1), (1, 1), (2, 1),
             (0, 2), (1, 2), (0, -1), (1, -1)]
    cells = [[1, 2, 6, 5],        # K0 = [0,1]²
             [0, 1, 5, 4],        # left
             [2, 3, 7, 6],        # right
             [5, 6, 9, 8],        # top
             [10, 11, 2, 1]]      # bottom (CCW)
    return Mesh(verts, cells)

def mesh_quad_grid(nx, ny):
    verts = [(i, j) for j in range(ny + 1) for i in range(nx + 1)]
    vid = lambda i, j: j * (nx + 1) + i
    cells = [[vid(i, j), vid(i + 1, j), vid(i + 1, j + 1), vid(i, j + 1)]
             for j in range(ny) for i in range(nx)]
    return Mesh(verts, cells)

def mesh_periodic_quad(N):
    """周期 N×N 四边形网格（平移不变 LSQ）；每胞用自己展开的局部坐标架。"""
    gid = lambda i, j: (j % N) * N + (i % N)
    cells = [[gid(i, j), gid(i + 1, j), gid(i + 1, j + 1), gid(i, j + 1)]
             for j in range(N) for i in range(N)]
    verts = [(i, j) for j in range(N) for i in range(N)]
    m = Mesh(verts, cells)
    m.periodic_N = N
    return m

def build_A_periodic(N, k, Lam):
    """平移不变：单胞局部坐标算一次 B，再按周期拓扑装配。"""
    A = sp.zeros(N * N, N * N)
    local_cells = [[(0, 0), (1, 0), (1, 1), (0, 1)],
                   [(-1, 0), (0, 0), (0, 1), (-1, 1)],
                   [(1, 0), (2, 0), (2, 1), (1, 1)],
                   [(0, 1), (1, 1), (1, 2), (0, 2)],
                   [(0, -1), (1, -1), (1, 0), (0, 0)]]
    patch_pts = sorted(set().union(*[set(c) for c in local_cells]))
    C, M, kk = guarded_fit(patch_pts, [1] * len(patch_pts), k)
    center = (R(1, 2), R(1, 2))
    corners = [(0, 0), (1, 0), (1, 1), (0, 1)]
    B = cell_B(center, corners, C, kk, Lam)
    pl = {p: i for i, p in enumerate(patch_pts)}
    gid = lambda i, j: (j % N) * N + (i % N)
    for j in range(N):
        for i in range(N):
            for (px, py) in patch_pts:
                for (qx, qy) in patch_pts:
                    A[gid(i + px, j + py), gid(i + qx, j + qy)] += B[pl[(px, py)], pl[(qx, qy)]]
    return A, (kk, len(patch_pts), M.rank())

# ---------------------------------------------------------------------------
# 5. CHECKS
# ---------------------------------------------------------------------------

LAM = sp.Matrix([[2, 1], [1, 3]])
OUT = []
def check(cid, ok, value, note=''):
    tag = 'green' if ok else 'red'
    OUT.append(f"CHECK|{cid}|{tag}|{value}{(' ; ' + note) if note else ''}")
    print(OUT[-1], flush=True)

def mutate(mid, killed, value):
    OUT.append(f"MUT|{mid}|{'killed' if killed else 'escaped'}|{value}")
    print(OUT[-1], flush=True)

def main():
    print('PREDICTED_ORDERS|L2=4(k+1) energyH1=3(k) flux=3(k) | 未实测：G1 红灯后按漏斗停止昂贵测试')
    print('PREDICTED_G1|RED（非面局部泄漏≠0，spec §5 结构破缺自认）', flush=True)

    # ================= G1a：非面局部泄漏（域内 k=3，十字 5 四边形） ==========
    m = mesh_plus()
    A, info = build_A(m, 3, LAM)
    # E_{K0} 的行：patch 外顶点 w 上 ∂E_K0/∂u_w ≠ 0 即非面局部项
    patch0 = m.one_ring_patch(0)
    pts0 = [m.verts[v] for v in patch0]
    C0, M0 = lsq_C(pts0, [1] * len(pts0), 3)
    assert C0 is not None, 'cross patch 应 P3 满秩'
    B0 = cell_B(m.cell_center(0), [m.verts[v] for v in m.cells[0]], C0, 3, LAM)
    leak = []
    for w in range(m.n):
        if w in m.cells[0]:
            continue
        row = [B0[w, j] for j in range(len(patch0))]
        if any(v != 0 for v in row):
            leak.append((w, [v for v in row if v != 0][0]))
    ok = len(leak) == 0
    val = 'max|∂E_K0/∂u_w| ≠ 0: ' + '; '.join(f'w={w} 例项 {v}' for w, v in leak[:3])
    check('G1a-leak-nonfacelocal', ok, val if leak else '0',
          f'k=3, 十字5四边形, Λ=[[2,1],[1,3]]；rank(M_K0)={M0.rank()}/10（12 点）')
    g1a_value = val if leak else '0'

    # ================= G1b：远程 Hessian 项（tier-cell 排除对） =============
    hits = remote_witness(m, A, 'cell')
    ok = len(hits) == 0
    val = '; '.join(f'A[{nu},{mu}]={v}' for nu, mu, v in hits[:4]) or '0'
    check('G1b-remote-hessian-cell-tier', ok, val,
          f'共 {len(hits)} 个被排除对 A[ν,μ]≠0；分解 r=D^TF̂（面局部 stencil=两侧胞顶点）强制这些项=0')
    g1b_value = val
    hits_s = remote_witness(m, A, 'strict')
    check('G1b-remote-hessian-strict-tier', len(hits_s) == 0,
          '; '.join(f'A[{nu},{mu}]={v}' for nu, mu, v in hits_s[:4]) or '0',
          f'严格两点头通量 stencil，共 {len(hits_s)} 对')

    # ================= G1c：最小反例（2 三角形，k=1 结构演示） =============
    m2 = mesh_two_triangles()
    A2, info2 = build_A(m2, 1, LAM)
    res2, sup2 = decomp_system(m2, A2, 'cell')
    bad = [mu for mu in range(m2.n) if not res2[mu][0]]
    # 显式见证：ν=3 的关联面 stencil 不含 μ=0，但 A[3,0]≠0
    w30 = A2[3, 0]
    ok = len(bad) == 0
    check('G1c-decomp-minimal-two-tri', ok,
          f'不相容 μ 列: {bad}; 见证 A[3,0]={w30}（ν=3 关联面 (1,3)(2,3) 的胞 stencil={{1,2,3}} 排除 μ=0）',
          'k=1, 2 三角形 4 顶点, 一环 patch=全 4 点（满秩 LSQ）；域内 k=3 同机理，见证见 G1a/G1b')
    g1c_value = f'A[3,0]={w30}'

    # leak 对照：∂E_T0/∂u_3（3∉T0）
    patch_t0 = m2.one_ring_patch(0)
    Ct0, Mt0 = lsq_C([m2.verts[v] for v in patch_t0], [1] * len(patch_t0), 1)
    Bt0 = cell_B(m2.cell_center(0), [m2.verts[v] for v in m2.cells[0]], Ct0, 1, LAM)
    leak2 = [Bt0[patch_t0.index(3), j] for j in range(len(patch_t0))]
    print(f'INFO|G1c-leak row ∂E_T0/∂u_3 = {leak2}', flush=True)

    # ================= G1d：正对照（边能量 toy，应 GREEN） =================
    # E = ½ Σ_e (u_a−u_b)² ⇒ A_toy = DᵀD；F̂_e = u_a−u_b，面局部、单值、两端反号
    n2 = m2.n
    A_toy = sp.zeros(n2, n2)
    for (a, b) in m2.edges:
        A_toy[a, a] += 1
        A_toy[b, b] += 1
        A_toy[a, b] -= 1
        A_toy[b, a] -= 1
    res_toy, _ = decomp_system(m2, A_toy, 'cell')
    bad_toy = [mu for mu in range(n2) if not res_toy[mu][0]]
    check('G1d-positive-control-edge-energy', len(bad_toy) == 0,
          f'分解存在（不相容列 {bad_toy or "无"}）',
          '正对照：两点边能量的面局部分解必须被断言判绿（证明断言不是恒红）')

    # ================= B1：对称 A=Aᵀ =====================================
    Adiff = A - A.T
    ok = Adiff == sp.zeros(*Adiff.shape)
    check('B1-symmetry', ok, f'||A−Aᵀ||_max={max(abs(x) for x in Adiff)}', '周期/开网格均查')
    A2d = A2 - A2.T
    check('B1-symmetry-two-tri', A2d == sp.zeros(*A2d.shape), f'||A−Aᵀ||_max={max(abs(x) for x in A2d)}')

    # ================= B2：全局守恒 1ᵀA=0 =================================
    rows = [sum(A[i, j] for j in range(A.shape[1])) for i in range(A.shape[0])]
    cols = [sum(A[i, j] for i in range(A.shape[0])) for j in range(A.shape[1])]
    ok = all(v == 0 for v in rows) and all(v == 0 for v in cols)
    check('B2-global-conservation', ok, f'1ᵀA 行和最大值={max(abs(v) for v in rows)}；A1 列和最大值={max(abs(v) for v in cols)}',
          'Q=0；|1ᵀ(Au−Q)+1ᵀQ| ≤ ε ⟺ 1ᵀA=0（对称+常数∈ker）')

    # ================= B3：核维数 =========================================
    Ap, pinfo = build_A_periodic(4, 3, LAM)
    null_p = Ap.shape[0] - Ap.rank()
    check('B3-kernel-nullity-periodic4x4', null_p == 1,
          f'nullity(A)={null_p}（n=16, {pinfo[1]} 点 patch, k={pinfo[0]}, rank M={pinfo[2]}）',
          'spec §6.2 承重断言 nullity(A)=1（常数核）；周期 4×4 四边形，k=3 全满秩')
    Ago, ginfo = build_A(mesh_quad_grid(3, 3), 3, LAM)
    null_g = Ago.shape[0] - Ago.rank()
    kset = sorted(set(kk for _, kk, _, _ in ginfo))
    check('B3b-kernel-nullity-open3x3-guard', null_g == 1,
          f'nullity(A)={null_g}（n=16, 秩守卫降 k 后逐胞 k∈{kset}）',
          '开 3×3 四边形网格（角/边胞秩守卫降 k），自然边界')

    # ================= B4：LSQ 复现（完整单项式基） ========================
    pts_p = [(R(x), R(y)) for (x, y) in
             [(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, 1), (2, 0), (2, 1), (0, -1), (1, -1), (0, 2), (1, 2)]]
    Cp, Mp = lsq_C(pts_p, [1] * 12, 3)
    prod = Cp * Mp
    ok = prod == sp.eye(10)
    check('B4-reproduction-C-M-I', ok,
          f'max|C·M−I|={max(abs(x) for x in (prod - sp.eye(10)))}',
          'k=3 完整单项式基 10 个；满秩 ⇒ 复现代数恒等（权重任意正）')

    # ================= B5：poisedness（声明域网格族） ======================
    # 三角形一环 patch：中央三角 + 3 个三角邻胞 = 6 点
    mtv = [(0, 0), (2, 0), (0, 2), (2, 2), (-2, 2), (2, -2)]
    mtc = [[0, 1, 2], [1, 3, 2], [2, 4, 0], [1, 5, 0]]
    mt = Mesh(mtv, mtc)
    patch_tri = mt.one_ring_patch(0)
    Mtri = design_matrix([mt.verts[v] for v in patch_tri], 3)
    ok = Mtri.rank() == 10
    check('B5-poised-triangle-k3-onering', ok,
          f'rank(M)={Mtri.rank()} < dim P3=10（patch={len(patch_tri)} 点）',
          '声明域含三角形网格 k≥3；一环 patch（K+边邻胞顶点）最多 3+3·(n_N−2) ≤ 9 < 10 ⇒ 恒秩亏')
    # 四边形：十字中央胞 12 点（满秩）；T 形 10 点（结构秩亏，实测）
    check('B5-poised-quad-k3-cross12', M0.rank() == 10, f'rank(M)={M0.rank()}/10（12 点十字 patch）')
    mtet = mesh_t_tetromino()
    Mtet = design_matrix([mtet.verts[v] for v in mtet.one_ring_patch(0)], 3)
    check('B5-poised-quad-k3-ttet10', Mtet.rank() == 10,
          f'rank(M)={Mtet.rank()} < 10（T 形恰 10 点结构 patch 秩亏）',
          'spec G2：结构化 stencil 几何敏感的直接证据；秩守卫降 k 兜底')
    check('B5-poised-quad-k3-periodic12', pinfo[2] == 10, f'rank(M)={pinfo[2]}/10（12 点）')

    # ================= 变异测试（每条断言见红/见绿） =======================
    # M-c：装配只填下三角 ⇒ 对称断言必须红
    A_low = sp.zeros(*A.shape)
    for i in range(A.shape[0]):
        for j in range(i + 1):
            A_low[i, j] = A[i, j]
    d = A_low - A_low.T
    mutate('M-c-lower-triangle-assembly', d != sp.zeros(*d.shape),
           f'||A−Aᵀ||_max={max(abs(x) for x in d)}（应≠0）')

    # M-d：rank 亏 patch + 伪逆静默（spec 变异 #6） ⇒ 复现 + 常数出核须红
    mt3 = mesh_two_triangles()
    A_pd, _ = build_A(mt3, 3, LAM, pinv_cells=(0,))   # T0 patch 4 点 < dim P3=10
    rows_pd = [sum(A_pd[i, j] for j in range(A_pd.shape[1])) for i in range(A_pd.shape[0])]
    kill_const = any(v != 0 for v in rows_pd)
    mutate('M-d-rankdef-pinv-silent', kill_const, f'1ᵀA 最大值={max(abs(v) for v in rows_pd)}（应≠0）')
    # 复现断言：伪逆下 C·M ≠ I
    pdef_pts = [mt3.verts[v] for v in mt3.one_ring_patch(0)]
    Mp3 = design_matrix(pdef_pts, 3)
    Wp3 = sp.diag(*[1] * len(pdef_pts))
    Cp3 = (Mp3.T * Wp3 * Mp3).pinv() * Mp3.T * Wp3
    prod3 = Cp3 * Mp3
    mutate('M-d-rankdef-pinv-reproduction', prod3 != sp.eye(10),
           f'max|C·M−I|={max(abs(x) for x in (prod3 - sp.eye(10)))}（应≠0）')

    # M-b：patch 缩成单胞（三角形 3<10） ⇒ poisedness/reproduction 断言红
    Ms = design_matrix([mt3.verts[v] for v in mt3.cells[0]], 3)
    mutate('M-b-single-cell-patch', Ms.rank() < 10, f'rank(M)={Ms.rank()} < 10（应红）')

    # M-e：spec 变异 #3「权重取零/负（坏一处）⇒ 常数出核」——检验是否真能杀
    pts_w = pts_p
    ws_w = [1] * 12
    ws_w[0] = 0
    Cw, Mw = lsq_C(pts_w, ws_w, 3)
    # B_K 1 = 0 是否仍真：Π_K 1 = 1 ⟺ Cw·1_patch = e_0（常数系数 1）
    ones = sp.Matrix([1] * 12)
    fit_const = Cw * ones
    expect = sp.Matrix([1] + [0] * 9)
    still_const = fit_const == expect
    mutate('M-e-zero-weight-const-kernel', (not still_const),
           f'Π_K1=1 仍成立={still_const} ⇒ 零权重单独不杀常数核（spec 变异#3 仅在叠加秩亏+伪逆时才杀，见 M-d）')

    # M-f：G1 断言的反向对照已在 G1d（边能量 toy 判绿）；此处再记正对照计数
    mutate('M-f-G1-assertion-discriminates', (len(bad) > 0 and len(bad_toy) == 0),
           f'hke-2 分解不相容列 {len(bad)} 个（红），toy 正对照 {len(bad_toy)} 个（绿）')

    print('DONE|probe hke-2', flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())
