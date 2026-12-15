#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/r3t-1/probe.py — NUM verifier for candidate `r3t-1`
（Cartesian 全张量 Λ 的 Q_k 张量能量·边界重设计正统版：E:=½z^TWz，求积 deg≥2k 族规则，
 边界数据三分离 + B2 边界能量项 / B1 非对称边界定标双路线）

契约口径（全程一致，勿用旧口径）：z=G_h u（有向面变量）；φ=∂E/∂z（面共轭）；r=∇_uE=G_h^Tφ；
P1: r=D_h^T F̂，F̂:=−φ（面局部单值、两端反号、边界面单侧项）。

【预测阶（预注册于 PREDICTED_ORDERS.md，跑之前写下，禁止事后改）】
  周期制造解 u=sin(2πx)cos(2πy)：L2=2.0，能量H1=2.0，通量(逐面RMS)=2.0
  Dirichlet 闭合格式（B1 边界通量行）u=sin(πx)sin(πy)：L2=2.0，能量H1=2.0，通量=2.0
  Dirichlet 梯度格式（诊断，D2 边界行）：L2=1.0±0.4，能量H1=1.0±0.4

用法:  python3 probe/energy/r3t-1/probe.py
输出:  probe/energy/r3t-1/{results.csv, findings.md, verdict-num.json, probe.log}

纪律：漏斗顺序（G1 死了停贵的）；每条红灯断言先在改坏变体上见红；红绿都记录；只写本地文件。
"""
import csv
import hashlib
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
sys.path.insert(0, OUT)
from probe_core import (offsets, avg_monomial_cell, int_monomial, inv_avg_map,
                        gauss_nodes_weights, gauss_moment, cell_form, local_faces,
                        local_T, local_form, Grid, build_slots, assemble_win,
                        window_cells, cell_avg_monomial, ghost_cell_avg, face_avg_g,
                        poly_grad, exact_face_flux, exact_cell_load,
                        exact_energy_bilinear, win_avgs,
                        f_inv_avg_map, f_int_mom, f_gauss_moment, f_cell_form,
                        f_local_form, f_assemble_win, f_window_matrix)

CSV_PATH = os.path.join(OUT, "results.csv")
FIND_PATH = os.path.join(OUT, "findings.md")
JSON_PATH = os.path.join(OUT, "verdict-num.json")
LOG_PATH = os.path.join(OUT, "probe.log")

LOG = open(LOG_PATH, "a")   # 续写：保留 round-3 中断轮的 PART 1-2c 证据


def log(msg):
    print(msg)
    LOG.write(str(msg) + "\n")
    LOG.flush()


RESULTS = []


def rec(check, scope, redLight, threshold, value, result):
    RESULTS.append(dict(check=check, scope=scope, redLight=redLight,
                        threshold=threshold, value=str(value), result=result))
    log(f"[{result.upper():5s}] {check}: value={value}  (red if {threshold})")


Q2_MONOS = [(a, b) for a in range(3) for b in range(3)]
Q3_MONOS = [(a, b) for a in range(4) for b in range(4)]

# ---- P0 规格锁（spec-v2.md，spec_id=r3t-1b-v2）----
SPEC_PATH = os.path.normpath(os.path.join(OUT, "..", "..", "..", "research", "energy",
                                          "candidates", "r3t-1", "spec-v2.md"))
SPEC_ID = "r3t-1b-v2"
SPEC_VERSION = 2


def spec_body_hash(raw):
    """specHash 口径：SHA-256 对正文（除 'specHash:' 行外全文）计算。
    复核命令：grep -v '^specHash:' spec-v2.md | shasum -a 256"""
    body = "".join(l for l in raw.splitlines(keepends=True) if not l.startswith("specHash:"))
    return hashlib.sha256(body.encode("utf-8")).hexdigest()


def spec_lock_check():
    log("\n===== PART 0: P0 规格锁（spec-v2 SHA-256 自检；M0 变异先行）=====")
    raw = open(SPEC_PATH, encoding="utf-8").read()
    stored = None
    for l in raw.splitlines():
        if l.startswith("specHash:"):
            stored = l.split()[1]
            break
    got = spec_body_hash(raw)
    # M0 变异先行：正文任一字节改动必须使自检翻红（先见红，后信任）
    mut = spec_body_hash(raw + "\n# mutation\n")
    rec("M0-specHash-mutation", "spec-v2.md 正文 +1 行变异（P0 锁自检）",
        "变异后哈希仍与锁一致（自检不红=断言空洞）",
        "必须红：mutated != stored",
        f"mutated={mut[:16]}…, stored={(stored or 'MISSING')[:16]}…",
        "green" if (stored is not None and mut != stored) else "red")
    rec("spec-lock-hash", f"{SPEC_ID} v{SPEC_VERSION}（research/energy/candidates/r3t-1/spec-v2.md）",
        "spec-v2 正文哈希与 specHash 行不一致（规格被改/未锁）",
        "recomputed == stored", f"stored={stored}, recomputed={got}",
        "green" if (stored == got) else "red")
    return got


# ==========================================================================
# PART 1 — F9 锚对账（1D/2D 闭式）+ ½ 口径链（M7）
# ==========================================================================
def part1_anchors():
    log("\n===== PART 1: F9 锚对账 + ½ 口径链（ℚ 精确）=====")
    h = sym.Integer(1)
    Xinv = inv_avg_map(2, h)
    spec_map = sym.Matrix([[-sym.Rational(1, 24), sym.Rational(13, 12), -sym.Rational(1, 24)],
                           [-sym.Rational(1, 2), 0, sym.Rational(1, 2)],
                           [sym.Rational(1, 2), -1, sym.Rational(1, 2)]])
    ok_map = sym.simplify(Xinv - spec_map) == sym.zeros(3, 3)
    rec("F9-1D-recon-map", "k=2, h=1（ℚ）",
        "probe.py part1: Xinv != spec 反平均公式矩阵",
        "diff == 0", f"maxdiff={max(abs(Xinv[i, j]-spec_map[i, j]) for i in range(3) for j in range(3))}",
        "green" if ok_map else "red")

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
    rec("F9-1D-form-1/4-1/12", "k=2, h=1（ℚ）",
        "probe.py part1: 1D 逐胞面形 != [[1/3,1/6],[1/6,1/3]]（⟺ 1/4、1/12）",
        "Q1 == target", f"Q1={Q1.tolist()}",
        "green" if ok_q1 else "red")

    N = 5
    W1 = sym.zeros(N, N)
    for i in range(N):
        idx = [(i - 1) % N, i]
        for p_ in range(2):
            for q_ in range(2):
                W1[idx[p_], idx[q_]] += Q1[p_, q_]
    W1t = sym.zeros(N, N)
    for i in range(N):
        W1t[i, i] = sym.Rational(4, 6)
        W1t[i, (i + 1) % N] += sym.Rational(1, 6)
        W1t[(i + 1) % N, i] += sym.Rational(1, 6)
    ok_w1 = sym.simplify(W1 - W1t) == sym.zeros(N, N)
    rec("F9-1D-W1D-tridiag", "1D 周期 N=5（ℚ）",
        "probe.py part1: 组装 W != (1/(6h))tridiag(1,4,1)",
        "maxdiff == 0", f"maxdiff={max(abs(W1[i,j]-W1t[i,j]) for i in range(N) for j in range(N))}",
        "green" if ok_w1 else "red")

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
    rec("F9-Mhat-window-mass", "k=2, h=1（ℚ）",
        "probe.py part1: 窗口 L² 质量阵 != (h/120)[[148,−41,13],[−41,202,−41],[13,−41,148]]",
        "Mwin == target", f"maxdiff={max(abs(Mwin[i,j]-Mtarget[i,j]) for i in range(3) for j in range(3))}",
        "green" if ok_m else "red")

    # ½ 口径链（F9 半链）+ M7 变异：E:=½z^TWz ⇒ φ=Wz ⇒ F̂=−p'；E 全量 ⇒ F̂=−2p'（差 2）
    ok_flux1d = True
    vals = []
    for i in range(-2, 3):
        xf = sym.Integer(i) * h + h / 2
        z = lambda ff: 2 * h * ff
        What = (z(xf - h) + 4 * z(xf) + z(xf + h)) / (6 * h)      # φ = Wz = p'
        Fhat = -What                                               # ½ 口径：F̂ = −φ
        exact = -(2 * xf)                                          # −p'(x_f)
        if sym.simplify(Fhat - exact) != 0:
            ok_flux1d = False
        vals.append((str(xf), str(sym.simplify(Fhat))))
    rec("F9-half-chain-Fhat=-p'", "1D 内部面 5 个（ℚ），½ 口径",
        "probe.py part1: F̂ != −p'（任一面）",
        "all faces exact 0", f"faces={vals}",
        "green" if ok_flux1d else "red")

    # M7 变异：E 全量（无 ½）⇒ φ=2Wz ⇒ F̂=−2p'；断言 F̂=−p' 必红（比值 2）
    F_full = -2 * What
    ratio = sym.simplify(F_full / exact)
    rec("M7-full-E-factor2", "1D p=x² 记账链（M7 变异）",
        "M7（E 全量）后 F̂=−p' 断言不红（变异无效）",
        "必须红：ratio=2", f"−∂(z^TWz)/∂z / (−p') = {ratio}",
        "green" if ratio == 2 else "red")


# ==========================================================================
# PART 2 — G1：P1 面局部分解（ℚ 符号）：周期 + Dirichlet（数据三分离）+ M4
# ==========================================================================
def part2_G1():
    log("\n===== PART 2: G1 P1 面局部分解（ℚ 符号，周期 3×3）=====")
    h = sym.Integer(1)
    Lam = (sym.Integer(2), sym.Integer(1), sym.Integer(3))
    grid = Grid(3, 3, h, h, periodic=True)
    W, Gt, slots, Q, faces, B, T = assemble_win(grid, 2, h, h, Lam)
    keys = list(slots.keys())
    u = sym.Matrix([sym.Symbol(f"u{n}") for n in range(grid.nc)])
    z = Gt * u
    phi = W * z
    Fhat = -phi
    E = sym.expand((z.T * W * z)[0, 0]) / 2
    r_direct = sym.Matrix([sym.diff(E, u[n]) for n in range(grid.nc)])
    r_dec = sym.simplify(Gt.T * phi)
    d1 = [sym.simplify(x) for x in (r_direct - r_dec)]
    nz1 = [x for x in d1 if x != 0]
    rec("G1-P1-face-decomposition", "周期 3×3，Λ=(2,1,3)（ℚ 符号）",
        "probe.py part2: r=∇_uE ≠ D_h^T F̂（非面局部项≠0）",
        "maxdiff == 0", "maxdiff=0" if not nz1 else f"nonzero={nz1[:3]}",
        "green" if not nz1 else "red")

    # 面局部单值 + 逐胞 r_K = Σ_σ ε_{Kσ}F̂_σ（ε = Gt 行符号）
    per_cell_ok = True
    for ck in grid.cells:
        k_ = grid.cell_id[ck]
        s = sym.Integer(0)
        for n_, key in enumerate(keys):
            s += Gt[n_, k_] * Fhat[n_]
        if sym.simplify(r_dec[k_] + s) != 0:
            per_cell_ok = False
    rec("G1-face-local-single-valued", "周期 3×3（ℚ）",
        "probe.py part2: r_K ≠ Σ_σ ε_{Kσ}F̂_σ（每面一个共享值，两端反号）",
        "all cells exact 0", f"per_cell_identity={per_cell_ok}",
        "green" if per_cell_ok else "red")

    ssum = sym.simplify(sum(r_dec))
    rec("G1-sum-residual-zero", "周期 3×3（ℚ）",
        "probe.py part2: Σ_K r_K != 0",
        "== 0", f"sum={ssum}",
        "green" if ssum == 0 else "red")

    # 槽行结构：内部槽恰 {+1(right), −1(left)}；反号由 Gt 行给出
    rows_ok = True
    for n_, key in enumerate(keys):
        left, right = slots[key]
        row = [Gt[n_, c] for c in range(grid.nc)]
        want = {grid.cell_id[right]: 1, grid.cell_id[left]: -1}
        for c in range(grid.nc):
            if row[c] != want.get(c, 0):
                rows_ok = False
    rec("G1-slot-incidence", "周期 3×3（ℚ）",
        "probe.py part2: 槽 incidence 行非恰 {+1 右胞, −1 左胞}（单值/反号结构）",
        "all slots exact", f"rows_ok={rows_ok}",
        "green" if rows_ok else "red")

    # M4 变异：胞侧分算 F̂_Kσ := −∂q_K/∂z_σ（侧全量）⇒ F̂_Kσ + F̂_Lσ = −2φ_σ ≠ 0（反号破）
    O = offsets(2)
    nonzero = 0
    first = None
    for n_, key in enumerate(keys):
        left, right = slots[key]
        # 侧贡献：q_K = w_K^T B w_K，∂q_K/∂z_σ = ∂q/∂u_R − ∂q/∂u_L
        side_sum = sym.Integer(0)
        for K in (left, right):
            ci, cj = K
            w = sym.zeros(9, 1)
            for ii, di in enumerate(O):
                for jj, dj in enumerate(O):
                    w[ii * 3 + jj, 0] = u[grid.cell_id[((ci + di) % 3, (cj + dj) % 3)]]
            qK = sym.expand((w.T * B * w)[0, 0])
            dd = sym.diff(qK, u[grid.cell_id[right]]) - sym.diff(qK, u[grid.cell_id[left]])
            side_sum += dd
        ss = sym.simplify(side_sum)
        if ss != 0:
            nonzero += 1
            if first is None:
                first = str(ss)[:80]
    rec("M4-cell-side-split", "周期 3×3（ℚ），M4 变异",
        "变异 M4（胞侧分算）下 |F̂_Kσ + F̂_Lσ| = 0（反号断言不红=变异无效）",
        "必须红：nonzero faces > 0", f"nonzero_side_sums={nonzero}, 例: {first}",
        "green" if nonzero > 0 else "red")
    return grid, W, Gt, slots, keys, u, B, Q, faces, T


def part2b_boundary_G1():
    log("\n===== PART 2b: G1 Dirichlet（数据三分离，ℚ 符号，3×3）=====")
    h = sym.Integer(1)
    Lam = (sym.Integer(2), sym.Integer(1), sym.Integer(3))
    grid = Grid(3, 3, h, h, periodic=False)
    W, Gt, slots, Q, faces, B, T = assemble_win(grid, 2, h, h, Lam)
    keys = list(slots.keys())
    u = sym.Matrix([sym.Symbol(f"u{n}") for n in range(grid.nc)])
    # ghost 数据符号（D1/D3 修复：ghost=胞平均符号；角 ghost=显式符号，不从 ĝ 导出）
    gsym = {}

    def gval(i, j):
        if grid.inside(i, j):
            return u[grid.cell_id[(i, j)]]
        if (i, j) not in gsym:
            gsym[(i, j)] = sym.Symbol(f"g{i}_{j}")
        return gsym[(i, j)]

    z = sym.zeros(len(keys), 1)
    for n_, key in enumerate(keys):
        left, right = slots[key]
        z[n_, 0] = gval(*right) - gval(*left)
    phi = W * z
    E = sym.expand((z.T * W * z)[0, 0]) / 2
    # 直接窗微分（独立装配）：E = ½ Σ_K w_K^T B w_K
    E2 = sym.Integer(0)
    for (ci, cj) in grid.cells:
        w = sym.zeros(9, 1)
        for ii, di in enumerate(O_ALL(2)):
            for jj, dj in enumerate(O_ALL(2)):
                w[ii * 3 + jj, 0] = gval(ci + di, cj + dj)
        E2 += (w.T * B * w)[0, 0] / 2
    dE = [sym.simplify(sym.diff(E, u[n]) - sym.diff(E2, u[n])) for n in range(grid.nc)]
    nz = [x for x in dE if x != 0]
    rec("G1-sep-data-assembly", "Dirichlet 3×3（ℚ 符号，ghost/角 ghost 独立符号）",
        "probe.py part2b: ½z^TWz（槽装配含角槽）与 ½Σ w^TBw（直接窗微分）不一致",
        "maxdiff == 0", "maxdiff=0" if not nz else f"nonzero={nz[:3]}",
        "green" if not nz else "red")

    r_dec = sym.simplify(Gt.T * phi)
    r_direct = sym.Matrix([sym.diff(E2, u[n]) for n in range(grid.nc)])
    d2 = [sym.simplify(x) - y for x, y in zip(r_dec, r_direct)]
    d2 = [sym.simplify(x) for x in d2]
    nz2 = [x for x in d2 if x != 0]
    rec("G1-P1-dirichlet-sep", "Dirichlet 3×3（ℚ 符号）",
        "probe.py part2b: r=∇_uE ≠ G^Tφ=D^TF̂（含边界面单侧项、角槽数据项）",
        "maxdiff == 0", "maxdiff=0" if not nz2 else f"nonzero={nz2[:3]}",
        "green" if not nz2 else "red")

    ok_one = True
    nb = 0
    for n_, key in enumerate(keys):
        left, right = slots[key]
        inside = [grid.inside(*left), grid.inside(*right)]
        if sum(inside) == 1:      # 边界面槽：单侧（恰一个 ±1）
            nb += 1
            row = [Gt[n_, c] for c in range(grid.nc)]
            if sorted(x for x in row if x != 0) not in ([1], [-1]):
                ok_one = False
        if sum(inside) == 0:      # 角槽（数据-数据）：Gt 行全零
            row = [Gt[n_, c] for c in range(grid.nc)]
            if any(x != 0 for x in row):
                ok_one = False
    rec("G1-boundary-one-sided-G", "Dirichlet 3×3（ℚ）",
        "probe.py part2b: 边界面槽非单侧 / 角槽 G 行非零",
        "all boundary rows one-sided, corner rows zero", f"one_sided={ok_one}, boundary_slots={nb}",
        "green" if ok_one else "red")


def O_ALL(k):
    return offsets(k)


# ==========================================================================
# PART 2c — B2 可行性（边界能量项 E_∂ 定标：(i) 双线性精确 + (ii) 边界共轭=精确通量）
# ==========================================================================
def part2c_B2():
    log("\n===== PART 2c: B2 可行性（ℚ 线性组：满秩 or Farkas，必须落盘）=====")

    def solve_lin(A_rows, b_vals, names):
        """ℚ 线性组（DomainMatrix 精确秩，ℚ 语义与 sympy Matrix.rank 一致；
        1D 已录 rank(A)=3/rank([A|b])=4 与 5/5 为对账回归）：
        返回 (rank_A, rank_Ab, nullity, sols, farkas)"""
        from sympy.polys.matrices import DomainMatrix
        A = sym.Matrix(A_rows)
        b = sym.Matrix(b_vals)
        ra = DomainMatrix.from_Matrix(A).rank()
        rab = DomainMatrix.from_Matrix(A.row_join(b)).rank()
        nullity = A.cols - ra
        farkas = None
        if rab > ra:
            # Farkas 证书：y^T A = 0, y^T b ≠ 0（左零空间，ℚ 精确；
            # DomainMatrix.nullspace() 的基向量是行）
            Y = DomainMatrix.from_Matrix(A.T).nullspace().to_Matrix()
            for j in range(Y.shape[0]):
                yv = Y[j, :].T
                if (yv.T * b)[0] != 0:
                    farkas = f"y^Tb={(yv.T * b)[0]}"
                    break
            sols = None
        else:
            sols = A.gauss_jordan_solve(b)[0] if 0 < A.cols <= 24 else None
        return ra, rab, nullity, sols, farkas

    # ---------- 1D 最小 patch（三窗：胞 0,1,2 + ghost −1,3；左边界面 x=−1/2）----------
    h = sym.Integer(1)
    k = 2
    B1d = sym.zeros(3, 3)
    Xinv = inv_avg_map(k, h)
    for i in range(3):
        for ip in range(3):
            s = sym.Integer(0)
            for m in range(3):
                for mp in range(3):
                    if m >= 1 and mp >= 1:
                        s += m * mp * Xinv[m, i] * Xinv[mp, ip] * int_monomial(m + mp - 2, h)
            B1d[i, ip] = sym.simplify(s)
    # 窗能量：窗 i（胞 i−1,i,i+1），E = ½Σ_{i=0..2} w^T B1d w（1D λ=1）
    # 槽：z_b（面 −1/2）、z_1（1/2）、z_2（3/2）、z_3（5/2）；z̃ = 窗跳
    # 多项式数据 p = c0 + c1 x + c2 x²（胞中心 x=i，h=1）
    def poly_data(c0, c1, c2):
        uavg = lambda i: c0 + c1 * i + c2 * (sym.Integer(i) ** 2) + c2 * sym.Rational(1, 6)
        ghat = c0 - c1 * sym.Rational(1, 2) + c2 * sym.Rational(1, 4)     # 面平均 at x=−1/2
        return uavg, ghat

    # 基能量在多项式数据上的窗跳与单侧共轭
    def base_conj(c0, c1, c2):
        uavg, ghat = poly_data(c0, c1, c2)
        vals = {(-1,): uavg(-1), (0,): uavg(0), (1,): uavg(1), (2,): uavg(2), (3,): uavg(3)}
        # 窗值 w_i = (v_{i-1}, v_i, v_{i+1})，i=0,1,2；E = ½Σ w^T B1d w
        # ∂E/∂z̃_b（z̃_b = v_0 − v_{-1}）= 一侧窗贡献；直接对 v 求导再组合
        v = sym.Matrix([vals[(-1,)], vals[(0,)], vals[(1,)], vals[(2,)], vals[(3,)]])
        E = sym.Integer(0)
        for i in (0, 1, 2):
            w = sym.Matrix([v[i], v[i + 1], v[i + 2]])
            E += (w.T * B1d * w)[0, 0] / 2
        # 槽共轭：E 作为 z̃ 的函数（(v0,z̃) 参数化）后对 z̃ 求导
        zvars = sym.symbols('zb z1 z2 z3')
        # 用 v 表达 z̃ 再对 z̃ 求导：数值上直接构造 E 作为 z̃ 的函数
        v0 = sym.Symbol('v0')
        vv = [v0 - zvars[0], v0, v0 + zvars[1], v0 + zvars[1] + zvars[2], v0 + zvars[1] + zvars[2] + zvars[3]]
        Ez = sym.Integer(0)
        for i in (0, 1, 2):
            w = sym.Matrix([vv[i], vv[i + 1], vv[i + 2]])
            Ez += (w.T * B1d * w)[0, 0] / 2
        subs_map = {v0: vals[(0,)], zvars[0]: vals[(0,)] - vals[(-1,)], zvars[1]: vals[(1,)] - vals[(0,)],
                    zvars[2]: vals[(2,)] - vals[(1,)], zvars[3]: vals[(3,)] - vals[(2,)]}
        Ez_sub = Ez.subs(subs_map)
        assert sym.simplify(Ez_sub - E) == 0
        conj = [sym.diff(Ez, zvars[i]).subs(subs_map) for i in range(4)]
        zvals = [vals[(0,)] - vals[(-1,)], vals[(1,)] - vals[(0,)], vals[(2,)] - vals[(1,)], vals[(3,)] - vals[(2,)]]
        # 通量槽 z（owner 口径）：z_b = v0 − ĝ；其余同 z̃
        flux_slots = [vals[(0,)] - ghat, zvals[1], zvals[2], zvals[3]]
        return conj, flux_slots, ghat

    monos1d = [(sym.Integer(1), 0, 0), (sym.Integer(1), 1, 0), (sym.Integer(1), 0, 1)]  # 1, x, x²
    data1d = []
    for c0, c1, c2 in [(m[0], m[1], m[2]) for m in monos1d]:
        conj, flux_slots, ghat = base_conj(c0, c1, c2)
        target = c1 - c2 * sym.Integer(1)        # p'(−1/2) = c1 − c2（φ̃ 精确值，F̂=−φ ⇒ φ 精确=p'）
        data1d.append((conj, flux_slots, target))

    for support_name, S in [("S_min={z_b,z_1}", [0, 1]), ("S_patch=全部4槽", [0, 1, 2, 3])]:
        m = len(S)
        unknowns = []
        for ii in range(m):
            for jj in range(ii, m):
                unknowns.append((ii, jj))
        rows, rhs = [], []
        # (i) 双线性精确：a_∂(p,q) = z(p)^T W_∂ z(q) = 0（基 E 已精确 ⇒ E_∂ 须在 Q2 数据上为零）
        for a_ in range(3):
            for b_ in range(a_, 3):
                _, zs_a, _ = data1d[a_]
                _, zs_b, _ = data1d[b_]
                row = []
                for (ii, jj) in unknowns:
                    val = sym.Integer(0)
                    si, sj = S[ii], S[jj]
                    if ii == jj:
                        val += zs_a[si] * zs_b[sj]
                    else:
                        val += zs_a[si] * zs_b[sj] + zs_a[sj] * zs_b[si]
                    row.append(sym.simplify(val))
                if any(x != 0 for x in row):
                    rows.append(row)
                    rhs.append(sym.Integer(0))
        # (ii) 边界共轭 = 精确：[Wz̃(p)]_b + [W_∂z(p)]_b = p'(−1/2)
        for a_ in range(3):
            conj, zs, target = data1d[a_]
            row = []
            for (ii, jj) in unknowns:
                si, sj = S[ii], S[jj]
                val = sym.Integer(0)
                if ii == jj:
                    if si == 0:
                        val += zs[0]
                else:
                    if si == 0:
                        val += zs[sj]
                    if sj == 0:
                        val += zs[si]
                row.append(sym.simplify(val))
            if any(x != 0 for x in row):
                rows.append(row)
                rhs.append(sym.simplify(target - conj[0]))
        ra, rab, nullity, sols, farkas = solve_lin(rows, rhs, unknowns)
        verdict = "Farkas 不可行" if farkas else ("唯一解" if nullity == 0 else f"可行但欠定（{nullity} 维解族）")
        rec(f"B2-feasible-1D-{support_name}", "1D 三窗 patch，k=2，λ=1（ℚ 线性组）",
            "B2 定标组既不满秩也不给 Farkas（可行性悬空）",
            "满秩 or Farkas 落盘",
            f"rank(A)={ra}, rank([A|b])={rab}, unknowns={len(unknowns)}, nullity={nullity}, 判词={verdict}"
            + (f", Farkas: {farkas}" if farkas else ""),
            "green" if (farkas or nullity == 0) else "red")
        if sols is not None and support_name.startswith("S_min"):
            log(f"  [1D S_min 解] {sols}")

    # ---------- 2D 边界条带（3×3 Dirichlet patch，S_min=边界槽∪相邻内部槽）----------
    h = sym.Integer(1)
    Lam = (sym.Integer(2), sym.Integer(1), sym.Integer(3))
    grid = Grid(3, 3, h, h, periodic=False)
    W, Gt, slots, Q, faces, B, T = assemble_win(grid, 2, h, h, Lam)
    keys = list(slots.keys())
    # 槽分类
    b_slots, i_slots = [], []
    for n_, key in enumerate(keys):
        left, right = slots[key]
        ins = grid.inside(*left) + grid.inside(*right)
        if ins == 1:
            b_slots.append(n_)
        elif ins == 2:
            i_slots.append(n_)
    # 相邻：与边界面共享胞的内部槽
    b_cells = set()
    for n_ in b_slots:
        left, right = slots[keys[n_]]
        for c in (left, right):
            if grid.inside(*c):
                b_cells.add(c)
    adj = [n_ for n_ in i_slots
           if any(c in b_cells for c in (slots[keys[n_]][0], slots[keys[n_]][1]))]
    S2 = sorted(b_slots + adj)
    # 多项式数据：槽值 z̃（窗跳）与通量槽 z（owner − ĝ）；单侧共轭 [Wz̃]_σ
    def mono_slots(mono):
        zt = sym.zeros(len(keys), 1)
        zf = sym.zeros(len(keys), 1)
        for n_, key in enumerate(keys):
            left, right = slots[key]
            def gv(cell):
                return ghost_cell_avg(mono, cell[0], cell[1], h, h)
            zt[n_, 0] = sym.expand(gv(right) - gv(left))
        for n_, key in enumerate(keys):
            left, right = slots[key]
            # 通量槽（owner 口径 z_σ = ū_K − ĝ_σ）与窗跳同向时一致；仅边界面用 ĝ
            z = zt[n_, 0]
            if n_ in b_slots:
                # owner = 内侧胞；槽方向 right−left；ĝ 取该面
                kind, i_, j_ = key
                ghat = face_avg_g(mono, kind, i_, j_, h)
                owner = right if grid.inside(*right) else left
                z = ghost_cell_avg(mono, owner[0], owner[1], h, h) - ghat
                if not grid.inside(*right):
                    z = -z      # 槽方向 = right−left；owner 在 left 时取反
            zf[n_, 0] = sym.expand(z)
        conj = W * zt
        return zt, zf, conj

    monos2d = [{m: sym.Integer(1)} for m in Q2_MONOS]
    Mdata = [mono_slots(mono) for mono in monos2d]
    unknowns2 = []
    for ii in range(len(S2)):
        for jj in range(ii, len(S2)):
            unknowns2.append((ii, jj))
    rows2, rhs2 = [], []
    for a_ in range(9):
        for b_ in range(a_, 9):
            zfa = Mdata[a_][1]
            zfb = Mdata[b_][1]
            row = []
            for (ii, jj) in unknowns2:
                si, sj = S2[ii], S2[jj]
                if ii == jj:
                    val = zfa[si] * zfb[sj]
                else:
                    val = zfa[si] * zfb[sj] + zfa[sj] * zfb[si]
                row.append(sym.simplify(val))
            if any(x != 0 for x in row):
                rows2.append(row)
                rhs2.append(sym.Integer(0))
    for n_b in b_slots:
        kind, i_, j_ = keys[n_b]
        for a_ in range(9):
            mono = monos2d[a_]
            zfa = Mdata[a_][1]
            conj = Mdata[a_][2]
            target = -exact_face_flux(mono, Lam, kind, i_, j_, h)   # φ 精确 = −F̂ 精确
            row = []
            for (ii, jj) in unknowns2:
                si, sj = S2[ii], S2[jj]
                val = sym.Integer(0)
                if ii == jj:
                    if si == n_b:
                        val += zfa[sj]
                else:
                    if si == n_b:
                        val += zfa[sj]
                    if sj == n_b:
                        val += zfa[si]
                row.append(sym.simplify(val))
            if any(x != 0 for x in row) or sym.simplify(target - conj[n_b]) != 0:
                rows2.append(row)
                rhs2.append(sym.simplify(target - conj[n_b]))
    ra, rab, nullity, sols, farkas = solve_lin(rows2, rhs2, unknowns2)
    verdict = "Farkas 不可行" if farkas else ("唯一解" if nullity == 0 else f"可行但欠定（{nullity} 维解族）")
    rec("B2-feasible-2D-strip-S_min", f"2D 3×3 Dirichlet patch，S_min=边界槽∪相邻槽（{len(S2)} 槽），ℚ 线性组",
        "B2 定标组既不满秩也不给 Farkas（可行性悬空）",
        "满秩 or Farkas 落盘",
        f"rank(A)={ra}, rank([A|b])={rab}, unknowns={len(unknowns2)}, eqs={len(rows2)}, nullity={nullity}, 判词={verdict}"
        + (f", Farkas: {farkas}" if farkas else ""),
        "green" if (farkas or nullity == 0) else "red")
    return farkas, nullity, sols


# ==========================================================================
# PART 2d — B1 边界定标（F̂:=-2φ+q；系数=边界行 Q₂ 一致性 ℚ 唯一解）
# ==========================================================================
def b1_stencils(grid, k, hx, hy, Lam):
    """对每个边界面槽：F̂^B1_σ = c_σ · w_owner（owner 窗 9 值），由 9 单项式一致性 ℚ 唯一解。
    返回 dict: face key -> (c 列表, 窗胞键, residual, family)。"""
    out = {}
    keys_slots = build_slots(grid, k)
    fams = {}
    for key, (left, right) in keys_slots.items():
        ins = grid.inside(*left) + grid.inside(*right)
        if ins != 1:
            continue
        kind, i_, j_ = key
        owner = right if grid.inside(*right) else left
        edge = ("L" if not grid.inside(*left) else "R") if kind == "x" else ("B" if not grid.inside(*left) else "T")
        wcells = window_cells(grid, k, owner[0], owner[1])
        E = sym.zeros(9, 9)
        rhs = sym.zeros(9, 1)
        for m_i, mono in enumerate([{m: sym.Integer(1)} for m in Q2_MONOS]):
            for p_i, (gi, gj) in enumerate(wcells):
                E[m_i, p_i] = ghost_cell_avg(mono, gi, gj, hx, hy)
            rhs[m_i, 0] = exact_face_flux(mono, Lam, kind, i_, j_, hx)
        if E.det() == 0:
            out[key] = (None, wcells, "singular", (kind, edge))
            continue
        c = E.LUsolve(rhs)
        resid = sym.simplify(E * c - rhs)
        out[key] = (c, wcells, max(abs(x) for x in resid), (kind, edge))
    return out


def part2d_B1():
    log("\n===== PART 2d: B1 边界定标（Q₂ 一致性 ℚ 唯一解）=====")
    h = sym.Integer(1)
    Lam = (sym.Integer(2), sym.Integer(1), sym.Integer(3))
    grid = Grid(5, 5, h, h, periodic=False)
    W, Gt, slots, Q, faces, B, T = assemble_win(grid, 2, h, h, Lam)
    keys = list(slots.keys())
    stencils = b1_stencils(grid, 2, h, h, Lam)
    maxres = sym.Integer(0)
    fam_coef = {}
    for key, (c, wcells, res, fam) in stencils.items():
        if c is None:
            continue
        if isinstance(res, sym.Basic):
            maxres = max(maxres, abs(res))
        if fam not in fam_coef:
            fam_coef[fam] = [str(sym.simplify(x)) for x in c]
        else:
            if fam_coef[fam] != [str(sym.simplify(x)) for x in c]:
                fam_coef[fam] = "FACES DISAGREE"
    rec("B1-stencil-Q2-exact", "Dirichlet 5×5，全部边界面 × 9 单项式（ℚ）",
        "B1 边界通量 F̂^B1 在 Q₂ 数据上 ≠ 精确面通量（唯一解残差≠0）",
        "max|residual| == 0", f"maxresidual={maxres}, 面族={list(fam_coef.keys())}, 族系数一致={all(v != 'FACES DISAGREE' for v in fam_coef.values())}",
        "green" if maxres == 0 else "red")

    # q = F̂^B1 + 2φ̃ 的记账（B1 形式 F̂ := −2φ + q）：1D 闭式 q=2a₂/3
    # 1D 对账：p=x²（c2=1）：q = F̂^B1 + 2φ̃ = 2/3
    h1 = sym.Integer(1)
    Xinv = inv_avg_map(2, h1)
    B1d = sym.zeros(3, 3)
    for i in range(3):
        for ip in range(3):
            s = sym.Integer(0)
            for m in range(3):
                for mp in range(3):
                    if m >= 1 and mp >= 1:
                        s += m * mp * Xinv[m, i] * Xinv[mp, ip] * int_monomial(m + mp - 2, h1)
            B1d[i, ip] = sym.simplify(s)
    # p = x²：v = (ū_{-1},ū_0,ū_1) = (13/12+..., ...)，窗0 (−1,0,1)
    def uavg1(i):
        return sym.Integer(i) ** 2 + sym.Rational(1, 6)
    w0 = sym.Matrix([uavg1(-1), uavg1(0), uavg1(1)])
    # z̃_b = ū_0 − ū_{-1} = 0 − 2 = −2？p=x²：ū_0=1/6，ū_{-1}=13/12 ⇒ z̃_b = 1/6−13/12 = −11/12
    phi_b = sym.simplify(((T1d().T * B1d * w0)[0]))
    F_exact = -(2 * sym.Rational(-1, 2))     # −p'(−1/2) = −(−1) = 1
    q_val = sym.simplify(F_exact + 2 * phi_b)
    rec("B1-q-1D-closed-form", "1D p=x²，边界面 x=−1/2（ℚ）",
        "B1 修正 q = F̂^B1 + 2φ̃ 不等于闭式 2a₂/3 = 2/3",
        "q == 2/3", f"φ̃_b={phi_b}, F̂^B1={F_exact}, q={q_val}（闭式 2a₂/3=2/3）",
        "green" if sym.simplify(q_val - sym.Rational(2, 3)) == 0 else "red")
    return stencils, fam_coef


def T1d():
    return sym.Matrix([[-1, 0], [0, 0], [0, 1]])


# ==========================================================================
# PART 3 — G2：核/秩（ℚ）+ 均匀稳定（广义特征值，禁裸 λ_min）
# ==========================================================================
def part3_G2():
    log("\n===== PART 3: G2 核/谱 =====")
    h = sym.Integer(1)
    Lam = (sym.Integer(2), sym.Integer(1), sym.Integer(3))
    for (Nx, Ny) in [(3, 3), (4, 3), (4, 4)]:
        grid = Grid(Nx, Ny, h, h, periodic=True)
        W, Gt, slots, Q, faces, B, T = assemble_win(grid, 2, h, h, Lam)
        A = sym.simplify(Gt.T * W * Gt)
        rnk = A.rank()
        nullity = grid.nc - rnk
        kern = A.nullspace()
        is_const = all(sym.simplify(kern[0][i] - kern[0][0]) == 0 for i in range(grid.nc)) if len(kern) == 1 else False
        rec(f"G2-nullity-periodic-{Nx}x{Ny}", f"周期 {Nx}×{Ny}，Λ=(2,1,3)（ℚ 精确秩）",
            "probe.py part3: nullity(A_h) != 1 或核非恒定向量",
            "nullity == 1 且 ker = span{1}", f"rank={rnk}, nullity={nullity}, ker=span{{1}}? {is_const}",
            "green" if (nullity == 1 and is_const) else "red")
    grid = Grid(3, 3, h, h, periodic=False)
    W, Gt, slots, Q, faces, B, T = assemble_win(grid, 2, h, h, Lam)
    A = sym.simplify(Gt.T * W * Gt)
    rnk = A.rank()
    rec("G2-dirichlet-SPD-rank", "Dirichlet 3×3（ℚ 精确秩；ker G=0 ⇒ ker A=0）",
        "probe.py part3: nullity(A_Dirichlet) != 0（非 SPD）",
        "nullity == 0", f"rank={rnk}/{grid.nc}, nullity={grid.nc-rnk}",
        "green" if rnk == grid.nc else "red")

    # 数值谱：广义特征值 (A_Λ,A_I) ∈ [λ_min(Λ),λ_max(Λ)]，h/N 无关（裸欧氏 λ_min 禁用）
    def rot_lam(theta, c1, c2):
        ct, st = np.cos(theta), np.sin(theta)
        R = np.array([[ct, -st], [st, ct]])
        M = R @ np.diag([c1, c2]) @ R.T
        return M[0, 0], M[0, 1], M[1, 1]

    detail = []
    viol_lo = 0.0
    viol_hi = 0.0
    for theta in [0.0, pi / 8, pi / 4, pi / 3, pi / 2]:
        for c1, c2 in [(1.0, 1.0), (10.0, 1.0), (100.0, 1.0)]:
            la = rot_lam(theta, c1, c2)
            lmin, lmax = min(c1, c2), max(c1, c2)
            for N in [8, 12]:
                grid = Grid(N, N, 1.0, 1.0, periodic=True)
                WL, GtL, _, _, _ = f_assemble_win(grid, 2, 1.0, 1.0, la)
                WI, GtI, _, _, _ = f_assemble_win(grid, 2, 1.0, 1.0, (1.0, 0.0, 1.0))
                A_L = GtL.T @ WL @ GtL
                A_I = GtI.T @ WI @ GtI
                J = np.ones((N * N, N * N))
                alpha = 10.0 * np.trace(A_I) / (N * N)
                evals = np.sort(sla.eigh(A_L, A_I + alpha * J, eigvals_only=True))
                lo, hi = evals[1], evals[-1]
                viol_lo = max(viol_lo, lmin - lo)
                viol_hi = max(viol_hi, hi - lmax)
                detail.append((round(theta, 3), c1, c2, N, round(lo, 10), round(hi, 10)))
    rec("G2-gen-eig-lambda-bounds", "θ∈{0,π/8,π/4,π/3,π/2}×对比度{1,10,100}, N∈{8,12}（均值零+常数分离；裸 λ_min 禁用）",
        "probe.py part3: 广义特征值 (A_Λ,A_I) 越出 [λ_min(Λ),λ_max(Λ)] 超 1e-9",
        "max_violation <= 1e-9", f"lower_violation={viol_lo:.3e}, upper_violation={viol_hi:.3e}; 例 {detail[:3]}",
        "green" if max(viol_lo, viol_hi) <= 1e-9 else "red")

    ratios = []
    ratios_mut = []
    for (N, hh_) in [(8, 1.0), (16, 1.0), (32, 1.0), (16, 0.5), (8, 0.25)]:
        grid = Grid(N, N, hh_, hh_, periodic=True)
        WI, GtI, _, _, _ = f_assemble_win(grid, 2, hh_, hh_, (1.0, 0.0, 1.0))
        A_I = GtI.T @ WI @ GtI
        A_ref = GtI.T @ GtI          # 两点跳跃能量（离散 H1 Gram）
        J = np.ones((N * N, N * N))
        alpha = 10.0 * np.trace(A_ref) / (N * N)
        evals = np.sort(sla.eigh(A_I, A_ref + alpha * J, eigvals_only=True))
        ratios.append((N, hh_, evals[1], evals[-1]))
        evals_m = np.sort(sla.eigh(A_I, (hh_ * hh_) * A_ref + alpha * J, eigvals_only=True))
        ratios_mut.append((N, hh_, evals_m[1]))
    lo_vals = [r[2] for r in ratios]
    spread = max(lo_vals) / min(lo_vals)
    rec("G2-symbol-ratio-AI-Aref", "周期 (N,h)∈{(8,1),(16,1),(32,1),(16,.5),(8,.25)}，均值零商空间（A_ref=离散 H1 Gram；裸 λ_min 禁用）",
        "probe.py part3: (A_I,A_ref) 广义特征值下界随 N 或 h 衰减（spread > 1.5）",
        "下界随 (N,h) 变化 < 1.5×", f"下界随 (N,h): {[(r[0], r[1], f'{r[2]:.6f}') for r in ratios]}, spread={spread:.4f}",
        "green" if spread < 1.5 else "red")
    # 变异先行（h 一致性断言可红）：A_ref 改 h²·A_ref（h 依赖常数）⇒ 下界随 h 爆开
    mu_vals = [r[2] for r in ratios_mut]
    spread_m = max(mu_vals) / min(mu_vals)
    rec("M-G2-hscale", "变异：A_ref 改 h²·A_ref（网格依赖常数），同 (N,h) 集",
        "变异后下界 spread 仍 < 1.5（h 一致性断言不红=断言空洞）",
        "必须红：mutated spread > 1.5",
        f"mutated 下界={[(r[0], r[1], f'{r[2]:.6f}') for r in ratios_mut]}, spread={spread_m:.4f}",
        "green" if spread_m > 1.5 else "red")


# ==========================================================================
# PART 4 — G3：P3a/P3b/P3c/复现/闭合（逐项分立，物理面通量单列）
# ==========================================================================
def part4_G3(stencils):
    log("\n===== PART 4: G3 一致性逐项 =====")
    h = sym.Integer(1)
    Lams = [(sym.Integer(2), sym.Integer(1), sym.Integer(3)),
            (sym.Integer(3), sym.Integer(-2), sym.Integer(5)),
            (sym.Integer(1), sym.Integer(0), sym.Integer(1))]

    # ---- (a) P3a 双线性能量精确：内部窗 + 边界窗 + 角窗（含边界窗口），3 Λ 全 81 对 ----
    grid = Grid(5, 5, h, h, periodic=False)
    W, Gt, slots, Q, faces, B, T = assemble_win(grid, 2, h, h, Lams[0])
    O = offsets(2)
    win_types = [(2, 2, "interior"), (0, 2, "boundary-L"), (2, 0, "boundary-B"), (0, 0, "corner")]
    worst = sym.Integer(0)
    where = ""
    for Lam in Lams:
        _, _, Bm, _ = local_form(2, h, h, Lam)
        for (ci, cj, tag) in win_types:
            for mp in [{m: sym.Integer(1)} for m in Q2_MONOS]:
                wp = win_avgs(mp, 2, h, h, ci, cj)
                for mq in [{m: sym.Integer(1)} for m in Q2_MONOS]:
                    wq = win_avgs(mq, 2, h, h, ci, cj)
                    a_h = sym.simplify((wp.T * Bm * wq)[0, 0])
                    ex = exact_energy_bilinear(mp, mq, Lam, h, h, ci, cj)
                    d = sym.simplify(a_h - ex)
                    if d != 0:
                        if abs(d) > abs(worst):
                            worst, where = d, f"Λ={Lam}, win={tag}, p={mp}, q={mq}"
    rec("P3a-energy-exact-with-boundary-windows",
        "Q2 9×9×3Λ × 窗型{内部,边界×2,角}（ℚ，D1/D3 分离数据）",
        "probe.py part4a: a_h(p̄,q̄) ≠ ∫_K∇p·Λ∇q（任一对/任一窗型/任一 Λ）",
        "max|err| == 0", f"max|err|={worst}" + (f"，{where}" if where else "，全对精确 0（含边界/角窗口）"),
        "green" if worst == 0 else "red")

    # 全域求和：Σ_K a_K(p,q) = ∫_Ω（5×5 Dirichlet，含全部边界窗）
    Lam = Lams[0]
    _, _, Bm, _ = local_form(2, h, h, Lam)
    worst_sum = sym.Integer(0)
    for mp, mq in [({(2, 0): 1}, {(0, 2): 1}), ({(1, 1): 1}, {(1, 1): 1}), ({(2, 2): 1}, {(2, 2): 1})]:
        s = sym.Integer(0)
        for (ci, cj) in grid.cells:
            wp = win_avgs(mp, 2, h, h, ci, cj)
            wq = win_avgs(mq, 2, h, h, ci, cj)
            s += (wp.T * Bm * wq)[0, 0]
        ex = sym.Integer(0)
        for (ci, cj) in grid.cells:
            ex += exact_energy_bilinear(mp, mq, Lam, h, h, ci, cj)
        d = sym.simplify(s - ex)
        worst_sum = max(worst_sum, abs(d))
    rec("P3a-energy-sum-whole-domain", "5×5 Dirichlet 全域求和，3 对单项式（ℚ）",
        "probe.py part4a: Σ_K a_K(p,q) ≠ ∫_Ω∇p·Λ∇q",
        "max|err| == 0", f"max|err|={worst_sum}",
        "green" if worst_sum == 0 else "red")

    # ---- (b) P3c 内部面（物理面通量，单列通道）----
    # Use a non-periodic patch and test only faces with two physical cells.
    # Q2 monomials are not periodic: the seam of a periodic box is not a
    # valid polynomial consistency test and creates artificial O(1) defects.
    gridp = Grid(4, 4, h, h, periodic=False)
    Wp, Gtp, slots_p, Qp, faces_p, Bp, Tp = assemble_win(gridp, 2, h, h, Lam)
    keys_p = list(slots_p.keys())
    worst_f = sym.Integer(0)
    where_f = ""
    per_mono = {}
    bad_mono = {}
    for mono in [{m: sym.Integer(1)} for m in Q2_MONOS]:
        mk = list(mono.keys())[0]
        # Include the affine ghost-cell data on boundary slots.  Gt*u alone
        # drops those values and contaminates every face through W couplings.
        z = sym.zeros(len(keys_p), 1)
        for n_, key in enumerate(keys_p):
            left, right = slots_p[key]
            z[n_, 0] = (ghost_cell_avg(mono, right[0], right[1], h, h)
                        - ghost_cell_avg(mono, left[0], left[1], h, h))
        F = -Wp * z
        mw = sym.Integer(0)
        for n_, key in enumerate(keys_p):
            left, right = slots_p[key]
            if not (gridp.inside(*left) and gridp.inside(*right)):
                continue
            kind, i_, j_ = key
            ex = exact_face_flux(mono, Lam, kind, i_, j_, h)
            d = sym.simplify(F[n_, 0] - ex)
            if d != 0:
                mw = max(mw, abs(d))
                if abs(d) > abs(worst_f):
                    worst_f, where_f = d, f"p={mk}, face={key}, F̂={sym.simplify(F[n_,0])}, exact={ex}"
        if mk in [(1, 2), (2, 2)]:
            bad_mono[str(mk)] = str(mw)
        else:
            per_mono[str(mk)] = str(mw)
    rec("P3c-flux-interior-P2plus", "周期 4×4 内部面全部 × Q2 单项式 9 × Λ=(2,1,3)（ℚ；精确=−∫σΛ∇p·n̂）",
        "probe.py part4b: 7 好单项式任一面 F̂ ≠ 精确（通量 P2⁺ 主张红）",
        "7 好单项式 max|err| == 0",
        f"7 好={per_mono}, 缺陷单项式={bad_mono}, global_max={worst_f}" + (f"，{where_f}" if where_f else ""),
        "green" if all(v == "0" for v in per_mono.values()) else "red")

    # 缺口闭式记账：rank-1 横向质量偏差 (M̂ḡ)_j − h·ḡ_j（锚： (1,2)=5/6, (2,2)=15/2）
    anchor_ok = (bad_mono.get("(1, 2)") == "5/6" and bad_mono.get("(2, 2)") == "15/2")
    rec("P3c-defect-bookkeeping", "Λ=(2,1,3)，p∈{xy²,x²y²}（ℚ）",
        "通量缺口与 spec 闭式记账不符（(1,2)=5/6, (2,2)=15/2）",
        "缺口 == 闭式锚", f"实测 (1,2)={bad_mono.get('(1, 2)')}, (2,2)={bad_mono.get('(2, 2)')}（spec 闭式：5/6, 15/2）",
        "green" if anchor_ok else "red")

    # ---- (c) P3c 边界面：原始单侧 φ̂（红）+ B1 定标通量（构造性精确）----
    gridD = Grid(5, 5, h, h, periodic=False)
    WD, GtD, slotsD, QD, facesD, BD, TD = assemble_win(gridD, 2, h, h, Lam)
    keysD = list(slotsD.keys())
    worst_b = sym.Integer(0)
    where_b = ""
    bnd_mono = {}
    for mono in [{m: sym.Integer(1)} for m in Q2_MONOS]:
        mk = list(mono.keys())[0]
        u = sym.zeros(gridD.nc, 1)
        for (i, j) in gridD.cells:
            u[gridD.cell_id[(i, j)], 0] = ghost_cell_avg(mono, i, j, h, h)
        z = sym.zeros(len(keysD), 1)
        for n_, key in enumerate(keysD):
            left, right = slotsD[key]
            def gv(cell):
                return ghost_cell_avg(mono, cell[0], cell[1], h, h)
            z[n_, 0] = gv(right) - gv(left)
        F = -WD * z
        mw = sym.Integer(0)
        for n_, key in enumerate(keysD):
            left, right = slotsD[key]
            if gridD.inside(*left) + gridD.inside(*right) != 1:
                continue
            kind, i_, j_ = key
            ex = exact_face_flux(mono, Lam, kind, i_, j_, h)
            d = sym.simplify(F[n_, 0] - ex)
            if d != 0:
                mw = max(mw, abs(d))
                if abs(d) > abs(worst_b):
                    worst_b, where_b = d, f"p={mk}, bface={key}, F̂={sym.simplify(F[n_,0])}, exact={ex}"
        bnd_mono[str(mk)] = str(mw)
    rec("P3c-flux-boundary-raw-onesided", "Dirichlet 5×5 边界面 × Q2 单项式 9（ℚ，原始单侧 φ̂）",
        "原始单侧边界面通量精确（D2 缺陷应可测=红）",
        "max|err| <= 1e-12", f"max|err|={worst_b}, 逐单项式={bnd_mono}" + (f"，{where_b}" if where_b else ""),
        "red" if worst_b != 0 else "green")
    # B1 定标通量（构造性；残差在 part2d 已测）——此处独立复核：F̂^B1 vs 精确，逐面 9 单项式
    worst_b1 = sym.Integer(0)
    for key, (c, wcells, res, fam) in stencils.items():
        if c is None:
            continue
        kind, i_, j_ = key
        for mono in [{m: sym.Integer(1)} for m in Q2_MONOS]:
            wv = sym.Matrix([ghost_cell_avg(mono, gi, gj, h, h) for (gi, gj) in wcells])
            Fb1 = sym.simplify((c.T * wv)[0])
            ex = exact_face_flux(mono, Lam, kind, i_, j_, h)
            worst_b1 = max(worst_b1, abs(sym.simplify(Fb1 - ex)))
    rec("P3c-flux-boundary-B1", "Dirichlet 5×5 边界面 × Q2 单项式 9（ℚ，B1 定标通量行）",
        "B1 边界面通量 ≠ 精确（物理面通量单列通道）",
        "max|err| == 0", f"max|err|={worst_b1}",
        "green" if worst_b1 == 0 else "red")

    # ---- (d) P3b 残差（分立实测）：内部行 + 边界行（梯度口径）+ 闭合口径 ----
    # 梯度口径 r = G^Tφ；闭合口径 r^closed = −G^T F̂^new（内部 F̂=−φ，边界 F̂=B1）
    mono_err_int = {}
    mono_err_bnd_grad = {}
    mono_err_bnd_closed = {}
    for mono in [{m: sym.Integer(1)} for m in Q2_MONOS]:
        mk = list(mono.keys())[0]
        u = sym.zeros(gridD.nc, 1)
        for (i, j) in gridD.cells:
            u[gridD.cell_id[(i, j)], 0] = ghost_cell_avg(mono, i, j, h, h)
        z = sym.zeros(len(keysD), 1)
        for n_, key in enumerate(keysD):
            left, right = slotsD[key]
            def gv(cell):
                return ghost_cell_avg(mono, cell[0], cell[1], h, h)
            z[n_, 0] = gv(right) - gv(left)
        phi = WD * z
        r = GtD.T * phi
        Fnew = sym.MutableDenseMatrix(-phi)
        for n_, key in enumerate(keysD):
            left, right = slotsD[key]
            if gridD.inside(*left) + gridD.inside(*right) == 1:
                c, wcells, res, fam = stencils[key]
                wv = sym.Matrix([ghost_cell_avg(mono, gi, gj, h, h) for (gi, gj) in wcells])
                Fnew[n_, 0] = (c.T * wv)[0]
        r_closed = -GtD.T * Fnew
        ei = sym.Integer(0)
        eg = sym.Integer(0)
        ec = sym.Integer(0)
        for (ci, cj) in gridD.cells:
            ex = exact_cell_load(mono, Lam, ci, cj, h, h)
            dist = min(ci, cj, gridD.Nx - 1 - ci, gridD.Ny - 1 - cj)
            dg = sym.simplify(r[gridD.cell_id[(ci, cj)], 0] - ex)
            dc = sym.simplify(r_closed[gridD.cell_id[(ci, cj)], 0] - ex)
            if dist == 0:
                eg = max(eg, abs(dg))
                ec = max(ec, abs(dc))
            else:
                ei = max(ei, abs(dg))
        mono_err_int[str(mk)] = str(ei)
        mono_err_bnd_grad[str(mk)] = str(eg)
        mono_err_bnd_closed[str(mk)] = str(ec)
    good = {"(0, 0)", "(0, 1)", "(0, 2)", "(1, 0)", "(1, 1)", "(2, 0)", "(2, 1)"}
    int_good_ok = all(mono_err_int[m] == "0" for m in good)
    bnd_grad_good_ok = all(mono_err_bnd_grad[m] == "0" for m in good)
    bnd_closed_good_ok = all(mono_err_bnd_closed[m] == "0" for m in good)
    rec("P3b-residual-interior-rows", "Dirichlet 5×5 内部行（距边界≥1）× Q2 单项式（ℚ，梯度口径 r=G^Tφ）",
        "probe.py part4d: 内部行 r ≠ −∫div（7 好单项式任一）",
        "7 好单项式 max|err| == 0", f"逐单项式(内部)={mono_err_int}, 缺陷单项式 (1,2)/(2,2)={mono_err_int.get('(1, 2)')}/{mono_err_int.get('(2, 2)')}",
        "green" if int_good_ok else "red")
    rec("P3b-residual-boundary-rows-gradient", "Dirichlet 5×5 边界行（距边界 0）× Q2 单项式（ℚ，梯度口径）",
        "梯度口径边界行精确（D2 应可测=红；B1 判词=定义级）",
        "max|err| <= 1e-12", f"逐单项式(边界,梯度)={mono_err_bnd_grad}",
        "red" if not bnd_grad_good_ok else "green")
    rec("P3b-residual-boundary-rows-B1-closed", "Dirichlet 5×5 边界行 × Q2 单项式（ℚ，B1 闭合口径 r^closed=ΣεF̂）",
        "B1 闭合口径边界行 ≠ −∫div（7 好单项式任一）",
        "7 好单项式 max|err| == 0", f"逐单项式(边界,闭合)={mono_err_bnd_closed}, 缺陷单项式={mono_err_bnd_closed.get('(1, 2)')}/{mono_err_bnd_closed.get('(2, 2)')}",
        "green" if bnd_closed_good_ok else "red")

    # ---- (e) 荷载/边界闭合：1^Tr = Σ_∂ εF̂（全局平衡）+ 荷载求积精确 ----
    bal_ok = True
    for mono in [{(2, 1): sym.Integer(1)}, {(1, 1): sym.Integer(1)}]:
        u = sym.zeros(gridD.nc, 1)
        for (i, j) in gridD.cells:
            u[gridD.cell_id[(i, j)], 0] = ghost_cell_avg(mono, i, j, h, h)
        z = sym.zeros(len(keysD), 1)
        for n_, key in enumerate(keysD):
            left, right = slotsD[key]
            def gv(cell):
                return ghost_cell_avg(mono, cell[0], cell[1], h, h)
            z[n_, 0] = gv(right) - gv(left)
        phi = WD * z
        r = GtD.T * phi
        ssum = sym.simplify(sum(r))
        # 边界反应：Σ_∂ ε F̂（ε=Gt 行符号）；r = −G^TF̂ ⇒ Σr = −Σ_∂ (Σ_cells Gt)F̂
        reac = sym.Integer(0)
        for n_, key in enumerate(keysD):
            left, right = slotsD[key]
            if gridD.inside(*left) + gridD.inside(*right) == 1:
                colsum = sum(GtD[n_, c] for c in range(gridD.nc))
                reac += colsum * (-phi[n_, 0])
        if sym.simplify(ssum - reac) != 0:
            bal_ok = False
    rec("closure-global-balance", "Dirichlet 5×5（ℚ），1^Tr = Σ_∂ εF̂",
        "全局平衡恒等式破（1^Tr ≠ 边界反应和）",
        "== 0", f"balance_identity={bal_ok}",
        "green" if bal_ok else "red")

    # 荷载求积（族规则 deg≥2k=4：3 点 Gauss/向）：多项式 f 精确
    worst_load = sym.Integer(0)
    for mono, tagf in [({(2, 0): 1}, "f=const(2)"), ({(2, 2): 1}, "f=const(mixed)"), ({(1, 1): 1}, "f=0")]:
        a, b, c = Lam
        x, y = sym.symbols('x y')
        px, py = poly_grad(mono, x, y)
        divv = sym.expand(a * sym.diff(px, x) + 2 * b * sym.diff(px, y) + c * sym.diff(py, y))
        # 3 点 Gauss/向（k+1=3, k=2）对 ∫_K divv 的值
        for (ci, cj) in [(0, 0), (2, 3)]:
            tot = sym.Integer(0)
            nodes, wts = gauss_nodes_weights(3)
            for xi, wx in zip(nodes, wts):
                for yi, wy in zip(nodes, wts):
                    px_ = ci * h + xi * h / 2
                    py_ = cj * h + yi * h / 2
                    tot += wx * wy * divv.subs({x: px_, y: py_})
            val = sym.simplify(tot * h / 4)
            ex = -exact_cell_load(mono, Lam, ci, cj, h, h)   # ∫_K div
            worst_load = max(worst_load, abs(sym.simplify(val - ex)))
    rec("load-quadrature-deg4-exact", "3 点 Gauss/向（deg≥2k=4 族规则），f=div(Λ∇p) 多项式（ℚ）",
        "族规则荷载求积对多项式 f 不精确",
        "max|err| == 0", f"max|err|={worst_load}",
        "green" if worst_load == 0 else "red")
    return mono_err_int, mono_err_bnd_grad, mono_err_bnd_closed


# ==========================================================================
# PART 5 — 复现（完整单项式基，Dirichlet 5×5，梯度/闭合两口径，float solve）
# ==========================================================================
def f_ghost_val(mono, gi, gj, h=1.0):
    def one(m, c):
        return ((c * h + h / 2) ** (m + 1) - (c * h - h / 2) ** (m + 1)) / (h * (m + 1))
    return sum(cc * one(aa, gi) * one(bb, gj) for (aa, bb), cc in mono.items())


def part5_repro(stencils):
    log("\n===== PART 5: 复现（完整 Q2 单项式基 9，Dirichlet 5×5，float）=====")
    h = 1.0
    Lam = (2.0, 1.0, 3.0)
    N = 5
    grid = Grid(N, N, h, h, periodic=False)
    W, Gt, slots, keys, B = f_assemble_win(grid, 2, h, h, Lam)
    bnd_slots = []
    for n_, key in enumerate(keys):
        left, right = slots[key]
        if grid.inside(*left) + grid.inside(*right) == 1:
            bnd_slots.append(n_)
    # B1 stencil float
    cB1 = {}
    wcellB1 = {}
    for key, (c, wcells, res, fam) in stencils.items():
        cB1[key] = np.array([float(sym.N(x)) for x in c])
        wcellB1[key] = wcells
    worst_grad, worst_closed = 0.0, 0.0
    where_g, where_c = "", ""
    per = {}
    for mono in [{m: 1.0} for m in Q2_MONOS]:
        mk = list(mono.keys())[0]
        ue = np.array([f_ghost_val(mono, i, j, h) for (i, j) in grid.cells])
        zaff = np.zeros(len(keys))
        for n_, key in enumerate(keys):
            left, right = slots[key]

            def gv(cell):
                return f_ghost_val(mono, cell[0], cell[1], h)
            zaff[n_] = (0.0 if grid.inside(*right) else gv(right)) - (0.0 if grid.inside(*left) else gv(left))
        # 梯度口径：A = Gt^T W Gt，r = A u + Gt^T W zaff = b（b=−∫div）
        A = Gt.T @ W @ Gt
        raff = Gt.T @ (W @ zaff)
        b = np.array([float(exact_cell_load({mk: sym.Integer(1)}, Lam, i, j, sym.Integer(1), sym.Integer(1)))
                      for (i, j) in grid.cells])   # b_K = −∫div = ∫f（P3b 口径 r = −∫div）
        rhs = b - raff
        try:
            uh_g = np.linalg.solve(A, rhs)
        except np.linalg.LinAlgError:
            uh_g = np.linalg.lstsq(A, rhs, rcond=None)[0]
        # 闭合口径：r^closed = −Gt^T F̂^new
        Fmat = -(W @ Gt)
        faff = -(W @ zaff)
        for n_ in bnd_slots:
            key = keys[n_]
            c = cB1[key]
            wcells = wcellB1[key]
            row = np.zeros(grid.nc)
            fv = 0.0
            for ci_, (gi, gj) in enumerate(wcells):
                if grid.inside(gi, gj):
                    row[grid.cell_id[(gi, gj)]] += c[ci_]
                else:
                    fv += c[ci_] * f_ghost_val(mono, gi, gj, h)
            Fmat[n_, :] = row
            faff[n_] = fv
        Ac = -Gt.T @ Fmat
        raffc = -Gt.T @ faff
        rhsc = b - raffc
        try:
            uh_c = np.linalg.solve(Ac, rhsc)
        except np.linalg.LinAlgError:
            uh_c = np.linalg.lstsq(Ac, rhsc, rcond=None)[0]
        eg = np.max(np.abs(uh_g - ue))
        ec = np.max(np.abs(uh_c - ue))
        per[str(mk)] = (f"{eg:.3e}", f"{ec:.3e}")
        if eg > worst_grad:
            worst_grad, where_g = eg, f"p={mk}"
        if ec > worst_closed:
            worst_closed, where_c = ec, f"p={mk}"
    rec("repro-full-Q2-basis-gradient", "Dirichlet 5×5，完整 Q2 单项式基 9（float solve，梯度口径 A=G^TWG）",
        "复现 max|u_h−p̄| > 1e-10（梯度口径；B1 判词=边界行降级，如实记）",
        "max|err| <= 1e-10", f"max={worst_grad:.6g}（{where_g}），逐单项式(梯度,闭合)={per}",
        "green" if worst_grad <= 1e-10 else "red")
    # 闭合口径：7 好单项式应精确（P2⁺ 水位），(1,2),(2,2) 有闭式缺陷
    good = {"(0, 0)", "(0, 1)", "(0, 2)", "(1, 0)", "(1, 1)", "(2, 0)", "(2, 1)"}
    good_ok = all(float(per[m][1]) <= 1e-10 for m in good)
    rec("repro-closed-good-monomials", "Dirichlet 5×5，7 好单项式（float solve，B1 闭合口径）",
        "闭合口径 7 好单项式复现 > 1e-10",
        "max|err| <= 1e-10", f"7 好单项式闭合误差={{{', '.join(m+':'+per[m][1] for m in sorted(good))}}}, 缺陷单项式 (1,2)={per.get('(1, 2)')}, (2,2)={per.get('(2, 2)')}",
        "green" if good_ok else "red")
    return per


# ==========================================================================
# PART 6 — 变异 M1/M2/M3/M6/M9/M10（继承锚 + 边界数据口径）
# ==========================================================================
def part6_mutations():
    log("\n===== PART 6: 变异（每条断言先见红）=====")
    h = sym.Integer(1)
    O = offsets(2)

    def win_shift(mono, cx, cy):
        w = sym.zeros(9, 1)
        for ii, di in enumerate(O):
            for jj, dj in enumerate(O):
                s = sym.Integer(0)
                for (a, b), c in mono.items():
                    s += c * avg_monomial_cell(a, (cx + di) * h, h) * avg_monomial_cell(b, (cy + dj) * h, h)
                w[ii * 3 + jj, 0] = sym.expand(s)
        return w

    # M1: b→0。p=q=xy 于 (1,1)，Λ=(2,1,3)：缺口 = 2b∫p_xp_y = 2
    _, _, B0, _ = local_form(2, h, h, (sym.Integer(2), sym.Integer(1), sym.Integer(3)))
    _, _, B1, _ = local_form(2, h, h, (sym.Integer(2), sym.Integer(0), sym.Integer(3)))
    mp = {(1, 1): sym.Integer(1)}
    wp = win_shift(mp, 1, 1)
    e0 = sym.simplify((wp.T * B0 * wp)[0, 0])
    e1 = sym.simplify((wp.T * B1 * wp)[0, 0])
    ex = exact_energy_bilinear(mp, mp, (2, 1, 3), h, h, 1, 1)
    deficit = sym.simplify((e1 - ex) - (e0 - ex))
    rec("M1-kill-mixed-block", "b→0 变异，p=q=xy 于胞(1,1)，Λ=(2,1,3)（ℚ）",
        "变异 M1 后 F1 断言不红（变异无效）",
        "必须红：|deficit|=2", f"deficit={deficit}（闭式 2b∫p_xp_y=2）",
        "green" if deficit != 0 else "red")

    # M2: 中点求积。p=q=x² 原点胞，Λ=I：缺口 −1/3
    _, _, Bmid, _ = local_form(2, h, h, (sym.Integer(1), sym.Integer(0), sym.Integer(1)), quad="mid")
    mp2 = {(2, 0): sym.Integer(1)}
    wp2 = win_shift(mp2, 0, 0)
    em = sym.simplify((wp2.T * Bmid * wp2)[0, 0])
    ex2 = exact_energy_bilinear(mp2, mp2, (1, 0, 1), h, h)
    d2 = sym.simplify(em - ex2)
    rec("M2-midpoint-quadrature", "中点求积变异，p=q=x² 原点胞，Λ=I（ℚ）",
        "变异 M2 后 F1 断言不红（变异无效）",
        "必须红：|deficit|=1/3", f"mid={em}, exact={ex2}, deficit={d2}",
        "green" if d2 != 0 else "red")

    # M3: a_0 去 −δ²ū/24。p=q=x²y 原点胞，Λ=I（float）
    _, _, Bm3, _ = f_local_form(2, 1.0, 1.0, (1.0, 0.0, 1.0), mut="M3")
    _, _, Bok, _ = f_local_form(2, 1.0, 1.0, (1.0, 0.0, 1.0))

    def fwin(mono, cx=0, cy=0):
        w = np.zeros(9)
        for ii, di in enumerate(O):
            for jj, dj in enumerate(O):
                w[ii * 3 + jj] = sum(cc * ((cx + di + 0.5) ** (aa + 1) - (cx + di - 0.5) ** (aa + 1)) / (aa + 1)
                                     * ((cy + dj + 0.5) ** (bb + 1) - (cy + dj - 0.5) ** (bb + 1)) / (bb + 1)
                                     for (aa, bb), cc in mono.items())
        return w
    wp3 = fwin({(2, 1): 1.0})
    d3 = wp3 @ Bm3 @ wp3 - wp3 @ Bok @ wp3
    rec("M3-drop-anti-average", "a_0 去 −δ²ū/24 变异，p=q=x²y 原点胞，Λ=I（float）",
        "变异 M3 后 F1 断言不红（变异无效）",
        "必须红：|deficit| > 1e-10", f"deficit={d3:.8g}（正确构造=exact）",
        "green" if abs(d3) > 1e-10 else "red")

    # M6: M̂ 改对角。p=q=xy² 原点胞，Λ=I（float）
    _, _, Bm6, _ = f_local_form(2, 1.0, 1.0, (1.0, 0.0, 1.0), mut="M6")
    wp6 = fwin({(1, 2): 1.0})
    d6 = wp6 @ Bm6 @ wp6 - wp6 @ Bok @ wp6
    rec("M6-diag-Mhat", "M̂ 改对角变异，p=q=x·y² 原点胞，Λ=I（float）",
        "变异 M6 后 F1 断言不红（变异无效）",
        "必须红：|deficit| > 1e-10", f"deficit={d6:.8g}",
        "green" if abs(d6) > 1e-10 else "red")

    # M9/M10: 边界数据口径变异（ĝ 兼用 ghost / 角 ghost 两 ĝ 平均）——距 1 行必须可区分地红
    N = 5
    h = 1.0
    Lam = (2.0, 1.0, 3.0)
    mono = {(2, 1): 1.0}          # 好单项式（通量精确），内部行应干净

    def r_rows(ghost_mode):
        grid = Grid(N, N, h, h, periodic=False)
        Bf, Xinv, Yinv = f_cell_form(2, h, h, Lam)
        r = {cell: 0.0 for cell in grid.cells}

        def gval(gi, gj):
            if grid.inside(gi, gj):
                return None
            if ghost_mode == "sep":
                return f_ghost_val(mono, gi, gj, h)
            is_corner = not (0 <= gi < N) and not (0 <= gj < N)
            if ghost_mode == "corner2g" and not is_corner:
                return f_ghost_val(mono, gi, gj, h)   # M10 仅角 ghost 变异：边 ghost 保持 sep
            # conflate: ghost := 最近边界面 ĝ；角 ghost := 两 ĝ 平均（anq-1 closureA/M10）
            cand = []
            if gi < 0:
                cand.append(face_avg_f(mono, "x", -1, gj, h) if 0 <= gj < N else None)
            if gi >= N:
                cand.append(face_avg_f(mono, "x", N - 1, gj, h) if 0 <= gj < N else None)
            if gj < 0:
                cand.append(face_avg_f(mono, "y", gi, -1, h) if 0 <= gi < N else None)
            if gj >= N:
                cand.append(face_avg_f(mono, "y", gi, N - 1, h) if 0 <= gi < N else None)
            cand = [c for c in cand if c is not None]
            if cand and not is_corner:
                return sum(cand) / len(cand)
            # 角 ghost：两 ĝ 平均（M9/M10 变异共同部分；sep 已在上方返回）
            g1 = face_avg_f(mono, "x", -1 if gi < 0 else N - 1, max(0, min(N - 1, gj)), h)
            g2 = face_avg_f(mono, "y", max(0, min(N - 1, gi)), -1 if gj < 0 else N - 1, h)
            return 0.5 * (g1 + g2)
        for (ci, cj) in grid.cells:
            w = np.zeros(9)
            for ii, di in enumerate(O):
                for jj, dj in enumerate(O):
                    gi, gj = ci + di, cj + dj
                    v = f_ghost_val(mono, gi, gj, h) if grid.inside(gi, gj) else gval(gi, gj)
                    w[ii * 3 + jj] = v
            Bw = Bf @ w
            for ii, di in enumerate(O):
                for jj, dj in enumerate(O):
                    gi, gj = ci + di, cj + dj
                    if grid.inside(gi, gj):
                        r[(gi, gj)] += Bw[ii * 3 + jj]
        return r

    def face_avg_f(mono, kind, i, j, h=1.0):
        def one(m, c):
            return ((c * h + h / 2) ** (m + 1) - (c * h - h / 2) ** (m + 1)) / (h * (m + 1))
        if kind == "x":
            xf = (i + 0.5) * h
            return sum(cc * xf ** aa * one(bb, j) for (aa, bb), cc in mono.items())
        yf = (j + 0.5) * h
        return sum(cc * yf ** bb * one(aa, i) for (aa, bb), cc in mono.items())

    def row_defects(r):
        out = {}
        for (i, j), rv in r.items():
            ex = float(exact_cell_load({(2, 1): sym.Integer(1)}, Lam, i, j, sym.Integer(1), sym.Integer(1)))
            dist = min(i, j, N - 1 - i, N - 1 - j)
            out[(i, j)] = (dist, abs(rv + ex))
        return out

    r_sep = row_defects(r_rows("sep"))
    r_con = row_defects(r_rows("conflate"))
    r_cor = row_defects(r_rows("corner2g"))
    def maxd(r, dist):
        return max((v[1] for k2, v in r.items() if v[0] == dist), default=0.0)
    sep_int = max(maxd(r_sep, d) for d in (1, 2))
    con_d1 = maxd(r_con, 1)
    cor_d1 = maxd(r_cor, 1)
    rec("M9-ghost-conflate", f"ĝ 兼用 ghost 变异，p=x²y（好单项式），Dirichlet {N}×{N}（float）",
        "M9 后距 1 内部行 |r+∫div| ≤ 1e-12（断言不红=变异无效）",
        "必须红且与 sep 可区分",
        f"sep 距1 max={sep_int:.3e}（应≈0）, conflate 距1 max={con_d1:.6g}（30.9 型污染）",
        "green" if con_d1 > 1e-6 and sep_int < 1e-10 else "red")
    rec("M10-corner-two-ghat", f"角 ghost 两 ĝ 平均 vs 显式胞平均，p=x²y，Dirichlet {N}×{N}（float）",
        "M10 与 M9 红值不可区分（双灯同值）",
        "两版红值可区分",
        f"conflate(M9 型) 距1={con_d1:.6g}, corner2g(M10) 距1={cor_d1:.6g}, sep={sep_int:.3e}，可区分={abs(con_d1-cor_d1) > 1e-6}",
        "green" if abs(con_d1 - cor_d1) > 1e-6 else "red")


# ==========================================================================
# PART 7 — F7 k=3 族灯（M8：k 点欠阶 → k+1 点精确）+ PSD
# ==========================================================================
def part7_F7():
    log("\n===== PART 7: F7 k=3 族灯（求积 k 点 vs k+1 点）=====")
    h = sym.Integer(1)
    Lam3 = (sym.Integer(1), sym.Integer(0), sym.Integer(1))
    # (a) 字面 k 点（3 点 Gauss/向）：Q3 16×16；锚 p=q=xy³ 缺口 −1/2800
    _, _, Bk, _ = local_form(3, h, h, Lam3, quad=("gauss", 3))
    worst_k = sym.Integer(0)
    where_k = ""
    for mp in [{m: sym.Integer(1)} for m in Q3_MONOS]:
        wp = win_avgs(mp, 3, h, h)
        for mq in [{m: sym.Integer(1)} for m in Q3_MONOS]:
            a_h = sym.simplify((wp.T * Bk * win_avgs(mq, 3, h, h))[0, 0])
            ex = exact_energy_bilinear(mp, mq, Lam3, h, h)
            d = sym.simplify(a_h - ex)
            if d != 0:
                if abs(d) > abs(worst_k):
                    worst_k, where_k = d, f"p={mp}, q={mq}"
    pxy3 = {(1, 3): sym.Integer(1)}
    w13 = win_avgs(pxy3, 3, h, h)
    d_anchor = sym.simplify((w13.T * Bk * w13)[0, 0] - exact_energy_bilinear(pxy3, pxy3, Lam3, h, h))
    rec("F7-Q3-kpoint-underintegration", "k=3，k 点 Gauss/向（字面旧规则），Q3 单项式 16×16（ℚ）",
        "字面 k 点规则下能量精确断言不红（欠阶变异 M8 无效）",
        "必须红：p=q=xy³ 缺口 −1/2800",
        f"max|err|={worst_k}（{where_k}），锚 p=q=xy³ 缺口={d_anchor}（闭式 −1/2800）",
        "green" if (worst_k != 0 and sym.simplify(d_anchor + sym.Rational(1, 2800)) == 0) else "red")
    # (b) 修正 (k+1)=4 点 Gauss/向（deg≤2k+1=7）：16×16 全精确
    _, _, Bp, _ = local_form(3, h, h, Lam3, quad=("gauss", 4))
    worst_p = sym.Integer(0)
    for mp in [{m: sym.Integer(1)} for m in Q3_MONOS]:
        wp = win_avgs(mp, 3, h, h)
        for mq in [{m: sym.Integer(1)} for m in Q3_MONOS]:
            a_h = sym.simplify((wp.T * Bp * win_avgs(mq, 3, h, h))[0, 0])
            ex = exact_energy_bilinear(mp, mq, Lam3, h, h)
            worst_p = max(worst_p, abs(sym.simplify(a_h - ex)))
    rec("F7-Q3-kp1-corrected", "k=3，(k+1)=4 点 Gauss/向（族规则 deg≤2k），Q3 单项式 16×16（ℚ）",
        "修正族规则下能量精确断言不红",
        "max|err| == 0", f"max|err|={worst_p}",
        "green" if worst_p == 0 else "red")
    # (c) PSD：k=3 周期 6×6 数值谱
    grid = Grid(6, 6, 1.0, 1.0, periodic=True)
    W, Gt, slots, keys, Bf = f_assemble_win(grid, 3, 1.0, 1.0, (2.0, 1.0, 3.0), quad=("gauss", 4))
    A = Gt.T @ W @ Gt
    ev = np.sort(np.linalg.eigvalsh((A + A.T) / 2))
    rec("F7-Q3-PSD", "k=3（族规则 4 点 Gauss），周期 6×6，Λ=(2,1,3)（float 谱）",
        "λ_min(A_h) < −1e-10·max|λ|（PSD 破）",
        "min_eig >= -1e-10*max|eig|", f"min={ev[0]:.6g}, 2nd={ev[1]:.6g}, max={ev[-1]:.6g}",
        "green" if ev[0] >= -1e-10 * abs(ev[-1]) else "red")


# ==========================================================================
# PART 9 — binder discharge（ℚ 精确算术；Lean binder 结构不动，实例级裁决，留列不洗白）
# ==========================================================================

def part9_binders(stencils):
    log("\n===== PART 9: binder discharge（ℚ 精确算术；留列项条件性不洗白）=====")
    from sympy.polys.matrices import DomainMatrix
    h = sym.Integer(1)
    Lam = (sym.Integer(2), sym.Integer(1), sym.Integer(3))

    # ---- (1) W.IsSymm / W.PosSemidef / W.PosDef：逐窗 Q=TᵀBT + 具体装配 W ----
    Qw, faces_w, Bwin, Twc = local_form(2, h, h, Lam)
    Lq, Dq = Qw.LDLdecomposition(hermitian=True)
    pivq = [sym.simplify(Dq[i, i]) for i in range(Qw.shape[0])]
    rec("binder-Q-PosDef", "逐窗面形 Q=TᵀBT 8×8，Λ=(2,1,3)（ℚ LDL 主元）",
        "逐窗 Q 非正定（主元≤0 或分解失败）⇒ W.PosDef 组合根据缺失",
        "主元全 > 0", f"pivots={pivq}",
        "green" if all(p > 0 for p in pivq) else "red")
    Qm, _, _, _ = local_form(2, h, h, (sym.Integer(1), 0, 0))   # Λ 秩亏变异
    rmut = DomainMatrix.from_Matrix(Qm).rank()
    rec("M-binder-posdef", "变异：Λ=(1,0,0) 秩亏，逐窗 Q 8×8（ℚ 精确秩）",
        "变异后 Q 仍满秩（正定断言不红=断言空洞）",
        "必须红：nullity(Q) > 0", f"rank={rmut}, nullity={8 - rmut}",
        "green" if rmut < 8 else "red")

    for tag, per in [("periodic-3x3", True), ("dirichlet-3x3", False)]:
        grid = Grid(3, 3, h, h, periodic=per)
        W, Gt, slots, Q, faces, B, T = assemble_win(grid, 2, h, h, Lam)
        nf = W.shape[0]
        asym = max(abs(W[i, j] - W[j, i]) for i in range(nf) for j in range(nf))
        rec(f"binder-W-IsSymm-{tag}", f"{tag} 具体装配 W（{nf}×{nf}，ℚ）",
            "W − Wᵀ ≠ 0（W.IsSymm 不能 discharge）", "max|W−Wᵀ| == 0", f"max|W−Wᵀ|={asym}",
            "green" if asym == 0 else "red")
        Wm = sym.MutableDenseMatrix(W)
        Wm[0, 1] = Wm[0, 1] + 1
        asym_m = max(abs(Wm[i, j] - Wm[j, i]) for i in range(nf) for j in range(nf))
        rec(f"M-binder-symm-{tag}", f"{tag}，W[0,1] += 1 变异",
            "变异后对称断言不红（断言空洞）", "必须红：max|W−Wᵀ| = 1", f"mutated max|W−Wᵀ|={asym_m}",
            "green" if asym_m == 1 else "red")
        rw = DomainMatrix.from_Matrix(W).rank()
        nullw = nf - rw
        ok_ldl, piv_min = False, None
        try:
            Lw, Dw = W.LDLdecomposition(hermitian=True)
            piv = [sym.simplify(Dw[i, i]) for i in range(nf)]
            ok_ldl = all(p > 0 for p in piv)
            piv_min = min(piv)
        except Exception as e:
            piv_min = f"LDL 失败: {e}"
        rec(f"binder-W-PosDef-{tag}", f"{tag} 具体装配 W（ℚ 精确秩 + LDL 主元）",
            "W 非正定（nullity>0 或主元非正）⇒ W.PosDef/PosSemidef 不能 discharge",
            "nullity == 0 且 LDL 主元全 > 0", f"nf={nf}, rank={rw}, nullity={nullw}, min_pivot={piv_min}",
            "green" if (nullw == 0 and ok_ldl) else "red")

    # ---- (2) γ=1/12 逐胞恒等（p4_gamma_unique 前提）----
    t, a1, a2, hh = sym.symbols('t a1 a2 hh', real=True)
    integ = sym.integrate((a1 + 2 * a2 * t) ** 2, (t, -hh / 2, hh / 2))
    target = hh * (a1 ** 2 + sym.Rational(1, 12) * hh ** 2 * (2 * a2) ** 2)
    d_ok = sym.simplify(integ - target)
    rec("binder-gamma-1-12", "逐胞恒等 ∫(a₁+2a₂t)²dt = h[a₁²+γh²(2a₂)²]，γ=1/12（ℚ 符号）",
        "γ=1/12 逐胞恒等不成立（p4_gamma_unique 前提不可满足）",
        "恒等残差 == 0", f"残差={d_ok}",
        "green" if d_ok == 0 else "red")
    d_bad = sym.simplify(integ - hh * (a1 ** 2 + sym.Rational(1, 13) * hh ** 2 * (2 * a2) ** 2))
    rec("M-gamma-1-13", "变异：γ=1/12→1/13", "变异后恒等仍成立（断言空洞）",
        "必须红：残差 ≠ 0", f"残差={d_bad}",
        "green" if d_bad != 0 else "red")

    # ---- (3) p3_repro_2d_cond 的 hX/hY：P₂（polyQ2 全支撑）上 discharge；
    #          函数级/全 Q₂ 如实留列（xy² 缺陷=5/6 闭式对账）----
    gridp = Grid(4, 4, h, h, periodic=True)
    Wp, Gtp, slots_p, Qp, faces_p, Bp, Tp = assemble_win(gridp, 2, h, h, Lam)
    keys_p = list(slots_p.keys())

    def face_defect_per(mk):
        mono = {mk: sym.Integer(1)}
        u = sym.zeros(gridp.nc, 1)
        for (i, j) in gridp.cells:
            u[gridp.cell_id[(i, j)], 0] = ghost_cell_avg(mono, i, j, h, h)
        z = Gtp * u
        F = -Wp * z
        worst = sym.Integer(0)
        for n_, key in enumerate(keys_p):
            kind, i_, j_ = key
            ex = exact_face_flux(mono, Lam, kind, i_, j_, h)
            worst = max(worst, abs(sym.simplify(F[n_, 0] - ex)))
        return worst

    worst_p2 = sym.Integer(0)
    for mk in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]:
        worst_p2 = max(worst_p2, face_defect_per(mk))
    rec("binder-hXhY-P2-discharge", "p∈P₂ 六单项式 × 周期 4×4 全面（ℚ；F̂=−φ vs 精确通量读数）",
        "P₂ 上通量读数非精确（hX/hY 在 P₂ 也不能 discharge）",
        "max|err| == 0", f"max|err|={worst_p2}",
        "green" if worst_p2 == 0 else "red")

    # 边界面（B1 定标行）同款：定理调用点含边界胞的面心读数
    gridD = Grid(5, 5, h, h, periodic=False)
    WD, GtD, slotsD, QD, facesD, BD, TD = assemble_win(gridD, 2, h, h, Lam)
    keysD = list(slotsD.keys())

    def face_defect_D(mk):
        mono = {mk: sym.Integer(1)}
        u = sym.zeros(gridD.nc, 1)
        for (i, j) in gridD.cells:
            u[gridD.cell_id[(i, j)], 0] = ghost_cell_avg(mono, i, j, h, h)
        z = sym.zeros(len(keysD), 1)
        for n_, key in enumerate(keysD):
            left, right = slotsD[key]

            def gv(cell):
                return ghost_cell_avg(mono, cell[0], cell[1], h, h)
            z[n_, 0] = gv(right) - gv(left)
        F = -WD * z
        worst = sym.Integer(0)
        for n_, key in enumerate(keysD):
            left, right = slotsD[key]
            ins = gridD.inside(*left) + gridD.inside(*right)
            kind, i_, j_ = key
            ex = exact_face_flux(mono, Lam, kind, i_, j_, h)
            val = F[n_, 0]
            if ins == 1:
                c, wcells, res, fam = stencils[key]
                wv = sym.Matrix([ghost_cell_avg(mono, gi, gj, h, h) for (gi, gj) in wcells])
                val = (c.T * wv)[0]
            worst = max(worst, abs(sym.simplify(val - ex)))
        return worst

    worst_p2_b = sym.Integer(0)
    for mk in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]:
        worst_p2_b = max(worst_p2_b, face_defect_D(mk))
    rec("binder-hXhY-P2-boundary-B1", "p∈P₂ 六单项式 × Dirichlet 5×5 全面（内部 −φ + 边界 B1 行，ℚ）",
        "B1 边界行上 P₂ 通量读数非精确（hX/hY 边界调用点不能 discharge）",
        "max|err| == 0", f"max|err|={worst_p2_b}",
        "green" if worst_p2_b == 0 else "red")

    d12 = face_defect_per((1, 2))
    rec("binder-hXhY-beyond-P2-retained", "p=xy²（Q₂∖P₂）周期 4×4 全面（ℚ）",
        "xy² 通量缺陷 ≠ 5/6（与 P3c 闭式记账矛盾=实现错）",
        "缺陷 == 5/6（⇒ hX/hY 超出 P₂ 必须留列）", f"缺陷 max={d12}（闭式 5/6）",
        "green" if d12 == sym.Rational(5, 6) else "red")


# ==========================================================================
# PART 8 — 制造解（最后跑）：周期 + Dirichlet 闭合/梯度 + M11 荷载扰动
# ==========================================================================
def f_assemble_sp(grid, k, hx, hy, Lam, quad=None, mut=None):
    Q, faces, B, Tf = f_local_form(k, hx, hy, Lam, quad=quad, mut=mut)
    slots = build_slots(grid, k)
    keys = list(slots.keys())
    sidx = {key: n for n, key in enumerate(keys)}
    rows, cols, vals = [], [], []
    for (ci, cj) in grid.cells:
        l2g = []
        for (kind, a, b) in faces:
            key = ("x", ci + a, cj + b) if kind == "x" else ("y", ci + a, cj + b)
            if grid.per:
                key = (key[0], key[1] % grid.Nx, key[2] % grid.Ny)
            l2g.append(sidx[key])
        for p_ in range(len(faces)):
            for q_ in range(len(faces)):
                rows.append(l2g[p_]); cols.append(l2g[q_]); vals.append(Q[p_, q_])
    W = sp.coo_matrix((vals, (rows, cols)), shape=(len(keys), len(keys))).tocsr()
    gr, gc, gv = [], [], []
    for n_, key in enumerate(keys):
        left, right = slots[key]
        if grid.inside(*right):
            gr.append(n_); gc.append(grid.cell_id[right]); gv.append(1.0)
        if grid.inside(*left):
            gr.append(n_); gc.append(grid.cell_id[left]); gv.append(-1.0)
    Gt = sp.coo_matrix((gv, (gr, gc)), shape=(len(keys), grid.nc)).tocsr()
    return W, Gt, slots, keys, B


def gauss2d(n):
    t, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (t + 1.0), 0.5 * w


def part8_rates(stencils, fam_coef):
    log("\n===== PART 8: 制造解收敛（预测阶预注册于 PREDICTED_ORDERS.md）=====")
    # ---- 周期 ----
    Lam = (2.0, 1.0, 3.0)

    def u_exact_per(i, j, N):
        h = 1.0 / N
        def S(x0, x1):
            return (-np.cos(2 * pi * x1) + np.cos(2 * pi * x0)) / (2 * pi)
        def C(y0, y1):
            return (np.sin(2 * pi * y1) - np.sin(2 * pi * y0)) / (2 * pi)
        return S(i * h, (i + 1) * h) * C(j * h, (j + 1) * h) / (h * h)

    def f_val_per(x, y):
        return (2 * pi) ** 2 * (5 * np.sin(2 * pi * x) * np.cos(2 * pi * y)
                                + 2 * np.cos(2 * pi * x) * np.sin(2 * pi * y))

    def exact_flux_per(kind, i, j, h):
        tt, ww = gauss2d(4)
        if kind == "x":
            xf = (i + 0.5) * h
            s = 0.0
            for yi, wj in zip(tt, ww):
                yy = (j + yi) * h
                ux = 2 * pi * np.cos(2 * pi * xf) * np.cos(2 * pi * yy)
                uy = -2 * pi * np.sin(2 * pi * xf) * np.sin(2 * pi * yy)
                s += wj * (2.0 * ux + 1.0 * uy)
            return -s * h
        yf = (j + 0.5) * h
        s = 0.0
        for xi, wi in zip(tt, ww):
            xx = (i + xi) * h
            ux = 2 * pi * np.cos(2 * pi * xx) * np.cos(2 * pi * yf)
            uy = -2 * pi * np.sin(2 * pi * xx) * np.sin(2 * pi * yf)
            s += wi * (1.0 * ux + 3.0 * uy)
        return -s * h

    def run_periodic(rule):
        rows = []
        for N in [8, 16, 32, 64]:
            h = 1.0 / N
            grid = Grid(N, N, h, h, periodic=True)
            W, Gt, slots, keys, _ = f_assemble_sp(grid, 2, h, h, Lam)
            A = (Gt.T @ W @ Gt).tocsr()
            nc_ = N * N
            b = np.zeros(nc_)
            ue = np.zeros(nc_)
            t, w = gauss2d(4)
            for (i, j) in grid.cells:
                k_ = grid.cell_id[(i, j)]
                s = 0.0
                for xi, wi in zip(t, w):
                    for yi, wj in zip(t, w):
                        s += wi * wj * f_val_per((i + xi) * h, (j + yi) * h)
                bb = s * h * h
                if rule == "perturb":
                    bb *= 1.02
                if rule == "mid":
                    bb = f_val_per((i + 0.5) * h, (j + 0.5) * h) * h * h
                b[k_] = bb
                ue[k_] = u_exact_per(i, j, N)
            J = sp.csr_matrix(np.ones((nc_, nc_)) / nc_)
            w_ = spla.spsolve((A + J).tocsr(), b)
            uh = w_ + np.mean(ue)
            e = uh - ue
            l2 = np.sqrt(np.sum(e ** 2) / nc_)
            en = np.sqrt(max(e @ (A @ e), 0.0))
            z = Gt @ uh
            F = -(W @ z)
            fe = 0.0
            nf_ = 0
            for n_, key in enumerate(keys):
                kind, i_, j_ = key
                ex = exact_flux_per(kind, i_, j_, h)
                fe += (F[n_] - ex) ** 2
                nf_ += 1
            fl_rms = np.sqrt(fe / nf_)
            rows.append((N, l2, en, fl_rms))
        rates = []
        for a_, b_ in zip(rows[:-1], rows[1:]):
            rates.append(tuple(log2(x / y) if y > 0 else float("nan") for x, y in zip(a_[1:], b_[1:])))
        return rows, rates

    rows, rates = run_periodic("gauss")
    last = rates[-1]
    log(f"  periodic rows={[(r[0], f'{r[1]:.3e}', f'{r[2]:.3e}', f'{r[3]:.3e}') for r in rows]}")
    log(f"  periodic rates={[(f'{r[0]:.2f}', f'{r[1]:.2f}', f'{r[2]:.2f}') for r in rates]}")
    rec("rates-periodic-L2", "周期 u=sin(2πx)cos(2πy)，Λ=(2,1,3)，N=8..64（预测 2.0）",
        "末段 L2 阶 < 1.6（预测 2.0±0.4）",
        "rate >= 1.6", f"末段={last[0]:.3f}, 全段={[f'{r[0]:.2f}' for r in rates]}, err={[f'{r[1]:.2e}' for r in rows]}",
        "green" if last[0] >= 1.6 else "red")
    rec("rates-periodic-energy", "同上，能量 H1=√(e^TAe)（预测 2.0）",
        "末段能量阶 < 1.6（预测 2.0±0.4）",
        "rate >= 1.6", f"末段={last[1]:.3f}, 全段={[f'{r[1]:.2f}' for r in rates]}, err={[f'{r[2]:.2e}' for r in rows]}",
        "green" if last[1] >= 1.6 else "red")
    rec("rates-periodic-flux-rms", "同上，逐面通量 RMS（预测口径，预测 2.0）",
        "末段通量阶 < 1.6（预测 2.0±0.4）",
        "rate >= 1.6", f"末段={last[2]:.3f}, 全段={[f'{r[2]:.2f}' for r in rates]}, err={[f'{r[3]:.2e}' for r in rows]}",
        "green" if last[2] >= 1.6 else "red")

    rows3, rates3 = run_periodic("perturb")
    last3 = rates3[-1]
    rec("M11-load-perturb-2pct", "荷载求积扰动变异（2% 权重），同周期制造解",
        "变异 M11 后 L2 断言 rate >= 1.6 不红（变异无效）",
        "必须红：末段阶 < 1.0", f"末段={last3[0]:.3f}, 全段={[f'{r[0]:.2f}' for r in rates3]}, err={[f'{r[1]:.2e}' for r in rows3]}",
        "green" if last3[0] < 1.0 else "red")
    rows2, rates2 = run_periodic("mid")
    rec("M-load-degrade-mid-ineffective", "荷载降阶变异（形心单点）——anq-1 教训：对速率不敏感，如实记",
        "降阶变异必须红（本格式预期不红）",
        "必须红才判有效", f"末段={rates2[-1][0]:.3f}（预期不红=变异无效，改用 M11 扰动）",
        "red" if rates2[-1][0] >= 1.6 else "green")

    # ---- Dirichlet：闭合（B1）与梯度两口径 ----
    def u_exact_d(i, j, N):
        h = 1.0 / N
        def S(x0, x1):
            return (-np.cos(pi * x1) + np.cos(pi * x0)) / pi
        def C(y0, y1):
            return (-np.cos(pi * y1) + np.cos(pi * y0)) / pi
        return S(i * h, (i + 1) * h) * C(j * h, (j + 1) * h) / (h * h)

    def f_val_d(x, y):
        return 5 * pi ** 2 * np.sin(pi * x) * np.sin(pi * y) - 2 * pi ** 2 * np.cos(pi * x) * np.cos(pi * y)

    def exact_flux_d(kind, i, j, h):
        tt, ww = gauss2d(4)
        if kind == "x":
            xf = (i + 0.5) * h
            s = 0.0
            for yi, wj in zip(tt, ww):
                yy = (j + yi) * h
                ux = pi * np.cos(pi * xf) * np.sin(pi * yy)
                uy = pi * np.sin(pi * xf) * np.cos(pi * yy)
                s += wj * (2.0 * ux + 1.0 * uy)
            return -s * h
        yf = (j + 0.5) * h
        s = 0.0
        for xi, wi in zip(tt, ww):
            xx = (i + xi) * h
            ux = pi * np.cos(pi * xx) * np.sin(pi * yf)
            uy = pi * np.sin(pi * xx) * np.cos(pi * yf)
            s += wi * (1.0 * ux + 3.0 * uy)
        return -s * h

    def run_dirichlet(scheme):
        rows = []
        for N in [8, 12, 16, 24, 32]:
            h = 1.0 / N
            grid = Grid(N, N, h, h, periodic=False)
            W, Gt, slots, keys, _ = f_assemble_sp(grid, 2, h, h, Lam)
            nf = len(keys)
            bnd_slots = []
            for n_, key in enumerate(keys):
                left, right = slots[key]
                if grid.inside(*left) + grid.inside(*right) == 1:
                    bnd_slots.append(n_)
            # zaff：ghost 胞平均（sep 口径）
            zaff = np.zeros(nf)
            for n_, key in enumerate(keys):
                left, right = slots[key]

                def gvc(cell):
                    gi, gj = cell
                    t, w = gauss2d(4)
                    s = 0.0
                    for xi, wi in zip(t, w):
                        for yi, wj in zip(t, w):
                            s += wi * wj * np.sin(pi * ((gi + xi) * h)) * np.sin(pi * ((gj + yi) * h))
                    return s
                zaff[n_] = (0.0 if grid.inside(*right) else gvc(right)) - (0.0 if grid.inside(*left) else gvc(left))
            ue = np.array([u_exact_d(i, j, N) for (i, j) in grid.cells])
            t, w = gauss2d(4)
            b = np.zeros(grid.nc)
            for (i, j) in grid.cells:
                s = 0.0
                for xi, wi in zip(t, w):
                    for yi, wj in zip(t, w):
                        s += wi * wj * f_val_d((i + xi) * h, (j + yi) * h)
                b[grid.cell_id[(i, j)]] = s * h * h
            if scheme == "gradient":
                A = (Gt.T @ W @ Gt).tocsr()
                raff = Gt.T @ (W @ zaff)
                Fmat = -(W @ Gt)
                faff = -(W @ zaff)
            else:
                Fmat = -(W @ Gt).tolil()
                faff = -(W @ zaff)
                for n_ in bnd_slots:
                    key = keys[n_]
                    kind, i_, j_ = key
                    # B1 stencil：同一族系数（从 part2d 的精确解取）
                    # 族 = (kind, edge)
                    edge = ("L" if not grid.inside(*slots[key][0]) else "R") if kind == "x" else ("B" if not grid.inside(*slots[key][0]) else "T")
                    c = fam_coef[(kind, edge)]
                    if c == "FACES DISAGREE":
                        raise RuntimeError("stencil family disagreement")
                    owner = slots[key][1] if grid.inside(*slots[key][1]) else slots[key][0]
                    wcells = window_cells(grid, 2, owner[0], owner[1])
                    row = np.zeros(grid.nc)
                    fv = 0.0
                    for ci_, (gi, gj) in enumerate(wcells):
                        cc = float(sym.sympify(c[ci_]))
                        if grid.inside(gi, gj):
                            row[grid.cell_id[(gi, gj)]] += cc
                        else:
                            t2, w2 = gauss2d(4)
                            s2 = 0.0
                            for xi, wi in zip(t2, w2):
                                for yi, wj in zip(t2, w2):
                                    s2 += wi * wj * np.sin(pi * ((gi + xi) * h)) * np.sin(pi * ((gj + yi) * h))
                            fv += cc * s2
                    Fmat[n_, :] = row
                    faff[n_] = fv
                A = (-Gt.T @ Fmat).tocsr()
                raff = -Gt.T @ faff
            rhs = b - raff
            uh = spla.spsolve(A.tocsc(), rhs)
            e = uh - ue
            l2 = np.sqrt(np.sum(e ** 2) / grid.nc)
            Ag = (Gt.T @ W @ Gt).tocsr()
            en = np.sqrt(max(e @ (Ag @ e), 0.0))
            z = Gt @ uh + zaff
            F = np.asarray(-(W @ z)).ravel()
            for n_ in bnd_slots:
                key = keys[n_]
                kind, i_, j_ = key
                edge = ("L" if not grid.inside(*slots[key][0]) else "R") if kind == "x" else ("B" if not grid.inside(*slots[key][0]) else "T")
                if scheme == "closed":
                    c = fam_coef[(kind, edge)]
                    owner = slots[key][1] if grid.inside(*slots[key][1]) else slots[key][0]
                    wcells = window_cells(grid, 2, owner[0], owner[1])
                    fv = 0.0
                    for ci_, (gi, gj) in enumerate(wcells):
                        cc = float(sym.sympify(c[ci_]))
                        if grid.inside(gi, gj):
                            fv += cc * uh[grid.cell_id[(gi, gj)]]
                        else:
                            t2, w2 = gauss2d(4)
                            s2 = 0.0
                            for xi, wi in zip(t2, w2):
                                for yi, wj in zip(t2, w2):
                                    s2 += wi * wj * np.sin(pi * ((gi + xi) * h)) * np.sin(pi * ((gj + yi) * h))
                            fv += cc * s2
                    F[n_] = fv
            fe = 0.0
            nf_ = 0
            for n_, key in enumerate(keys):
                kind, i_, j_ = key
                ex = exact_flux_d(kind, i_, j_, h)
                fe += (F[n_] - ex) ** 2
                nf_ += 1
            fl_rms = np.sqrt(fe / nf_)
            rows.append((N, l2, en, fl_rms))
        rates = []
        for a_, b_ in zip(rows[:-1], rows[1:]):
            rates.append(tuple(log2(x / y) if y > 0 else float("nan") for x, y in zip(a_[1:], b_[1:])))
        return rows, rates

    rowsC, ratesC = run_dirichlet("closed")
    lastC = ratesC[-1]
    log(f"  dirichlet-closed rows={[(r[0], f'{r[1]:.3e}', f'{r[2]:.3e}', f'{r[3]:.3e}') for r in rowsC]}")
    log(f"  dirichlet-closed rates={[(f'{r[0]:.2f}', f'{r[1]:.2f}', f'{r[2]:.2f}') for r in ratesC]}")
    rec("rates-dirichlet-closed-L2", "Dirichlet u=sin(πx)sin(πy)，B1 闭合口径，N=8..32（预测 2.0）",
        "末段 L2 阶 < 1.6（预测 2.0±0.4）",
        "rate >= 1.6", f"末段={lastC[0]:.3f}, 全段={[f'{r[0]:.2f}' for r in ratesC]}, err={[f'{r[1]:.2e}' for r in rowsC]}",
        "green" if lastC[0] >= 1.6 else "red")
    rec("rates-dirichlet-closed-energy", "同上，能量 H1（预测 2.0）",
        "末段能量阶 < 1.6（预测 2.0±0.4）",
        "rate >= 1.6", f"末段={lastC[1]:.3f}, 全段={[f'{r[1]:.2f}' for r in ratesC]}, err={[f'{r[2]:.2e}' for r in rowsC]}",
        "green" if lastC[1] >= 1.6 else "red")
    rec("rates-dirichlet-closed-flux", "同上，逐面通量 RMS（预测 2.0）",
        "末段通量阶 < 1.6（预测 2.0±0.4）",
        "rate >= 1.6", f"末段={lastC[2]:.3f}, 全段={[f'{r[2]:.2f}' for r in ratesC]}, err={[f'{r[3]:.2e}' for r in rowsC]}",
        "green" if lastC[2] >= 1.6 else "red")

    rowsG, ratesG = run_dirichlet("gradient")
    lastG = ratesG[-1]
    log(f"  dirichlet-gradient rows={[(r[0], f'{r[1]:.3e}', f'{r[2]:.3e}', f'{r[3]:.3e}') for r in rowsG]}")
    log(f"  dirichlet-gradient rates={[(f'{r[0]:.2f}', f'{r[1]:.2f}', f'{r[2]:.2f}') for r in ratesG]}")
    rec("rates-dirichlet-gradient-diagnostic", "Dirichlet 同解，梯度口径（D2 边界行缺陷；预测 L2≈1.0±0.4）",
        "梯度口径末段阶偏离预测 1.0±0.4 超 0.8",
        "预测带 [0.6, 1.8]", f"末段 L2={lastG[0]:.3f}, 全段={[f'{r[0]:.2f}' for r in ratesG]}, err={[f'{r[1]:.2e}' for r in rowsG]}",
        "green" if 0.6 <= lastG[0] <= 1.8 else "red")
    return rows, rates, rowsC, ratesC, rowsG, ratesG


# ==========================================================================
# main
# ==========================================================================
def main():
    t0 = time.time()
    log(f"\n########## r3t-1 NUM 续跑 {time.strftime('%Y-%m-%d %H:%M:%S')}（round-3 波中断于 PART 2c，probe.log 续写） ##########")
    spec_hash = spec_lock_check()
    log("probe/energy/r3t-1 — NUM verifier for candidate r3t-1（spec r3t-1b-v2，B1 正式路线）")
    log("【预测阶（预注册于 PREDICTED_ORDERS.md，随 spec-v2 锁冻结）】周期 L2/energy/flux = 2.0/2.0/2.0；"
        "Dirichlet 闭合 2.0/2.0/2.0；Dirichlet 梯度 1.0±0.4（诊断）")
    part1_anchors()
    part2_G1()
    part2b_boundary_G1()
    farkas, nullity, sols = part2c_B2()
    stencils, fam_coef = part2d_B1()
    part3_G2()
    part4_G3(stencils)
    part5_repro(stencils)
    part6_mutations()
    part7_F7()
    part9_binders(stencils)
    part8_rates(stencils, fam_coef)

    with open(CSV_PATH, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["check", "scope", "redLight", "threshold", "value", "result"])
        w.writeheader()
        for row in RESULTS:
            w.writerow(row)
    greens = sum(1 for r in RESULTS if r["result"] == "green")
    reds = [r for r in RESULTS if r["result"] == "red"]
    verdict = {
        "candidateId": "r3t-1",
        "specId": SPEC_ID,
        "specVersion": SPEC_VERSION,
        "specHash": spec_hash,
        "status": "open",
        "schemeStatus": "open",
        "targetStatus": "not-met",
        "evidenceLevel": "E0 patch checks; E1 periodic manufactured-solution rates",
        "decisionNote": ("B1 boundary flux is independently reconstructed rather than the locked energy gradient; "
                         "B2 is underdetermined on tested supports. Dirichlet rates miss preregistered order. "
                         "Raw red aggregate includes checks listed as unresolved in the closeout report."),
        "predictedOrders": "（预注册 PREDICTED_ORDERS.md，随 spec-v2 锁冻结）周期：L2=2.0/能量H1=2.0/通量RMS=2.0；"
                           "Dirichlet 闭合（B1）：2.0/2.0/2.0；Dirichlet 梯度（诊断）：1.0±0.4",
        "rates": "",
        "mutationTested": False,
        "mutationAudit": "Partial only: successful red-light checks are listed individually; several registered checks remain invalid/unresolved.",
        "checks": RESULTS,
        "summary": {"green": greens, "red": len(reds), "redList": [r["check"] for r in reds]},
    }
    res_by = {r["check"]: r["result"] for r in RESULTS}

    def _ok(*names):
        return all(res_by.get(n) == "green" for n in names)

    verdict["binderDischarge"] = {
        "W.IsSymm": ("discharged-instance（ℚ 精确 W−Wᵀ=0，周期+Dirichlet）"
                    if _ok("binder-W-IsSymm-periodic-3x3", "binder-W-IsSymm-dirichlet-3x3")
                    else "留列（条件性保留）"),
        "W.PosSemidef/W.PosDef": ("discharged-instance（逐窗 Q ℚ LDL 全正 + W nullity=0）"
                    if _ok("binder-Q-PosDef", "binder-W-PosDef-periodic-3x3", "binder-W-PosDef-dirichlet-3x3")
                    else "留列（条件性保留）"),
        "p3_repro_2d_cond.hX/hY": ("discharged-on-P2-face-centers（定理调用点 ℚ 0 缺陷，含 B1 边界行）；"
                    "函数级前提与全 Q₂ 留列（xy² 缺陷=5/6 闭式对账，条件性不洗白）"
                    if _ok("binder-hXhY-P2-discharge", "binder-hXhY-P2-boundary-B1",
                           "binder-hXhY-beyond-P2-retained")
                    else "留列（条件性保留）"),
        "p4_gamma_unique 前提 γ=1/12": ("discharged-instance（逐胞恒等 ℚ 精确成立；唯一性=Lean p4_gamma_unique）"
                    if _ok("binder-gamma-1-12", "M-gamma-1-13")
                    else "留列（条件性保留）"),
    }
    # 填 rates（从最后几个 check 提取）
    for r in RESULTS:
        if r["check"].startswith("rates-") or r["check"].startswith("M11"):
            verdict["rates"] += f"{r['check']}: {r['value'][:80]} | "
    with open(JSON_PATH, "w") as f:
        json.dump(verdict, f, ensure_ascii=False, indent=2)
    log(f"\n===== 汇总：green={greens}, red={len(reds)} =====")
    for r in reds:
        log(f"  RED: {r['check']} — {r['value'][:120]}")
    log(f"elapsed={time.time()-t0:.1f}s")
    LOG.close()


if __name__ == "__main__":
    main()
