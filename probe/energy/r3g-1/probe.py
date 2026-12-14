#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/r3g-1/probe.py — NUM verifier for candidate `r3g-1`
（incidence-coupled Gram 能量·基线版：z=[Dū; m]，E=½zᵀW_h z）

数学契约（全程一致）：z=Dū+g（边界行 (Dū)_σ=ĝ_σ−ū_K）；φ=∂E/∂z=Wz；
F̂=φ_face=H Dū+C m；r_mean=∇_ūE=DᵀF̂；ψ=∂E/∂m=CᵀDū+M m；R_σ:=−F̂_σ。
A_h=GᵀW_h G，G=blkdiag(D,I)。W_0=diag(H_0,M_0)（见 probe_core）。

漏斗：G1(P1 面局部分解，sympy/ℚ 精确) → G2(核/谱/均匀稳定) → G3(一致性三分立+边界+制造解)
      → G4(变异 M1/M2 闭式对账)。纪律：一次只动一个变量；红灯可复现；只写本目录。

用法:  python3 probe/energy/r3g-1/probe.py [all|g1|g2|g3|g4]
输出:  results.csv, findings.md, verdict-num.json, probe.log
"""
import argparse
import csv
import json
import math
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe_core as core
from probe_core import (Mesh, grid2d, tri_grid, pentagon_patch, solution_data,
                        build_unknowns, build_rows, rows_to_system, group_residuals,
                        kkt_min_distance, assemble_W, design_sdp, t_cert, cond_est,
                        assemble_A, stab_generalized, NM, MOMS, MONOS, NB)

OUT = os.path.dirname(os.path.abspath(__file__))
CSV_PATH = os.path.join(OUT, "results.csv")
VERDICT_PATH = os.path.join(OUT, "verdict-num.json")
LOG_PATH = os.path.join(OUT, "probe.log")

THRESH = {
    "exact": 0,           # sympy/ℚ 精确
    "numeric": 1e-8,      # 浮点行残差/复现
    "closure": 1e-12,     # 1D/2D 闭合回归（wex-1 绿参照）
    "stab_slope": 0.10,
    "stab_floor": 0.05,
    "rate": 1.85,
}
PREDICTED_ORDERS = "L2=2, energyH1=2, flux=2"

ROWS = []
MUT_LOG = []


def record(check, experiment, metric, value, threshold, rg, scope="declared-scope"):
    ROWS.append({"check": check, "experiment": experiment, "metric": metric,
                 "value": str(value), "threshold": str(threshold), "rg": rg, "scope": scope})
    print(f"[{rg:>5}] {check} | {experiment} | {metric} = {value} | 阈 {threshold}", flush=True)
    with open(LOG_PATH, "a") as f:
        f.write(f"[{rg}] {check} | {experiment} | {metric} = {value} | 阈 {threshold}\n")


def mutlog(text):
    MUT_LOG.append(text)
    print("MUT:", text, flush=True)
    with open(LOG_PATH, "a") as f:
        f.write("MUT: " + text + "\n")


def write_csv():
    new = not os.path.exists(CSV_PATH)
    with open(CSV_PATH, "a", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["check", "experiment", "metric", "value", "threshold", "rg", "scope"])
        if new:
            w.writeheader()
        for r in ROWS:
            w.writerow(r)


# ==========================================================================
# 1D 精确/数值链（锚 + 闭合 + M1/M2/M10）——dtype 泛型（Fraction/float）
# ==========================================================================
def chain1d(n, h, periodic, exact=False):
    """cells 0..n-1 中心 xc=(i+1/2)h；faces：周期 n 个 / Dirichlet n+1 个。
    exact=True 用 Fraction，否则 float。返回 dict。"""
    from fractions import Fraction as Frac
    if exact:
        h = h if isinstance(h, Frac) else Frac(h)
        F = lambda a, b=None: Frac(a) if b is None else Frac(a, b)
    else:
        h = float(h)
        F = lambda a, b=None: float(a) if b is None else float(a) / float(b)
    xc = [(F(i) + F(1, 2)) * h for i in range(n)]
    if periodic:
        faces = [(F(i) * h, (i - 1) % n, i) for i in range(n)]
    else:
        faces = [(F(0), None, 0)]
        for i in range(1, n):
            faces.append((F(i) * h, i - 1, i))
        faces.append((F(n) * h, n - 1, None))
    nf = len(faces)
    D = [[F(0) for _ in range(n)] for _ in range(nf)]
    for i, (pos, a, b) in enumerate(faces):
        if a is not None and b is not None:
            D[i][a] = F(-1)
            D[i][b] = F(1)
        else:
            k = b if a is None else a
            D[i][k] = F(-1)
    return {"n": n, "h": h, "xc": xc, "faces": faces, "nf": nf, "D": D,
            "fx": [f[0] for f in faces], "periodic": periodic, "exact": exact, "F": F}


def poly1d(coef, x):
    return coef[0] + coef[1] * x + coef[2] * x * x


def poly1d_d(coef, x):
    return coef[1] + 2 * coef[2] * x


def chain1d_data(ch, moment_norm=True):
    """P2 基 {1,x,x²}：ubar/m/z/g/行 RHS（精确式，Fraction 或 float）。"""
    F = ch["F"]
    n, h = ch["n"], ch["h"]
    polys = [(F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(1))]
    ub, mm, zz, gg = [], [], [], []
    for coef in polys:
        c0, c1, c2 = coef
        u_, m1_, m2_, z_ = [], [], [], []
        for i in range(n):
            xc = ch["xc"][i]
            u_.append(c0 + c1 * xc + c2 * (xc * xc + h * h / 12))
            m1_.append((c1 + 2 * c2 * xc) * h / 12)
            m2_.append((c0 + c1 * xc + c2 * xc * xc) / 12 + c2 * h * h / 80)
        ub.append(u_)
        if moment_norm:
            mm.append((m1_, m2_))
        else:
            # M10 变异：矩归一化 h^−|α| 改 1（m̃ = h^|α|·m；W_0 公式不变）
            mm.append(([v * h for v in m1_], [v * h * h for v in m2_]))
        g_ = [F(0)] * ch["nf"]
        if not ch["periodic"]:
            g_[0] = poly1d(coef, F(0))
            g_[-1] = poly1d(coef, F(n) * h)
        gg.append(g_)
        z_ = []
        for i in range(ch["nf"]):
            s = g_[i]
            for k in range(n):
                s += ch["D"][i][k] * u_[k]
            z_.append(s)
        zz.append(z_)
    # 行 RHS
    erhs = [[F(0)] * 3 for _ in range(3)]
    L = F(n) * h
    for a in range(3):
        for b in range(3):
            pa, pb = polys[a], polys[b]
            # ∫_0^L p'_a p'_b 精确（三次被积，分胞中点式精确）
            tot = F(0)
            for i in range(n):
                xc = ch["xc"][i]
                d1a, d2a = pa[1], 2 * pa[2]
                d1b, d2b = pb[1], 2 * pb[2]
                # ∫_cell (d1a+d2a x)(d1b+d2b x) dx = h[(d1a+d2a xc)(d1b+d2b xc)] + h³ d2a d2b /12
                tot += h * (d1a + d2a * xc) * (d1b + d2b * xc) + h ** 3 * d2a * d2b / 12
            erhs[a][b] = tot
    mrhs = [[F(0)] * n for _ in range(3)]       # mrhs[bi][K] = ∫_K f = −λ p'' h
    lrhs = [[[F(0)] * n for _ in range(2)] for _ in range(3)]
    for bi, coef in enumerate(polys):
        pdd = 2 * coef[2]
        for i in range(n):
            mrhs[bi][i] = -pdd * h
            lrhs[bi][0][i] = F(0)
            lrhs[bi][1][i] = -pdd * h / 12     # ℓ_2 = h^{−2}∫f t² = f·h/12（f=−λp''）
            if not moment_norm:
                lrhs[bi][0][i] = lrhs[bi][0][i] * h
                lrhs[bi][1][i] = lrhs[bi][1][i] * h * h
    frhs = [[F(0)] * ch["nf"] for _ in range(3)]  # F̂ 行 RHS = λ p'(x_f)·n_dir
    for bi, coef in enumerate(polys):
        for i, (pos, a, b) in enumerate(ch["faces"]):
            if a is not None and b is not None:
                frhs[bi][i] = poly1d_d(coef, pos)          # n=+1
            else:
                k = b if a is None else a
                nout = F(-1) if a is None else F(1)        # 左边界外向 −1；右 +1
                frhs[bi][i] = poly1d_d(coef, pos) * nout
    return {"polys": polys, "ub": ub, "mm": mm, "z": zz, "g": gg,
            "erhs": erhs, "mrhs": mrhs, "lrhs": lrhs, "frhs": frhs}


def chain1d_unknowns(ch, moment_norm=True):
    """1D 未知量：H(f,g) f≤g 共享胞；C(f,K,a)；M(K,a≤b)。z-索引：faces + K*2+a。"""
    n, nf = ch["n"], ch["nf"]
    inc = []
    for i, (pos, a, b) in enumerate(ch["faces"]):
        s = set()
        if a is not None:
            s.add(a)
        if b is not None:
            s.add(b)
        inc.append(s)
    unk = []
    for f in range(nf):
        for g in range(f, nf):
            if f == g or (inc[f] & inc[g]):
                unk.append(("H", f, g, f, g))
    for f in range(nf):
        for K in sorted(inc[f]):
            for a in range(2):
                unk.append(("C", f, K, a, f, nf + K * 2 + a))
    for K in range(n):
        for a in range(2):
            for b in range(a, 2):
                unk.append(("M", K, a, b, nf + K * 2 + a, nf + K * 2 + b))
    return unk


def chain1d_rows(ch, data, unk, flux=False, moment_rhs_zero=False):
    rows = []
    n, nf = ch["n"], ch["nf"]
    D = ch["D"]
    for a in range(3):
        for b in range(a, 3):
            za, zb = data["z"][a], data["z"][b]
            ma, mb = data["mm"][a], data["mm"][b]
            coef = {}
            for ui, u in enumerate(unk):
                if u[0] == "H":
                    _, f, g, _, _ = u
                    v = za[f] * zb[f] if f == g else za[f] * zb[g] + za[g] * zb[f]
                elif u[0] == "C":
                    _, f, K, al, _, _ = u
                    v = za[f] * mb[al][K] + ma[al][K] * zb[f]
                else:
                    _, K, al, bt, _, _ = u
                    v = (ma[al][K] * mb[al][K] if al == bt
                         else ma[al][K] * mb[bt][K] + ma[bt][K] * mb[al][K])
                if v != 0:
                    coef[ui] = v
            rows.append((coef, data["erhs"][a][b], "energy", (a, b)))
    for K in range(n):
        for b in range(3):
            zb, mb = data["z"][b], data["mm"][b]
            coef = {}
            for ui, u in enumerate(unk):
                if u[0] == "H":
                    _, f, g, _, _ = u
                    v = D[f][K] * (zb[f] if f == g else zb[g]) + \
                        (D[g][K] * zb[f] if g != f else 0)
                elif u[0] == "C":
                    _, f, Kp, al, _, _ = u
                    v = D[f][K] * mb[al][Kp]
                else:
                    continue
                if v != 0:
                    coef[ui] = coef.get(ui, 0) + v
            rows.append((coef, data["mrhs"][b][K], "mean", (K, b)))
    for K in range(n):
        for al in range(2):
            for b in range(3):
                zb, mb = data["z"][b], data["mm"][b]
                coef = {}
                for ui, u in enumerate(unk):
                    if u[0] == "C":
                        _, f, Kp, alp, _, _ = u
                        if Kp == K and alp == al:
                            coef[ui] = zb[f]
                    elif u[0] == "M":
                        _, Kp, a1, a2, _, _ = u
                        if Kp != K:
                            continue
                        if a1 == a2 == al:
                            coef[ui] = mb[al][K]
                        elif a1 == al:
                            coef[ui] = mb[a2][K]
                        elif a2 == al:
                            coef[ui] = mb[a1][K]
                rhs = 0 if moment_rhs_zero else data["lrhs"][b][al][K]
                rows.append((coef, rhs, "moment", (K, al, b)))
    if flux:
        for f in range(nf):
            for b in range(3):
                zb, mb = data["z"][b], data["mm"][b]
                coef = {}
                for ui, u in enumerate(unk):
                    if u[0] == "H":
                        _, f1, g1, _, _ = u
                        if f1 == f:
                            coef[ui] = zb[g1]
                        elif g1 == f:
                            coef[ui] = zb[f1]
                    elif u[0] == "C":
                        _, f1, K, al, _, _ = u
                        if f1 == f:
                            coef[ui] = mb[al][K]
                rows.append((coef, data["frhs"][b][f], "flux", (f, b)))
    return rows


def chain1d_w0(ch, homogenized=False):
    n, nf, h = ch["n"], ch["nf"], ch["h"]
    F = ch["F"]
    h0 = [F(1) / h] * nf                      # λ^h |σ|/d_σ = 1/h（1D：|σ|=1, d=h；边界 d=2·h/2=h）
    if homogenized:
        h0 = [F(1)] * nf
    m0 = [h ** 3] * (2 * n)                   # λ|K|h_K² = h·h²
    return h0 + m0


def chain1d_solve_exact(ch, data, unk, rows, w0z):
    """精确 KKT 最小距离解（sympy），返回 W（sympy Matrix，nz=nf+2n）"""
    import sympy as sp
    nu = len(unk)
    nz = ch["nf"] + 2 * ch["n"]
    d = [sp.Rational(1, 1) / (sp.nsimplify(w0z[u[-2]]) * sp.nsimplify(w0z[u[-1]])) for u in unk]
    nrow = len(rows)
    M = sp.zeros(nu + nrow, nu + nrow)
    b = sp.zeros(nu + nrow, 1)
    for ui in range(nu):
        M[ui, ui] = d[ui]
        if unk[ui][-2] == unk[ui][-1]:
            b[ui] = d[ui] * sp.nsimplify(w0z[unk[ui][-2]])
    for r, (coef, val, *_t) in enumerate(rows):
        for ui, v in coef.items():
            vv = sp.nsimplify(v)
            M[nu + r, ui] += vv
            M[ui, nu + r] += vv
        b[nu + r] = sp.nsimplify(val)
    try:
        sol, nulls = M.gauss_jordan_solve(b)
    except ValueError:
        return None
    sol = sol[:, 0]

    def mat_from(vec):
        Wm = sp.zeros(nz, nz)
        for ui, u in enumerate(unk):
            i, j = u[-2], u[-1]
            Wm[i, j] += vec[ui]
            if i != j:
                Wm[j, i] += vec[ui]
        return Wm

    W = mat_from(sol)
    nullW = []
    for t in range(nulls.shape[1]):
        try:
            nullW.append(mat_from(nulls[:, t]))
        except Exception:
            break
    return W, sol, nullW


def chain1d_G(ch):
    import sympy as sp
    n, nf = ch["n"], ch["nf"]
    G = sp.zeros(nf + 2 * n, n + 2 * n)
    for i in range(nf):
        for k in range(n):
            G[i, k] = sp.nsimplify(ch["D"][i][k])
    for k in range(2 * n):
        G[nf + k, n + k] = 1
    return G


# ==========================================================================
# G1 —— P1 面局部分解（sympy/ℚ 精确；变异先行）
# ==========================================================================
def g1():
    import sympy as sp
    from fractions import Fraction as Frac
    print("=" * 78)
    print("G1 · P1 面局部分解（精确有理；M3/M4/M5 变异先行）")
    print("=" * 78)

    # ---------- (a) 1D Dirichlet 3 胞，符号 W（S_min 支撑） ----------
    u = list(sp.symbols("u0:3"))
    g0, g3 = sp.symbols("g0 g3")
    ms = list(sp.symbols("mm0:6"))          # m[K*2+a]
    D = [[0] * 3 for _ in range(4)]
    D[0][0] = -1
    D[1][0], D[1][1] = -1, 1
    D[2][1], D[2][2] = -1, 1
    D[3][2] = -1
    zface = [g0 + sum(D[f][k] * u[k] for k in range(3)) if f == 0 else
             (g3 + sum(D[f][k] * u[k] for k in range(3)) if f == 3 else
              sum(D[f][k] * u[k] for k in range(3))) for f in range(4)]
    z = zface + ms
    nz = 10
    # S_min 支撑：H 共享胞对、C 面-邻胞矩、M 逐胞 2×2
    inc = [{0}, {0, 1}, {1, 2}, {2}]
    supp = set()
    for f in range(4):
        for g in range(f, 4):
            if f == g or (inc[f] & inc[g]):
                supp.add((f, g))
    for f in range(4):
        for K in inc[f]:
            for a in range(2):
                supp.add((f, 4 + K * 2 + a))
    for K in range(3):
        for a in range(2):
            for b in range(a, 2):
                supp.add((4 + K * 2 + a, 4 + K * 2 + b))
    wsym = {}
    for (i, j) in supp:
        wsym[(i, j)] = sp.Symbol(f"w_{i}_{j}")
    W = sp.zeros(nz, nz)
    for (i, j), s in wsym.items():
        W[i, j] = s
        W[j, i] = s
    zv = sp.Matrix(z)
    E = (sp.Rational(1, 2) * (zv.T * W * zv)[0]).expand()
    phi = W * zv
    r = sp.Matrix([sp.diff(E, ui) for ui in u])

    # ---- 变异先行 ----
    # M3：边界符号翻转 z_∂ = ū_K − ĝ（D'[0,0]=+1, g→−g）；分解仍用合同 D、R=−F̂
    zflip = list(z)
    zflip[0] = u[0] - g0
    zv_f = sp.Matrix(zflip)
    E_f = (sp.Rational(1, 2) * (zv_f.T * W * zv_f)[0]).expand()
    phi_f = W * zv_f
    r_f = sp.Matrix([sp.diff(E_f, ui) for ui in u])
    DTf_f = sp.Matrix([sum(D[f][k] * phi_f[f] for f in range(4)) for k in range(3)])
    res_m3 = [sp.simplify(r_f[k] - DTf_f[k]) for k in range(3)]
    bad_m3 = [k for k in range(3) if res_m3[k] != 0]
    mutlog(f"M3 边界符号翻转（z_∂=ū_K−ĝ）：r−D^TF̂ ≠ 0 于胞 {bad_m3}，值 {[str(res_m3[k]) for k in bad_m3]}")
    record("M3-mutation", "1D 3胞 边界符号翻转", "r−D^T F̂（边界胞）",
           f"胞 {bad_m3}: {[str(res_m3[k]) for k in bad_m3]}", "≠0（必须红）",
           "red" if bad_m3 else "green")

    # M4/M5：ℚ 精确复现（p=x²，n=3 Dirichlet）——M4 ĝ 双计入荷载；M5 丢 ĝ
    ch = chain1d(3, Frac(1, 3), periodic=False, exact=True)
    data = chain1d_data(ch)
    unk = chain1d_unknowns(ch)
    rows = chain1d_rows(ch, data, unk, flux=False)   # 强制行组 R_a+R_b（通量行另行测可行）
    w0z = chain1d_w0(ch)
    solved = chain1d_solve_exact(ch, data, unk, rows, w0z)
    if solved is None:
        record("P1-repro-baseline", "1D 3胞 p=x²（ℚ）", "强制行组可行（M4/M5 基线）", "不可行（Farkas）",
               "可行", "red")
        record("M4-mutation", "1D 3胞 ĝ 双计", "max|x−x_p|", "blocked（基线不可行）",
               "≠0（必须红）", "n.a.")
        record("M5-mutation", "1D 3胞 丢 ĝ", "max|x−x_p|", "blocked（基线不可行）",
               "≠0（必须红）", "n.a.")
    else:
        Wq, _, _ = solved
        Gq = chain1d_G(ch)
        Aq = Gq.T * Wq * Gq
        bi = 2                                   # p = x²
        x_ex = sp.Matrix([data["ub"][bi][k] for k in range(3)] +
                         [data["mm"][bi][a][k] for k in range(3) for a in range(2)])
        load = sp.Matrix([data["mrhs"][bi][k] for k in range(3)] +
                         [data["lrhs"][bi][a][k] for k in range(3) for a in range(2)])
        gv = sp.Matrix([data["g"][bi][f] for f in range(ch["nf"])] + [0] * 6)
        rhs = load - Gq.T * Wq * gv
        xsol = Aq.LUsolve(rhs)
        err0 = max(abs(xsol[i] - x_ex[i]) for i in range(9))
        record("P1-repro-baseline", "1D 3胞 p=x²（ℚ）", "max|x−x_p|（M4/M5 变异基线须绿）",
               err0, "0（ℚ 精确）", "green" if err0 == 0 else "red")
        # M4：ĝ 双计（进 z 又进荷载）：边界胞 b += ĝ_σ
        load4 = sp.Matrix(load)
        load4[0] += data["g"][bi][0]
        load4[2] += data["g"][bi][3]
        rhs4 = load4 - Gq.T * Wq * gv
        xsol4 = Aq.LUsolve(rhs4)
        err4 = max(abs(xsol4[i] - x_ex[i]) for i in range(9))
        mutlog(f"M4 ĝ 双计（进 z 又进 b/ℓ）：复现误差 {err4}（基线 0）")
        record("M4-mutation", "1D 3胞 ĝ 双计", "max|x−x_p|", err4, "≠0（必须红）",
               "red" if err4 != 0 else "green")
        # M5：丢 ĝ（边界行用 ū_K，z 无 ĝ）
        gv0 = sp.zeros(9, 1)
        rhs5 = load - Gq.T * Wq * gv0
        xsol5 = Aq.LUsolve(rhs5)
        err5 = max(abs(xsol5[i] - x_ex[i]) for i in range(9))
        mutlog(f"M5 丢 ĝ（边界行 z_∂=−ū_K）：复现误差 {err5}（基线 0）")
        record("M5-mutation", "1D 3胞 丢 ĝ", "max|x−x_p|", err5, "≠0（必须红）",
               "red" if err5 != 0 else "green")

    # ---- 断言（变异已红） ----
    chain_ok = all(sp.simplify(r[k] - (D[0][k] * phi[0] + D[1][k] * phi[1] +
                                       D[2][k] * phi[2] + D[3][k] * phi[3])) == 0
                   for k in range(3))
    record("P1-chain-rule", "1D Dirichlet 3胞 符号W", "r = D^T F̂（逐字）",
           0 if chain_ok else "FAIL", "0（sympy 精确）", "green" if chain_ok else "red")
    # 面局部单值：F̂_f = (W z)_f 的支撑 ⊆ patch(f)（含矩分量）——在 z 全坐标上查 W 支撑
    locality_ok = True
    loc_detail = []
    Zs = list(sp.symbols(f"Z0:{nz}"))
    phiZ = W * sp.Matrix(Zs)
    for f in range(4):
        patch_f = set([f]) | {g for g in range(4) if inc[f] & inc[g]}
        for tau in range(4):
            d = sp.simplify(sp.diff(phiZ[f], Zs[tau]))
            if d != 0 and tau not in patch_f:
                locality_ok = False
                loc_detail.append((f, tau))
        for K in range(3):
            for a in range(2):
                idx = 4 + K * 2 + a
                d = sp.simplify(sp.diff(phiZ[f], Zs[idx]))
                if d != 0 and K not in inc[f]:
                    locality_ok = False
                    loc_detail.append((f, ("m", K, a)))
    record("P1-face-local", "1D 3胞 F̂ 面局部单值", "Jacobian 非零支撑 ⊆ patch(σ)",
           0 if locality_ok else f"越界 {loc_detail}", "0（sympy 精确）",
           "green" if locality_ok else "red")
    # 两端反号（D 行系数恒等）+ 边界单侧
    anti_ok = (D[1][0] == -1 and D[1][1] == 1 and D[2][1] == -1 and D[2][2] == 1)
    one_sided = (D[0][0] == -1 and all(D[0][k] == 0 for k in (1, 2))
                 and D[3][2] == -1 and all(D[3][k] == 0 for k in (0, 1)))
    record("P1-antisym", "1D 内部面两端反号", "D 行系数 (−1,+1)", 0 if anti_ok else "FAIL",
           "0", "green" if anti_ok else "red")
    record("P1-boundary-one-sided", "1D 边界面单侧", "D 边界行只进 K 行，R_σ=−F̂_σ",
           0 if one_sided else "FAIL", "0", "green" if one_sided else "red")
    # 全局平衡：1^T r = Σ_∂ R_σ = −(F̂_0+F̂_3)
    bal = sp.simplify(sum(r) + phi[0] + phi[3])
    record("P1-global-balance", "1D 3胞 Dirichlet", "1^T r − Σ_∂ R_σ", bal,
           "0（sympy 精确）", "green" if bal == 0 else "red")

    # ---------- (b) 2D 2×2 周期 ℚ 随机 W（S_min），3 trial ----------
    def patch2d(nx, ny, periodic, gfaces=()):
        """返回 (D, faces, inc)：D[f][k] Fraction。gfaces：Dirichlet 面 id 集。"""
        cidx = lambda i, j: i * ny + j
        faces = []
        for i in range(nx):
            for j in range(ny):
                faces.append((("x", i, j), cidx((i - 1) % nx, j) if periodic or i > 0 else None,
                              cidx(i, j)))
                faces.append((("y", i, j), cidx(i, (j - 1) % ny) if periodic or j > 0 else None,
                              cidx(i, j)))
        if not periodic:
            for j in range(ny):
                faces.append((("xb", nx, j), cidx(nx - 1, j), None))
            for i in range(nx):
                faces.append((("yb", i, ny), cidx(i, ny - 1), None))
        nf = len(faces)
        nc = nx * ny
        Dm = [[Frac(0)] * nc for _ in range(nf)]
        inc = []
        for f, (tag, a, b) in enumerate(faces):
            s = set()
            if tag[0] in "xy" and a is not None and tag[1] < (nx if tag[0] == "x" else ny):
                pass
            if a is not None and b is not None:
                Dm[f][a] = Frac(-1)
                Dm[f][b] = Frac(1)
                s = {a, b}
            else:
                k = b if a is None else a
                Dm[f][k] = Frac(-1)
                s = {k}
            inc.append(s)
        return Dm, faces, inc, nc, nf

    import random
    random.seed(20260614)
    for trial, (per, ncell_x, gface) in enumerate([(True, 2, None), (True, 2, None),
                                                   (False, 2, 0)]):
        Dm, faces, inc, nc, nf = patch2d(2, 2, per)
        nzc = nf + nc * NM
        supp = set()
        for f in range(nf):
            for g in range(f, nf):
                if f == g or (inc[f] & inc[g]):
                    supp.add((f, g))
        for f in range(nf):
            for K in inc[f]:
                for a in range(NM):
                    supp.add((f, nf + K * NM + a))
        for K in range(nc):
            for a in range(NM):
                for b in range(a, NM):
                    supp.add((nf + K * NM + a, nf + K * NM + b))
        Wv = np.zeros((nzc, nzc), dtype=object)
        for (i, j) in supp:
            val = Frac(random.randint(-6, 6), random.randint(1, 5))
            Wv[i, j] = Wv[j, i] = val
        uu = [Frac(random.randint(-4, 4), random.randint(1, 3)) for _ in range(nc)]
        mmv = [Frac(random.randint(-3, 3), random.randint(1, 3)) for _ in range(nc * NM)]
        gv = [Frac(0)] * nf
        if gface is not None:
            gv[gface] = Frac(2, 3)
        zf = [gv[f] + sum(Dm[f][k] * uu[k] for k in range(nc)) for f in range(nf)]
        zfull = zf + mmv
        phi2 = [sum(Wv[i, j] * zfull[j] for j in range(nzc)) for i in range(nzc)]
        # r = ∇_{ū}E：E=½zᵀWz 对 u 求导（精确链式，手动展开验证用 sympy diff 于 E 表达式）
        E2 = sum(sp.Rational(1, 2) * zfull[i] * Wv[i, j] * zfull[j]
                 for i in range(nzc) for j in range(nzc))
        E2 = sp.nsimplify(E2)
        us = sp.symbols(f"u0:{nc}")
        zf_s = [sp.nsimplify(gv[f]) + sum(Dm[f][k] * us[k] for k in range(nc)) for f in range(nf)]
        zfull_s = zf_s + [sp.nsimplify(mmv[t]) for t in range(nc * NM)]
        E2s = sum(sp.Rational(1, 2) * zfull_s[i] * sp.nsimplify(Wv[i, j]) * zfull_s[j]
                  for i in range(nzc) for j in range(nzc))
        r2 = [sp.diff(E2s, us[k]) for k in range(nc)]
        subs = {us[k]: uu[k] for k in range(nc)}
        r2 = [sp.nsimplify(r2[k].subs(subs)) for k in range(nc)]   # 与数值 F̂ 同口径：代入 u
        Fhat = phi2[:nf]
        DTf = [sum(Dm[f][k] * Fhat[f] for f in range(nf)) for k in range(nc)]
        resid = [sp.simplify(r2[k] - sp.nsimplify(DTf[k])) for k in range(nc)]
        ok = all(x == 0 for x in resid)
        tagp = f"2D 2×2 {'周期' if per else '单Dirichlet边'} ℚW trial{trial}"
        record("P1-decomposition", tagp, "max|r−D^T F̂|", 0 if ok else resid,
               "0（ℚ 精确）", "green" if ok else "red")
        if not per:
            bal2 = sp.simplify(sum(r2) + sum(Fhat[f] for f in range(nf)
                                             if len(inc[f]) == 1))
            record("P1-global-balance", tagp, "1^T r − Σ_{∂} R_σ", bal2,
                   "0（ℚ 精确）", "green" if bal2 == 0 else "red")
            # 边界单侧：边界面 f 只进其唯一邻胞的行（D 行结构）
            one_ok = all(all(Dm[f][k] == 0 for k in range(nc) if k not in inc[f])
                         for f in range(nf) if len(inc[f]) == 1)
            record("P1-boundary-one-sided", tagp, "边界 D 行单侧（只进 K）", 0 if one_ok else "FAIL",
                   "0", "green" if one_ok else "red")
        # 周期 1^T r = 0
        if per:
            cons = sp.simplify(sum(r2))
            record("P1-conservation", tagp, "Σ_K r_K（周期恒等）", cons, "0（ℚ 精确）",
                   "green" if cons == 0 else "red")
    print("G1 done.\n")


# ==========================================================================
# 精确行解（DomainMatrix rref：行可行 + 特解 + 零空间 → 最小距离）
# ==========================================================================
def exact_rows_solve(unk, rows, w0z, nz):
    """精确求解 min-distance 可行解。返回 dict(feasible, W, null_dim, row_resid)。"""
    import sympy as sp
    from sympy.polys.matrices import DomainMatrix
    # 去平凡行
    eff = [(c, v) for (c, v, *_t) in rows if c]
    nu = len(unk)
    m = len(eff)
    aug = sp.zeros(m, nu + 1)
    for r, (coef, val) in enumerate(eff):
        for ui, v in coef.items():
            aug[r, ui] += sp.nsimplify(v)
        aug[r, nu] = sp.nsimplify(val)
    Dm = DomainMatrix.from_Matrix(aug).convert_to(sp.QQ)
    rref, pivots = Dm.rref()
    R = rref.to_Matrix()
    piv = set(pivots)
    if nu in piv:
        return {"feasible": False, "W": None, "null_dim": None, "row_resid": float("inf")}
    rank = len([p for p in pivots if p < nu])
    # rref 每行主元唯一：主元列 p ⇒ x_p[p] = 该行增广值
    wp = sp.zeros(nu, 1)
    row_piv = {}
    for r in range(m):
        pp = None
        for p in pivots:
            if p < nu and R[r, p] == 1:
                pp = p
                break
        if pp is not None:
            row_piv[r] = pp
            wp[pp] = R[r, nu]
    free = [j for j in range(nu) if j not in piv]
    nulls = []
    for fj in free:
        v = sp.zeros(nu, 1)
        v[fj] = 1
        for r, pp in row_piv.items():
            if R[r, fj] != 0:
                v[pp] = -R[r, fj]
        nulls.append(v)
    # 最小距离投影（D 度量）：w* = w_p + N(NᵀDN)^{-1}NᵀD(w0−w_p)
    d = [sp.Rational(1) / (sp.nsimplify(w0z[u[-2]]) * sp.nsimplify(w0z[u[-1]])) for u in unk]
    w0 = sp.zeros(nu, 1)
    for ui, u in enumerate(unk):
        if u[-2] == u[-1]:
            w0[ui] = sp.nsimplify(w0z[u[-2]])
    if nulls:
        N = sp.Matrix.hstack(*nulls)
        Dt = sp.diag(*d)
        M2 = N.T * Dt * N
        rhs2 = N.T * Dt * (w0 - wp)
        try:
            coef2 = M2.LUsolve(rhs2)
            wstar = wp + N * coef2
        except Exception:
            wstar = wp
    else:
        wstar = wp
    W = sp.zeros(nz, nz)
    for ui, u in enumerate(unk):
        i, j = u[-2], u[-1]
        W[i, j] += wstar[ui]
        if i != j:
            W[j, i] += wstar[ui]
    # 行残差回验
    resid = sp.Integer(0)
    for (coef, val) in eff:
        s = sum(sp.nsimplify(v) * wstar[ui] for ui, v in coef.items())
        resid = max(resid, abs(sp.simplify(s - sp.nsimplify(val))))
    return {"feasible": True, "W": W, "null_dim": len(free), "row_resid": resid}


def exact_pd_check(W):
    """Sylvester：全部顺序主子式 > 0（精确）"""
    import sympy as sp
    n = W.shape[0]
    for k in range(1, n + 1):
        if W[:k, :k].det() <= 0:
            return False
    return True


def exact_nullity(A):
    import sympy as sp
    from sympy.polys.matrices import DomainMatrix
    n = A.shape[0]
    Dm = DomainMatrix.from_Matrix(A).convert_to(sp.QQ)
    _r, pivots = Dm.rref()
    return n - len(pivots)


# ==========================================================================
# 通用谱（1D/2D 共用）
# ==========================================================================
def stab_generic(Dm, W, w0z, nm, periodic):
    import scipy.linalg as sla
    Dm = np.asarray(Dm, float)
    nf, nc = Dm.shape
    nz = nf + nc * nm
    nx = nc + nc * nm
    G = np.zeros((nz, nx))
    G[:nf, :nc] = Dm
    G[nf:, nc:] = np.eye(nc * nm)
    A_h = G.T @ W @ G
    A_ref = G.T @ np.diag(w0z) @ G
    if periodic:
        e = np.zeros(nx)
        e[:nc] = 1.0
        Q, _ = np.linalg.qr(np.eye(nx) - np.outer(e, e) / (e @ e))
        U = Q[:, 1:]
        Ah = U.T @ A_h @ U
        Ar = U.T @ A_ref @ U
    else:
        Ah, Ar = A_h, A_ref
    try:
        ev = sla.eigh((Ah + Ah.T) / 2, (Ar + Ar.T) / 2, eigvals_only=True)
        lower = float(ev.min())
    except Exception:
        lower = float("nan")
    bare = float(np.linalg.eigvalsh((A_h + A_h.T) / 2).min())
    return lower, bare


def slope_of(hs, vals):
    """log(vals) vs log(h) 最小二乘斜率（vals ~ h^p ⇒ 返回 p）"""
    x = np.log(np.asarray(hs, float))
    y = np.log(np.asarray(vals, float))
    ok = np.isfinite(y)
    if ok.sum() < 2:
        return float("nan")
    p = np.polyfit(x[ok], y[ok], 1)[0]
    return float(p)


# ==========================================================================
# G2 —— 核 / 谱 / 均匀稳定证书
# ==========================================================================
def g2():
    from fractions import Fraction as Frac
    print("=" * 78)
    print("G2 · 核/谱/均匀稳定（精确秩 + 广义特征值，禁裸 λ_min 作判据）")
    print("=" * 78)

    # ---------- (a) 1D 3胞 Dirichlet 精确 ----------
    ch = chain1d(3, Frac(1, 3), periodic=False, exact=True)
    data = chain1d_data(ch)
    unk = chain1d_unknowns(ch)
    rows = chain1d_rows(ch, data, unk, flux=False)
    w0z = chain1d_w0(ch)
    solved = chain1d_solve_exact(ch, data, unk, rows, w0z)
    Wq, sol, nullW = solved
    Gq = chain1d_G(ch)
    Aq = Gq.T * Wq * Gq
    nullity = exact_nullity(Aq)
    record("P2-kernel", "1D 3胞 Dirichlet（ℚ）", "nullity(A_h)", nullity, "=0（Dirichlet）",
           "green" if nullity == 0 else "red")
    pd = exact_pd_check(Wq)
    record("P2-W-positive", "1D 3胞 Dirichlet（ℚ）", "W_h ≻ 0（Sylvester 精确）", pd, "True",
           "green" if pd else "red")
    # 通量行可行（1D，P2 层级）
    rowsf = chain1d_rows(ch, data, unk, flux=True)
    solvedf = chain1d_solve_exact(ch, data, unk, rowsf, w0z)
    record("P3c-flux-feasible", "1D 3胞 Dirichlet（ℚ）", "R_a+R_b+R_c(P2) 可行",
           "可行" if solvedf else "不可行（Farkas）", "如实报告", "n.a.")
    if solvedf:
        Wf, _, _ = solvedf
        nullityf = exact_nullity(chain1d_G(ch).T * Wf * chain1d_G(ch))
        record("P2-kernel", "1D 3胞 Dirichlet+通量行（ℚ）", "nullity(A_h)", nullityf,
               "=0", "green" if nullityf == 0 else "red")

    # ---------- (b) 2D 2×2 周期 / 2×2 Dirichlet 精确 ----------
    def patch2d_exact_data(nx, ny, periodic, hx=spR(1), hy=spR(1)):
        import sympy as sp
        xs, ys = sp.symbols("x y")
        cidx = lambda i, j: i * ny + j
        faces, inc = [], []
        for i in range(nx):
            for j in range(ny):
                if periodic or i > 0:
                    faces.append((cidx((i - 1) % nx, j), cidx(i, j)))
                    inc.append({cidx((i - 1) % nx, j), cidx(i, j)})
                else:
                    faces.append((None, cidx(i, j)))
                    inc.append({cidx(i, j)})
                if periodic or j > 0:
                    faces.append((cidx(i, (j - 1) % ny), cidx(i, j)))
                    inc.append({cidx(i, (j - 1) % ny), cidx(i, j)})
                else:
                    faces.append((None, cidx(i, j)))
                    inc.append({cidx(i, j)})
        if not periodic:
            for j in range(ny):
                faces.append((cidx(nx - 1, j), None))
                inc.append({cidx(nx - 1, j)})
            for i in range(nx):
                faces.append((cidx(i, ny - 1), None))
                inc.append({cidx(i, ny - 1)})
        nf, nc = len(faces), nx * ny
        D = sp.zeros(nf, nc)
        for f, (a, b) in enumerate(faces):
            if a is not None and b is not None:
                D[f, a] = -1
                D[f, b] = 1
            else:
                k = b if a is None else a
                D[f, k] = -1
        # 胞几何：[i*hx,(i+1)*hx]×[j*hy,(j+1)*hy]
        def cell_integr(k, fn):
            i, j = k // ny, k % ny
            return sp.integrate(sp.integrate(fn, (xs, i * hx, (i + 1) * hx)),
                                (ys, j * hy, (j + 1) * hy))
        hK = [sp.sqrt(hx * hy)] * nc
        area = [hx * hy] * nc
        cent = [((i + sp.Rational(1, 2)) * hx, (j + sp.Rational(1, 2)) * hy)
                for i in range(nx) for j in range(ny)]
        ub = [[None] * nc for _ in range(NB)]
        mm = [[[None] * nc for _ in range(NM)] for _ in range(NB)]
        for bi, (a, b) in enumerate(MONOS):
            p = xs ** a * ys ** b
            for k in range(nc):
                ub[bi][k] = sp.simplify(cell_integr(k, p) / (hx * hy))
                cx, cy = cent[k]
                for ia, (al0, al1) in enumerate(MOMS):
                    fac = hK[k] ** (-(al0 + al1))
                    mm[bi][ia][k] = sp.simplify(
                        fac * cell_integr(k, p * (xs - cx) ** al0 * (ys - cy) ** al1) / (hx * hy))
        # z、行 RHS
        zlist, mlist = [], []
        for bi in range(NB):
            z = [sum(D[f, k] * ub[bi][k] for k in range(nc)) for f in range(nf)]
            zlist.append(z)
            mlist.append([[mm[bi][ia][k] for ia in range(NM)] for k in range(nc)])
        erhs = [[None] * NB for _ in range(NB)]
        for a1 in range(NB):
            for b1 in range(a1, NB):
                ma, mb = MONOS[a1], MONOS[b1]
                gprod = (sp.diff(xs ** ma[0] * ys ** ma[1], xs) * sp.diff(xs ** mb[0] * ys ** mb[1], xs)
                         + sp.diff(xs ** ma[0] * ys ** ma[1], ys) * sp.diff(xs ** mb[0] * ys ** mb[1], ys))
                tot = sum(cell_integr(k, gprod) for k in range(nc))
                erhs[a1][b1] = erhs[b1][a1] = sp.simplify(tot)
        mrhs = [[None] * nc for _ in range(NB)]
        lrhs = [[[None] * nc for _ in range(NM)] for _ in range(NB)]
        for bi, (a1, b1) in enumerate(MONOS):
            lap = (a1 * (a1 - 1) * xs ** (a1 - 2) * ys ** b1 if a1 >= 2 else 0) + \
                  (b1 * (b1 - 1) * xs ** a1 * ys ** (b1 - 2) if b1 >= 2 else 0)
            fsrc = -lap
            for k in range(nc):
                mrhs[bi][k] = sp.simplify(cell_integr(k, fsrc))
                cx, cy = cent[k]
                for ia, (al0, al1) in enumerate(MOMS):
                    lrhs[bi][ia][k] = sp.simplify(
                        hK[k] ** (-(al0 + al1)) * cell_integr(k, fsrc * (xs - cx) ** al0 * (ys - cy) ** al1))
        w0z = [None] * (nf + nc * NM)
        for f, (a, b) in enumerate(faces):
            w0z[f] = sp.Rational(1) / hx if a is not None and b is not None else sp.Rational(1, 2) / (hx / 2)
        for k in range(nc):
            for ia in range(NM):
                w0z[nf + k * NM + ia] = hx * hy * hx * hy / (hx * hy) * sp.Rational(1) * (hx * hy)
        # W_0：H0=|σ|/d_σ（2D Cartesian：内部 |σ|=hy? 不——1D 读法按 probe_core：λ^h|σ|/d_σ）
        # Cartesian 方格：内部面 |σ|=h、d=h ⇒ 1；边界 d=2·h/2=h ⇒ 1。矩：|K|h_K²=h²·h²=h⁴
        for f in range(nf):
            w0z[f] = sp.Rational(1)
        for k in range(nc):
            for ia in range(NM):
                w0z[nf + k * NM + ia] = (hx * hy) * (hx * hy)
        return D, faces, inc, nf, nc, zlist, mlist, erhs, mrhs, lrhs, w0z

    def spR(a, b=1):
        import sympy as sp
        return sp.Rational(a, b)

    for tag, (per, dim) in [("2D 2×2 周期（ℚ）", (True, 2)), ("2D 2×2 Dirichlet（ℚ）", (False, 2))]:
        import sympy as sp
        D2, faces2, inc2, nf2, nc2, zlist, mlist, erhs, mrhs, lrhs, w0z = \
            patch2d_exact_data(2, 2, per, spR(1), spR(1))
        # 伪 mesh 对象给 build_rows
        class _M:
            pass
        msh = _M()
        msh.D = np.array([[float(D2[f, k]) for k in range(nc2)] for f in range(nf2)])
        # build_rows 走 float——精确版直接用对象数组重建行
        # 这里用 float 行构建 + 精确回验：先 float KKT 得候选，再精确行残差判可行
        # （精确行解在 exact_rows_solve 走 DomainMatrix；z/m/rhs 需 Python 标量）
        msh.nf, msh.nc, msh.incident = nf2, nc2, [set(s) for s in inc2]
        zl = [np.array([zlist[b][f] for f in range(nf2)], dtype=object) for b in range(NB)]
        ml = [np.array([[mlist[b][k][a] for a in range(NM)] for k in range(nc2)], dtype=object)
              for b in range(NB)]
        erh = np.array([[erhs[a][b] for b in range(NB)] for a in range(NB)], dtype=object)
        mrh = np.array([[mrhs[b][k] for k in range(nc2)] for b in range(NB)], dtype=object)
        lrh = np.array([[[lrhs[b][a][k] for k in range(nc2)] for a in range(NM)] for b in range(NB)],
                       dtype=object)
        unk2, rows2 = build_rows(msh, zl, ml, erh, mrh, lrh, frhs=None)
        res = exact_rows_solve(unk2, rows2, w0z, nf2 + nc2 * NM)
        if not res["feasible"]:
            record("P2-kernel", tag, "强制行组可行", "不可行（Farkas）", "可行", "red")
            continue
        record("P2-kernel", tag, "强制行组精确可行（行残差）", res["row_resid"], "0（ℚ）",
               "green" if res["row_resid"] == 0 else "red")
        W2 = res["W"]
        G2m = sp.zeros(nf2 + nc2 * NM, nc2 + nc2 * NM)
        for f in range(nf2):
            for k in range(nc2):
                G2m[f, k] = D2[f, k]
        for k in range(nc2 * NM):
            G2m[nf2 + k, nc2 + k] = 1
        A2 = G2m.T * W2 * G2m
        null2 = exact_nullity(A2)
        expect = 1 if per else 0
        record("P2-kernel", tag, f"nullity(A_h)（ℚ 精确秩；期望 {expect}）", null2,
               f"={expect}", "green" if null2 == expect else "red")
        if per and null2 == 1:
            evec = sp.zeros(nc2 + nc2 * NM, 1)
            for k in range(nc2):
                evec[k] = 1
            ker_ok = all(sp.simplify(t) == 0 for t in A2 * evec)
            record("P2-kernel", tag, "ker A_h = span{常数模}", 0 if ker_ok else "FAIL",
                   "0（A·1=0 且 nullity=1）", "green" if ker_ok else "red")
        pd2 = exact_pd_check(W2)
        record("P2-W-positive", tag, "W_h ≻ 0（Sylvester 精确）", pd2, "True",
               "green" if pd2 else "red")
        record("P2-kernel", tag, "行组零空间维数（设计自由度）", res["null_dim"], "如实记账", "n.a.")


# ==========================================================================
# 2D 数值设计辅助
# ==========================================================================
def design_2d(mesh, flux_nb=None, moment_rhs_zero=False, homogenized=False):
    ub, mm, z, gz = mesh.basis_data()
    erhs, mrhs, lrhs, frhs = mesh.row_rhs()
    zlist = [z[b] for b in range(NB)]
    mlist = [mm[b] for b in range(NB)]
    use_flux = flux_nb is not None
    unk, rows = build_rows(mesh, zlist, mlist, erhs, mrhs, lrhs,
                           frhs=frhs if use_flux else None,
                           moment_rhs_zero=moment_rhs_zero,
                           flux_nb=flux_nb)
    w0z = mesh.wref_diag()
    if homogenized:
        w0z = np.ones_like(w0z)
    vec, W, _ = kkt_min_distance(rows, unk, w0z)
    gr = group_residuals(rows, vec)
    return {"unk": unk, "rows": rows, "W": W, "w0z": w0z, "gr": gr,
            "zlist": zlist, "mlist": mlist, "gz": gz, "ub": ub, "mm": mm,
            "erhs": erhs, "mrhs": mrhs, "lrhs": lrhs, "frhs": frhs}


def solve_discrete(Dm, nm, W, load, gvec):
    Dm = np.asarray(Dm, float)
    nf, nc = Dm.shape
    nz, nx = nf + nc * nm, nc + nc * nm
    G = np.zeros((nz, nx))
    G[:nf, :nc] = Dm
    G[nf:, nc:] = np.eye(nc * nm)
    A = G.T @ W @ G
    gfull = np.zeros(nz)
    gfull[:nf] = gvec
    rhs = load - G.T @ (W @ gfull)
    x, *_ = np.linalg.lstsq(A, rhs, rcond=None)
    return x, A


def chain1d_solve_float(ch, data, unk, rows, w0z):
    nu = len(unk)
    A, rhs = rows_to_system(rows, nu)
    d = np.array([1.0 / (float(w0z[u[-2]]) * float(w0z[u[-1]])) for u in unk])
    nrow = A.shape[0]
    KKT = np.zeros((nu + nrow, nu + nrow))
    KKT[:nu, :nu] = np.diag(d)
    KKT[:nu, nu:] = A.T
    KKT[nu:, :nu] = A
    rhsf = np.zeros(nu + nrow)
    for ui, u in enumerate(unk):
        if u[-2] == u[-1]:
            rhsf[ui] = d[ui] * float(w0z[u[-2]])
    rhsf[nu:] = rhs
    sol, *_ = np.linalg.lstsq(KKT, rhsf, rcond=None)
    vec = sol[:nu]
    nz = ch["nf"] + 2 * ch["n"]
    W = np.zeros((nz, nz))
    for ui, u in enumerate(unk):
        i, j = u[-2], u[-1]
        W[i, j] += vec[ui]
        if i != j:
            W[j, i] += vec[ui]
    return W, vec


def chain1d_stab(ch, W, w0z, periodic):
    n, nf = ch["n"], ch["nf"]
    Dm = np.array([[float(ch["D"][i][k]) for k in range(n)] for i in range(nf)])
    return stab_generic(Dm, W, [float(w) for w in w0z], 2, periodic)


# ==========================================================================
# G2b —— 均匀稳定证书（t*/广义下界/斜率）+ M6/M7/M10
# ==========================================================================
def g2b():
    from fractions import Fraction as Frac
    print("=" * 78)
    print("G2b · 均匀稳定证书（广义特征值下界，均值零商空间；裸 λ_min 只对照）")
    print("=" * 78)

    fam_series = []   # (tag, [h], [lower], [t_cert], [bare])

    def run_family(tag, meshes, periodic):
        hs, lows, tcs, bares = [], [], [], []
        for mesh, h in meshes:
            des = design_2d(mesh)
            tc = t_cert(des["W"], des["w0z"])
            low, bare = stab_generic(mesh.D, des["W"], des["w0z"], NM, periodic)
            gr = des["gr"]
            feas = max(gr.values()) if gr else 0.0
            hs.append(h)
            lows.append(low)
            tcs.append(tc)
            bares.append(bare)
            record("P2-stability", f"{tag} h={h:.4g}", "(A_h,A_ref) 广义下界（均值零）",
                   f"{low:.6f}", f"> {THRESH['stab_floor']}",
                   "green" if low > THRESH["stab_floor"] else "red")
            record("P2-stability", f"{tag} h={h:.4g}", "证书 t=λ_min(W_0^{-1/2}WW_0^{-1/2})",
                   f"{tc:.6f}", "> 0", "green" if tc > 0 else "red")
            record("P2-stability", f"{tag} h={h:.4g}", "裸欧氏 λ_min(A_h)（对照，禁作判据）",
                   f"{bare:.4e}", "只对照", "n.a.")
            record("P3-rows-numeric", f"{tag} h={h:.4g}", "强制行组残差（数值）",
                   f"{feas:.2e}", f"< {THRESH['numeric']}",
                   "green" if feas < THRESH["numeric"] else "red")
        p = slope_of(hs, lows)
        record("P2-stability", tag, "下界 log-log 斜率（期望 ≡ 0）", f"{p:+.4f}",
               f"|slope| < {THRESH['stab_slope']}",
               "green" if abs(p) < THRESH["stab_slope"] else "red")
        fam_series.append((tag, hs, lows, tcs, bares))
        return p

    # 1D 链（周期）n=4,8,16,32
    meshes1d = []
    for n in [4, 8, 16, 32]:
        ch = chain1d(n, 1.0 / n, periodic=True, exact=False)
        data = chain1d_data(ch)
        unk = chain1d_unknowns(ch)
        rows = chain1d_rows(ch, data, unk, flux=False)
        w0z = chain1d_w0(ch)
        W, vec = chain1d_solve_float(ch, data, unk, rows, w0z)
        meshes1d.append((ch, W, w0z))
    hs1 = [1.0 / n for n in [4, 8, 16, 32]]
    lows, tcs, bares = [], [], []
    for (ch, W, w0z), h in zip(meshes1d, hs1):
        tc = t_cert(W, np.array([float(w) for w in w0z]))
        low, bare = chain1d_stab(ch, W, w0z, True)
        lows.append(low); tcs.append(tc); bares.append(bare)
        record("P2-stability", f"1D-链-周期 h={h:.4g}", "(A_h,A_ref) 广义下界（均值零）",
               f"{low:.6f}", f"> {THRESH['stab_floor']}",
               "green" if low > THRESH["stab_floor"] else "red")
        record("P2-stability", f"1D-链-周期 h={h:.4g}", "证书 t", f"{tc:.6f}", "> 0",
               "green" if tc > 0 else "red")
        record("P2-stability", f"1D-链-周期 h={h:.4g}", "裸 λ_min（对照）", f"{bare:.4e}",
               "只对照", "n.a.")
    p1 = slope_of(hs1, lows)
    record("P2-stability", "1D-链-周期", "下界 log-log 斜率（期望 ≡ 0）", f"{p1:+.4f}",
           f"|slope| < {THRESH['stab_slope']}",
           "green" if abs(p1) < THRESH["stab_slope"] else "red")
    fam_series.append(("1D-链-周期", hs1, lows, tcs, bares))

    # 2D Cartesian 周期 2..5、Dirichlet 2..4
    run_family("2D-cart-周期", [(grid2d(n, n, periodic=True), 1.0 / n) for n in [2, 3, 4, 5]], True)
    run_family("2D-cart-Dirichlet", [(grid2d(n, n, periodic=False), 1.0 / n) for n in [2, 3, 4]], False)
    # 非正交扰动 quad 族（ε 固定形状参数，强化序列）+ 畸变响应 @4×4
    run_family("2D-pert-eps0.10", [(grid2d(n, n, perturb=0.10, periodic=True), 1.0 / n)
                                   for n in [2, 3, 4]], True)
    for eps in [0.05, 0.10, 0.15]:
        mesh = grid2d(4, 4, perturb=eps, periodic=True)
        des = design_2d(mesh)
        tc = t_cert(des["W"], des["w0z"])
        low, bare = stab_generic(mesh.D, des["W"], des["w0z"], NM, True)
        record("P2-stability", f"2D-pert-eps{eps:.2f} 4×4", "(A_h,A_ref) 广义下界",
               f"{low:.6f}", f"> {THRESH['stab_floor']}",
               "green" if low > THRESH["stab_floor"] else "red")
        record("P2-stability", f"2D-pert-eps{eps:.2f} 4×4", "证书 t", f"{tc:.6f}", "> 0",
               "green" if tc > 0 else "red")
    # 窄条应力族（aspect=4）
    run_family("2D-narrow-asp4", [(grid2d(n, n, aspect=4.0, periodic=True), 1.0 / n)
                                  for n in [2, 3, 4]], True)
    # tri 族（对角分裂）
    run_family("2D-tri-周期", [(tri_grid(n, n, periodic=True), 1.0 / n) for n in [2, 3, 4]], True)
    # 材料对比 C_Λ=2（棋盘，界面与网格对齐）
    for n in [2, 4]:
        lam = np.array([1.0 if (i + j) % 2 == 0 else 2.0
                        for i in range(n) for j in range(n)])
        mesh = grid2d(n, n, periodic=True, lam=lam)
        des = design_2d(mesh)
        tc = t_cert(des["W"], des["w0z"])
        low, bare = stab_generic(mesh.D, des["W"], des["w0z"], NM, True)
        record("P2-stability", f"2D-lam-contrast2 {n}×{n}", "(A_h,A_ref) 广义下界",
               f"{low:.6f}", f"> {THRESH['stab_floor']}",
               "green" if low > THRESH["stab_floor"] else "red")
    # 五边形单胞 patch（覆盖有限，旁记）
    meshp = pentagon_patch()
    desp = design_2d(meshp)
    gmax = max(desp["gr"].values())
    record("P3-rows-numeric", "pentagon-1cell-dir（覆盖有限，旁记）", "强制行组残差",
           f"{gmax:.2e}", f"< {THRESH['numeric']}", "green" if gmax < THRESH["numeric"] else "red",
           scope="declared-scope（五边形覆盖=单胞 patch，如实记账）")

    # ---- 两阶段 SDP（小 patch）：t* 与 min-distance 对照 ----
    for tag, mesh, periodic in [("2D-cart-周期 2×2", grid2d(2, 2, periodic=True), True),
                                ("2D-cart-周期 3×3", grid2d(3, 3, periodic=True), True)]:
        des = design_2d(mesh)
        unk, rows, w0z = des["unk"], des["rows"], des["w0z"]
        t0 = time.time()
        W2s, tstar = design_sdp(rows, unk, w0z, bisection=8)
        dt = time.time() - t0
        if W2s is None:
            record("P2-two-stage", tag, "阶段一 SDP", "求解失败", "可解", "red")
            continue
        tc_sdp = t_cert(W2s, w0z)
        tc_km = t_cert(des["W"], w0z)
        cond_sdp, amin, amax = cond_est(W2s)
        cond_km, _, _ = cond_est(des["W"])
        record("P2-two-stage", tag, f"t*（阶段一）/ t_cert(SDP) / t_cert(min-dist) [{dt:.0f}s]",
               f"{tstar:.4f} / {tc_sdp:.4f} / {tc_km:.4f}", "t*>0", "green" if tstar > 0 else "red")
        record("F9-cond", tag, "cond(SDP) / cond(min-dist)", f"{cond_sdp:.1f} / {cond_km:.1f}",
               "< 1e8", "green" if max(cond_sdp, cond_km) < 1e8 else "red")

    # ---- M6：W_0 均匀化（丢 |σ|/d_σ）——下界须偏离 h 无关（红） ----
    for tag, ns, periodic, mk in [("M6-1D-链", [4, 8, 16, 32], True, "1d"),
                                  ("M6-2D-cart-周期", [2, 3, 4], True, "2d")]:
        hs, lows = [], []
        for n in ns:
            if mk == "1d":
                ch = chain1d(n, 1.0 / n, periodic=True, exact=False)
                data = chain1d_data(ch)
                unk = chain1d_unknowns(ch)
                rows = chain1d_rows(ch, data, unk, flux=False)
                w0z = np.ones(ch["nf"] + 2 * n)
                W, _ = chain1d_solve_float(ch, data, unk, rows, w0z)
                low, bare = chain1d_stab(ch, W, w0z, True)
                hs.append(1.0 / n)
            else:
                mesh = grid2d(n, n, periodic=True)
                des = design_2d(mesh, homogenized=True)
                low, bare = stab_generic(mesh.D, des["W"], des["w0z"], NM, True)
                hs.append(1.0 / n)
            lows.append(low)
        p = slope_of(hs, lows)
        mutlog(f"M6 W_0 均匀化（{tag}）：广义下界序列 {['%.4f' % v for v in lows]}，h-斜率 {p:+.4f}")
        record("M6-mutation", tag, "均匀化下界 h-斜率（必须偏离 0）", f"{p:+.4f}",
               "|slope| ≥ 0.5（须红）", "red" if abs(p) >= 0.5 else "green")

    # ---- M7：去阶段一（纯 min-距离 vs 两阶段 SDP，小 patch 已在上面记对照） ----
    # 判据：min-distance 的 t/cond 与 SDP 的偏离（wex-1 M6 同款：t* 崩、cond 病态）
    mesh = grid2d(2, 2, periodic=True)
    des = design_2d(mesh)
    tc_km = t_cert(des["W"], des["w0z"])
    cond_km, _, _ = cond_est(des["W"])
    W2s, tstar = design_sdp(des["rows"], des["unk"], des["w0z"], bisection=8)
    if W2s is not None:
        tc_sdp = t_cert(W2s, des["w0z"])
        cond_sdp, _, _ = cond_est(W2s)
        mutlog(f"M7 去阶段一（纯 min-距离）2×2：t {tc_km:.4f} vs SDP {tc_sdp:.4f}；"
               f"cond {cond_km:.1f} vs {cond_sdp:.1f}")
        diverge = (abs(tc_km - tc_sdp) > 0.2 * max(abs(tc_sdp), 1e-9)) or \
                  (cond_km > 10 * max(cond_sdp, 1.0)) or (tc_km <= 0)
        record("M7-mutation", "2D-cart-周期 2×2", "min-距离 vs 两阶段（t/cond 偏离判据）",
               f"t {tc_km:.4f}/{tc_sdp:.4f}, cond {cond_km:.1f}/{cond_sdp:.1f}",
               "须显著偏离（红）或如实记 ESCAPED",
               "red" if diverge else "n.a.")

    # ---- M10：矩归一化 h^−|α| 改 1（W_0 不变）——t(h) 须失匀（红） ----
    hs, lows = [], []
    for n in [4, 8, 16, 32]:
        ch = chain1d(n, 1.0 / n, periodic=True, exact=False)
        data = chain1d_data(ch, moment_norm=False)   # ← 变异
        unk = chain1d_unknowns(ch)
        rows = chain1d_rows(ch, data, unk, flux=False)
        w0z = chain1d_w0(ch)                          # W_0 公式不变（失配）
        W, _ = chain1d_solve_float(ch, data, unk, rows, w0z)
        low, bare = chain1d_stab(ch, W, w0z, True)
        hs.append(1.0 / n)
        lows.append(low)
    p = slope_of(hs, lows)
    mutlog(f"M10 矩归一化改 1：广义下界序列 {['%.4f' % v for v in lows]}，h-斜率 {p:+.4f}")
    record("M10-mutation", "1D-链-周期", "无归一化 t(h) 斜率（必须偏离 0）", f"{p:+.4f}",
           "|slope| ≥ 0.5（须红）", "red" if abs(p) >= 0.5 else "green")
    print("G2b done.\n")


# ==========================================================================
# G3 —— 一致性三分立（P3a/P3b/P3c 分项）+ 复现 + 边界闭合 + 制造解
# ==========================================================================
def load_2d(mesh, ffun):
    b = mesh.cell_quad(ffun)
    ell = np.zeros((mesh.nc, NM))
    for ia, (a0, a1) in enumerate(MOMS):
        fac = mesh.hK ** (-(a0 + a1))
        for k in range(mesh.nc):
            cx, cy = mesh.cent[k]
            ell[k, ia] = fac * mesh.cell_quad_cell(
                k, lambda x, y, fn=ffun, a=(a0, a1), c=(cx, cy):
                fn(x, y) * (x - c[0]) ** a[0] * (y - c[1]) ** a[1])
    return b, ell


def pick_flux_level(mesh):
    """P2(6) → P1(3) → None 自适应；返回 (level, des)"""
    for lv in (6, 3):
        des = design_2d(mesh, flux_nb=lv)
        if des["gr"].get("flux", 0.0) < THRESH["numeric"]:
            return lv, des
    return 0, design_2d(mesh, flux_nb=None)


def repro_2d(mesh, des, bi, load_perturb=None, ghat_drop=False, ghat_double=False):
    load = np.concatenate([des["mrhs"][bi], des["lrhs"][bi].reshape(-1)])
    if load_perturb is not None:
        load = load * (1.0 + load_perturb)
    gvec = np.zeros(mesh.nf) if ghat_drop else des["gz"][bi].copy()
    x, A = solve_discrete(mesh.D, NM, des["W"], load, gvec)
    if ghat_double:
        # M4 变异：ĝ 双计（进 z 又进荷载）：边界胞 b += |σ|ĝ
        load2 = load.copy()
        for f, (v0, v1, cA, cB) in enumerate(mesh.faces):
            if cB is None:
                load2[cA] += mesh.flen[f] * des["gz"][bi][f]
        x, A = solve_discrete(mesh.D, NM, des["W"], load2, gvec)
    x_ex = np.concatenate([des["ub"][bi], des["mm"][bi].reshape(-1)])
    return float(np.abs(x - x_ex).max()), x, x_ex


def g3():
    print("=" * 78)
    print("G3 · P3a/P3b/P3c 分项 + 复现 + 边界闭合 + 制造解（最后）")
    print("=" * 78)
    test_meshes = [
        ("2D-cart-周期 4×4", grid2d(4, 4, periodic=True), True),
        ("2D-cart-Dirichlet 4×4", grid2d(4, 4, periodic=False), False),
        ("2D-pert-eps0.05 4×4", grid2d(4, 4, perturb=0.05, periodic=True), True),
        ("2D-pert-eps0.10 4×4", grid2d(4, 4, perturb=0.10, periodic=True), True),
        ("2D-pert-eps0.15 4×4", grid2d(4, 4, perturb=0.15, periodic=True), True),
        ("2D-narrow-asp4 4×4", grid2d(4, 4, aspect=4.0, periodic=True), True),
        ("2D-tri-周期 3×3", tri_grid(3, 3, periodic=True), True),
        ("2D-tri-Dirichlet 3×3", tri_grid(3, 3, periodic=False), False),
        ("pentagon-1cell-dir（覆盖有限）", pentagon_patch(), False),
    ]
    level_map = {}
    for tag, mesh, per in test_meshes:
        lv, des = pick_flux_level(mesh)
        level_map[tag] = (lv, des)
        gr = des["gr"]
        record("P3a-energy-rows", tag, "max/能量行残差/（21 对）",
               f"{gr.get('energy', 0.0):.3e}", f"< {THRESH['numeric']}",
               "green" if gr.get("energy", 9.0) < THRESH["numeric"] else "red")
        record("P3b-mean-rows", tag, "max/均值行残差/（cell PDE 平衡）",
               f"{gr.get('mean', 0.0):.3e}", f"< {THRESH['numeric']}",
               "green" if gr.get("mean", 9.0) < THRESH["numeric"] else "red")
        record("P3b-moment-rows", tag, "max/矩行残差/",
               f"{gr.get('moment', 0.0):.3e}", f"< {THRESH['numeric']}",
               "green" if gr.get("moment", 9.0) < THRESH["numeric"] else "red")
        lvname = {6: "P2", 3: "P1", 0: "不可行"}[lv]
        record("P3c-flux-level", tag, "P3c 通量行可达层级（自适应降级，如实报告）",
               f"{lvname}（flux 行残差 {gr.get('flux', float('nan')) if lv else float('nan'):.3e}）",
               "主张层级逐面可红", "n.a.")
        if lv:
            fz = max(abs(des["W"] @ np.concatenate([des["zlist"][bi],
                                                    des["mlist"][bi].reshape(-1)])[f] -
                         des["frhs"][bi][f])
                     for bi in range(lv) for f in range(mesh.nf))
            record("P3c-flux-exact", tag, "max_σ|F̂_σ(z_p) − ∫λ∇p·n|（单列，不从能量/守恒推得）",
                   f"{fz:.3e}", f"< {THRESH['numeric']}",
                   "green" if fz < THRESH["numeric"] else "red")

    # ---- (b) 复现（完整单项式基）----
    for tag in ["2D-cart-Dirichlet 4×4", "2D-tri-Dirichlet 3×3", "pentagon-1cell-dir（覆盖有限）"]:
        mesh = next(m for t, m, _ in test_meshes if t == tag)
        lv, des = level_map[tag]
        for bi in range(NB):
            err, _, _ = repro_2d(mesh, des, bi)
            record("P3-repro", f"{tag} p={MONOS[bi]}", "max|x−x_p|", f"{err:.3e}",
                   f"< {THRESH['numeric']}", "green" if err < THRESH["numeric"] else "red")

    # ---- (c) 边界闭合：1D p=x²（wex-1 绿参照逐字）+ 2D 2×2 Dirichlet ----
    from fractions import Fraction as Frac
    import sympy as sp
    ch = chain1d(4, Frac(1, 4), periodic=False, exact=True)
    data = chain1d_data(ch)
    unk = chain1d_unknowns(ch)
    rows = chain1d_rows(ch, data, unk, flux=False)
    w0z = chain1d_w0(ch)
    solved = chain1d_solve_exact(ch, data, unk, rows, w0z)
    Wq, _, _ = solved
    Gq = chain1d_G(ch)
    Aq = Gq.T * Wq * Gq
    bi = 2
    x_ex = sp.Matrix([data["ub"][bi][k] for k in range(4)] +
                     [data["mm"][bi][a][k] for k in range(4) for a in range(2)])
    load = sp.Matrix([data["mrhs"][bi][k] for k in range(4)] +
                     [data["lrhs"][bi][a][k] for k in range(4) for a in range(2)])
    gv = sp.Matrix([data["g"][bi][f] for f in range(ch["nf"])] + [0] * 8)
    xsol = Aq.gauss_jordan_solve(load - Gq.T * Wq * gv)[0]
    err0 = max(abs(xsol[i] - x_ex[i]) for i in range(x_ex.shape[0]))
    record("F6-boundary-1D", "1D n=4 p=x²（ℚ）", "复现 max|x−x_p|（wex-1 绿参照 <1e-12）",
           err0, "0（ℚ 精确）", "green" if err0 == 0 else "red")
    zsol = Gq * xsol + gv
    Fhat = Wq * zsol
    R0, Rn = -Fhat[0], -Fhat[ch["nf"] - 1]
    okR = (R0 == 0 and Rn == -2)
    record("F6-boundary-1D", "1D n=4 p=x²", "边界反应通量 (R_0,R_n) 单侧显式可读",
           f"({R0}, {Rn}) vs (0, −2)", "(0, −2)（wex-1 绿参照逐字）",
           "green" if okR else "red")
    ssumb = sum(data["mrhs"][bi])
    bal = abs(ssumb - (R0 + Rn))
    record("F6-boundary-1D", "1D n=4 p=x²", "全局平衡 |Σb − Σ_∂R|", bal, "< 1e-12",
           "green" if bal < 1e-12 else "red")

    mesh2 = grid2d(2, 2, periodic=False)
    lv2, des2 = pick_flux_level(mesh2)
    err2, x2, x2e = repro_2d(mesh2, des2, 0)          # p=1 平凡；取 p=x²（bi=3? MONOS[3]=(2,0)）
    bidx = MONOS.index((2, 0))
    err2, x2, x2e = repro_2d(mesh2, des2, bidx)
    record("F6-boundary-2D", "2D 2×2 Dirichlet p=x²", "复现 max|x−x_p|", f"{err2:.3e}",
           f"< {THRESH['numeric']}", "green" if err2 < THRESH["numeric"] else "red")
    zsol2 = mesh2.D @ x2[:mesh2.nc] + des2["gz"][bidx]
    Fh2 = des2["W"] @ np.concatenate([zsol2, x2[mesh2.nc:]])
    bal2 = 0.0
    for f, (v0, v1, cA, cB) in enumerate(mesh2.faces):
        if cB is None:
            Rexp = -mesh2.lam_face_harm()[f] * mesh2.flen[f] * \
                (np.array([2 * mesh2.fmid[f][0], 0.0]) @ mesh2.nrm[f])
            bal2 += float(Fh2[f] + Rexp)   # R_σ = −F̂_σ 应等于 −∫λ∇p·n_out
    load2 = np.concatenate([des2["mrhs"][bidx], des2["lrhs"][bidx].reshape(-1)])
    balv = abs(load2[:mesh2.nc].sum() - sum(-Fh2[f] for f in range(mesh2.nf)
                                            if mesh2.faces[f][3] is None))
    record("F6-boundary-2D", "2D 2×2 Dirichlet p=x²", "边界 R_σ=−F̂_σ 逐面 vs −∫λ∇p·n_out（残差和）",
           f"{bal2:.3e}", f"< {THRESH['numeric']}", "green" if abs(bal2) < THRESH["numeric"] else "red")
    record("F6-boundary-2D", "2D 2×2 Dirichlet p=x²", "全局平衡 |Σb − Σ_∂R|",
           f"{balv:.3e}", f"< {THRESH['numeric']}", "green" if balv < THRESH["numeric"] else "red")

    # ---- (e) M8/M9 变异（复现红）----
    mesh4 = grid2d(4, 4, periodic=False)
    lv4, des4 = pick_flux_level(mesh4)
    rng = np.random.default_rng(20260614)
    pert = 0.02 * rng.uniform(-1, 1, size=mesh4.nc * (NM + 1))
    err8, _, _ = repro_2d(mesh4, des4, 3, load_perturb=pert)
    mutlog(f"M8 荷载求积扰动 2%（2D 4×4 p=x²）：复现误差 {err8:.3e}（基线 <1e-8）")
    record("M8-mutation", "2D-cart-Dirichlet 4×4", "荷载扰动 2% 后复现误差（必须红）",
           f"{err8:.3e}", "≥1e-6（须红）", "red" if err8 > 1e-6 else "green")
    des9 = design_2d(mesh4, moment_rhs_zero=True)
    err9, _, _ = repro_2d(mesh4, des9, 3)
    mutlog(f"M9 矩行 ℓ=0 而仍主张复现：复现误差 {err9:.3e}（基线 <1e-8）")
    record("M9-mutation", "2D-cart-Dirichlet 4×4", "矩行零化后复现误差（必须红）",
           f"{err9:.3e}", "≥1e-6（须红）", "red" if err9 > 1e-6 else "green")
    # M4/M5（2D 版，边界荷载交互）
    err4, _, _ = repro_2d(mesh4, des4, 3, ghat_double=True)
    mutlog(f"M4 ĝ 双计（2D 4×4）：复现误差 {err4:.3e}")
    record("M4-mutation", "2D-cart-Dirichlet 4×4", "ĝ 双计复现误差（必须红）",
           f"{err4:.3e}", "≥1e-6（须红）", "red" if err4 > 1e-6 else "green")
    err5, _, _ = repro_2d(mesh4, des4, 3, ghat_drop=True)
    mutlog(f"M5 丢 ĝ（2D 4×4）：复现误差 {err5:.3e}")
    record("M5-mutation", "2D-cart-Dirichlet 4×4", "丢 ĝ 复现误差（必须红）",
           f"{err5:.3e}", "≥1e-6（须红）", "red" if err5 > 1e-6 else "green")

    # ---- (f) 制造解收敛（最后跑）----
    print("-- 制造解收敛（2D: u=sin(πx)sin(πy)；1D: u=sin(πx)）--", flush=True)

    def manuf_2d(mesh, W, lv, perturb=None):
        ufun = lambda x, y: math.sin(math.pi * x) * math.sin(math.pi * y)
        ugrad = lambda x, y: np.array([math.pi * math.cos(math.pi * x) * math.sin(math.pi * y),
                                       math.pi * math.sin(math.pi * x) * math.cos(math.pi * y)])
        ffun = lambda x, y: 2 * math.pi ** 2 * math.sin(math.pi * x) * math.sin(math.pi * y)
        ub_e, mm_e, z_e, gvec, J = solution_data(mesh, ufun, ugrad)
        b, ell = load_2d(mesh, ffun)
        load = np.concatenate([b, ell.reshape(-1)])
        if perturb is not None:
            load = load * (1.0 + perturb)
        x, _ = solve_discrete(mesh.D, NM, W, load, gvec)
        ub_h, m_h = x[:mesh.nc], x[mesh.nc:]
        l2 = math.sqrt(float(np.sum(mesh.area * (ub_h - ub_e) ** 2)))
        z_h = mesh.D @ ub_h + gvec
        zerr = np.concatenate([z_h - z_e, (m_h - mm_e.reshape(-1))])
        eh1 = math.sqrt(max(float(zerr @ W @ zerr), 0.0))
        Fh = W @ np.concatenate([z_h, m_h])
        ferr = np.abs(Fh[:mesh.nf] - J)
        return l2, eh1, float(ferr.max()), float(math.sqrt(np.mean(ferr ** 2)))

    ns = [4, 6, 8]
    hs, eL2, eH1, eF = [], [], [], []
    for n in ns:
        mesh = grid2d(n, n, periodic=False)
        lv, des = pick_flux_level(mesh)
        l2, h1, fmax, frms = manuf_2d(mesh, des["W"], lv)
        hs.append(1.0 / n)
        eL2.append(l2); eH1.append(h1); eF.append(fmax)
        record("F4-manufactured", f"2D-cart-Dirichlet n={n}（level={ {6:'P2',3:'P1',0:'-'}[lv] }）",
               "L2 / 能量H1 / 通量max", f"{l2:.4e} / {h1:.4e} / {fmax:.4e}", "见预测阶",
               "n.a.")
    def rates(es):
        return [math.log(es[i] / es[i + 1]) / math.log(hs[i] / hs[i + 1]) for i in range(len(es) - 1)]
    rL2, rH1, rF = rates(eL2), rates(eH1), rates(eF)
    for name, rr in [("L2", rL2), ("energyH1", rH1), ("flux", rF)]:
        ok = all(r >= THRESH["rate"] for r in rr)
        record("F4-rates", f"2D 制造解 {name}（预测 { {'L2':2,'energyH1':2,'flux':2}[name] }）",
               f"实测阶 {['%.3f' % r for r in rr]}", "≥1.85（预测 2）",
               "green" if ok else "red")

    # 1D 锚族制造解
    hs1, eL21, eH11, eF1 = [], [], [], []
    for n in [8, 16, 32, 64]:
        chf = chain1d(n, 1.0 / n, periodic=False, exact=False)
        dataf = chain1d_data(chf)
        unkf = chain1d_unknowns(chf)
        rowsf = chain1d_rows(chf, dataf, unkf, flux=True)
        w0f = chain1d_w0(chf)
        Wf, vecf = chain1d_solve_float(chf, dataf, unkf, rowsf, w0f)
        h = 1.0 / n
        ub_e = np.zeros(n)
        m_e = np.zeros((n, 2))
        b = np.zeros(n)
        ell = np.zeros((n, 2))
        gauss = [(-0.906179845938664, 0.236926885056189), (-0.538469310105683, 0.478628670499366),
                 (0.0, 0.568888888888889), (0.538469310105683, 0.478628670499366),
                 (0.906179845938664, 0.236926885056189)]
        for i in range(n):
            xc = chf["xc"][i]
            for t, w in gauss:
                x = xc + t * h / 2
                uval = math.sin(math.pi * x)
                fval = math.pi ** 2 * uval
                ub_e[i] += w * h / 2 * uval
                m_e[i, 0] += w * h / 2 * uval * (x - xc) / h
                m_e[i, 1] += w * h / 2 * uval * (x - xc) ** 2 / h ** 2
                b[i] += w * h / 2 * fval
                ell[i, 0] += w * h / 2 * fval * (x - xc) / h
                ell[i, 1] += w * h / 2 * fval * (x - xc) ** 2 / h ** 2
        ub_e /= h
        m_e[:, 0] /= h
        m_e[:, 1] /= h
        gvec = np.zeros(n + 1)
        gvec[0] = math.sin(0.0)
        gvec[-1] = math.sin(math.pi)
        load = np.concatenate([b, ell.reshape(-1)])
        nf1 = n + 1
        Gm = np.zeros((nf1 + 2 * n, n + 2 * n))
        for i in range(nf1):
            for k in range(n):
                Gm[i, k] = chf["D"][i][k]
        Gm[nf1:, n:] = np.eye(2 * n)
        A = Gm.T @ Wf @ Gm
        gfull = np.zeros(nf1 + 2 * n)
        gfull[:nf1] = gvec
        rhs = load - Gm.T @ (Wf @ gfull)
        x, *_ = np.linalg.lstsq(A, rhs, rcond=None)
        l2 = math.sqrt(sum(h * (x[i] - ub_e[i]) ** 2 for i in range(n)))
        zerr = np.concatenate([Gm[:nf1, :] @ x[:n] + gvec - (Gm[:nf1, :] @ np.concatenate([ub_e, m_e.reshape(-1)])[:n] + gvec),
                               (x[n:] - m_e.reshape(-1))])
        eh1 = math.sqrt(max(float(zerr @ Wf @ zerr), 0.0))
        z_h = Gm @ x + gfull
        Fh = Wf @ z_h
        Jf = np.zeros(nf1)
        for i in range(nf1):
            nout = -1.0 if i == 0 else (1.0 if i == n else 1.0)
            Jf[i] = math.pi * math.cos(math.pi * chf["fx"][i]) * nout
        ferr = np.abs(Fh[:nf1] - Jf)
        hs1.append(h)
        eL21.append(l2); eH11.append(eh1); eF1.append(float(ferr.max()))
        record("F4-manufactured", f"1D-锚链 n={n}", "L2 / 能量H1 / 通量max",
               f"{l2:.4e} / {eh1:.4e} / {ferr.max():.4e}", "见预测阶", "n.a.")
    def rates1(es):
        return [math.log(es[i] / es[i + 1]) / math.log(hs1[i] / hs1[i + 1]) for i in range(len(es) - 1)]
    for name, rr in [("L2", rates1(eL21)), ("energyH1", rates1(eH11)), ("flux", rates1(eF1))]:
        ok = all(r >= THRESH["rate"] for r in rr)
        record("F4-rates", f"1D 锚族制造解 {name}", f"实测阶 {['%.3f' % r for r in rr]}",
               "≥1.85（预测 2）", "green" if ok else "red")
    # M8 收敛率（扰动口径）
    pert2 = 0.02 * np.random.default_rng(7).uniform(-1, 1, size=10 ** 6)
    eP = []
    for n in ns:
        mesh = grid2d(n, n, periodic=False)
        lv, des = pick_flux_level(mesh)
        pr = 0.02 * np.random.default_rng(7 + n).uniform(-1, 1, size=mesh.nc * (NM + 1))
        l2, h1, fmax, _ = manuf_2d(mesh, des["W"], lv, perturb=pr)
        eP.append(fmax)
    rP = [math.log(eP[i] / eP[i + 1]) / math.log((1.0 / ns[i]) / (1.0 / ns[i + 1]))
          for i in range(len(eP) - 1)]
    mutlog(f"M8 荷载扰动 2%（制造解通量）：err {['%.3e' % v for v in eP]}，阶 {['%.2f' % r for r in rP]}")
    record("M8-mutation", "2D 制造解 收敛率（扰动口径）", f"通量阶 {['%.2f' % r for r in rP]}",
           "劣化/杂讯（预测阶 2 不再保持或常数项爆炸）", "如实记账（红=劣化显影）", "n.a.")
    print("G3 done.\n")


# ==========================================================================
# G4 —— 1D 锚回归 F8 + M1/M2 闭式对账（op1-hunt §5）
# ==========================================================================
def g4():
    from fractions import Fraction as Frac
    import sympy as sp
    print("=" * 78)
    print("G4 · F8 1D 锚回归 + M1/M2 变异（op1-hunt 闭式对账）")
    print("=" * 78)
    n = 6
    h = Frac(1, n)
    ch = chain1d(n, h, periodic=True, exact=True)
    data = chain1d_data(ch)
    unk = chain1d_unknowns(ch)
    rows = chain1d_rows(ch, data, unk, flux=False)
    w0z = chain1d_w0(ch)
    solved = chain1d_solve_exact(ch, data, unk, rows, w0z)
    if solved is None:
        record("F8-anchor", "1D 等距链 n=6（ℚ）", "强制行组可行", "不可行", "可行", "red")
        return
    W, sol, nullW = solved
    nf = ch["nf"]
    H = W[:nf, :nf]
    C = W[:nf, nf:]
    Mm = W[nf:, nf:]
    # 静态凝聚（逐胞 2×2 M 块）
    import sympy as sp2
    Minv = sp.zeros(2 * n, 2 * n)
    msing = False
    for K in range(n):
        blk = Mm[2 * K:2 * K + 2, 2 * K:2 * K + 2]
        det = sp.simplify(blk.det())
        if det == 0:
            msing = True
            break
        Minv[2 * K:2 * K + 2, 2 * K:2 * K + 2] = blk.adjugate() / det
    if msing:
        record("F8-anchor", "1D 等距链 n=6（ℚ）", "M 块可逆（静态凝聚前提）", "奇异", "可逆", "red")
        return
    Heff = sp.simplify(H - C * Minv * C.T)
    # 期望 (1/(6h))tridiag(1,4,1)（周期）
    err = sp.Integer(0)
    for f in range(nf):
        for g in range(nf):
            if f == g:
                exp = sp.Rational(4, 6) / h
            elif (f - g) % n in (1, n - 1):
                exp = sp.Rational(1, 6) / h
            else:
                exp = sp.Integer(0)
            err = max(err, abs(sp.simplify(Heff[f, g] - exp)))
    record("F8-anchor", "1D 等距链 n=6（ℚ，强制行组+凝聚）",
           "max|H_eff − (1/6h)tridiag(1,4,1)|", err, "0（ℚ 精确）",
           "green" if err == 0 else "red")
    # 1/4 与 1/12 逐位：z^T H_eff z == Σ_cells [(a+b)²/(4h) + (b−a)²/(12h)]
    zs = sp.symbols(f"z0:{nf}")
    q1 = sum(Heff[f, g] * zs[f] * zs[g] for f in range(nf) for g in range(nf))
    q2 = 0
    for i in range(n):
        a = zs[(i - 1) % n]
        b = zs[i]
        q2 += (a + b) ** 2 / (4 * h) + (b - a) ** 2 / (12 * h)
    dec_ok = sp.simplify(sp.expand(q1 - q2)) == 0
    record("F8-anchor", "1D 等距链 n=6", "逐胞分解 1/(4h) 与 1/(12h) 逐位（op1-hunt 反例 B）",
           0 if dec_ok else "FAIL", "0（sympy 精确）", "green" if dec_ok else "red")
    # 零空间不变性：行组是否唯一钉死凝聚块
    uniq = True
    for Wn in nullW[:3]:
        Hn = Wn[:nf, :nf]
        Cn = Wn[:nf, nf:]
        Mn = Wn[nf:, nf:]
        try:
            Mi = sp.zeros(2 * n, 2 * n)
            for K in range(n):
                blk = Mn[2 * K:2 * K + 2, 2 * K:2 * K + 2]
                if sp.simplify(blk.det()) == 0:
                    raise ZeroDivisionError
                Mi[2 * K:2 * K + 2, 2 * K:2 * K + 2] = blk.adjugate() / sp.simplify(blk.det())
            Hn2 = sp.simplify(Hn - Cn * Mi * Cn.T)
            d = max(abs(sp.simplify(Hn2[f, g] - Heff[f, g])) for f in range(nf) for g in range(nf))
            if d != 0:
                uniq = False
        except Exception:
            uniq = False
    record("F8-anchor", "1D 等距链 n=6", "凝聚块在行组零空间扰动下不变（唯一性）",
           0 if uniq else "随零空间漂移", "不变（行组钉死）",
           "green" if uniq else "red")

    # ---- M1/M2（逐胞局部闭式对账，p=x², p''=2） ----
    pp2 = Frac(2)                       # p''
    closed = (h ** 3 / 6) * pp2 ** 2    # (h³/6)(p'')²
    # M1b：纯两点 w=1/h（op1-hunt §5 规范读法）：逐胞 (1/(2h))(z_a²+z_b²) − ∫p'²
    gaps_m1 = []
    for i in range(n):
        xa = (Frac(i) + Frac(0)) * h          # cell i 占 [i h, (i+1)h]（链 xc=(i+1/2)h）
        xb = xa + h
        za = h * (2 * xa)                     # z = h p'(x_face)，p'=2x
        zb = h * (2 * xb)
        exact_i = sp.integrate(4 * sp.Symbol("x") ** 2, (sp.Symbol("x"), sp.nsimplify(xa), sp.nsimplify(xb)))
        two_i = (za * za + zb * zb) / (2 * h)
        gaps_m1.append(sp.simplify(sp.nsimplify(two_i) - exact_i))
    ok_m1 = all(g == closed for g in gaps_m1)
    mutlog(f"M1 退回纯两点 w=1/h（p=x²）：逐胞缺口 {gaps_m1[0]}，闭式 (h³/6)(p'')² = {closed}")
    record("M1-mutation", "1D 等距链 逐胞（op1-hunt §5 闭式对账）",
           "纯两点逐胞缺口 vs (h³/6)(p'')²", f"{gaps_m1[0]} vs {closed}",
           "逐位相等（必须红：≠0）", "red" if gaps_m1[0] != 0 and ok_m1 else ("green" if gaps_m1[0] == 0 else "n.a."))
    # M1a：字面 H 非对角元→0（环面数据，如实记账）
    Wm1a = sp.zeros(*W.shape)
    for f in range(nf):
        Wm1a[f, f] = W[f, f]
    Wm1a[nf:, nf:] = W[nf:, nf:]
    z_p2 = sp.Matrix([sp.nsimplify(data["z"][2][f]) for f in range(nf)] +
                     [sp.nsimplify(data["mm"][2][a][k]) for k in range(n) for a in range(2)])
    gap1a = sp.simplify((z_p2.T * Wm1a * z_p2)[0] - sp.nsimplify(data["erhs"][2][2]))
    mutlog(f"M1a 字面 H 非对角元→0（环面 x² 数据）：能量行缺口 {gap1a}（无干净闭式，如实记账）")
    record("M1-mutation", "1D 等距链 字面 H_offdiag→0", "能量行 (x²,x²) 缺口", gap1a,
           "≠0（必须红）", "red" if gap1a != 0 else "green")
    # M2：δ² 项系数 1/(12h)→1/(4h)：逐胞 (a+b)²/(4h)+(b−a)²/(4h) − ∫p'²
    gaps_m2 = []
    for i in range(n):
        xa = Frac(i) * h
        xb = xa + h
        za = h * (2 * xa)
        zb = h * (2 * xb)
        exact_i = sp.integrate(4 * sp.Symbol("x") ** 2, (sp.Symbol("x"), sp.nsimplify(xa), sp.nsimplify(xb)))
        mut_i = (za + zb) ** 2 / (4 * h) + (zb - za) ** 2 / (4 * h)   # 1/12→1/4
        gaps_m2.append(sp.simplify(sp.nsimplify(mut_i) - exact_i))
    ok_m2 = all(g == closed for g in gaps_m2)
    mutlog(f"M2 锚交叉系数 1/12→1/4（p=x²）：逐胞缺口 {gaps_m2[0]}，闭式 +（h³/6)(p'')² = {closed}"
           f"（与 M1 同号——spec『反号』措辞与实测不符，雾区如实记）")
    record("M2-mutation", "1D 等距链 逐胞（闭式对账）", "1/12→1/4 逐胞缺口 vs (h³/6)(p'')²",
           f"{gaps_m2[0]} vs {closed}", "逐位相等（必须红：≠0）",
           "red" if gaps_m2[0] != 0 and ok_m2 else ("green" if gaps_m2[0] == 0 else "n.a."))
    # F1/F8 红灯联动（M2 破坏锚系数）
    Wm2 = sp.zeros(*W.shape)
    for f in range(nf):
        for g in range(nf):
            Wm2[f, g] = Heff[f, g]
    for i in range(n):
        a, b = (i - 1) % n, i
        Wm2[a, b] += -sp.Rational(1, 12) / h + sp.Rational(1, 4) / h
        Wm2[b, a] += -sp.Rational(1, 12) / h + sp.Rational(1, 4) / h
        Wm2[a, a] += sp.Rational(1, 12) / h - sp.Rational(1, 4) / h
        Wm2[b, b] += sp.Rational(1, 12) / h - sp.Rational(1, 4) / h
    gap_f8 = sp.simplify(max(abs(sp.simplify(Wm2[f, g] - Heff[f, g]))
                             for f in range(nf) for g in range(nf)))
    record("M2-mutation", "1D 等距链（F8 联动）", "变异后锚系数偏移 max|ΔW|", gap_f8, "≠0（F8 红）",
           "red" if gap_f8 != 0 else "green")
    print("G4 done.\n")


# ==========================================================================
# 落盘
# ==========================================================================
def dump():
    write_csv()
    with open(os.path.join(OUT, "results.json"), "w") as f:
        json.dump({"rows": ROWS, "mutations": MUT_LOG}, f, ensure_ascii=False, indent=1)
    print(f"落盘: {CSV_PATH}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("stage", nargs="?", default="all",
                    choices=["all", "g1", "g2", "g2b", "g3", "g4"])
    args = ap.parse_args()
    t0 = time.time()
    if args.stage in ("all", "g1"):
        g1()
    if args.stage in ("all", "g2"):
        g2()
    if args.stage in ("all", "g2b"):
        g2b()
    if args.stage in ("all", "g3"):
        g3()
    if args.stage in ("all", "g4"):
        g4()
    dump()
    print(f"elapsed {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
