#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/r3g-1/postmortem.py — F1 最小反例 + Farkas 证书 + 修复定位测试
（G2/G3 漏斗在强制行组不可行处终止后的收尾通道；只写本目录）

发现（双实现交叉验证）：R_a（能量行）+ R_b（均值行/矩行）联合不可行：
  必要条件（行方程代数推论，W 无关）：a(p,q) = load(p)ᵀ x_q + (W z_p)ᵀ g̃_q。
  周期 patch（g̃=0）：a(p,q) = load(p)ᵀ x_q —— 实测缺陷 ≠ 0（如 defect(x,x)=1 或 8/9）。
  Dirichlet n=1：φ' 两条路径给出 361/180 vs 289/144（精确矛盾）。
本脚本：①精确 ℚ 缺陷表（1D n=3 周期）②n=1 Dirichlet 精确 Farkas 证书（冲突行）
③修复变体（对偶荷载 ℓ*：使 load(p)ᵀx_q ≡ ∫f_p q）翻绿测试 ④拓扑核（不依赖行组）。
"""
import os
import sys
from fractions import Fraction as Frac

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe as P
import probe_core as core

OUT = os.path.dirname(os.path.abspath(__file__))
CSV_PATH = os.path.join(OUT, "results.csv")


def record(check, experiment, metric, value, threshold, rg, scope="declared-scope"):
    import csv
    new = not os.path.exists(CSV_PATH)
    with open(CSV_PATH, "a", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["check", "experiment", "metric", "value",
                                          "threshold", "rg", "scope"])
        if new:
            w.writeheader()
        w.writerow({"check": check, "experiment": experiment, "metric": metric,
                    "value": str(value), "threshold": str(threshold), "rg": rg, "scope": scope})
    print(f"[{rg:>5}] {check} | {experiment} | {metric} = {value} | 阈 {threshold}", flush=True)


# ==========================================================================
# ① 数据级必要条件缺陷表（精确 ℚ）——W 无关证书
# ==========================================================================
def cert_data_level():
    import sympy as sp
    print("-- ① 数据级必要条件缺陷（1D 周期链 n=3，ℚ 精确）--")
    n = 3
    ch = P.chain1d(n, Frac(1, n), periodic=True, exact=True)
    data = P.chain1d_data(ch)
    names = ["1", "x", "x²"]
    worst = Frac(0)
    rows_out = []
    for p in range(3):
        for q in range(3):
            a = data["erhs"][p][q]
            lhs = sum(data["mrhs"][p][k] * data["ub"][q][k] for k in range(n))
            for k in range(n):
                for al in range(2):
                    lhs += data["lrhs"][p][al][k] * data["mm"][q][al][k]
            d = Frac(a) - Frac(lhs)
            if d != 0:
                rows_out.append((names[p], names[q], d))
                worst = max(worst, abs(d))
    for (pn, qn, d) in rows_out:
        record("F1-incompatibility", f"1D 周期 n=3 defect({pn},{qn})",
               "a(p,q) − load(p)ᵀx_q（必要条件，W 无关）", f"{d} = {float(d):+.6f}",
               "=0（行组可行必要条件）", "red")
    # 最小矛盾对（最小化反例）：(x,x)：a=1，load(x)=0 ⇒ 任何 W 均不可行
    dxx = Frac(data["erhs"][1][1]) - Frac(
        sum(data["mrhs"][1][k] * data["ub"][1][k] for k in range(n)) +
        sum(data["lrhs"][1][al][k] * data["mm"][1][al][k] for k in range(n) for al in range(2)))
    record("F1-minimal-counterexample", "1D 周期任意 n≥1（本例 n=3）(p,q)=(x,x)",
           "a(x,x)−load(x)ᵀx_x", f"{dxx}（a=1, load=0 ⇒ 1=0 矛盾）",
           "≠0 即证 R_a+R_b 无解（任何 W）", "red")


# ==========================================================================
# ② n=1 Dirichlet 精确 Farkas 证书（冲突行 + 权重）
# ==========================================================================
def cert_farkas():
    import sympy as sp
    from sympy.polys.matrices import DomainMatrix
    print("-- ② 精确 Farkas 证书（1D n=1 Dirichlet，ℚ）--")
    n = 1
    ch = P.chain1d(n, Frac(1, 1), periodic=False, exact=True)
    data = P.chain1d_data(ch)
    unk = P.chain1d_unknowns(ch)
    rows = P.chain1d_rows(ch, data, unk, flux=False)
    eff = [(c, v, g, t) for (c, v, g, t) in rows if c]
    nu = len(unk)
    m = len(eff)
    A = sp.zeros(m, nu + 1)
    for r, (c, v, g, t) in enumerate(eff):
        for ui, val in c.items():
            A[r, ui] += sp.nsimplify(val)
        A[r, nu] = sp.nsimplify(v)
    Amat = A[:, :nu]
    Dm = DomainMatrix.from_Matrix(Amat.T).convert_to(sp.QQ)   # nu×m，左零空间=Farkas 权重
    rref, pivots = Dm.rref()
    R = rref.to_Matrix()
    # A^T 的零空间向量 w（m 维）满足 w^T A = 0；证书 = w^T b ≠ 0（增广列第 nu 行）
    # A^T 的第 nu 行 = b^T。零空间向量：rref 自由列
    for fj in range(m):
        if fj in pivots:
            continue
        w = sp.zeros(m, 1)
        w[fj] = 1
        for r in range(nu):
            pp = None
            for p in pivots:
                if R[r, p] == 1:
                    pp = p
                    break
            if pp is not None and R[r, fj] != 0:
                w[pp] = -R[r, fj]
        pairing = sp.simplify((w.T * A[:, nu])[0])
        if pairing != 0:
            nz = [(i, w[i]) for i in range(m) if w[i] != 0]
            tags = [(eff[i][2], eff[i][3]) for i, _ in nz]
            record("F1-farkas", f"1D n=1 Dirichlet（ℚ）w^T b = {pairing}",
                   "精确左零向量 × b（冲突行组合）",
                   f"非零行 {[(str(t), str(wv)) for (i, wv) in nz for t in [eff[i][3]]]}",
                   "w^TA=0 且 w^Tb≠0 ⇒ Farkas 证书", "red")
            break


# ==========================================================================
# ③ 修复定位测试：对偶荷载 ℓ*（使 load(p)ᵀx_q ≡ ∫ f_p q）
# ==========================================================================
def dual_load_1d(ch, data):
    """对偶荷载：per cell 3×3：data (ū,m1,m2) ↔ Taylor 系数 (c0,c1,c2)；
    L(q)=∫fq = c0∫f + c1∫ft + c2∫ft² ⇒ 荷载在 data 坐标 = T^{-T} Lf。"""
    n, h = ch["n"], ch["h"]
    bstar = [[Frac(0)] * n for _ in range(3)]
    lstar = [[[Frac(0)] * n for _ in range(2)] for _ in range(3)]
    for bi, coef in enumerate(data["polys"]):
        c0, c1, c2 = coef
        fcoef = -2 * c2                      # f = −λp''
        for i in range(n):
            xc = ch["xc"][i]
            # Lf 在 x 基下：L(q)=∫f q = c0∫f + c1∫f x + c2∫f x²
            L0 = fcoef * h
            L1 = fcoef * h * xc
            L2 = fcoef * h * (xc * xc + h * h / 12)
            # data = T c：ū = c0 + c1 xc + c2(xc²+h²/12)；m1 = (c1+2c2xc)h/12；m2 = (c0+c1xc+c2xc²)/12 + c2h²/80
            T = sp_matrix([[1, xc, xc * xc + h * h / 12],
                           [0, h / 12, 2 * xc * h / 12],
                           [sp.R(1, 12) if False else Frac(1, 12), xc / 12, xc * xc / 12 + h * h / 80]])
            Tinv = matinv3(T)
            # Lf = (L0, L1, L2) in c 坐标；荷载 data 坐标 = Tinv^T Lf
            Lf = [L0, L1, L2]
            load = [sum(Tinv[j][i] * Lf[j] for j in range(3)) for i in range(3)]
            bstar[bi][i] = load[0]
            lstar[bi][0][i] = load[1]
            lstar[bi][1][i] = load[2]
    return bstar, lstar


def sp_matrix(rows):
    return [[Frac(v) for v in r] for r in rows]


def matinv3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h_, i = M[2]
    det = a * (e * i - f * h_) - b * (d * i - f * g) + c * (d * h_ - e * g)
    return [[(e * i - f * h_) / det, (c * h_ - b * i) / det, (b * f - c * e) / det],
            [(f * g - d * i) / det, (a * i - c * g) / det, (c * d - a * f) / det],
            [(d * h_ - e * g) / det, (b * g - a * h_) / det, (a * e - b * d) / det]]


def repair_check():
    import numpy as np
    print("-- ③ 修复定位测试：对偶荷载（ℓ* 使 load(p)ᵀx_q ≡ ∫f_p q）--")
    for per in [False, True]:
        for n in [1, 3, 4]:
            ch = P.chain1d(n, Frac(1, n), periodic=per, exact=True)
            data = P.chain1d_data(ch)
            bstar, lstar = dual_load_1d(ch, data)
            # 用对偶荷载替换 rhs（energy 行不动）
            unk = P.chain1d_unknowns(ch)
            rows = P.chain1d_rows(ch, data, unk, flux=False)
            rows2 = []
            for (c, v, g, t) in rows:
                if g == "mean":
                    v = bstar[t[1]][t[0]]
                elif g == "moment":
                    v = lstar[t[2]][t[1]][t[0]]
                rows2.append((c, v, g, t))
            eff = [(c, v) for (c, v, g, t) in rows2 if c]
            A = np.zeros((len(eff), len(unk)))
            rhs = np.zeros(len(eff))
            for r, (c, v) in enumerate(eff):
                for ui, val in c.items():
                    A[r, ui] += float(val)
                rhs[r] = float(v)
            sol, *_ = np.linalg.lstsq(A, rhs, rcond=None)
            rr = float(np.abs(A @ sol - rhs).max())
            # 原始（spec）荷载对照
            eff0 = [(c, v) for (c, v, g, t) in rows if c]
            A0 = np.zeros((len(eff0), len(unk)))
            rhs0 = np.zeros(len(eff0))
            for r, (c, v) in enumerate(eff0):
                for ui, val in c.items():
                    A0[r, ui] += float(val)
                rhs0[r] = float(v)
            sol0, *_ = np.linalg.lstsq(A0, rhs0, rcond=None)
            rr0 = float(np.abs(A0 @ sol0 - rhs0).max())
            record("F1-repair-targeting",
                   f"1D {'周期' if per else 'Dirichlet'} n={n}",
                   "行残差 spec 荷载 → 对偶荷载",
                   f"{rr0:.3e} → {rr:.3e}", "对偶荷载应显著变小/归零（红灯定位）",
                   "n.a.")


# ==========================================================================
# ④ 拓扑核（不依赖行组的可判部分）
# ==========================================================================
def topo_kernel():
    import sympy as sp
    from sympy.polys.matrices import DomainMatrix
    print("-- ④ 拓扑核：ker G 与 ker A_ref = 常数（精确）--")
    for tag, ch, per in [("1D 周期 n=3", P.chain1d(3, Frac(1, 3), periodic=True, exact=True), True),
                         ("1D Dirichlet n=3", P.chain1d(3, Frac(1, 3), periodic=False, exact=True), False)]:
        n, nf = ch["n"], ch["nf"]
        G = P.chain1d_G(ch)
        rank_g = len(DomainMatrix.from_Matrix(G).convert_to(sp.QQ).rref()[1])
        null_g = (n + 2 * n) - rank_g           # ker G = 右零空间
        e = sp.zeros(n + 2 * n, 1)
        for k in range(n):
            e[k] = 1
        ker_ok = all(sp.simplify(t) == 0 for t in (G * e))
        record("P2-topology", tag, "nullity(G)（ℚ 精确）", null_g,
               "=1（周期：常数模）/ =0（Dirichlet）", "green" if null_g == (1 if per else 0) else "red")
        # A_ref = Gᵀ W_0 G 核
        w0z = P.chain1d_w0(ch)
        W0 = sp.diag(*[sp.nsimplify(w) for w in w0z])
        Aref = G.T * W0 * G
        null_ar = Aref.shape[0] - len(DomainMatrix.from_Matrix(Aref).convert_to(sp.QQ).rref()[1])
        record("P2-topology", tag, "nullity(A_ref=GᵀW_0G)（ℚ 精确）", null_ar,
               "=1（周期）/ =0（Dirichlet）", "green" if null_ar == (1 if per else 0) else "red")


# ==========================================================================
# ⑤ M1/M2 闭式对账（不依赖设计程序；op1-hunt §5 规范读法）
# ==========================================================================
def m1_m2_closed_form():
    import sympy as sp
    print("-- ⑤ M1/M2 op1-hunt 闭式对账（逐胞局部，p=x²，p''=2）--")
    n = 6
    h = Frac(1, n)
    pp2 = Frac(2)
    closed = (h ** 3 / 6) * pp2 ** 2
    x = sp.Symbol("x")
    gaps1, gaps2 = [], []
    for i in range(n):
        xa, xb = Frac(i) * h, Frac(i + 1) * h
        za, zb = h * (2 * xa), h * (2 * xb)          # z = h p'(x_face)
        exact_i = sp.integrate(4 * x ** 2, (x, sp.nsimplify(xa), sp.nsimplify(xb)))
        two_i = sp.nsimplify((za * za + zb * zb) / (2 * h))          # 纯两点 w=1/h（对半分）
        mut2_i = sp.nsimplify((za + zb) ** 2 / (4 * h) + (zb - za) ** 2 / (4 * h))  # 1/12→1/4
        gaps1.append(sp.simplify(two_i - exact_i))
        gaps2.append(sp.simplify(mut2_i - exact_i))
    ok1 = all(g == closed for g in gaps1)
    ok2 = all(g == closed for g in gaps2)
    record("M1-mutation", "1D 等距链 逐胞（op1-hunt §5 闭式对账）",
           "纯两点 w=1/h 逐胞缺口 vs (h³/6)(p'')²", f"{gaps1[0]} vs {closed}（逐位 {ok1}）",
           "逐位相等（必须红：缺口≠0）", "red" if gaps1[0] != 0 and ok1 else "n.a.")
    record("M2-mutation", "1D 等距链 逐胞（闭式对账）",
           "1/12→1/4 逐胞缺口 vs (h³/6)(p'')²", f"{gaps2[0]} vs {closed}（逐位 {ok2}）",
           "逐位相等（必须红：缺口≠0）", "red" if gaps2[0] != 0 and ok2 else "n.a.")
    record("M2-mutation", "M1/M2 符号关系（spec 按『反号』预期）",
           "gap(M1) 与 gap(M2) 符号", f"M1={gaps1[0]}, M2={gaps2[0]}（同号 +）",
           "如实记账（spec『反号』与实测口径不符，雾区）", "n.a.")


if __name__ == "__main__":
    cert_data_level()
    cert_farkas()
    repair_check()
    topo_kernel()
    m1_m2_closed_form()
    print("postmortem done.")


# ==========================================================================
# ⑥ salvage 旁记：对偶荷载修复后的 1D 锚回归（非 spec 口径，仅供构造者参考）
# ==========================================================================
def salvage_anchor():
    import sympy as sp
    print("-- ⑥ salvage 旁记：对偶荷载 + 强制行组 → 凝聚锚（期望 (1/6h)tridiag(1,4,1)）--")
    n = 8
    h = Frac(1, n)
    ch = P.chain1d(n, h, periodic=False, exact=True)   # Dirichlet：对偶荷载可行（周期侧无解）
    data = P.chain1d_data(ch)
    bstar, lstar = PM_dual = dual_load_1d(ch, data)
    unk = P.chain1d_unknowns(ch)
    rows = P.chain1d_rows(ch, data, unk, flux=False)
    rows2 = []
    for (c, v, g, t) in rows:
        if g == "mean":
            v = bstar[t[1]][t[0]]
        elif g == "moment":
            v = lstar[t[2]][t[1]][t[0]]
        rows2.append((c, v, g, t))
    w0z = P.chain1d_w0(ch)
    solved = P.chain1d_solve_exact(ch, data, unk, rows2, w0z)
    if solved is None:
        record("F8-anchor-salvage", "1D 等距链 n=6（对偶荷载，旁记）", "行组可行",
               "不可行", "可行", "n.a.", scope="salvage（非 spec 荷载口径）")
        return
    W, sol, nullW = solved
    nf = ch["nf"]
    H = W[:nf, :nf]
    C = W[:nf, nf:]
    Mm = W[nf:, nf:]
    Minv = sp.zeros(2 * n, 2 * n)
    for K in range(n):
        blk = Mm[2 * K:2 * K + 2, 2 * K:2 * K + 2]
        det = sp.simplify(blk.det())
        if det == 0:
            record("F8-anchor-salvage", "1D 等距链 n=6（对偶荷载，旁记）", "M 块可逆",
                   "奇异", "可逆", "n.a.", scope="salvage")
            return
        Minv[2 * K:2 * K + 2, 2 * K:2 * K + 2] = blk.adjugate() / det
    Heff = sp.simplify(H - C * Minv * C.T)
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
    record("F8-anchor-salvage", "1D 等距链 n=6（对偶荷载，旁记）",
           "max|H_eff − (1/6h)tridiag(1,4,1)|", err, "0（ℚ 精确）",
           "green" if err == 0 else "red", scope="salvage（非 spec 荷载口径，旁记）")
    # W ≻ 0
    pd = P.exact_pd_check(W)
    record("P2-W-positive-salvage", "1D 等距链 n=6（对偶荷载，旁记）", "W_h ≻ 0（Sylvester）",
           pd, "True", "green" if pd else "red", scope="salvage（旁记）")
    # 复现 p=x²（精确）
    Gq = P.chain1d_G(ch)
    Aq = Gq.T * W * Gq
    bi = 2
    x_ex = sp.Matrix([data["ub"][bi][k] for k in range(n)] +
                     [data["mm"][bi][a][k] for k in range(n) for a in range(2)])
    load = sp.Matrix([bstar[bi][k] for k in range(n)] +
                     [lstar[bi][a][k] for k in range(n) for a in range(2)])
    gv = sp.Matrix([data["g"][bi][f] for f in range(nf)] + [0] * 2 * n)
    try:
        xsol = Aq.gauss_jordan_solve(load - Gq.T * W * gv)[0]
        err0 = max(abs(xsol[i] - x_ex[i]) for i in range(x_ex.shape[0]))
        record("P3-repro-salvage", "1D 等距链 n=6（对偶荷载，旁记）", "复现 p=x² max|x−x_p|",
               err0, "0（ℚ）", "green" if err0 == 0 else "red", scope="salvage（旁记）")
    except Exception as e:
        record("P3-repro-salvage", "1D 等距链 n=6（对偶荷载，旁记）", "复现求解",
               f"失败 {e}", "可解", "n.a.", scope="salvage（旁记）")


if __name__ == "__main__":
    pass
