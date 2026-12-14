#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""anq-1 反例探索（精确有理）：用 spec 主定义 E = Σ_K 𝔊_K[(∇R_K u)^TΛ(∇R_K u)]，
r = ∇_u E，检验 P3 残差精确 r_K = −∫_K div(Λ∇p)（F2 通量精确 ⇒ 此式，P1 已证）。
一切 ℚ 精确，零浮点。"""
import itertools
from fractions import Fraction as F

def mom(p):
    if p % 2 == 1: return F(0)
    return F(1, 2**p * (p+1))

def avg_mono(m, i):
    # x^m 在以整数 i 为中心、宽 1 的胞上的平均
    num = (2*i+1)**(m+1) - (2*i-1)**(m+1)
    return F(num, 2**(m+1) * (m+1))

def xinv(m, o):
    # 1D 反平均映射（h=1）：o ∈ {-1,0,1}
    if m == 0: return { -1: F(-1,24), 0: F(13,12), 1: F(-1,24) }[o]
    if m == 1: return { -1: F(-1,2), 0: F(0), 1: F(1,2) }[o]
    if m == 2: return { -1: F(1,2), 0: F(-1), 1: F(1,2) }[o]
    return F(0)

OFFS = (-1, 0, 1)

def make_u(pw):
    # pw: dict {(a,b): coeff} → 胞平均数据 u(i,j)
    def u(i, j):
        s = F(0)
        for (a, b), c in pw.items():
            s += c * avg_mono(a, i) * avg_mono(b, j)
        return s
    return u

def cfun(u, m, n, i, j):
    s = F(0)
    for o1 in OFFS:
        for o2 in OFFS:
            s += xinv(m, o1) * xinv(n, o2) * u(i+o1, j+o2)
    return s

def ecoef(Lam, m, n, mp, np_):
    a, b, c = Lam
    s = F(0)
    if m >= 1 and mp >= 1:
        s += a * m * mp * mom(m+mp-2) * mom(n+np_)
    if m >= 1 and np_ >= 1:
        s += b * m * np_ * mom(m+mp-1) * mom(n+np_-1)
    if mp >= 1 and n >= 1:
        s += b * mp * n * mom(m+mp-1) * mom(n+np_-1)
    if n >= 1 and np_ >= 1:
        s += c * n * np_ * mom(m+mp) * mom(n+np_-2)
    return s

def ecell(u, Lam, i, j):
    cs = {}
    for m in range(3):
        for n in range(3):
            cs[(m, n)] = cfun(u, m, n, i, j)
    s = F(0)
    for m in range(3):
        for n in range(3):
            for mp in range(3):
                for np_ in range(3):
                    s += ecoef(Lam, m, n, mp, np_) * cs[(m, n)] * cs[(mp, np_)]
    return s

def r_cell(u, Lam, ki, kj):
    # r = ∇_u E 在胞 (ki,kj)：Σ_L ∂E_L/∂u(ki,kj)，L ∈ {ki±1,kj±1}
    s = F(0)
    for l1 in OFFS:
        for l2 in OFFS:
            L = (ki - l1, kj - l2)   # 窗口偏移 o = K − L = (l1,l2)
            cs = {}
            for m in range(3):
                for n in range(3):
                    cs[(m, n)] = cfun(u, m, n, L[0], L[1])
            d = F(0)
            for m in range(3):
                for n in range(3):
                    for mp in range(3):
                        for np_ in range(3):
                            e = ecoef(Lam, m, n, mp, np_)
                            if e == 0: continue
                            d += e * (cs[(m, n)] * xinv(mp, l1) * xinv(np_, l2)
                                      + cs[(mp, np_)] * xinv(m, l1) * xinv(n, l2))
            s += d
    return s

def div_int(Lam, pw, i, j):
    # −∫_K div(Λ∇p)：div(Λ∇p) = a p_xx + 2b p_xy + c p_yy 的胞积分
    a, b, c = Lam
    # p = Σ k x^a y^b ⇒ p_xx = Σ k a(a−1)x^{a−2}y^b ...
    s = F(0)
    for (aa, bb), k in pw.items():
        if aa >= 2: s += k * aa * (aa-1) * avg_mono(aa-2, i) * avg_mono(bb, j)
        if aa >= 1 and bb >= 1: s += 2 * k * aa * bb * avg_mono(aa-1, i) * avg_mono(bb-1, j)
        if bb >= 2: s += k * bb * (bb-1) * avg_mono(aa, i) * avg_mono(bb-2, j)
    return -(a * s if False else s)  # 占位，下面直接乘 Λ

def div_full(Lam, pw, i, j):
    a, b, c = Lam
    sxx = F(0); sxy = F(0); syy = F(0)
    for (aa, bb), k in pw.items():
        if aa >= 2: sxx += k * aa * (aa-1) * avg_mono(aa-2, i) * avg_mono(bb, j)
        if aa >= 1 and bb >= 1: sxy += k * aa * bb * avg_mono(aa-1, i) * avg_mono(bb-1, j)
        if bb >= 2: syy += k * bb * (bb-1) * avg_mono(aa, i) * avg_mono(bb-2, j)
    return -(a * sxx + 2 * b * sxy + c * syy)

# ---- 精确面通量（F̂ = −∫_σ Λ∇p·n_out）与离散散度 D^T F̂ ----
def flux_x(pw, Lam, i, j):
    # x 面 (i+1/2, j) 全面积分：F̂ = −∫_σ Λ∇p·n_out，n_out=+x（相对胞 (i,j)）
    # p_x 于 x=i+1/2 点值 × y 胞积分
    a, b, c = Lam
    xf = F(2*i+1, 2)
    s = F(0)
    for (aa, bb), k in pw.items():
        if aa >= 1: s += k * aa * xf**(aa-1) * avg_mono(bb, j)
    sy = F(0)
    for (aa, bb), k in pw.items():
        if bb >= 1: sy += k * bb * xf**aa * avg_mono(bb-1, j)
    return -(a * s + b * sy)

def flux_y(pw, Lam, i, j):
    # y 面 (i, j+1/2)：n_out=+y（相对胞 (i,j)）
    a, b, c = Lam
    yf = F(2*j+1, 2)
    sx = F(0)
    for (aa, bb), k in pw.items():
        if aa >= 1: sx += k * aa * avg_mono(aa-1, i) * yf**bb
    sy = F(0)
    for (aa, bb), k in pw.items():
        if bb >= 1: sy += k * bb * avg_mono(aa, i) * yf**(bb-1)
    return -(b * sx + c * sy)

def ddiv_fexact(pw, Lam, i, j):
    return (flux_x(pw, Lam, i, j) - flux_x(pw, Lam, i-1, j)
            + flux_y(pw, Lam, i, j) - flux_y(pw, Lam, i, j-1))

if __name__ == "__main__":
    monos = {}
    for a in range(3):
        for b in range(3):
            monos[(a, b)] = {(a, b): F(1)}
    Lams = [(2,1,3), (1,0,1), (2,0,3), (1,1,2), (2,1,1), (0,1,0), (1,1,1), (3,-2,5)]
    print("=== 校准：好单项式（通量精确 7 个）残差应精确 ===")
    for mk, pw in monos.items():
        for Lam in [(2,1,3), (1,0,1)]:
            u = make_u(pw)
            ok = True; worst = F(0); wcell=None
            for i in range(-1, 3):
                for j in range(-1, 3):
                    d = r_cell(u, Lam, i, j) - div_full(Lam, pw, i, j)
                    if d != 0: ok = False
                    if abs(d) > abs(worst): worst = d; wcell=(i,j)
            print(f"mono{mk} Lam={Lam}: {'EXACT' if ok else 'DEFECT'} worst={worst} at {wcell}")

    print("\n=== F2 死点搜索：逐 Λ × 单项式 ===")
    for Lam in Lams:
        for mk, pw in monos.items():
            u = make_u(pw)
            worst = F(0); wcell = None
            for i in range(-1, 3):
                for j in range(-1, 3):
                    d = r_cell(u, Lam, i, j) - div_full(Lam, pw, i, j)
                    if abs(d) > abs(worst): worst = d; wcell = (i, j)
            if worst != 0:
                print(f"mono{mk} Lam={Lam}: DEFECT worst={worst} at cell {wcell}")
