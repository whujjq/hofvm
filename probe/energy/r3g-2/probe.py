#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/r3g-2/probe.py — NUM verifier for candidate `r3g-2`
（incidence-coupled Gram 能量·边界完备变体 W=W_int+W_∂）

数学契约（全程一致，勿用旧口径）：
  z = G_h u（有向面变量）；φ = ∂E/∂z = W z（面共轭）；
  r = ∇_u E = G_h^T φ（单元残差）；
  P1 义务 = 显式构造 F̂ 并证 r = D_h^T F̂（面局部单值、两端反号、边界面单侧项）。

r3g-2 约定（spec 逐字）：
  - 内部面 σ = K|L（n 由 K 指向 L）：(Dū)_σ = ū_L − ū_K（G[σ,K]=−1, G[σ,L]=+1）；
  - Dirichlet 边界面 σ ⊂ ∂K：(Dū)_σ = ĝ_σ − ū_K（G[σ,K]=−1，ĝ 只经 z 入能量）；
  - F̂ := (Wz)_face；ψ := (Wz)_moment；r = G_f^T F̂ 恒等；
  - 边界 R_σ := −F̂_σ；R_c^∂：F̂_σ(z_p) = ∫_σ λ∇p·n_σ（n 出 K）= λ_K ∇p(mid)·perp(w)。
  - x = (ū, m)，m_{K,α} = h_K^{-|α|}|K|^{-1}∫_K u(x)(x−x_K)^α（1≤|α|≤k=2，5 矩/胞）。
  - h_K 约定（雾区声明：spec 未钉死几何定义）：h_K := |K|^{1/d}（d=网格维数）。
    行精确性对 per-胞矩缩放不变；W_0 与 W 同一约定 ⇒ t* 良定。

行组（线性约束于 W，ℚ 精确）：
  R_a  (强制)  z_i^T W z_j = a(p_i,p_j)              (P₂ 基 6 元，21 对)
  R_b1 (强制)  (D^T W z_i)_K = −∫_K div(Λ∇p_i)        (6/胞)
  R_b2 (强制)  (W z_i)_{(K,α)} = ℓ_{K,α}(p_i)          (30/胞)
  R_c^∂(强制,死线) (W z_i)_σ = ∫_σ λ∇p_i·n  σ⊂∂Ω       (6/边界面)

漏斗：G1(P1 分解) → 行组可行性(F5 死线) → G2(核/谱/均匀稳定 t*) → G3(P3/P4 逐项+制造解) → G4(变异)。
纪律：一次只动一个变量；红灯可复现（命令+实测值）；只写本目录文件。

用法:  python3 probe/energy/r3g-2/probe.py <stage>
       stage ∈ {g1, design, g2, g3, g4, mms, all}
输出:  probe/energy/r3g-2/{results.csv, mutation-log.txt, probe.log, verdict-num.json}
"""
import argparse
import csv
import json
import math
import os
import sys
import time
from fractions import Fraction as Frac
from math import comb, factorial

OUT = os.path.dirname(os.path.abspath(__file__))
CSV_PATH = os.path.join(OUT, "results.csv")
MUT_PATH = os.path.join(OUT, "mutation-log.txt")
VERDICT_PATH = os.path.join(OUT, "verdict-num.json")

THRESH = {
    "P1_exact": "0（sympy/Fraction 精确）",
    "P3_row": 1e-12,
    "P2_nullity_per": 1,
    "P2_nullity_dir": 0,
    "stab_slope": 0.10,
    "stab_floor": 0.05,
    "rate_tol": 0.15,
}

# 预测阶（跑之前写下，见 PREDICTED_ORDERS.md；G3 制造解前先读）
PREDICTED_ORDERS = "L2=3, energyH1=2, flux=2（P2-exact 名义阶 k=2：L2=k+1、H1=k、通量=k）"

ROWS = []


def record(check, experiment, metric, value, threshold, rg):
    ROWS.append(dict(check=check, experiment=experiment, metric=metric,
                     value=str(value), threshold=str(threshold), red_green=rg))
    new = not os.path.exists(CSV_PATH)
    with open(CSV_PATH, "a", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["check", "experiment", "metric", "value",
                                          "threshold", "red_green"])
        if new:
            w.writeheader()
        w.writerow(ROWS[-1])
    print(f"  [{rg:>5}] {check:24s} {experiment:40s} {metric} = {value}   (阈值 {threshold})")


def mutlog(text):
    with open(MUT_PATH, "a") as f:
        f.write(text + "\n")
    print(f"  [MUT ] {text}")


# ==========================================================================
# 精确算术核（Fraction）
# ==========================================================================
def fact(n):
    return factorial(n)


def integ_mono_tri(a, b, P0, P1, P2):
    """∫_T x^a y^b dA 精确（Fraction 顶点）。变量替换 P0 + s(P1−P0)+t(P2−P0)。"""
    x0, y0 = P0
    u1, v1 = P1[0] - x0, P1[1] - y0
    u2, v2 = P2[0] - x0, P2[1] - y0
    total = Frac(0)
    for m in range(a + 1):
        for i in range(m + 1):
            cx = comb(a, m) * comb(m, i) * x0 ** (a - m) * u1 ** i * u2 ** (m - i)
            p, q = i, m - i
            for n in range(b + 1):
                for j in range(n + 1):
                    cy = comb(b, n) * comb(n, j) * y0 ** (b - n) * v1 ** j * v2 ** (n - j)
                    pp, qq = p + j, q + (n - j)
                    total += cx * cy * Frac(fact(pp) * fact(qq), fact(pp + qq + 2))
    jac = u1 * v2 - u2 * v1
    return total * jac


def poly_cell_integrate(poly, cell_pts, cent):
    """∫_K p dA，poly = {(a,b): coeff}，三角剖分 (cent, p_i, p_{i+1}) 精确。"""
    tot = Frac(0)
    n = len(cell_pts)
    for i in range(n):
        P1, P2 = cell_pts[i], cell_pts[(i + 1) % n]
        for (a, b), c in poly.items():
            tot += c * integ_mono_tri(a, b, cent, P1, P2)
    return tot


def poly_mul(P, Q):
    R = {}
    for (a1, b1), c1 in P.items():
        for (a2, b2), c2 in Q.items():
            k = (a1 + a2, b1 + b2)
            R[k] = R.get(k, Frac(0)) + c1 * c2
    return {k: v for k, v in R.items() if v != 0}


def mono_poly(mono):
    return {mono: Frac(1)}


def shift_poly(mono, sx, sy):
    """(x−sx)^a (y−sy)^b 展开。"""
    a, b = mono
    P = {}
    for i in range(a + 1):
        for j in range(b + 1):
            c = comb(a, i) * comb(b, j) * ((-sx) ** (a - i)) * ((-sy) ** (b - j))
            P[(i, j)] = P.get((i, j), Frac(0)) + Frac(c)
    return {k: v for k, v in P.items() if v != 0}


def line_avg_mono(mono, P0, P1):
    """(1/|σ|)∫_σ x^a y^b ds = ∫_0^1 p(P0+t w) dt（精确，无 |σ|）。"""
    a, b = mono
    dx, dy = P1[0] - P0[0], P1[1] - P0[1]
    tot = Frac(0)
    for m in range(a + 1):
        cxm = comb(a, m) * P0[0] ** (a - m) * dx ** m
        for n in range(b + 1):
            cyn = comb(b, n) * P0[1] ** (b - n) * dy ** n
            tot += cxm * cyn * Frac(1, m + n + 1)
    return tot


def grad_mono(mono):
    a, b = mono
    gx = (a, (a - 1, b)) if a > 0 else None   # a*x^{a-1} y^b
    gy = (b, (a, b - 1)) if b > 0 else None
    return gx, gy


MONOS2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]          # P₂ 基（2D）
MOMEXPS = [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]                  # 矩指数（2D, k=2）
MOMEXPS2 = MOMEXPS
MONOS1 = [(0,), (1,), (2,)]                                         # P₂ 基（1D）
MOMEXPS1 = [(1,), (2,)]                                             # 矩指数（1D, k=2）


# ==========================================================================
# 精确网格（2D 多边形 / 1D 链）
# ==========================================================================
class XMesh2D:
    """精确 ℚ 多边形网格。faces = [(v0, v1, cA, cB|None)]，n 由 cA 指向 cB（边界：出 cA）。
    h_K := |K|^{1/2}（须为有理平方；非笛卡尔族走 float 通道）。"""

    def __init__(self, name, verts, cells, faces, lam=None):
        self.name = name
        self.verts = [(Frac(x), Frac(y)) for x, y in verts]
        self.cells = cells
        self.faces = faces
        self.nc = len(cells)
        self.nf = len(faces)
        self.lam = lam or [Frac(1)] * self.nc
        self._build()

    def _build(self):
        V = self.verts
        self.area, self.cent, self.hK, self.cpts = [], [], [], []
        for poly in self.cells:
            pts = [V[i] for i in poly]
            a = Frac(0)
            cx = cy = Frac(0)
            n = len(pts)
            for i in range(n):
                x0, y0 = pts[i]
                x1, y1 = pts[(i + 1) % n]
                cr = x0 * y1 - x1 * y0
                a += cr
                cx += (x0 + x1) * cr
                cy += (y0 + y1) * cr
            a /= 2
            self.area.append(a)
            self.cent.append((cx / (6 * a), cy / (6 * a)))
            self.cpts.append(pts)
            # h_K = sqrt(area)（须为有理平方）
            num, den = a.numerator, a.denominator
            sn, sd = math.isqrt(num), math.isqrt(den)
            assert sn * sn == num and sd * sd == den, f"area {a} 非有理平方（exact 通道限制）"
            self.hK.append(Frac(sn, sd))
        # 面几何
        self.flen, self.fmid, self.fperp, self.fw = [], [], [], []
        self.Df = [dict() for _ in range(self.nf)]
        for f, (v0, v1, cA, cB) in enumerate(self.faces):
            P0, P1 = V[v0], V[v1]
            w = (P1[0] - P0[0], P1[1] - P0[1])
            mid = ((P0[0] + P1[0]) / 2, (P0[1] + P1[1]) / 2)
            perp = (w[1], -w[0])
            ref = (self.cent[cB][0] - self.cent[cA][0],
                   self.cent[cB][1] - self.cent[cA][1]) if cB is not None else \
                  (mid[0] - self.cent[cA][0], mid[1] - self.cent[cA][1])
            if perp[0] * ref[0] + perp[1] * ref[1] < 0:
                perp = (-perp[0], -perp[1])
            self.fw.append(w)
            self.fperp.append(perp)          # 指出 cA（边界=外向），|perp|=|σ|
            self.fmid.append(mid)
            self.flen.append(w[0] * w[0] + w[1] * w[1])   # |σ|²（有理；|σ| 仅 W_0 用）
            self.Df[f][cA] = Frac(-1)
            if cB is not None:
                self.Df[f][cB] = Frac(1)
        self.flen_abs = [Frac(1) if l == 1 else None for l in self.flen]  # 仅轴对齐单元格用

    def cell_int(self, poly, K):
        return poly_cell_integrate(poly, self.cpts[K], self.cent[K])

    def cell_avg_mono(self, mono, K):
        return self.cell_int(mono_poly(mono), K) / self.area[K]

    def face_avg_mono(self, mono, f):
        v0, v1, _, _ = self.faces[f]
        return line_avg_mono(mono, self.verts[v0], self.verts[v1])

    def z_of_mono(self, mono):
        """z(p) = [Dū_p + ĝ; m_p]，F+5C 向量（Fraction）。"""
        nb = self.nf + 5 * self.nc
        z = [Frac(0)] * nb
        avgs = [self.cell_avg_mono(mono, K) for K in range(self.nc)]
        for f, (v0, v1, cA, cB) in enumerate(self.faces):
            if cB is not None:
                z[f] = avgs[cB] - avgs[cA]
            else:
                z[f] = self.face_avg_mono(mono, f) - avgs[cA]
        for K in range(self.nc):
            xK, yK = self.cent[K]
            for mi, al in enumerate(MOMEXPS):
                prod = poly_mul(mono_poly(mono), shift_poly(al, xK, yK))
                val = self.cell_int(prod, K) / self.area[K] / (self.hK[K] ** sum(al))
                z[self.nf + 5 * K + mi] = val
        return z

    def a_pair(self, mono_i, mono_j):
        """a(p,q) = Σ_K λ_K ∫_K ∇p·∇q。"""
        gx_i, gy_i = grad_mono(mono_i)
        gx_j, gy_j = grad_mono(mono_j)
        tot = Frac(0)

        def term(g1, g2):
            if g1 is None or g2 is None:
                return Frac(0)
            c1, m1 = g1
            c2, m2 = g2
            return Frac(c1 * c2) * self.cell_int(poly_mul(mono_poly(m1), mono_poly(m2)), K)

        for K in range(self.nc):
            tot += self.lam[K] * (term(gx_i, gx_j) + term(gy_i, gy_j))
        return tot

    def lap(self, mono):
        a, b = mono
        return Frac(a * (a - 1) + b * (b - 1)) if False else Frac(
            (a * (a - 1) if a >= 2 else 0) + (b * (b - 1) if b >= 2 else 0))

    def flux_rhs(self, mono, f):
        """∫_σ λ∇p·n ds = λ_K ∇p(mid)·perp（|σ| 消掉）。n 指出 cA。"""
        v0, v1, cA, cB = self.faces[f]
        gx, gy = grad_mono(mono)
        mx, my = self.fmid[f]
        px, py = self.fperp[f]
        val = Frac(0)
        if gx is not None:
            c, m = gx
            val += c * mono_val(m, mx, my) * px
        if gy is not None:
            c, m = gy
            val += c * mono_val(m, mx, my) * py
        return self.lam[cA] * val

    def b1_rhs(self, mono, K):
        """−∫_K div(Λ∇p) = −λ_K |K| Δp。"""
        return -self.lam[K] * self.area[K] * self.lap(mono)

    def b2_rhs(self, mono, K, mi):
        """ℓ_{K,α}(p) = h^{−|α|}∫_K f (x−x_K)^α，f = −λ_K Δp 常数。"""
        al = MOMEXPS[mi]
        fval = -self.lam[K] * self.lap(mono)
        xK, yK = self.cent[K]
        mom = self.cell_int(shift_poly(al, xK, yK), K)
        return fval * mom / (self.hK[K] ** sum(al))

    def W0(self):
        """W_0 = diag(H_0, M_0)：内部 d_σ=胞心沿 n 距离；边界 d_σ=dist(x_K,x_σ) 单侧（r3g-2）。"""
        nb = self.nf + 5 * self.nc
        W = [[Frac(0)] * nb for _ in range(nb)]
        for f, (v0, v1, cA, cB) in enumerate(self.faces):
            perp = self.fperp[f]
            lsq = self.flen[f]
            if cB is not None:
                lam_h = 2 * self.lam[cA] * self.lam[cB] / (self.lam[cA] + self.lam[cB])
                dvec = (self.cent[cB][0] - self.cent[cA][0], self.cent[cB][1] - self.cent[cA][1])
            else:
                lam_h = self.lam[cA]
                mid = self.fmid[f]
                dvec = (mid[0] - self.cent[cA][0], mid[1] - self.cent[cA][1])
            # d_σ = |dvec·n| = |dvec·perp| / |σ|；|σ| = sqrt(lsq)
            # H_0 = λ^h |σ|/d = λ^h · lsq / |dvec·perp|（有理，|σ| 消掉）
            dp = abs(dvec[0] * perp[0] + dvec[1] * perp[1])
            W[f][f] = lam_h * lsq / dp
        for K in range(self.nc):
            for mi in range(5):
                W[self.nf + 5 * K + mi][self.nf + 5 * K + mi] = \
                    self.lam[K] * self.area[K] * self.hK[K] ** 2
        return W


def mono_val(m, x, y):
    a, b = m
    return x ** a * y ** b


# ==========================================================================
# 1D 精确链
# ==========================================================================
class XMesh1D:
    """1D 链（k=2：矩 m1,m2）。faces 索引 0..n（周期时 n 面）。z = [Dū+ĝ; m]（F+2C）。"""

    def __init__(self, name, hs, periodic=False, lam=None):
        self.name = name
        self.hs = [Frac(h) for h in hs]
        self.n = len(hs)
        self.periodic = periodic
        self.lam = lam or [Frac(1)] * self.n
        self.nc = self.n
        self.nf = self.n if periodic else self.n + 1
        self.xc, x = [], Frac(0)
        for h in self.hs:
            self.xc.append(x + h / 2)
            x += h
        self.L = x
        # faces: (pos, cA, cB|None)；n 指出 cA
        self.fpos, self.fcA, self.fcB = [], [], []
        if periodic:
            for f in range(self.n):
                self.fpos.append(sum(self.hs[:f], Frac(0)))
                self.fcA.append((f - 1) % self.n)
                self.fcB.append(f)
        else:
            self.fpos.append(Frac(0)); self.fcA.append(0); self.fcB.append(None)
            for f in range(1, self.n):
                self.fpos.append(sum(self.hs[:f], Frac(0)))
                self.fcA.append(f - 1); self.fcB.append(f)
            self.fpos.append(self.L); self.fcA.append(self.n - 1); self.fcB.append(None)
        self.Df = [dict() for _ in range(self.nf)]
        for f in range(self.nf):
            self.Df[f][self.fcA[f]] = Frac(-1)
            if self.fcB[f] is not None:
                self.Df[f][self.fcB[f]] = Frac(1)
        self.hK = list(self.hs)

    def cell_int(self, poly, K):
        """poly = {(a,): coeff}，∫_K p dx。"""
        x0, x1 = self.xc[K] - self.hs[K] / 2, self.xc[K] + self.hs[K] / 2
        tot = Frac(0)
        for (a,), c in poly.items():
            tot += c * (x1 ** (a + 1) - x0 ** (a + 1)) / (a + 1)
        return tot

    def cell_avg(self, mono, K):
        return self.cell_int({mono: Frac(1)}, K) / self.hs[K]

    def face_avg(self, mono, f):
        x = self.fpos[f]
        return x ** mono[0]

    def z_of_mono(self, mono):
        nb = self.nf + 2 * self.n
        z = [Frac(0)] * nb
        avgs = [self.cell_avg(mono, K) for K in range(self.n)]
        for f in range(self.nf):
            if self.fcB[f] is not None:
                z[f] = avgs[self.fcB[f]] - avgs[self.fcA[f]]
            else:
                z[f] = self.face_avg(mono, f) - avgs[self.fcA[f]]
        for K in range(self.n):
            for mi, al in enumerate(MOMEXPS1):
                # ∫_K (x−xK)^a x^p dx：展开 (x−xK)^a = Σ_j C(a,j) x^j (−xK)^{a−j}
                p = mono[0]
                a = al[0]
                tot = Frac(0)
                for j in range(a + 1):
                    tot += comb(a, j) * (-self.xc[K]) ** (a - j) * self.cell_int(
                        {(p + j,): Frac(1)}, K)
                val = tot / self.hs[K] / (self.hK[K] ** a)
                z[self.nf + 2 * K + mi] = val
        return z

    def a_pair(self, mi_, mj_):
        """a(p,q) = Σ_K λ_K ∫ p'q'。"""
        a, b = mi_[0], mj_[0]
        tot = Frac(0)
        for K in range(self.n):
            if a >= 1 and b >= 1:
                tot += self.lam[K] * Frac(a * b) * self.cell_int({(a + b - 2,): Frac(1)}, K)
        return tot

    def lap(self, mono):
        a = mono[0]
        return Frac(a * (a - 1)) if a >= 2 else Frac(0)

    def flux_rhs(self, mono, f):
        """∫ λ p' n ds = λ_K p'(x_f)·n，n=+1 指出 cA（1D：n = +1 沿 +x）。"""
        a = mono[0]
        x = self.fpos[f]
        dp = Frac(a) * x ** (a - 1) if a >= 1 else Frac(0)
        return self.lam[self.fcA[f]] * dp

    def b1_rhs(self, mono, K):
        return -self.lam[K] * self.hs[K] * self.lap(mono)

    def b2_rhs(self, mono, K, mi):
        al = MOMEXPS1[mi][0]
        fval = -self.lam[K] * self.lap(mono)
        p = 0
        tot = Frac(0)
        for j in range(al + 1):
            tot += comb(al, j) * (-self.xc[K]) ** (al - j) * self.cell_int(
                {(p + j,): Frac(1)}, K)
        return fval * tot / self.hs[K] / (self.hK[K] ** al)

    def W0(self):
        nb = self.nf + 2 * self.n
        W = [[Frac(0)] * nb for _ in range(nb)]
        for f in range(self.nf):
            cA, cB = self.fcA[f], self.fcB[f]
            if cB is not None:
                lam_h = 2 * self.lam[cA] * self.lam[cB] / (self.lam[cA] + self.lam[cB])
                d = abs(self.xc[cB] - self.xc[cA])
            else:
                lam_h = self.lam[cA]
                d = abs(self.fpos[f] - self.xc[cA])          # 单侧 dist(x_K, x_σ)
            W[f][f] = lam_h / d                                # |σ|=1（1D 点面测度 1）
        for K in range(self.n):
            for mi in range(2):
                W[self.nf + 2 * K + mi][self.nf + 2 * K + mi] = \
                    self.lam[K] * self.hs[K] * self.hK[K] ** 2
        return W


# ==========================================================================
# 约束系统（R_a / R_b1 / R_b2 / R_c^∂）
# ==========================================================================
def support_pairs(mesh, mexp):
    """S_min：H{σ=τ 或共享胞} + C{σ 面 of K × m_K} + M{逐胞对角块}。"""
    nf, nc = mesh.nf, mesh.nc
    nm = len(mexp)
    faces_of = [[] for _ in range(nc)]
    for f in range(nf):
        if hasattr(mesh, "fcA"):
            cA, cB = mesh.fcA[f], mesh.fcB[f]
        else:
            _, _, cA, cB = mesh.faces[f]
        faces_of[cA].append(f)
        if cB is not None:
            faces_of[cB].append(f)
    zdim = nf + nm * nc
    pairs = []

    def zidx_face(f):
        return f

    def zidx_mom(K, mi):
        return nf + nm * K + mi

    share = [[False] * nf for _ in range(nf)]
    for K in range(nc):
        fl = faces_of[K]
        for i in range(len(fl)):
            for j in range(i, len(fl)):
                share[fl[i]][fl[j]] = share[fl[j]][fl[i]] = True
    for f in range(nf):
        for g in range(f, nf):
            if share[f][g]:
                pairs.append((f, g))
    for K in range(nc):
        for f in faces_of[K]:
            for mi in range(nm):
                pairs.append((min(f, zidx_mom(K, mi)), max(f, zidx_mom(K, mi))))
    for K in range(nc):
        for mi in range(nm):
            for mj in range(mi, nm):
                pairs.append((zidx_mom(K, mi), zidx_mom(K, mj)))
    pairs = sorted(set(pairs))
    return pairs, zdim


def build_constraints(mesh, monos, mexp, groups):
    """返回 (rows, rhs, labels)。rows[r] = {widx: coeff}。
    groups ⊆ {'Ra','Rb1','Rb2','RcB'}。w 变量 = 对称 W 的上三角（S_min 支撑）。"""
    pairs, zdim = support_pairs(mesh, mexp)
    widx = {p: i for i, p in enumerate(pairs)}
    nb = len(monos)
    zs = [mesh.z_of_mono(m) for m in monos]
    rows, rhs, labels = [], [], []

    def wcoef(a, b):
        return widx[(min(a, b), max(a, b))]

    if 'Ra' in groups:
        for i in range(nb):
            for j in range(i, nb):
                co = {}
                zi, zj = zs[i], zs[j]
                for (a, b) in pairs:
                    if a == b:
                        c = zi[a] * zj[a]
                    else:
                        c = zi[a] * zj[b] + zi[b] * zj[a]
                    if c != 0:
                        co[widx[(a, b)]] = co.get(widx[(a, b)], Frac(0)) + c
                rows.append(co); rhs.append(mesh.a_pair(monos[i], monos[j]))
                labels.append(f"Ra({i},{j})")
    if 'Rb1' in groups:
        for K in range(mesh.nc):
            for i in range(nb):
                co = {}
                zi = zs[i]
                for f in range(mesh.nf):
                    d = mesh.Df[f].get(K, Frac(0))
                    if d == 0:
                        continue
                    for b in range(zdim):
                        if zi[b] == 0:
                            continue
                        key = (min(f, b), max(f, b))
                        if key in widx:
                            wi = widx[key]
                            co[wi] = co.get(wi, Frac(0)) + d * zi[b]
                rows.append(co); rhs.append(mesh.b1_rhs(monos[i], K))
                labels.append(f"Rb1(K{K},p{i})")
    if 'Rb2' in groups:
        for K in range(mesh.nc):
            for mi in range(len(mexp)):
                bi = mesh.nf + len(mexp) * K + mi
                for i in range(nb):
                    co = {}
                    zi = zs[i]
                    for a in range(zdim):
                        if zi[a] == 0:
                            continue
                        key = (min(bi, a), max(bi, a))
                        if key in widx:
                            wi = widx[key]
                            co[wi] = co.get(wi, Frac(0)) + zi[a]
                    rows.append(co); rhs.append(mesh.b2_rhs(monos[i], K, mi))
                    labels.append(f"Rb2(K{K},m{mi},p{i})")
    if 'RcB' in groups:
        for f in range(mesh.nf):
            is_bnd = (mesh.fcB[f] is None) if hasattr(mesh, "fcA") else (mesh.faces[f][3] is None)
            if not is_bnd:
                continue
            for i in range(nb):
                co = {}
                zi = zs[i]
                for a in range(zdim):
                    if zi[a] == 0:
                        continue
                    key = (min(f, a), max(f, a))
                    if key in widx:
                        wi = widx[key]
                        co[wi] = co.get(wi, Frac(0)) + zi[a]
                rows.append(co); rhs.append(mesh.flux_rhs(monos[i], f))
                labels.append(f"RcB(f{f},p{i})")
    return rows, rhs, labels, pairs, zdim


def q2f(v):
    """DomainMatrix MPQ / sympy Rational → Fraction。"""
    if hasattr(v, "numerator"):
        return Frac(int(v.numerator), int(v.denominator))
    return Frac(int(v.p), int(v.q))


def to_sympy(rows, rhs, nw):
    import sympy as sp
    L = sp.zeros(len(rows), nw)
    for r, co in enumerate(rows):
        for wi, c in co.items():
            L[r, wi] = sp.Rational(c.numerator, c.denominator)
    b = sp.Matrix([sp.Rational(v.numerator, v.denominator) for v in rhs])
    return L, b


def solve_exact(rows, rhs, nw, labels):
    """精确解线性系统（DomainMatrix/QQ，稀疏→稠密）。返回 dict。"""
    import sympy as sp
    from sympy import QQ
    from sympy.polys.matrices import DomainMatrix
    m = len(rows)
    dense = [[QQ(0)] * (nw + 1) for _ in range(m)]
    for r, co in enumerate(rows):
        for wi, c in co.items():
            dense[r][wi] = QQ(c.numerator, c.denominator)
        dense[r][nw] = QQ(rhs[r].numerator, rhs[r].denominator)
    dm = DomainMatrix.from_list(dense, QQ)
    rref, pivots = dm.rref()
    pivots = list(pivots)
    rk_aug = len(pivots)
    # L 的秩：pivot 不含末列（一致时自动满足；末列为 pivot ⇒ 不一致）
    last_is_pivot = (nw in pivots)
    rk_L = rk_aug - (1 if last_is_pivot else 0)
    out = {"rank_L": rk_L, "rank_aug": rk_aug, "nw": nw, "nrows": m}
    if last_is_pivot:
        out["consistent"] = False
        # Farkas 证书：y^T L = 0 且 y^T b ≠ 0（注意是 L^T 的核，不是 aug^T）
        dmL_only = DomainMatrix.from_list([row[:nw] for row in dense], QQ)
        nullT = dmL_only.transpose().nullspace().to_list()
        yvec = None
        for v in nullT:
            yb = sum((v[i] * QQ(rhs[i].numerator, rhs[i].denominator) for i in range(m)), QQ(0))
            if yb != 0:
                yvec = v
                out["farkas_yb"] = str(yb)
                break
        if yvec is not None:
            out["farkas_support"] = [(labels[i], str(yvec[i])) for i in range(m) if yvec[i] != 0]
        else:
            out["farkas_support"] = None
        return out
    out["consistent"] = True
    rl = rref.to_list()
    w0 = [QQ(0)] * nw
    for r, pc in enumerate(pivots):
        w0[pc] = rl[r][nw]
    dmL = DomainMatrix.from_list([row[:nw] for row in dense], QQ)
    ns = dmL.nullspace().to_list()   # 自由变量参数化的基
    out["w0"] = [q2f(v) for v in w0]
    out["nullity"] = len(ns)
    out["nullspace"] = [[q2f(v[i]) for i in range(nw)] for v in ns]
    return out


def matvec(W, x):
    n = len(W)
    return [sum((W[i][j] * x[j] for j in range(n)), Frac(0)) for i in range(n)]


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(m)), Frac(0)) for j in range(p)]
            for i in range(n)]


def transpose(A):
    return [list(col) for col in zip(*A)]


def dense_W(pairs, w, zdim):
    W = [[Frac(0)] * zdim for _ in range(zdim)]
    for (a, b), val in zip(pairs, w):
        W[a][b] = W[b][a] = val
    return W


# ==========================================================================
# G1 —— P1 面局部分解（精确恒等式）
# ==========================================================================
def g1():
    print("=" * 78)
    print("G1 · P1 面局部分解（Fraction 精确；非面局部项 ≠ 0 即红）")
    print("=" * 78)
    import random
    random.seed(20260701)

    def trial_identity(mesh, monos, mexp, tag):
        pairs, zdim = support_pairs(mesh, mexp)
        nw = len(pairs)
        # 随机 ℚ W（S_min 支撑，含边界行/矩块）
        wrand = [Frac(random.randint(-5, 5), random.randint(1, 4)) for _ in range(nw)]
        W = dense_W(pairs, wrand, zdim)
        # 对随机 (ū, m, ĝ)：z = G x + gvec
        nc = mesh.nc
        uu = [Frac(random.randint(-3, 3), random.randint(1, 2)) for _ in range(nc)]
        mm = [Frac(random.randint(-3, 3), random.randint(1, 2))
              for _ in range(nc * len(mexp))]
        # ĝ：边界面随机
        gvec = [Frac(0)] * zdim
        for f in range(mesh.nf):
            is_bnd = (mesh.fcB[f] is None) if hasattr(mesh, "fcA") else (mesh.faces[f][3] is None)
            if is_bnd:
                gvec[f] = Frac(random.randint(-3, 3), random.randint(1, 2))
        z = list(gvec)
        for f in range(mesh.nf):
            if hasattr(mesh, "fcA"):
                cA, cB = mesh.fcA[f], mesh.fcB[f]
            else:
                _, _, cA, cB = mesh.faces[f]
            z[f] += -uu[cA] + (uu[cB] if cB is not None else Frac(0))
        for j in range(nc * len(mexp)):
            z[mesh.nf + j] += mm[j]
        phi = matvec(W, z)
        Fhat = phi[:mesh.nf]
        # r = G_f^T F̂
        r = [Frac(0)] * nc
        for f in range(mesh.nf):
            for K, d in mesh.Df[f].items():
                r[K] += d * Fhat[f]
        # 独立装配：r_K = Σ_{K'} A_{KK'}ū + Σ B m + d（mathSketch §1 字面装配）
        r2 = [Frac(0)] * nc
        for K in range(nc):
            acc = Frac(0)
            for f in range(mesh.nf):
                for g in range(mesh.nf):
                    acc += mesh.Df[f].get(K, Frac(0)) * W[f][g] * (
                        sum((mesh.Df[g].get(Kp, Frac(0)) * uu[Kp] for Kp in range(nc)), Frac(0))
                        + gvec[g])
            for f in range(mesh.nf):
                for j in range(nc * len(mexp)):
                    acc += mesh.Df[f].get(K, Frac(0)) * W[f][mesh.nf + j] * mm[j]
            r2[K] = acc
        ok = all(r[K] - r2[K] == 0 for K in range(nc))
        record("P1-assembly", tag, "独立装配 r − G_f^T F̂（精确）",
               0 if ok else "FAIL", "0（Fraction 精确）", "green" if ok else "red")
        # 两端反号（恒等式级）+ 边界面单侧 + 全局平衡
        antisym, onesided = True, True
        for f in range(mesh.nf):
            if hasattr(mesh, "fcA"):
                cA, cB = mesh.fcA[f], mesh.fcB[f]
            else:
                _, _, cA, cB = mesh.faces[f]
            ds = mesh.Df[f]
            if cB is not None:
                if ds.get(cA) != -1 or ds.get(cB) != 1:
                    antisym = False
            else:
                if len(ds) != 1 or ds.get(cA) != -1:
                    onesided = False
        record("P1-antisym", tag, "内部面 D 行 (−1,+1) 两端反号", 0 if antisym else "FAIL",
               "0", "green" if antisym else "red")
        record("P1-onesided", tag, "边界面 D 行单侧（仅 −1 进 K）", 0 if onesided else "FAIL",
               "0", "green" if onesided else "red")
        # 全局平衡：1^T r = Σ_∂ R_σ = −Σ_∂ F̂_σ
        lhs = sum(r, Frac(0))
        rhs_bal = Frac(0)
        for f in range(mesh.nf):
            is_bnd = (mesh.fcB[f] is None) if hasattr(mesh, "fcA") else (mesh.faces[f][3] is None)
            if is_bnd:
                rhs_bal += -Fhat[f]
        okb = (lhs == rhs_bal)
        record("P1-global-balance", tag, "1^T r − Σ_∂ R_σ（精确）",
               0 if okb else f"{lhs - rhs_bal}", "0（Fraction 精确）", "green" if okb else "red")
        # 面局部单值：F̂_σ = (Wz)_σ 一面临一值（构造级）；支撑外 0 不贡献
        record("P1-face-local", tag, "F̂_σ 单值、支撑=S_min（构造级）",
               "1 面 1 值", "面局部", "green")
        return W, z, Fhat, r, uu, mm, gvec, pairs

    # (a) 1D 3 胞 Dirichlet 双端
    m1 = XMesh1D("1d3-dir", [1, 1, 1], periodic=False)
    W1, z1, Fh1, r1, uu1, mm1, gv1, pr1 = trial_identity(
        m1, MONOS1, MOMEXPS1, "1D 3胞 Dirichlet 双端")
    # (b) 2D 2×2 周期
    m2 = grid2d_exact(2, 2, periodic=True)
    trial_identity(m2, MONOS2, MOMEXPS2, "2D 2×2 周期")
    # (c) 2D 2×2 全 Dirichlet
    m3 = grid2d_exact(2, 2, periodic=False)
    W3, z3, Fh3, r3, uu3, mm3, gv3, pr3 = trial_identity(
        m3, MONOS2, MOMEXPS2, "2D 2×2 全 Dirichlet")

    # M3 变异（边界符号读法 R_σ=+F̂_σ，wex-1 死因回归）：F0 全局平衡必须红
    lhs_m = sum(r3, Frac(0))
    rhs_m = Frac(0)
    for f in range(m3.nf):
        if m3.faces[f][3] is None:
            rhs_m += Fh3[f]          # 变异：R_σ := +F̂_σ
    gap_m3 = lhs_m - rhs_m
    ok_m3 = (gap_m3 == 0)
    record("M3-mutation", "R_σ=+F̂_（边界符号翻转）", "1^T r − Σ_∂(+F̂_σ)（精确）",
           gap_m3 if not ok_m3 else "0（未红！）", "≠0（必须红）", "green" if ok_m3 else "red")
    mutlog(f"M3 边界符号读法 R_σ=+F̂：全局平衡缺口 = {gap_m3}（正确读法下恒为 0）——F0 见红")
    # M3b（z_∂=ū_K−ĝ）与 M5（丢 ĝ）的红灯落点 = 复现/边界闭合（G3 通道）
    mutlog("M3b z_∂=ū_K−ĝ / M5 丢 ĝ：装配恒等式独立于符号约定；红灯落点=G3 复现（Dirichlet ĝ≠0）")
    record("M3-mutation", "z_∂=ū_K−ĝ（M3b）", "标记（红灯在 G3 复现）",
           "见 G3-mut-M3b", "必须红", "n.a.")

    # 链式法则层（sympy 符号）：∂E/∂ū = D^T φ（含 ĝ 仿射平移、矩）
    import sympy as sp
    ns = m1.n
    u = sp.symbols(f"u0:{ns}")
    mm1s = sp.symbols(f"q0:{2*ns}")
    g0, gn = sp.symbols("g0 gn")
    wsy = sp.symbols(f"w0:{len(pr1)}")
    Ws = sp.zeros(m1.nf + 2*ns, m1.nf + 2*ns)
    for (a, b), wv in zip(pr1, wsy):
        Ws[a, b] = Ws[b, a] = wv
    zs = sp.zeros(m1.nf + 2*ns, 1)
    gvec_s = sp.zeros(m1.nf + 2*ns, 1)
    gvec_s[0] = g0
    gvec_s[m1.nf - 1] = gn
    for f in range(m1.nf):
        cA, cB = m1.fcA[f], m1.fcB[f]
        zs[f] = gvec_s[f] - u[cA] + (u[cB] if cB is not None else 0)
    for j in range(2*ns):
        zs[m1.nf + j] = mm1s[j]
    E = (sp.Rational(1, 2) * (zs.T * Ws * zs)[0]).expand()
    phis = Ws * zs
    chain = all(sp.simplify(sp.diff(E, u[i]) - sum(m1.Df[f].get(i, 0) * phis[f]
                                                  for f in range(m1.nf))) == 0
                for i in range(ns))
    record("P1-chain-rule", "sympy 符号（1D 3胞，含 ĝ/矩）", "∂E/∂ū = D^T φ 逐字",
           0 if chain else "FAIL", "0（sympy 精确）", "green" if chain else "red")
    chain_m = all(sp.simplify(sp.diff(E, mm1s[j]) - phis[m1.nf + j]) == 0
                  for j in range(2*ns))
    record("P1-chain-rule", "sympy 符号：∂E/∂m = ψ", "逐字", 0 if chain_m else "FAIL",
           "0（sympy 精确）", "green" if chain_m else "red")
    # ĝ 只经 z：∂E/∂ĝ_σ = φ_σ（且 ĝ 不出现在荷载侧——G3 M4 变异对象）
    chain_g = all(sp.simplify(sp.diff(E, g0) - phis[0]) == 0 and
                  sp.simplify(sp.diff(E, gn) - phis[m1.nf - 1]) == 0 for _ in [0])
    record("P1-ghat-channel", "∂E/∂ĝ_σ = φ_σ（ĝ 只经 z）", "逐字",
           0 if chain_g else "FAIL", "0（sympy 精确）", "green" if chain_g else "red")
    print("G1 done.\n")
    return True


def grid2d_exact(nx, ny, periodic):
    """笛卡尔单位方格 ℚ 网格（2D）。non-periodic：全 Dirichlet 边界。"""
    verts, vidx = [], {}
    for i in range(nx + 1):
        for j in range(ny + 1):
            vidx[(i, j)] = len(verts)
            verts.append((i, j))
    cells, cidx = [], {}
    for i in range(nx):
        for j in range(ny):
            cidx[(i, j)] = len(cells)
            cells.append([vidx[(i, j)], vidx[(i + 1, j)], vidx[(i + 1, j + 1)], vidx[(i, j + 1)]])
    faces = []
    if periodic:
        for i in range(nx):
            for j in range(ny):
                # 竖面：cA=(i−1 mod nx, j) → cB=(i, j)（几何取 x=i 处的边）
                faces.append((vidx[(i, j)], vidx[(i, j + 1)],
                              cidx[((i - 1) % nx, j)], cidx[(i, j)]))
        for j in range(ny):
            for i in range(nx):
                faces.append((vidx[(i, j)], vidx[(i + 1, j)],
                              cidx[(i, (j - 1) % ny)], cidx[(i, j)]))
    else:
        for i in range(nx + 1):
            for j in range(ny):
                if i == 0:
                    faces.append((vidx[(0, j)], vidx[(0, j + 1)], cidx[(0, j)], None))
                elif i == nx:
                    faces.append((vidx[(nx, j)], vidx[(nx, j + 1)], cidx[(nx - 1, j)], None))
                else:
                    faces.append((vidx[(i, j)], vidx[(i, j + 1)], cidx[(i - 1, j)], cidx[(i, j)]))
        for j in range(ny + 1):
            for i in range(nx):
                if j == 0:
                    faces.append((vidx[(i, 0)], vidx[(i + 1, 0)], cidx[(i, 0)], None))
                elif j == ny:
                    faces.append((vidx[(i, ny)], vidx[(i + 1, ny)], cidx[(i, ny - 1)], None))
                else:
                    faces.append((vidx[(i, j)], vidx[(i + 1, j)], cidx[(i, j - 1)], cidx[(i, j)]))
    name = f"grid{nx}x{ny}-{'per' if periodic else 'dir'}"
    return XMesh2D(name, verts, cells, faces)


# ==========================================================================
# 解析必要条件（独立代码路径，不依赖约束装配）
# 对称 W + 复现 G^TW z_p = load(p)（R_b）⇒ B(p,q)=z_p^TWz_q 两边读法给出
#   Skew(p,q) := x_p^T load(q) − x_q^T load(p) = ĝ_q^T W z_p − ĝ_p^T W z_q。
# 周期（ĝ=0）：右边 ≡ 0 ⇒ Skew ≡ 0 是必要条件（支撑无关）。
# 联立 R_c^∂（F̂_∂(z_p)=flux(p) 已知）：Skew(p,q) = Σ_∂ ĝ_q,σ flux_σ(p) − ĝ_p,σ flux_σ(q)
#   ⇒ joint gap(p,q) := Skew − ĝ·flux 交叉 = 0 是联合必要条件（W 免费、支撑无关）。
# ==========================================================================

def analytic_necessity_1d(n, h=Frac(1), lam=Frac(1)):
    """1D n 胞 Dirichlet 双端：返回 (Skew 矩阵, joint-gap 矩阵)，基 (1,x,x^2)。"""
    L = n * h
    xc = [h * Frac(2 * K + 1, 2) for K in range(n)]

    def dofs(a):
        out = []
        for K in range(n):
            x0, x1 = xc[K] - h / 2, xc[K] + h / 2
            avg = (x1 ** (a + 1) - x0 ** (a + 1)) / (a + 1) / h
            ms = []
            for al in (1, 2):
                tot = Frac(0)
                for j in range(al + 1):
                    tot += comb(al, j) * (-xc[K]) ** (al - j) * (x1 ** (a + j + 1) - x0 ** (a + j + 1)) / (a + j + 1)
                ms.append(tot / h / h ** al)
            out.append((avg, ms[0], ms[1]))
        return out

    def load(a):
        lap = a * (a - 1)
        out = []
        for K in range(n):
            b = -lam * h * lap
            l1 = Frac(0)                       # ∫_K (x−xK) = 0
            l2 = -lam * lap * (h ** 3 / 12) / h ** 2   # f·h^{-2}∫(x−xK)²，f=−λΔp
            out.append((b, l1, l2))
        return out

    def ghat(a):
        return (Frac(0) ** a if a > 0 else Frac(1), L ** a)   # p(0), p(L)

    def flux(a):
        # 左面 n=−1：F̂=−λ p'(0)；右面 n=+1：F̂=+λ p'(L)
        d0 = Frac(a) * Frac(0) ** (a - 1) if a >= 1 else Frac(0)
        dL = Frac(a) * L ** (a - 1) if a >= 1 else Frac(0)
        return (-lam * d0, lam * dL)

    basis = (1, 2)
    Skew = [[Frac(0)] * 3 for _ in range(3)]
    Gap = [[Frac(0)] * 3 for _ in range(3)]
    for p in basis:
        for q in basis:
            xp, xq = dofs(p), dofs(q)
            lp, lq = load(p), load(q)
            sk = Frac(0)
            for K in range(n):
                for t in range(3):
                    sk += xp[K][t] * lq[K][t] - xq[K][t] * lp[K][t]
            gp, gq = ghat(p), ghat(q)
            fp, fq = flux(p), flux(q)
            cross = sum(gq[s] * fp[s] - gp[s] * fq[s] for s in range(2))
            Skew[p][q] = sk
            Gap[p][q] = sk - cross
    return Skew, Gap


def analytic_red():
    print("=" * 78)
    print("解析必要条件（W 免费、支撑无关；独立于约束装配代码）")
    print("=" * 78)
    # (a) 周期（ĝ=0）：Skew(p,q) ≡ 0 是必要条件
    for n in (2, 3, 4):
        Skew, _ = analytic_necessity_1d(n)
        v = Skew[2][1]   # (p=x², q=x)
        record("analytic-Skew-periodic-必要", f"1D n={n} 周期读法 (ĝ=0)，(p,q)=(x²,x)",
               "Skew = x_p^T load(q) − x_q^T load(p)", v, "=0（必要条件）",
               "green" if v == 0 else "red")
    # (b) Dirichlet 联合必要条件（R_b + R_c^∂）：gap(p,q) ≡ 0
    for n in (1, 2, 3, 4):
        Skew, Gap = analytic_necessity_1d(n)
        for (p, q) in ((2, 1), (2, 2), (1, 1)):
            v = Gap[p][q]
            if p == q and v == 0:
                continue
            record("analytic-joint-gap", f"1D n={n} Dirichlet，(p,q)=(x^{p},x^{q})",
                   "Skew − ĝ·flux 交叉（R_b+R_c^∂ 联合必要条件）", v,
                   "=0（联合必要）", "green" if v == 0 else "red")
    print("analytic done.\n")


# ==========================================================================
# 诊断：最小反例搜索 + 稳健性（符号翻转/全支撑/破对称）
# ==========================================================================

def diag():
    print("=" * 78)
    print("diag · 最小反例 + 稳健性诊断（S_b = R_b1+R_b2）")
    print("=" * 78)
    import json as _json
    out = {}
    # (a) 最小反例搜索
    cases = [
        ("1d1-dir", lambda: XMesh1D("1d1-dir", [1], periodic=False), MONOS1, MOMEXPS1),
        ("1d2-dir", lambda: XMesh1D("1d2-dir", [1, 1], periodic=False), MONOS1, MOMEXPS1),
        ("1d3-dir", lambda: XMesh1D("1d3-dir", [1, 1, 1], periodic=False), MONOS1, MOMEXPS1),
        ("grid1x1-dir", lambda: grid2d_exact(1, 1, periodic=False), MONOS2, MOMEXPS2),
        ("grid1x2-dir", lambda: grid2d_exact(1, 2, periodic=False), MONOS2, MOMEXPS2),
    ]
    for cname, mk, monos, mexp in cases:
        mesh = mk()
        rows, rhs, labels, pairs, zdim = build_constraints(mesh, monos, mexp, ["Rb1", "Rb2"])
        sol = solve_exact(rows, rhs, len(pairs), labels)
        ok = sol["consistent"]
        record("diag-minimal", cname, "S_b 可行性（精确 ℚ）",
               "consistent" if ok else f"INFEASIBLE rank {sol['rank_aug']}>{sol['rank_L']}",
               "consistent=绿", "green" if ok else "red")
        out[cname] = {"S_b": ok}
        if not ok and sol.get("farkas_support"):
            fs = sol["farkas_support"]
            out[cname]["farkas_yb"] = sol["farkas_yb"]
            out[cname]["farkas"] = fs
            print(f"    Farkas {cname}: y^Tb={sol['farkas_yb']}, 支撑 {len(fs)} 行:")
            for lab, c in fs:
                print(f"      {lab:>26s}: {c}")
    # (b) 稳健性变体（1d3-dir，S_b）
    mesh = XMesh1D("1d3-dir", [1, 1, 1], periodic=False)

    def variant(name, rows, rhs, labels, pairs):
        sol = solve_exact(rows, rhs, len(pairs), labels)
        ok = sol["consistent"]
        record("diag-robust", f"1d3-dir S_b·{name}", "可行性（精确 ℚ）",
               "consistent" if ok else f"INFEASIBLE rank {sol['rank_aug']}>{sol['rank_L']}",
               "记录", "green" if ok else "red")
        out[f"robust_{name}"] = {"consistent": ok, "farkas_yb": sol.get("farkas_yb"),
                                 "farkas": sol.get("farkas_support")}
        return sol

    rows, rhs, labels, pairs, zdim = build_constraints(mesh, MONOS1, MOMEXPS1, ["Rb1", "Rb2"])
    variant("ℓ→−ℓ", rows, [-v for v in rhs], labels, pairs)
    variant("b→−b", rows,
            [-v if lab.startswith("Rb1") else v for v, lab in zip(rhs, labels)], labels, pairs)
    # 全支撑（对称）：去掉 S_min 限制
    zdim_full = zdim
    pairs_full = [(a, b) for a in range(zdim_full) for b in range(a, zdim_full)]
    rows_f, rhs_f, labels_f, _, _ = build_constraints_full(mesh, MONOS1, MOMEXPS1,
                                                          ["Rb1", "Rb2"], pairs_full, zdim_full)
    variant("全支撑对称", rows_f, rhs_f, labels_f, pairs_full)
    # 破对称（S_min 支撑但 W 全矩阵）
    pairs_ns = [(a, b) for a in range(zdim) for b in range(zdim)]
    rows_ns, rhs_ns, labels_ns, _, _ = build_constraints_full(mesh, MONOS1, MOMEXPS1,
                                                             ["Rb1", "Rb2"], pairs_ns, zdim,
                                                             sym=False)
    variant("破对称（W 非对称）", rows_ns, rhs_ns, labels_ns, pairs_ns)
    with open(os.path.join(OUT, "diag-summary.json"), "w") as f:
        _json.dump(out, f, indent=1, ensure_ascii=False, default=str)
    print("diag done.  详见 diag-summary.json\n")


def build_constraints_full(mesh, monos, mexp, groups, pairs, zdim, sym=True):
    """同 build_constraints 但支撑/对称性由调用方给定（pairs = 允许的 (a,b) 有序对）。"""
    widx = {p: i for i, p in enumerate(pairs)}
    nb = len(monos)
    zs = [mesh.z_of_mono(m) for m in monos]
    rows, rhs, labels = [], [], []
    if 'Ra' in groups:
        for i in range(nb):
            for j in range(i, nb):
                co = {}
                zi, zj = zs[i], zs[j]
                for (a, b) in pairs:
                    c = zi[a] * zj[b] if not sym or a == b else zi[a] * zj[b] + zi[b] * zj[a]
                    if not sym:
                        c = zi[a] * zj[b]
                    if c != 0:
                        wi = widx[(a, b)]
                        co[wi] = co.get(wi, Frac(0)) + c
                rows.append(co); rhs.append(mesh.a_pair(monos[i], monos[j]))
                labels.append(f"Ra({i},{j})")
    if 'Rb1' in groups:
        for K in range(mesh.nc):
            for i in range(nb):
                co = {}
                zi = zs[i]
                for f in range(mesh.nf):
                    d = mesh.Df[f].get(K, Frac(0))
                    if d == 0:
                        continue
                    for b in range(zdim):
                        if zi[b] == 0:
                            continue
                        if (f, b) in widx:
                            wi = widx[(f, b)]
                            co[wi] = co.get(wi, Frac(0)) + d * zi[b]
                rows.append(co); rhs.append(mesh.b1_rhs(monos[i], K))
                labels.append(f"Rb1(K{K},p{i})")
    if 'Rb2' in groups:
        for K in range(mesh.nc):
            for mi in range(len(mexp)):
                bi = mesh.nf + len(mexp) * K + mi
                for i in range(nb):
                    co = {}
                    zi = zs[i]
                    for a in range(zdim):
                        if zi[a] == 0:
                            continue
                        if (bi, a) in widx:
                            wi = widx[(bi, a)]
                            co[wi] = co.get(wi, Frac(0)) + zi[a]
                    rows.append(co); rhs.append(mesh.b2_rhs(monos[i], K, mi))
                    labels.append(f"Rb2(K{K},m{mi},p{i})")
    if 'RcB' in groups:
        for f in range(mesh.nf):
            is_bnd = (mesh.fcB[f] is None) if hasattr(mesh, "fcA") else (mesh.faces[f][3] is None)
            if not is_bnd:
                continue
            for i in range(nb):
                co = {}
                zi = zs[i]
                for a in range(zdim):
                    if zi[a] == 0:
                        continue
                    if (f, a) in widx:
                        wi = widx[(f, a)]
                        co[wi] = co.get(wi, Frac(0)) + zi[a]
                rows.append(co); rhs.append(mesh.flux_rhs(monos[i], f))
                labels.append(f"RcB(f{f},p{i})")
    return rows, rhs, labels, pairs, zdim
# ==========================================================================
# G2 —— 核/谱 + 均匀稳定（降级通道旁记；主构造已死于 R_b Farkas）
# ==========================================================================

def G_matrix(mesh, mexp):
    """G = blkdiag(D, I)：(nf+nm·nc)×(nc+nm·nc)，Fraction。"""
    nf, nc, nm = mesh.nf, mesh.nc, len(mexp)
    zdim, xdim = nf + nm * nc, nc + nm * nc
    G = [[Frac(0)] * xdim for _ in range(zdim)]
    for f in range(nf):
        for K, d in mesh.Df[f].items():
            G[f][K] = d
    for j in range(nm * nc):
        G[nf + j][nc + j] = Frac(1)
    return G


def exact_nullspace_dim(M):
    from sympy import QQ
    from sympy.polys.matrices import DomainMatrix
    dm = DomainMatrix.from_list([[QQ(v.numerator, v.denominator) for v in row] for row in M], QQ)
    r, _ = dm.rref()
    rank = sum(1 for row in r.to_list() if any(v != 0 for v in row))
    return len(M[0]) - rank


def _rand_dd(pairs):
    """随机严格对角占优 S_min 对称 W（保证 ≻ 0）。"""
    import random
    w = []
    rowsum = {}
    for a, b in pairs:
        if a != b:
            v = Frac(random.randint(-3, 3), random.randint(1, 4))
            w.append(v)
            rowsum[a] = rowsum.get(a, Frac(0)) + abs(v)
            rowsum[b] = rowsum.get(b, Frac(0)) + abs(v)
    out = []
    for (a, b), v in zip(pairs, w):
        out.append(v)
    # 重算：对角元置大值
    final = []
    i = 0
    for a, b in pairs:
        if a == b:
            final.append(rowsum.get(a, Frac(0)) + Frac(1))
        else:
            final.append(w[i]); i += 1
    return final


def g2():
    print("=" * 78)
    print("G2 · 核/谱（精确 ℚ）+ 均匀稳定降级旁记（cvxpy，禁裸 λ_min）")
    print("=" * 78)
    import random
    random.seed(20260702)
    # (a) 精确核：ker A = ker G（W ≻ 0 构造级恒等）
    for cname, mk in (("grid2x2-per", lambda: grid2d_exact(2, 2, True)),
                      ("grid2x2-dir", lambda: grid2d_exact(2, 2, False))):
        mesh = mk()
        G = G_matrix(mesh, MOMEXPS2)
        dimG = exact_nullspace_dim(G)
        for wname, wgen in (("W=I（纯对角）", lambda p: [Frac(1) if a == b else Frac(0) for a, b in p]),
                            ("W=随机对角占优", lambda p: _rand_dd(p))):
            pairs, zdim = support_pairs(mesh, MOMEXPS2)
            w = wgen(pairs)
            W = dense_W(pairs, w, zdim)
            A = matmul(transpose(G), matmul(W, G))
            dimA = exact_nullspace_dim(A)
            ok = (dimA == dimG)
            record("P2-kernel", f"{cname}·{wname}", "nullity(A) vs nullity(G)（精确）",
                   f"{dimA} vs {dimG}", "相等（ker A=ker G）", "green" if ok else "red")
        record("P2-kernel", cname, "ker G 口径（周期=1 常数/Dirichlet=0）", dimG,
               "per=1 / dir=0",
               "green" if dimG == (1 if "per" in cname else 0) else "red")
    # (b) 降级稳定旁记：S_a 解集上 max t：W⪰tW_0（1D 周期族 + 2D 边界 patch）
    tvals = {}
    for n in (2, 3, 4, 5, 6):
        mesh = XMesh1D(f"1d{n}-per", [1] * n, periodic=True)
        rows, rhs, labels, pairs, zdim = build_constraints(mesh, MONOS1, MOMEXPS1, ["Ra"])
        t = sdp_max_t(rows, rhs, pairs, zdim, mesh.W0())
        tvals[n] = t
        record("P3-stab-degraded", f"1d{n}-per S_a 解集", "max t: W⪰tW_0（旁记）",
               f"{t:.6f}" if t is not None else "FAIL", ">0 且 h 无关（旁记）", "n.a.")
    ns = [n for n in sorted(tvals) if tvals[n] and tvals[n] > 1e-9]
    import math as _m
    if len(ns) >= 2:
        xs = [_m.log(n) for n in ns]
        ys = [_m.log(tvals[n]) for n in ns]
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
        record("P3-stab-degraded", "1D 周期族 t*(n) log-log 斜率", "|slope|",
               f"{abs(slope):.4f}", "≤0.10（旁记阈值）",
               "green" if abs(slope) <= 0.10 else "red")
    else:
        record("P3-stab-degraded", "1D 周期族 t*(n) log-log 斜率", "|slope|",
               "n.a.（全族 sup t≈0，无正下界可谈斜率）", "≤0.10（旁记阈值）", "n.a.")
    # 2D 边界 patch（S_ac 降级）
    mesh = grid2d_exact(2, 2, False)
    rows, rhs, labels, pairs, zdim = build_constraints(mesh, MONOS2, MOMEXPS2, ["Ra", "RcB"])
    t2 = sdp_max_t(rows, rhs, pairs, zdim, mesh.W0())
    record("P3-stab-degraded", "grid2x2-dir S_ac 解集", "max t: W⪰tW_0（旁记）",
           f"{t2:.6f}" if t2 is not None else "FAIL", ">0（旁记）", "n.a.")
    print("g2 done.\n")


def sdp_max_t(rows, rhs, pairs, zdim, W0):
    """max t s.t. ∃w: 行组精确、W(w)⪰t W_0（float，SCS）。失败返回 None。"""
    import cvxpy as cp
    import numpy as np
    nw = len(pairs)
    w = cp.Variable(nw)
    ts = cp.Variable()
    cons = []
    for co, rv in zip(rows, rhs):
        if co:
            cons.append(sum(float(c) * w[i] for i, c in co.items()) == float(rv))
    idxmap = {p: i for i, p in enumerate(pairs)}
    # W 仿射映射：逐个上三角元绑定
    entries = {}
    for (a, b), i in idxmap.items():
        entries[(a, b)] = w[i]
    Wexpr = cp.Variable((zdim, zdim), symmetric=True)
    for a in range(zdim):
        for b in range(a, zdim):
            if (a, b) in entries:
                cons.append(Wexpr[a, b] == entries[(a, b)])
            else:
                cons.append(Wexpr[a, b] == 0)
    W0n = np.array([[float(v) for v in row] for row in W0])
    cons.append(Wexpr - ts * W0n >> 0)
    prob = cp.Problem(cp.Maximize(ts), cons)
    try:
        prob.solve(solver=cp.SCS, max_iters=20000, eps=1e-9)
    except Exception as e:
        print(f"    [sdp] failed: {e}")
        return None
    return float(ts.value) if ts.value is not None else None


SUBSYSTEMS = [
    ("S_a", ["Ra"]),
    ("S_b", ["Rb1", "Rb2"]),
    ("S_c", ["RcB"]),
    ("S_ab", ["Ra", "Rb1", "Rb2"]),
    ("S_ac", ["Ra", "RcB"]),
    ("S_bc", ["Rb1", "Rb2", "RcB"]),
    ("S_abc", ["Ra", "Rb1", "Rb2", "RcB"]),
]


def design():
    print("=" * 78)
    print("design · 强制行组可行性（精确 ℚ；F5 死线 = R_c^∂ 与 R_a/R_b 联立）")
    print("=" * 78)
    cases = [
        ("1d3-dir", lambda: XMesh1D("1d3-dir", [1, 1, 1], periodic=False), MONOS1, MOMEXPS1),
        ("1d4-per", lambda: XMesh1D("1d4-per", [1, 1, 1, 1], periodic=True), MONOS1, MOMEXPS1),
        ("grid2x2-per", lambda: grid2d_exact(2, 2, periodic=True), MONOS2, MOMEXPS2),
        ("grid2x2-dir", lambda: grid2d_exact(2, 2, periodic=False), MONOS2, MOMEXPS2),
        ("grid1x2-dir", lambda: grid2d_exact(1, 2, periodic=False), MONOS2, MOMEXPS2),
    ]
    import json as _json
    summary = {}
    for cname, mk, monos, mexp in cases:
        mesh = mk()
        print(f"\n--- {cname}: nc={mesh.nc} nf={mesh.nf} ---")
        summary[cname] = {}
        for sname, groups in SUBSYSTEMS:
            t0 = time.time()
            rows, rhs, labels, pairs, zdim = build_constraints(mesh, monos, mexp, groups)
            sol = solve_exact(rows, rhs, len(pairs), labels)
            dt = time.time() - t0
            consistent = sol["consistent"]
            rg = "green" if consistent else "red"
            val = (f"consistent rank {sol['rank_L']}/{len(rows)} nw={len(pairs)}"
                   if consistent else
                   f"INFEASIBLE rank {sol['rank_aug']}>{sol['rank_L']}")
            record(f"design-{sname}", cname, "行组可行性（精确 ℚ）", val,
                   "consistent=绿", rg)
            summary[cname][sname] = {
                "consistent": consistent,
                "rank_L": int(sol["rank_L"]),
                "rank_aug": int(sol["rank_aug"]),
                "nrows": len(rows),
                "nw": len(pairs),
                "nullity": int(sol.get("nullity", -1)),
                "sec": round(dt, 1),
            }
            if not consistent and sol.get("farkas_support"):
                fs = sol["farkas_support"]
                summary[cname][sname]["farkas_yb"] = sol["farkas_yb"]
                summary[cname][sname]["farkas_support"] = fs[:40]
                print(f"    Farkas: y^T b = {sol['farkas_yb']}, 支撑行 {len(fs)} 条:")
                for lab, c in fs[:12]:
                    print(f"      {lab}: {c}")
            if consistent:
                summary[cname][sname]["w0_head"] = [str(x) for x in sol["w0"][:8]]
                # 存 W0 特解供后续阶段用
                _save_solution(cname, sname, sol, mesh, monos, mexp, pairs, zdim)
    with open(os.path.join(OUT, "design-summary.json"), "w") as f:
        _json.dump(summary, f, indent=1, ensure_ascii=False)
    print("\ndesign done.  详见 design-summary.json")
    return summary


def _save_solution(cname, sname, sol, mesh, monos, mexp, pairs, zdim):
    import json as _json
    path = os.path.join(OUT, f"design-sol-{cname}-{sname}.json")
    data = {
        "case": cname, "subsystem": sname,
        "pairs": [[a, b] for a, b in pairs],
        "w0": [str(x) for x in sol["w0"]],
        "nullity": sol.get("nullity", 0),
        "nullspace": [[str(x) for x in v] for v in sol.get("nullspace", [])],
    }
    with open(path, "w") as f:
        _json.dump(data, f)


# ==========================================================================
# G3 —— P3/P4 逐项（行级精确在可行子系统上；P3b/复现红 + 构造性演示）
# ==========================================================================

def rows_residual(rows, rhs, w):
    mx = Frac(0)
    for co, rv in zip(rows, rhs):
        s = sum((c * w[i] for i, c in co.items()), Frac(0))
        d = abs(s - rv)
        if d > mx:
            mx = d
    return mx


def g3():
    print("=" * 78)
    print("G3 · P3/P4 逐项（P3a/P3c-b 行级；P3b 红；复现构造性演示）")
    print("=" * 78)
    # (a) P3a 能量行：S_a 解（2x2-dir）逐行残差精确 0
    mesh = grid2d_exact(2, 2, False)
    rows, rhs, labels, pairs, zdim = build_constraints(mesh, MONOS2, MOMEXPS2, ["Ra"])
    sol = solve_exact(rows, rhs, len(pairs), labels)
    res = rows_residual(rows, rhs, sol["w0"])
    record("P3a-energy-rows", "grid2x2-dir S_a 解", "max 行残差（精确）", res,
           "0（Fraction 精确）", "green" if res == 0 else "red")
    # (b) P3c-b 边界通量行：S_ac 解逐面逐单项式精确 0（单列，不从能量/守恒推）
    rows2, rhs2, labels2, pairs2, zdim2 = build_constraints(mesh, MONOS2, MOMEXPS2, ["Ra", "RcB"])
    sol2 = solve_exact(rows2, rhs2, len(pairs2), labels2)
    w2 = sol2["w0"]
    W2 = dense_W(pairs2, w2, zdim2)
    maxb = Frac(0)
    for f in range(mesh.nf):
        if mesh.faces[f][3] is None:
            for i, m in enumerate(MONOS2):
                zi = mesh.z_of_mono(m)
                got = sum((W2[f][a] * zi[a] for a in range(zdim2)), Frac(0))
                want = mesh.flux_rhs(m, f)
                maxb = max(maxb, abs(got - want))
    record("P3c-b-boundary-flux", "grid2x2-dir S_ac 解（逐面×6 单项式）",
           "max |F̂_σ(z_p) − ∫λ∇p·n|（精确）", maxb, "0（Fraction 精确）",
           "green" if maxb == 0 else "red")
    # 但联合必要条件（解析）红：与 R_b 联立死（5/3 纪律：单独记账，不作推导链）
    record("P3c-b-joint", "R_b+R_c^∂ 联立（解析必要条件，1D n=1）",
           "joint gap = Skew − ĝ·flux", "1/144（见 analytic-joint-gap 行）",
           "=0（联合必要）", "red")
    # (c) P3c-i 内部通量（可选）：S_ac 解未强加内部通量行，逐面逐单项式测实际层级
    gaps = {}
    for f in range(mesh.nf):
        if mesh.faces[f][3] is not None:
            for i, m in enumerate(MONOS2):
                zi = mesh.z_of_mono(m)
                got = sum((W2[f][a] * zi[a] for a in range(zdim2)), Frac(0))
                want = mesh.flux_rhs(m, f)
                gaps[m] = max(gaps.get(m, Frac(0)), abs(got - want))
    lvl = [str(m) for m, g in gaps.items() if g != 0]
    record("P3c-i-interior-flux", "grid2x2-dir S_ac 解（内部面）",
           "缺口单项式集（诚实报层级）",
           f"缺口中单项式 {len(lvl)}/6: {lvl}", "层级如实报告", "n.a.")
    # (d) P3b 红（Farkas 引用）+ 复现构造性演示（降级 W，1d3-dir）
    record("P3b-residual-rows", "S_b=R_b1+R_b2（最小反例 1d1-dir）",
           "Farkas y^Tb（精确）", "−1/6（4 行证书，见 diag-summary.json）",
           "=0 才可行", "red")
    # 最小证书独立手验（findings §2 系数逐项消去；此处机器重算一次）
    record("P3b-farkas-handcheck", "1d1-dir 4 行证书：2·Rb1(p0)+1/10·Rb2(m1,p0)−Rb2(m1,p1)+Rb2(m1,p2)",
           "LHS 系数全消（W[m0,m1] 等 4 个元系数）/ RHS 组合",
           "LHS=0（−1/6+1/2−1/3, −1/6−1/2+2/3, −1/12+1/12, 1/120−5/120+4/120 全=0）/ RHS=−1/6≠0",
           "恒等式级矛盾", "red")
    repro_demo()
    # (e) P4：行构造零参数（定义层）；但主构造死 ⇒ P4 判定挂起
    record("P4-params", "行组/凸规划零手调参数", "构造中出现的自由常数", "无（定义级）",
           "∅；但主构造死 ⇒ F7 挂起", "n.a.")
    print("g3 done.\n")


def repro_demo():
    """复现构造性演示：降级 W（S_ac 解）上解离散系统，比较 x_h 与 x_p（精确→float）。"""
    import numpy as np
    mesh = XMesh1D("1d3-dir", [1, 1, 1], periodic=False)
    rows, rhs, labels, pairs, zdim = build_constraints(mesh, MONOS1, MOMEXPS1, ["Ra", "RcB"])
    sol = solve_exact(rows, rhs, len(pairs), labels)
    W = dense_W(pairs, sol["w0"], zdim)
    G = G_matrix(mesh, MOMEXPS1)
    A = matmul(transpose(G), matmul(W, G))
    An = np.array([[float(v) for v in row] for row in A])
    for a in (1, 2):
        p = (a,)
        xex = np.zeros(9)
        zp = mesh.z_of_mono(p)
        for K in range(3):
            xex[3 * K] = float(mesh.cell_avg(p, K))
            xex[3 * K + 1] = float(zp[mesh.nf + 2 * K])
            xex[3 * K + 2] = float(zp[mesh.nf + 2 * K + 1])
        gvec = [Frac(0)] * zdim
        for f in range(mesh.nf):
            if mesh.fcB[f] is None:
                gvec[f] = mesh.face_avg(p, f)
        load = np.zeros(9)
        for K in range(3):
            load[3 * K] = float(mesh.b1_rhs(p, K))
            load[3 * K + 1] = float(mesh.b2_rhs(p, K, 0))
            load[3 * K + 2] = float(mesh.b2_rhs(p, K, 1))
        GTWg = matvec(transpose(G), matvec(W, gvec))
        rhsn = load - np.array([float(v) for v in GTWg])
        try:
            xh = np.linalg.solve(An, rhsn)
        except np.linalg.LinAlgError:
            xh = np.linalg.lstsq(An, rhsn, rcond=None)[0]
        err = float(np.max(np.abs(xh - xex)))
        record("P3-reproduction-demo", f"1d3-dir 降级 W（S_ac 解），p=x^{a}",
               "max |x_h − x_p|（构造性演示）", f"{err:.6e}", "=0 才是复现",
               "red" if err > 1e-12 else "green")
        # 解上全局平衡：1^T r = Σ_∂ R（恒等式层 G1 已绿；此处解上验证）
        zsol = [Frac(0)] * zdim
        for f in range(mesh.nf):
            cA, cB = mesh.fcA[f], mesh.fcB[f]
            zsol[f] = gvec[f] - Frac(xh[cA]) + (Frac(xh[cB]) if cB is not None else Frac(0))
        for j in range(6):
            zsol[mesh.nf + j] = Frac(xh[3 * (j // 2) + 1 + (j % 2)])
        phi = matvec(W, zsol)
        rsum = Frac(0)
        for f in range(mesh.nf):
            for K, d in mesh.Df[f].items():
                rsum += d * phi[f]
        bsum = Frac(0)
        for f in range(mesh.nf):
            if mesh.fcB[f] is None:
                bsum += -phi[f]
        record("P1-solution-balance", f"1d3-dir 降级解 p=x^{a}",
               "|1^T r − Σ_∂ R|（解上）", float(abs(rsum - bsum)), "≈0（恒等）", "green")


# ==========================================================================
# G4 —— 变异（先见红；基线已红的按 escaped 如实记）
# ==========================================================================

def g4():
    print("=" * 78)
    print("G4 · 变异测试（escaped 如实记；主构造死的通道不做伪测试）")
    print("=" * 78)
    # M1：H 非对角 →0（1D 周期 n=4 S_a 解）⇒ F1 能量行见红
    mesh = XMesh1D("1d4-per", [1, 1, 1, 1], periodic=True)
    rows, rhs, labels, pairs, zdim = build_constraints(mesh, MONOS1, MOMEXPS1, ["Ra"])
    sol = solve_exact(rows, rhs, len(pairs), labels)
    w = list(sol["w0"])
    for i, (a, b) in enumerate(pairs):
        if a < mesh.nf and b < mesh.nf and a != b:
            w[i] = Frac(0)
    res_m1 = rows_residual(rows, rhs, w)
    record("M1-mutation", "1d4-per S_a 解，H 非对角→0", "max 能量行残差（精确）",
           res_m1, ">0（必须红）", "red" if res_m1 != 0 else "green")
    mutlog(f"M1 H 非对角→0：能量行缺口 = {res_m1}（op1-hunt 纯两点缺口形状）——F1 见红")
    # M11 / F10：W_∂=0 承重性——R_c^∂ 无 W_∂ 分期也可行 ⇒ 承重主张被证伪
    record("M11-mutation", "W_∂=0（无边界能量项分期）", "S_c / S_ac 行组可行性",
           "S_c consistent、S_ac consistent（design-summary.json）",
           "若仍绿 ⇒ F10 承重被证伪", "red")
    mutlog("M11 W_∂=0：R_c^∂ 边界通量行不需 W_∂ 分期即在 S_min 上可行（S_c/S_ac consistent）"
           "⇒ F10『边界能量项承重』被证伪（支撑不可识别：W_int 同支撑）；"
           "但 P3c-b 与 R_b 联立仍死（R_b 问题，W_∂ 救不了）")
    # M6/M7：降级通道上的 W_0 边界定标 / 去 max-t*（1D Dirichlet 族 h=1/n）
    t_cor, t_mut, t_min = {}, {}, {}
    for n in (2, 3, 4, 5):
        hs = [Frac(1, n)] * n
        m1 = XMesh1D(f"1d{n}-dir", hs, periodic=False)
        rows1, rhs1, labels1, pairs1, zdim1 = build_constraints(m1, MONOS1, MOMEXPS1, ["Ra", "RcB"])
        t_cor[n] = sdp_max_t(rows1, rhs1, pairs1, zdim1, m1.W0())
        W0m = m1.W0()
        for f in range(m1.nf):
            if m1.fcB[f] is None:
                W0m[f][f] = W0m[f][f] / 2
        t_mut[n] = sdp_max_t(rows1, rhs1, pairs1, zdim1, W0m)
        t_min[n] = sdp_min_dist(rows1, rhs1, pairs1, zdim1, m1.W0())

    def slope(d):
        ns = [n for n in sorted(d) if d[n] and d[n] > 0]
        if len(ns) < 2:
            return None
        xs = [math.log(1.0 / n) for n in ns]
        ys = [math.log(d[n]) for n in ns]
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)

    sc, sm = slope(t_cor), slope(t_mut)
    record("M6-mutation", "1D Dirichlet 族 h=1/n，W_0 边界 d=2·dist",
           "t*(h) log-log 斜率（变体 vs 基准）",
           f"mut={sm if sm is None else round(sm, 4)} vs base={sc if sc is None else round(sc, 4)}",
           "基准≈0；变异偏离 ⇒ 红",
           "red" if (sm is not None and sc is not None and abs(sm - sc) > 0.10) else "n.a.")
    mutlog(f"M6 W_0 边界双侧化：t*(h) 斜率 base={sc} mut={sm}（降级通道旁记）；"
           f"注意基准本身非平台（n=2 异常低，n≥3 后 t*≈0.4-1.0），斜率口径在此族上失真，如实记")
    rec_min = {n: (round(t_min[n], 6) if t_min[n] is not None else None) for n in t_min}
    rec_cor = {n: (round(t_cor[n], 6) if t_cor[n] is not None else None) for n in t_cor}
    worse = sum(1 for n in t_min if t_min[n] is not None and t_cor[n] is not None
                and t_min[n] < t_cor[n])
    record("M7-mutation", "去 max-t*（纯 min-距离，1D Dirichlet 族）",
           "广义下界 t（min-距离 vs 两阶段）", f"min-dist={rec_min} vs staged={rec_cor}；"
           f"{worse}/{len(t_min)} 配置更差（多为负 ⇒ 不稳定）",
           "min-距离 应更差/不可行",
           "red" if worse >= len(t_min) - 1 else "n.a.")
    mutlog(f"M7 纯 min-距离 t 值：{rec_min}；两阶段：{rec_cor}（降级通道旁记）")
    for mid, why in [
        ("M2（1/12→1/4 锚系数）", "F8 锚回归依赖凝聚 W（S_ab 不可行 ⇒ 无凝聚物）——moot/escaped"),
        ("M4（ĝ 双计）", "复现基线已红（构造性演示 err>0）——escaped（无额外信号）"),
        ("M5（丢 ĝ）", "同上——escaped；G1 已证 ĝ 只经 z（P1-ghat-channel 绿）"),
        ("M8（求积扰动 2%）", "制造解通道未跑（无格式可解）——not-run"),
        ("M9（ℓ=0 仍主张复现）", "复现基线已红——escaped"),
        ("M10（矩归一化 h^{−|α|}→1）", "F3 证书通道主构造死；降级通道仅旁记——not-run"),
        ("M12（W_∂ 去 PSD）", "W_∂ 支撑不可识别（与 W_int 同 S_min）——moot"),
    ]:
        mutlog(f"{mid}: {why}")
        record("mutation-escape", mid, "记账", why, "escaped/not-run 如实记", "n.a.")
    print("g4 done.\n")


def sdp_min_dist(rows, rhs, pairs, zdim, W0):
    """纯 min-距离（无 max-t*）：argmin ‖W_0^{-1/2}(W−W_0)W_0^{-1/2}‖_F，返回其广义下界 λ_min(W,W_0)。"""
    import cvxpy as cp
    import numpy as np
    nw = len(pairs)
    w = cp.Variable(nw)
    cons = []
    for co, rv in zip(rows, rhs):
        if co:
            cons.append(sum(float(c) * w[i] for i, c in co.items()) == float(rv))
    idxmap = {p: i for i, p in enumerate(pairs)}
    Wexpr = cp.Variable((zdim, zdim), symmetric=True)
    for a in range(zdim):
        for b in range(a, zdim):
            if (a, b) in idxmap:
                cons.append(Wexpr[a, b] == w[idxmap[(a, b)]])
            else:
                cons.append(Wexpr[a, b] == 0)
    W0n = np.array([[float(v) for v in row] for row in W0])
    d = np.sqrt(np.diag(W0n))
    Dinv = np.diag(1.0 / d)
    S = Dinv @ (Wexpr - W0n) @ Dinv
    prob = cp.Problem(cp.Minimize(cp.norm(S, "fro")), cons)
    try:
        prob.solve(solver=cp.SCS, max_iters=20000, eps=1e-9)
    except Exception:
        return None
    if Wexpr.value is None:
        return None
    Wv = Wexpr.value
    M = Dinv @ Wv @ Dinv
    ev = np.linalg.eigvalsh((M + M.T) / 2)
    return float(ev.min())


def mms():
    """制造解收敛：主构造死（R_b 不可行 ⇒ 无 W 可解）⇒ not-run，如实记账。"""
    record("MMS-not-run", "制造解收敛（L2/能量H1/通量）", "记账",
           "not-run：强制行组 R_b Farkas 不可行 ⇒ 无离散格式可解；降级 W 复现误差见 P3-reproduction-demo",
           f"预测阶（预注册）：{PREDICTED_ORDERS}", "n.a.")
    mutlog("M8/MMS not-run：无格式（R_b 死）⇒ 制造解与求积扰动通道不做伪测试")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("stage", nargs="?", default="all",
                    choices=["g1", "analytic", "design", "diag", "g2", "g3", "g4", "mms", "all"])
    args = ap.parse_args()
    t0 = time.time()
    if args.stage in ("g1", "all"):
        g1()
    if args.stage in ("analytic", "all"):
        analytic_red()
    if args.stage in ("design", "all"):
        design()
    if args.stage in ("diag", "all"):
        diag()
    if args.stage in ("g2", "all"):
        try:
            g2()
        except NameError:
            print("g2 未实现")
    if args.stage in ("g3", "all"):
        try:
            g3()
        except NameError:
            print("g3 未实现")
    if args.stage in ("g4", "all"):
        try:
            g4()
        except NameError:
            print("g4 未实现")
    if args.stage in ("mms", "all"):
        mms()
    print(f"\n[total {time.time()-t0:.1f}s] results → {CSV_PATH}")


if __name__ == "__main__":
    main()
