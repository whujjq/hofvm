#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
hke-1 数值探针（NUM 验证波，部分完成版——见 findings.md 状态说明）。
契约：z=G_h u（面变量 δ_σ=u_tail−u_head，全局定向两胞单值）；φ=∂E/∂z；r=∇_uE。
P1 义务：显式构造 F̂ 并证 r=D_h^T F̂（面局部单值、两端反号、边界面单侧项）。
SPD 口径：ker A=ker G=常数；均匀稳定=对参考离散 H1/Gram 广义特征值下界（未跑，见 findings）。

用法：
  python3 probe.py g1    # P1 分解（sympy 精确）+ 变异 M1 δ反号 / M2 泡矩绝对化
  python3 probe.py g2    # 精确核维数表 + U-det
"""
import sys, os, csv, math
import sympy as sp
import numpy as np
from hke_core import (CellExact, CellNumeric, Patch, monomials, mono_expr,
                      poly_int_K, bubble_basis, ring_tris, xs, ys)

HERE = os.path.dirname(os.path.abspath(__file__))
CSV_PATH = os.path.join(HERE, "findings.csv")
_ROWS = []

def rec(category, name, mutation, red_light, value, result):
    _ROWS.append(dict(category=category, name=name, mutation=mutation,
                      red_light=red_light, value=value, result=result))
    print(f"[{result.upper():5s}] {category} | {name} | {mutation} | {value}")

def flush():
    old = []
    if os.path.exists(CSV_PATH):
        with open(CSV_PATH, newline="") as f:
            old = [r for r in csv.DictReader(f)]
    with open(CSV_PATH, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["category","name","mutation","red_light","value","result"])
        w.writeheader()
        for r in old + _ROWS:
            w.writerow(r)
    print(f"findings.csv: {len(old) + len(_ROWS)} rows -> {CSV_PATH}")

# ------------------------------------------------------------------ G1：P1 分解
def p1_identity(P):
    """
    独立路径：把 E(x) 写成符号二次型并逐分量求 r=∇_E x；
    构造 F̂（面共轭：各胞 (M_K S_K x) 的 δ 槽按全局面对应求和）；
    校验 r = D_h^T F̂（顶点行 ±1 关联）+ 边矩行两胞和 + 泡矩行单胞；
    并校验 F̂_σ 支撑 ⊆ 相邻胞 stencil（面局部）、边界面单侧。
    返回 dict。
    """
    ndof = P.ndof
    x = sp.symbols('x0:%d' % ndof)
    xv = sp.Matrix(x)
    E = sp.Integer(0)
    cell_lin = []          # 每胞 d_K = S_K x 线性式
    for ci in range(len(P.cells)):
        d = P.S[ci] * xv
        M = P.cell_objs[ci].M
        E += (d.T * M * d)[0] / 2
    E = sp.expand(E)
    r = [sp.expand(sp.diff(E, xi)) for xi in x]
    # F̂（面 × dof 线性式）：Σ_K (M_K S_K x) 的 δ 槽
    Fh = [sp.Integer(0)] * len(P.edges)
    cell_support = {}      # (ci, slot-kind) 支撑 dof 集
    for ci in range(len(P.cells)):
        MS = P.cell_objs[ci].M * P.S[ci]
        n = P.cell_objs[ci].n
        for e in range(n):
            gid = P.cell_edges[ci][e]
            Fh[gid] += sp.expand((MS[e, :] * xv)[0])
    # 分解恒等式
    u_n = len(P.verts)
    u_off, a_off, b_off = P.dofs_of()
    resid_u = []
    for nu in range(u_n):
        s = sp.Integer(0)
        for fi, (t_, h_) in enumerate(P.edges):
            eps = (1 if nu == t_ else -1 if nu == h_ else 0)
            if eps:
                s += eps * Fh[fi]
        resid_u.append(sp.expand(r[nu] - s))
    nm = P.nm
    resid_a = []
    for gi in range(len(P.edges)):
        for m in range(1, nm + 1):
            col = a_off + gi * nm + (m - 1)
            two_cell = sp.Integer(0)
            for ci in range(len(P.cells)):
                if gi in P.cell_edges[ci]:
                    e_local = P.cell_edges[ci].index(gi)
                    MS = P.cell_objs[ci].M * P.S[ci]
                    slot = P.cell_objs[ci].n + (e_local * nm + (m - 1))
                    two_cell += (MS[slot, :] * xv)[0]
            resid_a.append(sp.expand(r[col] - two_cell))
    resid_b = []
    for ci in range(len(P.cells)):
        nb = P.cell_objs[ci].nb
        MS = P.cell_objs[ci].M * P.S[ci]
        for j in range(nb):
            col = b_off + ci * nb + j
            slot = P.cell_objs[ci].n + P.cell_objs[ci].n * nm + j
            resid_b.append(sp.expand(r[col] - (MS[slot, :] * xv)[0]))
    def maxcoef(lst):
        mx = sp.Integer(0)
        cnt = 0
        for e in lst:
            p = sp.Poly(e, *x)
            for c in p.coeffs():
                cnt += 1
                if abs(c) > mx:
                    mx = abs(c)
        return sp.nsimplify(mx), cnt
    mu, cu = maxcoef(resid_u)
    ma, ca = maxcoef(resid_a)
    mb, cb = maxcoef(resid_b)
    # 面局部支撑：F̂_σ 的自由变量 ⊆ 相邻胞的顶点/边矩/泡矩 DOF
    stencil_ok = True
    for fi, (t_, h_) in enumerate(P.edges):
        allowed = set()
        for ci in range(len(P.cells)):
            if fi in P.cell_edges[ci]:
                cv = P.cells[ci]
                for v in cv:
                    allowed.add(P.vkey[(v[0], v[1])])
                for g_e in P.cell_edges[ci]:
                    for m in range(1, nm + 1):
                        allowed.add(a_off + g_e * nm + (m - 1))
                nb = P.cell_objs[ci].nb
                for j in range(nb):
                    allowed.add(b_off + ci * nb + j)
        p = sp.Poly(Fh[fi], *x)
        for mon in p.monoms():
            idx = mon.index(1) if 1 in mon else None
            if idx is not None and idx not in allowed and idx < u_n:
                stencil_ok = False
    # 边界面单侧：统计每个全局面的相邻胞数
    bnd_one_sided = all(sum(1 for ci in range(len(P.cells))
                            if fi in P.cell_edges[ci]) in (1, 2) for fi in range(len(P.edges)))
    bnd_faces = [fi for fi in range(len(P.edges))
                 if sum(1 for ci in range(len(P.cells)) if fi in P.cell_edges[ci]) == 1]
    return dict(mu=mu, ma=ma, mb=mb, ncoef=cu + ca + cb, stencil_ok=stencil_ok,
                bnd_faces=len(bnd_faces), nfaces=len(P.edges))

def run_g1():
    print("== G1 · P1 面局部分解（sympy 精确 ℚ）==")
    tri0 = [(0, 0), (1, 0), (0, 1)]
    tri1 = [(1, 0), (1, 1), (0, 1)]
    # --- 干净：2 三角形共享边 patch
    P = Patch([tri0, tri1], 3)
    m = p1_identity(P)
    val = (f"max|系数|(顶点行 r−D^TF̂)={m['mu']}, 边矩行={m['ma']}, 泡矩行={m['mb']}；"
           f"系数总数={m['ncoef']}；面局部支撑={m['stencil_ok']}；"
           f"面数={m['nfaces']} 边界面={m['bnd_faces']}（单侧）")
    rec("check", "P1-decomposition", "clean",
        "任一非面局部项系数≠0 或 支撑越界 ⇒ 红", val,
        "green" if (m['mu'] == 0 and m['ma'] == 0 and m['mb'] == 0 and m['stencil_ok']) else "red")
    # --- 变异 M1：delta_flip（胞1局部边0 数据槽填 −δ）
    Pm = Patch([tri0, tri1], 3, delta_flip={(1, 0)})
    mm = p1_identity(Pm)
    val = (f"max|系数|(顶点行 r−D^TF̂)={mm['mu']}, 边矩行={mm['ma']}, 泡矩行={mm['mb']}")
    rec("mutation", "P1-decomposition", "M1-delta-sign-flip",
        "变异后分解恒等式系数≠0 ⇒ 断言须红", val,
        "red" if (mm['mu'] != 0 or mm['ma'] != 0 or mm['mb'] != 0) else "green")
    # --- 变异 M2：泡矩不相对化（vertex 模式平移不变性）
    cv = CellExact(tri0, 3, mode='vertex')
    v = sp.Matrix([1, 1, 1] + [0] * (cv.ndata - 3))
    t_clean = sp.simplify(cv.M * v)
    rec("mutation", "P1-translation-mechanism", "clean",
        "M·(1,1,1,0..)≠0 ⇒ 平移不变性破 ⇒ 两端反号机制破", f"max|M·v|={max(abs(e) for e in t_clean)}",
        "green" if all(e == 0 for e in t_clean) else "red")
    cabs = CellExact(tri0, 3, mode='vertex', bubble='abs')
    t_abs = cabs.M * v
    rec("mutation", "P1-translation-mechanism", "M2-bubble-absolute",
        "变异后 M·(1,1,1,0..)≠0 ⇒ 断言须红", f"max|M·v|={float(max(abs(e) for e in t_abs)):.6e}",
        "red" if any(e != 0 for e in t_abs) else "green")
    flush()

# ------------------------------------------------------------------ G2：核/秩
def run_g2():
    print("== G2 · 精确核维数（ℚ 精确 rank）==")
    tri0 = [(0, 0), (1, 0), (0, 1)]
    tri1 = [(1, 0), (1, 1), (0, 1)]
    quad = [(0, 0), (2, 0), (3, 1), (0, 2)]
    quad2 = [[(0, 0), (2, 0), (3, 1), (0, 2)],
             [(2, 0), (5, 0), (6, 1), (3, 1)]]
    pent = [(0, 0), (2, 0), (3, 1), (1, 3), (-1, 1)]
    cases = [
        ("tri1-k3",   [tri0], 3),
        ("tri2-k3",   [tri0, tri1], 3),
        ("quad1-k3",  [quad], 3),
        ("quad2-k3",  quad2, 3),
        ("pent1-k3",  [pent], 3),
        ("tri1-k4",   [tri0], 4),
    ]
    for name, cells, k in cases:
        P = Patch(cells, k)
        A = P.assemble()
        rnk = A.rank()
        null = P.ndof - rnk
        val = f"ndof={P.ndof}, rank(A)={rnk}, nullity(A)={null}"
        rec("check", "P2-kernel", name,
            "nullity(A)≠1 ⇒ 红（F3）", val, "green" if null == 1 else "red")
    # U-det（spec §6.3 F1）：三角形 k=3 方形系统（vertex 模式 10×10）
    # spec 口径：归一化 |det| = 普正常数 × 面积幂，形状无关 ⇒ |det|/area^p 恒定且 > τ
    R = sp.Rational
    cases = {
        "right 1x1": [(R(0), R(0)), (R(1), R(0)), (R(0), R(1))],
        "right 2x1": [(R(0), R(0)), (R(2), R(0)), (R(0), R(1))],
        "right 1x2": [(R(0), R(0)), (R(1), R(0)), (R(0), R(2))],
        "right 2x2": [(R(0), R(0)), (R(2), R(0)), (R(0), R(2))],
        "right 4x2": [(R(0), R(0)), (R(4), R(0)), (R(0), R(2))],
        "skew 1x1":  [(R(0), R(0)), (R(1), R(0)), (R(1, 2), R(1, 2))],
        "skew x4":   [(R(0), R(0)), (R(4), R(0)), (R(2), R(2))],
    }
    out = {}
    for name, v in cases.items():
        cv = CellExact(v, 3, mode='vertex')
        d = abs(cv.D.det())
        area = abs((v[1][0]-v[0][0])*(v[2][1]-v[0][1])
                   - (v[1][1]-v[0][1])*(v[2][0]-v[0][0])) / 2
        out[name] = (float(d), float(area))
    d1, a1 = out["right 1x1"]
    d2, a2 = out["right 2x2"]
    p = math.log(d2 / d1) / math.log(a2 / a1)
    norm_vals = {name: d / a**p for name, (d, a) in out.items()}
    vals = list(norm_vals.values())
    spread = (max(vals) - min(vals)) / max(vals)
    rec("check", "U-det", "clean",
        "min |det|/area^p < 1e-6 或 形状间相对散布 > 1e-9 ⇒ 红（F1）",
        f"拟合面积幂 p={p:.3f}；|det|/area^p 恒定值={vals[0]:.6e}（7 形状/尺寸，相对散布={spread:.2e}）",
        "green" if (min(vals) > 1e-6 and spread < 1e-9) else "red")
    flush()

if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "g1"
    if part == "g1":
        run_g1()
    elif part == "g2":
        run_g2()
    elif part == "g3" or part == "mms" or part == "g4":
        print(f"part {part}: 本轮未执行（见 findings.md 未完成项清单）")
    else:
        print("usage: probe.py g1|g2|g3|mms|g4")
