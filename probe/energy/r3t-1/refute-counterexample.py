#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/r3t-1/refute-counterexample.py —— B2 定标唯一解反例（数值通道，全 ℚ 精确）

复刻 probe.py part2c 的 1D 三窗 patch ℚ 线性组（逐行照抄，含行丢弃规则），导出：
  1. S_min={z_b,z_1}：A（m×3）、b（m）、Farkas 证书 y（y^T A = 0、y^T b ≠ 0）；
  2. S_patch=全部 4 槽：A（m'×10）、b（m'）、两个相异显式解 x1 ≠ x2（特解 ± 零空间向量）；
  3. 行丢弃审计：被丢的全零行是否伴随非零 RHS（若否则线性组无隐藏约束，反例对完整
     约束组同样成立——S_patch 非唯一不受补回丢弃行影响的前提在此核验）。

用法:  python3 probe/energy/r3t-1/refute-counterexample.py
输出:  stdout（Lean 字面量），全部 sympy Rational，无浮点。
"""
import os
import sys

import sympy as sym

OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OUT)
from probe_core import inv_avg_map, int_monomial


def lean_rat(q):
    """sympy Rational -> Lean ℚ 字面量"""
    q = sym.Rational(q)
    n, d = q.p, q.q
    if d == 1:
        return f"({n}:ℚ)"
    s = "-" if n < 0 else ""
    return f"({s}({abs(n)}:ℚ)/{d})"


def main():
    # ---------- 复刻 probe.py part2c 1D 段（逐行照抄） ----------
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

    def poly_data(c0, c1, c2):
        uavg = lambda i: c0 + c1 * i + c2 * (sym.Integer(i) ** 2) + c2 * sym.Rational(1, 6)
        ghat = c0 - c1 * sym.Rational(1, 2) + c2 * sym.Rational(1, 4)
        return uavg, ghat

    def base_conj(c0, c1, c2):
        uavg, ghat = poly_data(c0, c1, c2)
        vals = {(-1,): uavg(-1), (0,): uavg(0), (1,): uavg(1), (2,): uavg(2), (3,): uavg(3)}
        v = sym.Matrix([vals[(-1,)], vals[(0,)], vals[(1,)], vals[(2,)], vals[(3,)]])
        E = sym.Integer(0)
        for i in (0, 1, 2):
            w = sym.Matrix([v[i], v[i + 1], v[i + 2]])
            E += (w.T * B1d * w)[0, 0] / 2
        zvars = sym.symbols('zb z1 z2 z3')
        v0 = sym.Symbol('v0')
        vv = [v0 - zvars[0], v0, v0 + zvars[1], v0 + zvars[1] + zvars[2],
              v0 + zvars[1] + zvars[2] + zvars[3]]
        Ez = sym.Integer(0)
        for i in (0, 1, 2):
            w = sym.Matrix([vv[i], vv[i + 1], vv[i + 2]])
            Ez += (w.T * B1d * w)[0, 0] / 2
        subs_map = {v0: vals[(0,)], zvars[0]: vals[(0,)] - vals[(-1,)],
                    zvars[1]: vals[(1,)] - vals[(0,)], zvars[2]: vals[(2,)] - vals[(1,)],
                    zvars[3]: vals[(3,)] - vals[(2,)]}
        Ez_sub = Ez.subs(subs_map)
        assert sym.simplify(Ez_sub - E) == 0
        conj = [sym.diff(Ez, zvars[i]).subs(subs_map) for i in range(4)]
        zvals = [vals[(0,)] - vals[(-1,)], vals[(1,)] - vals[(0,)],
                 vals[(2,)] - vals[(1,)], vals[(3,)] - vals[(2,)]]
        flux_slots = [vals[(0,)] - ghat, zvals[1], zvals[2], zvals[3]]
        return conj, flux_slots, ghat

    monos1d = [(sym.Integer(1), 0, 0), (sym.Integer(1), 1, 0), (sym.Integer(1), 0, 1)]
    data1d = []
    for c0, c1, c2 in [(m[0], m[1], m[2]) for m in monos1d]:
        conj, flux_slots, ghat = base_conj(c0, c1, c2)
        target = c1 - c2 * sym.Integer(1)
        data1d.append((conj, flux_slots, target))

    dropped_inconsistent = []
    systems = {}
    for support_name, S in [("S_min", [0, 1]), ("S_patch", [0, 1, 2, 3])]:
        m = len(S)
        unknowns = []
        for ii in range(m):
            for jj in range(ii, m):
                unknowns.append((ii, jj))
        rows, rhs = [], []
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
            rhsv = sym.simplify(target - conj[0])
            if any(x != 0 for x in row):
                rows.append(row)
                rhs.append(rhsv)
            else:
                # 丢弃审计：全零行 + 非零 RHS = 隐藏的不可行约束
                if rhsv != 0:
                    dropped_inconsistent.append((support_name, a_, rhsv))
        systems[support_name] = (rows, rhs, unknowns)

    print("# 丢弃审计（全零行伴非零 RHS）:", dropped_inconsistent if dropped_inconsistent else "无")
    assert not dropped_inconsistent, "存在被丢的非平凡约束，反例需改用完整约束组"

    # ---------- S_min：Farkas 证书 ----------
    rows, rhs, unknowns = systems["S_min"]
    A = sym.Matrix(rows)
    b = sym.Matrix(rhs)
    ra, rab = A.rank(), A.row_join(b).rank()
    nullity = A.cols - ra
    print(f"# S_min: rows={len(rows)}, unknowns={len(unknowns)}, rank(A)={ra}, "
          f"rank([A|b])={rab}, nullity={nullity}")
    Y = A.T.nullspace()
    y = None
    for yv in Y:
        if (yv.T * b)[0] != 0:
            y = yv
            break
    assert y is not None
    print(f"# S_min Farkas: y = {[str(t) for t in y]}, y^T A = {list(y.T * A)}, "
          f"y^T b = {(y.T * b)[0]}")
    print("# S_min A rows (each: 3 coeffs, rhs):")
    for i in range(A.rows):
        print(f"#   {[str(A[i, j]) for j in range(3)]} | {b[i]}")

    # ---------- S_patch：两个相异显式解 ----------
    rows, rhs, unknowns = systems["S_patch"]
    A2 = sym.Matrix(rows)
    b2 = sym.Matrix(rhs)
    ra2, rab2 = A2.rank(), A2.row_join(b2).rank()
    nullity2 = A2.cols - ra2
    print(f"# S_patch: rows={len(rows)}, unknowns={len(unknowns)}, rank(A)={ra2}, "
          f"rank([A|b])={rab2}, nullity={nullity2}")
    particular = A2.gauss_jordan_solve(b2)[0]
    ns = A2.nullspace()
    taus = sorted(set().union(*[t.free_symbols for t in particular]), key=lambda s: s.name)
    particular = sym.Matrix([sym.simplify(t.subs({s: 0 for s in taus})) for t in particular])
    print(f"# S_patch 特解: {[str(t) for t in particular]}")
    print(f"# S_patch 零空间基: {[[str(t) for t in v] for v in ns]}")
    x1 = particular
    x2 = particular + ns[0]
    for xv in (x1, x2):
        assert sym.simplify(A2 * xv - b2) == sym.zeros(A2.rows, 1)
    assert x1 != x2
    print("# S_patch A rows (each: 10 coeffs, rhs):")
    for i in range(A2.rows):
        print(f"#   {[str(A2[i, j]) for j in range(10)]} | {b2[i]}")

    # ---------- Lean 字面量输出 ----------
    print("\n-- ===== Lean literal block =====")
    print("-- S_min: %d 方程，3 未知数 (w00,w01,w11)" % len(systems['S_min'][0]))
    for i in range(A.rows):
        coefs = ", ".join(lean_rat(A[i, j]) for j in range(3))
        print(f"-- eq{i + 1}: {coefs} = {lean_rat(b[i])}")
    yz = [sym.simplify(t) for t in y]
    print("-- Farkas y:", ", ".join(lean_rat(t) for t in yz))
    print("-- S_patch: %d 方程，10 未知数" % len(systems['S_patch'][0]))
    for i in range(A2.rows):
        coefs = ", ".join(lean_rat(A2[i, j]) for j in range(10))
        print(f"-- eq{i + 1}: {coefs} = {lean_rat(b2[i])}")
    print("-- x1:", ", ".join(lean_rat(sym.simplify(t)) for t in x1))
    print("-- x2:", ", ".join(lean_rat(sym.simplify(t)) for t in x2))


if __name__ == "__main__":
    main()
