#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""fe-2 红灯最小复现（秒级，精确有理）：
最小对 K=(0,0), K'=(1,0) 的 A(K,K')-A(K',K)，eps=0 与 eps=1/10。
红灯：输出 != 0 即红（阈值：精确为 0 才绿）。
运行： ~/miniconda3/envs/py312/bin/python probe_min.py"""
import sys
from fractions import Fraction as F
from sympy import Matrix, Rational

MONS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
S4 = [0, 1, 0, -1]; C4 = [1, 0, -1, 0]
def V(m, n, e): return (Rational(m) + e * S4[m % 4] * C4[n % 4], Rational(n) + e * C4[m % 4] * S4[(n + 2) % 4])
def cross2(a, b): return a[0] * b[1] - a[1] * b[0]
def sub(a, b): return (a[0] - b[0], a[1] - b[1])
def mid(p, q): return ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
def quad(m, n, e): return (V(m, n, e), V(m + 1, n, e), V(m + 1, n + 1, e), V(m, n + 1, e))
def area2(p0, p1, p2): return cross2(sub(p1, p0), sub(p2, p0))
def cell_area(m, n, e):
    v0, v1, v2, v3 = quad(m, n, e); return (area2(v0, v1, v2) + area2(v0, v2, v3)) / 2
def cell_ctr(m, n, e):
    v0, v1, v2, v3 = quad(m, n, e)
    return ((v0[0] + v1[0] + v2[0] + v3[0]) / 4, (v0[1] + v1[1] + v2[1] + v3[1]) / 4)
def cell_avg(m, n, a, b, e):
    v0, v1, v2, v3 = quad(m, n, e)
    ar = (area2(v0, v1, v2) + area2(v0, v2, v3)) / 2
    def ti(p0, p1, p2):
        m01, m12, m20 = mid(p0, p1), mid(p1, p2), mid(p2, p0)
        f = lambda p: p[0] ** a * p[1] ** b
        return area2(p0, p1, p2) / 2 * (f(m01) + f(m12) + f(m20)) / 3
    return (ti(v0, v1, v2) + ti(v0, v2, v3)) / ar
def fgeom(kind, m, n, e):
    if kind == 'E': p0, p1, own, nei = V(m + 1, n, e), V(m + 1, n + 1, e), (m, n), (m + 1, n)
    else:           p0, p1, own, nei = V(m, n + 1, e), V(m + 1, n + 1, e), (m, n), (m, n + 1)
    t = sub(p1, p0); nr = (t[1], -t[0]); d = sub(cell_ctr(*nei, e), cell_ctr(*own, e))
    if nr[0] * d[0] + nr[1] * d[1] < 0: nr = (-nr[0], -nr[1])
    return dict(mid=mid(p0, p1), nraw=nr, own=own, nei=nei)
def mg(a, b, x, y):
    return (Rational(a) * x ** (a - 1) * y ** b if a > 0 else Rational(0),
            Rational(b) * x ** a * y ** (b - 1) if b > 0 else Rational(0))
SLOTS = [(di, dj) for di in range(-2, 3) for dj in range(-2, 3)]
def fgam(kind, m, n, e):
    fg = fgeom(kind, m, n, e)
    Mm, bv = [], []
    for (a, b) in MONS:
        Mm.append([cell_avg(m + di, n + dj, a, b, e) for (di, dj) in SLOTS])
        gx, gy = mg(a, b, *fg['mid'])
        bv.append(-(gx * fg['nraw'][0] + gy * fg['nraw'][1]))
    Mm, b = Matrix(Mm), Matrix(bv)
    w = []
    for (di, dj) in SLOTS:
        ar = cell_area(m + di, n + dj, e); cc = cell_ctr(m + di, n + dj, e)
        w.append(ar / ((cc[0] - fg['mid'][0]) ** 2 + (cc[1] - fg['mid'][1]) ** 2))
    Dw = Matrix.diag(*[1 / wi for wi in w])
    g = Dw * Mm.T * (Mm * Dw * Mm.T).LUsolve(b)
    assert all(v == 0 for v in Mm * g - b)
    return {(m + di, n + dj): g[si] for si, (di, dj) in enumerate(SLOTS)}
def A_row(m, n, e):
    r = {}
    for kind, mm, nn, sg in (('E', m, n, +1), ('N', m, n, +1),
                             ('E', m - 1, n, -1), ('N', m, n - 1, -1)):
        for k, v in fgam(kind, mm, nn, e).items():
            r[k] = r.get(k, Rational(0)) + sg * v
    return r

for e in [Rational(0), Rational(1, 10)]:
    r0, r1 = A_row(0, 0, e), A_row(1, 0, e)
    D = r0.get((1, 0), Rational(0)) - r1.get((0, 0), Rational(0))
    tag = "GREEN" if D == 0 else "RED"
    print(f"eps={e}:  A(K,K')-A(K',K) = {D}  ({float(D):.6e})  -> {tag}")
sys.exit(0)
