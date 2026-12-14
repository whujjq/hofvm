#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""fe-2 证反证书生成器（精确有理，eps=0 Cartesian 最小反例：2 胞 / 7 面）。
复用 probe_min.py 的逐字语义（几何、约束行、权重、min-norm 解），
额外求 KKT 乘子 lam = (M Dw M^T)^{-1} b（sympy 精确解），
核验 M·gam = b、gam = Dw·M^T·lam（精确），并算 D = A(0,0)(1,0) − A(1,0)(0,0)。
输出：refute_cert.json（Lean 侧数据源）+ 终端摘要。
运行： ~/miniconda3/envs/py312/bin/python refute_cert.py"""
import json
from fractions import Fraction as F
from sympy import Matrix, Rational, simplify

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

E = Rational(0)  # eps = 0：Cartesian（域内退化情形）

def face_data(kind, m, n):
    """返回该面的 M(6x25)、b(6)、winv(25)=Dw、gam(25)、lam(6)，全精确有理。"""
    fg = fgeom(kind, m, n, E)
    Mm, bv = [], []
    for (a, b) in MONS:
        Mm.append([cell_avg(m + di, n + dj, a, b, E) for (di, dj) in SLOTS])
        gx, gy = mg(a, b, *fg['mid'])
        bv.append(-(gx * fg['nraw'][0] + gy * fg['nraw'][1]))
    Mm, b = Matrix(Mm), Matrix(bv)
    w = []
    for (di, dj) in SLOTS:
        ar = cell_area(m + di, n + dj, E); cc = cell_ctr(m + di, n + dj, E)
        w.append(ar / ((cc[0] - fg['mid'][0]) ** 2 + (cc[1] - fg['mid'][1]) ** 2))
    Dw = Matrix.diag(*[1 / wi for wi in w])
    G = Mm * Dw * Mm.T
    lam = G.LUsolve(b)              # KKT 乘子：G lam = b
    g = Dw * Mm.T * lam             # gam = Dw M^T lam（= probe_min.py 的 min-norm 解）
    # 精确核验
    assert all(simplify(v) == 0 for v in Mm * g - b), "M gam != b"
    assert all(simplify(v) == 0 for v in G * lam - b), "G lam != b"
    assert all(simplify(g[i] - (Dw * Mm.T * lam)[i]) == 0 for i in range(25))
    return dict(kind=kind, anchor=(m, n),
                mid=[str(fg['mid'][0]), str(fg['mid'][1])],
                nraw=[str(fg['nraw'][0]), str(fg['nraw'][1])],
                M=[[str(x) for x in row] for row in Mm.tolist()],
                b=[str(x) for x in list(b)],
                winv=[str(x) for x in Dw.diagonal()],
                lam=[str(x) for x in list(lam)],
                gam=[str(x) for x in list(g)])

# 7 面：F(0,0) ∪ F(1,0)
FACES = [('E', 0, 0), ('N', 0, 0), ('E', -1, 0), ('N', 0, -1),
         ('E', 1, 0), ('N', 1, 0), ('N', 1, -1)]
# A_row(0,0) = +E(0,0) +N(0,0) −E(−1,0) −N(0,−1)；A_row(1,0) = +E(1,0) +N(1,0) −E(0,0) −N(1,−1)
SIG = {('E', 0, 0): +1, ('N', 0, 0): +1, ('E', -1, 0): -1, ('N', 0, -1): -1}
SIG1 = {('E', 1, 0): +1, ('N', 1, 0): +1, ('E', 0, 0): -1, ('N', 1, -1): -1}

def slot_idx(kind, m, n, cell):
    """cell 在该面 5×5 窗口 SLOTS 中的下标（di 外层 −2..2、dj 内层 −2..2）。"""
    di, dj = cell[0] - m, cell[1] - n
    assert -2 <= di <= 2 and -2 <= dj <= 2
    return SLOTS.index((di, dj))

data = {}
for (kind, m, n) in FACES:
    fd = face_data(kind, m, n)
    fd['slot00'] = slot_idx(kind, m, n, (0, 0))
    fd['slot10'] = slot_idx(kind, m, n, (1, 0))
    fd['eps00'] = SIG.get((kind, m, n), 0) if (kind, m, n) in SIG else SIG1.get((kind, m, n), 0) * 0
    # eps_{(0,0),σ}：仅在 F(0,0) 名单里非零
    fd['eps00'] = SIG.get((kind, m, n), 0)
    fd['eps10'] = SIG1.get((kind, m, n), 0)
    data[f'{kind}({m},{n})'] = fd

# D = A(0,0)(1,0) − A(1,0)(0,0)
def rat(s): return F(s)
D = F(0)
for key, fd in data.items():
    D += rat(fd['eps00']) * rat(fd['gam'][fd['slot10']])
for key, fd in data.items():
    D -= rat(fd['eps10']) * rat(fd['gam'][fd['slot00']])
print("D =", D, " =", float(D))
target = F(2987602, 175660315)
print("expected:", target, "match:", D == target)

# 全窗 max|A−A^T| 对照（probe_min 语境外，不必须）；track-2 锚点：γ⁰ 非零元个数
for key, fd in data.items():
    nz = sum(1 for x in fd['gam'] if rat(x) != 0)
    print(f"{key}: gam nonzero = {nz}/25")

json.dump(data, open('/Users/jage/AI/hofvm/probe/energy/fe-2/refute_cert.json', 'w'), indent=1)
print("written refute_cert.json")
