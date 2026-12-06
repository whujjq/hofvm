"""三角形求积规则 + 多边形积分（规格 §1.3 f_K、误差度量 §3）。

多边形按重心扇三角化；T7（5 次精确）用于 f_K 与误差范数，
T3（2 次精确）用于最小二乘矩恢复的单元平均。
"""
import numpy as np

# 7 点 5 次精确三角形规则（重心坐标, 权）
_T7 = [
    ((1 / 3, 1 / 3, 1 / 3), 0.225),
    ((0.470142064105115, 0.470142064105115, 0.059715871789770), 0.132394152788506),
    ((0.059715871789770, 0.470142064105115, 0.470142064105115), 0.132394152788506),
    ((0.470142064105115, 0.059715871789770, 0.470142064105115), 0.132394152788506),
    ((0.101286507323456, 0.101286507323456, 0.797426985353087), 0.125939180544827),
    ((0.797426985353087, 0.101286507323456, 0.101286507323456), 0.125939180544827),
    ((0.101286507323456, 0.797426985353087, 0.101286507323456), 0.125939180544827),
]

# 3 点 2 次精确（三边中点）
_T3 = [
    ((0.5, 0.5, 0.0), 1 / 3),
    ((0.0, 0.5, 0.5), 1 / 3),
    ((0.5, 0.0, 0.5), 1 / 3),
]


def fan_triangles(mesh, k):
    """胞 k 的重心扇三角化：返回三角形顶点三元组。"""
    v = mesh.verts[k]
    c = mesh.centroids[k]
    return [(c, mesh.points[v[i]], mesh.points[v[(i + 1) % len(v)]]) for i in range(len(v))]


def poly_integral(mesh, k, f, rule="T7"):
    """∫_K f dx（f: R^2 → R）。"""
    pts_w = _T7 if rule == "T7" else _T3
    s = 0.0
    for (a, b, c) in fan_triangles(mesh, k):
        ar = 0.5 * abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))
        for (l, w) in pts_w:
            x = l[0] * a + l[1] * b + l[2] * c
            s += w * ar * f(x)
    return s


def poly_integral_vec(mesh, k, f, rule="T7"):
    """∫_K f dx，f: R^2 → R^m（向量值）。"""
    pts_w = _T7 if rule == "T7" else _T3
    acc = None
    for (a, b, c) in fan_triangles(mesh, k):
        ar = 0.5 * abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))
        for (l, w) in pts_w:
            x = l[0] * a + l[1] * b + l[2] * c
            val = w * ar * np.asarray(f(x), dtype=float)
            acc = val if acc is None else acc + val
    return acc


def cell_average(mesh, k, f):
    return poly_integral(mesh, k, f) / mesh.areas[k]


def basis_avg(mesh, k, xK, j, hK):
    """尺度化基 φ_j 在胞 k 上的单元平均。

    φ = [1, ξ1/hK, ξ2/hK, (ξ1/hK)², ξ1ξ2/hK², (ξ2/hK)²]。
    坐标变换不改变 P2 空间，只改善设计矩阵条件数。"""
    def phi(x):
        s = (x[0] - xK[0]) / hK
        t = (x[1] - xK[1]) / hK
        return [1.0, s, t, s * s, s * t, t * t][j]
    return poly_integral(mesh, k, phi, rule="T3") / mesh.areas[k]
