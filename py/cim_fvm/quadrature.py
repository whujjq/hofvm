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

# Dunavant 高阶规则（面积归一化权重，∫_T 1 = 1）。
# 压缩形式：每项 (重心坐标三元组, 权重, 重数)；重数 1=单点, 3=循环置换, 6=循环+反向。
_DUNAVANT_SUBORDERS = {
    # degree 6（12 点）：P3 误差度量
    "T6": [
        ((0.501426509658179, 0.249286745170910, 0.249286745170910), 0.116786275726379, 3),
        ((0.873821971016996, 0.063089014491502, 0.063089014491502), 0.050844906370207, 3),
        ((0.053145049844817, 0.310352451033784, 0.636502499121399), 0.082851075618374, 6),
    ],
    # degree 8（16 点）：P4 误差度量
    "T8": [
        ((1 / 3, 1 / 3, 1 / 3), 0.144315607677787, 1),
        ((0.081414823414554, 0.459292588292723, 0.459292588292723), 0.095091634267285, 3),
        ((0.658861384496480, 0.170569307751760, 0.170569307751760), 0.103217370534718, 3),
        ((0.898905543365938, 0.050547228317031, 0.050547228317031), 0.032458497623198, 3),
        ((0.008394777409958, 0.263112829634638, 0.728492392955404), 0.027230314174435, 6),
    ],
}


def _expand_dunavant(suborders):
    """把压缩 suborder 展开为完整 (重心坐标, 权重) 列表。"""
    pts = []
    for (r, s, t), w, mult in suborders:
        if mult == 1:
            pts.append(((r, s, t), w))
        elif mult == 3:
            pts.extend([((r, s, t), w), ((s, t, r), w), ((t, r, s), w)])
        elif mult == 6:
            pts.extend([
                ((r, s, t), w), ((s, t, r), w), ((t, r, s), w),
                ((s, r, t), w), ((t, s, r), w), ((r, t, s), w),
            ])
        else:
            raise ValueError(f"bad Dunavant multiplicity {mult}")
    return pts


def _rule(rule):
    """按名称取展开后的规则列表。"""
    if rule == "T7":
        return _T7
    if rule == "T3":
        return _T3
    if rule in _DUNAVANT_SUBORDERS:
        return _expand_dunavant(_DUNAVANT_SUBORDERS[rule])
    raise ValueError(f"unknown quadrature rule {rule}")


def fan_triangles(mesh, k):
    """胞 k 的重心扇三角化：返回三角形顶点三元组。"""
    v = mesh.verts[k]
    c = mesh.centroids[k]
    return [(c, mesh.points[v[i]], mesh.points[v[(i + 1) % len(v)]]) for i in range(len(v))]


def poly_integral(mesh, k, f, rule="T7"):
    """∫_K f dx（f: R^2 → R）。"""
    pts_w = _rule(rule)
    s = 0.0
    for (a, b, c) in fan_triangles(mesh, k):
        ar = 0.5 * abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))
        for (l, w) in pts_w:
            x = l[0] * a + l[1] * b + l[2] * c
            s += w * ar * f(x)
    return s


def poly_integral_vec(mesh, k, f, rule="T7"):
    """∫_K f dx，f: R^2 → R^m（向量值）。"""
    pts_w = _rule(rule)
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


def _monomials(degree):
    """尺度化基的单项式 (a, b) 列表，按总阶分组、组内 a 降序。

    P2: [1, s, t, s², st, t²]（与历史 P2 顺序一致）；P3 加 s³,s²t,st²,t³；P4 再加 5 项。
    """
    mons = []
    for d in range(degree + 1):
        for a in range(d, -1, -1):
            mons.append((a, d - a))
    return mons


def basis_avg(mesh, k, xK, j, hK, degree=2):
    """尺度化基 φ_j = s^a t^b（s=ξ1/h, t=ξ2/h）在胞 k 上的单元平均。

    degree：多项式次数（P2=2, P3=3, P4=4）。求积阶：degree≤2 用 T3（2 次精确，
    保持历史 P2 行为不变），degree>2 用 T7（5 次精确，覆盖 3/4 次基）。
    """
    a, b = _monomials(degree)[j]

    def phi(x):
        s = (x[0] - xK[0]) / hK
        t = (x[1] - xK[1]) / hK
        return s ** a * t ** b

    rule = "T3" if degree <= 2 else "T7"
    return poly_integral(mesh, k, phi, rule=rule) / mesh.areas[k]
