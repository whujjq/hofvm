"""Quadrature utilities for polygonal cells and 1D edges.

Created by Gemini (2026-12-06) as part of the `fvm_lab` scheme-design toolkit.
"""
from __future__ import annotations

from functools import lru_cache
import numpy as np

# 3-point midpoint rule on reference triangle (exact for degree <= 2)
_T3 = (
    ((0.5, 0.5, 0.0), 1.0 / 3.0),
    ((0.0, 0.5, 0.5), 1.0 / 3.0),
    ((0.5, 0.0, 0.5), 1.0 / 3.0),
)

# 7-point Dunavant rule on reference triangle (exact for degree <= 5)
_T7 = (
    ((1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0), 0.225),
    ((0.470142064105115, 0.470142064105115, 0.059715871789770), 0.132394152788506),
    ((0.059715871789770, 0.470142064105115, 0.470142064105115), 0.132394152788506),
    ((0.470142064105115, 0.059715871789770, 0.470142064105115), 0.132394152788506),
    ((0.101286507323456, 0.101286507323456, 0.797426985353087), 0.125939180544827),
    ((0.797426985353087, 0.101286507323456, 0.101286507323456), 0.125939180544827),
    ((0.101286507323456, 0.797426985353087, 0.101286507323456), 0.125939180544827),
)


@lru_cache(maxsize=16)
def tri_rule(min_degree: int = 5):
    """Return barycentric quadrature points & weights (sum=1) exact up to `min_degree`.

    Uses `_T3` for degree <= 2, `_T7` for degree <= 5, and Duffy-mapped
    Gauss-Legendre rules for higher degrees (exact for degree <= 2*m - 2).
    """
    if min_degree <= 2:
        return _T3
    if min_degree <= 5:
        return _T7
    m = (min_degree + 2 + 1) // 2  # ensures 2*m - 2 >= min_degree
    pts_1d, w_1d = np.polynomial.legendre.leggauss(m)
    # Map [-1, 1] -> [0, 1]
    u_pts = 0.5 * (pts_1d + 1.0)
    u_wts = 0.5 * w_1d
    rule = []
    for u, wu in zip(u_pts, u_wts):
        for v, wv in zip(u_pts, u_wts):
            r = float(u)
            s = float((1.0 - u) * v)
            t = float(1.0 - r - s)
            # Triangle has area 1/2 in (r,s), so normalized weight sums to 1
            w = float(2.0 * (1.0 - u) * wu * wv)
            rule.append(((t, r, s), w))
    return tuple(rule)


@lru_cache(maxsize=16)
def edge_rule(n_points: int = 1):
    """Return 1D Gauss-Legendre points t in [0, 1] and weights (sum=1) on an edge.

    n_points=1 is the midpoint rule (exact for degree <= 1);
    n_points=k is exact for degree <= 2*k - 1.
    """
    if n_points == 1:
        return ((0.5, 1.0),)
    pts, wts = np.polynomial.legendre.leggauss(n_points)
    return tuple((float(0.5 * (t + 1.0)), float(0.5 * w)) for t, w in zip(pts, wts))


def fan_triangles(mesh, cell_idx: int):
    """Centroid fan triangulation of polygon cell `cell_idx`."""
    v = mesh.verts[cell_idx]
    c = mesh.centroids[cell_idx]
    n = len(v)
    return [(c, mesh.points[v[i]], mesh.points[v[(i + 1) % n]]) for i in range(n)]


def poly_integral(mesh, cell_idx: int, fn, min_degree: int = 5) -> float:
    """Integrate scalar `fn(x)` over polygonal cell `cell_idx`."""
    rule = tri_rule(min_degree)
    total = 0.0
    for a, b, c in fan_triangles(mesh, cell_idx):
        area = 0.5 * abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))
        for (l0, l1, l2), w in rule:
            x = l0 * a + l1 * b + l2 * c
            total += w * area * float(fn(x))
    return total


def poly_integral_vec(mesh, cell_idx: int, fn, min_degree: int = 5) -> np.ndarray:
    """Integrate vector-valued `fn(x)` over polygonal cell `cell_idx`."""
    rule = tri_rule(min_degree)
    acc = None
    for a, b, c in fan_triangles(mesh, cell_idx):
        area = 0.5 * abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))
        for (l0, l1, l2), w in rule:
            x = l0 * a + l1 * b + l2 * c
            val = w * area * np.asarray(fn(x), dtype=float)
            acc = val if acc is None else acc + val
    return acc


def cell_average(mesh, cell_idx: int, fn, min_degree: int = 5) -> float:
    """Cell average of scalar `fn(x)` over cell `cell_idx`."""
    return poly_integral(mesh, cell_idx, fn, min_degree=min_degree) / mesh.areas[cell_idx]
