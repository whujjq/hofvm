"""Polygon/edge quadrature and simple polynomial moment helpers."""

from __future__ import annotations

from functools import lru_cache

import numpy as np


@lru_cache(maxsize=64)
def triangle_rule(degree: int):
    """Points/weights on the reference triangle ``(0,0),(1,0),(0,1)``.

    The rule is exact for total polynomial degree ``<= degree`` on the reference
    triangle; weights sum to the reference area 1/2.  Returned arrays must not be
    mutated.  Uses a Duffy-transformed Gauss-Legendre tensor rule.
    """
    degree = int(degree)
    if degree < 0:
        raise ValueError("degree must be >= 0")
    if degree == 0:
        return np.array([[1.0 / 3.0, 1.0 / 3.0]]), np.array([0.5])
    # integrand picks up the Jacobian factor (1-r), so need 2*n-1 >= degree+1
    n = max(1, (degree + 3) // 2)
    xi, wi = np.polynomial.legendre.leggauss(n)
    u = 0.5 * (xi + 1.0)
    wu = 0.5 * wi
    pts = []
    wts = []
    for i in range(n):
        for j in range(n):
            r = float(u[i])
            s = float((1.0 - u[i]) * u[j])
            pts.append((r, s))
            wts.append(float(wu[i] * wu[j] * (1.0 - u[i])))
    return np.array(pts), np.array(wts)


@lru_cache(maxsize=64)
def edge_rule(n_points: int):
    """Gauss-Legendre points/weights on ``[0,1]``; weights sum to 1."""
    n_points = int(n_points)
    if n_points < 1:
        raise ValueError("n_points must be >= 1")
    xi, wi = np.polynomial.legendre.leggauss(n_points)
    return 0.5 * (xi + 1.0), 0.5 * wi


def polygon_area(verts: np.ndarray) -> float:
    """Signed polygon area (positive for counter-clockwise vertices)."""
    v = np.asarray(verts, dtype=float)
    x, y = v[:, 0], v[:, 1]
    return 0.5 * float(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1)))


def polygon_centroid(verts: np.ndarray) -> np.ndarray:
    """Area centroid of a simple polygon."""
    v = np.asarray(verts, dtype=float)
    x, y = v[:, 0], v[:, 1]
    xr, yr = np.roll(x, -1), np.roll(y, -1)
    cross = x * yr - xr * y
    area6 = 3.0 * np.sum(cross)
    if abs(area6) < 1e-30:
        raise ValueError("degenerate polygon")
    return np.array([np.sum((x + xr) * cross) / area6, np.sum((y + yr) * cross) / area6])


def cell_diameter(verts: np.ndarray) -> float:
    """Maximum pairwise vertex distance of a cell."""
    v = np.asarray(verts, dtype=float)
    d = v[:, None, :] - v[None, :, :]
    return float(np.sqrt(np.max(np.sum(d * d, axis=-1))))


def polygon_quadrature(verts: np.ndarray, min_degree: int = 8):
    """Quadrature points/weights on a polygon (fan triangulation from vertex 0).

    Weights are physical areas, so ``sum(w * f(pts))`` integrates ``f`` over the
    polygon for functions that the triangle rule integrates exactly.
    """
    v = np.asarray(verts, dtype=float)
    if len(v) < 3:
        raise ValueError("polygon needs at least 3 vertices")
    ref, wref = triangle_rule(min_degree)
    pts = []
    wts = []
    a = v[0]
    for i in range(1, len(v) - 1):
        b, c = v[i], v[i + 1]
        signed_area = 0.5 * float(
            (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
        )
        # sum(wref) = 1/2, so physical weight = 2 * signed_area * wref
        scale = 2.0 * signed_area
        p = a[None, :] + ref[:, 0:1] * (b - a)[None, :] + ref[:, 1:2] * (c - a)[None, :]
        pts.append(p)
        wts.append(scale * wref)
    return np.vstack(pts), np.concatenate(wts)


def integrate_polygon(verts: np.ndarray, fn, min_degree: int = 8) -> float:
    """Integrate scalar ``fn(x)`` over a polygon."""
    pts, wts = polygon_quadrature(verts, min_degree)
    return float(np.sum(wts * np.array([float(fn(p)) for p in pts])))


def integrate_edge(a: np.ndarray, b: np.ndarray, fn, n_points: int = 8) -> float:
    """Integrate scalar ``fn(x)`` along the straight edge ``a -> b``."""
    a = np.asarray(a, dtype=float)
    b = np.asarray(b, dtype=float)
    t, w = edge_rule(n_points)
    length = float(np.linalg.norm(b - a))
    x = a[None, :] + t[:, None] * (b - a)[None, :]
    return float(length * np.sum(w * np.array([float(fn(p)) for p in x])))


def multi_indices(degree: int):
    """2D multi-indices ``(a,b)`` with ``a+b <= degree`` in graded order."""
    out = []
    for total in range(degree + 1):
        for a in range(total, -1, -1):
            out.append((a, total - a))
    return out


def moment_matrix_rank(
    verts: np.ndarray, degree: int, min_degree: int | None = None
) -> tuple[int, int, np.ndarray]:
    """Rank of the centered/scaled cell-moment map on ``P_degree``.

    Returns ``(rank, expected, singular_values)`` where the matrix entries are
    ``avg_K [ ((x-x_K)/h_K)^alpha ((x-x_K)/h_K)^beta ]`` for
    ``|alpha|,|beta| <= degree``.  Full rank ``expected = (degree+1)(degree+2)/2``
    is polynomial unisolvence of the cell moments.
    """
    v = np.asarray(verts, dtype=float)
    center = polygon_centroid(v)
    scale = cell_diameter(v)
    if scale <= 0.0:
        raise ValueError("degenerate cell")
    if min_degree is None:
        min_degree = 2 * degree + 2
    pts, wts = polygon_quadrature(v, min_degree)
    area = abs(polygon_area(v))
    s = (pts - center[None, :]) / scale
    alphas = multi_indices(degree)
    n = len(alphas)
    M = np.zeros((n, n))
    for ia, (ax, ay) in enumerate(alphas):
        for ib, (bx, by) in enumerate(alphas):
            vals = (s[:, 0] ** (ax + bx)) * (s[:, 1] ** (ay + by))
            M[ia, ib] = np.sum(wts * vals) / area
    sv = np.linalg.svd(M, compute_uv=False)
    # relative rank tolerance
    tol = max(M.shape) * np.finfo(float).eps * (sv[0] if len(sv) else 1.0) * 1e2
    rank = int(np.sum(sv > tol))
    return rank, n, sv
