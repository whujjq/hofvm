"""Geometry primitives for the finite volume scheme.

Everything here is a pure function of immutable inputs -- no state, no mutation.
This is the "immutable mathematical definitions" layer.
"""

from __future__ import annotations

import numpy as np

#: 90-degree counter-clockwise rotation matrix  J = [[0, -1], [1, 0]]
J = np.array([[0.0, -1.0], [1.0, 0.0]])


def rotate90(v: np.ndarray) -> np.ndarray:
    """Apply the CCW rotation  J v  to a 2-vector (or (n,2) array)."""
    v = np.asarray(v, dtype=float)
    if v.ndim == 1:
        return np.array([-v[1], v[0]])
    return np.column_stack((-v[:, 1], v[:, 0]))


def cross2(a: np.ndarray, b: np.ndarray) -> float:
    """2D cross product  a_x b_y - a_y b_x."""
    return a[0] * b[1] - a[1] * b[0]


def polygon_area(verts: np.ndarray) -> float:
    """Signed area of a polygon given by an (n,2) array of vertices.

    Positive for counter-clockwise ordering (shoelace formula).
    """
    x = verts[:, 0]
    y = verts[:, 1]
    return 0.5 * float(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1)))


def polygon_centroid(verts: np.ndarray) -> np.ndarray:
    """Area centroid of a polygon (shoelace / Green's theorem formula)."""
    x = verts[:, 0]
    y = verts[:, 1]
    xr = np.roll(x, -1)
    yr = np.roll(y, -1)
    cross = x * yr - xr * y
    area6 = 3.0 * np.sum(cross)  # = 6 * area
    cx = np.sum((x + xr) * cross) / area6
    cy = np.sum((y + yr) * cross) / area6
    return np.array([cx, cy])


def triangle_area(a: np.ndarray, b: np.ndarray, c: np.ndarray) -> float:
    """Area of the triangle with vertices a, b, c."""
    return 0.5 * abs(cross2(b - a, c - a))


def triangle_centroid(a: np.ndarray, b: np.ndarray, c: np.ndarray) -> np.ndarray:
    """Centroid of the triangle with vertices a, b, c."""
    return (a + b + c) / 3.0
