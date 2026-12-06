"""Mesh generators (Factory pattern).

Four mesh families reproduce the four types of Figure 2 of the paper:

* ``triangular`` -- uniform right-triangle mesh (each unit square -> 2 triangles)
* ``sine``       -- smooth sine-distorted quadrilateral mesh (a diffeomorphism)
* ``kershaw``    -- smooth sheared "quasi-parallelogram" quadrilateral mesh
* ``nonconvex``  -- polygonal mesh whose cells are unions of squares (L-shaped,
                    hence genuinely non-convex) plus light random vertex jitter

Every generator returns raw ``(vertices, cell_vertex_lists)``; the boundary
(Dirichlet) vertices are detected by :func:`smvfvm.mesh.mesh_from_vertices`.
"""

from __future__ import annotations

import numpy as np

from .mesh import mesh_from_vertices

__all__ = [
    "triangular_mesh",
    "sine_mesh",
    "kershaw_mesh",
    "nonconvex_mesh",
    "mesh_factory",
]


def _grid_quad_mesh(n, mapfunc):
    """Quadrilateral mesh: (n+1)^2 nodes pushed through a smooth map.

    ``mapfunc(xi, eta) -> (x, y)`` is applied to the logical grid points.
    Vertices are stored in row-major (j, then i) order, matching ``vid``.
    """
    xs = np.linspace(0.0, 1.0, n + 1)

    def vid(i, j):
        return i + j * (n + 1)

    verts = []
    for j in range(n + 1):
        for i in range(n + 1):
            x, y = mapfunc(xs[i], xs[j])
            verts.append((x, y))
    verts = np.array(verts)

    cells = []
    for j in range(n):
        for i in range(n):
            cells.append((vid(i, j), vid(i + 1, j), vid(i + 1, j + 1), vid(i, j + 1)))
    return verts, cells


def triangular_mesh(n):
    """Uniform triangular mesh (n squares per side, 2 triangles each)."""
    xs = np.linspace(0.0, 1.0, n + 1)

    def vid(i, j):
        return i + j * (n + 1)

    verts = np.array([[xs[i], xs[j]] for j in range(n + 1) for i in range(n + 1)])
    cells = []
    for j in range(n):
        for i in range(n):
            a = vid(i, j)
            b = vid(i + 1, j)
            c = vid(i + 1, j + 1)
            d = vid(i, j + 1)
            cells.append((a, b, c))
            cells.append((a, c, d))
    return verts, cells


def sine_mesh(n, amplitude=0.1):
    """Sine-distorted quadrilateral mesh (smooth, boundary *and* midline fixed).

    Uses a full sine period in each direction so that the lines  x=0.5  and
    y=0.5  remain straight grid lines -- required by Example 4, whose material
    interfaces lie on those lines.
    """
    def mapfunc(xi, eta):
        d = amplitude * np.sin(2.0 * np.pi * xi) * np.sin(2.0 * np.pi * eta)
        return xi + d, eta + d

    return _grid_quad_mesh(n, mapfunc)


def kershaw_mesh(n, amplitude=0.1):
    """Kershaw-type smooth sheared quadrilateral mesh (quasi-parallelogram).

    The x-lines bow with ``sin(2*pi*eta)`` and the y-lines with ``sin(2*pi*xi)``,
    both vanishing on the boundary, giving the classic smooth shear.
    """
    def mapfunc(xi, eta):
        x = xi + amplitude * np.sin(np.pi * xi) * np.sin(2.0 * np.pi * eta)
        y = eta + amplitude * np.sin(2.0 * np.pi * xi) * np.sin(np.pi * eta)
        return x, y

    return _grid_quad_mesh(n, mapfunc)


def nonconvex_mesh(n, merge_prob=0.5, jitter=0.0, seed=0):
    """Non-convex polygonal mesh.

    The n x n grid of squares is grouped into 2 x 2 blocks; each block is either
    kept as four squares or collapsed into a single L-shaped (non-convex)
    hexagon by removing one of its four squares.  Optional uniform vertex
    jitter (``jitter`` * local spacing) makes the boundary slightly irregular.
    Requires even ``n``.
    """
    if n % 2 != 0:
        raise ValueError("nonconvex_mesh requires an even n")
    rng = np.random.default_rng(seed)

    xs = np.linspace(0.0, 1.0, n + 1)

    def vid(i, j):
        return i + j * (n + 1)

    # build vertices (perturbed)
    verts = []
    for j in range(n + 1):
        for i in range(n + 1):
            x = xs[i]
            y = xs[j]
            if jitter > 0 and 0 < i < n and 0 < j < n:
                x += jitter * (2 * rng.random() - 1.0) / n
                y += jitter * (2 * rng.random() - 1.0) / n
            verts.append((x, y))
    verts = np.array(verts)

    cells = []
    # L-shaped hexagon boundary (CCW) in relative block coords (di, dj),
    # one entry per "cut" square (0=BL, 1=BR, 2=TL, 3=TR).
    L_BOUNDARY = {
        0: [(1, 0), (2, 0), (2, 2), (0, 2), (0, 1), (1, 1)],
        1: [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (0, 2)],
        2: [(0, 0), (2, 0), (2, 2), (1, 2), (1, 1), (0, 1)],
        3: [(0, 0), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2)],
    }
    SQUARES = [
        [(0, 0), (1, 0), (1, 1), (0, 1)],
        [(1, 0), (2, 0), (2, 1), (1, 1)],
        [(0, 1), (1, 1), (1, 2), (0, 2)],
        [(1, 1), (2, 1), (2, 2), (1, 2)],
    ]
    for bj in range(n // 2):
        for bi in range(n // 2):
            i0, j0 = 2 * bi, 2 * bj
            if rng.random() < merge_prob:
                cut = int(rng.integers(0, 4))
                # the single remaining square (convex cell)
                cells.append(tuple(vid(i0 + di, j0 + dj) for di, dj in SQUARES[cut]))
                # the other three squares merged into one non-convex hexagon
                cells.append(tuple(vid(i0 + di, j0 + dj) for di, dj in L_BOUNDARY[cut]))
            else:
                for dj in range(2):
                    for di in range(2):
                        i, j = i0 + di, j0 + dj
                        cells.append((vid(i, j), vid(i + 1, j), vid(i + 1, j + 1), vid(i, j + 1)))
    return verts, cells


def mesh_factory(name, n, **kwargs):
    """Return a fully built :class:`~smvfvm.mesh.Mesh` for a named family."""
    name = name.lower()
    if name == "triangular":
        verts, cells = triangular_mesh(n)
    elif name == "sine":
        verts, cells = sine_mesh(n, kwargs.get("amplitude", 0.1))
    elif name == "kershaw":
        verts, cells = kershaw_mesh(n, kwargs.get("amplitude", 0.1))
    elif name == "nonconvex":
        verts, cells = nonconvex_mesh(
            n, merge_prob=kwargs.get("merge_prob", 0.5),
            jitter=kwargs.get("jitter", 0.0), seed=kwargs.get("seed", 0))
    else:
        raise ValueError(f"unknown mesh family {name!r}")
    return mesh_from_vertices(verts, cells)
