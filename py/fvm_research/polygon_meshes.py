"""Deterministic polygonal stress meshes with explicit hanging nodes.

The generators in this module keep consecutive collinear vertices in the
original cell polygons.  In particular, a coarse face adjacent to two fine
faces is represented by two canonical segments rather than by projecting the
fine-side midpoint away.
"""

from __future__ import annotations

from collections import Counter, defaultdict

import numpy as np

from .meshes import MeshData, build_mesh
from .quadrature import cell_diameter, polygon_area


def _cross(a, b):
    return float(a[0] * b[1] - a[1] * b[0])


def _cell_geometry(vertices):
    vertices = np.asarray(vertices, dtype=float)
    n = len(vertices)
    edges = np.roll(vertices, -1, axis=0) - vertices
    lengths = np.linalg.norm(edges, axis=1)
    angles = []
    collinear = []
    for i in range(n):
        incoming = vertices[i] - vertices[i - 1]
        outgoing = vertices[(i + 1) % n] - vertices[i]
        turn = _cross(incoming, outgoing)
        dot = float(np.dot(incoming, outgoing))
        scale = float(np.linalg.norm(incoming) * np.linalg.norm(outgoing))
        turn_angle = float(np.arctan2(turn, dot))
        angles.append(float(np.pi - turn_angle))
        collinear.append(bool(scale > 0.0 and abs(turn) <= 1e-11 * scale and dot > 0.0))
    area = float(polygon_area(vertices))
    diameter = float(cell_diameter(vertices))
    return {
        "area": area,
        "diameter": diameter,
        "diameter2_over_area": diameter * diameter / area,
        "min_edge_length": float(np.min(lengths)),
        "max_edge_length": float(np.max(lengths)),
        "edge_length_ratio": float(np.max(lengths) / np.min(lengths)),
        "min_interior_angle_deg": float(np.degrees(np.min(angles))),
        "max_interior_angle_deg": float(np.degrees(np.max(angles))),
        "collinear": collinear,
    }


def mesh_quality(mesh: MeshData) -> dict:
    """Return original-cell shape quality and true T-junction diagnostics."""
    per_cell = []
    incidences = defaultdict(list)
    for cid, cell in enumerate(mesh.cells):
        geom = _cell_geometry(mesh.vertices[list(cell)])
        per_cell.append(geom)
        for local, vid in enumerate(cell):
            incidences[int(vid)].append((cid, geom["collinear"][local]))

    hanging = []
    for vid, entries in sorted(incidences.items()):
        if len(entries) >= 3 and any(x[1] for x in entries) and any(not x[1] for x in entries):
            hanging.append(int(vid))
    hist = Counter(len(cell) for cell in mesh.cells)
    return {
        "family": mesh.family,
        "level": int(mesh.level),
        "n_vertices": int(mesh.n_vertices),
        "n_cells": int(mesh.n_cells),
        "n_faces": int(mesh.n_faces),
        "edge_count_histogram": {str(k): int(hist[k]) for k in sorted(hist)},
        "total_area": float(sum(x["area"] for x in per_cell)),
        "min_area": float(min(x["area"] for x in per_cell)),
        "max_area": float(max(x["area"] for x in per_cell)),
        "min_diameter": float(min(x["diameter"] for x in per_cell)),
        "max_diameter": float(max(x["diameter"] for x in per_cell)),
        "min_diameter2_over_area": float(min(x["diameter2_over_area"] for x in per_cell)),
        "max_diameter2_over_area": float(max(x["diameter2_over_area"] for x in per_cell)),
        "min_edge_length": float(min(x["min_edge_length"] for x in per_cell)),
        "max_edge_length": float(max(x["max_edge_length"] for x in per_cell)),
        "max_edge_length_ratio": float(max(x["edge_length_ratio"] for x in per_cell)),
        "min_interior_angle_deg": float(min(x["min_interior_angle_deg"] for x in per_cell)),
        "max_interior_angle_deg": float(max(x["max_interior_angle_deg"] for x in per_cell)),
        "n_collinear_vertices": int(sum(sum(x["collinear"]) for x in per_cell)),
        "n_true_hanging_nodes": len(hanging),
        "true_hanging_node_ids": hanging,
        "h_max": float(mesh.h_max),
    }


def hanging_polygon_mesh(level: int, graded: bool = False) -> MeshData:
    """Coarse left / twice-fine right grid with explicit conforming segments.

    If ``graded`` is true, the fixed tensor map ``(x,y) -> (x^2,y^2)`` is
    applied after constructing the topology.  No cells are removed.
    """
    level = int(level)
    if level < 0:
        raise ValueError("level must be nonnegative")
    n = 2 * 2 ** level
    nl, nr = n // 2, n
    ny_l, ny_r = n, 2 * n
    xl = np.linspace(0.0, 0.5, nl + 1)
    xr = np.linspace(0.5, 1.0, nr + 1)
    yr = np.linspace(0.0, 1.0, ny_r + 1)
    yl = yr[::2]
    if graded:
        xl, xr, yl, yr = xl**2, xr**2, yl**2, yr**2

    vertices = []
    lookup = {}

    def vid(x, y):
        key = (float(x), float(y))
        if key not in lookup:
            lookup[key] = len(vertices)
            vertices.append(key)
        return lookup[key]

    cells = []
    for j in range(ny_l):
        for i in range(nl):
            points = [(xl[i], yl[j]), (xl[i + 1], yl[j])]
            if i == nl - 1:
                points.append((xl[i + 1], yr[2 * j + 1]))
            points.extend([(xl[i + 1], yl[j + 1]), (xl[i], yl[j + 1])])
            cells.append(tuple(vid(*p) for p in points))
    for j in range(ny_r):
        for i in range(nr):
            points = [
                (xr[i], yr[j]),
                (xr[i + 1], yr[j]),
                (xr[i + 1], yr[j + 1]),
                (xr[i], yr[j + 1]),
            ]
            cells.append(tuple(vid(*p) for p in points))
    family = "graded_hanging" if graded else "hanging"
    return build_mesh(family, level, 0, np.asarray(vertices), cells)


def nonconvex_l_hanging_mesh() -> MeshData:
    """Three-cell exact patch: one concave L and two right-hand rectangles."""
    coordinates = [
        (0.0, 0.0),
        (0.5, 0.0),
        (0.5, 0.25),
        (0.5, 0.5),
        (1.0, 0.5),
        (1.0, 1.0),
        (0.0, 1.0),
        (1.0, 0.0),
        (1.0, 0.25),
    ]
    # CCW L; lower and upper rectangles on its right.
    cells = [
        (0, 1, 2, 3, 4, 5, 6),
        (1, 7, 8, 2),
        (2, 8, 4, 3),
    ]
    return build_mesh("nonconvex_l_hanging", 0, 0, np.asarray(coordinates), cells)


def _clip_half_plane(poly, normal, bound):
    """Clip a CCW convex polygon by ``normal.dot(x) <= bound``."""
    if not poly:
        return []
    out = []
    previous = np.asarray(poly[-1], dtype=float)
    value_previous = float(np.dot(normal, previous) - bound)
    for current_raw in poly:
        current = np.asarray(current_raw, dtype=float)
        value_current = float(np.dot(normal, current) - bound)
        previous_inside = value_previous <= 0.0
        current_inside = value_current <= 0.0
        if current_inside != previous_inside:
            denominator = value_previous - value_current
            if denominator == 0.0:
                raise ValueError("degenerate Voronoi clipping intersection")
            t = value_previous / denominator
            out.append(previous + t * (current - previous))
        if current_inside:
            out.append(current)
        previous, value_previous = current, value_current
    return out


def _voronoi_cell(site, sites):
    poly = [np.array(p, dtype=float) for p in ((0, 0), (1, 0), (1, 1), (0, 1))]
    for other in sites:
        if np.array_equal(other, site):
            continue
        normal = 2.0 * (other - site)
        bound = float(np.dot(other, other) - np.dot(site, site))
        poly = _clip_half_plane(poly, normal, bound)
        if not poly:
            raise ValueError("empty Voronoi cell")
    # Clipping can repeat a point only through roundoff at a vertex.  Remove
    # consecutive duplicates before MeshData assigns topological identities.
    clean = []
    for point in poly:
        if not clean or not np.allclose(point, clean[-1], rtol=0.0, atol=1e-14):
            clean.append(point)
    if len(clean) > 1 and np.allclose(clean[0], clean[-1], rtol=0.0, atol=1e-14):
        clean.pop()
    return clean


def voronoi_mixed_mesh(level: int) -> MeshData:
    """Clipped Voronoi mesh from a deterministic jittered tensor grid."""
    level = int(level)
    if level < 0:
        raise ValueError("level must be nonnegative")
    n = 3 * 2 ** level
    rng = np.random.default_rng(1729)
    jitter = rng.uniform(-0.18, 0.18, size=(n, n, 2)) / n
    sites = np.array(
        [
            (i + 0.5) / n + jitter[j, i, 0]
            for j in range(n)
            for i in range(n)
        ]
    )
    # Construct x/y explicitly to avoid any dependence on array ordering tricks.
    sites = np.array(
        [
            ((i + 0.5) / n + jitter[j, i, 0], (j + 0.5) / n + jitter[j, i, 1])
            for j in range(n)
            for i in range(n)
        ]
    )
    polygons = [_voronoi_cell(site, sites) for site in sites]
    vertices = []
    lookup = {}
    cells = []

    def vid(point):
        # Quantization is only an identity key for shared clipping intersections;
        # the stored coordinates remain the original floating-point values.
        #
        # Fixed canonicalization rule (mesh generator, not a scheme parameter):
        # clip intersections produced by different cells agree only to roundoff
        # (~1e-16).  Rounding to 12 decimals merges numerically identical
        # vertices; distinct Voronoi vertices are separated by >= 5.8e-5 on the
        # tested levels, so no geometrically distinct points are merged.
        key = tuple(np.round(np.asarray(point, dtype=float), decimals=12))
        if key not in lookup:
            lookup[key] = len(vertices)
            vertices.append(np.asarray(point, dtype=float))
        return lookup[key]

    for poly in polygons:
        cells.append(tuple(vid(point) for point in poly))
    return build_mesh("voronoi_mixed", level, 1729, np.asarray(vertices), cells)
