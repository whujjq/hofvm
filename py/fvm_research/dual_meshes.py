"""Centroid-dual quadrilateral meshes for vertex-centered finite volumes.

The construction is fixed by ``pf-rt-vertex-dual-v1``: one dual control volume
per primal vertex, arithmetic cell centers, primal boundary-edge midpoints, and
original corner points.  It deliberately performs no triangulation, relaxation,
or geometry repair.
"""

from __future__ import annotations

import math

import numpy as np

from .meshes import MeshData, build_mesh


def _angular_order(
    origin: np.ndarray, keyed_points: list[tuple[int, np.ndarray]]
) -> list[int]:
    """Return vertex ids in CCW angular order about ``origin``."""
    ordered = sorted(
        keyed_points,
        key=lambda item: math.atan2(
            float(item[1][1] - origin[1]), float(item[1][0] - origin[0])
        ),
    )
    return [vid for vid, _ in ordered]


def _sector_order(
    origin: np.ndarray, keyed_points: list[tuple[int, np.ndarray]]
) -> list[int]:
    """CCW order inside a boundary sector, without an atan2 branch-cut jump."""
    rays = [np.asarray(point, dtype=float) - origin for _, point in keyed_points]
    reference = np.sum(rays, axis=0)
    if np.linalg.norm(reference) <= 1e-15:
        raise ValueError("cannot determine an interior reference direction for boundary sector")

    def relative_angle(item):
        ray = np.asarray(item[1], dtype=float) - origin
        cross = float(reference[0] * ray[1] - reference[1] * ray[0])
        dot = float(reference @ ray)
        return math.atan2(cross, dot)

    return [vid for vid, _ in sorted(keyed_points, key=relative_angle)]


def centroid_dual_quad_mesh(primal: MeshData) -> MeshData:
    """Build the locked centroid-dual quad mesh of a logical primal quad mesh.

    Every returned cell index is the index of its owning primal vertex.  The
    same ownership array is stored in ``diagnostics['primal_vertex_per_dual_cell']``
    to make the conservation interpretation auditable.

    Raises ``ValueError`` on unexpected incidence or invalid geometry.  In
    particular, this function never silently substitutes another dual mesh.
    """
    if any(len(cell) != 4 for cell in primal.cells):
        raise ValueError("centroid vertex dual requires a pure quadrilateral primal mesh")

    n_primal_vertices = primal.n_vertices
    incident_cells: list[list[int]] = [[] for _ in range(n_primal_vertices)]
    for cid, cell in enumerate(primal.cells):
        for vid in cell:
            incident_cells[vid].append(cid)

    incident_boundary_faces: list[list[int]] = [
        [] for _ in range(n_primal_vertices)
    ]
    for face in primal.faces:
        if not face.is_boundary:
            continue
        incident_boundary_faces[face.a].append(face.id)
        incident_boundary_faces[face.b].append(face.id)

    # Incidence-keyed dual vertices: all primal cell centers first, then one
    # point per primal boundary edge, then one point per original corner.
    dual_vertices = [
        np.mean(primal.vertices[list(cell)], axis=0) for cell in primal.cells
    ]
    midpoint_ids: dict[int, int] = {}
    for face in primal.faces:
        if not face.is_boundary:
            continue
        midpoint_ids[face.id] = len(dual_vertices)
        dual_vertices.append(np.asarray(face.midpoint, dtype=float))

    corner_ids: dict[int, int] = {}
    vertex_kinds: list[str] = []
    for vid in range(n_primal_vertices):
        fids = incident_boundary_faces[vid]
        cids = incident_cells[vid]
        if not fids:
            if len(cids) != 4:
                raise ValueError(
                    f"interior primal vertex {vid} has {len(cids)} incident cells, expected 4"
                )
            vertex_kinds.append("interior")
            continue
        if len(fids) != 2:
            raise ValueError(
                f"boundary primal vertex {vid} has {len(fids)} boundary edges, expected 2"
            )
        tags = {primal.faces[fid].boundary_tag for fid in fids}
        if len(cids) == 1:
            if len(tags) != 2:
                raise ValueError(
                    f"corner primal vertex {vid} does not have two distinct boundary tags"
                )
            corner_ids[vid] = len(dual_vertices)
            dual_vertices.append(np.asarray(primal.vertices[vid], dtype=float))
            vertex_kinds.append("corner")
        elif len(cids) == 2:
            if len(tags) != 1:
                raise ValueError(
                    f"non-corner primal vertex {vid} has inconsistent boundary tags"
                )
            vertex_kinds.append("boundary")
        else:
            raise ValueError(
                f"boundary primal vertex {vid} has {len(cids)} incident cells, expected 1 or 2"
            )

    dual_cells: list[tuple[int, ...]] = []
    for vid in range(n_primal_vertices):
        origin = np.asarray(primal.vertices[vid], dtype=float)
        cids = incident_cells[vid]
        fids = incident_boundary_faces[vid]
        kind = vertex_kinds[vid]
        if kind == "interior":
            points = [(cid, dual_vertices[cid]) for cid in cids]
            cell = _angular_order(origin, points)
        elif kind == "boundary":
            points = [(cid, dual_vertices[cid]) for cid in cids]
            points.extend(
                (midpoint_ids[fid], dual_vertices[midpoint_ids[fid]]) for fid in fids
            )
            cell = _sector_order(origin, points)
        else:
            points = [(cid, dual_vertices[cid]) for cid in cids]
            points.extend(
                (midpoint_ids[fid], dual_vertices[midpoint_ids[fid]]) for fid in fids
            )
            cell = [corner_ids[vid], *_sector_order(origin, points)]
        if len(cell) != 4 or len(set(cell)) != 4:
            raise ValueError(
                f"primal vertex {vid} produced {len(cell)} distinct dual vertices, expected 4"
            )
        dual_cells.append(tuple(cell))

    dual = build_mesh(
        f"{primal.family}-centroid-vertex-dual",
        primal.level,
        primal.seed,
        np.asarray(dual_vertices, dtype=float),
        dual_cells,
    )
    dual.diagnostics.update(
        {
            "dual_topology": "centroid-dual-quad-v1",
            "primal_family": primal.family,
            "primal_vertex_per_dual_cell": tuple(range(n_primal_vertices)),
            "dual_vertex_kind_per_cell": tuple(vertex_kinds),
            "n_primal_cells": primal.n_cells,
            "n_primal_vertices": n_primal_vertices,
            "n_interior_owner_vertices": vertex_kinds.count("interior"),
            "n_noncorner_boundary_owner_vertices": vertex_kinds.count("boundary"),
            "n_corner_owner_vertices": vertex_kinds.count("corner"),
        }
    )
    return dual
