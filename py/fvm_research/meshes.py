"""Mesh families for the common problem contract (M1).

``MeshData`` stores unique canonical faces.  Each face ``(id)`` has endpoints
``a < b``, a midpoint, length, and unit ``normal`` equal to the right normal of
``a -> b``.  For each adjacent cell the entry ``(cell_id, sign)`` records the
cell's CCW edge traversal: ``sign = +1`` if the cell traverses ``a -> b`` and
``-1`` otherwise.  The cell balance uses ``sign * F_face``; on a boundary face
the outward normal is ``sign * normal``.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from typing import Callable, Sequence

import numpy as np

from .quadrature import cell_diameter, polygon_area


@dataclass(frozen=True)
class Face:
    id: int
    a: int
    b: int
    midpoint: np.ndarray
    length: float
    normal: np.ndarray
    cells: tuple  # ((cell_id, sign), ...)
    boundary_tag: str | None

    @property
    def is_boundary(self) -> bool:
        return len(self.cells) == 1

    @property
    def boundary_cell(self) -> int:
        if not self.is_boundary:
            raise ValueError("face is not a boundary face")
        return self.cells[0][0]

    @property
    def boundary_outward_normal(self) -> np.ndarray:
        """Outward normal of Omega for a boundary face."""
        if not self.is_boundary:
            raise ValueError("face is not a boundary face")
        return float(self.cells[0][1]) * self.normal


@dataclass(eq=False)
class MeshData:
    family: str
    level: int
    seed: int
    vertices: np.ndarray
    cells: tuple  # tuple of tuples of vertex indices (CCW)
    faces: tuple  # tuple of Face
    cell_faces: tuple  # per cell: tuple of (face_id, sign)
    h_max: float
    diagnostics: dict = field(default_factory=dict)

    @property
    def n_vertices(self) -> int:
        return len(self.vertices)

    @property
    def n_cells(self) -> int:
        return len(self.cells)

    @property
    def n_faces(self) -> int:
        return len(self.faces)

    def cell_vertices(self, cid: int) -> np.ndarray:
        return self.vertices[list(self.cells[cid])]

    def boundary_faces(self, tag: str | None = None):
        return [
            f
            for f in self.faces
            if f.is_boundary and (tag is None or f.boundary_tag == tag)
        ]


def _boundary_tag(midpoint: np.ndarray, tol: float = 1e-9) -> str:
    x, y = float(midpoint[0]), float(midpoint[1])
    if abs(x) <= tol:
        return "left"
    if abs(x - 1.0) <= tol:
        return "right"
    if abs(y) <= tol:
        return "bottom"
    if abs(y - 1.0) <= tol:
        return "top"
    raise ValueError(f"boundary face midpoint {midpoint} is not on the unit-square boundary")


def build_mesh(
    family: str,
    level: int,
    seed: int,
    vertices: np.ndarray,
    cells: Sequence[Sequence[int]],
) -> MeshData:
    """Validate raw (vertices, cells) and build canonical faces/diagnostics."""
    vertices = np.asarray(vertices, dtype=float)
    cells = tuple(tuple(int(v) for v in c) for c in cells)

    # validate cells: CCW, positive area
    areas = np.zeros(len(cells))
    diam = np.zeros(len(cells))
    for cid, cell in enumerate(cells):
        if len(cell) < 3:
            raise ValueError(f"cell {cid} has fewer than 3 vertices")
        if len(set(cell)) != len(cell):
            raise ValueError(f"cell {cid} repeats a vertex")
        v = vertices[list(cell)]
        a = polygon_area(v)
        if a <= 0.0:
            raise ValueError(f"cell {cid} is not counter-clockwise / has nonpositive area")
        areas[cid] = a
        diam[cid] = cell_diameter(v)

    edge_map: dict = {}
    for cid, cell in enumerate(cells):
        n = len(cell)
        for i in range(n):
            u, v = cell[i], cell[(i + 1) % n]
            key = (u, v) if u < v else (v, u)
            sign = 1 if u < v else -1
            edge_map.setdefault(key, []).append((cid, sign))

    faces = []
    cell_faces = [[] for _ in cells]
    for fid, (key) in enumerate(sorted(edge_map)):
        entries = edge_map[key]
        if len(entries) not in (1, 2):
            raise ValueError(f"non-manifold edge {key} shared by {len(entries)} cells")
        if len(entries) == 2:
            (c1, s1), (c2, s2) = entries
            if c1 == c2:
                raise ValueError(f"edge {key} used twice by cell {c1}")
            # adjacent CCW cells must traverse the shared edge in opposite directions
            if s1 + s2 != 0:
                raise ValueError(f"inconsistent orientation on shared edge {key}")
            tag = None
        else:
            tag = _boundary_tag(
                0.5 * (vertices[key[0]] + vertices[key[1]])
            )
        a, b = key
        d = vertices[b] - vertices[a]
        length = float(np.linalg.norm(d))
        if length <= 0.0:
            raise ValueError("zero-length edge")
        normal = np.array([d[1], -d[0]]) / length  # right normal of a -> b
        midpoint = 0.5 * (vertices[a] + vertices[b])
        face = Face(
            id=fid,
            a=a,
            b=b,
            midpoint=midpoint,
            length=length,
            normal=normal,
            cells=tuple(sorted(entries)),
            boundary_tag=tag,
        )
        faces.append(face)
        for cid, sign in entries:
            cell_faces[cid].append((fid, sign))

    total_area = float(np.sum(areas))
    if abs(total_area - 1.0) > 1e-9:
        raise ValueError(f"cells do not tile the unit square (total area={total_area})")

    quality = diam * diam / areas
    diagnostics = {
        "n_vertices": int(len(vertices)),
        "n_cells": int(len(cells)),
        "n_faces": int(len(faces)),
        "n_boundary_faces": int(sum(1 for f in faces if f.is_boundary)),
        "total_area": total_area,
        "min_area": float(np.min(areas)),
        "max_area": float(np.max(areas)),
        "h_max": float(np.max(diam)),
        "h_min": float(np.min(diam)),
        "max_quality_ratio": float(np.max(quality)),
        "min_quality_ratio": float(np.min(quality)),
    }
    return MeshData(
        family=family,
        level=int(level),
        seed=int(seed),
        vertices=vertices,
        cells=cells,
        faces=tuple(faces),
        cell_faces=tuple(tuple(sorted(cf)) for cf in cell_faces),
        h_max=float(np.max(diam)),
        diagnostics=diagnostics,
    )


def _grid_mesh(
    family: str,
    level: int,
    seed: int,
    n: int,
    mapfunc: Callable[[float, float], tuple[float, float]],
    triangles: bool,
) -> MeshData:
    xs = np.linspace(0.0, 1.0, n + 1)

    def vid(i: int, j: int) -> int:
        return i + j * (n + 1)

    verts = []
    for j in range(n + 1):
        for i in range(n + 1):
            x, y = mapfunc(float(xs[i]), float(xs[j]))
            verts.append((x, y))
    verts = np.array(verts, dtype=float)

    cells = []
    for j in range(n):
        for i in range(n):
            a, b = vid(i, j), vid(i + 1, j)
            c, d = vid(i + 1, j + 1), vid(i, j + 1)
            if triangles:
                cells.append((a, b, c))
                cells.append((a, c, d))
            else:
                cells.append((a, b, c, d))
    return build_mesh(family, level, seed, verts, cells)


class MeshFamily(ABC):
    name: str = ""

    @abstractmethod
    def generate(self, level: int, seed: int = 0) -> MeshData:
        """Return the mesh for refinement level ``level`` (deterministic)."""
        raise NotImplementedError


class TriangularMeshFamily(MeshFamily):
    name = "triangular"

    def generate(self, level: int, seed: int = 0) -> MeshData:
        n = 4 * 2 ** int(level)
        return _grid_mesh(self.name, level, seed, n, lambda x, y: (x, y), triangles=True)


class KershawMeshFamily(MeshFamily):
    name = "kershaw"

    def __init__(self, amplitude: float = 0.1):
        self.amplitude = float(amplitude)

    def generate(self, level: int, seed: int = 0) -> MeshData:
        n = 4 * 2 ** int(level)
        amp = self.amplitude

        def mapfunc(xi: float, eta: float):
            x = xi + amp * np.sin(np.pi * xi) * np.sin(2.0 * np.pi * eta)
            y = eta + amp * np.sin(2.0 * np.pi * xi) * np.sin(np.pi * eta)
            return float(x), float(y)

        return _grid_mesh(self.name, level, seed, n, mapfunc, triangles=False)


class SineMeshFamily(MeshFamily):
    name = "sine"

    def __init__(self, amplitude: float = 0.1):
        self.amplitude = float(amplitude)

    def generate(self, level: int, seed: int = 0) -> MeshData:
        n = 4 * 2 ** int(level)
        amp = self.amplitude

        def mapfunc(xi: float, eta: float):
            d = amp * np.sin(2.0 * np.pi * xi) * np.sin(2.0 * np.pi * eta)
            return float(xi + d), float(eta + d)

        return _grid_mesh(self.name, level, seed, n, mapfunc, triangles=False)


_FAMILIES = {
    "triangular": TriangularMeshFamily(),
    "kershaw": KershawMeshFamily(),
    "sine": SineMeshFamily(),
}


def mesh_families() -> dict:
    return dict(_FAMILIES)


def mesh_family(name: str) -> MeshFamily:
    try:
        return _FAMILIES[name]
    except KeyError as exc:
        raise KeyError(f"unknown mesh family {name!r}; known: {sorted(_FAMILIES)}") from exc
