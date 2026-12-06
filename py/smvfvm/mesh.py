"""Mesh and dual-mesh data structures.

A ``Cell`` is an immutable container of *precomputed* geometric quantities
(Section 2.1-2.2 of the paper).  Keeping it frozen and vectorised is the key
performance decision: the per-cell discretisation only ever reads these arrays.

For a cell  K  with counter-clockwise vertices  x_0 .. x_{n-1}  and edge
``i`` joining  x_i -> x_{i+1}  (indices mod n) we store, per edge:

* ``mid[i]``    : edge midpoint  x_sigma
* ``t[i]``      : unit tangent  t_sigma = (x_{i+1} - x_i) / |sigma|
* ``length[i]`` : |sigma|
* ``nstar[i]``  : dual-edge integral normal  N*_{K,sigma} = J (x_sigma - x_K)
                  (length |x_sigma - x_K|, direction from D*_nu to D*_{nu+})
* ``S[i]``      : area of ring triangle  triangle(x_K, x_i, x_{i+1})
* ``ctr[i]``    : centroid of that triangle  x_{K,sigma}  (where Lambda is sampled)
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import List, Sequence

import numpy as np

from . import geometry


@dataclass(frozen=True)
class Cell:
    """One polygonal cell with precomputed geometry (immutable)."""

    vertex_ids: tuple = field()  # global vertex indices, CCW
    verts: np.ndarray = field()  # (n, 2) coordinates, CCW
    barycenter: np.ndarray = field()  # x_K
    area: float = field()  # |K|
    mid: np.ndarray = field()  # (n,2) edge midpoints x_sigma
    t: np.ndarray = field()  # (n,2) unit tangents t_sigma
    length: np.ndarray = field()  # (n,) |sigma|
    nstar: np.ndarray = field()  # (n,2) dual-edge integral normals N*_Ksigma
    S: np.ndarray = field()  # (n,) ring-triangle areas S_{K,sigma}
    ctr: np.ndarray = field()  # (n,2) ring-triangle centroids x_{K,sigma}

    @property
    def n(self) -> int:
        return len(self.vertex_ids)

    def with_vertex_ids(self, vids: Sequence[int]) -> "Cell":
        """Return a copy with global vertex indices rebound."""
        return replace(self, vertex_ids=tuple(int(v) for v in vids))


def build_cell(verts: np.ndarray) -> Cell:
    """Construct a Cell from its CCW vertex coordinates."""
    verts = np.asarray(verts, dtype=float)
    n = len(verts)
    if n < 3:
        raise ValueError("a cell needs at least 3 vertices")

    xK = geometry.polygon_centroid(verts)
    area = geometry.polygon_area(verts)
    if area <= 0.0:
        # ensure counter-clockwise orientation
        verts = verts[::-1]
        area = geometry.polygon_area(verts)
        xK = geometry.polygon_centroid(verts)
    if area <= 0.0:
        raise ValueError("degenerate cell")

    nxt = np.roll(np.arange(n), -1)
    p0 = verts
    p1 = verts[nxt]
    mid = 0.5 * (p0 + p1)
    edge = p1 - p0
    length = np.linalg.norm(edge, axis=1)
    t = edge / length[:, None]

    # dual-edge integral normal  N* = J (x_sigma - x_K)
    nstar = geometry.rotate90(mid - xK)

    # ring-triangle area  S = 0.5 * |(x_i - x_K) x (x_{i+1} - x_K)|
    a = p0 - xK
    b = p1 - xK
    S = 0.5 * (a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0])
    S = np.abs(S)  # positive for CCW with x_K inside

    ctr = (xK[None, :] + p0 + p1) / 3.0

    return Cell(
        vertex_ids=tuple(range(n)),
        verts=verts,
        barycenter=xK,
        area=area,
        mid=mid,
        t=t,
        length=length,
        nstar=nstar,
        S=S,
        ctr=ctr,
    )


@dataclass
class Mesh:
    """Primary polygonal mesh plus dual-mesh data."""

    vertices: np.ndarray  # (nv, 2)
    cells: List[Cell]  # each Cell.vertex_ids index into `vertices`
    dirichlet: np.ndarray  # (nv,) bool: vertex has Dirichlet data
    vertex_cells: List[List[int]] = field(default_factory=list)  # vertex -> cell ids
    dual_area: np.ndarray = field(default=None)  # (nv,) |D*_nu|

    @property
    def n_vertices(self) -> int:
        return len(self.vertices)

    @property
    def n_cells(self) -> int:
        return len(self.cells)

    @property
    def interior(self) -> np.ndarray:
        """Boolean mask of interior (non-Dirichlet) vertices."""
        return ~self.dirichlet

    def compute_adjacency(self) -> None:
        """Build vertex -> cells map and dual-cell areas  |D*_nu|."""
        self.vertex_cells = [[] for _ in range(self.n_vertices)]
        dual = np.zeros(self.n_vertices)
        for cid, cell in enumerate(self.cells):
            n = cell.n
            for local, gv in enumerate(cell.vertex_ids):
                self.vertex_cells[gv].append(cid)
                # quadrilateral D*_nu cap K has area  (S_leaving + S_arriving) / 2
                # S[local]  = ring triangle of the edge *leaving* x_local
                # S[local-1] = ring triangle of the edge *arriving* at x_local
                leaving = cell.S[local]
                arriving = cell.S[(local - 1) % n]
                dual[gv] += 0.5 * (leaving + arriving)
        self.dual_area = dual


def mesh_from_vertices(vertices: np.ndarray, cell_vertex_lists: Sequence[Sequence[int]],
                       dirichlet: np.ndarray = None) -> Mesh:
    """Assemble a Mesh from raw vertices and per-cell global vertex indices.

    Vertices referenced by no cell (which can arise when polygonal cells are
    merged) are dropped and the remaining indices remapped.
    """
    vertices = np.asarray(vertices, dtype=float)

    # keep only vertices referenced by at least one cell
    used = np.zeros(len(vertices), dtype=bool)
    for vids in cell_vertex_lists:
        for v in vids:
            used[int(v)] = True
    remap = np.full(len(vertices), -1, dtype=int)
    keep = np.nonzero(used)[0]
    remap[keep] = np.arange(len(keep))
    vertices = vertices[keep]

    cells = []
    for vids in cell_vertex_lists:
        vids = [int(remap[int(v)]) for v in vids]
        cells.append(build_cell(vertices[vids]).with_vertex_ids(tuple(vids)))

    nv = len(vertices)
    if dirichlet is None:
        dirichlet = _detect_boundary_vertices(cells, nv)
    else:
        dirichlet = np.asarray(dirichlet, dtype=bool)[keep]

    mesh = Mesh(vertices=vertices, cells=cells, dirichlet=dirichlet)
    mesh.compute_adjacency()
    return mesh


def _detect_boundary_vertices(cells: List[Cell], nv: int) -> np.ndarray:
    """A vertex is on the boundary iff some edge is used by exactly one cell."""
    # count undirected edge usage
    edge_count = {}
    for c in cells:
        n = c.n
        for local in range(n):
            a = c.vertex_ids[local]
            b = c.vertex_ids[(local + 1) % n]
            key = (min(a, b), max(a, b))
            edge_count[key] = edge_count.get(key, 0) + 1
    boundary = np.zeros(nv, dtype=bool)
    for (a, b), cnt in edge_count.items():
        if cnt == 1:
            boundary[a] = True
            boundary[b] = True
    return boundary
