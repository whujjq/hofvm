"""Macro-cell RT/FVE on straight-sided simple polygon meshes.

The original polygons remain the pressure and conservation cells.  A fixed
ear-clipping triangulation on their existing vertices represents the RT flux;
no Steiner points, stabilization, penalty, or diagonal optimization are used.
This is a partition-dependent numerical extension, not a claim of classical
polynomial RT unisolvence on an arbitrary polygon.
"""

from __future__ import annotations

import math
import weakref

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from ..meshes import MeshData, build_mesh
from ..problems import BoundaryCondition, ProblemCase
from ..quadrature import cell_diameter, polygon_area, triangle_rule
from ..schemes import DiscreteSystem, SchemeAdapter
from .pf_rt_tri import PFRTTriAdapter


def _cross2(a, b):
    return float(a[0] * b[1] - a[1] * b[0])


def _orientation(a, b, c):
    return _cross2(b - a, c - a)


def _on_segment(a, b, p):
    return (
        min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
        and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
        and _orientation(a, b, p) == 0.0
    )


def _segments_intersect(a, b, c, d):
    o1, o2 = _orientation(a, b, c), _orientation(a, b, d)
    o3, o4 = _orientation(c, d, a), _orientation(c, d, b)
    if ((o1 > 0.0 and o2 < 0.0) or (o1 < 0.0 and o2 > 0.0)) and (
        (o3 > 0.0 and o4 < 0.0) or (o3 < 0.0 and o4 > 0.0)
    ):
        return True
    return (
        (o1 == 0.0 and _on_segment(a, b, c))
        or (o2 == 0.0 and _on_segment(a, b, d))
        or (o3 == 0.0 and _on_segment(c, d, a))
        or (o4 == 0.0 and _on_segment(c, d, b))
    )


def _validate_simple_ccw(vertices):
    v = np.asarray(vertices, dtype=float)
    if v.ndim != 2 or v.shape[1] != 2 or len(v) < 3:
        raise ValueError("a polygon needs at least three 2D vertices")
    if len({tuple(p) for p in v}) != len(v):
        raise ValueError("polygon has repeated geometric vertices")
    if polygon_area(v) <= 0.0:
        raise ValueError("polygon must have positive CCW signed area")
    n = len(v)
    for i in range(n):
        if np.array_equal(v[i], v[(i + 1) % n]):
            raise ValueError("polygon has a zero-length edge")
        for j in range(i + 1, n):
            if j == i or j == (i + 1) % n or i == (j + 1) % n:
                continue
            if _segments_intersect(v[i], v[(i + 1) % n], v[j], v[(j + 1) % n]):
                raise ValueError("self-intersecting polygon is outside the declared scope")
    return v


def ear_clip_polygon(vertices):
    """Deterministically ear-clip a simple CCW polygon without Steiner points."""
    v = _validate_simple_ccw(vertices)
    remaining = list(range(len(v)))
    triangles = []
    while len(remaining) > 3:
        accepted = None
        for pos in range(len(remaining)):
            ia = remaining[pos - 1]
            ib = remaining[pos]
            ic = remaining[(pos + 1) % len(remaining)]
            a, b, c = v[ia], v[ib], v[ic]
            if _orientation(a, b, c) <= 0.0:
                continue
            contains_other = False
            for iv in remaining:
                if iv in (ia, ib, ic):
                    continue
                p = v[iv]
                if (
                    _orientation(a, b, p) >= 0.0
                    and _orientation(b, c, p) >= 0.0
                    and _orientation(c, a, p) >= 0.0
                ):
                    contains_other = True
                    break
            if contains_other:
                continue
            accepted = (ia, ib, ic)
            break
        if accepted is None:
            raise ValueError("deterministic ear clipping found no admissible CCW ear")
        triangles.append(accepted)
        remaining.remove(accepted[1])
    if _orientation(v[remaining[0]], v[remaining[1]], v[remaining[2]]) <= 0.0:
        raise ValueError("final ear-clipping triangle is not positively oriented")
    triangles.append(tuple(remaining))
    if len(triangles) != len(v) - 2:
        raise RuntimeError("ear-clipping triangle count mismatch")
    area_sum = sum(0.5 * _orientation(v[a], v[b], v[c]) for a, b, c in triangles)
    if not math.isclose(area_sum, float(polygon_area(v)), rel_tol=1e-12, abs_tol=1e-14):
        raise ValueError("ear-clipping triangles do not preserve polygon area")
    return triangles


def _poly_mul(a, b):
    out = {}
    for (ax, ay), av in a.items():
        for (bx, by), bv in b.items():
            key = (ax + bx, ay + by)
            out[key] = out.get(key, 0.0) + av * bv
    return {key: value for key, value in out.items() if value != 0.0}


def _poly_pow(a, exponent):
    out = {(0, 0): 1.0}
    for _ in range(int(exponent)):
        out = _poly_mul(out, a)
    return out


def _triangle_quality(vertices):
    """Return (min_angle_deg, max_angle_deg, edge_ratio, min_edge, max_edge)."""
    v = np.asarray(vertices, dtype=float)
    edges = np.roll(v, -1, axis=0) - v
    lengths = np.linalg.norm(edges, axis=1)
    angles = []
    for i in range(3):
        a = v[i - 1] - v[i]
        b = v[(i + 1) % 3] - v[i]
        cosang = float(np.dot(a, b) / max(np.linalg.norm(a) * np.linalg.norm(b), 1e-300))
        angles.append(float(np.degrees(np.arccos(np.clip(cosang, -1.0, 1.0)))))
    return (
        float(min(angles)),
        float(max(angles)),
        float(np.max(lengths) / np.min(lengths)),
        float(np.min(lengths)),
        float(np.max(lengths)),
    )


def _assemble_fine_B(fine_mesh, geom, ref, r):
    """Assemble the auxiliary divergence-moment matrix B_fine (geometry only)."""
    nq = ref["nq"]
    ni = ref["ni"]
    nfdof = (r + 1) * fine_mesh.n_faces
    ndof = nfdof + fine_mesh.n_cells * ni
    Cq = ref["Cq"]
    rows, cols, vals = [], [], []
    for K, cell in enumerate(geom["cells"]):
        a = 0
        for face in cell["faces"]:
            fid = face["fid"]
            for i in range(r + 1):
                g = fid * (r + 1) + i
                s = float(face["chi"][i] * face["eps"])
                for j in range(nq):
                    v = s * float(Cq[j, a])
                    if v != 0.0:
                        rows.append(g)
                        cols.append(K * nq + j)
                        vals.append(v)
                a += 1
        for ii in range(ni):
            g = nfdof + K * ni + ii
            for j in range(nq):
                v = float(Cq[j, a])
                if v != 0.0:
                    rows.append(g)
                    cols.append(K * nq + j)
                    vals.append(v)
            a += 1
        if a != ref["m"]:
            raise RuntimeError("local DOF count mismatch while assembling auxiliary B")
    return sp.csc_matrix((vals, (rows, cols)), shape=(ndof, fine_mesh.n_cells * nq))


class _FineTriAdapter(PFRTTriAdapter):
    """Auxiliary RT adapter with the locked triangle rule of spec section 6."""

    def __init__(self, degree):
        super().__init__(degree=degree, spec_hash="pf-rt-polygon-macro-auxiliary")

    def _rule_degree(self):
        return max(10, 2 * self.r + 6)

    def _ref_rule(self):
        return triangle_rule(self._rule_degree())


class _DiagnosticPlus4FineTriAdapter(_FineTriAdapter):
    """Diagnostic-only +4 auxiliary triangle rule (spec section 7.8).

    This class is never selected by the default scheme path.  It is reachable
    only through :func:`quadrature_sensitivity_adapter`, which is explicitly a
    diagnostic helper for the pre-registered sensitivity check.  It must not be
    used to produce or retune the scheme's reported solution.
    """

    _DIAGNOSTIC_EXTRA = 4

    def _rule_degree(self):
        return max(10, 2 * self.r + 6) + self._DIAGNOSTIC_EXTRA


class PFRTPolygonMacroAdapter(SchemeAdapter):
    """Reduced mixed RT/FVE system with one ``P_r`` pressure block per polygon."""

    def __init__(self, degree: int = 1, spec_hash: str = "pf-rt-polygon-macro-v1"):
        if degree not in (1, 2):
            raise ValueError("degree must be 1 or 2")
        self.r = int(degree)
        self._spec_hash = str(spec_hash)
        self.fine = _FineTriAdapter(self.r)
        self._aux_cache = weakref.WeakKeyDictionary()
        self._ctx_cache = weakref.WeakKeyDictionary()
        self._last_ctx = None
        self._last_mesh = None
        self._system_counter = 0
        self._system_ctx = {}

    @property
    def spec_hash(self):
        return self._spec_hash

    def auxiliary(self, mesh: MeshData):
        """Build/cache the fixed auxiliary mesh and macro pressure transfer."""
        if mesh in self._aux_cache:
            return self._aux_cache[mesh]
        fine_cells = []
        fine_to_macro = []
        pressure_geometry = []
        for cid, cell in enumerate(mesh.cells):
            vertices = mesh.vertices[list(cell)]
            local_triangles = ear_clip_polygon(vertices)
            fine_cells.extend(tuple(cell[i] for i in tri) for tri in local_triangles)
            fine_to_macro.extend([cid] * len(local_triangles))
            pressure_geometry.append((np.mean(vertices, axis=0), cell_diameter(vertices)))
        fine_mesh = build_mesh(
            f"{mesh.family}-macro-auxiliary-tri",
            mesh.level,
            mesh.seed,
            mesh.vertices.copy(),
            fine_cells,
        )
        fine_to_macro = np.asarray(fine_to_macro, dtype=int)
        fine_face_by_key = {(f.a, f.b): f.id for f in fine_mesh.faces}
        macro_face_to_fine = np.empty(mesh.n_faces, dtype=int)
        fine_to_macro_face = np.full(fine_mesh.n_faces, -1, dtype=int)
        for face in mesh.faces:
            key = (min(face.a, face.b), max(face.a, face.b))
            if key not in fine_face_by_key:
                raise ValueError(f"original face {face.id} is absent from auxiliary mesh")
            fine_fid = fine_face_by_key[key]
            macro_face_to_fine[face.id] = fine_fid
            fine_to_macro_face[fine_fid] = face.id
        if np.any(macro_face_to_fine < 0):
            raise RuntimeError("incomplete original-face map")
        for face in fine_mesh.faces:
            if len(face.cells) not in (1, 2):
                raise ValueError("nonmanifold auxiliary face")
            if len(face.cells) == 2 and face.cells[0][1] + face.cells[1][1] != 0:
                raise ValueError("inconsistent auxiliary face incidence")

        ref = self.fine._reference()
        geom = self.fine._mesh_geom(fine_mesh)
        nq = ref["nq"]
        rows, cols, values = [], [], []
        for fine_cid, cell in enumerate(geom["cells"]):
            macro_cid = int(fine_to_macro[fine_cid])
            center, scale = pressure_geometry[macro_cid]
            alpha = (cell["v0"] - center) / scale
            beta = cell["J"] / scale
            px = {(0, 0): float(alpha[0]), (1, 0): float(beta[0, 0]), (0, 1): float(beta[0, 1])}
            py = {(0, 0): float(alpha[1]), (1, 0): float(beta[1, 0]), (0, 1): float(beta[1, 1])}
            px = {key: value for key, value in px.items() if value != 0.0}
            py = {key: value for key, value in py.items() if value != 0.0}
            x_powers = [_poly_pow(px, a) for a in range(self.r + 1)]
            y_powers = [_poly_pow(py, b) for b in range(self.r + 1)]
            for j, (a, b) in enumerate(ref["Qmons"]):
                polynomial = _poly_mul(x_powers[a], y_powers[b])
                for i, multi in enumerate(ref["Qmons"]):
                    value = float(polynomial.get(multi, 0.0))
                    if value != 0.0:
                        rows.append(fine_cid * nq + i)
                        cols.append(macro_cid * nq + j)
                        values.append(value)
        T = sp.csc_matrix(
            (values, (rows, cols)),
            shape=(fine_mesh.n_cells * nq, mesh.n_cells * nq),
        )
        B_fine = _assemble_fine_B(fine_mesh, geom, ref, self.r)
        B_macro = (B_fine @ T).tocsc()

        detJs = np.array([cell["detJ"] for cell in geom["cells"]])
        macro_areas = np.array(
            [polygon_area(mesh.vertices[list(cell)]) for cell in mesh.cells]
        )
        macro_area = float(np.sum(macro_areas))
        fine_area = float(np.sum(0.5 * detJs))
        tri_shapes = [
            _triangle_quality(fine_mesh.vertices[list(cell)]) for cell in fine_mesh.cells
        ]
        min_tri_angle = min(shape[0] for shape in tri_shapes)
        max_tri_angle = max(shape[1] for shape in tri_shapes)
        max_tri_edge_ratio = max(shape[2] for shape in tri_shapes)
        min_tri_edge = min(shape[3] for shape in tri_shapes)
        max_tri_edge = max(shape[4] for shape in tri_shapes)

        boundary_map_mismatch = 0
        incidence_map_mismatch = 0
        for face in mesh.faces:
            fine_face = fine_mesh.faces[int(macro_face_to_fine[face.id])]
            if fine_face.is_boundary != face.is_boundary:
                boundary_map_mismatch += 1
            elif face.is_boundary and fine_face.boundary_tag != face.boundary_tag:
                boundary_map_mismatch += 1
            original_incidence = sorted((int(cid), int(sign)) for cid, sign in face.cells)
            auxiliary_incidence = sorted(
                (int(fine_to_macro[cid]), int(sign)) for cid, sign in fine_face.cells
            )
            if original_incidence != auxiliary_incidence:
                incidence_map_mismatch += 1

        fine_is_boundary = np.array(
            [face.is_boundary for face in fine_mesh.faces], dtype=bool
        )
        mapped_original = fine_to_macro_face >= 0
        fine_boundary_unmapped = int(np.sum(fine_is_boundary & ~mapped_original))
        fine_nonboundary_mapped = int(np.sum(~fine_is_boundary & mapped_original))
        n_original_internal_faces = int(
            sum(1 for face in mesh.faces if not face.is_boundary)
        )

        nonmanifold_faces = 0
        auxiliary_incidence_mismatch = 0
        for face in fine_mesh.faces:
            if len(face.cells) not in (1, 2):
                nonmanifold_faces += 1
            elif len(face.cells) == 2 and face.cells[0][1] + face.cells[1][1] != 0:
                auxiliary_incidence_mismatch += 1

        ownership_counts = np.bincount(fine_to_macro, minlength=mesh.n_cells)
        ownership_mismatch = 0
        for fine_cid, triangle in enumerate(fine_mesh.cells):
            owner = int(fine_to_macro[fine_cid])
            if not set(triangle).issubset(set(mesh.cells[owner])):
                ownership_mismatch += 1
        triangle_count_mismatch = int(
            sum(
                int(ownership_counts[cid]) != len(mesh.cells[cid]) - 2
                for cid in range(mesh.n_cells)
            )
        )
        macro_cells_without_auxiliary = int(np.sum(ownership_counts == 0))

        audit = {
            "macro_area": macro_area,
            "fine_area": fine_area,
            "area_mismatch": float(abs(macro_area - fine_area)),
            "macro_areas_positive": bool(np.all(macro_areas > 0.0)),
            "fine_detJ_positive": bool(np.all(detJs > 0.0)),
            "n_original_faces": int(mesh.n_faces),
            "n_original_faces_matched": int(np.sum(macro_face_to_fine >= 0)),
            "n_original_boundary_faces": int(
                sum(1 for face in mesh.faces if face.is_boundary)
            ),
            "n_fine_boundary_faces": int(np.sum(fine_is_boundary)),
            "boundary_face_map_mismatch": int(boundary_map_mismatch),
            "original_face_incidence_mismatch": int(incidence_map_mismatch),
            "fine_boundary_unmapped": int(fine_boundary_unmapped),
            "n_original_internal_faces": int(n_original_internal_faces),
            "fine_nonboundary_mapped": int(fine_nonboundary_mapped),
            "n_auxiliary_internal_faces": int(np.sum(~mapped_original)),
            "nonmanifold_auxiliary_faces": int(nonmanifold_faces),
            "auxiliary_incidence_mismatch": int(auxiliary_incidence_mismatch),
            "ownership_mismatch": int(ownership_mismatch),
            "triangle_count_mismatch": int(triangle_count_mismatch),
            "macro_cells_without_auxiliary": int(macro_cells_without_auxiliary),
            "min_auxiliary_triangles_per_macro": int(np.min(ownership_counts)),
            "max_auxiliary_triangles_per_macro": int(np.max(ownership_counts)),
        }
        audit["all_checks_pass"] = bool(
            audit["macro_areas_positive"]
            and audit["fine_detJ_positive"]
            and abs(macro_area - 1.0) <= 1e-9
            and abs(fine_area - 1.0) <= 1e-9
            and audit["area_mismatch"] <= 1e-9
            and audit["n_original_faces_matched"] == int(mesh.n_faces)
            and audit["boundary_face_map_mismatch"] == 0
            and audit["original_face_incidence_mismatch"] == 0
            and audit["fine_boundary_unmapped"] == 0
            and audit["fine_nonboundary_mapped"] == audit["n_original_internal_faces"]
            and audit["nonmanifold_auxiliary_faces"] == 0
            and audit["auxiliary_incidence_mismatch"] == 0
            and audit["ownership_mismatch"] == 0
            and audit["triangle_count_mismatch"] == 0
            and audit["macro_cells_without_auxiliary"] == 0
        )
        quality = {
            "n_auxiliary_triangles": int(fine_mesh.n_cells),
            "n_auxiliary_internal_faces": int(np.sum(~mapped_original)),
            "n_auxiliary_boundary_faces": int(np.sum(fine_is_boundary)),
            "min_detJ": float(np.min(detJs)),
            "max_detJ": float(np.max(detJs)),
            "min_triangle_area": float(0.5 * np.min(detJs)),
            "max_triangle_area": float(0.5 * np.max(detJs)),
            "min_triangle_angle_deg": float(min_tri_angle),
            "max_triangle_angle_deg": float(max_tri_angle),
            "max_triangle_edge_length_ratio": float(max_tri_edge_ratio),
            "min_triangle_edge_length": float(min_tri_edge),
            "max_triangle_edge_length": float(max_tri_edge),
        }
        aux = {
            "mesh": fine_mesh,
            "fine_to_macro": fine_to_macro,
            "macro_face_to_fine": macro_face_to_fine,
            "fine_to_macro_face": fine_to_macro_face,
            "pressure_geometry": pressure_geometry,
            "ref": ref,
            "nq": nq,
            "T": T,
            "B_fine": B_fine,
            "B": B_macro,
            "audit": audit,
            "quality": quality,
        }
        self._aux_cache[mesh] = aux
        return aux

    def assemble(self, mesh: MeshData, problem: ProblemCase, boundary: BoundaryCondition):
        if boundary is None:
            boundary = problem.boundary
        aux = self.auxiliary(mesh)
        fine_system = self.fine.assemble(aux["mesh"], problem, boundary)
        fctx = self.fine._last_ctx
        T = aux["T"]
        B = aux["B"]
        f_r = np.asarray(T.T @ fctx["f_r"]).reshape(-1)
        gvec = None if fctx["gvec"] is None else np.asarray(T.T @ fctx["gvec"]).reshape(-1)
        B_f = B[fctx["free"], :].tocsc()
        rhs1 = -fctx["G_f"] - fctx["WcN_free"]
        rhs2 = f_r - B.T @ fctx["cN"]
        if fctx["pure_neumann"]:
            gauge = sp.csc_matrix(gvec.reshape(1, -1))
            S = sp.bmat(
                [
                    [fctx["W_ff"], -B_f, None],
                    [-B_f.T, None, gauge.T],
                    [None, gauge, None],
                ],
                format="csc",
            )
            rhs = np.concatenate([rhs1, -rhs2, [0.0]])
        else:
            S = sp.bmat([[fctx["W_ff"], -B_f], [-B_f.T, None]], format="csc")
            rhs = np.concatenate([rhs1, -rhs2])
        nu = mesh.n_cells * fctx["nq"]
        ctx = {
            "aux": aux,
            "fine_ctx": fctx,
            "mesh": mesh,
            "W": fctx["W"],
            "W_ff": fctx["W_ff"],
            "B": B,
            "B_f": B_f,
            "f_r": f_r,
            "gvec": gvec,
            "S": S,
            "rhs": rhs,
            "nu": nu,
            "nq": fctx["nq"],
            "nfree": fctx["nfree"],
            "problem": problem,
            "boundary": boundary,
            "u": None,
            "c": None,
        }
        token = int(self._system_counter)
        self._system_counter += 1
        ctx["system_token"] = token
        self._system_ctx[token] = ctx
        sub = self._ctx_cache.get(mesh)
        if sub is None:
            sub = {}
            self._ctx_cache[mesh] = sub
        sub[(problem.name, boundary.name)] = ctx
        self._last_ctx = ctx
        self._last_mesh = mesh
        dof_map = dict(fine_system.dof_map)
        dof_map.update(
            {
                "kind": "pf_rt_polygon_macro",
                "degree": self.r,
                "n_cells": int(mesh.n_cells),
                "n_faces": int(mesh.n_faces),
                "n_auxiliary_cells": int(aux["mesh"].n_cells),
                "n_auxiliary_faces": int(aux["mesh"].n_faces),
                "n_pressure_dofs": int(nu),
                "auxiliary_triangle_rule_degree": int(self.fine._rule_degree()),
                "quadrature_diagnostic_path": bool(
                    isinstance(self.fine, _DiagnosticPlus4FineTriAdapter)
                ),
            }
        )
        return DiscreteSystem(
            matrix=S,
            rhs=rhs,
            dof_map=dof_map,
            spec_hash=self._spec_hash,
            constraint=fine_system.constraint,
            extra={"ctx_key": (problem.name, boundary.name), "system_token": token},
        )

    def solve(self, system: DiscreteSystem):
        token = None
        if isinstance(getattr(system, "extra", None), dict):
            token = system.extra.get("system_token")
        ctx = self._system_ctx.get(token) if token is not None else None
        if ctx is None and token is not None:
            raise RuntimeError(
                "system was not assembled by this adapter instance; cannot solve with a stale context"
            )
        if ctx is None:
            ctx = self._last_ctx
        if ctx is None:
            raise RuntimeError("assemble must be called before solve")
        sol = spla.spsolve(ctx["S"].tocsc(), ctx["rhs"])
        fctx = ctx["fine_ctx"]
        c = fctx["cN"].copy()
        c[fctx["free"]] = sol[:ctx["nfree"]]
        u = sol[ctx["nfree"]:ctx["nfree"] + ctx["nu"]]
        ctx["c"], ctx["u"], ctx["sol"] = c, u, sol
        self._last_ctx = ctx
        self._last_mesh = ctx.get("mesh")
        return u

    def _ctx_for(self, mesh, problem=None, boundary=None, dofs=None):
        sub = self._ctx_cache.get(mesh)
        if problem is None:
            # If several cases are cached on this mesh, resolve solved pressure
            # vectors by exact stored-u matching; arbitrary dofs cannot select a
            # context silently and must be rejected.
            if sub and len(sub) > 1 and dofs is not None:
                u = np.asarray(dofs, dtype=float).reshape(-1)
                matches = []
                for candidate in sub.values():
                    stored = candidate.get("u")
                    if (
                        stored is not None
                        and stored.shape == u.shape
                        and np.allclose(stored, u, rtol=0.0, atol=1e-13)
                    ):
                        matches.append(candidate)
                if len(matches) == 1:
                    return matches[0]
                if len(matches) > 1:
                    # Distinct boundary partitions can produce the same solved
                    # pressure vector (e.g. exact linear/quadratic pressure with
                    # different boundary tags).  Never guess a context by dict
                    # equality or list order: require explicit problem/boundary.
                    raise RuntimeError(
                        "multiple cached cases share this pressure vector; "
                        "pass problem and boundary"
                    )
                if self._last_ctx is not None and self._last_mesh is mesh:
                    raise RuntimeError(
                        "ambiguous assembly context for these pressure dofs; pass problem and boundary"
                    )
            if self._last_ctx is not None and self._last_mesh is mesh:
                return self._last_ctx
            if sub:
                if len(sub) == 1:
                    return next(iter(sub.values()))
                raise RuntimeError(
                    "multiple assembly contexts exist for this mesh; pass problem and boundary"
                )
            raise RuntimeError("no assembly context for mesh")
        if boundary is None:
            boundary = problem.boundary
        key = (problem.name, boundary.name)
        ctx = sub.get(key) if sub else None
        if ctx is None:
            self.assemble(mesh, problem, boundary)
            ctx = self._ctx_cache[mesh][key]
        return ctx

    def _flux_from_pressure(self, ctx, dofs):
        fctx = ctx["fine_ctx"]
        if fctx.get("W_ff_lu") is None:
            fctx["W_ff_lu"] = spla.splu(fctx["W_ff"].tocsc())
        u = np.asarray(dofs, dtype=float)
        if u.shape != (ctx["nu"],):
            raise ValueError(f"pressure DOF vector has shape {u.shape}, expected ({ctx['nu']},)")
        rhs = ctx["B_f"] @ u - fctx["G_f"] - fctx["WcN_free"]
        c = fctx["cN"].copy()
        c[fctx["free"]] = fctx["W_ff_lu"].solve(rhs)
        return c

    def _flux_for_ctx(self, ctx, dofs):
        c = self._flux_from_pressure(ctx, dofs)
        fine_fids = ctx["aux"]["macro_face_to_fine"]
        return np.array([c[int(fid) * (self.r + 1)] for fid in fine_fids])

    def oriented_face_fluxes(
        self, mesh: MeshData, dofs: np.ndarray, problem=None, boundary=None
    ):
        """Return original-face total fluxes.

        When several problems are cached on the same adapter, pass ``problem``
        and ``boundary``.  Without them, a solved pressure vector is matched to
        the stored solution of the cached case; arbitrary dofs with an ambiguous
        cache are rejected instead of silently picking a context.
        """
        ctx = self._ctx_for(mesh, problem, boundary, dofs=dofs)
        return self._flux_for_ctx(ctx, dofs)

    def _assembled_cell_sources(self, ctx):
        """Macro-cell source integrals used by the assembled scheme.

        The constant macro-pressure row of ``f_macro = T^T f_fine`` is the
        auxiliary-rule integral of ``f`` over the original polygon.  Macro
        balance residuals must use this same discrete load definition; the
        generic test-kit polygon quadrature (``min_degree=8``) is a different
        convention and is tracked separately in the probe.
        """
        nq = ctx["nq"]
        constant_index = ctx["aux"]["ref"]["Qmons"].index((0, 0))
        return np.asarray(ctx["f_r"]).reshape(-1, nq)[:, constant_index]

    def cell_residuals(self, mesh, dofs, problem, boundary):
        ctx = self._ctx_for(mesh, problem, boundary)
        flux = self._flux_for_ctx(ctx, dofs)
        source = self._assembled_cell_sources(ctx)
        out = np.zeros(mesh.n_cells)
        for cid, cell_faces in enumerate(mesh.cell_faces):
            out[cid] = sum(sign * flux[fid] for fid, sign in cell_faces) - source[cid]
        return out

    def conservation_residual(self, mesh, dofs, problem, boundary):
        ctx = self._ctx_for(mesh, problem, boundary)
        residuals = self.cell_residuals(mesh, dofs, problem, boundary)
        flux = self._flux_for_ctx(ctx, dofs)
        total = -float(np.sum(self._assembled_cell_sources(ctx)))
        for face in mesh.faces:
            if face.is_boundary:
                total += float(face.cells[0][1]) * flux[face.id]
        return float(np.max(np.abs(residuals))), float(total)

    def _macro_chi(self, ctx, macro_cid, points):
        center, scale = ctx["aux"]["pressure_geometry"][macro_cid]
        z = (np.asarray(points, dtype=float) - center) / scale
        ref = self.fine._reference()
        return np.array([[p[0] ** a * p[1] ** b for a, b in ref["Qmons"]] for p in z])

    def reconstruct(self, mesh, dofs, points):
        ctx = self._ctx_for(mesh, dofs=dofs)
        u = np.asarray(dofs, dtype=float)
        if u.shape != (ctx["nu"],):
            raise ValueError(f"pressure DOF vector has shape {u.shape}, expected ({ctx['nu']},)")
        points = np.asarray(points, dtype=float).reshape(-1, 2)
        fctx = ctx["fine_ctx"]
        fine_cids = self.fine._locate_points(ctx["aux"]["mesh"], fctx["geom"], points)
        out = np.empty(len(points))
        for i, point in enumerate(points):
            macro_cid = int(ctx["aux"]["fine_to_macro"][fine_cids[i]])
            chi = self._macro_chi(ctx, macro_cid, point[None, :])
            out[i] = float(chi @ u[macro_cid * ctx["nq"]:(macro_cid + 1) * ctx["nq"]])
        return out

    def _fine_quadrature(self, ctx, min_degree):
        fctx = ctx["fine_ctx"]
        ref_points, ref_weights = triangle_rule(min_degree)
        for fine_cid, cell in enumerate(fctx["geom"]["cells"]):
            points = cell["v0"][None, :] + ref_points @ cell["J"].T
            weights = cell["detJ"] * ref_weights
            yield fine_cid, cell, ref_points, points, weights

    def pressure_l2_error(self, mesh, dofs, problem, boundary, min_degree=None):
        ctx = self._ctx_for(mesh, problem, boundary)
        u = np.asarray(dofs, dtype=float)
        if min_degree is None:
            min_degree = 2 * self.r + 8
        pure_neumann = all(boundary.kind(side) == "N" for side in boundary.tags)
        exact_mean = 0.0
        if pure_neumann:
            area = 0.0
            for _, _, _, points, weights in self._fine_quadrature(ctx, min_degree):
                area += float(np.sum(weights))
                exact_mean += float(np.sum(weights * np.array([problem.u(p) for p in points])))
            exact_mean /= area
        total = 0.0
        for fine_cid, _, _, points, weights in self._fine_quadrature(ctx, min_degree):
            macro_cid = int(ctx["aux"]["fine_to_macro"][fine_cid])
            chi = self._macro_chi(ctx, macro_cid, points)
            uh = chi @ u[macro_cid * ctx["nq"]:(macro_cid + 1) * ctx["nq"]]
            exact = np.array([problem.u(p) for p in points])
            if pure_neumann:
                exact -= exact_mean
            total += float(np.sum(weights * (uh - exact) ** 2))
        return float(np.sqrt(total))

    def _macro_chi_grad(self, ctx, macro_cid, points):
        """Macro pressure basis and its physical gradient on original-cell coordinates."""
        center, scale = ctx["aux"]["pressure_geometry"][macro_cid]
        z = (np.asarray(points, dtype=float) - center) / scale
        ref = self.fine._reference()
        chi = np.empty((len(z), len(ref["Qmons"])))
        gx = np.zeros_like(chi)
        gy = np.zeros_like(chi)
        for j, (a, b) in enumerate(ref["Qmons"]):
            zx_pow = z[:, 0] ** a
            zy_pow = z[:, 1] ** b
            chi[:, j] = zx_pow * zy_pow
            if a >= 1:
                gx[:, j] = (a / scale) * (z[:, 0] ** (a - 1)) * zy_pow
            if b >= 1:
                gy[:, j] = (b / scale) * zx_pow * (z[:, 1] ** (b - 1))
        return chi, gx, gy

    def pressure_h1_errors(self, mesh, dofs, problem, boundary, min_degree=None):
        """Broken H1 norm and H1 seminorm of the pressure error.

        The macro pressure is discontinuous across original polygons, so the
        norm is the sum over original polygons of the L2 and gradient errors:

        ``sqrt(||p_h - p||_L2^2 + ||grad(p_h - p)||_L2^2)`` and
        ``||grad(p_h - p)||_L2``.

        For pure Neumann, the exact pressure is compared with its zero-mean shift;
        the gradient is unchanged by that constant shift.
        """
        ctx = self._ctx_for(mesh, problem, boundary)
        u = np.asarray(dofs, dtype=float)
        if min_degree is None:
            min_degree = 2 * self.r + 8
        pure_neumann = all(boundary.kind(side) == "N" for side in boundary.tags)
        exact_mean = 0.0
        if pure_neumann:
            area = 0.0
            for _, _, _, points, weights in self._fine_quadrature(ctx, min_degree):
                area += float(np.sum(weights))
                exact_mean += float(np.sum(weights * np.array([problem.u(p) for p in points])))
            exact_mean /= area
        l2_sq = 0.0
        grad_sq = 0.0
        for fine_cid, _, _, points, weights in self._fine_quadrature(ctx, min_degree):
            macro_cid = int(ctx["aux"]["fine_to_macro"][fine_cid])
            chi, gx, gy = self._macro_chi_grad(ctx, macro_cid, points)
            sl = slice(macro_cid * ctx["nq"], (macro_cid + 1) * ctx["nq"])
            uh = chi @ u[sl]
            grad_h = np.column_stack([gx @ u[sl], gy @ u[sl]])
            exact = np.array([problem.u(p) for p in points])
            if pure_neumann:
                exact -= exact_mean
            grad_exact = np.array([problem.grad_u(p) for p in points])
            l2_sq += float(np.sum(weights * (uh - exact) ** 2))
            grad_sq += float(np.sum(weights * np.sum((grad_h - grad_exact) ** 2, axis=1)))
        return float(np.sqrt(l2_sq + grad_sq)), float(np.sqrt(grad_sq))

    def _fine_flux_values(self, ctx, fine_cid, cell, ref_points, c):
        fctx = ctx["fine_ctx"]
        ref = fctx["ref"]
        bx, by = self.fine._basis_at_ref(ref, ref_points)
        local = np.zeros(ref["m"])
        pos = 0
        for face in cell["faces"]:
            for i in range(self.r + 1):
                gid = face["fid"] * (self.r + 1) + i
                local[pos] = float(face["chi"][i] * face["eps"]) * c[gid]
                pos += 1
        for i in range(ref["ni"]):
            local[pos] = c[fctx["nfdof"] + fine_cid * ref["ni"] + i]
            pos += 1
        ref_flux = np.column_stack([bx @ local, by @ local])
        return (ref_flux @ cell["J"].T) / cell["detJ"]

    def flux_l2_error(self, mesh, dofs, problem, boundary, min_degree=None):
        ctx = self._ctx_for(mesh, problem, boundary)
        c = self._flux_from_pressure(ctx, dofs)
        if min_degree is None:
            min_degree = 2 * self.r + 8
        total = 0.0
        for fine_cid, cell, ref_points, points, weights in self._fine_quadrature(ctx, min_degree):
            qh = self._fine_flux_values(ctx, fine_cid, cell, ref_points, c)
            exact = np.array([problem.flux(p) for p in points])
            total += float(np.sum(weights * np.sum((qh - exact) ** 2, axis=1)))
        return float(np.sqrt(total))

    def reduced_operator_dense(self, mesh, problem, boundary):
        ctx = self._ctx_for(mesh, problem, boundary)
        fctx = ctx["fine_ctx"]
        if fctx.get("W_ff_lu") is None:
            fctx["W_ff_lu"] = spla.splu(fctx["W_ff"].tocsc())
        Bf = ctx["B_f"].toarray()
        A = np.zeros((ctx["nu"], ctx["nu"]))
        for j in range(ctx["nu"]):
            A[:, j] = np.asarray(Bf.T @ fctx["W_ff_lu"].solve(Bf[:, j])).reshape(-1)
        return 0.5 * (A + A.T)

    def pressure_mass_matrix(self, mesh, problem, boundary):
        ctx = self._ctx_for(mesh, problem, boundary)
        fctx = ctx["fine_ctx"]
        nq = ctx["nq"]
        M = np.zeros((ctx["nu"], ctx["nu"]))
        for fine_cid, cell in enumerate(fctx["geom"]["cells"]):
            macro_cid = int(ctx["aux"]["fine_to_macro"][fine_cid])
            block = ctx["aux"]["T"][fine_cid * nq:(fine_cid + 1) * nq,
                                     macro_cid * nq:(macro_cid + 1) * nq].toarray()
            sl = slice(macro_cid * nq, (macro_cid + 1) * nq)
            M[sl, sl] += cell["detJ"] * block.T @ fctx["ref"]["Mq"] @ block
        return 0.5 * (M + M.T)

    def constant_pressure_vector(self, mesh):
        aux = self.auxiliary(mesh)
        nq = aux["nq"]
        out = np.zeros(mesh.n_cells * nq)
        constant_index = aux["ref"]["Qmons"].index((0, 0))
        out[constant_index::nq] = 1.0
        return out

    def constant_mode_incidence(self, mesh):
        """Audit original-face incidence and auxiliary cancellation in P0 rows.

        Only the fixed auxiliary geometry is needed, so this diagnostic works
        directly after :meth:`auxiliary` and does not require an assembled
        problem.  It is non-vacuous: every expected original-face incidence
        entry is checked, and any nonzero auxiliary/internal entry is flagged.
        """
        aux = self.auxiliary(mesh)
        B = aux["B"]
        nq = aux["nq"]
        r = self.r
        fine = aux["mesh"]
        face_dof_count = (r + 1) * fine.n_faces
        constant_index = aux["ref"]["Qmons"].index((0, 0))
        auxiliary_max = 0.0
        original_max = 0.0
        n_original_entries = 0
        n_auxiliary_entries = 0
        n_interior_moment_entries = 0
        n_nonzero_entries = 0
        n_missing_expected = 0
        for cid in range(mesh.n_cells):
            incidence = dict(mesh.cell_faces[cid])
            expected = {
                int(aux["macro_face_to_fine"][fid]): fid for fid in incidence
            }
            seen = set()
            column = B[:, cid * nq + constant_index].tocoo()
            for row, value in zip(column.row, column.data):
                value = float(value)
                if value == 0.0:
                    continue
                n_nonzero_entries += 1
                row = int(row)
                if row >= face_dof_count:
                    n_interior_moment_entries += 1
                    auxiliary_max = max(auxiliary_max, abs(value))
                    continue
                fine_fid = row // (r + 1)
                moment = row % (r + 1)
                if moment != 0:
                    auxiliary_max = max(auxiliary_max, abs(value))
                    continue
                macro_fid = int(aux["fine_to_macro_face"][fine_fid])
                if macro_fid < 0 or fine_fid not in expected:
                    n_auxiliary_entries += 1
                    auxiliary_max = max(auxiliary_max, abs(value))
                else:
                    n_original_entries += 1
                    seen.add(fine_fid)
                    original_max = max(original_max, abs(value - incidence[macro_fid]))
            missing = set(expected) - seen
            for fine_fid in missing:
                macro_fid = int(aux["fine_to_macro_face"][fine_fid])
                original_max = max(original_max, abs(float(incidence[macro_fid])))
                n_missing_expected += 1
        n_expected_original_entries = int(
            sum(len(mesh.cell_faces[cid]) for cid in range(mesh.n_cells))
        )
        return {
            "auxiliary_max": float(auxiliary_max),
            "original_max": float(original_max),
            "n_expected_original_entries": n_expected_original_entries,
            "n_original_entries_checked": int(n_original_entries),
            "n_auxiliary_entries_checked": int(n_auxiliary_entries),
            "n_interior_moment_entries_checked": int(n_interior_moment_entries),
            "n_nonzero_entries": int(n_nonzero_entries),
            "n_missing_expected": int(n_missing_expected),
            "nonvacuous": bool(
                n_expected_original_entries > 0
                and n_original_entries == n_expected_original_entries
                and n_missing_expected == 0
                and n_auxiliary_entries == 0
                and n_interior_moment_entries == 0
            ),
        }


def quadrature_sensitivity_adapter(degree: int) -> PFRTPolygonMacroAdapter:
    """Diagnostic-only adapter with the +4 auxiliary triangle rule (spec §7.8).

    The default scheme constructor exposes no quadrature parameter.  This
    explicitly labelled helper is the only path to the pre-registered
    sensitivity comparison and must never be used to produce or retune the
    scheme's default results.
    """
    adapter = PFRTPolygonMacroAdapter(degree=degree)
    adapter.fine = _DiagnosticPlus4FineTriAdapter(adapter.r)
    return adapter
