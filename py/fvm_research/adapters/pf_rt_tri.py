"""Parameter-free mixed RT/FVE adapter on affine triangular meshes.

Scheme (candidate ``pf-rt-tri``):

- unknowns on each cell: RT_r(T) flux basis coefficients (face moments shared,
  local interior moments) and pressure coefficients in Q_T = P_r(T);
- complementary energy ``E(q) = 1/2 sum_T int_T q . Lambda^{-1} q``;
- hard constraints ``(div q, chi)_T = (f, chi)_T`` for all chi in P_r(T);
- KKT system ``W c - B u = -G_D - W c_N`` and ``B^T c = f_r``;
- Dirichlet data: weakly imposed via ``G_D`` on Gamma_D;
  Neumann data: essential boundary face flux moments on Gamma_N;
- pure Neumann: gauge ``int_Omega u_h = 0`` via one Lagrange multiplier;
- no tuning / penalty / stabilization parameters.

The reference RT_r basis construction is imported from the repository's
``probe/energy/divmatch-rt/probe.py`` (exact rational reference element).
"""

from __future__ import annotations

import importlib.util
import weakref
from pathlib import Path

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from scipy.spatial import cKDTree

from ..meshes import MeshData
from ..problems import BoundaryCondition, ProblemCase
from ..quadrature import edge_rule, triangle_rule
from ..schemes import DiscreteSystem, SchemeAdapter
from ..testkit import cell_source_integrals


def _load_divmatch_probe():
    root = Path(__file__).resolve().parents[3]
    path = root / "probe" / "energy" / "divmatch-rt" / "probe.py"
    spec = importlib.util.spec_from_file_location("_divmatch_probe_ref", path)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load RT reference module from {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_DM = _load_divmatch_probe()


class PFRTTriAdapter(SchemeAdapter):
    """Mixed RT_r / P_r complementary-energy adapter on affine triangles."""

    def __init__(self, degree: int = 1, spec_hash: str = "pf-rt-tri-v1"):
        if degree not in (1, 2):
            raise ValueError("degree must be 1 or 2")
        self.r = int(degree)
        self._spec_hash = str(spec_hash)
        self._ref = None
        # MeshData is hashable by identity (dataclass eq=False).  Weak-key caches
        # avoid Python id() reuse corrupting results across refinement levels.
        self._geom_cache = weakref.WeakKeyDictionary()
        self._ctx_cache = weakref.WeakKeyDictionary()
        self._last_ctx = None
        self._last_mesh = None

    @property
    def spec_hash(self) -> str:
        return self._spec_hash

    # ------------------------------------------------------------------
    # reference / mesh geometry
    # ------------------------------------------------------------------
    def _reference(self):
        if self._ref is None:
            self._ref = _DM.build_reference("tri", self.r)
        return self._ref

    def _mesh_geom(self, mesh: MeshData):
        if mesh in self._geom_cache:
            return self._geom_cache[mesh]
        ref = self._reference()
        v = mesh.vertices
        C = mesh.n_cells
        F = mesh.n_faces
        cell_key = {}
        for f in mesh.faces:
            cell_key[(f.a, f.b)] = f.id
        cells = []
        for cid, cell in enumerate(mesh.cells):
            if len(cell) != 3:
                raise ValueError("pf-rt-tri requires triangular cells")
            vi = list(cell)
            V = v[vi]
            v0 = V[0]
            J = np.column_stack([V[1] - V[0], V[2] - V[0]])
            detJ = float(J[0, 0] * J[1, 1] - J[0, 1] * J[1, 0])
            if detJ <= 0.0:
                raise ValueError(f"cell {cid} is not positively oriented")
            Jinv = np.linalg.inv(J)
            centroid = V.mean(axis=0)
            lfaces = []
            for lf in range(3):
                u, w = vi[lf], vi[(lf + 1) % 3]
                fid = cell_key[(min(u, w), max(u, w))]
                f = mesh.faces[fid]
                # local traversal direction relative to canonical a<b
                sign = 1 if u < w else -1
                # verify against the mesh's own incidence record
                mesh_entry = [e for e in f.cells if e[0] == cid]
                if len(mesh_entry) != 1 or int(mesh_entry[0][1]) != sign:
                    raise ValueError(f"face incidence mismatch on cell {cid} face {fid}")
                chi = np.ones(self.r + 1) if sign == 1 else np.array(
                    [(-1.0) ** i for i in range(self.r + 1)]
                )
                lfaces.append(
                    {
                        "fid": fid,
                        "sign": sign,
                        "eps": float(sign),
                        "chi": chi,
                        "lf": lf,
                    }
                )
            cells.append(
                {
                    "vi": vi,
                    "V": V,
                    "v0": v0,
                    "J": J,
                    "detJ": detJ,
                    "Jinv": Jinv,
                    "centroid": centroid,
                    "faces": lfaces,
                }
            )
        faces = []
        for f in mesh.faces:
            A = v[f.a]
            B = v[f.b]
            d = B - A
            length = float(np.linalg.norm(d))
            faces.append(
                {
                    "id": f.id,
                    "A": A,
                    "B": B,
                    "normal": np.asarray(f.normal, dtype=float),
                    "length": length,
                    "midpoint": np.asarray(f.midpoint, dtype=float),
                    "boundary": f.is_boundary,
                    "tag": f.boundary_tag,
                    "cells": tuple(f.cells),
                }
            )
        geom = {"cells": cells, "faces": faces, "C": C, "F": F, "n_vertices": len(v)}
        self._geom_cache[mesh] = geom
        return geom

    def _ref_rule(self):
        # high enough for constant/variable tensor and smooth manufactured loads
        return triangle_rule(max(10, 2 * self.r + 6))

    def _basis_at_ref(self, ref, pts):
        """Evaluate reference RT basis vector components at points.

        Returns ``(bx, by)`` each with shape ``(n_pts, m)``.
        """
        pts = np.asarray(pts, dtype=float)
        mon = ref["mon_list"]
        Cf = ref["Cf"]
        vals = np.empty((len(pts), len(mon)))
        for idx, (a, b, comp) in enumerate(mon):
            vals[:, idx] = pts[:, 0] ** a * pts[:, 1] ** b
        rows0 = [i for i, (_, _, comp) in enumerate(mon) if comp == 0]
        rows1 = [i for i, (_, _, comp) in enumerate(mon) if comp == 1]
        bx = vals[:, rows0] @ Cf[rows0, :]
        by = vals[:, rows1] @ Cf[rows1, :]
        return bx, by

    def _local_W(self, cell, problem):
        ref = self._reference()
        J = cell["J"]
        detJ = cell["detJ"]
        # constant tensor fast exact path
        pts_check = [cell["V"][i] for i in range(3)] + [cell["centroid"]]
        Ls = [problem.tensor(p) for p in pts_check]
        is_const = all(np.allclose(L, Ls[0], rtol=1e-13, atol=1e-14) for L in Ls)
        if is_const:
            Lam_inv = np.linalg.inv(Ls[0])
            W, _ = _DM.local_W(ref, J, Lam_inv)
            return np.asarray(W, dtype=float)
        pts, wts = self._ref_rule()
        bx, by = self._basis_at_ref(ref, pts)
        W = np.zeros((ref["m"], ref["m"]))
        for q in range(len(pts)):
            xq = cell["v0"] + J @ pts[q]
            Lam_inv = np.linalg.inv(problem.tensor(xq))
            M = J.T @ Lam_inv @ J
            Vqa = np.column_stack([bx[q], by[q]])  # rows = basis vector components
            W += (wts[q] / detJ) * (Vqa @ M @ Vqa.T)
        return W

    def _chi_values(self, ref, pts):
        pts = np.asarray(pts, dtype=float)
        out = np.empty((len(pts), ref["nq"]))
        for j, (a, b) in enumerate(ref["Qmons"]):
            out[:, j] = pts[:, 0] ** a * pts[:, 1] ** b
        return out

    # ------------------------------------------------------------------
    # assembly
    # ------------------------------------------------------------------
    def assemble(
        self, mesh: MeshData, problem: ProblemCase, boundary: BoundaryCondition
    ) -> DiscreteSystem:
        if boundary is None:
            boundary = problem.boundary
        ref = self._reference()
        geom = self._mesh_geom(mesh)
        r = self.r
        nq = ref["nq"]
        ni = ref["ni"]
        C, F = geom["C"], geom["F"]
        nfdof = (r + 1) * F
        ndof = nfdof + C * ni
        nu = C * nq
        pts_ref, w_ref = self._ref_rule()
        chi_ref = self._chi_values(ref, pts_ref)

        rows, cols, vals = [], [], []
        brows, bcols, bvals = [], [], []
        f_r = np.zeros(nu)
        G_full = np.zeros(ndof)
        cN = np.zeros(ndof)
        fixed_mask = np.zeros(ndof, dtype=bool)

        for K, cell in enumerate(geom["cells"]):
            Wloc = self._local_W(cell, problem)
            # local -> global mapping
            loc = []
            for lf in cell["faces"]:
                fid = lf["fid"]
                for i in range(r + 1):
                    g = fid * (r + 1) + i
                    s = float(lf["chi"][i] * lf["eps"])
                    loc.append((g, s))
            for ii in range(ni):
                loc.append((nfdof + K * ni + ii, 1.0))
            if len(loc) != ref["m"]:
                raise RuntimeError("local DOF count mismatch")
            for a in range(ref["m"]):
                ga, sa = loc[a]
                for b in range(ref["m"]):
                    gb, sb = loc[b]
                    v = sa * sb * Wloc[a, b]
                    if v != 0.0:
                        rows.append(ga); cols.append(gb); vals.append(v)
                for j in range(nq):
                    v2 = sa * ref["Cq"][j, a]
                    if v2 != 0.0:
                        brows.append(ga)
                        bcols.append(K * nq + j)
                        bvals.append(v2)
            # load moments (f, chi_j)_K
            Xq = cell["v0"][None, :] + pts_ref @ cell["J"].T
            fvals = np.array([problem.source(x) for x in Xq])
            f_r[K * nq:(K + 1) * nq] = cell["detJ"] * (
                chi_ref.T @ (w_ref * fvals)
            )

        # boundary data
        npts_edge = max(12, 2 * r + 4)
        t_edge, w_edge = edge_rule(npts_edge)
        for face in geom["faces"]:
            if not face["boundary"]:
                continue
            side = face["tag"]
            kind = boundary.kind(side)
            fid = face["id"]
            # unique boundary cell sign: outward normal = eps * canonical normal
            eps = float(face["cells"][0][1])
            A, B = face["A"], face["B"]
            X = A[None, :] + t_edge[:, None] * (B - A)[None, :]
            for i in range(r + 1):
                Li = np.polynomial.legendre.legval(2.0 * t_edge - 1.0, np.eye(r + 1)[i])
                gidx = fid * (r + 1) + i
                if kind == "D":
                    gvals = np.array([problem.gD(x) for x in X])
                    val = (2 * i + 1) * float(np.sum(w_edge * gvals * Li))
                    G_full[gidx] += eps * val
                else:
                    n_out = eps * face["normal"]
                    gvals = np.array([problem.gN(x, n_out) for x in X])
                    val = face["length"] * float(np.sum(w_edge * gvals * Li))
                    cN[gidx] = eps * val
                    fixed_mask[gidx] = True

        W = sp.csc_matrix((vals, (rows, cols)), shape=(ndof, ndof))
        B = sp.csc_matrix((bvals, (brows, bcols)), shape=(ndof, nu))
        W = 0.5 * (W + W.T)
        free = np.flatnonzero(~fixed_mask)
        W_ff = W[free][:, free].tocsc()
        B_f = B[free, :].tocsc()
        WcN = W @ cN
        G_f = G_full[free]
        rhs1 = -G_f - WcN[free]
        rhs2 = f_r - B.T @ cN

        is_pure_neumann = not any(boundary.kind(s) == "D" for s in boundary.tags)
        nfree = len(free)
        if is_pure_neumann:
            # gauge int_Omega u_h = 0
            gvec = np.zeros(nu)
            for K, cell in enumerate(geom["cells"]):
                for j, (a, b) in enumerate(ref["Qmons"]):
                    gvec[K * nq + j] = cell["detJ"] * float(
                        _DM._cell_monomial_integral("tri", a, b)
                    )
            # symmetric saddle: [W_ff, -B_f, 0; -B_f^T, 0, g; 0, g^T, 0]
            S = sp.bmat(
                [
                    [W_ff, -B_f, None],
                    [-B_f.T, None, sp.csc_matrix(gvec.reshape(-1, 1))],
                    [None, sp.csc_matrix(gvec.reshape(1, -1)), None],
                ],
                format="csc",
            )
            rhs = np.concatenate([rhs1, -rhs2, [0.0]])
        else:
            gvec = None
            S = sp.bmat(
                [[W_ff, -B_f], [-B_f.T, None]],
                format="csc",
            )
            rhs = np.concatenate([rhs1, -rhs2])

        ctx = {
            "geom": geom,
            "ref": ref,
            "W": W,
            "B": B,
            "free": free,
            "fixed_mask": fixed_mask,
            "cN": cN,
            "W_ff": W_ff,
            "B_f": B_f,
            "WcN_free": WcN[free],
            "G_f": G_f,
            "f_r": f_r,
            "rhs": rhs,
            "S": S,
            "nu": nu,
            "nq": nq,
            "nfdof": nfdof,
            "ndof": ndof,
            "nfree": nfree,
            "pure_neumann": is_pure_neumann,
            "gvec": gvec,
            "problem": problem,
            "boundary": boundary,
            "W_ff_lu": None,
            "u": None,
            "c": None,
        }
        sub = self._ctx_cache.get(mesh)
        if sub is None:
            sub = {}
            self._ctx_cache[mesh] = sub
        sub[(problem.name, boundary.name)] = ctx
        self._last_ctx = ctx
        self._last_mesh = mesh
        constraint = "neumann_gauge" if is_pure_neumann else (
            "mixed" if any(boundary.kind(s) == "N" for s in boundary.tags) else "dirichlet"
        )
        dof_map = {
            "kind": "pf_rt_tri",
            "degree": r,
            "n_cells": C,
            "n_faces": F,
            "n_flux_dofs": ndof,
            "n_free_flux": nfree,
            "n_pressure_dofs": nu,
            "nq": nq,
            "constraint": constraint,
        }
        return DiscreteSystem(
            matrix=S,
            rhs=rhs,
            dof_map=dof_map,
            spec_hash=self._spec_hash,
            constraint=constraint,
            extra={"ctx_key": (problem.name, boundary.name)},
        )

    def solve(self, system: DiscreteSystem) -> np.ndarray:
        ctx = self._last_ctx
        if ctx is None:
            raise RuntimeError("assemble must be called before solve")
        sol = spla.spsolve(ctx["S"].tocsc(), ctx["rhs"])
        nfree, nu = ctx["nfree"], ctx["nu"]
        c_free = sol[:nfree]
        u = sol[nfree:nfree + nu]
        c = ctx["cN"].copy()
        c[ctx["free"]] = c_free
        ctx["u"] = u
        ctx["c"] = c
        ctx["sol"] = sol
        self._last_ctx = ctx
        return u

    def _ctx_for(self, mesh: MeshData, problem: ProblemCase | None, boundary):
        if problem is None:
            ctx = self._last_ctx
            if ctx is None or self._last_mesh is not mesh:
                sub = self._ctx_cache.get(mesh)
                if sub:
                    ctx = next(iter(sub.values()))
                else:
                    ctx = None
            if ctx is None:
                raise RuntimeError("no assembly context for mesh")
            return ctx
        sub = self._ctx_cache.get(mesh)
        key = (problem.name, boundary.name)
        ctx = sub.get(key) if sub else None
        if ctx is None:
            self.assemble(mesh, problem, boundary)
            ctx = self._ctx_cache[mesh][key]
        return ctx

    def _flux_from_pressure(self, ctx, u):
        if ctx.get("W_ff_lu") is None:
            ctx["W_ff_lu"] = spla.splu(ctx["W_ff"].tocsc())
        u = np.asarray(u, dtype=float)
        if u.shape != (ctx["nu"],):
            raise ValueError(f"pressure DOF vector has shape {u.shape}, expected ({ctx['nu']},)")
        rhs = ctx["B_f"] @ u - ctx["G_f"] - ctx["WcN_free"]
        c_free = ctx["W_ff_lu"].solve(rhs)
        c = ctx["cN"].copy()
        c[ctx["free"]] = c_free
        return c

    def oriented_face_fluxes(self, mesh: MeshData, dofs: np.ndarray) -> np.ndarray:
        ctx = self._ctx_for(mesh, None, None)
        c = self._flux_from_pressure(ctx, dofs)
        F = ctx["geom"]["F"]
        out = np.zeros(F)
        for fi in range(F):
            out[fi] = c[fi * (self.r + 1)]
        return out

    def cell_residuals(
        self,
        mesh: MeshData,
        dofs: np.ndarray,
        problem: ProblemCase,
        boundary: BoundaryCondition,
    ) -> np.ndarray:
        ctx = self._ctx_for(mesh, problem, boundary)
        flux = self._flux_from_pressure(ctx, dofs)
        face_total = np.array([flux[fi * (self.r + 1)] for fi in range(mesh.n_faces)])
        # match the harness default quadrature order so the balance identity test
        # compares the same cell loads on both sides
        src = cell_source_integrals(mesh, problem, min_degree=8)
        out = np.zeros(mesh.n_cells)
        for cid, cf in enumerate(mesh.cell_faces):
            out[cid] = sum(sign * face_total[fid] for fid, sign in cf) - src[cid]
        return out

    # ------------------------------------------------------------------
    # reconstruction
    # ------------------------------------------------------------------
    def _pressure_eval_cell(self, ctx, cid, points):
        cell = ctx["geom"]["cells"][cid]
        ref = ctx["ref"]
        pts = np.asarray(points, dtype=float).reshape(-1, 2)
        xi = (pts - cell["v0"][None, :]) @ cell["Jinv"].T
        chi = self._chi_values(ref, xi)
        nq = ctx["nq"]
        u = ctx["u"]
        if u is None:
            # reconstruct from last solved dofs stored via reconstruct call wrapper
            raise RuntimeError("no pressure vector stored")
        coef = u[cid * nq:(cid + 1) * nq]
        return chi @ coef

    def _locate_points(self, mesh, geom, points):
        points = np.asarray(points, dtype=float).reshape(-1, 2)
        C = geom["C"]
        if C == 1:
            return np.zeros(len(points), dtype=int)
        centroids = np.array([c["centroid"] for c in geom["cells"]])
        tree = geom.get("tree")
        if tree is None:
            tree = cKDTree(centroids)
            geom["tree"] = tree
        k = min(12, C)
        _, idxs = tree.query(points, k=k)
        if k == 1:
            idxs = idxs.reshape(-1, 1)
        out = np.empty(len(points), dtype=int)
        tol = 1e-10
        for pi, p in enumerate(points):
            found = -1
            for cid in np.atleast_1d(idxs[pi]):
                cell = geom["cells"][int(cid)]
                xi = cell["Jinv"] @ (p - cell["v0"])
                if xi[0] >= -tol and xi[1] >= -tol and xi[0] + xi[1] <= 1.0 + tol:
                    found = int(cid)
                    break
            if found < 0:
                for cid, cell in enumerate(geom["cells"]):
                    xi = cell["Jinv"] @ (p - cell["v0"])
                    if xi[0] >= -tol and xi[1] >= -tol and xi[0] + xi[1] <= 1.0 + tol:
                        found = cid
                        break
            if found < 0:
                raise ValueError(f"point {p} not inside any cell")
            out[pi] = found
        return out

    def reconstruct(
        self, mesh: MeshData, dofs: np.ndarray, points: np.ndarray
    ) -> np.ndarray:
        ctx = self._ctx_for(mesh, None, None)
        geom = ctx["geom"]
        ref = ctx["ref"]
        nq = ctx["nq"]
        u = np.asarray(dofs, dtype=float)
        if u.shape != (ctx["nu"],):
            raise ValueError(f"pressure DOF vector has shape {u.shape}, expected ({ctx['nu']},)")
        pts = np.asarray(points, dtype=float).reshape(-1, 2)
        cids = self._locate_points(mesh, geom, pts)
        vals = np.empty(len(pts))
        for pi, p in enumerate(pts):
            cid = int(cids[pi])
            cell = geom["cells"][cid]
            xi = cell["Jinv"] @ (p - cell["v0"])
            chiv = np.array([
                xi[0] ** a * xi[1] ** b for (a, b) in ref["Qmons"]
            ])
            vals[pi] = float(chiv @ u[cid * nq:(cid + 1) * nq])
        return vals

    # ------------------------------------------------------------------
    # diagnostic helpers for probes
    # ------------------------------------------------------------------
    def pressure_l2_error(self, mesh, dofs, problem, boundary, min_degree=None):
        ctx = self._ctx_for(mesh, problem, boundary)
        ref = ctx["ref"]
        geom = ctx["geom"]
        nq = ctx["nq"]
        u = np.asarray(dofs, dtype=float)
        if min_degree is None:
            min_degree = 2 * self.r + 8
        from ..quadrature import polygon_quadrature
        pure_neumann = all(boundary.kind(s) == "N" for s in boundary.tags)
        exact_mean = 0.0
        if pure_neumann:
            # gauge fixes int_Omega u_h = 0; compare against the zero-mean exact solution
            area = 0.0
            for cell in geom["cells"]:
                pts_m, wts_m = polygon_quadrature(cell["V"], 2 * self.r + 8)
                area += float(np.sum(wts_m))
                exact_mean += float(np.sum(wts_m * np.array([problem.u(p) for p in pts_m])))
            exact_mean /= area
        total = 0.0
        for cid, cell in enumerate(geom["cells"]):
            pts, wts = polygon_quadrature(cell["V"], min_degree)
            xi = (pts - cell["v0"][None, :]) @ cell["Jinv"].T
            chi = self._chi_values(ref, xi)
            uh = chi @ u[cid * nq:(cid + 1) * nq]
            uex = np.array([problem.u(p) for p in pts]) - (exact_mean if pure_neumann else 0.0)
            total += float(np.sum(wts * (uh - uex) ** 2))
        return float(np.sqrt(total))

    def flux_l2_error(self, mesh, dofs, problem, boundary, min_degree=None):
        ctx = self._ctx_for(mesh, problem, boundary)
        ref = ctx["ref"]
        geom = ctx["geom"]
        nq = ctx["nq"]
        c = self._flux_from_pressure(ctx, dofs)
        if min_degree is None:
            min_degree = 2 * self.r + 8
        from ..quadrature import polygon_quadrature
        nx = len(ref["Qmons"])  # pressure basis size
        # monomial evaluation matrix for Qmon -> reuse basis eval
        total = 0.0
        r = self.r
        ni = ref["ni"]
        nfdof = ctx["nfdof"]
        for cid, cell in enumerate(geom["cells"]):
            pts, wts = polygon_quadrature(cell["V"], min_degree)
            xi = (pts - cell["v0"][None, :]) @ cell["Jinv"].T
            bx, by = self._basis_at_ref(ref, xi)
            # local coefficients
            d = np.zeros(ref["m"])
            # face entries
            pos = 0
            for lf in cell["faces"]:
                fid = lf["fid"]
                for i in range(r + 1):
                    g = fid * (r + 1) + i
                    s = float(lf["chi"][i] * lf["eps"])
                    d[pos] = s * c[g]
                    pos += 1
            for ii in range(ni):
                d[pos] = c[nfdof + cid * ni + ii]
                pos += 1
            qh = np.empty((len(pts), 2))
            for q in range(len(pts)):
                vhat = np.array([
                    float(np.dot(d, bx[q])),
                    float(np.dot(d, by[q])),
                ])
                qh[q] = (cell["J"] @ vhat) / cell["detJ"]
            qex = np.array([problem.flux(p) for p in pts])
            total += float(np.sum(wts * np.sum((qh - qex) ** 2, axis=1)))
        return float(np.sqrt(total))

    def conservation_residual(self, mesh, dofs, problem, boundary):
        r = self.cell_residuals(mesh, dofs, problem, boundary)
        ctx = self._ctx_for(mesh, problem, boundary)
        flux = self._flux_from_pressure(ctx, dofs)
        total_flux = 0.0
        for fi, face in enumerate(ctx["geom"]["faces"]):
            if face["boundary"]:
                sign = face["cells"][0][1]
                total_flux += float(sign) * flux[fi * (self.r + 1)]
        from ..testkit import total_source_integral
        src = total_source_integral(mesh, problem, min_degree=2 * self.r + 6)
        return float(np.max(np.abs(r))), float(total_flux - src)

    def reduced_operator_dense(self, mesh, problem, boundary):
        """Explicit pressure Schur complement for small patches: A = B_f^T W_ff^{-1} B_f."""
        ctx = self._ctx_for(mesh, problem, boundary)
        if ctx.get("W_ff_lu") is None:
            ctx["W_ff_lu"] = spla.splu(ctx["W_ff"].tocsc())
        nu = ctx["nu"]
        A = np.zeros((nu, nu))
        Bf = ctx["B_f"].toarray()
        for j in range(nu):
            rhs = Bf[:, j]
            x = ctx["W_ff_lu"].solve(rhs)
            A[:, j] = np.asarray(ctx["B_f"].T @ x).reshape(-1)
        return 0.5 * (A + A.T)

    def pressure_mass_matrix(self, mesh, problem, boundary):
        ctx = self._ctx_for(mesh, problem, boundary)
        ref = ctx["ref"]
        geom = ctx["geom"]
        nq = ctx["nq"]
        M = np.zeros((ctx["nu"], ctx["nu"]))
        # reference Q mass matrix
        Mq = np.zeros((nq, nq))
        for j, (a, b) in enumerate(ref["Qmons"]):
            for k, (c, d) in enumerate(ref["Qmons"]):
                Mq[j, k] = float(_DM._cell_monomial_integral("tri", a + c, b + d))
        for K, cell in enumerate(geom["cells"]):
            blk = cell["detJ"] * Mq
            M[K * nq:(K + 1) * nq, K * nq:(K + 1) * nq] = blk
        return M
