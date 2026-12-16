"""Parameter-free mixed RT/FVE adapter on true (non-affine) quadrilateral meshes.

Extension candidate ``pf-rt-quad`` (scope: degree r = 1, 2):

- reference square [0,1]^2, tensor-product RT_r(Q) = Q_{r+1,r} x Q_{r,r+1},
  pressure Q_K = Q_r(Q) = div RT_r(Q) (tensor product Q_{r,r});
- physical cell = bilinear map F_K of the reference square (straight-sided
  convex quadrilateral), flux pulled back/forward with the contravariant
  Piola transform q(x) = J(xi) q_hat(xi) / det J(xi);
- complementary energy E(q) = 1/2 sum_K int_K q . Lambda^{-1} q dx, with the
  canonical local inverse-diffusion matrix
  (W_K)_{ij} = int_K (Lambda^{-1} phi_j) . phi_i dx;
- hard constraints (div q, chi)_K = (f, chi)_K for all chi in Q_K;
- KKT system W c - B u = -G_D - W c_N, B^T c = f_r;
- boundary treatment identical to ``pf-rt-tri`` (weak Dirichlet, essential
  Neumann face moments, pure-Neumann zero-mean gauge);
- no penalty, stabilization, weight or empirical parameter.

On a non-affine quadrilateral the bilinear map has det J(xi) depending linearly
on xi and the Piola-mapped basis is rational in physical coordinates.  Volume
integrals are therefore evaluated with a fixed tensor Gauss-Legendre rule of
order 2*r + 8 per direction; this order is a fixed function of r (no
problem-dependent choice) and is checked for quadrature convergence in the
probe.  The reference RT/Q bases are taken from the repository's exact rational
construction in ``probe/energy/divmatch-rt/probe.py``.
"""

from __future__ import annotations

import importlib.util
import weakref
from functools import lru_cache
from pathlib import Path

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from scipy.spatial import cKDTree

from ..meshes import MeshData
from ..problems import BoundaryCondition, ProblemCase
from ..quadrature import edge_rule
from ..schemes import DiscreteSystem, SchemeAdapter
from ..testkit import cell_source_integrals, total_source_integral


def _load_divmatch_probe():
    root = Path(__file__).resolve().parents[3]
    path = root / "probe" / "energy" / "divmatch-rt" / "probe.py"
    spec = importlib.util.spec_from_file_location("_divmatch_probe_ref_quad", path)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load RT reference module from {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_DM = _load_divmatch_probe()


@lru_cache(maxsize=32)
def _tensor_rule(n: int):
    """Tensor Gauss-Legendre rule on [0,1]^2 (weights sum to 1)."""
    n = int(n)
    if n < 1:
        raise ValueError("n must be >= 1")
    x, w = np.polynomial.legendre.leggauss(n)
    t = 0.5 * (x + 1.0)
    wt = 0.5 * w
    pts = np.array([[a, b] for a in t for b in t], dtype=float)
    wts = np.array([wa * wb for wa in wt for wb in wt], dtype=float)
    return pts, wts


class PFRTQuadAdapter(SchemeAdapter):
    """Mixed RT_r / Q_r complementary-energy adapter on quadrilateral meshes."""

    #: fixed tensor Gauss order per direction: n = 2*r + 8
    QUAD_ORDER_OFFSET = 8

    def __init__(self, degree: int = 1, spec_hash: str = "pf-rt-quad-v1"):
        if degree not in (1, 2):
            raise ValueError("degree must be 1 or 2")
        self.r = int(degree)
        self._spec_hash = str(spec_hash)
        self._ref = None
        self._quad_points = 2 * self.r + self.QUAD_ORDER_OFFSET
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
            self._ref = _DM.build_reference("quad", self.r)
        return self._ref

    def _ref_rule(self, n_points: int | None = None):
        if n_points is None:
            n_points = self._quad_points
        return _tensor_rule(int(n_points))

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
        r = self.r
        cells = []
        for cid, cell in enumerate(mesh.cells):
            if len(cell) != 4:
                raise ValueError(
                    f"pf-rt-quad requires quadrilateral cells; cell {cid} has {len(cell)} vertices"
                )
            vi = list(cell)
            V = np.asarray(v[vi], dtype=float)
            V0, V1, V2, V3 = V
            a = V1 - V0
            b = V3 - V0
            c = V0 - V1 + V2 - V3
            # det J at the four reference corners (affine in xi,eta); must be > 0
            det_corners = []
            for xi in (0.0, 1.0):
                for eta in (0.0, 1.0):
                    J11 = a[0] + eta * c[0]
                    J21 = a[1] + eta * c[1]
                    J12 = b[0] + xi * c[0]
                    J22 = b[1] + xi * c[1]
                    det_corners.append(J11 * J22 - J12 * J21)
            if min(det_corners) <= 0.0:
                raise ValueError(
                    f"cell {cid} is not a positively oriented convex quadrilateral "
                    f"(min det J = {min(det_corners):.3e})"
                )
            # local faces in CCW order: reference edges (0,1),(1,2),(2,3),(3,0)
            lfaces = []
            for lf in range(4):
                u, w = vi[lf], vi[(lf + 1) % 4]
                fid = cell_key[(min(u, w), max(u, w))]
                f = mesh.faces[fid]
                sign = 1 if u < w else -1
                mesh_entry = [e for e in f.cells if e[0] == cid]
                if len(mesh_entry) != 1 or int(mesh_entry[0][1]) != sign:
                    raise ValueError(f"face incidence mismatch on cell {cid} face {fid}")
                chi = np.ones(r + 1) if sign == 1 else np.array(
                    [(-1.0) ** i for i in range(r + 1)]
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
            centroid = 0.25 * (V0 + V1 + V2 + V3)
            is_affine = bool(np.max(np.abs(c)) <= 1e-14)
            cells.append(
                {
                    "vi": vi,
                    "V": V,
                    "V0": V0,
                    "a": a,
                    "b": b,
                    "c": c,
                    "is_affine": is_affine,
                    "centroid": centroid,
                    "det_corners": np.asarray(det_corners),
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

    def _geom_at(self, cell, pts):
        """Bilinear map F, Jacobian entries and det J at reference points."""
        pts = np.asarray(pts, dtype=float)
        xi = pts[:, 0]
        eta = pts[:, 1]
        a, b, c = cell["a"], cell["b"], cell["c"]
        F = (
            cell["V0"][None, :]
            + xi[:, None] * a[None, :]
            + eta[:, None] * b[None, :]
            + (xi * eta)[:, None] * c[None, :]
        )
        J11 = a[0] + eta * c[0]
        J21 = a[1] + eta * c[1]
        J12 = b[0] + xi * c[0]
        J22 = b[1] + xi * c[1]
        det = J11 * J22 - J12 * J21
        return F, (J11, J12, J21, J22), det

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

    def _chi_values(self, ref, pts):
        pts = np.asarray(pts, dtype=float)
        out = np.empty((len(pts), ref["nq"]))
        for j, (a, b) in enumerate(ref["Qmons"]):
            out[:, j] = pts[:, 0] ** a * pts[:, 1] ** b
        return out

    def _local_W(self, cell, problem, pts, w, bx, by, jacs, det):
        """Canonical inverse-diffusion mass matrix on the physical quad.

        W_ij = int_K (Lambda^{-1} phi_j) . phi_i dx
             = int_ref (1/det) (J psi_j)^T Lambda^{-1} (J psi_i) dxi.
        """
        J11, J12, J21, J22 = jacs
        # Q[a] = J psi_a : rows = local basis index, cols = x,y components
        Qx = J11[:, None] * bx + J12[:, None] * by
        Qy = J21[:, None] * bx + J22[:, None] * by
        # constant tensor fast path (exact same integral, avoids per-point calls)
        F = (
            cell["V0"][None, :]
            + pts[:, 0:1] * cell["a"][None, :]
            + pts[:, 1:2] * cell["b"][None, :]
            + (pts[:, 0] * pts[:, 1])[:, None] * cell["c"][None, :]
        )
        probes = [F[0], F[-1], F[len(F) // 2]]
        Ls = [problem.tensor(p) for p in probes]
        is_const = all(np.allclose(L, Ls[0], rtol=1e-12, atol=1e-14) for L in Ls)
        if is_const:
            Lam_inv = np.linalg.inv(Ls[0])
            cw = w / det
            # sum_q cw_q * Q_a^T Lam_inv Q_b
            W = np.einsum("qa,qb,q->ab", Qx, Qx, cw * Lam_inv[0, 0])
            W += np.einsum("qa,qb,q->ab", Qx, Qy, cw * Lam_inv[0, 1])
            W += np.einsum("qa,qb,q->ab", Qy, Qx, cw * Lam_inv[1, 0])
            W += np.einsum("qa,qb,q->ab", Qy, Qy, cw * Lam_inv[1, 1])
            return 0.5 * (W + W.T)
        W = np.zeros((Qx.shape[1], Qx.shape[1]))
        for q in range(len(pts)):
            Li = np.linalg.inv(problem.tensor(F[q]))
            cw = w[q] / det[q]
            Q = np.column_stack([Qx[q], Qy[q]])
            W += cw * (Q @ Li @ Q.T)
        return 0.5 * (W + W.T)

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
        m = ref["m"]
        C, F = geom["C"], geom["F"]
        nfdof = (r + 1) * F
        ndof = nfdof + C * ni
        nu = C * nq
        pts_ref, w_ref = self._ref_rule()
        chi_ref = self._chi_values(ref, pts_ref)
        bx_ref, by_ref = self._basis_at_ref(ref, pts_ref)

        rows, cols, vals = [], [], []
        brows, bcols, bvals = [], [], []
        f_r = np.zeros(nu)
        G_full = np.zeros(ndof)
        cN = np.zeros(ndof)
        fixed_mask = np.zeros(ndof, dtype=bool)

        for K, cell in enumerate(geom["cells"]):
            Fq, jacs, det = self._geom_at(cell, pts_ref)
            if np.min(det) <= 0.0:
                raise ValueError(f"non-positive Jacobian determinant in cell {K}")
            Wloc = self._local_W(
                cell, problem, pts_ref, w_ref, bx_ref, by_ref, jacs, det
            )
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
            if len(loc) != m:
                raise RuntimeError("local DOF count mismatch")
            for a in range(m):
                ga, sa = loc[a]
                for b in range(m):
                    gb, sb = loc[b]
                    v = sa * sb * Wloc[a, b]
                    if v != 0.0:
                        rows.append(ga)
                        cols.append(gb)
                        vals.append(v)
                for j in range(nq):
                    v2 = sa * ref["Cq"][j, a]
                    if v2 != 0.0:
                        brows.append(ga)
                        bcols.append(K * nq + j)
                        bvals.append(v2)
            # load moments (f, chi_j)_K = int_ref f(F) chi_j detJ dxi
            fvals = np.array([problem.source(x) for x in Fq])
            f_r[K * nq:(K + 1) * nq] = chi_ref.T @ (w_ref * det * fvals)

        # boundary data
        npts_edge = max(12, 2 * r + 4)
        t_edge, w_edge = edge_rule(npts_edge)
        for face in geom["faces"]:
            if not face["boundary"]:
                continue
            side = face["tag"]
            kind = boundary.kind(side)
            fid = face["id"]
            eps = float(face["cells"][0][1])
            A, B = face["A"], face["B"]
            X = A[None, :] + t_edge[:, None] * (B - A)[None, :]
            for i in range(r + 1):
                Li = np.polynomial.legendre.legval(
                    2.0 * t_edge - 1.0, np.eye(r + 1)[i]
                )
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
            # gauge int_Omega u_h dx = 0
            gvec = np.zeros(nu)
            for K, cell in enumerate(geom["cells"]):
                _, _, det = self._geom_at(cell, pts_ref)
                gvec[K * nq:(K + 1) * nq] = chi_ref.T @ (w_ref * det)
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
            "kind": "pf_rt_quad",
            "degree": r,
            "space_flux": f"RT_{r}(ref square) = Q_{r+1},{r} x Q_{r},{r+1}",
            "space_pressure": f"Q_{r} = Q_{r},{r}",
            "n_cells": C,
            "n_faces": F,
            "n_flux_dofs": ndof,
            "n_free_flux": nfree,
            "n_pressure_dofs": nu,
            "nq": nq,
            "quadrature_points_per_direction": int(self._quad_points),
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
            raise ValueError(
                f"pressure DOF vector has shape {u.shape}, expected ({ctx['nu']},)"
            )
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
        face_total = np.array(
            [flux[fi * (self.r + 1)] for fi in range(mesh.n_faces)]
        )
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
    def _inverse_map(self, cell, p, maxit: int = 30, tol: float = 1e-12):
        """Solve F(xi,eta) = p for (xi,eta) by Newton's method."""
        p = np.asarray(p, dtype=float)
        xi = np.array([0.5, 0.5], dtype=float)
        for _ in range(maxit):
            F, jacs, det = self._geom_at(cell, xi.reshape(1, 2))
            Fj = F[0]
            r = p - Fj
            if np.linalg.norm(r) <= tol:
                break
            J11, J12, J21, J22 = (g[0] for g in jacs)
            J = np.array([[J11, J12], [J21, J22]], dtype=float)
            if abs(det[0]) <= 1e-30:
                break
            delta = np.linalg.solve(J, r)
            xi = xi + delta
            if np.linalg.norm(delta) <= tol:
                break
        return xi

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
        k = min(16, C)
        _, idxs = tree.query(points, k=k)
        if k == 1:
            idxs = idxs.reshape(-1, 1)
        out = np.empty(len(points), dtype=int)
        tol = 1e-8
        for pi, p in enumerate(points):
            found = -1
            for cid in np.atleast_1d(idxs[pi]):
                cell = geom["cells"][int(cid)]
                xi = self._inverse_map(cell, p)
                if (
                    xi[0] >= -tol and xi[1] >= -tol
                    and xi[0] <= 1.0 + tol and xi[1] <= 1.0 + tol
                ):
                    found = int(cid)
                    break
            if found < 0:
                for cid, cell in enumerate(geom["cells"]):
                    xi = self._inverse_map(cell, p)
                    if (
                        xi[0] >= -tol and xi[1] >= -tol
                        and xi[0] <= 1.0 + tol and xi[1] <= 1.0 + tol
                    ):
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
            raise ValueError(
                f"pressure DOF vector has shape {u.shape}, expected ({ctx['nu']},)"
            )
        pts = np.asarray(points, dtype=float).reshape(-1, 2)
        cids = self._locate_points(mesh, geom, pts)
        vals = np.empty(len(pts))
        for pi, p in enumerate(pts):
            cid = int(cids[pi])
            cell = geom["cells"][cid]
            xi = self._inverse_map(cell, p)
            chiv = np.array([
                xi[0] ** a * xi[1] ** b for (a, b) in ref["Qmons"]
            ])
            vals[pi] = float(chiv @ u[cid * nq:(cid + 1) * nq])
        return vals

    # ------------------------------------------------------------------
    # diagnostic helpers for probes
    # ------------------------------------------------------------------
    def _eval_rule(self, min_order: int | None = None):
        if min_order is None:
            min_order = 2 * self.r + 12
        return self._ref_rule(min_order)

    def pressure_l2_error(self, mesh, dofs, problem, boundary, min_degree=None):
        ctx = self._ctx_for(mesh, problem, boundary)
        ref = ctx["ref"]
        geom = ctx["geom"]
        nq = ctx["nq"]
        u = np.asarray(dofs, dtype=float)
        pts, wts = self._eval_rule(min_degree)
        chi = self._chi_values(ref, pts)
        pure_neumann = all(boundary.kind(s) == "N" for s in boundary.tags)
        area = 0.0
        exact_mean = 0.0
        if pure_neumann:
            for cell in geom["cells"]:
                Fq, _, det = self._geom_at(cell, pts)
                wdet = wts * det
                area += float(np.sum(wdet))
                exact_mean += float(
                    np.sum(wdet * np.array([problem.u(p) for p in Fq]))
                )
            exact_mean /= area
        total = 0.0
        for cid, cell in enumerate(geom["cells"]):
            Fq, _, det = self._geom_at(cell, pts)
            wdet = wts * det
            uh = chi @ u[cid * nq:(cid + 1) * nq]
            uex = np.array([problem.u(p) for p in Fq])
            if pure_neumann:
                uex = uex - exact_mean
            total += float(np.sum(wdet * (uh - uex) ** 2))
        return float(np.sqrt(total))

    def flux_l2_error(self, mesh, dofs, problem, boundary, min_degree=None):
        ctx = self._ctx_for(mesh, problem, boundary)
        ref = ctx["ref"]
        geom = ctx["geom"]
        nq = ctx["nq"]
        c = self._flux_from_pressure(ctx, dofs)
        r = self.r
        ni = ref["ni"]
        nfdof = ctx["nfdof"]
        pts, wts = self._eval_rule(min_degree)
        bx, by = self._basis_at_ref(ref, pts)
        total = 0.0
        for cid, cell in enumerate(geom["cells"]):
            Fq, jacs, det = self._geom_at(cell, pts)
            wdet = wts * det
            d = np.zeros(ref["m"])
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
            qhat_x = bx @ d
            qhat_y = by @ d
            J11, J12, J21, J22 = jacs
            qx = (J11 * qhat_x + J12 * qhat_y) / det
            qy = (J21 * qhat_x + J22 * qhat_y) / det
            qex = np.array([problem.flux(p) for p in Fq])
            total += float(
                np.sum(wdet * ((qx - qex[:, 0]) ** 2 + (qy - qex[:, 1]) ** 2))
            )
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
        src = total_source_integral(mesh, problem, min_degree=2 * self.r + 12)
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

    def local_mass_diagnostics(self, mesh, problem):
        """Symmetry and eigenvalue range of every cell mass matrix W_K."""
        ref = self._reference()
        geom = self._mesh_geom(mesh)
        pts, w = self._ref_rule()
        bx, by = self._basis_at_ref(ref, pts)
        max_sym = 0.0
        min_eig = float("inf")
        max_eig = 0.0
        for cell in geom["cells"]:
            _, jacs, det = self._geom_at(cell, pts)
            Wloc = self._local_W(cell, problem, pts, w, bx, by, jacs, det)
            max_sym = max(max_sym, float(np.max(np.abs(Wloc - Wloc.T))))
            ev = np.linalg.eigvalsh(Wloc)
            min_eig = min(min_eig, float(ev[0]))
            max_eig = max(max_eig, float(ev[-1]))
        return {
            "max_symmetry_error": max_sym,
            "min_eigenvalue": min_eig,
            "max_eigenvalue": max_eig,
            "all_spd": bool(min_eig > 0.0 and max_sym <= 1e-12 * max(1.0, max_eig)),
        }

    def pressure_mass_matrix(self, mesh, problem, boundary):
        ctx = self._ctx_for(mesh, problem, boundary)
        ref = ctx["ref"]
        geom = ctx["geom"]
        nq = ctx["nq"]
        pts, wts = self._ref_rule()
        chi = self._chi_values(ref, pts)
        M = np.zeros((ctx["nu"], ctx["nu"]))
        for K, cell in enumerate(geom["cells"]):
            _, _, det = self._geom_at(cell, pts)
            Wdet = wts * det
            blk = (chi * Wdet[:, None]).T @ chi
            M[K * nq:(K + 1) * nq, K * nq:(K + 1) * nq] = blk
        return M
