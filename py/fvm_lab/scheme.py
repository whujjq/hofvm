"""Unified configurable FVM scheme assembler and solver.

Created by Gemini (2026-12-06) as part of the `fvm_lab` scheme-design toolkit.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from .basis import PolynomialBasis
from .recovery import LeastSquaresRecovery
from .flux import FaceFlux, SIPGFlux, OneSidedFlux
from .quadrature import poly_integral


def sigma_max_2x2(Lam: np.ndarray) -> float:
    w = np.linalg.eigvalsh(np.asarray(Lam, dtype=float))
    return float(w.max())


@dataclass
class SchemeConfig:
    """Declarative specification for testing or designing an FVM scheme."""

    name: str
    degree: int = 2
    active_degree: int | None = None
    h_scaled: bool = True
    stencil: str = "vertex_ring"
    weight_mode: str = "uniform"
    flux: FaceFlux = field(default_factory=lambda: SIPGFlux(eta0=10.0, h_sigma_mode="max", edge_quad=1))
    description: str = ""


BUILTIN_SCHEMES: dict[str, SchemeConfig] = {
    "p1_sipg": SchemeConfig(
        name="p1_sipg", degree=2, active_degree=1, h_scaled=True,
        flux=SIPGFlux(eta0=10.0, h_sigma_mode="max", edge_quad=1),
        description="P1 ablation (Hessian zeroed, 1st-order gradient, 2nd-order L2)",
    ),
    "p2_sipg": SchemeConfig(
        name="p2_sipg", degree=2, active_degree=2, h_scaled=True,
        flux=SIPGFlux(eta0=10.0, h_sigma_mode="max", edge_quad=1),
        description="Route A P2 SIPG with h-scaled basis and midpoint flux",
    ),
    "p2_sipg_unscaled": SchemeConfig(
        name="p2_sipg_unscaled", degree=2, active_degree=2, h_scaled=False,
        flux=SIPGFlux(eta0=10.0, h_sigma_mode="max", edge_quad=1),
        description="Route A P2 SIPG with unscaled monomials (legacy conditioning)",
    ),
    "p2_onesided": SchemeConfig(
        name="p2_onesided", degree=2, active_degree=2, h_scaled=True,
        flux=OneSidedFlux(eta0_bnd=10.0, edge_quad=1),
        description="Compact one-sided P2 flux (non-antisymmetric baseline)",
    ),
    "p3_sipg_q2": SchemeConfig(
        name="p3_sipg_q2", degree=3, active_degree=3, h_scaled=True,
        flux=SIPGFlux(eta0=10.0, h_sigma_mode="max", edge_quad=2),
        description="Experimental P3 SIPG (10 DOFs, h-scaled basis, 2-pt Gauss edge flux)",
    ),
    "p3_sipg_q3": SchemeConfig(
        name="p3_sipg_q3", degree=3, active_degree=3, h_scaled=True,
        flux=SIPGFlux(eta0=20.0, h_sigma_mode="max", edge_quad=3),
        description="Experimental P3 SIPG (10 DOFs, eta0=20, 3-pt Gauss edge flux)",
    ),
}


class FVMScheme:
    """Assembles and solves `A u = b` for any `SchemeConfig` on a polygonal mesh."""

    def __init__(self, mesh, Lam: np.ndarray, config: SchemeConfig):
        self.mesh = mesh
        self.Lam = np.asarray(Lam, dtype=float)
        self.smag = sigma_max_2x2(self.Lam)
        self.config = config

        self.basis = PolynomialBasis(degree=config.degree, h_scaled=config.h_scaled)
        self.rec = LeastSquaresRecovery(
            mesh,
            self.basis,
            active_degree=config.active_degree,
            stencil=config.stencil,
            weight_mode=config.weight_mode,
        )
        self.flux = config.flux
        self._bnd_faces: list[tuple[int, np.ndarray, np.ndarray, float, np.ndarray, float, np.ndarray, np.ndarray]] = []
        self._assemble()

    def _eval_cell_rows(self, cell_idx: int, pts: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        xK = self.mesh.centroids[cell_idx]
        s = self.rec.scales[cell_idx]
        shifts = self.rec.mean_shifts[cell_idx]
        nq = len(pts)
        v_rows = np.empty((nq, self.basis.dim), dtype=float)
        g_rows = np.empty((nq, 2, self.basis.dim), dtype=float)
        for q, pt in enumerate(pts):
            xi = pt - xK
            v_rows[q] = self.basis.val_row(xi, s, shifts)
            g_rows[q] = self.basis.grad_rows(xi, s)
        return v_rows, g_rows

    def _assemble(self) -> None:
        mesh = self.mesh
        nc = mesh.nc
        rows: list[int] = []
        cols: list[int] = []
        vals: list[float] = []
        self._bnd_faces = []

        for cA, cB, v0, v1, _mid, ln, nA in mesh.faces:
            p0, p1 = mesh.points[v0], mesh.points[v1]
            pts, wts = self.flux.quad_points(p0, p1)
            if cB >= 0:
                vA, gA = self._eval_cell_rows(cA, pts)
                vB, gB = self._eval_cell_rows(cB, pts)
                vA_u = vA @ self.rec.C_mats[cA]
                gA_u = gA @ self.rec.C_mats[cA]
                vB_u = vB @ self.rec.C_mats[cB]
                gB_u = gB @ self.rec.C_mats[cB]
                idxA = self.rec.patches[cA]
                idxB = self.rec.patches[cB]
                hA, hB = mesh.h_cell(cA), mesh.h_cell(cB)

                for K, L, n, idxK, vK_u, gK_u, hK, idxL, vL_u, gL_u, hL in (
                    (cA, cB, nA, idxA, vA_u, gA_u, hA, idxB, vB_u, gB_u, hB),
                    (cB, cA, -nA, idxB, vB_u, gB_u, hB, idxA, vA_u, gA_u, hA),
                ):
                    cK, cL = self.flux.interior_rows(
                        Lam=self.Lam, smag=self.smag, ln=ln, nK=n,
                        hK=hK, hL=hL, pts=pts, wts=wts,
                        vK_rows=vK_u, gK_rows=gK_u, vL_rows=vL_u, gL_rows=gL_u,
                    )
                    for j, cj in zip(idxK, cK):
                        if cj != 0.0:
                            rows.append(K); cols.append(int(j)); vals.append(float(cj))
                    for j, cj in zip(idxL, cL):
                        if cj != 0.0:
                            rows.append(K); cols.append(int(j)); vals.append(float(cj))
            else:
                vA, gA = self._eval_cell_rows(cA, pts)
                vA_u = vA @ self.rec.C_mats[cA]
                gA_u = gA @ self.rec.C_mats[cA]
                idxA = self.rec.patches[cA]
                hA = mesh.h_cell(cA)
                cK, _ = self.flux.boundary_row(
                    Lam=self.Lam, smag=self.smag, ln=ln, nK=nA, hK=hA,
                    pts=pts, wts=wts, vK_rows=vA_u, gK_rows=gA_u,
                    ub_vals=np.zeros(len(wts)),
                )
                for j, cj in zip(idxA, cK):
                    if cj != 0.0:
                        rows.append(cA); cols.append(int(j)); vals.append(float(cj))
                self._bnd_faces.append((cA, pts, wts, ln, nA, hA, vA_u, gA_u))

        self.A = sp.coo_matrix((vals, (rows, cols)), shape=(nc, nc)).tocsr()

    def rhs(self, problem) -> np.ndarray:
        """Assemble right-hand side vector b_K = int_K f + boundary penalty terms."""
        mesh = self.mesh
        q_deg = max(5, 2 * self.basis.degree)
        b = np.array([poly_integral(mesh, k, problem.f, min_degree=q_deg) for k in range(mesh.nc)], dtype=float)
        for K, pts, wts, ln, nA, hA, vA_u, gA_u in self._bnd_faces:
            ub_vals = np.array([problem.u(pt) for pt in pts], dtype=float)
            _, rhs_c = self.flux.boundary_row(
                Lam=self.Lam, smag=self.smag, ln=ln, nK=nA, hK=hA,
                pts=pts, wts=wts, vK_rows=vA_u, gK_rows=gA_u, ub_vals=ub_vals,
            )
            b[K] += rhs_c
        return b

    def solve(self, problem) -> np.ndarray:
        """Solve A u = rhs(problem)."""
        b = self.rhs(problem)
        return spla.spsolve(self.A.tocsc(), b)

    def recover(self, u: np.ndarray) -> np.ndarray:
        """Single entry point for recovering cell DOFs from conserved cell averages."""
        return self.rec.recover(u)

    def eval_reconstruction(self, rec: np.ndarray, cell_idx: int, x: np.ndarray) -> float:
        xi = x - self.mesh.centroids[cell_idx]
        row = self.basis.val_row(xi, self.rec.scales[cell_idx], self.rec.mean_shifts[cell_idx])
        return float(row @ rec[cell_idx])

    def eval_gradient(self, rec: np.ndarray, cell_idx: int, x: np.ndarray) -> np.ndarray:
        xi = x - self.mesh.centroids[cell_idx]
        G = self.basis.grad_rows(xi, self.rec.scales[cell_idx])
        return G @ rec[cell_idx]

    def face_fluxes(self, u: np.ndarray, problem) -> list[tuple[int, int, int, float, float | None]]:
        """Evaluate face fluxes on every face consistently with assembly."""
        mesh = self.mesh
        rec = self.recover(u)
        out = []
        for fi, (cA, cB, v0, v1, _mid, ln, nA) in enumerate(mesh.faces):
            p0, p1 = mesh.points[v0], mesh.points[v1]
            pts, wts = self.flux.quad_points(p0, p1)
            vA, gA = self._eval_cell_rows(cA, pts)
            if cB >= 0:
                vB, gB = self._eval_cell_rows(cB, pts)
                hA, hB = mesh.h_cell(cA), mesh.h_cell(cB)
                cK1, cL1 = self.flux.interior_rows(
                    Lam=self.Lam, smag=self.smag, ln=ln, nK=nA, hK=hA, hL=hB,
                    pts=pts, wts=wts, vK_rows=vA, gK_rows=gA, vL_rows=vB, gL_rows=gB,
                )
                FK = float(cK1 @ rec[cA] + cL1 @ rec[cB])
                cK2, cL2 = self.flux.interior_rows(
                    Lam=self.Lam, smag=self.smag, ln=ln, nK=-nA, hK=hB, hL=hA,
                    pts=pts, wts=wts, vK_rows=vB, gK_rows=gB, vL_rows=vA, gL_rows=gA,
                )
                FL = float(cK2 @ rec[cB] + cL2 @ rec[cA])
                out.append((fi, cA, cB, FK, FL))
            else:
                ub_vals = np.array([problem.u(pt) for pt in pts], dtype=float)
                cK, rhs_c = self.flux.boundary_row(
                    Lam=self.Lam, smag=self.smag, ln=ln, nK=nA, hK=mesh.h_cell(cA),
                    pts=pts, wts=wts, vK_rows=vA, gK_rows=gA, ub_vals=ub_vals,
                )
                FK = float(cK @ rec[cA] - rhs_c)
                out.append((fi, cA, -1, FK, None))
        return out
