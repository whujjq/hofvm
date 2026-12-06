"""Pluggable least-squares moment recovery for arbitrary polynomial degree.

Created by Gemini (2026-12-06) as part of the `fvm_lab` scheme-design toolkit.
"""
from __future__ import annotations

import numpy as np
from .basis import PolynomialBasis, monomial_exponents


class RankError(Exception):
    """Raised when the recovery design matrix fails the rank threshold."""


def _build_adjacency(mesh, stencil: str) -> dict[int, list[int]]:
    """Build 1-ring cell adjacency map (`vertex_ring` or `face_ring`)."""
    if stencil == "vertex_ring":
        vmap: dict[int, list[int]] = {}
        for kk, cell in enumerate(mesh.verts):
            for v in cell:
                vmap.setdefault(int(v), []).append(kk)
        adj: dict[int, list[int]] = {}
        for k, cell in enumerate(mesh.verts):
            s = set()
            for v in cell:
                s.update(vmap.get(int(v), []))
            adj[k] = sorted(s)
        return adj
    if stencil == "face_ring":
        adj = {k: {k} for k in range(mesh.nc)}
        for cA, cB, *_ in mesh.faces:
            if cB >= 0:
                adj[cA].add(cB)
                adj[cB].add(cA)
        return {k: sorted(v) for k, v in adj.items()}
    raise ValueError(f"Unknown stencil '{stencil}'. Expected 'vertex_ring' or 'face_ring'.")


def collect_patch(adj: dict[int, list[int]], k: int, rings: int) -> list[int]:
    p = {k}
    for _ in range(rings):
        nxt = set()
        for kk in p:
            nxt.update(adj[kk])
        p |= nxt
    return sorted(p)


class LeastSquaresRecovery:
    """Weighted least-squares moment recovery from cell averages on local patches.

    Produces per-cell linear maps `d_K = C_K u_patch` where `d_K[0] = u_K`
    (the conserved cell average) and `d_K[1:]` are the higher-order coefficients
    in `basis` (truncated cleanly to `active_degree` if `active_degree < basis.degree`).
    """

    def __init__(
        self,
        mesh,
        basis: PolynomialBasis,
        *,
        active_degree: int | None = None,
        stencil: str = "vertex_ring",
        min_rings: int = 1,
        max_rings: int = 4,
        weight_mode: str = "uniform",
        tol: float = 1e-10,
    ):
        self.mesh = mesh
        self.basis = basis
        self.active_degree = basis.degree if active_degree is None else int(active_degree)
        if not (0 <= self.active_degree <= basis.degree):
            raise ValueError("active_degree must satisfy 0 <= active_degree <= basis.degree")
        self.active_dim = len(monomial_exponents(self.active_degree))
        self.stencil = stencil
        self.min_rings = min_rings
        self.max_rings = max_rings
        self.weight_mode = weight_mode
        self.tol = tol

        self.nc = mesh.nc
        self.scales = np.array([basis.scale_for(mesh, k) for k in range(self.nc)], dtype=float)
        self.mean_shifts = np.array(
            [basis.mean_shifts(mesh, k, self.scales[k]) for k in range(self.nc)], dtype=float
        )
        self.patches: list[np.ndarray] = []
        self.C_mats: list[np.ndarray] = []  # (basis.dim, #patch), maps u[patch] -> d_K
        self.smin_rel = np.zeros(self.nc, dtype=float)
        self.cond_A = np.zeros(self.nc, dtype=float)
        self.rings_used = np.zeros(self.nc, dtype=int)

        self._adj = _build_adjacency(mesh, stencil)
        for k in range(self.nc):
            self._build_cell(k)

    def _weights(self, k: int, patch: list[int]) -> np.ndarray:
        if self.weight_mode == "uniform":
            return np.ones(len(patch), dtype=float)
        if self.weight_mode == "inv_dist":
            xK = self.mesh.centroids[k]
            hK = max(self.mesh.h_cell(k), 1e-14)
            w = np.empty(len(patch), dtype=float)
            for i, L in enumerate(patch):
                d = float(np.linalg.norm(self.mesh.centroids[L] - xK))
                w[i] = 1.0 / max(1.0, d / hK)
            return w
        raise ValueError(f"Unknown weight_mode '{self.weight_mode}'")

    def _build_cell(self, k: int) -> None:
        dim = self.basis.dim
        scale = self.scales[k]
        for rings in range(self.min_rings, self.max_rings + 1):
            pat = collect_patch(self._adj, k, rings)
            if len(pat) < dim:
                continue
            A = np.empty((len(pat), dim), dtype=float)
            for i, L in enumerate(pat):
                A[i, :] = self.basis.cell_basis_averages(self.mesh, L, k, scale)
            w_sqrt = np.sqrt(self._weights(k, pat))[:, None]
            Aw = w_sqrt * A
            s = np.linalg.svd(Aw, compute_uv=False)
            if len(s) >= dim and s[-1] > self.tol * s[0]:
                W = np.linalg.pinv(Aw) * w_sqrt.T  # (dim, #patch)
                C = np.zeros((dim, len(pat)), dtype=float)
                C[0, pat.index(k)] = 1.0
                if self.active_dim > 1:
                    C[1:self.active_dim, :] = W[1:self.active_dim, :]
                self.patches.append(np.asarray(pat, dtype=int))
                self.C_mats.append(C)
                self.smin_rel[k] = float(s[-1] / s[0])
                self.cond_A[k] = float(s[0] / s[-1])
                self.rings_used[k] = rings
                return
        raise RankError(
            f"cell {k}: design matrix rank-deficient for degree={self.basis.degree} "
            f"even at {self.max_rings} rings (stencil={self.stencil})"
        )

    def recover(self, u: np.ndarray) -> np.ndarray:
        """Recover per-cell DOF table of shape (nc, basis.dim) from conserved u."""
        d = np.zeros((self.nc, self.basis.dim), dtype=float)
        for k in range(self.nc):
            d[k] = self.C_mats[k] @ u[self.patches[k]]
        return d
