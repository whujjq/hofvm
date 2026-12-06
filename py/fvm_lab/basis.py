"""Arbitrary-degree h-scaled polynomial basis & mean-preserving reconstruction.

Created by Gemini (2026-12-06) as part of the `fvm_lab` scheme-design toolkit.
"""
from __future__ import annotations

import numpy as np
from .quadrature import poly_integral_vec


def monomial_exponents(degree: int) -> list[tuple[int, int]]:
    """Return total-degree sorted 2D monomial exponents (i, j) with i + j <= degree."""
    exps: list[tuple[int, int]] = []
    for d in range(degree + 1):
        for i in range(d, -1, -1):
            j = d - i
            exps.append((i, j))
    return exps


class PolynomialBasis:
    """2D polynomial basis of degree k with optional local cell-scale normalization.

    Basis functions are phi_m(x) = ((x_0 - x_K,0)/s)^i * ((x_1 - x_K,1)/s)^j,
    where s = h_K if `h_scaled` else 1.0.

    Mean preservation for *any* degree k is enforced uniformly via:
        p_K(x) = u_K + sum_{m >= 1} c_m * (phi_m(x - x_K) - avg_K(phi_m)),
    which satisfies (1/|K|) int_K p_K dx = u_K identically without changing grad(p_K).
    """

    def __init__(self, degree: int = 2, h_scaled: bool = True):
        if degree < 0:
            raise ValueError(f"degree must be >= 0, got {degree}")
        self.degree = int(degree)
        self.h_scaled = bool(h_scaled)
        self.exponents = monomial_exponents(self.degree)
        self.dim = len(self.exponents)

    def scale_for(self, mesh, cell_idx: int) -> float:
        return mesh.h_cell(cell_idx) if self.h_scaled else 1.0

    def eval_raw(self, xi: np.ndarray, scale: float) -> np.ndarray:
        """Evaluate raw monomials phi(xi / scale), shape (dim,)."""
        u = float(xi[0]) / scale
        v = float(xi[1]) / scale
        out = np.empty(self.dim, dtype=float)
        for m, (i, j) in enumerate(self.exponents):
            out[m] = (u ** i if i else 1.0) * (v ** j if j else 1.0)
        return out

    def grad_raw(self, xi: np.ndarray, scale: float) -> np.ndarray:
        """Evaluate gradients grad_x phi(xi / scale), shape (2, dim)."""
        u = float(xi[0]) / scale
        v = float(xi[1]) / scale
        inv_s = 1.0 / scale
        G = np.zeros((2, self.dim), dtype=float)
        for m, (i, j) in enumerate(self.exponents):
            if i > 0:
                G[0, m] = i * (u ** (i - 1) if i > 1 else 1.0) * (v ** j if j else 1.0) * inv_s
            if j > 0:
                G[1, m] = j * (u ** i if i else 1.0) * (v ** (j - 1) if j > 1 else 1.0) * inv_s
        return G

    def cell_basis_averages(self, mesh, target_cell: int, center_cell: int, scale: float) -> np.ndarray:
        """Compute (1/|target|) int_{target} phi((x - x_{center})/scale) dx."""
        xK = mesh.centroids[center_cell]
        area = mesh.areas[target_cell]
        min_deg = max(2, self.degree)
        return poly_integral_vec(
            mesh,
            target_cell,
            lambda x: self.eval_raw(x - xK, scale),
            min_degree=min_deg,
        ) / area

    def mean_shifts(self, mesh, cell_idx: int, scale: float) -> np.ndarray:
        """Compute cell averages avg_K(phi_m) on K itself for mean preservation."""
        return self.cell_basis_averages(mesh, cell_idx, cell_idx, scale)

    def val_row(self, xi: np.ndarray, scale: float, self_avgs: np.ndarray) -> np.ndarray:
        """Linear row vector v such that p_K(x_K + xi) = v @ d_K (mean-preserving)."""
        raw = self.eval_raw(xi, scale)
        row = raw - self_avgs
        row[0] = 1.0
        return row

    def grad_rows(self, xi: np.ndarray, scale: float) -> np.ndarray:
        """Linear matrix G (2, dim) such that grad p_K(x_K + xi) = G @ d_K."""
        return self.grad_raw(xi, scale)
