"""Cell energy, discrete flux and cell matrix (Sections 2.3 and 3.2).

The cell energy is the quadratic form (Eq. 13)::

    E_K(delta) = (1/2) sum_tau S_{K,tau} G_{K,tau}^T Lambda_tau G_{K,tau}

The discrete flux is its gradient  F_K = dE_K/d(delta)  (Eq. 15), which the
paper evaluates explicitly in Eqs. (17)-(18).  The cell matrix  A_K  is the
Hessian  d^2 E_K / d(delta)^2, i.e. the symmetric positive (semi)definite
matrix such that  F_K = A_K delta  (Eq. 24).

We obtain ``A_K`` by evaluating the (linear) flux map on the standard basis of
the edge-difference space.  This avoids hand-deriving the Hessian and keeps the
energy -> flux -> cell-matrix chain literally faithful to the paper; the
symmetry of ``A_K`` is then an independent numerical check (see the test suite).
"""

from __future__ import annotations

import numpy as np

from .gradients import AuxiliaryGradient
from .mesh import Cell


class CellFlux:
    """F_K(delta) via Eqs. (17)-(18)."""

    def __init__(self, cell: Cell, lambda_sigma: np.ndarray):
        """``lambda_sigma``: (n, 2, 2) tensors sampled at the ring-triangle
        centroids ``x_{K,sigma}``."""
        self.cell = cell
        self.lambda_sigma = np.asarray(lambda_sigma, dtype=float)
        self._grad = AuxiliaryGradient(cell)

    def __call__(self, delta: np.ndarray) -> np.ndarray:
        cell = self.cell
        G = self._grad(np.asarray(delta, dtype=float))  # (n, 2)

        # q_sigma = -Lambda_sigma G_sigma                 (Eq. 17a)
        q = -np.einsum("nij,nj->ni", self.lambda_sigma, G)

        # qbar = (1/|K|) sum S_sigma q_sigma              (Eq. 17b)
        qbar = (cell.S[:, None] * q).sum(axis=0) / cell.area

        # c_sigma = (S_sigma/|sigma|) t_sigma . (q_sigma - qbar)   (Eq. 17c)
        dq = q - qbar[None, :]
        c = (cell.S / cell.length) * np.einsum("ni,ni->n", cell.t, dq)

        # s = qbar - (1/|K|) sum_tau |tau| c_tau t_tau     (Eq. 18, bracket)
        s = qbar - (cell.length[:, None] * c[:, None] * cell.t).sum(axis=0) / cell.area

        # F_sigma = c_sigma + N*_{K,sigma} . s             (Eq. 18)
        return c + np.einsum("ni,i->n", cell.nstar, s)


class CellEnergy:
    """E_K(delta) and its gradient/Hessian."""

    def __init__(self, cell: Cell, lambda_sigma: np.ndarray):
        self.cell = cell
        self.lambda_sigma = np.asarray(lambda_sigma, dtype=float)
        self._grad = AuxiliaryGradient(cell)

    def __call__(self, delta: np.ndarray) -> float:
        """E_K(delta)  (Eq. 13)."""
        delta = np.asarray(delta, dtype=float)
        G = self._grad(delta)
        lG = np.einsum("nij,nj->ni", self.lambda_sigma, G)  # Lambda_tau G_tau
        return 0.5 * float(np.sum(self.cell.S * np.einsum("ni,ni->n", G, lG)))


def cell_matrix(cell: Cell, lambda_sigma: np.ndarray) -> np.ndarray:
    """The cell matrix  A_K  (n x n) such that  F_K = A_K delta.

    Computed by evaluating the flux map on the standard basis of the
    edge-difference space (Hessian of the energy, Eq. 24).
    """
    flux = CellFlux(cell, lambda_sigma)
    n = cell.n
    A = np.empty((n, n))
    for j in range(n):
        e = np.zeros(n)
        e[j] = 1.0
        A[:, j] = flux(e)
    return A


def cell_vertex_matrix(cell: Cell, lambda_sigma: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Return (B_K, D_K) where  B_K = D_K^T A_K D_K  acts on *vertex* values.

    ``D_K`` is the incidence matrix  delta = D_K u_K  (delta_i = u_i - u_{i+1}),
    and ``B_K`` is the symmetric (n x n) vertex-level cell matrix whose kernel is
    the constants.  This is the object scattered into the global system.
    """
    n = cell.n
    D = np.zeros((n, n))
    for i in range(n):
        D[i, i] = 1.0
        D[i, (i + 1) % n] = -1.0
    A = cell_matrix(cell, lambda_sigma)
    B = D.T @ A @ D
    return B, D
