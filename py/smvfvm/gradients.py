"""Discrete gradients (Section 2.2).

Implements the three composed operators, all linear in the edge-difference
vector ``delta``:

    g_K   = -(1/|K|) sum_sigma N*_{K,sigma} delta_{K,sigma}        (Eq. 5)
    rho   = t_sigma . g_K + delta_{K,sigma}/|sigma|                (Eq. 8)
    zeta  = (1/|K|) sum_sigma S_{K,sigma} t_sigma rho_{K,sigma}    (Eq. 10)
    G     = g_K - t_sigma rho_{K,sigma} + zeta_K                   (Eq. 9)

The ``Composite`` pattern is used to express ``G`` as the composition of the
area-weighted average gradient ``g``, the residual ``rho`` and the correction
``zeta`` -- exactly the mathematical expression tree.  Each step is a small
callable object so the pieces can be reused and unit-tested independently.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from .mesh import Cell


class AverageGradient:
    """g_K(delta) = -(1/|K|) sum_sigma N*_{K,sigma} delta_sigma  (Eq. 5)."""

    def __init__(self, cell: Cell):
        self.cell = cell
        # precompute the (2, n) matrix so g = Gmat @ delta
        self._mat = -cell.nstar.T / cell.area

    def __call__(self, delta: np.ndarray) -> np.ndarray:
        return self._mat @ delta


class EdgeResidual:
    """rho_sigma(delta) = t_sigma . g_K + delta_sigma/|sigma|  (Eq. 8).

    Measures how much the edge difference quotient departs from the directional
    derivative predicted by the area-weighted gradient ``g``.
    """

    def __init__(self, cell: Cell, average_gradient: AverageGradient):
        self.cell = cell
        self._g = average_gradient

    def __call__(self, delta: np.ndarray) -> np.ndarray:
        g = self._g(delta)
        return self.cell.t @ g + delta / self.cell.length


class ZetaCorrection:
    """zeta_K(delta) = (1/|K|) sum_sigma S_sigma t_sigma rho_sigma  (Eq. 10)."""

    def __init__(self, cell: Cell, residual: EdgeResidual):
        self.cell = cell
        self._rho = residual
        # (2, n) weights  S_sigma t_sigma
        self._mat = (self.cell.S[:, None] * self.cell.t).T / self.cell.area

    def __call__(self, delta: np.ndarray) -> np.ndarray:
        return self._mat @ self._rho(delta)


class AuxiliaryGradient:
    """G_{K,sigma}(delta) = g_K - t_sigma rho_sigma + zeta_K  (Eq. 9).

    One auxiliary gradient per ring triangle.  Returns an (n, 2) array.
    """

    def __init__(self, cell: Cell):
        self.cell = cell
        self._g = AverageGradient(cell)
        self._rho = EdgeResidual(cell, self._g)
        self._zeta = ZetaCorrection(cell, self._rho)

    def __call__(self, delta: np.ndarray) -> np.ndarray:
        g = self._g(delta)
        rho = self._rho(delta)
        zeta = self._zeta(delta)
        # G_sigma = g - t_sigma rho_sigma + zeta
        return g[None, :] - self.cell.t * rho[:, None] + zeta[None, :]


@dataclass
class Gradients:
    """Bundle of the four gradient quantities for a cell (convenience)."""

    g: np.ndarray  # (2,)
    rho: np.ndarray  # (n,)
    zeta: np.ndarray  # (2,)
    G: np.ndarray  # (n, 2)


def compute_gradients(cell: Cell, delta: np.ndarray) -> Gradients:
    """One-shot evaluation of all gradients (used by tests / diagnostics)."""
    delta = np.asarray(delta, dtype=float)
    op = AuxiliaryGradient(cell)
    g = op._g(delta)
    rho = op._rho(delta)
    zeta = op._zeta(delta)
    G = op(delta)
    return Gradients(g=g, rho=rho, zeta=zeta, G=G)
