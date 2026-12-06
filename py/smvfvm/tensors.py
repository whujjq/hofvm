"""Diffusion tensors.

The scheme samples the tensor only at the ring-triangle centroids
``x_{K,sigma} = (x_K + x_nu + x_{nu+}) / 3`` (Eq. 3), so the public contract is
a single method ``at(x) -> (2,2) symmetric array``.  ``Strategy`` lets a constant
tensor, an arbitrary callable, or a piecewise-constant material tensor be used
interchangeably without touching the discretisation.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from typing import Callable

import numpy as np


class DiffusionTensor(ABC):
    """Symmetric, uniformly positive-definite 2x2 tensor field  Lambda(x)."""

    @abstractmethod
    def at(self, x: np.ndarray) -> np.ndarray:
        """Evaluate at a point ``x`` (2,) returning a (2,2) symmetric array."""
        raise NotImplementedError


class ConstantTensor(DiffusionTensor):
    """A constant tensor (Example 1 & 2 of the paper)."""

    def __init__(self, matrix):
        self.matrix = np.asarray(matrix, dtype=float).reshape(2, 2)
        # enforce symmetry (take symmetric part)
        self.matrix = 0.5 * (self.matrix + self.matrix.T)

    def at(self, x):
        return self.matrix.copy()


class FunctionTensor(DiffusionTensor):
    """A tensor given by an arbitrary callable ``f(x) -> (2,2)``."""

    def __init__(self, func: Callable[[np.ndarray], np.ndarray]):
        self.func = func

    def at(self, x):
        m = np.asarray(self.func(np.asarray(x, dtype=float)), dtype=float).reshape(2, 2)
        return 0.5 * (m + m.T)


class PiecewiseConstantTensor(DiffusionTensor):
    """A tensor constant on each subdomain of a partition of Omega.

    ``subdomains`` is a list of predicate callables ``in_region(x) -> bool``
    paired with their tensor.  Predicates are tested in order; the first match
    wins.  Used by Example 4 (discontinuous diffusion tensor).
    """

    def __init__(self, regions):
        """regions: list of (predicate, matrix) pairs."""
        self.regions = [(pred, np.asarray(m, float).reshape(2, 2)) for pred, m in regions]
        for _, m in self.regions:
            m[:] = 0.5 * (m + m.T)

    def at(self, x):
        x = np.asarray(x, dtype=float)
        for pred, m in self.regions:
            if pred(x):
                return m.copy()
        raise ValueError(f"point {x} not covered by any subdomain")


def is_symmetric_positive_definite(m: np.ndarray, tol: float = 1e-12) -> bool:
    """Sanity check used by the test suite."""
    m = np.asarray(m, dtype=float)
    if not np.allclose(m, m.T, atol=tol):
        return False
    w = np.linalg.eigvalsh(m)
    return bool(np.all(w > 0))
