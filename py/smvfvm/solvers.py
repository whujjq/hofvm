"""Linear solvers (Strategy pattern).

The assembled system is symmetric positive definite, so any SPD solver works.
``DirectSolver`` (sparse LU) is the robust default for these small 2-D problems;
``CGSolver`` (preconditioned conjugate gradient) is provided to demonstrate the
strategy seam and for larger meshes.
"""

from __future__ import annotations

from abc import ABC, abstractmethod

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import cg, spsolve


class LinearSolver(ABC):
    """Solve  A x = b  for an SPD sparse ``A``."""

    @abstractmethod
    def solve(self, A: sp.spmatrix, b: np.ndarray) -> np.ndarray:
        raise NotImplementedError


class DirectSolver(LinearSolver):
    """Sparse direct factorisation (SuperLU)."""

    def solve(self, A, b):
        return spsolve(A.tocsc(), b)


class CGSolver(LinearSolver):
    """Conjugate gradient (optionally with an ILU / identity preconditioner)."""

    def __init__(self, tol: float = 1e-12, maxiter: int = 20000):
        self.tol = tol
        self.maxiter = maxiter

    def solve(self, A, b):
        x, info = cg(A, b, rtol=self.tol, maxiter=self.maxiter)
        if info != 0:
            raise RuntimeError(f"CG did not converge (info={info})")
        return x


#: Factory returning a solver from a name (Strategy selection).
def solver_factory(name: str, **kwargs) -> LinearSolver:
    name = name.lower()
    if name in ("direct", "lu", "spsolve"):
        return DirectSolver()
    if name in ("cg", "conjugate gradient", "conjugategradient"):
        return CGSolver(**kwargs)
    raise ValueError(f"unknown solver {name!r}")
