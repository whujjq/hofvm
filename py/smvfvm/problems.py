"""Test problems (Factory pattern), Section 6 of the paper.

Each :class:`Problem` bundles an exact solution ``u``, a diffusion tensor
``tensor``, and the manufactured source ``f = -div(Lambda grad u)`` derived
symbolically with SymPy (so no hand differentiation can introduce errors).

* Example 1 -- constant tensor, *linear* solution (linearity preservation).
* Example 2 -- constant anisotropic tensor, smooth solution.
* Example 3 -- heterogeneous "rotating" anisotropy with parameter ``beta``.
* Example 4 -- discontinuous tensor on four quadrants (sine mesh only).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable

import numpy as np
import sympy as sp

from .tensors import ConstantTensor, DiffusionTensor, FunctionTensor, PiecewiseConstantTensor

X, Y = sp.symbols("x y", real=True)


def _manufactured_source(u_expr, Lambda_expr):
    """f = -div(Lambda grad u)  computed symbolically, returned as a lambda."""
    grad = sp.Matrix([sp.diff(u_expr, X), sp.diff(u_expr, Y)])
    flux = Lambda_expr * grad  # Lambda_expr is a 2x2 sympy Matrix
    div = sp.diff(flux[0], X) + sp.diff(flux[1], Y)
    f = sp.simplify(-div)
    return _as_point_fn(f)


def _as_point_fn(expr):
    """Turn a SymPy expression in (x, y) into a callable taking a 2-vector."""
    fn = sp.lambdify((X, Y), expr, modules="numpy")
    return lambda x: float(fn(float(x[0]), float(x[1])))


@dataclass
class Problem:
    name: str
    tensor: DiffusionTensor
    u: Callable[[np.ndarray], float]
    f: Callable[[np.ndarray], float]

    def gD(self, x: np.ndarray) -> float:
        """Dirichlet boundary value at point x."""
        return float(self.u(x))


# --------------------------------------------------------------------------
# Example 1 -- linearity preservation (Eq. 65)
# --------------------------------------------------------------------------
def example1() -> Problem:
    A = sp.Matrix([[10, 3], [3, 1]])
    u_expr = 1.2 + 2.3 * X + 3.4 * Y
    f_expr = _manufactured_source(u_expr, A)
    return Problem(
        name="example1",
        tensor=ConstantTensor([[10, 3], [3, 1]]),
        u=_as_point_fn(u_expr),
        f=f_expr,
    )


# --------------------------------------------------------------------------
# Example 2 -- homogeneous anisotropy, smooth solution (Eq. 66)
# --------------------------------------------------------------------------
def example2() -> Problem:
    A = sp.Matrix([[10, 3], [3, 1]])
    u_expr = sp.sin(X) + sp.exp(-Y ** 2) + sp.log(2 + X ** 2 + Y ** 2) + sp.sin(X * Y)
    f_expr = _manufactured_source(u_expr, A)
    return Problem(
        name="example2",
        tensor=ConstantTensor([[10, 3], [3, 1]]),
        u=_as_point_fn(u_expr),
        f=f_expr,
    )


# --------------------------------------------------------------------------
# Example 3 -- heterogeneous rotating anisotropy (Eq. 67)
# --------------------------------------------------------------------------
def example3(beta: float = 1e-3) -> Problem:
    beta = float(beta)
    r2 = X ** 2 + Y ** 2
    Lam = sp.Matrix([
        [beta * X ** 2 + Y ** 2, (beta - 1) * X * Y],
        [(beta - 1) * X * Y, X ** 2 + beta * Y ** 2],
    ]) / r2
    u_expr = sp.sin(sp.pi * X) * sp.sin(sp.pi * Y)
    f_expr = _manufactured_source(u_expr, Lam)

    def tensor_at(x):
        x = np.asarray(x, dtype=float)
        r2n = x[0] ** 2 + x[1] ** 2
        if r2n < 1e-30:
            return np.eye(2)  # limit at origin: identity (eigenvalues beta,1 -> 1,1)
        b = beta
        return np.array([
            [b * x[0] ** 2 + x[1] ** 2, (b - 1) * x[0] * x[1]],
            [(b - 1) * x[0] * x[1], x[0] ** 2 + b * x[1] ** 2],
        ]) / r2n

    return Problem(
        name=f"example3(beta={beta:g})",
        tensor=FunctionTensor(tensor_at),
        u=_as_point_fn(u_expr),
        f=f_expr,
    )


# --------------------------------------------------------------------------
# Example 4 -- discontinuous tensor on four quadrants (Eq. 68, Figure 5a)
# --------------------------------------------------------------------------
def example4() -> Problem:
    # Quadrants of [0,1]^2 (the paper's four subdomains Omega_i).
    # Tensors are diagonal, reconstructed from Figure 5(a) and forced to satisfy
    # flux continuity:  Lambda_xx * c  constant across x=0.5,  Lambda_yy * c
    # constant across y=0.5  (the paper states normal flux is continuous).
    regions = [
        (lambda x: x[1] >= 0.5 and x[0] < 0.5, np.array([[100.0, 0.0], [0.0, 0.01]])),   # Omega1 TL
        (lambda x: x[1] >= 0.5 and x[0] >= 0.5, np.array([[0.1, 0.0], [0.0, 10.0]])),   # Omega2 TR
        (lambda x: x[1] < 0.5 and x[0] < 0.5, np.array([[10.0, 0.0], [0.0, 0.1]])),     # Omega3 BL
        (lambda x: x[1] < 0.5 and x[0] >= 0.5, np.array([[0.01, 0.0], [0.0, 100.0]])),  # Omega4 BR
    ]
    c = [0.1, 100.0, 0.01, 10.0]

    def u(x):
        x = np.asarray(x, dtype=float)
        for k, (pred, _) in enumerate(regions):
            if pred(x):
                return 12.0 + c[k] * np.sin(2 * np.pi * x[0]) * np.sin(2 * np.pi * x[1])
        raise ValueError("point outside subdomains")

    def f(x):
        # piecewise: f = -(Lambda_xx dxx + Lambda_yy dyy) u = (2pi)^2 (Lxx+Lyy) c sin sin
        x = np.asarray(x, dtype=float)
        for k, (pred, m) in enumerate(regions):
            if pred(x):
                coeff = (2 * np.pi) ** 2 * (m[0, 0] + m[1, 1]) * c[k]
                return coeff * np.sin(2 * np.pi * x[0]) * np.sin(2 * np.pi * x[1])
        raise ValueError("point outside subdomains")

    return Problem(
        name="example4",
        tensor=PiecewiseConstantTensor(regions),
        u=u,
        f=f,
    )


# --------------------------------------------------------------------------
def problem_factory(name: str, **kwargs) -> Problem:
    name = name.lower()
    if name == "example1":
        return example1()
    if name == "example2":
        return example2()
    if name == "example3":
        return example3(kwargs.get("beta", 1e-3))
    if name == "example4":
        return example4()
    raise ValueError(f"unknown problem {name!r}")
