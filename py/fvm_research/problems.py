"""Manufactured problems and boundary partitions for the common contract (M1).

All sources, gradients and fluxes are derived symbolically from the same exact
``u`` and ``Lambda``:

    q = -Lambda grad u,   f = -div(Lambda grad u) = div q.

Boundary data are ``g_D = u`` on Gamma_D and ``g_N = q . n`` on Gamma_N with the
outward unit normal ``n``.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Callable

import numpy as np
import sympy as sp

from .contract import BOUNDARY_CASES

X, Y = sp.symbols("x y", real=True)


def _scalar_fn(expr):
    f = sp.lambdify((X, Y), expr, modules="numpy")

    def fn(x):
        x = np.asarray(x, dtype=float)
        return float(f(float(x[0]), float(x[1])))

    return fn


def _vector_fn(expr_vec):
    f0 = sp.lambdify((X, Y), expr_vec[0], modules="numpy")
    f1 = sp.lambdify((X, Y), expr_vec[1], modules="numpy")

    def fn(x):
        x = np.asarray(x, dtype=float)
        return np.array(
            [float(f0(float(x[0]), float(x[1]))), float(f1(float(x[0]), float(x[1])))]
        )

    return fn


def _matrix_fn(expr_mat):
    f = sp.lambdify((X, Y), expr_mat, modules="numpy")

    def fn(x):
        x = np.asarray(x, dtype=float)
        return np.asarray(f(float(x[0]), float(x[1])), dtype=float).reshape(2, 2)

    return fn


@dataclass(frozen=True)
class BoundaryCondition:
    name: str
    tags: dict  # side -> "D" or "N"

    def kind(self, side: str) -> str:
        return self.tags[side]

    def sides(self, kind: str):
        return [s for s, k in self.tags.items() if k == kind]


def boundary_condition(name: str) -> BoundaryCondition:
    if name not in BOUNDARY_CASES:
        raise KeyError(f"unknown boundary case {name!r}; known: {sorted(BOUNDARY_CASES)}")
    return BoundaryCondition(name=name, tags=dict(BOUNDARY_CASES[name]))


@dataclass(frozen=True)
class ProblemCase:
    name: str
    tensor_class: str
    degree: int | None
    u: Callable
    grad_u: Callable
    flux: Callable
    source: Callable
    tensor: Callable
    boundary: BoundaryCondition
    sympy_u: object = None
    sympy_lambda: object = None

    def gD(self, x) -> float:
        return float(self.u(x))

    def gN(self, x, outward_normal) -> float:
        n = np.asarray(outward_normal, dtype=float)
        return float(np.dot(self.flux(x), n))

    def dirichlet_value(self, x) -> float:
        return self.gD(x)

    def neumann_value(self, x, outward_normal) -> float:
        return self.gN(x, outward_normal)

    def boundary_value(self, side: str, x, outward_normal) -> float:
        if self.boundary.kind(side) == "D":
            return self.gD(x)
        return self.gN(x, outward_normal)

    def with_boundary(self, boundary: str | BoundaryCondition) -> "ProblemCase":
        bc = boundary_condition(boundary) if isinstance(boundary, str) else boundary
        return replace(self, boundary=bc)


def _problem_specs():
    pi = sp.pi
    I2 = sp.eye(2)
    lam_aniso = sp.Matrix([[sp.Rational(5, 2), sp.Rational(7, 10)], [sp.Rational(7, 10), sp.Integer(1)]])
    lam_var = sp.Matrix(
        [
            [2 + sp.Rational(3, 10) * sp.cos(pi * X), sp.Rational(1, 4) * sp.exp(X - Y)],
            [sp.Rational(1, 4) * sp.exp(X - Y), sp.Rational(3, 2) + sp.Rational(1, 5) * sp.sin(pi * Y)],
        ]
    )
    return {
        "poly2_iso": {
            "u": sp.Rational(12, 10) + sp.Rational(23, 10) * X - sp.Rational(17, 10) * Y
            + sp.Rational(1, 2) * X ** 2 - sp.Rational(7, 10) * X * Y + sp.Rational(11, 10) * Y ** 2,
            "lambda": 2 * I2,
            "class": "C1",
            "degree": 2,
        },
        "poly2_aniso": {
            "u": sp.Rational(3, 10) + X - sp.Rational(4, 10) * Y + sp.Rational(13, 10) * X ** 2
            + sp.Rational(8, 10) * X * Y - sp.Rational(6, 10) * Y ** 2,
            "lambda": lam_aniso,
            "class": "C2",
            "degree": 2,
        },
        "trig_aniso": {
            "u": sp.sin(pi * X) * sp.sin(pi * Y) + sp.Rational(3, 10) * sp.cos(pi * (X - Y))
            + sp.Rational(2, 10) * sp.exp(X - sp.Rational(1, 2) * Y),
            "lambda": lam_aniso,
            "class": "C2",
            "degree": None,
        },
        "smooth_var": {
            "u": sp.sin(pi * X) * sp.cos(pi * Y) + sp.Rational(4, 10) * X ** 3
            - sp.Rational(2, 10) * Y ** 2 + X * Y,
            "lambda": lam_var,
            "class": "C3",
            "degree": None,
        },
    }


def make_problem(name: str, boundary: str | BoundaryCondition = "dirichlet") -> ProblemCase:
    specs = _problem_specs()
    if name not in specs:
        raise KeyError(f"unknown problem {name!r}; known: {sorted(specs)}")
    spec = specs[name]
    u_expr = sp.simplify(spec["u"])
    lam_expr = spec["lambda"]
    grad_expr = sp.Matrix([sp.diff(u_expr, X), sp.diff(u_expr, Y)])
    q_expr = -lam_expr * grad_expr
    f_expr = sp.simplify(sp.diff(q_expr[0], X) + sp.diff(q_expr[1], Y))
    bc = boundary_condition(boundary) if isinstance(boundary, str) else boundary
    return ProblemCase(
        name=name,
        tensor_class=spec["class"],
        degree=spec["degree"],
        u=_scalar_fn(u_expr),
        grad_u=_vector_fn(grad_expr),
        flux=_vector_fn(q_expr),
        source=_scalar_fn(f_expr),
        tensor=_matrix_fn(lam_expr),
        boundary=bc,
        sympy_u=u_expr,
        sympy_lambda=lam_expr,
    )


def problem_cases(boundary: str | BoundaryCondition = "dirichlet") -> dict:
    """All contract problems with the given boundary partition."""
    return {name: make_problem(name, boundary=boundary) for name in _problem_specs()}


def test_matrix():
    """All (problem, boundary_case) combinations required by the contract."""
    return [
        make_problem(pid, bname)
        for pid in _problem_specs()
        for bname in BOUNDARY_CASES
    ]
