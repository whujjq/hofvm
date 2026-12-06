"""Problem & manufactured-solution registry for easy numerical experimentation.

Created by Gemini (2026-12-06) as part of the `fvm_lab` scheme-design toolkit.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable
import numpy as np


ScalarFn = Callable[[np.ndarray], float]
VecFn = Callable[[np.ndarray], np.ndarray]
HessFn = Callable[[np.ndarray], np.ndarray]


def _fd_grad(u: ScalarFn, eps: float = 1e-6) -> VecFn:
    def g(x: np.ndarray) -> np.ndarray:
        x = np.asarray(x, dtype=float)
        dx = np.array([eps, 0.0])
        dy = np.array([0.0, eps])
        return np.array([
            (u(x + dx) - u(x - dx)) / (2.0 * eps),
            (u(x + dy) - u(x - dy)) / (2.0 * eps),
        ])
    return g


def _fd_hess(u: ScalarFn, eps: float = 1e-5) -> HessFn:
    def h(x: np.ndarray) -> np.ndarray:
        x = np.asarray(x, dtype=float)
        dx = np.array([eps, 0.0])
        dy = np.array([0.0, eps])
        u0 = u(x)
        hxx = (u(x + dx) - 2.0 * u0 + u(x - dx)) / (eps ** 2)
        hyy = (u(x + dy) - 2.0 * u0 + u(x - dy)) / (eps ** 2)
        hxy = (u(x + dx + dy) - u(x + dx - dy) - u(x - dx + dy) + u(x - dx - dy)) / (4.0 * eps ** 2)
        return np.array([[hxx, hxy], [hxy, hyy]], dtype=float)
    return h


@dataclass
class Problem:
    """Elliptic PDE problem -div(Lam grad u) = f on Omega with Dirichlet u = u_b."""

    name: str
    u: ScalarFn
    grad_u: VecFn
    f: ScalarFn
    Lam: np.ndarray
    poly_degree: int | None = None
    description: str = ""

    @classmethod
    def from_manufactured(
        cls,
        name: str,
        u: ScalarFn,
        Lam: np.ndarray | None = None,
        grad_u: VecFn | None = None,
        hess_u: HessFn | None = None,
        f: ScalarFn | None = None,
        poly_degree: int | None = None,
        description: str = "",
    ) -> "Problem":
        """Build a Problem from a manufactured solution u(x).

        If `grad_u`, `hess_u`, or `f` are omitted, they are synthesized automatically
        (constant-tensor f = -tr(Lam @ H)). Providing analytic callbacks is recommended
        for machine-precision polynomial exactness tests.
        """
        L = np.eye(2, dtype=float) if Lam is None else np.asarray(Lam, dtype=float)
        g_fn = grad_u if grad_u is not None else _fd_grad(u)
        if f is None:
            h_fn = hess_u if hess_u is not None else _fd_hess(u)
            def f_fn(x: np.ndarray) -> float:
                return -float(np.trace(L @ h_fn(x)))
        else:
            f_fn = f
        return cls(
            name=name,
            u=u,
            grad_u=g_fn,
            f=f_fn,
            Lam=L,
            poly_degree=poly_degree,
            description=description,
        )

    def with_tensor(self, Lam: np.ndarray, hess_u: HessFn | None = None, name_suffix: str = "") -> "Problem":
        """Clone this problem with a different constant diffusion tensor Lam."""
        h_fn = hess_u if hess_u is not None else _fd_hess(self.u)
        L = np.asarray(Lam, dtype=float)
        return Problem(
            name=f"{self.name}{name_suffix}",
            u=self.u,
            grad_u=self.grad_u,
            f=lambda x: -float(np.trace(L @ h_fn(x))),
            Lam=L,
            poly_degree=self.poly_degree,
            description=self.description,
        )


ROT45 = np.array([[np.cos(np.pi / 4), -np.sin(np.pi / 4)],
                  [np.sin(np.pi / 4), np.cos(np.pi / 4)]], dtype=float)

TENSORS: dict[str, np.ndarray] = {
    "I": np.eye(2, dtype=float),
    "aniso10": np.diag([1.0, 10.0]),
    "aniso100": np.diag([1.0, 100.0]),
    "rot10": ROT45 @ np.diag([1.0, 10.0]) @ ROT45.T,
}


def make_builtin_problems() -> dict[str, tuple[Problem, HessFn]]:
    """Return built-in analytic problems with exact Hessians."""
    probs: dict[str, tuple[Problem, HessFn]] = {}

    # 1. sin(pi x) sin(pi y)
    def u1(x): return float(np.sin(np.pi * x[0]) * np.sin(np.pi * x[1]))
    def u1g(x): return np.array([
        np.pi * np.cos(np.pi * x[0]) * np.sin(np.pi * x[1]),
        np.pi * np.sin(np.pi * x[0]) * np.cos(np.pi * x[1]),
    ])
    def u1h(x):
        s = u1(x)
        m = np.pi ** 2 * np.cos(np.pi * x[0]) * np.cos(np.pi * x[1])
        return np.array([[-np.pi ** 2 * s, m], [m, -np.pi ** 2 * s]])
    probs["u1_sin"] = (
        Problem.from_manufactured("u1_sin", u1, grad_u=u1g, hess_u=u1h, description="sin(pi x) sin(pi y)"),
        u1h,
    )

    # 2. exp(x) sin(y) (harmonic, non-zero source for non-I Lambda)
    def u2(x): return float(np.exp(x[0]) * np.sin(x[1]))
    def u2g(x): return np.array([np.exp(x[0]) * np.sin(x[1]), np.exp(x[0]) * np.cos(x[1])])
    def u2h(x):
        s = u2(x)
        m = np.exp(x[0]) * np.cos(x[1])
        return np.array([[s, m], [m, -s]])
    probs["u2_exp"] = (
        Problem.from_manufactured("u2_exp", u2, grad_u=u2g, hess_u=u2h, description="exp(x) sin(y)"),
        u2h,
    )

    # 3. Non-harmonic P2: x^2 + 2xy + 3y^2
    def u3(x): return float(x[0] ** 2 + 2.0 * x[0] * x[1] + 3.0 * x[1] ** 2)
    def u3g(x): return np.array([2.0 * x[0] + 2.0 * x[1], 2.0 * x[0] + 6.0 * x[1]])
    def u3h(x): return np.array([[2.0, 2.0], [2.0, 6.0]])
    probs["u3_quad"] = (
        Problem.from_manufactured("u3_quad", u3, grad_u=u3g, hess_u=u3h, poly_degree=2,
                                  description="Non-harmonic P2: x^2 + 2xy + 3y^2"),
        u3h,
    )

    # 4. Non-harmonic P3: x^3 - 2 x^2 y + 3 x y^2 + y^3
    def u4(x): return float(x[0] ** 3 - 2.0 * x[0] ** 2 * x[1] + 3.0 * x[0] * x[1] ** 2 + x[1] ** 3)
    def u4g(x): return np.array([
        3.0 * x[0] ** 2 - 4.0 * x[0] * x[1] + 3.0 * x[1] ** 2,
        -2.0 * x[0] ** 2 + 6.0 * x[0] * x[1] + 3.0 * x[1] ** 2,
    ])
    def u4h(x): return np.array([
        [6.0 * x[0] - 4.0 * x[1], -4.0 * x[0] + 6.0 * x[1]],
        [-4.0 * x[0] + 6.0 * x[1], 6.0 * x[0] + 6.0 * x[1]],
    ])
    probs["u4_cubic"] = (
        Problem.from_manufactured("u4_cubic", u4, grad_u=u4g, hess_u=u4h, poly_degree=3,
                                  description="Non-harmonic P3: x^3 - 2x^2y + 3xy^2 + y^3"),
        u4h,
    )

    # 5. Smooth Gaussian peak: exp(-20 * ((x-0.5)^2 + (y-0.5)^2))
    def u5(x):
        dx, dy = x[0] - 0.5, x[1] - 0.5
        return float(np.exp(-20.0 * (dx * dx + dy * dy)))
    def u5g(x):
        dx, dy = x[0] - 0.5, x[1] - 0.5
        val = u5(x)
        return np.array([-40.0 * dx * val, -40.0 * dy * val])
    def u5h(x):
        dx, dy = x[0] - 0.5, x[1] - 0.5
        val = u5(x)
        return np.array([
            [(1600.0 * dx * dx - 40.0) * val, 1600.0 * dx * dy * val],
            [1600.0 * dx * dy * val, (1600.0 * dy * dy - 40.0) * val],
        ])
    probs["u5_gauss"] = (
        Problem.from_manufactured("u5_gauss", u5, grad_u=u5g, hess_u=u5h,
                                  description="Smooth Gaussian peak exp(-20 r^2)"),
        u5h,
    )

    return probs


BUILTIN_PROBLEMS = make_builtin_problems()


def get_problem(name: str, tensor: str | np.ndarray = "I") -> Problem:
    """Fetch a built-in problem with an optional tensor name or 2x2 matrix."""
    if name not in BUILTIN_PROBLEMS:
        raise KeyError(f"Unknown problem '{name}'. Available: {sorted(BUILTIN_PROBLEMS)}")
    prob, hess_u = BUILTIN_PROBLEMS[name]
    if isinstance(tensor, str):
        if tensor not in TENSORS:
            raise KeyError(f"Unknown tensor '{tensor}'. Available: {sorted(TENSORS)}")
        Lam = TENSORS[tensor]
    else:
        Lam = np.asarray(tensor, dtype=float)
    return prob.with_tensor(Lam, hess_u=hess_u)
