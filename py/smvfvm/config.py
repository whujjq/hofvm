"""Run configuration (Builder pattern).

A ``SolverConfig`` is assembled field-by-field and then validated in one place,
so the numerous optional knobs (mesh type, refinement levels, solver, anisotropy
parameter, output options) never pollute the core numerical code.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List, Optional


@dataclass
class SolverConfig:
    # mesh
    mesh_type: str = "triangular"  # triangular | sine | kershaw | nonconvex
    levels: List[int] = field(default_factory=lambda: [8, 16, 32, 64, 128])
    # problem
    example: str = "example2"  # example1 | example2 | example3 | example4
    beta: float = 1e-3  # anisotropy parameter for Example 3
    # solver
    solver: str = "direct"  # direct | cg
    tol: float = 1e-12
    # output
    verbose: bool = True
    write_csv: bool = False
    csv_path: Optional[str] = None
    seed: int = 0  # RNG seed for the non-convex / random meshes

    def validate(self) -> None:
        if self.mesh_type not in ("triangular", "sine", "kershaw", "nonconvex"):
            raise ValueError(f"unknown mesh type {self.mesh_type!r}")
        if self.example not in ("example1", "example2", "example3", "example4"):
            raise ValueError(f"unknown example {self.example!r}")
        if self.solver not in ("direct", "cg"):
            raise ValueError(f"unknown solver {self.solver!r}")
        if self.example == "example4" and self.mesh_type != "sine":
            raise ValueError("Example 4 is only defined on the sine mesh (paper Section 6.4)")
        if self.beta <= 0:
            raise ValueError("beta must be positive")


class ConfigBuilder:
    """Fluent builder for :class:`SolverConfig`."""

    def __init__(self):
        self._config = SolverConfig()

    def mesh_type(self, value: str) -> "ConfigBuilder":
        self._config.mesh_type = value
        return self

    def levels(self, *values: int) -> "ConfigBuilder":
        self._config.levels = list(values)
        return self

    def example(self, value: str) -> "ConfigBuilder":
        self._config.example = value
        return self

    def beta(self, value: float) -> "ConfigBuilder":
        self._config.beta = value
        return self

    def solver(self, value: str) -> "ConfigBuilder":
        self._config.solver = value
        return self

    def build(self) -> SolverConfig:
        self._config.validate()
        return self._config
