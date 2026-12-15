"""Narrow adapter contract for candidate schemes (README §5)."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from typing import Any

import numpy as np

from .meshes import MeshData
from .problems import BoundaryCondition, ProblemCase


@dataclass(frozen=True)
class DiscreteSystem:
    """Assembled (constrained) system.

    ``matrix`` acts on the solution DOFs after the documented constraints
    (Dirichlet elimination / Neumann gauge); ``dof_map`` describes the layout.
    ``constraint`` is one of ``"dirichlet"``, ``"neumann_gauge"``, ``"mixed"``.
    """

    matrix: Any
    rhs: np.ndarray
    dof_map: Any
    spec_hash: str
    constraint: str = ""
    extra: dict = field(default_factory=dict)


class SchemeAdapter(ABC):
    """Minimal scheme adapter consumed by the generic test kit."""

    @property
    @abstractmethod
    def spec_hash(self) -> str:
        raise NotImplementedError

    @abstractmethod
    def assemble(
        self, mesh: MeshData, problem: ProblemCase, boundary: BoundaryCondition
    ) -> DiscreteSystem:
        raise NotImplementedError

    @abstractmethod
    def solve(self, system: DiscreteSystem) -> np.ndarray:
        raise NotImplementedError

    @abstractmethod
    def reconstruct(
        self, mesh: MeshData, dofs: np.ndarray, points: np.ndarray
    ) -> np.ndarray:
        """Return solution values at ``points`` (shape ``(m,2)``) -> shape ``(m,)``."""
        raise NotImplementedError

    @abstractmethod
    def oriented_face_fluxes(self, mesh: MeshData, dofs: np.ndarray) -> np.ndarray:
        """One total flux ``int_sigma q . n_face`` per unique face (canonical orientation)."""
        raise NotImplementedError

    @abstractmethod
    def cell_residuals(
        self,
        mesh: MeshData,
        dofs: np.ndarray,
        problem: ProblemCase,
        boundary: BoundaryCondition,
    ) -> np.ndarray:
        """Per-cell balance residual ``sum_{sigma in dK} s F_sigma - int_K f``."""
        raise NotImplementedError


class EnergyCapability(ABC):
    @abstractmethod
    def discrete_energy(
        self, mesh: MeshData, dofs: np.ndarray, problem: ProblemCase, boundary: BoundaryCondition
    ) -> float:
        raise NotImplementedError

    @abstractmethod
    def energy_gradient(
        self, mesh: MeshData, dofs: np.ndarray, problem: ProblemCase, boundary: BoundaryCondition
    ) -> np.ndarray:
        raise NotImplementedError


class CellMomentCapability(ABC):
    @abstractmethod
    def dof_inventory(self, mesh: MeshData) -> dict:
        """Counts, e.g. ``{"cell_mean": ..., "cell_moment": ..., "face": ...}``."""
        raise NotImplementedError

    @abstractmethod
    def moment_dof_indices(self, mesh: MeshData) -> list:
        raise NotImplementedError

    @abstractmethod
    def mean_dof_indices(self, mesh: MeshData) -> list:
        raise NotImplementedError


class FaceFluxCapability(ABC):
    @abstractmethod
    def face_flux_moments(self, mesh: MeshData, dofs: np.ndarray) -> np.ndarray:
        raise NotImplementedError


class StabilityCapability(ABC):
    @abstractmethod
    def reference_norm_system(self, mesh: MeshData) -> Any:
        """Symmetric positive (semi)definite reference norm matrix for generalized spectra."""
        raise NotImplementedError


class GradientCapability(ABC):
    @abstractmethod
    def reconstruct_gradient(
        self, mesh: MeshData, dofs: np.ndarray, points: np.ndarray
    ) -> np.ndarray:
        """Return gradients at ``points`` (shape ``(m,2)``) -> shape ``(m,2)``."""
        raise NotImplementedError
