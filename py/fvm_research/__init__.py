"""Shared research harness for high-order conservative SPD FVM/FVE candidates.

This package implements the common problem contract ``hofvm-problem-contract-v1``
(``research/energy/problem-contract.md``): mesh families, manufactured problems with
boundary partitions, the narrow ``SchemeAdapter`` interface, and generic test-kit
helpers.  It contains no candidate scheme implementation.
"""

from .contract import (
    CONTRACT_ID,
    CONTRACT_VERSION,
    BOUNDARY_CASES,
    MESH_FAMILIES,
    PROBLEM_IDS,
    LEVELS,
    contract_hash,
    contract_manifest,
    expected_orders,
)
from .meshes import MeshData, MeshFamily, Face, mesh_family, mesh_families
from .problems import (
    ProblemCase,
    BoundaryCondition,
    make_problem,
    problem_cases,
    boundary_condition,
)
from .schemes import (
    DiscreteSystem,
    SchemeAdapter,
    EnergyCapability,
    CellMomentCapability,
    FaceFluxCapability,
    StabilityCapability,
    GradientCapability,
)
from .observers import ConvergenceRecord, ResultObserver, CsvObserver, JsonLinesObserver

__all__ = [
    "CONTRACT_ID",
    "CONTRACT_VERSION",
    "BOUNDARY_CASES",
    "MESH_FAMILIES",
    "PROBLEM_IDS",
    "LEVELS",
    "contract_hash",
    "contract_manifest",
    "expected_orders",
    "MeshData",
    "MeshFamily",
    "Face",
    "mesh_family",
    "mesh_families",
    "ProblemCase",
    "BoundaryCondition",
    "make_problem",
    "problem_cases",
    "boundary_condition",
    "DiscreteSystem",
    "SchemeAdapter",
    "EnergyCapability",
    "CellMomentCapability",
    "FaceFluxCapability",
    "StabilityCapability",
    "GradientCapability",
    "ConvergenceRecord",
    "ResultObserver",
    "CsvObserver",
    "JsonLinesObserver",
]
