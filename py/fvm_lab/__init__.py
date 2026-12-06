"""`fvm_lab`: Modular framework for designing and testing compact internal-moment FVM schemes.

Created by Gemini (2026-12-06).
"""
from .basis import PolynomialBasis, monomial_exponents
from .diagnostics import (
    check_redlights,
    compare_schemes,
    diagnose_operator,
    h1_error_broken,
    l2_error_average,
    l2_error_reconstruction,
    run_convergence,
)
from .flux import FaceFlux, OneSidedFlux, SIPGFlux
from .mesh import MESHES, Mesh, kershaw_tri, structured_quad, structured_tri
from .problems import BUILTIN_PROBLEMS, Problem, TENSORS, get_problem
from .quadrature import cell_average, edge_rule, fan_triangles, poly_integral, tri_rule
from .recovery import LeastSquaresRecovery, RankError
from .scheme import BUILTIN_SCHEMES, FVMScheme, SchemeConfig

__all__ = [
    "BUILTIN_PROBLEMS",
    "BUILTIN_SCHEMES",
    "FVMScheme",
    "FaceFlux",
    "LeastSquaresRecovery",
    "MESHES",
    "Mesh",
    "OneSidedFlux",
    "PolynomialBasis",
    "Problem",
    "RankError",
    "SIPGFlux",
    "SchemeConfig",
    "TENSORS",
    "cell_average",
    "check_redlights",
    "compare_schemes",
    "diagnose_operator",
    "edge_rule",
    "fan_triangles",
    "get_problem",
    "h1_error_broken",
    "kershaw_tri",
    "l2_error_average",
    "l2_error_reconstruction",
    "monomial_exponents",
    "poly_integral",
    "run_convergence",
    "structured_quad",
    "structured_tri",
    "tri_rule",
]
