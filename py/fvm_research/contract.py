"""Machine-readable common problem contract (M1), v2.

The human-readable source is ``research/energy/problem-contract.md``.  Both must
change together; changing any value here creates a new contract version.
"""

from __future__ import annotations

import hashlib
import json

CONTRACT_ID = "hofvm-problem-contract-v2"
CONTRACT_VERSION = "2026-12-16"
#: Frozen SHA-256 of the v2 manifest; tests fail if any contract value changes
#: without a version bump.
CONTRACT_SHA256 = "60dc3d59df036faf8705c8695d02f74d63ff2273c36d05dadddaf09c28f6fe56"

DOMAIN = (0.0, 0.0, 1.0, 1.0)
PDE = "-div(Lambda grad u) = f"
FLUX = "q = -Lambda grad u"

TARGET_DEGREE_MIN = 2
TARGET_L2_ORDER_MIN = 3.0
ORDER_TOLERANCE = 0.25

#: refinement levels; n = 4 * 2**level sub-intervals per side (5 levels)
LEVELS = (0, 1, 2, 3, 4)
MESH_FAMILIES = ("triangular", "kershaw", "sine")
PROBLEM_IDS = ("poly2_iso", "poly2_aniso", "trig_aniso", "smooth_var")

#: boundary partitions: side -> "D" (Dirichlet) or "N" (Neumann)
BOUNDARY_CASES = {
    "dirichlet": {"left": "D", "right": "D", "bottom": "D", "top": "D"},
    "neumann": {"left": "N", "right": "N", "bottom": "N", "top": "N"},
    "mixed_lr": {"left": "D", "right": "D", "bottom": "N", "top": "N"},
    "mixed_bl": {"left": "D", "right": "N", "bottom": "D", "top": "N"},
}

COEFFICIENT_CLASSES = {
    "C1": "constant isotropic Lambda = lambda I",
    "C2": "constant rotated anisotropic Lambda with nonzero off-diagonal",
    "C3": "smooth variable SPD Lambda(x), uniformly elliptic",
    "C4": "interface-aligned piecewise constant (optional, declared scope)",
}

#: v2 criteria clarifications (2026-12-16).  They do not change the PDE,
#: meshes, problems, boundary cases or expected order formula of v1.
HIGH_ORDER_MECHANISM = (
    "any genuine added solution DOFs or declared high-order mechanism; "
    "cell moments are an option, not mandatory"
)
LOCAL_CONSERVATION = (
    "declared cell-centered single-valued face flux or dual-cell/vertex-centered balance; "
    "boundary/source terms included; structural for arbitrary DOFs"
)
TUNING_PARAMETER_POLICY = (
    "no penalty, stabilization amplitude, weight or empirical threshold unless a "
    "strictly derived closed-form optimal/geometric estimate is proved; default zero"
)
LINEARITY_PRESERVATION_POLICY = (
    "LP is an optional sufficient diagnostic/tool, not a hypothesis of the "
    "convergence-order theorem; prefer direct stability + approximation + consistency proofs"
)


def expected_orders(k: int) -> dict:
    """Pre-registered expected orders for polynomial degree ``k``."""
    if k < 1:
        raise ValueError("polynomial degree must be >= 1")
    return {
        "solution_l2": float(k + 1),
        "energy_h1": float(k),
        "cell_mean": float(k + 1),
        "flux_l2": float(k + 1),
    }


def contract_manifest() -> dict:
    """Canonical, JSON-serialisable contract manifest (used for hashing/records)."""
    return {
        "contract_id": CONTRACT_ID,
        "contract_version": CONTRACT_VERSION,
        "domain": list(DOMAIN),
        "pde": PDE,
        "flux": FLUX,
        "target_degree_min": TARGET_DEGREE_MIN,
        "target_l2_order_min": TARGET_L2_ORDER_MIN,
        "order_tolerance": ORDER_TOLERANCE,
        "levels": list(LEVELS),
        "mesh_families": list(MESH_FAMILIES),
        "problem_ids": list(PROBLEM_IDS),
        "boundary_cases": BOUNDARY_CASES,
        "coefficient_classes": COEFFICIENT_CLASSES,
        "high_order_mechanism": HIGH_ORDER_MECHANISM,
        "local_conservation": LOCAL_CONSERVATION,
        "tuning_parameter_policy": TUNING_PARAMETER_POLICY,
        "linearity_preservation_policy": LINEARITY_PRESERVATION_POLICY,
        "expected_orders_k2": expected_orders(2),
    }


def contract_hash() -> str:
    """SHA-256 of the canonical contract manifest."""
    blob = json.dumps(contract_manifest(), sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(blob).hexdigest()
