"""Mesh registry reusing `cim_fvm.mesh` geometry primitives.

Created by Gemini (2026-12-06) as part of the `fvm_lab` scheme-design toolkit.
"""
from __future__ import annotations

from cim_fvm.mesh import Mesh, structured_quad, structured_tri, kershaw_tri

MESHES = {
    "quad": lambda n: structured_quad(n),
    "tri": lambda n: structured_tri(n),
    "perturbed": lambda n: structured_tri(n, perturb=0.2, seed=7),
    "kershaw": lambda n: kershaw_tri(n),
    "graded_quad": lambda n: structured_quad(n, graded=True),
}

__all__ = ["Mesh", "structured_quad", "structured_tri", "kershaw_tri", "MESHES"]
