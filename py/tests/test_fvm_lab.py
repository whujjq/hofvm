"""Unit tests for the `fvm_lab` scheme-design toolkit.

Created by Gemini (2026-12-06).
Run with: ~/miniconda3/envs/py312/bin/python -m unittest py/tests/test_fvm_lab.py -v
"""
from __future__ import annotations

import os
import sys
import unittest
import numpy as np

PY_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if PY_DIR not in sys.path:
    sys.path.insert(0, PY_DIR)

from fvm_lab import (  # noqa: E402
    BUILTIN_SCHEMES,
    FVMScheme,
    MESHES,
    PolynomialBasis,
    check_redlights,
    get_problem,
    poly_integral,
)


class TestQuadratureAndBasis(unittest.TestCase):
    def test_high_order_quadrature_exact_on_deg6(self):
        mesh = MESHES["tri"](4)
        for k in range(min(6, mesh.nc)):
            val = poly_integral(mesh, k, lambda x: x[0] ** 4 * x[1] ** 2 + x[1] ** 6, min_degree=6)
            val_hi = poly_integral(mesh, k, lambda x: x[0] ** 4 * x[1] ** 2 + x[1] ** 6, min_degree=8)
            self.assertAlmostEqual(val, val_hi, places=13)

    def test_mean_preservation_deg3(self):
        mesh = MESHES["perturbed"](4)
        basis = PolynomialBasis(degree=3, h_scaled=True)
        for k in range(mesh.nc):
            s = basis.scale_for(mesh, k)
            shifts = basis.mean_shifts(mesh, k, s)
            coeffs = np.arange(1, basis.dim + 1, dtype=float)
            xK = mesh.centroids[k]
            avg = poly_integral(
                mesh,
                k,
                lambda x, kk=k, sc=s, sh=shifts, c=coeffs, cx=xK: float(basis.val_row(x - cx, sc, sh) @ c),
                min_degree=4,
            ) / mesh.areas[k]
            self.assertAlmostEqual(avg, coeffs[0], places=13)


class TestSchemes(unittest.TestCase):
    def test_p2_scaled_matches_unscaled(self):
        mesh = MESHES["perturbed"](6)
        prob = get_problem("u1_sin", "rot10")
        u_scaled = FVMScheme(mesh, prob.Lam, BUILTIN_SCHEMES["p2_sipg"]).solve(prob)
        u_unscaled = FVMScheme(mesh, prob.Lam, BUILTIN_SCHEMES["p2_sipg_unscaled"]).solve(prob)
        self.assertLess(np.max(np.abs(u_scaled - u_unscaled)), 1e-12)

    def test_p2_and_p3_redlights(self):
        r2 = check_redlights(
            FVMScheme(MESHES["quad"](6), np.eye(2), BUILTIN_SCHEMES["p2_sipg"]),
            get_problem("u3_quad"),
        )
        self.assertTrue(r2["A1_pass"] and r2["A2_pass"] and r2["A3l_pass"] and r2["A3g_pass"] and r2["A4_pass"])

        r3 = check_redlights(
            FVMScheme(MESHES["tri"](6), np.eye(2), BUILTIN_SCHEMES["p3_sipg_q2"]),
            get_problem("u4_cubic"),
        )
        self.assertTrue(r3["A1_pass"] and r3["A2_pass"] and r3["A3l_pass"] and r3["A3g_pass"] and r3["A4_pass"])

    def test_onesided_flux_fails_antisymmetry_redlight(self):
        r = check_redlights(
            FVMScheme(MESHES["quad"](4), np.eye(2), BUILTIN_SCHEMES["p2_onesided"]),
            get_problem("u1_sin"),
        )
        self.assertFalse(r["A2_pass"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
