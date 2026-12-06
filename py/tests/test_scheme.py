"""Unit tests for the SM-VFVM scheme.

Run with:  python -m unittest tests.test_scheme -v
(or:       python tests/test_scheme.py)
"""

import unittest

import numpy as np

from smvfvm.energy import CellFlux, cell_matrix, cell_vertex_matrix
from smvfvm.gradients import compute_gradients
from smvfvm.meshes import mesh_factory
from smvfvm.problems import example1, example2
from smvfvm.solvers import DirectSolver
from smvfvm.tensors import ConstantTensor
from smvfvm.driver import solve_problem, compute_errors

B = np.array([2.3, 3.4])
LAM = np.array([[10.0, 3.0], [3.0, 1.0]])


class TestGeometry(unittest.TestCase):
    def test_eq7_holds_on_all_meshes(self):
        """sum_sigma |sigma| N*_{K,sigma} t_sigma^T = |K| I  (Eq. 7)."""
        for mt in ("triangular", "sine", "kershaw", "nonconvex"):
            mesh = mesh_factory(mt, 8, seed=0)
            for cell in mesh.cells:
                M = np.zeros((2, 2))
                for i in range(cell.n):
                    M += cell.length[i] * np.outer(cell.nstar[i], cell.t[i])
                self.assertTrue(np.allclose(M, cell.area * np.eye(2), atol=1e-10),
                                f"{mt}: Eq (7) violated")
            self.assertAlmostEqual(sum(c.area for c in mesh.cells), 1.0, places=10,
                                   msg=f"{mt}: cells do not tile the domain")


class TestGradients(unittest.TestCase):
    def test_affine_exactness(self):
        """g_K and G_{K,sigma} reproduce the exact gradient of an affine u."""
        for mt in ("triangular", "sine", "kershaw", "nonconvex"):
            mesh = mesh_factory(mt, 8, seed=0)
            for cell in mesh.cells:
                u = cell.verts @ B
                delta = u - np.roll(u, -1)
                g = compute_gradients(cell, delta)
                self.assertTrue(np.allclose(g.g, B, atol=1e-10), mt)
                self.assertTrue(np.allclose(g.G, B, atol=1e-10), mt)


class TestFlux(unittest.TestCase):
    def test_flux_linearity_preservation(self):
        """For affine u and constant Lambda, F = -grad(u)^T Lambda N*."""
        for mt in ("triangular", "sine", "kershaw", "nonconvex"):
            mesh = mesh_factory(mt, 8, seed=0)
            for cell in mesh.cells:
                n = cell.n
                u = cell.verts @ B
                delta = u - np.roll(u, -1)
                lam = np.tile(LAM, (n, 1, 1))
                F = CellFlux(cell, lam)(delta)
                Fex = -(LAM @ B) @ cell.nstar.T
                self.assertTrue(np.allclose(F, Fex, atol=1e-10), mt)

    def test_cell_matrix_is_symmetric(self):
        """A_K = Hessian of the energy, hence symmetric."""
        for mt in ("triangular", "sine", "kershaw", "nonconvex"):
            mesh = mesh_factory(mt, 8, seed=0)
            for cell in mesh.cells:
                n = cell.n
                lam = np.tile(LAM, (n, 1, 1))
                A = cell_matrix(cell, lam)
                self.assertTrue(np.allclose(A, A.T, atol=1e-10), mt)

    def test_cell_vertex_matrix_psd_kernel_constants(self):
        """B_K = D^T A_K D is PSD with the constants in its kernel."""
        for mt in ("triangular", "sine", "kershaw", "nonconvex"):
            mesh = mesh_factory(mt, 8, seed=0)
            for cell in mesh.cells:
                n = cell.n
                lam = np.tile(LAM, (n, 1, 1))
                Bk, _ = cell_vertex_matrix(cell, lam)
                w = np.linalg.eigvalsh(Bk)
                self.assertGreater(w.min(), -1e-8, mt)
                self.assertTrue(np.allclose(Bk @ np.ones(n), 0.0, atol=1e-10), mt)


class TestLinearityPreservation(unittest.TestCase):
    def test_example1_exact_on_all_meshes(self):
        """Example 1 (affine u, constant Lambda) -> machine-precision errors."""
        p = example1()
        for mt in ("triangular", "sine", "kershaw", "nonconvex"):
            mesh = mesh_factory(mt, 16, seed=0)
            u = solve_problem(p, mesh, DirectSolver())
            l2, h1 = compute_errors(mesh, u, p.u)
            self.assertLess(l2, 1e-10, mt)
            self.assertLess(h1, 1e-9, mt)


class TestConvergence(unittest.TestCase):
    def test_example2_l2_second_order(self):
        """Example 2: L2 error should converge at ~2nd order."""
        p = example2()
        hs, errs = [], []
        for n in (16, 32, 64):
            mesh = mesh_factory("triangular", n)
            u = solve_problem(p, mesh, DirectSolver())
            l2, _ = compute_errors(mesh, u, p.u)
            hs.append(max_cell_diameter(mesh))
            errs.append(l2)
        rate = np.log(errs[-1] / errs[0]) / np.log(hs[-1] / hs[0])
        self.assertGreater(rate, 1.8, f"L2 rate {rate:.2f} not ~2nd order")


def max_cell_diameter(mesh):
    h = 0.0
    for cell in mesh.cells:
        v = cell.verts
        h = max(h, np.linalg.norm(v[:, None, :] - v[None, :, :], axis=-1).max())
    return h


if __name__ == "__main__":
    unittest.main(verbosity=2)
