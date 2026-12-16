"""Exact/harness regression tests for candidate pf-rt-quad."""

import unittest

import numpy as np
from scipy.linalg import eigh

from fvm_research import make_problem, mesh_family, testkit
from fvm_research.adapters import PFRTQuadAdapter


class TestPFRTQuad(unittest.TestCase):
    def _mesh(self):
        return mesh_family("kershaw").generate(0)

    def test_exact_flux_and_harness_balance_all_boundaries(self):
        mesh = self._mesh()
        for r in (1, 2):
            adapter = PFRTQuadAdapter(degree=r)
            for bname in ("dirichlet", "neumann", "mixed_lr", "mixed_bl"):
                with self.subTest(r=r, boundary=bname):
                    problem = make_problem("poly2_aniso", bname)
                    system = adapter.assemble(mesh, problem, problem.boundary)
                    u = adapter.solve(system)
                    self.assertLess(
                        adapter.flux_l2_error(mesh, u, problem, problem.boundary),
                        1e-9,
                    )
                    if r == 2:
                        self.assertLess(
                            adapter.pressure_l2_error(mesh, u, problem, problem.boundary),
                            1e-9,
                        )
                    cell_res, global_res = adapter.conservation_residual(
                        mesh, u, problem, problem.boundary
                    )
                    self.assertLess(cell_res, 1e-8)
                    self.assertLess(abs(global_res), 1e-8)
                    self.assertEqual(testkit.check_symmetry(system), 0.0)
                    self.assertLess(
                        testkit.check_balance_identity(mesh, adapter, u, problem),
                        1e-8,
                    )

    def test_arbitrary_dof_balance_identity(self):
        mesh = self._mesh()
        for r in (1, 2):
            adapter = PFRTQuadAdapter(degree=r)
            problem = make_problem("trig_aniso", "mixed_lr")
            system = adapter.assemble(mesh, problem, problem.boundary)
            u = adapter.solve(system)
            rng = np.random.default_rng(21 + r)
            v = rng.normal(size=u.shape)
            res = adapter.cell_residuals(mesh, v, problem, problem.boundary)
            flux = adapter.oriented_face_fluxes(mesh, v)
            from fvm_research.testkit import cell_balance_from_flux
            bf = cell_balance_from_flux(mesh, flux, problem, 8)
            self.assertLess(float(np.max(np.abs(res - bf))), 1e-8)

    def test_local_mass_spd_and_reduced_kernel(self):
        mesh = self._mesh()
        for r in (1, 2):
            adapter = PFRTQuadAdapter(degree=r)
            pd = make_problem("trig_aniso", "dirichlet")
            system = adapter.assemble(mesh, pd, pd.boundary)
            u = adapter.solve(system)
            self.assertEqual(testkit.check_symmetry(system), 0.0)
            A = adapter.reduced_operator_dense(mesh, pd, pd.boundary)
            M = adapter.pressure_mass_matrix(mesh, pd, pd.boundary)
            w = eigh(A, M, eigvals_only=True)
            self.assertGreater(float(w[0]), 1e-8)
            self.assertLess(float(np.max(np.abs(A - A.T))), 1e-12)
            pn = make_problem("trig_aniso", "neumann")
            system_n = adapter.assemble(mesh, pn, pn.boundary)
            un = adapter.solve(system_n)
            An = adapter.reduced_operator_dense(mesh, pn, pn.boundary)
            Mn = adapter.pressure_mass_matrix(mesh, pn, pn.boundary)
            wn = eigh(An, Mn, eigvals_only=True)
            self.assertEqual(int(np.sum(wn <= 1e-8 * max(1.0, wn[-1]))), 1)
            self.assertGreater(float(wn[1]), 1e-8)
            gvec = adapter._last_ctx["gvec"]
            self.assertLess(float(abs(np.dot(gvec, un))), 1e-8)


if __name__ == "__main__":
    unittest.main()
