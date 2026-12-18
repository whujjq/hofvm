"""Regression tests for the genuine vertex-owned centroid-dual RT candidate."""

import unittest

import numpy as np
from scipy.linalg import eigh

from fvm_research import make_problem, mesh_family, testkit
from fvm_research.adapters import PFRTQuadAdapter
from fvm_research.dual_meshes import centroid_dual_quad_mesh
from fvm_research.testkit import cell_balance_from_flux


SPEC_HASH = "15873fa8728e556fe9d510f6aded379b9f8aa58bc461fb59197a93080a227a71"


def dual_mesh(family: str, level: int = 0):
    return centroid_dual_quad_mesh(mesh_family(family).generate(level))


class TestPFRTVertexDual(unittest.TestCase):
    def test_one_primal_cell_matches_lean_patch(self):
        """Coordinate/incidence bridge to PFRTVertexDual.CentroidDualPatch."""
        from fvm_research.meshes import build_mesh

        # Same vertex and cell ordering as the logical tensor-product families:
        # bottom-left, bottom-right, top-left, top-right.
        primal = build_mesh(
            "unit-square",
            0,
            0,
            np.array([[0.0, 0.0], [1.0, 0.0], [0.0, 1.0], [1.0, 1.0]]),
            [(0, 1, 3, 2)],
        )
        mesh = centroid_dual_quad_mesh(primal)
        self.assertEqual((mesh.n_cells, mesh.n_vertices, mesh.n_faces), (4, 9, 12))

        # These are exactly Lean's dualPoint/dualCell coordinates, up to the
        # immaterial cyclic starting point of each CCW polygon.
        lean_points = np.array(
            [[0, 0], [0.5, 0], [1, 0], [0, 0.5], [0.5, 0.5],
             [1, 0.5], [0, 1], [0.5, 1], [1, 1]], dtype=float
        )
        lean_cells = [[0, 1, 4, 3], [1, 2, 5, 4],
                      [3, 4, 7, 6], [4, 5, 8, 7]]
        for cid, indices in enumerate(lean_cells):
            actual = mesh.cell_vertices(cid)
            expected = lean_points[indices]
            self.assertTrue(
                any(np.allclose(actual, np.roll(expected, k, axis=0), atol=1e-14)
                    for k in range(4)),
                (cid, actual, expected),
            )
            area = 0.5 * np.sum(
                actual[:, 0] * np.roll(actual[:, 1], -1)
                - np.roll(actual[:, 0], -1) * actual[:, 1]
            )
            self.assertAlmostEqual(float(area), 0.25, places=14)

        def edge_key(a, b):
            return tuple(sorted((tuple(a), tuple(b))))

        lean_face_pairs = [(0, 1), (1, 2), (0, 3), (1, 4), (2, 5), (3, 4),
                           (3, 6), (4, 5), (4, 7), (5, 8), (6, 7), (7, 8)]
        numeric_faces = {
            edge_key(mesh.vertices[face.a], mesh.vertices[face.b]): face.id
            for face in mesh.faces
        }
        lean_to_numeric = {
            fid: numeric_faces[edge_key(lean_points[a], lean_points[b])]
            for fid, (a, b) in enumerate(lean_face_pairs)
        }
        self.assertEqual(set(lean_to_numeric), set(range(12)))
        numeric_to_lean = {fid: lid for lid, fid in lean_to_numeric.items()}
        # build_mesh orients a canonical face by its internal numeric vertex ids;
        # Lean orients it by the explicit geometric endpoint order above.
        orientation = {}
        for lean_fid, numeric_fid in lean_to_numeric.items():
            a, _ = lean_face_pairs[lean_fid]
            face = mesh.faces[numeric_fid]
            orientation[lean_fid] = 1 if np.array_equal(mesh.vertices[face.a], lean_points[a]) else -1
        signs = {(cid, fid): sign for cid, entries in enumerate(mesh.cell_faces)
                 for fid, sign in entries}
        # Lean's shared-face certificate: face ids 3, 5, 7, 8.
        for ca, cb, lean_fid in ((0, 1, 3), (0, 2, 5), (1, 3, 7), (2, 3, 8)):
            fid = lean_to_numeric[lean_fid]
            self.assertEqual(signs[ca, fid] + signs[cb, fid], 0)

        # The same arbitrary flux/load data must give Lean's boundary balance.
        flux = np.arange(1.0, 13.0)
        load = np.array([0.25, -0.5, 1.0, 2.0])
        residuals = [
            sum(sign * orientation[numeric_to_lean[fid]] * flux[numeric_to_lean[fid]]
                for fid, sign in entries) - load[cid]
            for cid, entries in enumerate(mesh.cell_faces)
        ]
        boundary = flux[0] + flux[1] - flux[2] + flux[4] - flux[6] + flux[9] - flux[10] - flux[11]
        self.assertAlmostEqual(float(sum(residuals)), float(boundary - load.sum()), places=13)

    def test_vertex_owned_dual_topology_all_levels(self):
        for family in ("kershaw", "sine"):
            for level in range(5):
                with self.subTest(family=family, level=level):
                    primal = mesh_family(family).generate(level)
                    mesh = centroid_dual_quad_mesh(primal)
                    n = int(round(np.sqrt(primal.n_cells)))
                    self.assertEqual(mesh.n_cells, (n + 1) ** 2)
                    self.assertEqual(mesh.n_vertices, (n + 2) ** 2)
                    self.assertEqual(len(mesh.boundary_faces()), 4 * (n + 1))
                    self.assertEqual(
                        mesh.diagnostics["primal_vertex_per_dual_cell"],
                        tuple(range(primal.n_vertices)),
                    )
                    self.assertAlmostEqual(mesh.diagnostics["total_area"], 1.0, places=12)
                    self.assertTrue(all(len(cell) == 4 for cell in mesh.cells))
                    for side in ("left", "right", "bottom", "top"):
                        self.assertEqual(len(mesh.boundary_faces(side)), n + 1)
                    for face in mesh.faces:
                        if not face.is_boundary:
                            self.assertEqual(len(face.cells), 2)
                            self.assertEqual(face.cells[0][1] + face.cells[1][1], 0)
                    # This performs the locked positive-corner-detJ check on every cell.
                    PFRTQuadAdapter(degree=1, spec_hash=SPEC_HASH)._mesh_geom(mesh)

    def test_exact_flux_and_conservation_all_boundaries(self):
        for family in ("kershaw", "sine"):
            mesh = dual_mesh(family)
            for r in (1, 2):
                adapter = PFRTQuadAdapter(degree=r, spec_hash=SPEC_HASH)
                for pname in ("poly2_iso", "poly2_aniso"):
                    for bname in ("dirichlet", "neumann", "mixed_lr", "mixed_bl"):
                        with self.subTest(family=family, r=r, problem=pname, boundary=bname):
                            problem = make_problem(pname, bname)
                            system = adapter.assemble(mesh, problem, problem.boundary)
                            u = adapter.solve(system)
                            self.assertLess(
                                adapter.flux_l2_error(mesh, u, problem, problem.boundary),
                                2e-9,
                            )
                            if r == 2:
                                self.assertLess(
                                    adapter.pressure_l2_error(mesh, u, problem, problem.boundary),
                                    2e-9,
                                )
                            cell_res, global_res = adapter.conservation_residual(
                                mesh, u, problem, problem.boundary
                            )
                            self.assertLess(cell_res, 2e-8)
                            self.assertLess(abs(global_res), 2e-8)
                            self.assertEqual(testkit.check_symmetry(system), 0.0)
                            self.assertLess(
                                testkit.check_balance_identity(mesh, adapter, u, problem),
                                2e-8,
                            )

    def test_arbitrary_pressure_dof_balance_identity(self):
        mesh = dual_mesh("kershaw")
        for r in (1, 2):
            adapter = PFRTQuadAdapter(degree=r, spec_hash=SPEC_HASH)
            problem = make_problem("trig_aniso", "mixed_lr")
            system = adapter.assemble(mesh, problem, problem.boundary)
            u = adapter.solve(system)
            rng = np.random.default_rng(121 + r)
            v = rng.normal(size=u.shape)
            residual = adapter.cell_residuals(mesh, v, problem, problem.boundary)
            flux = adapter.oriented_face_fluxes(mesh, v)
            expected = cell_balance_from_flux(mesh, flux, problem, 8)
            self.assertLess(float(np.max(np.abs(residual - expected))), 2e-8)

    def test_local_spd_reduced_spd_and_neumann_constant_kernel(self):
        mesh = dual_mesh("kershaw")
        for r in (1, 2):
            adapter = PFRTQuadAdapter(degree=r, spec_hash=SPEC_HASH)
            for pname in ("trig_aniso", "smooth_var"):
                problem = make_problem(pname, "dirichlet")
                diagnostics = adapter.local_mass_diagnostics(mesh, problem)
                self.assertTrue(diagnostics["all_spd"], diagnostics)
            for bname in ("dirichlet", "mixed_lr"):
                problem = make_problem("trig_aniso", bname)
                adapter.assemble(mesh, problem, problem.boundary)
                A = adapter.reduced_operator_dense(mesh, problem, problem.boundary)
                M = adapter.pressure_mass_matrix(mesh, problem, problem.boundary)
                eigenvalues = eigh(A, M, eigvals_only=True)
                self.assertGreater(float(eigenvalues[0]), 1e-8)
                self.assertLess(float(np.max(np.abs(A - A.T))), 1e-11)
            problem = make_problem("trig_aniso", "neumann")
            system = adapter.assemble(mesh, problem, problem.boundary)
            u = adapter.solve(system)
            A = adapter.reduced_operator_dense(mesh, problem, problem.boundary)
            M = adapter.pressure_mass_matrix(mesh, problem, problem.boundary)
            eigenvalues = eigh(A, M, eigvals_only=True)
            zero_count = int(np.sum(eigenvalues <= 1e-8 * max(1.0, eigenvalues[-1])))
            self.assertEqual(zero_count, 1)
            self.assertGreater(float(eigenvalues[1]), 1e-8)
            self.assertLess(float(abs(adapter._last_ctx["gvec"] @ u)), 2e-8)

    def test_internal_moment_coordinates_and_high_order_modes_are_active(self):
        mesh = dual_mesh("kershaw")
        r = 2
        adapter = PFRTQuadAdapter(degree=r, spec_hash=SPEC_HASH)
        problem = make_problem("poly2_aniso", "dirichlet")
        system = adapter.assemble(mesh, problem, problem.boundary)
        u = adapter.solve(system)
        A = adapter.reduced_operator_dense(mesh, problem, problem.boundary)
        M = adapter.pressure_mass_matrix(mesh, problem, problem.boundary)
        nq = (r + 1) ** 2
        # mu_K = M_K a_K is an invertible internal-moment coordinate map.
        for cid in range(mesh.n_cells):
            block = M[cid * nq:(cid + 1) * nq, cid * nq:(cid + 1) * nq]
            self.assertGreater(float(np.linalg.eigvalsh(block)[0]), 1e-10)
        # Every pressure basis mode, including all high-order modes, enters A.
        diagonal = np.diag(A)
        self.assertGreater(float(np.min(diagonal)), 1e-9)

        base_error = adapter.flux_l2_error(mesh, u, problem, problem.boundary)
        u_bad = u.copy()
        u_bad[nq - 1] += 1e-2  # xi^2 eta^2 on the corner-owned dual cell
        mutated_error = adapter.flux_l2_error(mesh, u_bad, problem, problem.boundary)
        self.assertLess(base_error, 2e-9)
        self.assertGreater(mutated_error, 1e-5)
        self.assertGreater(mutated_error, 100 * max(base_error, 1e-16))

        flux = adapter.oriented_face_fluxes(mesh, u)
        boundary_face = next(face.id for face in mesh.faces if face.is_boundary)
        flux_bad = flux.copy()
        flux_bad[boundary_face] *= -1.0
        base_balance = cell_balance_from_flux(mesh, flux, problem, 8)
        bad_balance = cell_balance_from_flux(mesh, flux_bad, problem, 8)
        self.assertLess(float(np.max(np.abs(base_balance))), 2e-8)
        self.assertGreater(float(np.max(np.abs(bad_balance))), 1e-6)


if __name__ == "__main__":
    unittest.main()
