"""Geometry and mixed RT/FVE regression tests for pf-rt-polygon-macro-v1.

Pre-registered red rows (spec sections 7.3 and 7.6):
- r=1 quadratic-pressure flux exactness is not achievable with macro P1(K)
  pressure: the exact flux is macro-feasible but not stationary.  The
  pre-registered assertion is kept as an explicit ``expectedFailure`` test and
  the observed red behaviour is also asserted non-vacuously.
- diagnostic poly1 exactness (u in P1(K)) and the conforming fine RT check
  separate implementation correctness from the macro pressure-space restriction.
"""

import inspect
import unittest

import numpy as np
import sympy as sp
from scipy.linalg import eigh, eigvalsh

from fvm_research import make_problem, testkit
from fvm_research.adapters import PFRTQuadAdapter, PFRTTriAdapter
from fvm_research.adapters.pf_rt_polygon_macro import (
    PFRTPolygonMacroAdapter,
    quadrature_sensitivity_adapter,
)
from fvm_research.dual_meshes import centroid_dual_quad_mesh
from fvm_research.polygon_meshes import (
    hanging_polygon_mesh,
    mesh_quality,
    nonconvex_l_hanging_mesh,
    voronoi_mixed_mesh,
)
from fvm_research.problems import ProblemCase, boundary_condition

BOUNDARIES = ("dirichlet", "neumann", "mixed_lr", "mixed_bl")


def _harness_identity_explicit(adapter, mesh, u, problem):
    """testkit balance identity evaluated with the matching flux context."""
    residual = np.asarray(
        adapter.cell_residuals(mesh, u, problem, problem.boundary), dtype=float
    )
    flux = np.asarray(
        adapter.oriented_face_fluxes(mesh, u, problem, problem.boundary), dtype=float
    )
    expected = testkit.cell_balance_from_flux(mesh, flux, problem, min_degree=8)
    return float(np.max(np.abs(residual - expected)))


def _make_poly1_problem(kind="iso"):
    """Diagnostic-only problem with linear exact u (u in P1(K))."""
    X, Y = sp.symbols("x y", real=True)
    u = sp.Rational(3, 10) + sp.Rational(11, 10) * X - sp.Rational(7, 10) * Y
    if kind == "iso":
        lam = 2 * sp.eye(2)
    else:
        lam = sp.Matrix(
            [[sp.Rational(5, 2), sp.Rational(7, 10)], [sp.Rational(7, 10), sp.Integer(1)]]
        )
    grad = sp.Matrix([sp.diff(u, X), sp.diff(u, Y)])
    q = -lam * grad
    f = sp.simplify(sp.diff(q[0], X) + sp.diff(q[1], Y))

    def scalar(expr):
        fn = sp.lambdify((X, Y), expr, modules="numpy")
        return lambda x: float(fn(float(np.asarray(x)[0]), float(np.asarray(x)[1])))

    def vector(expr):
        f0 = sp.lambdify((X, Y), expr[0], modules="numpy")
        f1 = sp.lambdify((X, Y), expr[1], modules="numpy")
        return lambda x: np.array(
            [float(f0(float(np.asarray(x)[0]), float(np.asarray(x)[1]))),
             float(f1(float(np.asarray(x)[0]), float(np.asarray(x)[1])))]
        )

    def matrix(expr):
        fn = sp.lambdify((X, Y), expr, modules="numpy")
        return lambda x: np.asarray(
            fn(float(np.asarray(x)[0]), float(np.asarray(x)[1])), dtype=float
        ).reshape(2, 2)

    return ProblemCase(
        name=f"diag_poly1_{kind}",
        tensor_class="C1" if kind == "iso" else "C2",
        degree=1,
        u=scalar(u),
        grad_u=vector(grad),
        flux=vector(q),
        source=scalar(f),
        tensor=matrix(lam),
        boundary=boundary_condition("dirichlet"),
        sympy_u=u,
        sympy_lambda=lam,
    )


class TestPolygonMeshes(unittest.TestCase):
    def test_hanging_mesh_retains_collinear_t_junction_vertices(self):
        mesh = hanging_polygon_mesh(0)
        self.assertEqual(mesh.family, "hanging")
        self.assertEqual(mesh.n_cells, 10)
        self.assertIn(5, [len(cell) for cell in mesh.cells])
        quality = mesh_quality(mesh)
        self.assertGreater(quality["n_collinear_vertices"], 0)
        self.assertGreater(quality["n_true_hanging_nodes"], 0)
        self.assertAlmostEqual(mesh.diagnostics["total_area"], 1.0, places=13)
        for face in mesh.faces:
            self.assertLessEqual(len(face.cells), 2)
            if len(face.cells) == 2:
                self.assertEqual(face.cells[0][1] + face.cells[1][1], 0)

    def test_nonconvex_l_cell_has_collinear_hanging_node(self):
        mesh = nonconvex_l_hanging_mesh()
        self.assertEqual(mesh.n_cells, 3)
        self.assertEqual(sorted(len(cell) for cell in mesh.cells), [4, 4, 7])
        concave = next(cell for cell in mesh.cells if len(cell) == 7)
        vertices = mesh.vertices[list(concave)]
        crosses = []
        for i in range(len(vertices)):
            a, b, c = vertices[i - 1], vertices[i], vertices[(i + 1) % len(vertices)]
            d0, d1 = b - a, c - b
            crosses.append(float(d0[0] * d1[1] - d0[1] * d1[0]))
        self.assertTrue(any(value < -1e-14 for value in crosses))
        self.assertTrue(any(abs(value) < 1e-14 for value in crosses))
        quality = mesh_quality(mesh)
        self.assertGreater(quality["n_true_hanging_nodes"], 0)

    def test_voronoi_family_has_mixed_edge_counts_and_grading_is_retained(self):
        mixed = voronoi_mixed_mesh(0)
        self.assertGreaterEqual(len(set(len(cell) for cell in mixed.cells)), 2)
        self.assertAlmostEqual(mixed.diagnostics["total_area"], 1.0, places=12)
        graded = hanging_polygon_mesh(2, graded=True)
        regular = hanging_polygon_mesh(2, graded=False)
        self.assertEqual(graded.cells, regular.cells)
        self.assertGreater(
            mesh_quality(graded)["max_edge_length_ratio"],
            mesh_quality(regular)["max_edge_length_ratio"],
        )
        self.assertGreater(
            mesh_quality(graded)["max_diameter2_over_area"],
            mesh_quality(regular)["max_diameter2_over_area"],
        )

    def test_voronoi_level3_builds_after_fixed_identity_canonicalization(self):
        # Fixed 12-decimal vertex-identity key merges numerically identical clip
        # intersections (agreement ~1e-16); levels 0-2 are unchanged and level 3
        # has 1154 unique vertices instead of the old 1156.
        expected = [(9, 20), (36, 74), (144, 290), (576, 1154)]
        for level, (n_cells, n_vertices) in enumerate(expected):
            mesh = voronoi_mixed_mesh(level)
            self.assertEqual(mesh.family, "voronoi_mixed")
            self.assertEqual(mesh.n_cells, n_cells)
            self.assertEqual(mesh.n_vertices, n_vertices)
            self.assertAlmostEqual(mesh.diagnostics["total_area"], 1.0, places=11)
            self.assertGreaterEqual(len(set(len(cell) for cell in mesh.cells)), 2)
            boundary_length = sum(face.length for face in mesh.faces if face.is_boundary)
            self.assertAlmostEqual(boundary_length, 4.0, places=11)
            for face in mesh.faces:
                self.assertLessEqual(len(face.cells), 2)
                if len(face.cells) == 2:
                    self.assertEqual(face.cells[0][1] + face.cells[1][1], 0)


class TestPFRTPolygonMacro(unittest.TestCase):
    def test_auxiliary_triangulation_transfer_topology_and_incidence(self):
        mesh = nonconvex_l_hanging_mesh()
        adapter = PFRTPolygonMacroAdapter(degree=2)
        aux = adapter.auxiliary(mesh)
        fine = aux["mesh"]
        self.assertEqual(fine.n_cells, 9)
        self.assertAlmostEqual(fine.diagnostics["total_area"], 1.0, places=13)
        self.assertGreater(aux["quality"]["min_detJ"], 0.0)
        self.assertTrue(aux["audit"]["all_checks_pass"])
        self.assertEqual(aux["audit"]["n_original_faces_matched"], mesh.n_faces)
        self.assertEqual(aux["audit"]["n_auxiliary_internal_faces"], 6)
        self.assertEqual(aux["audit"]["min_auxiliary_triangles_per_macro"], 2)
        self.assertEqual(aux["audit"]["max_auxiliary_triangles_per_macro"], 5)
        self.assertEqual(aux["macro_face_to_fine"].shape, (mesh.n_faces,))
        ref = adapter.fine._reference()
        nq = ref["nq"]
        xi = np.array([[0.2, 0.3], [0.1, 0.6]])
        chi_ref = adapter.fine._chi_values(ref, xi)
        for fine_cid in range(fine.n_cells):
            macro_cid = int(aux["fine_to_macro"][fine_cid])
            geom = adapter.fine._mesh_geom(fine)["cells"][fine_cid]
            points = geom["v0"] + xi @ geom["J"].T
            center, scale = aux["pressure_geometry"][macro_cid]
            z = (points - center) / scale
            chi_macro = np.array([[p[0] ** a * p[1] ** b for a, b in ref["Qmons"]] for p in z])
            block = aux["T"][fine_cid * nq:(fine_cid + 1) * nq,
                             macro_cid * nq:(macro_cid + 1) * nq].toarray()
            np.testing.assert_allclose(chi_ref @ block, chi_macro, rtol=2e-13, atol=2e-13)
        # Incidence diagnostic works from the auxiliary geometry alone and is non-vacuous.
        incidence = adapter.constant_mode_incidence(mesh)
        self.assertTrue(incidence["nonvacuous"])
        self.assertEqual(incidence["n_missing_expected"], 0)
        self.assertEqual(
            incidence["n_original_entries_checked"], incidence["n_expected_original_entries"]
        )
        self.assertLess(incidence["auxiliary_max"], 2e-13)
        self.assertLess(incidence["original_max"], 2e-13)
        # Once assembled, the cached B is exactly B_fine T.
        problem = make_problem("poly2_iso", "dirichlet")
        system = adapter.assemble(mesh, problem, problem.boundary)
        fctx = adapter._last_ctx["fine_ctx"]
        diff = (fctx["B"] @ aux["T"] - aux["B"]).toarray()
        self.assertEqual(float(np.max(np.abs(diff))), 0.0)
        self.assertEqual(int(system.dof_map["auxiliary_triangle_rule_degree"]), 10)
        self.assertFalse(bool(system.dof_map["quadrature_diagnostic_path"]))

    def test_exactness_r2_and_poly1_diagnostic_and_r1_red_behavior(self):
        mesh = nonconvex_l_hanging_mesh()
        for r in (1, 2):
            adapter = PFRTPolygonMacroAdapter(degree=r)
            for problem_name in ("poly2_iso", "poly2_aniso"):
                for boundary in BOUNDARIES:
                    problem = make_problem(problem_name, boundary)
                    system = adapter.assemble(mesh, problem, problem.boundary)
                    u = adapter.solve(system)
                    flux_err = adapter.flux_l2_error(mesh, u, problem, problem.boundary)
                    pres_err = adapter.pressure_l2_error(mesh, u, problem, problem.boundary)
                    cell_res, global_res = adapter.conservation_residual(
                        mesh, u, problem, problem.boundary
                    )
                    self.assertLess(cell_res, 2e-8)
                    self.assertLess(abs(global_res), 2e-8)
                    self.assertEqual(testkit.check_symmetry(system), 0.0)
                    self.assertLess(
                        _harness_identity_explicit(adapter, mesh, u, problem), 2e-12
                    )
                    if r == 2:
                        self.assertLess(flux_err, 2e-8)
                        self.assertLess(pres_err, 2e-8)
                    else:
                        # Pre-registered red row: recorded explicitly, not hidden.
                        self.assertGreater(flux_err, 1e-2)
                        self.assertGreater(pres_err, 1e-7)
            # Diagnostic poly1: linear u in P1(K) => exact for both r (implementation check).
            for kind in ("iso", "aniso"):
                base = _make_poly1_problem(kind)
                for boundary in BOUNDARIES:
                    problem = base.with_boundary(boundary)
                    system = adapter.assemble(mesh, problem, problem.boundary)
                    u = adapter.solve(system)
                    flux_err = adapter.flux_l2_error(mesh, u, problem, problem.boundary)
                    pres_err = adapter.pressure_l2_error(mesh, u, problem, problem.boundary)
                    self.assertLess(flux_err, 2e-8)
                    self.assertLess(pres_err, 2e-8)
                    cell_res, global_res = adapter.conservation_residual(
                        mesh, u, problem, problem.boundary
                    )
                    self.assertLess(cell_res, 2e-8)
                    self.assertLess(abs(global_res), 2e-8)
                    self.assertLess(
                        _harness_identity_explicit(adapter, mesh, u, problem), 2e-12
                    )
            del adapter

    def test_pressure_h1_error_definition_and_r2_exactness(self):
        mesh = nonconvex_l_hanging_mesh()
        problem = make_problem("poly2_iso", "dirichlet")
        adapter = PFRTPolygonMacroAdapter(degree=2)
        system = adapter.assemble(mesh, problem, problem.boundary)
        u = adapter.solve(system)
        l2 = adapter.pressure_l2_error(mesh, u, problem, problem.boundary)
        h1, h1_semi = adapter.pressure_h1_errors(mesh, u, problem, problem.boundary)
        self.assertLess(l2, 2e-8)
        self.assertLess(h1, 2e-8)
        self.assertGreaterEqual(h1 + 1e-15, l2)
        self.assertGreaterEqual(h1 + 1e-15, h1_semi)
        self.assertAlmostEqual(h1 * h1, l2 * l2 + h1_semi * h1_semi, places=28)

        # r=1 with quadratic pressure is not exact; the H1 error must be
        # nonzero and dominate the L2 projection error, so the check is not vacuous.
        adapter_r1 = PFRTPolygonMacroAdapter(degree=1)
        system_r1 = adapter_r1.assemble(mesh, problem, problem.boundary)
        u_r1 = adapter_r1.solve(system_r1)
        l2_r1 = adapter_r1.pressure_l2_error(mesh, u_r1, problem, problem.boundary)
        h1_r1, h1_semi_r1 = adapter_r1.pressure_h1_errors(
            mesh, u_r1, problem, problem.boundary
        )
        self.assertGreater(l2_r1, 1e-2)
        self.assertGreater(h1_r1, l2_r1)
        self.assertGreater(h1_semi_r1, 1e-2)

    @unittest.expectedFailure
    def test_pre_registered_r1_quadratic_flux_exactness_red(self):
        """Spec section 7.3 requires r=1 poly2 flux exactness; macro P1 cannot deliver it.

        Kept as an explicit expected failure so the pre-registered target remains
        visible; converting it to a pass is not permitted by retuning.
        """
        mesh = nonconvex_l_hanging_mesh()
        adapter = PFRTPolygonMacroAdapter(degree=1)
        for problem_name in ("poly2_iso", "poly2_aniso"):
            for boundary in BOUNDARIES:
                problem = make_problem(problem_name, boundary)
                system = adapter.assemble(mesh, problem, problem.boundary)
                u = adapter.solve(system)
                self.assertLess(
                    adapter.flux_l2_error(mesh, u, problem, problem.boundary), 2e-8
                )

    def test_r1_red_mechanism_macro_feasible_but_not_stationary(self):
        mesh = nonconvex_l_hanging_mesh()
        problem = make_problem("poly2_aniso", "dirichlet")
        adapter = PFRTPolygonMacroAdapter(degree=1)
        system = adapter.assemble(mesh, problem, problem.boundary)
        u = adapter.solve(system)
        ctx = adapter._last_ctx
        fine = ctx["aux"]["mesh"]
        fine_adapter = PFRTTriAdapter(degree=1)
        fine_system = fine_adapter.assemble(fine, problem, problem.boundary)
        u_fine = fine_adapter.solve(fine_system)
        c_exact = fine_adapter._flux_from_pressure(fine_adapter._last_ctx, u_fine)
        # Exact flux satisfies the macro constraints (constant+linear moments).
        constraint_residual = float(np.max(np.abs(ctx["B"].T @ c_exact - ctx["f_r"])))
        self.assertLess(constraint_residual, 1e-10)
        # ... but it is not the minimiser of the macro constrained energy.
        flux = adapter._flux_from_pressure(ctx, u)
        self.assertGreater(float(np.max(np.abs(flux - c_exact))), 1e-2)
        self.assertGreater(adapter.flux_l2_error(mesh, u, problem, problem.boundary), 1e-2)
        self.assertGreater(adapter.pressure_l2_error(mesh, u, problem, problem.boundary), 1e-7)

    def test_conservation_arbitrary_state_incidence_and_red_mutation(self):
        mesh = nonconvex_l_hanging_mesh()
        for r in (1, 2):
            adapter = PFRTPolygonMacroAdapter(degree=r)
            problem = make_problem("poly2_aniso", "dirichlet")
            system = adapter.assemble(mesh, problem, problem.boundary)
            u = adapter.solve(system)
            cell_res, global_res = adapter.conservation_residual(
                mesh, u, problem, problem.boundary
            )
            self.assertLess(cell_res, 2e-8)
            self.assertLess(abs(global_res), 2e-8)
            incidence = adapter.constant_mode_incidence(mesh)
            self.assertTrue(incidence["nonvacuous"])
            self.assertLess(incidence["auxiliary_max"], 2e-13)
            self.assertLess(incidence["original_max"], 2e-13)
            rng = np.random.default_rng(100 + r)
            random_u = rng.normal(size=u.shape)
            res = adapter.cell_residuals(mesh, random_u, problem, problem.boundary)
            flux = adapter.oriented_face_fluxes(mesh, random_u, problem, problem.boundary)
            expected = testkit.cell_balance_from_flux(mesh, flux, problem, 8)
            self.assertLess(float(np.max(np.abs(res - expected))), 2e-12)
            ctx = adapter._last_ctx
            assembled = adapter._assembled_cell_sources(ctx)
            assembled_balance = np.array(
                [
                    sum(sign * flux[fid] for fid, sign in cf) - assembled[cid]
                    for cid, cf in enumerate(mesh.cell_faces)
                ]
            )
            self.assertLess(float(np.max(np.abs(res - assembled_balance))), 2e-12)
            # Auxiliary internal faces cancel in the macro balance.
            c = adapter._flux_from_pressure(ctx, random_u)
            fine = ctx["aux"]["mesh"]
            fine_flux = np.array([c[fid * (r + 1)] for fid in range(fine.n_faces)])
            contribution = np.zeros(fine.n_faces)
            for cf in fine.cell_faces:
                for fid, sign in cf:
                    contribution[fid] += sign * fine_flux[fid]
            internal = ctx["aux"]["fine_to_macro_face"] < 0
            self.assertLess(float(np.max(np.abs(contribution[internal]))), 1e-12)
        # Red mutation: flip one original boundary flux sign.
        adapter = PFRTPolygonMacroAdapter(degree=2)
        problem = make_problem("poly2_aniso", "dirichlet")
        system = adapter.assemble(mesh, problem, problem.boundary)
        u = adapter.solve(system)
        flux = adapter.oriented_face_fluxes(mesh, u, problem, problem.boundary)
        fid = next(face.id for face in mesh.faces if face.is_boundary)
        flux_bad = flux.copy()
        flux_bad[fid] = -flux_bad[fid]
        base = testkit.cell_balance_from_flux(mesh, flux, problem, 8)
        mutated = testkit.cell_balance_from_flux(mesh, flux_bad, problem, 8)
        self.assertLess(float(np.max(np.abs(base))), 2e-8)
        self.assertGreater(float(np.max(np.abs(mutated))), 1e-6)

    def test_source_quadrature_convention_assembled_load_vs_testkit_default(self):
        mesh = nonconvex_l_hanging_mesh()
        adapter = PFRTPolygonMacroAdapter(degree=2)
        problem = make_problem("trig_aniso", "dirichlet")
        system = adapter.assemble(mesh, problem, problem.boundary)
        u = adapter.solve(system)
        ctx = adapter._last_ctx
        cell_res, global_res = adapter.conservation_residual(
            mesh, u, problem, problem.boundary
        )
        # Macro balance uses the assembled load (constant row of f_macro), so it
        # holds to solver precision even for a nonpolynomial source.
        self.assertLess(cell_res, 1e-9)
        self.assertLess(abs(global_res), 1e-9)
        assembled = adapter._assembled_cell_sources(ctx)
        polygon8 = testkit.cell_source_integrals(mesh, problem, min_degree=8)
        gap = float(np.max(np.abs(assembled - polygon8)))
        self.assertGreater(gap, 1e-6)
        harness = testkit.check_balance_identity(mesh, adapter, u, problem)
        self.assertAlmostEqual(harness, gap, delta=1e-9)
        self.assertLess(cell_res, gap)

    def test_spd_neumann_kernel_pressure_gram_and_internal_activity(self):
        mesh = nonconvex_l_hanging_mesh()
        for r in (1, 2):
            adapter = PFRTPolygonMacroAdapter(degree=r)
            for boundary in ("dirichlet", "mixed_lr", "neumann"):
                problem = make_problem("trig_aniso", boundary)
                system = adapter.assemble(mesh, problem, problem.boundary)
                u = adapter.solve(system)
                ctx = adapter._last_ctx
                w_flux = eigvalsh(ctx["W_ff"].toarray())
                self.assertGreater(float(w_flux[0]), 1e-10)
                self.assertEqual(int(np.sum(w_flux < 0.0)), 0)
                A = adapter.reduced_operator_dense(mesh, problem, problem.boundary)
                M = adapter.pressure_mass_matrix(mesh, problem, problem.boundary)
                eigenvalues, eigenvectors = eigh(A, M)
                self.assertLess(float(np.max(np.abs(A - A.T))), 1e-12)
                self.assertLess(float(np.max(np.abs(M - M.T))), 1e-12)
                self.assertGreater(float(eigvalsh(M)[0]), 0.0)
                nq = ctx["nq"]
                for cid in range(mesh.n_cells):
                    sl = slice(cid * nq, (cid + 1) * nq)
                    self.assertGreater(float(eigvalsh(M[sl, sl])[0]), 0.0)
                T = adapter.auxiliary(mesh)["T"].toarray()
                self.assertEqual(int(np.linalg.matrix_rank(T)), T.shape[1])
                if boundary == "neumann":
                    self.assertEqual(int(np.sum(eigenvalues <= 1e-8 * max(1.0, eigenvalues[-1]))), 1)
                    self.assertGreater(float(eigenvalues[1]), 1e-8)
                    null = adapter.constant_pressure_vector(mesh)
                    self.assertLess(
                        float(np.linalg.norm(A @ null) / max(1.0, np.linalg.norm(A))), 2e-10
                    )
                    v0 = eigenvectors[:, 0]
                    cosine = abs(float(np.dot(v0, null))) / (
                        float(np.linalg.norm(v0)) * float(np.linalg.norm(null))
                    )
                    self.assertGreater(cosine, 1.0 - 1e-9)
                    self.assertLess(abs(float(ctx["gvec"] @ u)), 2e-10)
                else:
                    self.assertGreater(float(eigenvalues[0]), 1e-8)
            # Highest-mode pressure perturbation changes flux and destroys r=2 exactness.
            problem = make_problem("poly2_aniso", "dirichlet")
            system = adapter.assemble(mesh, problem, problem.boundary)
            u = adapter.solve(system)
            ctx = adapter._last_ctx
            nq = ctx["nq"]
            perturbed = u.copy()
            perturbed[(mesh.n_cells - 1) * nq + (nq - 1)] += 1e-2
            base_flux = adapter.flux_l2_error(mesh, u, problem, problem.boundary)
            changed_flux = adapter.flux_l2_error(mesh, perturbed, problem, problem.boundary)
            base_face = adapter.oriented_face_fluxes(mesh, u, problem, problem.boundary)
            changed_face = adapter.oriented_face_fluxes(mesh, perturbed, problem, problem.boundary)
            self.assertGreater(float(np.linalg.norm(changed_face - base_face)), 1e-8)
            self.assertGreater(changed_flux, 1e-8 if r == 2 else 0.0)
            if r == 2:
                self.assertLess(base_flux, 2e-8)
                self.assertGreater(changed_flux, 1e-6)

    def test_claim_constructor_parameter_free_and_diagnostic_helper(self):
        signature = inspect.signature(PFRTPolygonMacroAdapter.__init__)
        self.assertEqual(
            [p.name for p in signature.parameters.values() if p.name != "self"],
            ["degree", "spec_hash"],
        )
        with self.assertRaises(TypeError):
            PFRTPolygonMacroAdapter(degree=1, quadrature_extra=4)
        for r in (1, 2):
            default = PFRTPolygonMacroAdapter(degree=r)
            diagnostic = quadrature_sensitivity_adapter(r)
            self.assertEqual(default.fine._rule_degree(), max(10, 2 * r + 6))
            self.assertEqual(diagnostic.fine._rule_degree(), max(10, 2 * r + 6) + 4)
        mesh = nonconvex_l_hanging_mesh()
        problem = make_problem("trig_aniso", "dirichlet")
        locked = PFRTPolygonMacroAdapter(degree=2)
        system_locked = locked.assemble(mesh, problem, problem.boundary)
        u_locked = locked.solve(system_locked)
        self.assertFalse(bool(system_locked.dof_map["quadrature_diagnostic_path"]))
        self.assertEqual(int(system_locked.dof_map["auxiliary_triangle_rule_degree"]), 10)
        diagnostic = quadrature_sensitivity_adapter(2)
        system_diag = diagnostic.assemble(mesh, problem, problem.boundary)
        u_diag = diagnostic.solve(system_diag)
        self.assertTrue(bool(system_diag.dof_map["quadrature_diagnostic_path"]))
        self.assertEqual(int(system_diag.dof_map["auxiliary_triangle_rule_degree"]), 14)
        face_locked = locked.oriented_face_fluxes(mesh, u_locked, problem, problem.boundary)
        face_diag = locked.oriented_face_fluxes(mesh, u_diag, problem, problem.boundary)
        self.assertGreater(float(np.max(np.abs(face_locked - face_diag))), 1e-10)
        # Default scheme is unaffected by creating/using the diagnostic path.
        again = PFRTPolygonMacroAdapter(degree=2)
        u_again = again.solve(again.assemble(mesh, problem, problem.boundary))
        self.assertEqual(float(np.max(np.abs(u_again - u_locked))), 0.0)
        # Polynomial control: both rules integrate polynomial data accurately.
        poly_problem = make_problem("poly2_aniso", "dirichlet")
        l2 = PFRTPolygonMacroAdapter(degree=2)
        u_poly = l2.solve(l2.assemble(mesh, poly_problem, poly_problem.boundary))
        d2 = quadrature_sensitivity_adapter(2)
        u_poly_diag = d2.solve(d2.assemble(mesh, poly_problem, poly_problem.boundary))
        self.assertLess(float(np.max(np.abs(u_poly - u_poly_diag))), 1e-11)

    def test_stale_and_ambiguous_context_handling(self):
        mesh = nonconvex_l_hanging_mesh()
        adapter = PFRTPolygonMacroAdapter(degree=1)
        problem_d = make_problem("poly2_aniso", "dirichlet")
        problem_m = make_problem("poly2_aniso", "mixed_lr")
        system_d = adapter.assemble(mesh, problem_d, problem_d.boundary)
        u_d = adapter.solve(system_d)
        system_m = adapter.assemble(mesh, problem_m, problem_m.boundary)
        u_m = adapter.solve(system_m)
        # solve(system) must use the passed system, not the last assembled context.
        u_d_again = adapter.solve(system_d)
        self.assertEqual(float(np.max(np.abs(u_d_again - u_d))), 0.0)
        # Residual helpers use the matching Dirichlet context even after mixed assembly.
        residual = adapter.cell_residuals(mesh, u_d, problem_d, problem_d.boundary)
        self.assertLess(float(np.max(np.abs(residual))), 2e-8)
        flux_explicit = adapter.oriented_face_fluxes(
            mesh, u_d, problem_d, problem_d.boundary
        )
        self.assertLess(testkit.check_balance_identity(mesh, adapter, u_d, problem_d), 2e-12)
        # Solved dofs resolve to their own cached case; arbitrary dofs are rejected.
        flux_auto = adapter.oriented_face_fluxes(mesh, u_d)
        self.assertEqual(float(np.max(np.abs(flux_auto - flux_explicit))), 0.0)
        rng = np.random.default_rng(7)
        with self.assertRaises(RuntimeError):
            adapter.oriented_face_fluxes(mesh, rng.normal(size=u_d.shape))
        # Solving the mixed case must not change the Direction solution.
        u_d_again = adapter.solve(system_d)
        self.assertEqual(float(np.max(np.abs(u_d_again - u_d))), 0.0)
        self.assertGreater(float(np.max(np.abs(u_m - u_d))), 1e-8)

    def test_ambiguous_identical_solution_contexts_are_rejected(self):
        # For r=1 poly1 exact linear pressure, dirichlet/mixed_lr/mixed_bl have
        # identical solved macro pressure vectors but different boundary tags.
        # Context-free flux selection must reject this ambiguity rather than
        # guessing, while explicit problem/boundary calls remain exact.
        mesh = nonconvex_l_hanging_mesh()
        adapter = PFRTPolygonMacroAdapter(degree=1)
        base = _make_poly1_problem("iso")
        problems = {boundary: base.with_boundary(boundary) for boundary in BOUNDARIES}
        solutions = {}
        for boundary, problem in problems.items():
            system = adapter.assemble(mesh, problem, problem.boundary)
            solutions[boundary] = adapter.solve(system)
        self.assertLess(
            float(np.max(np.abs(solutions["dirichlet"] - solutions["mixed_lr"]))), 1e-12
        )
        self.assertLess(
            float(np.max(np.abs(solutions["dirichlet"] - solutions["mixed_bl"]))), 1e-12
        )
        with self.assertRaises(RuntimeError):
            adapter.oriented_face_fluxes(mesh, solutions["dirichlet"])
        with self.assertRaises(RuntimeError):
            testkit.check_balance_identity(
                mesh, adapter, solutions["dirichlet"], problems["dirichlet"]
            )
        for boundary in ("dirichlet", "mixed_lr", "mixed_bl"):
            flux = adapter.oriented_face_fluxes(
                mesh, solutions[boundary], problems[boundary], problems[boundary].boundary
            )
            self.assertTrue(bool(np.all(np.isfinite(flux))))
            self.assertLess(
                _harness_identity_explicit(
                    adapter, mesh, solutions[boundary], problems[boundary]
                ),
                2e-12,
            )
        # A single-context adapter still supports the harness helper directly.
        fresh = PFRTPolygonMacroAdapter(degree=1)
        system = fresh.assemble(mesh, problems["dirichlet"], problems["dirichlet"].boundary)
        u = fresh.solve(system)
        self.assertLess(
            testkit.check_balance_identity(mesh, fresh, u, problems["dirichlet"]), 2e-12
        )

    def test_old_adapters_reject_nonconforming_input_as_scope_controls(self):
        for mesh in (
            nonconvex_l_hanging_mesh(),
            hanging_polygon_mesh(0),
            voronoi_mixed_mesh(0),
        ):
            problem = make_problem("poly2_iso", "dirichlet")
            for adapter in (PFRTTriAdapter(degree=1), PFRTQuadAdapter(degree=1)):
                with self.subTest(mesh=mesh.family, adapter=type(adapter).__name__):
                    with self.assertRaises(ValueError):
                        adapter.assemble(mesh, problem, problem.boundary)
            with self.subTest(mesh=mesh.family, tool="centroid_dual_quad_mesh"):
                with self.assertRaises(ValueError):
                    centroid_dual_quad_mesh(mesh)
        # New macro adapter handles the same nonconforming meshes.
        mesh = nonconvex_l_hanging_mesh()
        problem = make_problem("poly2_iso", "dirichlet")
        for r in (1, 2):
            adapter = PFRTPolygonMacroAdapter(degree=r)
            system = adapter.assemble(mesh, problem, problem.boundary)
            u = adapter.solve(system)
            self.assertEqual(u.shape, (system.dof_map["n_pressure_dofs"],))


if __name__ == "__main__":
    unittest.main()
