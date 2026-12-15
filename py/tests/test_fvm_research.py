"""Tests for the common problem contract harness (M1).

Run with:  python -m unittest tests.test_fvm_research -v
"""

import unittest
import tempfile
from pathlib import Path
import math

import numpy as np
import scipy.sparse as sp

from fvm_research import (
    BOUNDARY_CASES,
    CONTRACT_ID,
    LEVELS,
    MESH_FAMILIES,
    PROBLEM_IDS,
    SchemeAdapter,
    EnergyCapability,
    CellMomentCapability,
    contract_hash,
    contract_manifest,
    expected_orders,
    make_problem,
    mesh_family,
    mesh_families,
    problem_cases,
    boundary_condition,
)
from fvm_research.contract import CONTRACT_SHA256
from fvm_research.meshes import Face
from fvm_research.problems import ProblemCase, BoundaryCondition
from fvm_research.schemes import DiscreteSystem
from fvm_research.quadrature import (
    integrate_polygon,
    integrate_edge,
    polygon_area,
    polygon_centroid,
    polygon_quadrature,
    moment_matrix_rank,
    edge_rule,
    triangle_rule,
)
from fvm_research import testkit
from fvm_research.observers import ConvergenceRecord, CsvObserver, JsonLinesObserver


class TestContract(unittest.TestCase):
    def test_manifest_and_hash(self):
        m = contract_manifest()
        self.assertEqual(m["contract_id"], CONTRACT_ID)
        self.assertEqual(m["pde"], "-div(Lambda grad u) = f")
        self.assertEqual(m["flux"], "q = -Lambda grad u")
        self.assertEqual(contract_hash(), contract_hash())
        self.assertEqual(len(contract_hash()), 64)
        self.assertEqual(contract_hash(), CONTRACT_SHA256)
        self.assertEqual(tuple(m["levels"]), LEVELS)
        self.assertEqual(tuple(m["mesh_families"]), MESH_FAMILIES)
        self.assertEqual(tuple(m["problem_ids"]), PROBLEM_IDS)
        self.assertEqual(set(m["boundary_cases"]), set(BOUNDARY_CASES))

    def test_expected_orders(self):
        self.assertEqual(expected_orders(2), {
            "solution_l2": 3.0, "energy_h1": 2.0, "cell_mean": 3.0, "flux_l2": 3.0,
        })
        self.assertEqual(expected_orders(3)["solution_l2"], 4.0)


class TestMeshes(unittest.TestCase):
    def test_all_families_levels(self):
        for name in MESH_FAMILIES:
            fam = mesh_family(name)
            prev_h = None
            for level in LEVELS:
                mesh = fam.generate(level)
                self.assertAlmostEqual(mesh.diagnostics["total_area"], 1.0, places=10)
                self.assertGreater(mesh.diagnostics["min_area"], 0.0)
                self.assertLess(mesh.diagnostics["max_quality_ratio"], 20.0)
                self.assertEqual(mesh.family, name)
                self.assertEqual(mesh.level, level)
                self.assertEqual(
                    mesh.diagnostics["n_cells"],
                    32 * 4 ** level if name == "triangular" else 16 * 4 ** level,
                )
                # boundary faces: 4*n sides with n = 4*2**level
                n_side = 4 * 2 ** level
                self.assertEqual(
                    mesh.diagnostics["n_boundary_faces"], 4 * n_side
                )
                if prev_h is not None:
                    self.assertAlmostEqual(prev_h / mesh.h_max, 2.0, delta=0.35)
                prev_h = mesh.h_max
                # face manifoldness and orientation consistency
                for f in mesh.faces:
                    if f.is_boundary:
                        self.assertEqual(len(f.cells), 1)
                        self.assertIsNotNone(f.boundary_tag)
                    else:
                        self.assertEqual(len(f.cells), 2)
                        (c1, s1), (c2, s2) = f.cells
                        self.assertNotEqual(c1, c2)
                        self.assertEqual(s1, -s2)
                    self.assertAlmostEqual(np.linalg.norm(f.normal), 1.0, places=12)
                # every cell face entry references exactly this mesh
                for cid, cf in enumerate(mesh.cell_faces):
                    for fid, sign in cf:
                        f = mesh.faces[fid]
                        self.assertIn((cid, sign), f.cells)
                # boundary tags tile each side of the unit square
                for side in ("left", "right", "bottom", "top"):
                    length = sum(f.length for f in mesh.boundary_faces(side))
                    self.assertAlmostEqual(length, 1.0, places=9)

    def test_outward_normal(self):
        for name in ("kershaw", "sine"):
            mesh = mesh_family(name).generate(1)
            for f in mesh.boundary_faces("right"):
                n = f.boundary_outward_normal
                self.assertAlmostEqual(n[0], 1.0, places=9)
                self.assertAlmostEqual(n[1], 0.0, places=9)
            for f in mesh.boundary_faces("bottom"):
                n = f.boundary_outward_normal
                self.assertAlmostEqual(n[1], -1.0, places=9)
                self.assertAlmostEqual(n[0], 0.0, places=9)

    def test_interior_faces_opposite_signs_cancel(self):
        mesh = mesh_family("kershaw").generate(1)
        # synthetic shared flux: interior faces cancel identically in cell sums
        rng = np.random.default_rng(0)
        flux = rng.normal(size=mesh.n_faces)
        cell_sum = np.zeros(mesh.n_cells)
        for cid, cf in enumerate(mesh.cell_faces):
            for fid, sign in cf:
                cell_sum[cid] += sign * flux[fid]
        total = sum(
            float(f.cells[0][1]) * flux[f.id]
            for f in mesh.faces
            if f.is_boundary
        )
        self.assertAlmostEqual(float(np.sum(cell_sum)), total, places=12)


class TestQuadrature(unittest.TestCase):
    def test_triangle_rule_exactness(self):
        tri = np.array([[0.0, 0.0], [1.0, 0.0], [0.0, 1.0]])
        for deg in range(0, 9):
            for a in range(deg + 1):
                b = deg - a
                expected = (math.factorial(a) * math.factorial(b)
                            / math.factorial(a + b + 2))
                got = integrate_polygon(
                    tri, lambda x, a=a, b=b: x[0] ** a * x[1] ** b, min_degree=deg
                )
                self.assertAlmostEqual(got, expected, places=12,
                                       msg=f"monomial x^{a} y^{b} degree {deg}")

    def test_edge_rule_exactness(self):
        a = np.array([0.2, -0.3])
        b = np.array([1.3, 0.5])
        npts = 6
        for k in range(0, 11):
            got = integrate_edge(a, b, lambda x, k=k: (x[0] - a[0]) ** k, n_points=npts)
            # integral of (x-a.x)^k along segment = length*(b.x-a.x)^k/(k+1)
            expected = np.linalg.norm(b - a) * (b[0] - a[0]) ** k / (k + 1)
            self.assertAlmostEqual(got, expected, places=10)

    def test_polygon_area_and_centroid_quadrature(self):
        for name in MESH_FAMILIES:
            mesh = mesh_family(name).generate(1)
            for cid in range(min(8, mesh.n_cells)):
                verts = mesh.cell_vertices(cid)
                area = abs(polygon_area(verts))
                centroid = polygon_centroid(verts)
                self.assertAlmostEqual(
                    integrate_polygon(verts, lambda x: 1.0, min_degree=6), area, places=12
                )
                for c in range(2):
                    got = integrate_polygon(verts, lambda x, c=c: x[c], min_degree=6)
                    self.assertAlmostEqual(got, area * centroid[c], places=11)

    def test_moment_matrix_rank(self):
        for name in MESH_FAMILIES:
            mesh = mesh_family(name).generate(1)
            for degree in (1, 2, 3):
                info = testkit.polynomial_unisolvence_mesh(mesh, degree)
                self.assertTrue(info["all_full"], f"{name} degree {degree}: {info}")
                self.assertEqual(info["expected_per_cell"], (degree + 1) * (degree + 2) // 2)


class TestProblems(unittest.TestCase):
    def test_all_combinations(self):
        cases = problem_cases("dirichlet")
        self.assertEqual(set(cases), set(PROBLEM_IDS))
        for pid in PROBLEM_IDS:
            for bname in BOUNDARY_CASES:
                p = make_problem(pid, bname)
                self.assertEqual(p.boundary.name, bname)
                self.assertEqual(p.name, pid)

    def test_gradient_and_source_consistency(self):
        rng = np.random.default_rng(1)
        pts = rng.uniform(0.1, 0.9, size=(6, 2))
        eps = 1e-5
        for pid in PROBLEM_IDS:
            p = make_problem(pid, "dirichlet")
            for x in pts:
                g_fd = np.array([
                    (p.u(x + [eps, 0]) - p.u(x - [eps, 0])) / (2 * eps),
                    (p.u(x + [0, eps]) - p.u(x - [0, eps])) / (2 * eps),
                ])
                self.assertLess(np.max(np.abs(g_fd - p.grad_u(x))), 1e-6, pid)
                # f = div q with q = -Lambda grad u
                dq_x = (p.flux(x + [eps, 0])[0] - p.flux(x - [eps, 0])[0]) / (2 * eps)
                dq_y = (p.flux(x + [0, eps])[1] - p.flux(x - [0, eps])[1]) / (2 * eps)
                self.assertLess(abs(dq_x + dq_y - p.source(x)), 1e-5, pid)
                # q == -Lambda grad u
                q = -p.tensor(x) @ p.grad_u(x)
                self.assertLess(np.max(np.abs(q - p.flux(x))), 1e-12, pid)

    def test_tensor_spd_uniform(self):
        xs = np.linspace(0.0, 1.0, 11)
        for pid in PROBLEM_IDS:
            p = make_problem(pid)
            emin, emax = np.inf, 0.0
            for x in xs:
                for y in xs:
                    L = p.tensor(np.array([x, y]))
                    self.assertTrue(np.allclose(L, L.T, atol=1e-12), pid)
                    ev = np.linalg.eigvalsh(L)
                    emin = min(emin, ev[0])
                    emax = max(emax, ev[-1])
            self.assertGreater(emin, 0.5, f"{pid}: lambda_min={emin}")
            self.assertLess(emax / emin, 6.0, f"{pid}: condition={emax/emin}")

    def test_boundary_data_and_divergence_theorem(self):
        mesh = mesh_family("kershaw").generate(1)
        for pid in PROBLEM_IDS:
            p = make_problem(pid, "neumann")
            # boundary datum signs: right side outward normal (1,0)
            x = np.array([1.0, 0.37])
            self.assertAlmostEqual(
                p.gN(x, np.array([1.0, 0.0])), float(p.flux(x)[0]), places=12
            )
            self.assertAlmostEqual(p.gD(x), float(p.u(x)), places=12)
            src = testkit.total_source_integral(mesh, p, min_degree=10)
            loads = testkit.neumann_boundary_loads(mesh, p, min_degree=10)
            self.assertAlmostEqual(src - float(np.sum(loads)), 0.0, places=9,
                                   msg=f"{pid} pure-Neumann compatibility")
            ex = testkit.exact_face_flux_integrals(mesh, p, min_degree=10)
            # sum over boundary faces sign * F_exact == total source
            bsum = 0.0
            for f in mesh.faces:
                if f.is_boundary:
                    bsum += float(f.cells[0][1]) * ex[f.id]
            self.assertAlmostEqual(bsum, src, places=9, msg=f"{pid} divergence theorem")

    def test_neumann_loads_only_on_neumann_sides(self):
        mesh = mesh_family("sine").generate(1)
        p = make_problem("trig_aniso", "mixed_lr")
        loads = testkit.neumann_boundary_loads(mesh, p)
        ex = testkit.exact_face_flux_integrals(mesh, p)
        for f in mesh.faces:
            if not f.is_boundary:
                self.assertEqual(loads[f.id], 0.0)
            elif f.boundary_tag in ("left", "right"):
                self.assertEqual(loads[f.id], 0.0)
            else:
                self.assertAlmostEqual(loads[f.id], f.cells[0][1] * ex[f.id], places=10)

    def test_weak_form_neumann_sign(self):
        # Green identity: int Lambda grad u . grad v + int_GammaN g_N v == int f v
        # for every v (pure Neumann partition).
        mesh = mesh_family("triangular").generate(1)
        for pid in PROBLEM_IDS:
            p = make_problem(pid, "neumann")

            def v(x):
                return 1.0 + x[0] ** 2 + 0.5 * x[0] * x[1]

            volume = 0.0
            for cid in range(mesh.n_cells):
                verts = mesh.cell_vertices(cid)
                pts, wts = polygon_quadrature(verts, 8)
                for pt, w in zip(pts, wts):
                    gv = np.array([2.0 * pt[0] + 0.5 * pt[1], 0.5 * pt[0]])
                    volume += w * (
                        float(np.dot(p.tensor(pt) @ p.grad_u(pt), gv))
                        - p.source(pt) * v(pt)
                    )
            loads = testkit.neumann_boundary_loads(mesh, p, min_degree=10)
            bnd = 0.0
            for f in mesh.faces:
                if f.is_boundary:
                    n_out = f.boundary_outward_normal
                    bnd += integrate_edge(
                        mesh.vertices[f.a], mesh.vertices[f.b],
                        lambda x, n=n_out: p.gN(x, n) * v(x), n_points=6,
                    )
            # int Lambda grad u . grad v - int f v + int_GammaN g_N v == 0
            self.assertAlmostEqual(volume + bnd, 0.0, places=8, msg=pid)
            weak = testkit.neumann_weak_form_load(mesh, p, min_degree=10)
            self.assertTrue(np.allclose(weak, -loads))


class TestRateHelpers(unittest.TestCase):
    def test_rates_and_verdict(self):
        hs = [0.4, 0.2, 0.1, 0.05]
        errs = [h ** 3 for h in hs]
        rates = testkit.pairwise_rates(hs, errs)
        for r in rates:
            self.assertAlmostEqual(r, 3.0, places=10)
        self.assertAlmostEqual(testkit.fitted_order(hs, errs), 3.0, places=10)
        verdict = testkit.rate_verdict(
            hs, {"solution_l2": errs}, {"solution_l2": 3.0}, tolerance=0.1
        )
        self.assertEqual(verdict["solution_l2"]["status"], "pass")
        bad = testkit.rate_verdict(
            hs, {"solution_l2": errs}, {"solution_l2": 4.0}, tolerance=0.1
        )
        self.assertEqual(bad["solution_l2"]["status"], "fail")
        missing = testkit.rate_verdict(hs, {}, {"flux_l2": 3.0})
        self.assertEqual(missing["flux_l2"]["status"], "missing")


class MockAdapter(SchemeAdapter, EnergyCapability, CellMomentCapability):
    """Toy adapter for analytic u = 1 + x + 2y, Lambda = I, f = 0.

    DOFs are ``[a, m]``: ``a`` shifts the reconstruction, ``m`` scales the exact
    flux.  Used only to exercise the generic test-kit helpers end to end.
    """

    spec_hash = "mock-adapter-v0"

    def _exact_u(self, points):
        points = np.asarray(points, dtype=float).reshape(-1, 2)
        return 1.0 + points[:, 0] + 2.0 * points[:, 1]

    def assemble(self, mesh, problem, boundary):
        return DiscreteSystem(
            matrix=sp.eye(2, format="csr"),
            rhs=np.zeros(2),
            dof_map={"size": 2},
            spec_hash=self.spec_hash,
            constraint="dirichlet",
        )

    def solve(self, system):
        return np.linalg.solve(system.matrix.toarray(), system.rhs)

    def reconstruct(self, mesh, dofs, points):
        dofs = np.asarray(dofs, dtype=float)
        return self._exact_u(points) + dofs[0]

    def oriented_face_fluxes(self, mesh, dofs):
        dofs = np.asarray(dofs, dtype=float)
        q = -np.array([1.0, 2.0])  # -Lambda grad u
        flux = np.zeros(mesh.n_faces)
        for f in mesh.faces:
            # exact total flux in canonical orientation
            flux[f.id] = f.length * float(np.dot(q, f.normal))
        return (1.0 + dofs[1]) * flux

    def cell_residuals(self, mesh, dofs, problem, boundary):
        dofs = np.asarray(dofs, dtype=float)
        flux = self.oriented_face_fluxes(mesh, dofs)
        out = np.zeros(mesh.n_cells)
        for cid, cf in enumerate(mesh.cell_faces):
            out[cid] = sum(sign * flux[fid] for fid, sign in cf)
        return out  # source of the analytic problem is zero

    def discrete_energy(self, mesh, dofs, problem, boundary):
        a, m = np.asarray(dofs, dtype=float)
        return 0.5 * (a * a + m * m)

    def energy_gradient(self, mesh, dofs, problem, boundary):
        return np.asarray(dofs, dtype=float).copy()

    def dof_inventory(self, mesh):
        return {"cell_mean": 1, "cell_moment": 1, "face": 0}

    def moment_dof_indices(self, mesh):
        return [1]

    def mean_dof_indices(self, mesh):
        return [0]


def _mock_problem():
    bc = BoundaryCondition("dirichlet", dict(BOUNDARY_CASES["dirichlet"]))
    u = lambda x: 1.0 + float(x[0]) + 2.0 * float(x[1])
    grad = lambda x: np.array([1.0, 2.0])
    flux = lambda x: -np.array([1.0, 2.0])
    tensor = lambda x: np.eye(2)
    return ProblemCase(
        name="mock_linear",
        tensor_class="C1",
        degree=1,
        u=u,
        grad_u=grad,
        flux=flux,
        source=lambda x: 0.0,
        tensor=tensor,
        boundary=bc,
    )


class TestTestkitWithMockAdapter(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.mesh = mesh_family("triangular").generate(0)
        cls.adapter = MockAdapter()
        cls.problem = _mock_problem()
        cls.dofs = np.array([0.0, 0.0])

    def test_balance_identity_and_flux(self):
        d = testkit.check_balance_identity(
            self.mesh, self.adapter, self.dofs, self.problem
        )
        self.assertLess(d, 1e-10)
        # perturbed dofs: identity still holds identically (arbitrary DOFs)
        d2 = testkit.check_balance_identity(
            self.mesh, self.adapter, np.array([0.3, 0.7]), self.problem
        )
        self.assertLess(d2, 1e-10)
        flux = self.adapter.oriented_face_fluxes(self.mesh, self.dofs)
        self.assertLess(testkit.face_flux_error(self.mesh, flux, self.problem), 1e-10)
        self.assertLess(
            abs(testkit.global_conservation_defect(self.mesh, flux, self.problem)), 1e-10
        )

    def test_errors_and_symmetry(self):
        self.assertLess(
            testkit.l2_error(self.mesh, self.adapter, self.dofs, self.problem), 1e-10
        )
        cm = testkit.cell_mean_errors(self.mesh, self.adapter, self.dofs, self.problem)
        self.assertLess(np.max(np.abs(cm)), 1e-10)
        sys_ = self.adapter.assemble(self.mesh, self.problem, self.problem.boundary)
        self.assertEqual(testkit.check_symmetry(sys_), 0.0)
        info = testkit.check_energy_gradient(
            self.adapter, self.mesh, np.array([0.4, -0.2]), self.problem
        )
        self.assertLess(info["max_abs"], 1e-9)

    def test_moment_activity(self):
        info = testkit.check_moment_activity(
            self.adapter, self.mesh, self.problem, np.array([0.0, 0.0])
        )
        self.assertTrue(info["active_all"], info)
        self.assertEqual(info["n_moments"], 1)

    def test_observer_files(self):
        rec = ConvergenceRecord(
            spec_hash="abc",
            level=0,
            h=0.5,
            n_cells=4,
            n_dofs=10,
            n_moment_dofs=4,
            solver_residual=1e-12,
            errors={"solution_l2": 1e-3},
            rates={"solution_l2": 3.0},
            config={"degree": 2},
        )
        with tempfile.TemporaryDirectory() as td:
            csv_path = Path(td) / "r.csv"
            jsonl_path = Path(td) / "r.jsonl"
            CsvObserver(csv_path).observe(rec)
            CsvObserver(csv_path).observe(rec)
            JsonLinesObserver(jsonl_path).observe(rec)
            lines = csv_path.read_text().strip().splitlines()
            self.assertEqual(len(lines), 3)
            self.assertIn("errors", lines[0])
            self.assertTrue(lines[1].startswith(CONTRACT_ID))
            self.assertIn("solution_l2", lines[1])
            self.assertEqual(len(jsonl_path.read_text().strip().splitlines()), 1)


if __name__ == "__main__":
    unittest.main()
