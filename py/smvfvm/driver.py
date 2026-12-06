"""Convergence study driver.

Orchestrates the full pipeline for one problem on one mesh family: build the
mesh, assemble + solve the SPD system, evaluate the discrete L2 and H1 errors
(Eqs. 30 and 32), and feed each level's record to the registered observers.
"""

from __future__ import annotations

from typing import Callable, List

import numpy as np

from .assembler import ProblemAssembler
from .config import SolverConfig
from .mesh import Mesh
from .meshes import mesh_factory
from .observers import Subject, ConvergenceTableObserver, ConsoleObserver, CsvObserver
from .problems import Problem, problem_factory
from .solvers import solver_factory


def max_cell_diameter(mesh: Mesh) -> float:
    """h = max_K h_K  (mesh size as in the paper)."""
    h = 0.0
    for cell in mesh.cells:
        v = cell.verts
        d = np.linalg.norm(v[:, None, :] - v[None, :, :], axis=-1).max()
        h = max(h, d)
    return h


def compute_errors(mesh: Mesh, u_num: np.ndarray, u_exact: Callable) -> tuple:
    """Return (l2_error, h1_error) using the discrete norms (32) and (30).

    e_nu = u_nu - u(x_nu);  l2 = sqrt(sum |D*_nu| e_nu^2);
    h1 = sqrt(sum_{K} sum_{sigma in E_K} (e_nu - e_{nu+})^2).
    """
    e = u_num - np.array([u_exact(mesh.vertices[i]) for i in range(mesh.n_vertices)])

    l2 = float(np.sqrt(np.sum(mesh.dual_area * e * e)))

    h1 = 0.0
    for cell in mesh.cells:
        n = cell.n
        for local in range(n):
            a = cell.vertex_ids[local]
            b = cell.vertex_ids[(local + 1) % n]
            h1 += (e[a] - e[b]) ** 2
    h1 = float(np.sqrt(h1))
    return l2, h1


def solve_problem(problem: Problem, mesh: Mesh, solver):
    """Assemble + solve, returning the full vertex-value vector."""
    assembler = ProblemAssembler(mesh, problem.tensor)
    return assembler.solve_fields(problem.gD, problem.f, solver)


def run_convergence(config: SolverConfig, observers: List = None) -> ConvergenceTableObserver:
    """Run the convergence study described by ``config``.

    Returns the table observer holding every (h, l2, h1) record.
    """
    problem = problem_factory(config.example, beta=config.beta)
    solver = solver_factory(config.solver, tol=config.tol)
    subject = Subject(observers or [])
    table = ConvergenceTableObserver()
    subject.attach(table)

    if config.verbose and not any(isinstance(o, ConsoleObserver) for o in subject.observers):
        subject.attach(ConsoleObserver())

    print(f"Problem: {problem.name}   mesh: {config.mesh_type}   solver: {config.solver}")
    for n in config.levels:
        mesh = mesh_factory(config.mesh_type, n, seed=config.seed)
        u = solve_problem(problem, mesh, solver)
        l2, h1 = compute_errors(mesh, u, problem.u)
        h = max_cell_diameter(mesh)
        subject.notify(n, {"level": n, "h": h, "l2": l2, "h1": h1})

    return table
