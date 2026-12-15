"""Audit whether SM-VFVM's cell flux is a single-valued face flux.

The SM-VFVM recipe claims (recipe.md §3) that F_{K,sigma} = dE_K/d delta_{K,sigma}
gives "one number per face with opposite signs at the two ends".  This script
checks the stricter project gate P1 (README §2): one numerical flux per shared
interior face with opposite outward signs in the two adjacent *cell* balances.

Run:  ~/miniconda3/envs/py312/bin/python research/energy/smvfvm-recipe/audit_face_flux.py
"""
from __future__ import annotations

import numpy as np
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3] / "py"
sys.path.insert(0, str(ROOT))

from smvfvm.meshes import mesh_factory
from smvfvm.problems import example1, example2
from smvfvm.assembler import ProblemAssembler
from smvfvm.energy import CellFlux
from smvfvm.solvers import DirectSolver


def cell_fluxes(mesh, u, lam_samples):
    """Per-cell edge fluxes F_{K,i} and edge map.

    lam_samples[i] is the per-cell (n,2,2) tensor array (or a 2x2 constant).
    Returns faces map key -> list[(cid, sign, F_i)] where sign=+1 if the cell
    traverses the canonical edge a<b.
    """
    emap = {}
    per_cell = []
    for cid, cell in enumerate(mesh.cells):
        n = cell.n
        lam = np.tile(lam_samples[cid], (n, 1, 1)) if lam_samples[cid].ndim == 2 else lam_samples[cid]
        verts = list(cell.vertex_ids)
        delta = u[verts] - u[verts[1:] + [verts[0]]]
        F = CellFlux(cell, lam)(delta)
        per_cell.append(F)
        for i in range(n):
            a, b = verts[i], verts[(i + 1) % n]
            key = (min(a, b), max(a, b))
            s = 1 if a < b else -1
            emap.setdefault(key, []).append((cid, s, float(F[i])))
    return emap, per_cell


def audit_constant_tensor(mesh_name: str, n: int, solved: bool):
    prob = example2()
    mesh = mesh_factory(mesh_name, n)
    lam_const = np.array([[10.0, 3.0], [3.0, 1.0]])
    asm = ProblemAssembler(mesh, prob.tensor)
    if solved:
        u = asm.solve_fields(prob.gD, prob.f, DirectSolver())
    else:
        u = np.random.default_rng(0).normal(size=mesh.n_vertices)
    lam = [lam_const for _ in mesh.cells]
    emap, per_cell = cell_fluxes(mesh, u, lam)
    worst = 0.0
    scale = 0.0
    n_interior = 0
    for key, entries in emap.items():
        if len(entries) == 2:
            n_interior += 1
            (c1, s1, f1), (c2, s2, f2) = entries
            # canonical-orientation contribution of each cell is s_i * F_i;
            # they cancel iff the shared face has one single-valued flux
            worst = max(worst, abs(s1 * f1 + s2 * f2))
            scale = max(scale, abs(f1), abs(f2))
    # cell balance residual: sum_i F_{K,i} - int_K f (constant f = 4*pi^2 * sin*sin?
    # example2 source is nonconstant; use quadrature of problem source per cell
    from fvm_research.quadrature import integrate_polygon
    bal = []
    for cid, cell in enumerate(mesh.cells):
        verts = mesh.vertices[list(cell.vertex_ids)]
        fint = integrate_polygon(verts, prob.f, min_degree=8)
        bal.append(abs(float(np.sum(per_cell[cid])) - fint))
    return worst, scale, max(bal), n_interior


def main():
    print("mesh      state      interior_faces  max|s1 F1 + s2 F2|  flux_scale  ratio  max_cell_balance")
    for mesh_name in ("triangular", "sine", "kershaw"):
        for solved in (False, True):
            w, s, b, ni = audit_constant_tensor(mesh_name, 8, solved)
            state = "solved" if solved else "random"
            print(f"{mesh_name:10s} {state:8s} {ni:12d} {w:20.6e} {s:11.6e} {w/max(s,1e-300):7.3f} {b:16.6e}")


if __name__ == "__main__":
    main()
