"""Reproduce the paper's four numerical experiments (Section 6).

Usage:
    python examples/run_examples.py                 # everything
    python examples/run_examples.py example2 sine   # one problem, one mesh

Outputs a convergence table (L2 and H1 discrete errors + estimated orders) for
each problem/mesh combination.
"""

import sys

from smvfvm.config import SolverConfig
from smvfvm.driver import run_convergence
from smvfvm.observers import ConvergenceTableObserver

LEVELS = [8, 16, 32, 64, 128]
MESHES = ["triangular", "sine", "kershaw", "nonconvex"]


def report(example: str, mesh: str, beta=None):
    cfg = SolverConfig(mesh_type=mesh, example=example, levels=LEVELS)
    if beta is not None:
        cfg.beta = beta
    print(f"\n=== {example}  (mesh={mesh}) ===")
    t = run_convergence(cfg)
    print(f"  {'h':>12} {'L2 error':>14} {'H1 error':>14}")
    for r in t.records:
        print(f"  {r['h']:12.4e} {r['l2']:14.6e} {r['h1']:14.6e}")
    l2r = t.rates("l2")
    h1r = t.rates("h1")
    print(f"  L2 orders: {['%.2f' % r for r in l2r]}")
    print(f"  H1 orders: {['%.2f' % r for r in h1r]}")
    return t


def main():
    if len(sys.argv) == 3:
        example, mesh = sys.argv[1], sys.argv[2]
        report(example, mesh)
        return

    # Example 1: linearity preservation (all four meshes)
    for mesh in MESHES:
        report("example1", mesh)

    # Example 2: homogeneous anisotropy (all four meshes)
    for mesh in MESHES:
        report("example2", mesh)

    # Example 3: rotating anisotropy, beta = 1, 1e-3, 1e-6 (all four meshes)
    for beta in (1.0, 1e-3, 1e-6):
        for mesh in MESHES:
            report("example3", mesh, beta=beta)

    # Example 4: discontinuous tensor (sine mesh only, per the paper)
    report("example4", "sine")


if __name__ == "__main__":
    main()
