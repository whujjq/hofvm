#!/usr/bin/env python3
"""Probe: eigenvectors of the symmetric diffusion part and penalty part
at their respective lambda_min, to characterize which mode each one attacks.
"""
from __future__ import annotations
import os, sys
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme
from probe_decompose import assemble, sym_inv_sqrt

sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram  # noqa: E402

I = np.eye(2)


def ring_mass(x, n):
    m = np.zeros(n)
    for k in range(n * n):
        i, j = k // n, k % n
        m[min(i, j, n - 1 - i, n - 1 - j)] += x[k] ** 2
    return m / float(x @ x)


def plot(x, n):
    xa = x.reshape(n, n)
    m = np.abs(xa).max()
    out = []
    for i in range(n):
        line = ""
        for j in range(n):
            v = xa[i, j]
            if m == 0:
                c = " "
            else:
                t = v / m
                if t > 0.5: c = "#"
                elif t > 0.15: c = "+"
                elif t > 0.0: c = "."
                elif t > -0.15: c = "-"
                elif t > -0.5: c = "o"
                else: c = "@"
            line += c
        out.append(line)
    return "\n".join(out)


def main():
    np.set_printoptions(precision=6, suppress=True, linewidth=160)
    for eta0 in (10.0, 40.0):
        n = 16
        mesh = structured_quad(n)
        sch = Scheme(mesh, I, eta0=eta0, degree="P2")
        G = build_gram(sch, 3).toarray()
        Gh = sym_inv_sqrt(G)
        Ad, Ap, _ = assemble(mesh, eta0, degree="P2")
        Ad = Ad.toarray(); Ap = Ap.toarray()

        for name, X in (("diff", Ad), ("pen", Ap)):
            B = Gh @ X @ Gh
            ev, EV = np.linalg.eigh(0.5 * (B + B.T))
            x = Gh @ EV[:, 0]
            print(f"\n=== eta0={eta0:g} n={n}  sym part [{name}] lambda_min={ev[0]:+.4e}")
            print(f"    ring mass: " +
                  " ".join(f"r{k}={ring_mass(x, n)[k]:.3f}" for k in range(min(4, n // 2))))
            print(plot(x, n))


if __name__ == "__main__":
    main()
