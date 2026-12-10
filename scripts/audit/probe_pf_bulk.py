#!/usr/bin/env python3
"""Probe: periodic (bulk) inf-sup constant beta_per = min_theta lambda(theta)/g(theta),
where lambda = symbol of A (operator), g = symbol of G (energy Gram, gradient+jump).
Also decomposes the worst bounded mode v: residual r=A v, and w=G^{-1} r.
Read-only; new file.
"""
from __future__ import annotations
import os, sys
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme
sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram

I = np.eye(2)


def stencil_of(M, n):
    """Extract translation-invariant stencil from interior row of matrix M."""
    i = n // 2
    k = i * n + i
    row = np.asarray(M[k].toarray()).ravel()
    st = {}
    for c in np.nonzero(row)[0]:
        ii, jj = c // n, c % n
        st[(ii - i, jj - i)] = row[c]
    return st


def sym_of(st):
    def f(thx, thy):
        return sum(v * np.exp(1j * (ox * thx + oy * thy))
                   for (ox, oy), v in st.items())
    return f


def main():
    np.set_printoptions(precision=8, suppress=True, linewidth=150)
    n = 24
    mesh = structured_quad(n)
    for mu in (1.0, 4.0, 10.0, 40.0):
        sch = Scheme(mesh, I, eta0=mu, degree="P2")
        A = sch.A
        G = build_gram(sch, 3)
        lam = sym_of(stencil_of(A, n))
        g = sym_of(stencil_of(G, n))
        # scan theta grid (skip constant mode)
        grid = np.linspace(0, 2 * np.pi, 97)
        best = 1e9
        best_pt = None
        gmin = 1e9
        for thx in grid:
            for thy in grid:
                s = (1 - np.cos(thx)) + (1 - np.cos(thy))
                if s < 1e-12:
                    continue
                lv = lam(thx, thy).real
                gv = g(thx, thy).real
                if abs(gv) < 1e-14:
                    continue
                ratio = lv / gv
                if ratio < best:
                    best = ratio
                    best_pt = (thx, thy, lv, gv)
                if gv < gmin:
                    gmin = gv
        print(f"mu={mu:g}  beta_per=min lambda/g = {best:.6f}  at (thx,thy)=({best_pt[0]:.3f},{best_pt[1]:.3f}) "
              f"lambda={best_pt[2]:.5f} g={best_pt[3]:.5f}")
    # decomposition of the worst bounded mode at n=32, eta0=40
    from probe_pf_infsup import diagnose
    r = diagnose(32, 40.0)
    mesh = structured_quad(32)
    sch = Scheme(mesh, I, eta0=40.0, degree="P2")
    A = sch.A.toarray()
    G = build_gram(sch, 3).toarray()
    v = r["v"]
    # energy decomposition
    def grad_energy(x):
        # gradient part of energy norm: x^T G_D x ; approximate by building only gradient
        return None
    rvec = A @ v
    w = np.linalg.solve(G, rvec)   # w = G^{-1} r (unnormalized)
    w = w / np.sqrt(w @ G @ w)
    print(f"\neta0=40 n=32 worst mode:")
    print(f"  ||v||_1h^2 = {v @ G @ v:.6f}  (grad part vs jump part below)")
    # split G into gradient and jump via probes
    from probe_decompose import assemble
    Ad, Ap, _ = assemble(mesh, 40.0, degree="P2")
    rD = Ad.toarray() @ v
    rP = Ap.toarray() @ v
    wD = np.linalg.solve(G, rD); wD = wD / np.sqrt(wD @ G @ wD)
    wP = np.linalg.solve(G, rP); wP = wP / np.sqrt(wP @ G @ wP)
    print(f"  a(v,v) = {v @ A @ v:.5f}   a_D(v,v) = {v @ Ad.toarray() @ v:.5f}   a_P(v,v) = {v @ Ap.toarray() @ v:.5f}")
    print(f"  a(v,w) = {v @ A @ w:.5f}   a_D(v,w) = {v @ Ad.toarray() @ w:.5f}   a_P(v,w) = {v @ Ap.toarray() @ w:.5f}")
    print(f"  cos(v,w) = {float(v @ G @ w):.4f}")
    print(f"  structure w_D (test from diffusion residual):")
    from probe_pf_infsup import plot, ring_mass
    print(plot(wD, 32))
    print(f"    ring mass wD:", " ".join(f"r{k}={ring_mass(wD,32)[k]:.3f}" for k in range(4)))
    print(f"  structure w_P (test from penalty residual):")
    print(plot(wP, 32))
    print(f"    ring mass wP:", " ".join(f"r{k}={ring_mass(wP,32)[k]:.3f}" for k in range(4)))


if __name__ == "__main__":
    main()
