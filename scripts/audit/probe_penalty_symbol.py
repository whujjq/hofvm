#!/usr/bin/env python3
"""Probe: verify periodic penalty symbol >= 0 vs bounded penalty indefinite.

Extracts the interior (translation-invariant) stencil of A_pen (penalty-only)
and A_diff (diffusion-only) from a large mesh, computes the Fourier symbol
min over nonconstant modes, and compares against the bounded-domain
symmetric-part eigenvalues.
"""
from __future__ import annotations
import os, sys
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from probe_decompose import assemble, sym_inv_sqrt

sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram  # noqa: E402

I = np.eye(2)


def stencil_symbol(st, grid_n=200):
    """min Fourier symbol of a translation-invariant stencil over nonconst modes."""
    th = 2.0 * np.pi * np.arange(grid_n) / grid_n
    sym = np.zeros((grid_n, grid_n), dtype=complex)
    for (ox, oy), v in st.items():
        sym += v * np.exp(1j * (ox * th[:, None] + oy * th[None, :]))
    imag = np.abs(sym.imag).max()
    sym = sym.real
    mask = np.ones((grid_n, grid_n), dtype=bool)
    mask[0, 0] = False
    return float(sym[mask].min()), imag


def interior_stencil(A_row, n_ref, c):
    row = np.asarray(A_row.toarray()).ravel()
    return {(cc // n_ref - c, cc % n_ref - c): row[cc]
            for cc in np.nonzero(row)[0]}


def main():
    np.set_printoptions(precision=6, suppress=True, linewidth=160)
    n_ref = 24
    mesh = structured_quad(n_ref)
    c = n_ref // 2
    k = c * n_ref + c
    for eta0 in (10.0, 40.0):
        Ad, Ap, _ = assemble(mesh, eta0, degree="P2")
        sA = interior_stencil(Ad[k], n_ref, c)   # diffusion stencil
        sP = interior_stencil(Ap[k], n_ref, c)   # penalty stencil
        dmin, dimg = stencil_symbol(sA)
        pmin, pimg = stencil_symbol(sP)
        print(f"eta0={eta0:g}  periodic diffusion symbol min={dmin:+.6e} "
              f"(imag {dimg:.0e})   periodic penalty symbol min={pmin:+.6e} "
              f"(imag {pimg:.0e})")

    # bounded penalty symmetric-part eigenvalue (indefinite)
    for eta0 in (10.0, 40.0):
        mesh = structured_quad(32)
        Ad, Ap, _ = assemble(mesh, eta0, degree="P2")
        # build Gram with the SAME eta0 (need a Scheme for G)
        from cim_fvm.scheme import Scheme
        sch = Scheme(mesh, I, eta0=eta0, degree="P2")
        G = build_gram(sch, 3).toarray()
        Gh = sym_inv_sqrt(G)
        for name, X in (("diff", Ad), ("pen", Ap)):
            B = Gh @ X.toarray() @ Gh
            a = float(np.linalg.eigvalsh(0.5 * (B + B.T))[0])
            print(f"bounded n=32 eta0={eta0:g}  alpha_{name}={a:+.4e}")


if __name__ == "__main__":
    main()
