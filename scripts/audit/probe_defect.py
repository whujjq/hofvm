#!/usr/bin/env python3
"""Probe: build the periodic operator A_per (circulant from the interior stencil),
compute the boundary-layer defect E_h = A_per - A_bdd, and check its spectral
bounds in the energy norm, split into diffusion (E_diff) and penalty (E_pen).

Key claim to verify: E_h is supported on the width-2 layer and, for small eta0,
E_h(v,v) >= -eps0 * Grad - C*eta0 * (energy).  We report sym-part lambda_min/max
and the max |Rayleigh| of E_diff and E_pen in the G-norm.
"""
from __future__ import annotations
import os, sys
import numpy as np
import scipy.sparse as sp

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
sys.path.insert(0, os.path.join(ROOT, "scripts", "audit"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme
from infsup_diagnostic import build_gram
from probe_decompose import assemble, sym_inv_sqrt
from probe_penalty_symbol import interior_stencil

I = np.eye(2)


def circulant_from_stencil(st, n):
    """Build the n x n periodic (toroidal) operator from a 5x5 stencil dict."""
    rows, cols, vals = [], [], []
    for (ox, oy), v in st.items():
        for i in range(n):
            for j in range(n):
                ii = (i + ox) % n
                jj = (j + oy) % n
                rows.append(i * n + j)
                cols.append(ii * n + jj)
                vals.append(v)
    return sp.coo_matrix((vals, (rows, cols)), shape=(n * n, n * n)).tocsr()


def layer_mask(n, w):
    """Boolean mask of cells at graph distance <= w from the boundary."""
    m = np.zeros(n * n, dtype=bool)
    for i in range(n):
        for j in range(n):
            d = min(i, j, n - 1 - i, n - 1 - j)
            if d <= w:
                m[i * n + j] = True
    return m


def sym_eig_bounds(X, G):
    """sym-part spectral bounds (lambda_min, lambda_max) of G^{-1/2} X G^{-1/2}."""
    Gh = sym_inv_sqrt(G)
    B = Gh @ X.toarray() @ Gh
    S = 0.5 * (B + B.T)
    w = np.linalg.eigvalsh(S)
    return float(w[0]), float(w[-1])


def main():
    np.set_printoptions(precision=6, suppress=True, linewidth=150)
    n_ref = 24
    mesh_ref = structured_quad(n_ref)
    c = n_ref // 2
    k = c * n_ref + c

    # extract interior stencils (translation-invariant) for diff and pen
    stD = {}
    stP = {}
    for eta0 in (1.0, 4.0):
        Ad, Ap, _ = assemble(mesh_ref, eta0, degree="P2")
        if not stD:
            stD = interior_stencil(Ad[k], n_ref, c)
        if not stP:
            stP = interior_stencil(Ap[k], n_ref, c)

    # sanity: penalty stencil scales linearly in eta0
    print("stencil sizes: diff", len(stD), "pen", len(stP))

    for eta0 in (1.0, 4.0):
        for n in (16, 32):
            mesh = structured_quad(n)
            sch = Scheme(mesh, I, eta0=eta0, degree="P2")
            G = build_gram(sch, 3).toarray()
            A_b = sch.A
            Ad_b, Ap_b, _ = assemble(mesh, eta0, degree="P2")

            # periodic operators: penalty stencil scales with eta0/h_sigma
            # stP extracted at eta0=4: stencil values ~ eta0 * (smag/h). On the
            # same uniform mesh smag=1, h = 1/n_ref fixed. Values already include eta0.
            # Re-extract per eta0 to be safe:
            Ad_r, Ap_r, _ = assemble(mesh_ref, eta0, degree="P2")
            stD = interior_stencil(Ad_r[k], n_ref, c)
            stP = interior_stencil(Ap_r[k], n_ref, c)
            Aper = circulant_from_stencil(stD, n) + circulant_from_stencil(stP, n)

            E = (Aper - A_b)
            Ed = (circulant_from_stencil(stD, n) - Ad_b)
            Ep = (circulant_from_stencil(stP, n) - Ap_b)

            # layer support check
            for name, X in (("E", E), ("E_diff", Ed), ("E_pen", Ep)):
                sup = np.abs(X.toarray())
                mask = layer_mask(n, 2)
                on = sup.sum()
                in_layer = sup[np.ix_(mask, mask)].sum()
                print(f"eta0={eta0:g} n={n} {name}: sym(lam_min,lam_max)=",
                      end="")
                a, b = sym_eig_bounds(X, G)
                print(f"({a:+.4e},{b:+.4e})  mass-in-layer={in_layer/on:.4f}")

            # energy-norm self-pairing bounds: alpha_per (periodic) via symbol
            print()


if __name__ == "__main__":
    main()
