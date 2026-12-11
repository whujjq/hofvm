#!/usr/bin/env python3
"""Probe: small-eta_0 coercivity constant alpha_h = lambda_min(sym(G^{-1/2} A G^{-1/2})).

Task: verify alpha_h is bounded below uniformly for eta0 in {1,4} (n=8..128), and
find the crossover eta0* where alpha_h crosses 0 (expected ~10). Read-only; new file.

alpha_h = min over v of  <sym(A) v, v> / <G v, v>  = lambda_min( G^{-1/2} sym(A) G^{-1/2} ).
This is a generalized symmetric eigenproblem  sym(A) x = lam G x.
"""
from __future__ import annotations
import os, sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme

sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram  # noqa: E402

I = np.eye(2)


def alpha_dense(n, eta0):
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A.toarray()
    G = build_gram(sch, 3).toarray()
    w = np.linalg.eigvalsh(G)
    if w[0] <= 0:
        return float("nan")
    V = np.linalg.eigh(G)[1]
    Gh = (V / np.sqrt(w)) @ V.T
    S = Gh @ A @ Gh
    symS = 0.5 * (S + S.T)
    return float(np.linalg.eigvalsh(symS)[0])


def alpha_sparse(n, eta0):
    """alpha_h via sparse generalized eig: (A+A^T)/2 x = lam G x, smallest algebraic."""
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A.tocsc()
    G = build_gram(sch, 3).tocsc()
    SymA = 0.5 * (A + A.T).tocsc()
    # smallest algebraic eigenvalue; sigma shift near min diagonal for robustness
    lam = spla.eigsh(SymA, M=G, k=1, which="SA", return_eigenvectors=False,
                     tol=1e-8, maxiter=3000)
    return float(lam[0])


def main():
    np.set_printoptions(precision=6, suppress=True)
    print("=== alpha_h (coercivity constant) vs n ===")
    for eta0 in (1.0, 4.0):
        print(f"eta0={eta0:g}:")
        for n in (8, 16, 32, 64):
            a = alpha_dense(n, eta0)
            print(f"  n={n:4d}  alpha={a:.6e}")
        a = alpha_sparse(128, eta0)
        print(f"  n= 128  alpha={a:.6e}")

    print("\n=== crossover scan (dense, n=32 and n=64) ===")
    for n in (32, 64):
        mesh = structured_quad(n)
        # precompute G once (independent of eta0? G jump term scales with eta0 -> no)
        etas = [1.0, 2.0, 4.0, 6.0, 8.0, 10.0, 12.0, 14.0, 16.0, 20.0]
        vals = []
        for eta0 in etas:
            sch = Scheme(mesh, I, eta0=eta0, degree="P2")
            A = sch.A.toarray()
            G = build_gram(sch, 3).toarray()
            w = np.linalg.eigvalsh(G)
            V = np.linalg.eigh(G)[1]
            Gh = (V / np.sqrt(w)) @ V.T
            S = Gh @ A @ Gh
            symS = 0.5 * (S + S.T)
            vals.append(float(np.linalg.eigvalsh(symS)[0]))
        print(f"n={n}:")
        for eta0, a in zip(etas, vals):
            print(f"  eta0={eta0:5g}  alpha={a:+.6e}")


if __name__ == "__main__":
    main()
