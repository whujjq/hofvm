#!/usr/bin/env python3
"""Background: alpha_h at n=128 (sparse) + crossover scan (dense n=32,64)."""
import sys, os
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme
from infsup_diagnostic import build_gram

I = np.eye(2)


def alpha_sparse(n, eta0):
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A.tocsc()
    G = build_gram(sch, 3).tocsc()
    SymA = 0.5 * (A + A.T).tocsc()
    lam = spla.eigsh(SymA, M=G, k=1, which="SA", return_eigenvectors=False,
                     tol=1e-8, maxiter=5000)
    return float(lam[0])


def main():
    np.set_printoptions(precision=6, suppress=True)
    print("=== alpha_h n=128 (sparse) ===")
    for eta0 in (1.0, 4.0):
        a = alpha_sparse(128, eta0)
        print(f"eta0={eta0:g} n=128 alpha={a:.6e}", flush=True)

    print("=== crossover scan (dense) ===")
    etas = [1.0, 2.0, 4.0, 6.0, 8.0, 10.0, 12.0, 14.0, 16.0, 20.0]
    for n in (32, 64):
        print(f"n={n}:", flush=True)
        for eta0 in etas:
            mesh = structured_quad(n)
            sch = Scheme(mesh, I, eta0=eta0, degree="P2")
            A = sch.A.toarray()
            G = build_gram(sch, 3).toarray()
            w = np.linalg.eigvalsh(G)
            V = np.linalg.eigh(G)[1]
            Gh = (V / np.sqrt(w)) @ V.T
            S = Gh @ A @ Gh
            symS = 0.5 * (S + S.T)
            a = float(np.linalg.eigvalsh(symS)[0])
            print(f"  eta0={eta0:5g}  alpha={a:+.6e}", flush=True)


if __name__ == "__main__":
    main()
