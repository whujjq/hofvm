#!/usr/bin/env python3
"""Probe: beta_h = sigma_min(G^{-1/2} A G^{-1/2}) via sparse generalized eig.

beta_h^2 = lambda_min of  A^T G^{-1} A y = lambda G y  (since
beta_h = min_y ||B y||/||y|| with B = G^{-1/2} A G^{-1/2},
||B y||^2 = y^T A^T G^{-1} A y, ||y||^2 = y^T G y).
All sparse; can push n beyond 64.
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


def beta_sparse(n, eta0):
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A.tocsc()
    G = build_gram(sch, 3).tocsc()
    Gfac = spla.splu(G)                 # sparse LU of SPD G
    AT = A.T.tocsc()

    def matvec(y):
        z = A @ y
        z = Gfac.solve(z)               # G^{-1} A y
        return AT @ z                   # A^T G^{-1} A y

    N = mesh.nc
    Lop = spla.LinearOperator((N, N), matvec=matvec)
    # smallest magnitude eigenvalues of generalized problem (A^T G^{-1} A) y = lam G y
    ev = spla.eigsh(Lop, M=G, k=2, sigma=0.0, which='LM', return_eigenvectors=False,
                    tol=1e-9, maxiter=2000)
    lam_min = float(np.min(ev))
    return float(np.sqrt(max(lam_min, 0.0))), lam_min


def main():
    np.set_printoptions(precision=6, suppress=True)
    for eta0 in (10.0, 40.0):
        print(f"eta0={eta0:g}:")
        for n in (8, 16, 32, 64, 128):
            b, lam = beta_sparse(n, eta0)
            print(f"  n={n:4d}  beta={b:.6e}")


if __name__ == "__main__":
    main()
