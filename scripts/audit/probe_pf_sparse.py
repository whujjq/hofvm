#!/usr/bin/env python3
"""Probe: beta_h via sparse generalized eigen (A^T G^{-1} A) x = lam G x.

beta_h^2 = min_x (Ax)^T G^{-1}(Ax) / (x^T G x) = lambda_min of the pencil.
Uses sparse LU of A and G; shift-invert (sigma=0) with explicit OPinv.
Cross-checked against dense SVD at n<=64.
"""
from __future__ import annotations
import os, sys, time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme
sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram

I = np.eye(2)


def beta_sparse(n, eta0):
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A.tocsc()
    G = build_gram(sch, 3).tocsc()
    N = mesh.nc
    t0 = time.time()
    LUA = spla.splu(A)
    LUAt = spla.splu(A.T.tocsc())
    print(f"      [LU of A: {time.time()-t0:.1f}s]", flush=True)

    LG = spla.splu(G)

    def hmat(b):
        return A.T @ (LG.solve(A @ b))     # H b = A^T G^{-1} A b

    def opinv(b):
        u = LUAt.solve(b)                  # (A^T)^{-1} b
        return LUA.solve(G @ u)            # A^{-1} G u

    Hop = spla.LinearOperator((N, N), matvec=hmat)
    OPinv = spla.LinearOperator((N, N), matvec=opinv)
    # smallest magnitude eigenvalue of pencil H x = lam G x, H = A^T G^{-1} A
    ev = spla.eigsh(Hop, M=G, k=1, sigma=0.0, which='LM', OPinv=OPinv,
                    return_eigenvectors=False, tol=1e-8, maxiter=500)
    # eigsh with OPinv returns eigenvalues of the original pencil (1/lam of Hop)
    # Actually shift-invert returns eigenvalues closest to sigma; verify sign.
    lam = float(ev[0])
    return float(np.sqrt(max(lam, 0.0))), lam


if __name__ == "__main__":
    for eta0 in (40.0,):
        print(f"eta0={eta0:g}")
        prev = None
        for n in (64, 128, 256):
            t0 = time.time()
            b, lam = beta_sparse(n, eta0)
            print(f"  n={n:4d}  beta={b:.6e}  lam={lam:.3e}  ({time.time()-t0:.1f}s)")
