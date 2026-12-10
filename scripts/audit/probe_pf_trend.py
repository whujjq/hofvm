#!/usr/bin/env python3
"""Probe: beta_h vs n, dense SVD, focused. Answers: does beta_h -> 0 at large eta0?"""
from __future__ import annotations
import os, sys, time
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme
sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram

I = np.eye(2)

def beta_dense(n, eta0):
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A.toarray()
    G = build_gram(sch, 3).toarray()
    w, V = np.linalg.eigh(G)
    Gh = (V / np.sqrt(w)) @ V.T
    S = Gh @ A @ Gh
    sv = np.linalg.svd(S, compute_uv=False)
    return float(sv[-1])

if __name__ == "__main__":
    import math
    for eta0 in (10.0, 40.0):
        print(f"eta0={eta0:g}")
        prev = None
        for n in (8, 16, 32, 64):
            t = time.time()
            b = beta_dense(n, eta0)
            order = ""
            if prev is not None:
                p = math.log(prev / b) / math.log(2.0)
                order = f"   order~n^{{-{p:.3f}}}"
            print(f"  n={n:3d}  beta={b:.6e}  ({time.time()-t:.1f}s){order}")
            prev = b
