#!/usr/bin/env python3
"""Probe (read-only, new file): the discrete Poincare-Friedrichs / inf-sup structure.

Computes beta_h = sigma_min(G^{-1/2} A G^{-1/2}) (dense SVD, n<=64), the worst
mode v (right singular vector of S) and the optimal test w (left singular vector),
and characterizes their structure:

  * ring masses (how boundary-localized v,w are)
  * cosine(v,w) in the energy inner product (is the optimal test ~= v, i.e.
    coercive-like, or genuinely different -> skew part is doing the work)
  * Rayleigh decomposition on v: a(v,v) = diffusion + penalty
  * a(v,w) decomposition into symmetric & skew parts

Does NOT modify production code.
"""
from __future__ import annotations
import os, sys
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme

sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram  # noqa: E402

I = np.eye(2)


def sym_inv_sqrt(G_d):
    w, V = np.linalg.eigh(G_d)
    return (V / np.sqrt(w)) @ V.T


def ring_mass(x, n):
    m = np.zeros(n // 2)
    for k in range(n * n):
        i, j = k // n, k % n
        d = min(i, j, n - 1 - i, n - 1 - j)
        if d < n // 2:
            m[d] += x[k] ** 2
    return m / float(x @ x)


def plot(x, n):
    xa = x.reshape(n, n)
    m = float(np.abs(xa).max())
    if m == 0:
        return ""
    out = []
    for i in range(n):
        line = ""
        for j in range(n):
            v = xa[i, j] / m
            if v > 0.5: c = "#"
            elif v > 0.15: c = "+"
            elif v > 0.0: c = "."
            elif v > -0.15: c = "-"
            elif v > -0.5: c = "o"
            else: c = "@"
            line += c
        out.append(line)
    return "\n".join(out)


def diagnose(n, eta0):
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A.toarray()
    G = build_gram(sch, 3).toarray()
    Gh = sym_inv_sqrt(G)
    S = Gh @ A @ Gh
    U, sv, Vt = np.linalg.svd(S, full_matrices=False)
    beta = float(sv[-1])
    y = Vt[-1, :]                       # right singular vector (unit, Euclidean)
    z = U[:, -1]                        # left singular vector
    v = Gh @ y                          # worst mode cell-averages
    w = Gh @ z                          # optimal test cell-averages
    # normalize v,w in energy norm to 1
    v = v / np.sqrt(v @ G @ v)
    w = w / np.sqrt(w @ G @ w)
    # energy cosine
    cos = float((v @ G @ w) / (np.sqrt(v @ G @ v) * np.sqrt(w @ G @ w)))
    # Rayleigh on v: a(v,v) = v^T A v (v is cell-average vector, A v = L_h v)
    a_vv = float(v @ A @ v)
    # decomposition a(v,w)
    a_vw = float(v @ A @ w)
    a_wv = float(w @ A @ v)
    sym_part = 0.5 * (a_vw + a_wv)
    skew_part = 0.5 * (a_vw - a_wv)
    # skew mass of A in energy norm
    Askew = A - A.T
    skewnorm = float(np.linalg.norm(Gh @ Askew @ Gh, 2))
    Anorm = float(np.linalg.norm(Gh @ A @ Gh, 2))
    return dict(n=n, eta0=eta0, beta=beta, cos=cos, a_vv=a_vv,
                a_vw=a_vw, sym_part=sym_part, skew_part=skew_part,
                skew_ratio=skewnorm / Anorm, v=v, w=w)


def main():
    np.set_printoptions(precision=6, suppress=True, linewidth=160)
    for eta0 in (1.0, 4.0, 10.0, 40.0):
        print(f"\n===== eta0={eta0:g} =====")
        prev = None
        for n in (8, 16, 32):
            r = diagnose(n, eta0)
            trend = ""
            if prev is not None:
                trend = f"  beta-ratio={r['beta']/prev:.3f}"
            prev = r["beta"]
            print(f"n={n:3d}  beta={r['beta']:.5e}  cos(v,w)={r['cos']:+.4f}  "
                  f"a(v,v)={r['a_vv']:+.4f}  a(v,w)={r['a_vw']:+.4f}  "
                  f"[sym={r['sym_part']:+.4f} skew={r['skew_part']:+.4f}]  "
                  f"||skew||/||A||={r['skew_ratio']:.3e}{trend}")
    # structural detail at n=32
    for eta0 in (10.0, 40.0):
        r = diagnose(32, eta0)
        print(f"\n----- eta0={eta0:g} n=32 structure -----")
        print("worst mode v (cell averages):")
        print(plot(r["v"], 32))
        print("ring mass v:", " ".join(f"r{k}={ring_mass(r['v'],32)[k]:.3f}" for k in range(4)))
        print("optimal test w (cell averages):")
        print(plot(r["w"], 32))
        print("ring mass w:", " ".join(f"r{k}={ring_mass(r['w'],32)[k]:.3f}" for k in range(4)))
        print(f"cos(v,w)={r['cos']:+.4f}")


if __name__ == "__main__":
    main()
