#!/usr/bin/env python3
"""
Task 5.1 — stability of the eliminated operator A_h in the energy norm.

Computes, for the route-A internal-moment scheme, the two quantities that
determine whether a convergence proof is even available:

  beta_h = sigma_min( G^{-1/2} A_h G^{-1/2} )        (discrete inf-sup constant)
  alpha_h = lambda_min( sym( G^{-1/2} A_h G^{-1/2} ) ) (coercivity test)

where A_h is the eliminated cell-average operator (A maps cell averages to
cell residuals) and G_h is the Gram matrix of the discrete energy norm
  ||v||^2_{1,h} = sum_K ||Lam^{1/2} grad v||^2_{L2(K)}
                + sum_sigma eta_sigma || [v] ||^2_{L2(sigma)}
with homogeneous Dirichlet boundary data (boundary jump = v|_K).

Inf-sup vs coercivity:
  * beta_h > 0 uniformly in h  -> inf-sup stability (nonsymmetric framework).
  * alpha_h > 0 uniformly in h -> the stronger coercivity result.

Outputs a CSV and prints a table.  Dense SVD is used; keep n <= 64.

One command:
  ~/miniconda3/envs/py312/bin/python scripts/infsup_diagnostic.py
"""
from __future__ import annotations

import os
import sys
import csv
import time

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "py"))

from cim_fvm.run_experiments import MESHES, LAMBDAS  # noqa: E402
from cim_fvm.scheme import Scheme, _mom_grad_rows, _mom_val_row  # noqa: E402
from cim_fvm.quadrature import fan_triangles, _rule  # noqa: E402


def gauss_legendre(n):
    x, w = np.polynomial.legendre.leggauss(n)
    return x, w


def cell_quad_points(mesh, k, rule):
    """Yield (x, weight) quadrature points over cell k (weight includes area)."""
    pts_w = _rule(rule)
    for (a, b, c) in fan_triangles(mesh, k):
        ar = 0.5 * abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))
        for (l, w) in pts_w:
            x = l[0] * a + l[1] * b + l[2] * c
            yield x, w * ar


def build_gram(sch, face_rule_n):
    """Build the energy-norm Gram matrix G_h (nc x nc, symmetric sparse)."""
    mesh = sch.mesh
    nc = mesh.nc
    mons = sch.mons
    pdeg = sch.pdeg
    # cell quadrature order for grad^2 (degree 2(k-1))
    cell_rule = {1: "T3", 2: "T3", 3: "T7", 4: "T8"}[pdeg]

    rows, cols, vals = [], [], []

    def add(i, j, v):
        if v != 0.0:
            rows.append(i); cols.append(j); vals.append(v)

    # gradient term: sum_K int_K ||Lam^{1/2} grad v||^2
    for k in range(nc):
        idx, C = sch.cell_dof_contrib(k)
        local = np.zeros((len(idx), len(idx)))
        for x, w in cell_quad_points(mesh, k, cell_rule):
            xi = mesh.xi(k, x)
            G = _mom_grad_rows(mons, xi)          # (2, ndof)
            grad = G @ C                           # (2, #patch)
            Lam = sch._lam(x)
            local += w * (grad.T @ Lam @ grad)
        for i in range(len(idx)):
            for j in range(len(idx)):
                add(idx[i], idx[j], local[i, j])

    # jump term: sum_sigma eta_sigma || [v] ||^2
    fx, fw = gauss_legendre(face_rule_n)
    for (cA, cB, v0, v1, mid, ln, nA) in mesh.faces:
        eta = sch.eta0 * sch.smag / sch._h_sigma(cA, cB)
        p0 = mesh.points[v0]; p1 = mesh.points[v1]
        tvec = (p1 - p0) / ln
        if cB >= 0:
            idxK, CK = sch.cell_dof_contrib(cA)
            idxL, CL = sch.cell_dof_contrib(cB)
            idx = np.concatenate([idxK, idxL])
            local = np.zeros((len(idx), len(idx)))
            for xi, wi in zip(fx, fw):
                x = mid + 0.5 * xi * ln * tvec
                vK = _mom_val_row(mons, mesh.xi(cA, x), sch.mom_cent[cA]) @ CK
                vL = _mom_val_row(mons, mesh.xi(cB, x), sch.mom_cent[cB]) @ CL
                j = np.concatenate([vK, -vL])
                local += (0.5 * wi * ln) * eta * np.outer(j, j)
            for i in range(len(idx)):
                for j in range(len(idx)):
                    add(idx[i], idx[j], local[i, j])
        else:
            idxK, CK = sch.cell_dof_contrib(cA)
            local = np.zeros((len(idxK), len(idxK)))
            for xi, wi in zip(fx, fw):
                x = mid + 0.5 * xi * ln * tvec
                vK = _mom_val_row(mons, mesh.xi(cA, x), sch.mom_cent[cA]) @ CK
                local += (0.5 * wi * ln) * eta * np.outer(vK, vK)
            for i in range(len(idxK)):
                for j in range(len(idxK)):
                    add(idxK[i], idxK[j], local[i, j])

    import scipy.sparse as sp
    G = sp.coo_matrix((vals, (rows, cols)), shape=(nc, nc)).tocsr()
    return G


def diagnose(mesh_name, n, degree, eta0, lam_name="I"):
    mesh = MESHES[mesh_name](n)
    sch = Scheme(mesh, LAMBDAS[lam_name], eta0=eta0, degree=degree)
    A = sch.A
    nc = mesh.nc
    face_n = max(3, sch.pdeg + 1)  # exact for jump^2 of degree 2k

    G = build_gram(sch, face_n)

    # dense for n <= 64 (nc <= 4096); otherwise fall back to reporting sizes only
    A_d = A.toarray()
    G_d = G.toarray()
    # G should be SPD: eigen-decompose for G^{-1/2}
    w, V = np.linalg.eigh(G_d)
    wmin, wmax = float(w[0]), float(w[-1])
    if wmin <= 0:
        return {**dict(mesh=mesh_name, n=n, degree=degree, eta0=eta0, nc=nc,
                       gram_min=wmin, gram_max=wmax),
                "beta": float("nan"), "alpha": float("nan")}
    Gh = (V / np.sqrt(w)) @ V.T          # G^{-1/2}
    S = Gh @ A_d @ Gh                     # G^{-1/2} A G^{-1/2}
    sv = np.linalg.svd(S, compute_uv=False)
    beta = float(sv[-1])                  # sigma_min
    symS = 0.5 * (S + S.T)
    alpha = float(np.linalg.eigvalsh(symS)[0])
    # raw operator scales for reference
    svA = np.linalg.svd(A_d, compute_uv=False)
    return dict(mesh=mesh_name, n=n, degree=degree, eta0=eta0, nc=nc,
                gram_min=wmin, gram_max=wmax,
                beta=beta, alpha=alpha,
                sigma_min_A=float(svA[-1]), sigma_max_A=float(svA[0]))


def main():
    meshes = ["quad", "tri"]
    degrees = ["P1", "P2", "P3"]
    etas = [1.0, 4.0, 10.0, 40.0]
    levels = {"quad": [8, 16, 32, 64], "tri": [8, 16, 32]}
    rows = []
    for m in meshes:
        for d in degrees:
            for eta in etas:
                for n in levels[m]:
                    t0 = time.time()
                    r = diagnose(m, n, d, eta)
                    rows.append(r)
                    print(f"{m:4s} {d} eta0={eta:4g} n={n:3d}  "
                          f"beta={r['beta']:.3e}  alpha={r['alpha']:.3e}  "
                          f"sigma_min_A={r['sigma_min_A']:.3e}  "
                          f"({time.time()-t0:.1f}s)", flush=True)
    out = os.path.join(ROOT, "experiments", "results-l1", "infsup_diagnostic.csv")
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    print("wrote", out)


if __name__ == "__main__":
    main()
