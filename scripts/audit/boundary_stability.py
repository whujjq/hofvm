#!/usr/bin/env python3
"""Gate-2 stability: bounded-domain Dirichlet P2 operator.

Determines whether the bounded-domain Dirichlet P2 operator (uniform Cartesian,
Lam=I, Scheme(mesh, I, eta0, degree="P2")) is uniformly inf-sup stable, and
where any instability lives.

Sections:
  1. reproduce beta_h / alpha_h (n=8,16,32,64, eta0 in {1,4,10,40})
  2. dominant mode extraction (alpha eigenvector, beta singular vectors)
     + energy-norm breakdown (gradient vs jump) + ring localization + coarse plot
  3. periodic comparison (translation-invariant stencil -> torus eigenvalues)
  4. boundary fixes (a) boundary penalty scaling (b) boundary-only min_rings
     (c) corner treatment

New file only; does not modify production code.
"""
from __future__ import annotations

import os
import sys

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))

from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme, _mom_grad_rows, _mom_val_row
from cim_fvm.quadrature import fan_triangles, _rule

sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram, gauss_legendre, cell_quad_points  # noqa: E402


I = np.eye(2)


def build_gram_parts(sch, face_rule_n):
    """gradient-only and jump-only energy Gram matrices."""
    mesh = sch.mesh
    nc = mesh.nc
    mons = sch.mons
    pdeg = sch.pdeg
    cell_rule = {1: "T3", 2: "T3", 3: "T7", 4: "T8"}[pdeg]

    rows_g, cols_g, vals_g = [], [], []
    rows_j, cols_j, vals_j = [], [], []

    def add(arr, i, j, v):
        if v != 0.0:
            arr[0].append(i); arr[1].append(j); arr[2].append(v)

    for k in range(nc):
        idx, C = sch.cell_dof_contrib(k)
        local = np.zeros((len(idx), len(idx)))
        for x, w in cell_quad_points(mesh, k, cell_rule):
            xi = mesh.xi(k, x)
            G = _mom_grad_rows(mons, xi)
            grad = G @ C
            Lam = sch._lam(x)
            local += w * (grad.T @ Lam @ grad)
        for i in range(len(idx)):
            for j in range(len(idx)):
                add((rows_g, cols_g, vals_g), idx[i], idx[j], local[i, j])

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
                    add((rows_j, cols_j, vals_j), idx[i], idx[j], local[i, j])
        else:
            idxK, CK = sch.cell_dof_contrib(cA)
            local = np.zeros((len(idxK), len(idxK)))
            for xi, wi in zip(fx, fw):
                x = mid + 0.5 * xi * ln * tvec
                vK = _mom_val_row(mons, mesh.xi(cA, x), sch.mom_cent[cA]) @ CK
                local += (0.5 * wi * ln) * eta * np.outer(vK, vK)
            for i in range(len(idxK)):
                for j in range(len(idxK)):
                    add((rows_j, cols_j, vals_j), idxK[i], idxK[j], local[i, j])

    import scipy.sparse as sp
    Gg = sp.coo_matrix((vals_g, (rows_g, cols_g)), shape=(nc, nc)).tocsr()
    Gj = sp.coo_matrix((vals_j, (rows_j, cols_j)), shape=(nc, nc)).tocsr()
    return Gg, Gj


def sym_inv_sqrt(G_d):
    w, V = np.linalg.eigh(G_d)
    wmin, wmax = float(w[0]), float(w[-1])
    if wmin <= 0:
        raise ValueError(f"G not SPD: wmin={wmin}")
    return (V / np.sqrt(w)) @ V.T, wmin, wmax


def ring_index(i, j, n):
    return min(i, j, n - 1 - i, n - 1 - j)


def fast_diag(n, eta0):
    """beta, alpha (cheap; no vectors, no gram parts)."""
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A.toarray()
    G = build_gram(sch, 3).toarray()
    Gh, wmin, wmax = sym_inv_sqrt(G)
    asym = np.linalg.norm(A - A.T) / np.linalg.norm(A)
    B = Gh @ A @ Gh
    sv = np.linalg.svd(B, compute_uv=False)
    beta = float(sv[-1])
    alpha = float(np.linalg.eigvalsh(0.5 * (B + B.T))[0])
    return beta, alpha, asym, wmin, wmax


def full_mode(n, eta0):
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A.toarray()
    nc = mesh.nc
    G = build_gram(sch, 3).toarray()
    Gg, Gj = build_gram_parts(sch, 3)
    Gg = Gg.toarray(); Gj = Gj.toarray()
    Gh, wmin, wmax = sym_inv_sqrt(G)
    B = Gh @ A @ Gh
    symB = 0.5 * (B + B.T)

    ev, EV = np.linalg.eigh(symB)
    alpha = float(ev[0])
    x_alpha = Gh @ EV[:, 0]

    # beta singular vectors via symmetric eig of B^T B / B B^T
    w2, V2 = np.linalg.eigh(B.T @ B)
    beta = float(np.sqrt(max(w2[0], 0.0)))
    x_beta = Gh @ V2[:, 0]                # right singular vector
    w3, V3 = np.linalg.eigh(B @ B.T)
    y_beta = Gh @ V3[:, 0]                # left singular vector

    def ebreak(x):
        xGx = float(x @ G @ x)
        return float(x @ Gg @ x) / xGx, float(x @ Gj @ x) / xGx

    def ring_mass(x):
        m = np.zeros(n)
        for k in range(nc):
            m[ring_index(k // n, k % n, n)] += x[k] ** 2
        return m / float(x @ x)

    return dict(n=n, eta0=eta0, alpha=alpha, beta=beta,
                x_alpha=x_alpha, x_beta=x_beta, y_beta=y_beta,
                grad_alpha=ebreak(x_alpha)[0], jump_alpha=ebreak(x_alpha)[1],
                grad_beta=ebreak(x_beta)[0], jump_beta=ebreak(x_beta)[1],
                ring_alpha=ring_mass(x_alpha), ring_beta=ring_mass(x_beta))


def coarse_plot(x, n):
    xa = x.reshape(n, n)
    m = np.abs(xa).max()
    out = []
    for i in range(n):
        line = ""
        for j in range(n):
            v = xa[i, j]
            if m == 0:
                c = " "
            else:
                t = v / m
                if t > 0.5: c = "#"
                elif t > 0.15: c = "+"
                elif t > 0.0: c = "."
                elif t > -0.15: c = "-"
                elif t > -0.5: c = "o"
                else: c = "@"
            line += c
        out.append(line)
    return "\n".join(out)


def periodic_alpha(n_ref, eta0, grid_n=96):
    mesh = structured_quad(n_ref)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A
    G = build_gram(sch, 3)
    c = n_ref // 2
    k = c * n_ref + c
    row = np.asarray(A[k].toarray()).ravel()
    stA = {(cc // n_ref - c, cc % n_ref - c): row[cc]
           for cc in np.nonzero(row)[0]}
    grow = np.asarray(G[k].toarray()).ravel()
    stG = {(cc // n_ref - c, cc % n_ref - c): grow[cc]
           for cc in np.nonzero(grow)[0]}

    th = 2.0 * np.pi * np.arange(grid_n) / grid_n
    lam = np.zeros((grid_n, grid_n), dtype=complex)
    g = np.zeros((grid_n, grid_n), dtype=complex)
    for (ox, oy), v in stA.items():
        lam += v * np.exp(1j * (ox * th[:, None] + oy * th[None, :]))
    for (ox, oy), v in stG.items():
        g += v * np.exp(1j * (ox * th[:, None] + oy * th[None, :]))

    lam_imag = np.abs(lam.imag).max()
    g_imag = np.abs(g.imag).max()
    lam = lam.real; g = g.real
    mask = np.ones((grid_n, grid_n), dtype=bool)
    mask[0, 0] = False
    ratio = lam[mask] / g[mask]
    amin = float(ratio.min())
    imin = int(np.argmin(ratio))
    mxs, mys = np.nonzero(mask)
    mx, my = mxs[imin], mys[imin]
    lam_min = float(lam[mask].min())
    return dict(eta0=eta0, alpha_periodic=amin, lam_min=lam_min,
                argmin=(mx, my, grid_n), lam_imag=lam_imag, g_imag=g_imag)


def main():
    np.set_printoptions(precision=6, suppress=True, linewidth=160)
    which = sys.argv[1] if len(sys.argv) > 1 else "all"

    if which in ("all", "sec1"):
        print("=" * 92)
        print("SECTION 1: reproduce beta_h / alpha_h  (quad, P2, Lam=I)")
        print("=" * 92)
        print(f"{'eta0':>5} {'n':>3} {'beta':>12} {'alpha':>12} {'asym(A)':>10}")
        for eta0 in (1.0, 4.0, 10.0, 40.0):
            for n in (8, 16, 32, 64):
                beta, alpha, asym, wmin, wmax = fast_diag(n, eta0)
                print(f"{eta0:5g} {n:3d} {beta:12.6e} {alpha:12.6e} {asym:10.3e}")

    if which in ("all", "sec2"):
        print()
        print("=" * 92)
        print("SECTION 2: dominant mode characterization (alpha eigenvector)")
        print("=" * 92)
        for eta0 in (10.0, 40.0):
            for n in (16, 32):
                r = full_mode(n, eta0)
                print(f"\n--- eta0={eta0:g} n={n}  alpha={r['alpha']:.4e} beta={r['beta']:.4e}")
                print(f"    energy (alpha mode): grad={r['grad_alpha']:.4f} jump={r['jump_alpha']:.4f}")
                print(f"    ring mass (alpha): " +
                      " ".join(f"r{k}={r['ring_alpha'][k]:.3f}" for k in range(min(4, n // 2))))
                print(coarse_plot(r['x_alpha'], n))
                print(f"    energy (beta mode): grad={r['grad_beta']:.4f} jump={r['jump_beta']:.4f}")

    if which in ("all", "sec3"):
        print()
        print("=" * 92)
        print("SECTION 3: periodic operator alpha_h (torus, DFT)")
        print("=" * 92)
        for eta0 in (1.0, 4.0, 10.0, 40.0):
            p = periodic_alpha(24, eta0)
            mx, my, gn = p['argmin']
            print(f"eta0={eta0:5g}  alpha_periodic={p['alpha_periodic']:.6e}  "
                  f"min_lambda={p['lam_min']:.6e}  argmin_mode=({mx},{my})/{gn}  "
                  f"imag(lam)={p['lam_imag']:.1e} imag(g)={p['g_imag']:.1e}")


if __name__ == "__main__":
    main()
