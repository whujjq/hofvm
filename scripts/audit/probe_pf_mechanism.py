#!/usr/bin/env python3
"""Probe: mechanism of the worst beta_h mode v at eta0=40.
Decompose: energy (grad vs jump), penalty form P(v,v) (interior vs boundary),
Fourier content of v, and where the boundary-layer negative penalty lives.
Read-only; new file.
"""
from __future__ import annotations
import os, sys
import numpy as np
import scipy.sparse as sp

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme
sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram, gauss_legendre, cell_quad_points
from cim_fvm.scheme import _mom_grad_rows, _mom_val_row

I = np.eye(2)


def worst_mode(n, eta0):
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=eta0, degree="P2")
    A = sch.A.toarray()
    G = build_gram(sch, 3).toarray()
    w, V = np.linalg.eigh(G)
    Gh = (V / np.sqrt(w)) @ V.T
    S = Gh @ A @ Gh
    _, sv, Vt = np.linalg.svd(S)
    y = Vt[-1]
    v = Gh @ y
    v = v / np.sqrt(v @ G @ v)
    return mesh, sch, A, G, v


def grad_and_jump(mesh, sch, v):
    """Return (grad_energy, jump_energy) of v = R_h u, u = cell-average vector v."""
    # Assemble G_grad via the same loop as build_gram but only gradient.
    rows, cols, vals = [], [], []
    for k in range(mesh.nc):
        idx, C = sch.cell_dof_contrib(k)
        local = np.zeros((len(idx), len(idx)))
        for x, wgt in cell_quad_points(mesh, k, "T3"):
            xi = mesh.xi(k, x)
            Gg = _mom_grad_rows(sch.mons, xi)
            gr = Gg @ C
            local += wgt * (gr.T @ gr)
        for i in range(len(idx)):
            for j in range(len(idx)):
                rows.append(idx[i]); cols.append(idx[j]); vals.append(local[i, j])
    Gg = sp.coo_matrix((vals, (rows, cols)), shape=(mesh.nc, mesh.nc)).toarray()
    grad = float(v @ Gg @ v)
    jump = 1.0 - grad  # since ||v||_1h^2 = 1 and grad+jump = 1
    return grad, jump


def penalty_face_decomp(mesh, sch, v):
    """Decompose P(v,v) = <L^P v, \bar v> into interior-face and boundary-face parts."""
    eta0 = sch.eta0
    pdeg = sch.pdeg
    mons = sch.mons
    mom_cent = sch.mom_cent
    int_tot = 0.0
    bnd_tot = 0.0
    int_neg = 0.0
    bnd_neg = 0.0
    fx, fw = gauss_legendre(3)
    for (cA, cB, v0, v1, mid, ln, nA) in mesh.faces:
        hsig = mesh.h_cell(cA) if cB < 0 else max(mesh.h_cell(cA), mesh.h_cell(cB))
        eta = eta0 / hsig
        p0 = mesh.points[v0]; p1 = mesh.points[v1]
        tvec = (p1 - p0) / ln
        if cB >= 0:
            idxK, CK = sch.cell_dof_contrib(cA)
            idxL, CL = sch.cell_dof_contrib(cB)
            pK = np.zeros(len(idxK)); pL = np.zeros(len(idxL))
            for xi, wi in zip(fx, fw):
                x = mid + 0.5 * xi * ln * tvec
                vK = _mom_val_row(mons, mesh.xi(cA, x), mom_cent[cA]) @ CK
                vL = _mom_val_row(mons, mesh.xi(cB, x), mom_cent[cB]) @ CL
                pK += (0.5 * wi * ln) * eta * vK
                pL += (0.5 * wi * ln) * eta * vL
            flux = float(np.dot(pK, v[idxK])) - float(np.dot(pL, v[idxL]))  # int_sigma eta [p]
            contrib = flux * (v[cA] - v[cB])
            int_tot += contrib
            if contrib < 0:
                int_neg += contrib
        else:
            idxK, CK = sch.cell_dof_contrib(cA)
            pK = np.zeros(len(idxK))
            for xi, wi in zip(fx, fw):
                x = mid + 0.5 * xi * ln * tvec
                vK = _mom_val_row(mons, mesh.xi(cA, x), mom_cent[cA]) @ CK
                pK += (0.5 * wi * ln) * eta * vK
            flux = float(np.dot(pK, v[idxK]))
            contrib = flux * v[cA]
            bnd_tot += contrib
            if contrib < 0:
                bnd_neg += contrib
    return int_tot, bnd_tot, int_neg, bnd_neg


def fourier_content(v, n):
    f = np.fft.fft2(v.reshape(n, n))
    mag = np.abs(f)
    # report mass at low freq vs checkerboard vs high freq
    total = np.sum(mag ** 2)
    # checkerboard = (n//2, n//2)
    cb = mag[n // 2, n // 2] ** 2 / total
    # low freq (within 2 of DC, excluding DC)
    low = 0.0
    for i in range(n):
        for j in range(n):
            di = min(i, n - i); dj = min(j, n - j)
            if 0 < (di ** 2 + dj ** 2) <= 4:
                low += mag[i, j] ** 2
    low /= total
    dc = mag[0, 0] ** 2 / total
    return dc, low, cb


def main():
    np.set_printoptions(precision=6, suppress=True, linewidth=140)
    for eta0 in (10.0, 40.0):
        n = 32
        mesh, sch, A, G, v = worst_mode(n, eta0)
        grad, jump = grad_and_jump(mesh, sch, v)
        it, bt, ineg, bneg = penalty_face_decomp(mesh, sch, v)
        dc, low, cb = fourier_content(v, n)
        aP = it + bt
        print(f"eta0={eta0:g} n={n}:  energy grad={grad:.4f} jump={jump:.4f}")
        print(f"  P(v,v)={aP:+.5f} = interior({it:+.5f}) + boundary({bt:+.5f});  neg parts int={ineg:.5f} bnd={bneg:.5f}")
        print(f"  Fourier content: DC={dc:.4f} low={low:.4f} checkerboard={cb:.4f}")
    # also show v's penalty as function of distance for the negative mode at eta0=40
    mesh, sch, A, G, v = worst_mode(32, 40.0)
    print("\nper-ring squared mass of v (eta0=40 n=32):")
    m = np.zeros(16)
    for k in range(32 * 32):
        i, j = k // 32, k % 32
        d = min(i, j, 31 - i, 31 - j)
        m[d] += v[k] ** 2
    print("  ", " ".join(f"r{d}={m[d]:.3f}" for d in range(8)))


if __name__ == "__main__":
    main()
