#!/usr/bin/env python3
"""Probe: separate symbols of gradient Gram and jump Gram, to check the discrete
trace estimate g_jump(theta) <= C_j * s(theta) (jump controlled by gradient), and
the constant gamma_D (gradient symbol = gamma_D * s). Read-only; new file.
"""
from __future__ import annotations
import os, sys
import numpy as np
import scipy.sparse as sp

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme, _mom_grad_rows, _mom_val_row
from cim_fvm.quadrature import fan_triangles, _rule
sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import gauss_legendre

I = np.eye(2)


def cell_quad(mesh, k, rule):
    for (a, b, c) in fan_triangles(mesh, k):
        ar = 0.5 * abs((b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0]))
        for (l, w) in _rule(rule):
            x = l[0]*a + l[1]*b + l[2]*c
            yield x, w*ar


def build_grad_gram(mesh, sch):
    rows, cols, vals = [], [], []
    for k in range(mesh.nc):
        idx, C = sch.cell_dof_contrib(k)
        local = np.zeros((len(idx), len(idx)))
        for x, wgt in cell_quad(mesh, k, "T3"):
            Gg = _mom_grad_rows(sch.mons, mesh.xi(k, x))
            gr = Gg @ C
            local += wgt * (gr.T @ gr)
        for i in range(len(idx)):
            for j in range(len(idx)):
                rows.append(idx[i]); cols.append(idx[j]); vals.append(local[i, j])
    return sp.coo_matrix((vals, (rows, cols)), shape=(mesh.nc, mesh.nc)).tocsr()


def build_jump_gram(mesh, sch):
    rows, cols, vals = [], [], []
    fx, fw = gauss_legendre(3)
    mons = sch.mons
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
                x = mid + 0.5*xi*ln*tvec
                vK = _mom_val_row(mons, mesh.xi(cA, x), sch.mom_cent[cA]) @ CK
                vL = _mom_val_row(mons, mesh.xi(cB, x), sch.mom_cent[cB]) @ CL
                j = np.concatenate([vK, -vL])
                local += (0.5*wi*ln)*eta*np.outer(j, j)
            for i in range(len(idx)):
                for j in range(len(idx)):
                    rows.append(idx[i]); cols.append(idx[j]); vals.append(local[i, j])
        else:
            idxK, CK = sch.cell_dof_contrib(cA)
            local = np.zeros((len(idxK), len(idxK)))
            for xi, wi in zip(fx, fw):
                x = mid + 0.5*xi*ln*tvec
                vK = _mom_val_row(mons, mesh.xi(cA, x), sch.mom_cent[cA]) @ CK
                local += (0.5*wi*ln)*eta*np.outer(vK, vK)
            for i in range(len(idxK)):
                for j in range(len(idxK)):
                    rows.append(idxK[i]); cols.append(idxK[j]); vals.append(local[i, j])
    return sp.coo_matrix((vals, (rows, cols)), shape=(mesh.nc, mesh.nc)).tocsr()


def stencil_of(M, n):
    i = n // 2
    k = i * n + i
    row = np.asarray(M[k].toarray()).ravel()
    st = {}
    for c in np.nonzero(row)[0]:
        ii, jj = c // n, c % n
        st[(ii - i, jj - i)] = row[c]
    return st


def sym_of(st):
    def f(thx, thy):
        return sum(v * np.exp(1j*(ox*thx + oy*thy)) for (ox, oy), v in st.items())
    return f


def main():
    np.set_printoptions(precision=8, suppress=True, linewidth=140)
    n = 24
    mesh = structured_quad(n)
    sch = Scheme(mesh, I, eta0=1.0, degree="P2")
    Gg = build_grad_gram(mesh, sch)
    Gj = build_jump_gram(mesh, sch)
    gg = sym_of(stencil_of(Gg, n))
    gj = sym_of(stencil_of(Gj, n))
    # note Gj symbol scales with eta0 (=mu); here eta0=1. For general mu multiply by mu.
    grid = np.linspace(0, 2*np.pi, 65)
    maxratio = 0.0
    maxpt = None
    gammaD_min, gammaD_max = 1e9, -1e9
    for thx in grid:
        for thy in grid:
            s = (1 - np.cos(thx)) + (1 - np.cos(thy))
            if s < 1e-12:
                continue
            gv = gg(thx, thy).real
            jv = gj(thx, thy).real
            r = jv / gv   # jump/gradient ratio at fixed mu=1
            if r > maxratio:
                maxratio = r
                maxpt = (thx, thy, gv, jv, s)
            if gv / s < gammaD_min:
                gammaD_min = gv / s
            if gv / s > gammaD_max:
                gammaD_max = gv / s
    print(f"gradient symbol g_grad/s  in [{gammaD_min:.5f}, {gammaD_max:.5f}]")
    print(f"max jump/grad ratio (mu=1) = {maxratio:.5f} at (thx,thy)=({maxpt[0]:.3f},{maxpt[1]:.3f}) "
          f"g_grad={maxpt[2]:.5f} g_jump={maxpt[3]:.5f} s={maxpt[4]:.5f}")
    print(f"so for general mu: g_jump = mu * (jump symbol at mu=1), ratio g_jump/g_grad <= {maxratio:.4f} * mu")


if __name__ == "__main__":
    main()
