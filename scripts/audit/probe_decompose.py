#!/usr/bin/env python3
"""Probe: decompose bounded P2 operator into diffusion vs penalty, and test
boundary fixes.  New file only; does not modify production code.

A = A_diff + A_pen, where
  A_diff:  -n . (Lam grad v) flux (interior {{..}}/2, boundary -n.grad v)
  A_pen:   eta * [v] flux (interior jump, boundary v_K)

alpha_diff = lambda_min(sym(G^{-1/2} A_diff G^{-1/2}))
alpha_pen  = lambda_min(sym(G^{-1/2} A_pen  G^{-1/2}))
and the Rayleigh values on the alpha eigenmode x:  x^T A_diff x, x^T A_pen x
(normalized so x^T G x = 1).
"""
from __future__ import annotations
import os, sys
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme, _mom_grad_rows, _mom_val_row
from cim_fvm.recovery import Recovery
from cim_fvm.quadrature import _monomials, poly_integral

sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram, gauss_legendre  # noqa: E402

I = np.eye(2)


def assemble(mesh, eta0, degree="P2", bnd_eta_scale=1.0, rec=None):
    """Assemble A_diff and A_pen (nc x nc csr) for a given recovery.

    bnd_eta_scale rescales eta on boundary faces only.
    """
    nc = mesh.nc
    smag = 1.0
    if rec is None:
        rec = Recovery(mesh, degree=degree)
    pdeg = rec.pdeg
    ndof = rec.ndof
    mons = _monomials(pdeg)
    maps = []
    for k in range(nc):
        pat, B = rec.dof_map(k)
        maps.append((np.array(pat, dtype=int), B))
    mom_cent = []
    rule = "T3" if pdeg <= 2 else "T7"
    for k in range(nc):
        xK = mesh.centroids[k]
        area = mesh.areas[k]
        cent = {}
        for (a, b) in mons:
            if a + b >= 2:
                f = (lambda x, a=a, b=b, xK=xK:
                     (x[0] - xK[0]) ** a * (x[1] - xK[1]) ** b)
                cent[(a, b)] = poly_integral(mesh, k, f, rule=rule) / area
        mom_cent.append(cent)

    def contrib(k):
        idx, B = maps[k]
        C = np.zeros((ndof, len(idx)))
        C[0, list(idx).index(k)] = 1.0
        C[1:] = B
        return idx, C

    def face_pts(v0, v1):
        p0 = mesh.points[v0]; p1 = mesh.points[v1]
        ln = float(np.hypot(p1[0] - p0[0], p1[1] - p0[1]))
        mid = 0.5 * (p0 + p1); tvec = (p1 - p0) / ln
        out = []
        for xi, wi in zip([-np.sqrt(3/5), 0.0, np.sqrt(3/5)], [5/9, 8/9, 5/9]):
            x = mid + 0.5 * xi * ln * tvec
            out.append((x, 0.5 * wi * ln))
        return out

    contribs = [contrib(k) for k in range(nc)]
    rD = [[], [], []]
    rP = [[], [], []]

    def add(arr, r, c, v):
        arr[0].append(r); arr[1].append(c); arr[2].append(v)

    for (cA, cB, v0, v1, mid, ln, nA) in mesh.faces:
        hsig = mesh.h_cell(cA) if cB < 0 else max(mesh.h_cell(cA), mesh.h_cell(cB))
        eta = eta0 * smag / hsig
        if cB < 0:
            eta *= bnd_eta_scale
        gpts = face_pts(v0, v1)
        if cB >= 0:
            for (K, L) in ((cA, cB), (cB, cA)):
                n = nA if K == cA else -nA
                idxK, CK = contribs[K]; idxL, CL = contribs[L]
                dK = np.zeros(len(idxK)); pK = np.zeros(len(idxK))
                dL = np.zeros(len(idxL)); pL = np.zeros(len(idxL))
                for x, w in gpts:
                    xiK = mesh.xi(K, x); xiL = mesh.xi(L, x)
                    gK = _mom_grad_rows(mons, xiK) @ CK
                    gL = _mom_grad_rows(mons, xiL) @ CL
                    vK = _mom_val_row(mons, xiK, mom_cent[K]) @ CK
                    vL = _mom_val_row(mons, xiL, mom_cent[L]) @ CL
                    dK += w * (-0.5 * n @ gK)
                    dL += w * (-0.5 * n @ gL)
                    pK += w * eta * vK
                    pL += w * (-eta * vL)
                for j, cj in zip(idxK, dK): add(rD, K, j, cj)
                for j, cj in zip(idxL, dL): add(rD, K, j, cj)
                for j, cj in zip(idxK, pK): add(rP, K, j, cj)
                for j, cj in zip(idxL, pL): add(rP, K, j, cj)
        else:
            K = cA; n = nA
            idxK, CK = contribs[K]
            dK = np.zeros(len(idxK)); pK = np.zeros(len(idxK))
            for x, w in gpts:
                xiK = mesh.xi(K, x)
                gK = _mom_grad_rows(mons, xiK) @ CK
                vK = _mom_val_row(mons, xiK, mom_cent[K]) @ CK
                dK += w * (-n @ gK)
                pK += w * eta * vK
            for j, cj in zip(idxK, dK): add(rD, K, j, cj)
            for j, cj in zip(idxK, pK): add(rP, K, j, cj)

    import scipy.sparse as sp
    Ad = sp.coo_matrix((rD[2], (rD[0], rD[1])), shape=(nc, nc)).tocsr()
    Ap = sp.coo_matrix((rP[2], (rP[0], rP[1])), shape=(nc, nc)).tocsr()
    return Ad, Ap, rec


def sym_inv_sqrt(G_d):
    w, V = np.linalg.eigh(G_d)
    return (V / np.sqrt(w)) @ V.T


def alpha_of(X, G, Gh):
    B = Gh @ X @ Gh
    return float(np.linalg.eigvalsh(0.5 * (B + B.T))[0])


def main():
    np.set_printoptions(precision=6, suppress=True, linewidth=160)
    for eta0 in (10.0, 40.0):
        for n in (16, 32):
            mesh = structured_quad(n)
            sch = Scheme(mesh, I, eta0=eta0, degree="P2")
            A = sch.A.toarray()
            G = build_gram(sch, 3).toarray()
            Gh = sym_inv_sqrt(G)
            Ad, Ap, _ = assemble(mesh, eta0, degree="P2")
            Ad = Ad.toarray(); Ap = Ap.toarray()
            # sanity: A == Ad + Ap
            err = np.linalg.norm(A - (Ad + Ap)) / np.linalg.norm(A)

            alpha = alpha_of(A, G, Gh)
            aD = alpha_of(Ad, G, Gh)
            aP = alpha_of(Ap, G, Gh)

            # Rayleigh values on the alpha eigenmode
            B = Gh @ A @ Gh
            ev, EV = np.linalg.eigh(0.5 * (B + B.T))
            x = Gh @ EV[:, 0]
            rD = float(x @ Ad @ x)      # diffusion part (x^T G x = 1)
            rP = float(x @ Ap @ x)      # penalty part
            rA = float(x @ A @ x)
            print(f"eta0={eta0:5g} n={n:3d}  A==Ad+Ap err={err:.1e}  "
                  f"alpha={alpha:+.4e}  alpha_diff={aD:+.4e}  alpha_pen={aP:+.4e}  "
                  f"mode: D={rD:+.4f} P={rP:+.4f} sum={rA:+.4f}")


if __name__ == "__main__":
    main()
