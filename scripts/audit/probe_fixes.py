#!/usr/bin/env python3
"""Probe: boundary fixes for alpha_h > 0 at large eta0.

Tests (all boundary-local, interior flux/penalty unchanged):
  (a) boundary penalty scaling: bnd_eta_scale on boundary faces only
  (b) boundary recovery patch: min_rings=2/3 for boundary (ring-0) cells only
  (c) corner treatment: extra eta scale on the 4 corner cells' boundary faces

Reports alpha_h / beta_h for each.
"""
from __future__ import annotations
import os, sys
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "py"))
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme, _mom_grad_rows, _mom_val_row
from cim_fvm.recovery import Recovery
from probe_decompose import assemble, sym_inv_sqrt, alpha_of

sys.path.insert(0, os.path.join(ROOT, "scripts"))
from infsup_diagnostic import build_gram  # noqa: E402

I = np.eye(2)


class HybridRec:
    """Boundary (ring-0) cells use min_rings=bnd_rings; others use min_rings=1."""
    def __init__(self, mesh, degree, bnd_rings):
        self.mesh = mesh
        self.degree = degree
        self.rec1 = Recovery(mesh, degree=degree, min_rings=1)
        self.recB = Recovery(mesh, degree=degree, min_rings=bnd_rings)
        self.pdeg = self.rec1.pdeg
        self.ndof = self.rec1.ndof
        self.n = int(round(np.sqrt(mesh.nc)))

    def dof_map(self, k):
        i, j = k // self.n, k % self.n
        r = min(i, j, self.n - 1 - i, self.n - 1 - j)
        return self.recB.dof_map(k) if r == 0 else self.rec1.dof_map(k)


def assemble_fix(mesh, eta0, degree="P2", bnd_eta_scale=1.0,
                 corner_eta_scale=1.0, rec=None):
    """assemble() + corner eta scale (corner = ring-0 cell with 2 boundary faces)."""
    import numpy as np
    nc = mesh.nc
    gn = int(round(np.sqrt(nc)))
    smag = 1.0
    if rec is None:
        rec = Recovery(mesh, degree=degree)
    pdeg = rec.pdeg; ndof = rec.ndof
    mons = __import__("cim_fvm.quadrature", fromlist=["_monomials"])._monomials(pdeg)
    maps = [(np.array(p, dtype=int), B) for (p, B) in (rec.dof_map(k) for k in range(nc))]
    from cim_fvm.quadrature import poly_integral
    mom_cent = []
    rule = "T3" if pdeg <= 2 else "T7"
    for k in range(nc):
        xK = mesh.centroids[k]; area = mesh.areas[k]; cent = {}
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
        return [(mid + 0.5 * xi * ln * tvec, 0.5 * wi * ln)
                for xi, wi in zip([-np.sqrt(3/5), 0.0, np.sqrt(3/5)], [5/9, 8/9, 5/9])]

    contribs = [contrib(k) for k in range(nc)]
    rr, cc, vv = [], [], []

    def corner_cell(k):
        i, j = k // gn, k % gn
        return (i in (0, gn - 1)) and (j in (0, gn - 1))

    def add(r, c, v):
        rr.append(r); cc.append(c); vv.append(v)

    for (cA, cB, v0, v1, mid, ln, nA) in mesh.faces:
        hsig = mesh.h_cell(cA) if cB < 0 else max(mesh.h_cell(cA), mesh.h_cell(cB))
        eta = eta0 * smag / hsig
        if cB < 0:
            eta *= bnd_eta_scale
            if corner_cell(cA):
                eta *= corner_eta_scale
        gpts = face_pts(v0, v1)
        if cB >= 0:
            for (K, L) in ((cA, cB), (cB, cA)):
                n = nA if K == cA else -nA
                idxK, CK = contribs[K]; idxL, CL = contribs[L]
                coefK = np.zeros(len(idxK)); coefL = np.zeros(len(idxL))
                for x, w in gpts:
                    xiK = mesh.xi(K, x); xiL = mesh.xi(L, x)
                    gK = _mom_grad_rows(mons, xiK) @ CK
                    gL = _mom_grad_rows(mons, xiL) @ CL
                    vK = _mom_val_row(mons, xiK, mom_cent[K]) @ CK
                    vL = _mom_val_row(mons, xiL, mom_cent[L]) @ CL
                    coefK += w * (-0.5 * n @ gK + eta * vK)
                    coefL += w * (-0.5 * n @ gL - eta * vL)
                for j, cj in zip(idxK, coefK): add(K, j, cj)
                for j, cj in zip(idxL, coefL): add(K, j, cj)
        else:
            K = cA; n = nA
            idxK, CK = contribs[K]
            coefK = np.zeros(len(idxK))
            for x, w in gpts:
                xiK = mesh.xi(K, x)
                gK = _mom_grad_rows(mons, xiK) @ CK
                vK = _mom_val_row(mons, xiK, mom_cent[K]) @ CK
                coefK += w * (-n @ gK + eta * vK)
            for j, cj in zip(idxK, coefK): add(K, j, cj)

    import scipy.sparse as sp
    return sp.coo_matrix((vv, (rr, cc)), shape=(nc, nc)).tocsr()


def diag(mesh, eta0, A, G=None):
    from cim_fvm.scheme import Scheme
    if G is None:
        G = build_gram(Scheme(mesh, I, eta0=eta0, degree="P2"), 3).toarray()
    else:
        G = G.toarray() if hasattr(G, "toarray") else G
    Gh = sym_inv_sqrt(G)
    A = A.toarray() if hasattr(A, "toarray") else A
    B = Gh @ A @ Gh
    sv = np.linalg.svd(B, compute_uv=False)
    beta = float(sv[-1])
    alpha = float(np.linalg.eigvalsh(0.5 * (B + B.T))[0])
    return alpha, beta


def main():
    np.set_printoptions(precision=6, suppress=True, linewidth=160)
    for eta0 in (10.0, 40.0):
        for n in (16, 32):
            mesh = structured_quad(n)
            sch = Scheme(mesh, I, eta0=eta0, degree="P2")
            G = build_gram(sch, 3)
            A0 = sch.A
            a0, b0 = diag(mesh, eta0, A0, G)
            print(f"\n=== eta0={eta0:g} n={n}  baseline alpha={a0:+.4e} beta={b0:.4e}")

            # (a) boundary penalty scaling
            for s in (0.0, 0.1, 10.0, 100.0):
                A = assemble_fix(mesh, eta0, bnd_eta_scale=s)
                a, b = diag(mesh, eta0, A, G)
                print(f"  (a) bnd_eta_scale={s:6g}   alpha={a:+.4e} beta={b:.4e}")

            # (b) boundary min_rings
            for r in (2, 3):
                rec = HybridRec(mesh, "P2", r)
                A = assemble_fix(mesh, eta0, rec=rec)
                a, b = diag(mesh, eta0, A, G)
                print(f"  (b) bnd_min_rings={r}     alpha={a:+.4e} beta={b:.4e}")

            # (c) corner treatment
            for s in (10.0, 100.0):
                A = assemble_fix(mesh, eta0, corner_eta_scale=s)
                a, b = diag(mesh, eta0, A, G)
                print(f"  (c) corner_eta_scale={s:5g} alpha={a:+.4e} beta={b:.4e}")


if __name__ == "__main__":
    main()
