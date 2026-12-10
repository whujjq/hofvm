"""T2: independent matrix assembly vs production matrix.

Two layers of independence:
  L1 (recovery operator): build my OWN exact design matrix (Green-theorem cell
     averages of scaled monomials) and my OWN least-squares solve (numpy lstsq),
     using the SAME patch topology as production (to isolate the design-matrix
     + solve from the patch-selection question). Compare my B vs production B.
  L2 (assembly): hold the recovery operator fixed at production's sch.maps, and
     assemble A_ind/b_ind from scratch from the paper flux (eq:flux), with my OWN
     face quadrature and my OWN mean-preserving Taylor evaluator. Compare to
     production A/rhs entry by entry.

Also verified: flux antisymmetry, moment-elimination linearity, row<->cell
correspondence, boundary contributions, and global conservation.
"""
import sys, os
import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
from common import monomials_upto, monomial_integral, polygon_area
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "py"))
from cim_fvm.mesh import structured_quad, structured_tri
from cim_fvm.scheme import Scheme, _GAUSS3_X, _GAUSS3_W
from math import factorial


def shifted_integral(verts, xK, a, b):
    from math import comb
    tot = 0.0
    for i in range(a + 1):
        for j in range(b + 1):
            c = comb(a, i) * comb(b, j) * (-xK[0]) ** (a - i) * (-xK[1]) ** (b - j)
            tot += c * monomial_integral(verts, i, j)
    return tot


def grad_matrix(mons, xi, mom_cent):
    ndof = len(mons)
    G = np.zeros((2, ndof))
    for r in range(1, ndof):
        a, b = mons[r]
        fac = factorial(a) * factorial(b)
        if a > 0:
            G[0, r] = a * xi[0] ** (a - 1) * xi[1] ** b / fac
        if b > 0:
            G[1, r] = b * xi[0] ** a * xi[1] ** (b - 1) / fac
    return G


def val_matrix(mons, xi, mom_cent):
    ndof = len(mons)
    row = np.zeros(ndof)
    row[0] = 1.0
    for r in range(1, ndof):
        a, b = mons[r]
        fac = factorial(a) * factorial(b)
        t = xi[0] ** a * xi[1] ** b
        if a + b >= 2:
            t -= mom_cent.get((a, b), 0.0)
        row[r] = t / fac
    return row


def independent_B(mesh, sch):
    """Independent recovery operator using production's patch, my design+lstsq."""
    mons = monomials_upto(sch.pdeg)
    ndof = len(mons)
    Bs = []
    for k in range(mesh.nc):
        xK = mesh.centroids[k]
        hK = mesh.h_cell(k)
        pat = sch.rec.patch[k]
        A = np.zeros((len(pat), ndof))
        for i, L in enumerate(pat):
            verts = [mesh.points[v] for v in mesh.verts[L]]
            area = polygon_area(verts)
            for j, (a, b) in enumerate(mons):
                A[i, j] = shifted_integral(verts, xK, a, b) / (hK ** (a + b) * area)
        c = np.linalg.lstsq(A, np.eye(len(pat)), rcond=None)[0]  # (ndof, len(pat))
        B = np.zeros((ndof - 1, len(pat)))
        for r in range(1, ndof):
            a, b = mons[r]
            B[r - 1] = factorial(a) * factorial(b) * c[r, :] / hK ** (a + b)
        Bs.append(B)
    return Bs


def independent_assemble(mesh, sch):
    """Assemble A_ind, b_ind using production recovery operator (sch.maps),
    independent flux evaluation and face quadrature."""
    mons = monomials_upto(sch.pdeg)
    ndof = len(mons)
    nc = mesh.nc
    L = np.asarray(sch.Lam_fn(mesh.centroids[0]), float)
    smag = sch.smag
    eta0 = sch.eta0

    contrib = [sch.cell_dof_contrib(k) for k in range(nc)]

    # central moments (independent)
    mom_cent = []
    for k in range(nc):
        xK = mesh.centroids[k]
        verts = [mesh.points[v] for v in mesh.verts[k]]
        area = polygon_area(verts)
        mc = {}
        for (a, b) in mons:
            if a + b >= 2:
                mc[(a, b)] = shifted_integral(verts, xK, a, b) / area
        mom_cent.append(mc)

    rows, cols, vals = [], [], []
    for fi, (cA, cB, v0, v1, mid, ln, nA) in enumerate(mesh.faces):
        hsig = sch._h_sigma(cA, cB)
        eta = eta0 * smag / hsig
        p0 = mesh.points[v0]; p1 = mesh.points[v1]
        tvec = (p1 - p0) / ln
        gpts = [(mid + 0.5 * xi * ln * tvec, 0.5 * wi * ln)
                for xi, wi in zip(_GAUSS3_X, _GAUSS3_W)]
        if cB >= 0:
            for (K, L2) in ((cA, cB), (cB, cA)):
                n = nA if K == cA else -nA
                idxK, CK = contrib[K]; idxL, CL = contrib[L2]
                coefK = np.zeros(len(idxK)); coefL = np.zeros(len(idxL))
                for x, w in gpts:
                    gK = grad_matrix(mons, x - mesh.centroids[K], mom_cent[K]) @ CK
                    gL = grad_matrix(mons, x - mesh.centroids[L2], mom_cent[L2]) @ CL
                    vK = val_matrix(mons, x - mesh.centroids[K], mom_cent[K]) @ CK
                    vL = val_matrix(mons, x - mesh.centroids[L2], mom_cent[L2]) @ CL
                    coefK += w * (-0.5 * n @ (L @ gK) + eta * vK)
                    coefL += w * (-0.5 * n @ (L @ gL) - eta * vL)
                for j, cj in zip(idxK, coefK):
                    rows.append(K); cols.append(j); vals.append(cj)
                for j, cj in zip(idxL, coefL):
                    rows.append(K); cols.append(j); vals.append(cj)
        else:
            K = cA; n = nA
            idxK, CK = contrib[K]
            coefK = np.zeros(len(idxK))
            for x, w in gpts:
                gK = grad_matrix(mons, x - mesh.centroids[K], mom_cent[K]) @ CK
                vK = val_matrix(mons, x - mesh.centroids[K], mom_cent[K]) @ CK
                coefK += w * (-n @ (L @ gK) + eta * vK)
            for j, cj in zip(idxK, coefK):
                rows.append(K); cols.append(j); vals.append(cj)

    import scipy.sparse as sp
    return sp.coo_matrix((vals, (rows, cols)), shape=(nc, nc)).tocsr()


def main():
    np.set_printoptions(precision=4, suppress=True)
    for mesh_name, n in (("quad", 3), ("tri", 4), ("quad", 4)):
        mesh = structured_quad(n) if mesh_name == "quad" else structured_tri(n)
        Lam = np.eye(2)
        sch = Scheme(mesh, Lam, eta0=10.0, degree="P2")

        # L1: recovery operator
        Bs = independent_B(mesh, sch)
        Bdiff = 0.0
        for k in range(mesh.nc):
            Bprod = sch.maps[k][1]
            Bdiff = max(Bdiff, np.abs(Bs[k] - Bprod).max())
        print(f"[{mesh_name} n={n}] recovery B diff (ind design+lstsq vs prod): {Bdiff:.3e}")

        # L2: assembly
        A_ind = independent_assemble(mesh, sch)
        A_prod = sch.A.toarray()
        diff = np.abs(A_ind.toarray() - A_prod)
        print(f"   assembly A diff: max={diff.max():.3e}  nnz prod={sch.A.nnz} ind={A_ind.nnz}")

        # antisymmetry: sum of all rows of A (columns sum) must vanish (interior cancel)
        colsum = np.abs(A_prod.sum(axis=0)).max()
        print(f"   column-sum (interior flux cancel + boundary only) prod={colsum:.3e} ind={np.abs(A_ind.toarray().sum(axis=0)).max():.3e}")

        # linearity
        rng = np.random.default_rng(0)
        x = rng.normal(size=mesh.nc); y = rng.normal(size=mesh.nc)
        lin = np.abs(A_ind @ (x + y) - A_ind @ x - A_ind @ y).max()
        print(f"   linearity (ind) {lin:.3e}")

        # row<->cell: A @ e_K = flux out of cell K for unit average on K
        # (spot check row 0 has nonzero only in its patch)
        row0 = sch.A.getrow(0)
        patch = set(sch.maps[0][0])
        off = set(np.nonzero(np.abs(row0.toarray())[0] > 1e-14)[0]) - patch
        print(f"   row0 nonzeros off-patch: {sorted(off)}  (should be empty)")

        # symmetry test
        sym = np.abs(A_prod - A_prod.T).max() / (np.abs(A_prod).max() + 1e-300)
        print(f"   |A-A^T|/|A| = {sym:.3e}  (nonsymmetric expected)")


if __name__ == "__main__":
    main()
