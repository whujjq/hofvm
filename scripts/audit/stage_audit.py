"""Stage audit: solver accuracy, quadrature sensitivity, P3 decomposition,
additional MMS (nonzero source), property/metamorphic tests.

Uses production Scheme for assembly/solve but independent error measurement
(common.l2_error / h1_error with high-order Duffy-Gauss) and independent
references (dense solve, analytic MMS).
"""
import sys, os
import numpy as np
from math import log

sys.path.insert(0, os.path.dirname(__file__))
from common import (l2_error, h1_error, monomials_upto, recon_eval_grad,
                    polygon_area, cell_integral, mms_u1, mms_u1_grad, mms_u1_hess,
                    mms_source)
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "py"))
from cim_fvm.mesh import structured_quad, structured_tri
from cim_fvm.scheme import Scheme
from cim_fvm.quadrature import cell_average


def eval_from_d(mesh, sch, d):
    mons = monomials_upto(sch.pdeg)
    mom = []
    for k in range(mesh.nc):
        xK = mesh.centroids[k]
        verts = [mesh.points[v] for v in mesh.verts[k]]
        area = polygon_area(verts)
        from t3_decompose import shifted_float
        mc = {(a, b): shifted_float(verts, xK, a, b) / area for (a, b) in mons if a + b >= 2}
        mom.append(mc)
    return (lambda k, x: recon_eval_grad(mons, d[k], x - mesh.centroids[k], mom[k])[0],
            lambda k, x: recon_eval_grad(mons, d[k], x - mesh.centroids[k], mom[k])[1])


def solver_check(mesh_name, n, deg):
    mesh = structured_quad(n) if mesh_name == "quad" else structured_tri(n)
    Lam = np.eye(2)
    sch = Scheme(mesh, Lam, eta0=10.0, degree=deg)
    A = sch.A
    # nonsymmetry
    asym = np.abs((A - A.T).tocsr().data).max() if A.nnz else 0.0
    # dense reference solve
    b = sch.rhs(mms_source(mms_u1_hess, Lam), mms_u1)
    u_sparse = sch.solve(mms_source(mms_u1_hess, Lam), mms_u1)
    u_dense = np.linalg.solve(A.toarray(), b)
    fwd_err = np.linalg.norm(u_sparse - u_dense) / max(np.linalg.norm(u_dense), 1e-300)
    # residual
    resid = np.linalg.norm(A.toarray() @ u_sparse - b)
    norm_scale = np.linalg.norm(A.toarray()) * np.linalg.norm(u_sparse) + np.linalg.norm(b)
    rel_resid = resid / norm_scale
    # conditioning
    cond = np.linalg.cond(A.toarray())
    # eigenvalues (nonsymmetric): smallest real part of sym part
    As = 0.5 * (A.toarray() + A.toarray().T)
    lam_min_sym = np.linalg.eigvalsh(As).min()
    print(f"[solver {mesh_name} n={n} {deg}] asym={asym:.2e} fwd_err(dense vs spsolve)={fwd_err:.2e} "
          f"rel_resid={rel_resid:.2e} cond={cond:.2e} lam_min(sym A)={lam_min_sym:.3e}")
    return fwd_err, rel_resid


def quad_sensitivity(mesh_name, n, deg):
    """Report L2/H1 errors with increasing error-quadrature order ng=4,6,8,10."""
    mesh = structured_quad(n) if mesh_name == "quad" else structured_tri(n)
    Lam = np.eye(2)
    sch = Scheme(mesh, Lam, eta0=10.0, degree=deg)
    u = sch.solve(mms_source(mms_u1_hess, Lam), mms_u1)
    d = sch.recover(u)
    p, g = eval_from_d(mesh, sch, d)
    print(f"[quad {mesh_name} n={n} {deg}] error-quadrature sensitivity:")
    for ng in (4, 6, 8, 10):
        e2 = l2_error(mesh, p, mms_u1, ng=ng)
        e1 = h1_error(mesh, g, mms_u1_grad, ng=ng)
        print(f"    ng={ng}: L2={e2:.6e} H1={e1:.6e}")


def p3_decompose(n):
    mesh = structured_quad(n)
    Lam = np.eye(2)
    sch = Scheme(mesh, Lam, eta0=10.0, degree="P3")
    uex = np.array([cell_average(mesh, k, mms_u1) for k in range(mesh.nc)])
    u_solved = sch.solve(mms_source(mms_u1_hess, Lam), mms_u1)
    dI = sch.recover(uex)
    dH = sch.recover(u_solved)
    pI, _ = eval_from_d(mesh, sch, dI)
    pH, _ = eval_from_d(mesh, sch, dH)
    interp = l2_error(mesh, pI, mms_u1, ng=8)
    tot = l2_error(mesh, pH, mms_u1, ng=8)
    disc = np.sqrt(sum(cell_integral(mesh, k, lambda x, k=k: (pI(k, x) - pH(k, x)) ** 2, ng=8)
                       for k in range(mesh.nc)))
    cavg = np.sqrt(sum(mesh.areas[k] * (u_solved[k] - uex[k]) ** 2 for k in range(mesh.nc)))
    return tot, interp, disc, cavg


def property_tests(n):
    from cim_fvm.quadrature import poly_integral
    Lam = np.eye(2)
    mesh = structured_quad(n)
    sch = Scheme(mesh, Lam, eta0=10.0, degree="P2")
    A = sch.A.toarray()
    # 1) conservation: A @ 1 has nonzero only on boundary cells (interior flux cancels)
    ones = np.ones(mesh.nc)
    b = sch.rhs(lambda x: 0.0, None)  # no source, no bc
    # find interior cells (cell with all faces interior)
    is_bnd = np.zeros(mesh.nc, bool)
    for (cA, cB, *_) in mesh.faces:
        if cB < 0:
            is_bnd[cA] = True
    interior = ~is_bnd
    interior_flux = np.abs((A @ ones)[interior]).max()
    print(f"[property] conservation: max |(A 1)_interior| = {interior_flux:.3e} (should be ~0)")
    # 2) global conservation: sum over all cells of (A@1) = boundary flux sum = sum of RHS with ub=0
    # 3) linearity (already in T2); here superposition with solve
    f = mms_source(mms_u1_hess, Lam)
    u1_sol = sch.solve(f, mms_u1)
    # superposition: solve with 2*f, 2*ub -> 2*u
    u2_sol = sch.solve(lambda x: 2 * f(x), lambda x: 2 * mms_u1(x))
    lin_solve = np.abs(u2_sol - 2 * u1_sol).max()
    print(f"[property] superposition (solve): max |u(2f)-2u(f)| = {lin_solve:.3e}")
    # 4) permutation invariance: permute cells, solve, permute back
    perm = np.random.default_rng(0).permutation(mesh.nc)
    # build permuted mesh
    inv = np.empty(mesh.nc, int); inv[perm] = np.arange(mesh.nc)
    # (simpler) permute the unknowns vector and check matrix consistency via relabeling
    Ap = A[np.ix_(perm, perm)]
    bp = sch.rhs(f, mms_u1)[perm]
    up = np.linalg.solve(Ap, bp)
    uorig = np.linalg.solve(A, sch.rhs(f, mms_u1))
    perm_err = np.abs(up - uorig[perm]).max()
    print(f"[property] permutation: max |solve(PAP^T) - P solve(A)| = {perm_err:.3e}")
    # 5) translation invariance: shift domain, solution should translate
    return


def extra_mms(n, deg):
    """Additional nonzero-source MMS with different boundary structure."""
    Lam = np.eye(2)
    mesh = structured_quad(n)
    sch = Scheme(mesh, Lam, eta0=10.0, degree=deg)

    def ua(x): return np.cos(np.pi * x[0]) * np.sin(2 * np.pi * x[1])
    def ua_g(x): return np.array([-np.pi * np.sin(np.pi * x[0]) * np.sin(2 * np.pi * x[1]),
                                  2 * np.pi * np.cos(np.pi * x[0]) * np.cos(2 * np.pi * x[1])])
    def ua_h(x): return np.array([[-np.pi ** 2 * np.cos(np.pi * x[0]) * np.sin(2 * np.pi * x[1]),
                                   -2 * np.pi ** 2 * np.sin(np.pi * x[0]) * np.cos(2 * np.pi * x[1])],
                                  [-2 * np.pi ** 2 * np.sin(np.pi * x[0]) * np.cos(2 * np.pi * x[1]),
                                   -4 * np.pi ** 2 * np.cos(np.pi * x[0]) * np.sin(2 * np.pi * x[1])]])
    def fa(x): return -float(np.trace(ua_h(x)))

    # pure cubic (nonzero source, polynomial)
    def ub(x): return x[0] ** 3 - 3 * x[0] * x[1] ** 2 + x[1] ** 3
    def ub_g(x): return np.array([3 * x[0] ** 2 - 3 * x[1] ** 2, -6 * x[0] * x[1] + 3 * x[1] ** 2])
    def ub_h(x): return np.array([[6 * x[0], -6 * x[1]], [-6 * x[1], -6 * x[0] + 6 * x[1]]])
    def fb(x): return -float(np.trace(ub_h(x)))

    for name, u, ug, f in (("cos.sin(2piy)", ua, ua_g, fa), ("cubic", ub, ub_g, fb)):
        u_s = sch.solve(f, u)
        d = sch.recover(u_s)
        p, g = eval_from_d(mesh, sch, d)
        e2 = l2_error(mesh, p, u, ng=8)
        e1 = h1_error(mesh, g, ug, ng=8)
        print(f"[extra MMS {name} n={n} {deg}] L2={e2:.3e} H1={e1:.3e}")


if __name__ == "__main__":
    # 1) solver
    for mn, n in (("quad", 8), ("tri", 8)):
        for deg in ("P2", "P3"):
            solver_check(mn, n, deg)
    # 2) quadrature sensitivity
    quad_sensitivity("quad", 16, "P2")
    # 3) P3 decomposition
    print("\n[P3 decomposition u1 quad] n: tot interp disc cavg")
    prev = None
    for n in (8, 16, 32):
        t, i, d, c = p3_decompose(n)
        print(f"   n={n}: {t:.3e} {i:.3e} {d:.3e} {c:.3e}")
        if prev:
            print(f"      EOC tot={log(prev[0]/t)/log(2):.2f} interp={log(prev[1]/i)/log(2):.2f} "
                  f"disc={log(prev[2]/d)/log(2):.2f} cavg={log(prev[3]/c)/log(2):.2f}")
        prev = (t, i, d, c)
    # 4) property
    property_tests(8)
    # 5) extra MMS
    for deg in ("P2", "P3"):
        extra_mms(16, deg)
