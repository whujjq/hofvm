"""T3: separate the error sources (fast float version).

Decompose ||u - p_h|| = ||u - I_h u|| (reconstruction from EXACT cell avgs)
                    + ||I_h u - p_h|| (discrete error from the solve),
plus the cell-average error (sum_K |K| (u^h_K - exact_avg)^2)^{1/2}.

Independent high-order Gauss integrator for all norms; float monomial
integration for the central moments (exact to roundoff, no Fractions).
"""
import sys, os
import numpy as np
from math import comb, factorial

sys.path.insert(0, os.path.dirname(__file__))
from common import (monomials_upto, l2_error, h1_error, polygon_area,
                    cell_integral, mms_u1, mms_u1_grad, mms_u1_hess,
                    mms_u2, mms_u2_grad, mms_u2_hess, mms_source)
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "py"))
from cim_fvm.mesh import structured_quad, structured_tri
from cim_fvm.scheme import Scheme


def mon_int_float(vertices, a, b):
    # int_K x^a y^b dA by divergence theorem, float binomial expansion
    s = 0.0
    m = len(vertices)
    for i in range(m):
        x0, y0 = vertices[i]
        x1, y1 = vertices[(i + 1) % m]
        dx, dy = x1 - x0, y1 - y0
        # int_edge x^{a+1} y^b dy = dy * int_0^1 x^{a+1} y^b dt
        for i2 in range(a + 2):
            for j in range(b + 1):
                s += dy * comb(a + 1, i2) * comb(b, j) * x0 ** (a + 1 - i2) * dx ** i2 \
                     * y0 ** (b - j) * dy ** j / (i2 + j + 1)
    return s / (a + 1)


def shifted_float(vertices, xK, a, b):
    tot = 0.0
    for i in range(a + 1):
        for j in range(b + 1):
            tot += comb(a, i) * comb(b, j) * (-xK[0]) ** (a - i) * (-xK[1]) ** (b - j) \
                   * mon_int_float(vertices, i, j)
    return tot


def recon_eval_grad(mons, d, xi, mom_cent):
    p = d[0]
    g = np.zeros(2)
    for r in range(1, len(d)):
        a, b = mons[r]
        fac = factorial(a) * factorial(b)
        xa = xi[0] ** a * xi[1] ** b
        if a + b >= 2:
            xa -= mom_cent.get((a, b), 0.0)
        p += d[r] / fac * xa
        if a > 0:
            g[0] += d[r] / fac * a * xi[0] ** (a - 1) * xi[1] ** b
        if b > 0:
            g[1] += d[r] / fac * b * xi[0] ** a * xi[1] ** (b - 1)
    return p, g


def make_evaluators(mesh, sch, d):
    mons = monomials_upto(sch.pdeg)
    mom_cent = []
    for k in range(mesh.nc):
        xK = mesh.centroids[k]
        verts = [mesh.points[v] for v in mesh.verts[k]]
        area = polygon_area(verts)
        mc = {(a, b): shifted_float(verts, xK, a, b) / area
              for (a, b) in mons if a + b >= 2}
        mom_cent.append(mc)

    def p_of_x(k, x):
        return recon_eval_grad(mons, d[k], x - mesh.centroids[k], mom_cent[k])[0]

    def grad_of_x(k, x):
        return recon_eval_grad(mons, d[k], x - mesh.centroids[k], mom_cent[k])[1]
    return p_of_x, grad_of_x


def run_t3(mesh_name, n, case, deg="P2"):
    mesh = structured_quad(n) if mesh_name == "quad" else structured_tri(n)
    Lam = np.eye(2)
    uex = mms_u1 if case == "u1" else mms_u2
    uexg = mms_u1_grad if case == "u1" else mms_u2_grad
    uhess = mms_u1_hess if case == "u1" else mms_u2_hess
    f = mms_source(uhess, Lam)

    sch = Scheme(mesh, Lam, eta0=10.0, degree=deg)
    u_exact = np.array([cell_integral(mesh, k, uex, ng=8) / mesh.areas[k]
                        for k in range(mesh.nc)])
    u_solved = sch.solve(f, uex)
    d_exact = sch.recover(u_exact)
    d_h = sch.recover(u_solved)

    pI, gI = make_evaluators(mesh, sch, d_exact)
    pH, gH = make_evaluators(mesh, sch, d_h)

    tot = l2_error(mesh, pH, uex, ng=6)
    interp = l2_error(mesh, pI, uex, ng=6)
    disc = np.sqrt(sum(cell_integral(mesh, k, lambda x, k=k: (pI(k, x) - pH(k, x)) ** 2, ng=6)
                       for k in range(mesh.nc)))
    cavg = np.sqrt(sum(mesh.areas[k] * (u_solved[k] - u_exact[k]) ** 2
                       for k in range(mesh.nc)))
    h1t = h1_error(mesh, gH, uexg, ng=6)
    h1i = h1_error(mesh, gI, uexg, ng=6)
    return dict(tot=tot, interp=interp, disc=disc, cavg=cavg, h1t=h1t, h1i=h1i)


def main():
    for case in ("u1", "u2"):
        print(f"\n=== case {case} (P2, quad, Lam=I) ===")
        print(f"{'n':>4} {'||u-p_h||':>11} {'||u-Ihu||':>11} {'||Ihu-p_h||':>11} {'cellavg':>11} {'H1tot':>11} {'H1interp':>11}")
        prev = None
        for n in (8, 16, 32):
            r = run_t3("quad", n, case)
            print(f"{n:>4} {r['tot']:.3e} {r['interp']:.3e} {r['disc']:.3e} {r['cavg']:.3e} {r['h1t']:.3e} {r['h1i']:.3e}")
            if prev:
                print(f"    EOC tot={np.log(prev['tot']/r['tot'])/np.log(2):.2f} "
                      f"interp={np.log(prev['interp']/r['interp'])/np.log(2):.2f} "
                      f"disc={np.log(prev['disc']/r['disc'])/np.log(2):.2f} "
                      f"cavg={np.log(prev['cavg']/r['cavg'])/np.log(2):.2f}")
            prev = r


if __name__ == "__main__":
    main()
