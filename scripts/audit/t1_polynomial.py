"""T1: exact polynomial reproduction P1-P4, including every boundary patch.

Independent reference: cell averages computed by exact Green-theorem integration
(common.monomial_integral), NOT by the production quadrature. The reconstructed
polynomial is evaluated with an independent mean-preserving Taylor evaluator,
NOT by production scheme.val_at / _mom_val.

For each degree k in {1,2,3,4}, for several random q in P_k, and on structured
quad + tri meshes, we:
  1. feed exact cell averages of q to the production Recovery,
  2. check the recovered moments equal the exact derivatives d^a q(x_K),
  3. check the reconstruction p_K(x) == q(x) pointwise at random sample points,
  4. report max coefficient error, reconstruction error, and the recovery
     design-matrix singular values.
"""
import sys, os
import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
from common import (random_poly, exact_cell_average, monomials_upto, poly_eval,
                    monomial_integral, polygon_area)
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "py"))
from cim_fvm.mesh import structured_quad, structured_tri
from cim_fvm.recovery import Recovery


def poly_deriv(coeffs, xK, a, b):
    """Exact d^a_x d^b_y q(x_K) from monomial coefficients."""
    tot = 0.0
    from math import factorial
    for (pa, pb), c in coeffs.items():
        if pa >= a and pb >= b:
            tot += c * (factorial(pa) / factorial(pa - a)) * xK[0] ** (pa - a) \
                   * (factorial(pb) / factorial(pb - b)) * xK[1] ** (pb - b)
    return tot


def recon_eval(d, xi, mom_cent, mons):
    """Independent mean-preserving Taylor evaluator: p = d[0] + sum_{r>=1}
    d[r]/(a!b!) (xi^a xi^b - M_ab), M only for |alpha|>=2."""
    from math import factorial
    p = d[0]
    for r in range(1, len(d)):
        a, b = mons[r]
        fac = factorial(a) * factorial(b)
        term = xi[0] ** a * xi[1] ** b
        if a + b >= 2:
            term -= mom_cent.get((a, b), 0.0)
        p += d[r] / fac * term
    return p


def exact_mom_cent(vertices, xK, a, b):
    """M_ab = (1/|K|) int_K (x-xK)^a (x-xK)^b dx, by exact integration."""
    # expand (x-xK)^a (x-xK)^b in monomials, integrate exactly
    from math import comb
    area = polygon_area(vertices)
    tot = 0.0
    for i in range(a + 1):
        for j in range(b + 1):
            c = comb(a, i) * comb(b, j) * (-xK[0]) ** (a - i) * (-xK[1]) ** (b - j)
            tot += c * monomial_integral(vertices, i, j)
    return tot / area


def cell_vertices(mesh, k):
    return [mesh.points[v] for v in mesh.verts[k]]


def run_t1(mesh_name, n, k, rng, n_trials=4, sample_pts=6):
    mesh = {"quad": structured_quad, "tri": structured_tri}[mesh_name](n)
    rec = Recovery(mesh, degree=f"P{k}")
    mons = monomials_upto(k)
    max_coef_err = 0.0
    max_recon_err = 0.0
    smin_rel = []
    for t in range(n_trials):
        q = random_poly(k, rng)
        # exact cell averages
        u = np.array([exact_cell_average(cell_vertices(mesh, c), q)
                      for c in range(mesh.nc)])
        d = rec.recover(u)
        # 1) coefficient error: recovered moments vs exact derivatives
        for c in range(mesh.nc):
            xK = mesh.centroids[c]
            for r in range(1, rec.ndof):
                a, b = mons[r]
                exact = poly_deriv(q, xK, a, b)
                err = abs(d[c, r] - exact)
                max_coef_err = max(max_coef_err, err)
            # 2) reconstruction error at sample points
            verts = cell_vertices(mesh, c)
            mom_cent = {(a, b): exact_mom_cent(verts, xK, a, b)
                        for (a, b) in mons if a + b >= 2}
            for _ in range(sample_pts):
                xi = rng.uniform(-0.5, 0.5, 2) / n  # inside cell neighbourhood
                x = xK + xi
                if not point_in_polygon(x, verts):
                    continue
                pe = recon_eval(d[c], x - xK, mom_cent, mons)
                qx = poly_eval(q, x)
                max_recon_err = max(max_recon_err, abs(pe - qx))
        smin_rel.append(rec.smin.min())
    return dict(mesh=mesh_name, n=n, k=k, max_coef_err=max_coef_err,
                max_recon_err=max_recon_err, smin_rel_min=min(smin_rel),
                expanded=float((rec.expanded > 0).mean()))


def point_in_polygon(x, verts):
    # ray casting
    inside = False
    j = len(verts) - 1
    for i in range(len(verts)):
        xi, yi = verts[i]; xj, yj = verts[j]
        if (yi > x[1]) != (yj > x[1]):
            xint = (xj - xi) * (x[1] - yi) / (yj - yi) + xi
            if x[0] < xint:
                inside = not inside
        j = i
    return inside


def main():
    rng = np.random.default_rng(12345)
    print(f"{'mesh':7s} {'k':2s} {'n':3s}  max_coef_err    max_recon_err   smin_rel_min  expanded_frac")
    for mesh_name in ("quad", "tri"):
        for k in (1, 2, 3, 4):
            for n in ((8,) if k == 4 else (4, 8)):
                r = run_t1(mesh_name, n, k, rng)
                print(f"{mesh_name:7s} {k:2d} {n:3d}  {r['max_coef_err']:.3e}   {r['max_recon_err']:.3e}   {r['smin_rel_min']:.3e}   {r['expanded']:.3f}")
    print("\nT1 verdict: max_recon_err should be ~1e-12 (exact reproduction).")


if __name__ == "__main__":
    main()
