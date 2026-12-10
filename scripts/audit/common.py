"""Independent ground-truth primitives for the hofvm forensic audit.

Everything here is written from scratch and must NOT reuse the production
routines under test (py/cim_fvm/quadrature.py, recovery.py, scheme.py). The
point is to be an *independent* reference.

Key primitives:
  * exact polygon monomial integration via the divergence theorem (binomial
    expansion of the edge integrals -> machine-precision exact for low degree)
  * exact cell averages of a polynomial given by monomial coefficients
  * independent monomial enumeration
  * independent MMS differentiation (gradient, Hessian, source, boundary)
"""
import numpy as np
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact polynomial integration over polygons (Green / divergence theorem)
# ---------------------------------------------------------------------------

def _edge_pow_int(x0, y0, dx, dy, m, n):
    """int_0^1 x(t)^m y(t)^n dt with x=x0+t*dx, y=y0+t*dy, exact by binomial
    expansion. Uses Fraction for true exactness (small degrees, so fast)."""
    from math import comb
    total = Fraction(0)
    for i in range(m + 1):
        for j in range(n + 1):
            total += (Fraction(comb(m, i)) * Fraction(comb(n, j))
                      * _fpow(x0, m - i) * _fpow(dx, i)
                      * _fpow(y0, n - j) * _fpow(dy, j)
                      / Fraction(i + j + 1))
    return total


def _fpow(v, p):
    """Fraction power with exact float->Fraction conversion."""
    return Fraction(v) ** p


def monomial_integral(vertices, a, b):
    """Exact int_K x^a y^b dA for a polygon given CCW vertices [(x,y), ...].

    Uses int_K x^a y^b dA = 1/(a+1) * contour x^{a+1} y^b dy, with dy computed
    exactly along each straight edge.
    """
    s = Fraction(0)
    m = len(vertices)
    for i in range(m):
        x0, y0 = vertices[i]
        x1, y1 = vertices[(i + 1) % m]
        dx = x1 - x0
        dy = y1 - y0
        # int_edge x^{a+1} y^b dy = dy * int_0^1 x(t)^{a+1} y(t)^b dt
        s += Fraction(dy) * _edge_pow_int(x0, y0, dx, dy, a + 1, b)
    return float(s) / (a + 1)


def poly_eval(coeffs, x):
    """q(x) = sum_{(a,b)} coeffs[(a,b)] x^a y^b."""
    tot = 0.0
    for (a, b), c in coeffs.items():
        tot += c * x[0] ** a * x[1] ** b
    return tot


def exact_cell_average(vertices, coeffs):
    """(1/|K|) int_K q dx from monomial coefficients."""
    area = polygon_area(vertices)
    tot = 0.0
    for (a, b), c in coeffs.items():
        tot += c * monomial_integral(vertices, a, b)
    return tot / area


def polygon_area(vertices):
    s = 0.0
    m = len(vertices)
    for i in range(m):
        x0, y0 = vertices[i]
        x1, y1 = vertices[(i + 1) % m]
        s += x0 * y1 - x1 * y0
    return 0.5 * abs(s)


# ---------------------------------------------------------------------------
# Independent monomial enumeration (same convention as paper: |alpha|<=k)
# ---------------------------------------------------------------------------

def monomials_upto(k):
    """List of (a,b) with a+b<=k, grouped by degree, a descending (any fixed
    enumeration is fine as long as it is independent of the production one)."""
    out = []
    for d in range(k + 1):
        for a in range(d, -1, -1):
            out.append((a, d - a))
    return out


def random_poly(k, rng=None, scale=1.0):
    """Random polynomial of total degree <= k as a coeff dict {(a,b): c}."""
    rng = rng or np.random.default_rng(0)
    mons = monomials_upto(k)
    return {m: float(rng.uniform(-scale, scale)) for m in mons}


# ---------------------------------------------------------------------------
# Independent manufactured solutions (gradient, Hessian, source, boundary)
# ---------------------------------------------------------------------------

def mms_u1(x):
    return np.sin(np.pi * x[0]) * np.sin(np.pi * x[1])


def mms_u1_grad(x):
    return np.array([np.pi * np.cos(np.pi * x[0]) * np.sin(np.pi * x[1]),
                     np.pi * np.sin(np.pi * x[0]) * np.cos(np.pi * x[1])])


def mms_u1_hess(x):
    s = mms_u1(x)
    return np.array([[-np.pi ** 2 * s, np.pi ** 2 * np.cos(np.pi * x[0]) * np.cos(np.pi * x[1])],
                     [np.pi ** 2 * np.cos(np.pi * x[0]) * np.cos(np.pi * x[1]), -np.pi ** 2 * s]])


def mms_u2(x):
    return np.exp(x[0]) * np.sin(x[1])


def mms_u2_grad(x):
    return np.array([np.exp(x[0]) * np.sin(x[1]), np.exp(x[0]) * np.cos(x[1])])


def mms_u2_hess(x):
    return np.array([[np.exp(x[0]) * np.sin(x[1]), np.exp(x[0]) * np.cos(x[1])],
                     [np.exp(x[0]) * np.cos(x[1]), -np.exp(x[0]) * np.sin(x[1])]])


def mms_source(u_hess, Lam):
    """f = -div(Lam grad u) = -sum_{i,j} Lam_ij u_{,ji} = -tr(Lam H) for constant Lam."""
    def f(x):
        return -float(np.trace(np.asarray(Lam, dtype=float) @ np.asarray(u_hess(x), dtype=float)))
    return f


def check_analytic():
    """Self-check: verify our independent MMS derivatives are consistent."""
    eps = 1e-6
    xs = [np.array([0.31, 0.67]), np.array([0.92, 0.11])]
    for x in xs:
        # u1 gradient finite-difference check
        for d in range(2):
            e = np.zeros(2); e[d] = eps
            fd = (mms_u1(x + e) - mms_u1(x - e)) / (2 * eps)
            assert abs(fd - mms_u1_grad(x)[d]) < 1e-5, (x, d, fd, mms_u1_grad(x)[d])
        # u1 Hessian check via gradient
        for d in range(2):
            e = np.zeros(2); e[d] = eps
            fd = (mms_u1_grad(x + e) - mms_u1_grad(x - e)) / (2 * eps)
            assert np.allclose(fd, mms_u1_hess(x)[:, d], atol=1e-4), (x, d, fd, mms_u1_hess(x)[:, d])
    return True


# ---------------------------------------------------------------------------
# Independent high-accuracy integration for L2 / H1 error measurement.
# Duffy transform + tensor Gauss-Legendre (exact to degree 2*ng-1), clearly
# independent of the production T7/T3/Dunavant tables.
# ---------------------------------------------------------------------------

_GL_CACHE = {}

def _gauss_legendre(n):
    if n not in _GL_CACHE:
        x, w = np.polynomial.legendre.leggauss(n)
        _GL_CACHE[n] = (x, w)
    return _GL_CACHE[n]


def triangle_integral(vertices, f, ng=8):
    """int_T f dx via affine map to reference triangle + Duffy -> tensor Gauss.
    Gauss-Legendre nodes are on [-1,1]; mapped to [0,1] here."""
    a, b, c = np.asarray(vertices[0], float), np.asarray(vertices[1], float), np.asarray(vertices[2], float)
    J = np.abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))  # 2*area
    xg, wg = _gauss_legendre(ng)
    s = 0.0
    for t_u, wu in zip(xg, wg):
        u = 0.5 * (t_u + 1.0)
        for t_v, wv in zip(xg, wg):
            v = 0.5 * (t_v + 1.0)
            xi = a + u * (b - a) + v * (1.0 - u) * (c - a)
            s += (wu * 0.5) * (wv * 0.5) * (1.0 - u) * f(xi)
    return J * s


def cell_integral(mesh, k, f, ng=8):
    c = mesh.centroids[k]
    s = 0.0
    v = mesh.verts[k]
    for i in range(len(v)):
        s += triangle_integral([c, mesh.points[v[i]], mesh.points[v[(i + 1) % len(v)]]], f, ng)
    return s


def l2_error(mesh, p_of_x, uex, ng=8):
    """||u - p||_{L2(Omega)} where p_of_x(k, x) returns reconstruction on cell k."""
    s = 0.0
    for k in range(mesh.nc):
        def g(x):
            return (uex(x) - p_of_x(k, x)) ** 2
        s += cell_integral(mesh, k, g, ng)
    return float(np.sqrt(s))


def h1_error(mesh, grad_p_of_x, uex_grad, ng=8):
    s = 0.0
    for k in range(mesh.nc):
        def g(x):
            e = uex_grad(x) - grad_p_of_x(k, x)
            return float(e @ e)
        s += cell_integral(mesh, k, g, ng)
    return float(np.sqrt(s))


# ---------------------------------------------------------------------------
# Independent reconstruction evaluator (mean-preserving Taylor, paper eq:recon).
# d is the production-order moment vector [u, mx, my, hxx, hxy, hyy, ...];
# mons is monomials_upto(k); mom_cent is {(a,b): M_ab} for |alpha|>=2.
# ---------------------------------------------------------------------------

def recon_eval_grad(mons, d, xi, mom_cent):
    from math import factorial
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
