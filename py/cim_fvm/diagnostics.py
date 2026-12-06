"""误差度量（规格 §3）+ 稀疏性诊断（M4）。"""
import numpy as np
from .quadrature import fan_triangles, _T7
from .scheme import val_at, grad_at


def _integrate_tri(a, b, c, g):
    ar = 0.5 * abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))
    s = 0.0
    for (l, w) in _T7:
        x = l[0] * a + l[1] * b + l[2] * c
        s += w * ar * g(x)
    return s


def _sigma_tensor(mesh):
    """每胞二阶中心矩 Σ_K = (1/|K|)∫ ξξᵀ（与 scheme.py 同式）。"""
    from .quadrature import poly_integral
    Sig = np.zeros((mesh.nc, 2, 2))
    for k in range(mesh.nc):
        xK = mesh.centroids[k]
        a = mesh.areas[k]
        Sig[k, 0, 0] = poly_integral(mesh, k, lambda x: (x[0]-xK[0])**2, rule="T3") / a
        s01 = poly_integral(mesh, k, lambda x: (x[0]-xK[0])*(x[1]-xK[1]), rule="T3") / a
        Sig[k, 0, 1] = s01; Sig[k, 1, 0] = s01
        Sig[k, 1, 1] = poly_integral(mesh, k, lambda x: (x[1]-xK[1])**2, rule="T3") / a
    return Sig


def l2_error_reconstruction(mesh, rec, uex):
    """‖u - p_h‖_{L²}，p_h|_K = p_K（逐胞二次，平均保持常数项）。"""
    Sig = _sigma_tensor(mesh)
    s = 0.0
    for k in range(mesh.nc):
        d = rec[k]
        xK = mesh.centroids[k]
        for (a, b, c) in fan_triangles(mesh, k):
            s += _integrate_tri(a, b, c,
                lambda x: (uex(x) - val_at(d, x - xK, Sig[k]))**2)
    return float(np.sqrt(s))


def l2_error_average(mesh, rec, uex):
    """离散平均误差 (∑|K|(u_K - ū_K)²)^{1/2}，ū_K 精确求积。"""
    from .quadrature import cell_average
    s = 0.0
    for k in range(mesh.nc):
        ubar = cell_average(mesh, k, uex)
        s += mesh.areas[k] * (rec[k, 0] - ubar)**2
    return float(np.sqrt(s))


def h1_error_broken(mesh, rec, uex_grad):
    """‖∇u - ∇p_h‖_{L²}（逐胞）。"""
    s = 0.0
    for k in range(mesh.nc):
        d = rec[k]
        xK = mesh.centroids[k]
        for (a, b, c) in fan_triangles(mesh, k):
            def g(x):
                e = uex_grad(x) - grad_at(d, x - xK)
                return float(e @ e)
            s += _integrate_tri(a, b, c, g)
    return float(np.sqrt(s))


def sparsity_report(A):
    """M4：每行 nnz、带宽。"""
    A = A.tocsr()
    nnz_per_row = np.diff(A.indptr)
    n = A.shape[0]
    bw = 0
    coo = A.tocoo()
    if coo.nnz:
        bw = int(np.max(np.abs(coo.row - coo.col)))
    return {
        "n": n,
        "nnz": int(A.nnz),
        "nnz_per_row_max": int(nnz_per_row.max()),
        "nnz_per_row_mean": float(nnz_per_row.mean()),
        "bandwidth": bw,
    }
