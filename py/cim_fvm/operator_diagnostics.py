"""L1.5 恢复消元算子的非正规性与适定性诊断。

不默认恢复消元后的算子对称或正规；直接计算
  ||A-Aᵀ||/||A||、||AᵀA-AAᵀ||/||AᵀA||、σ_min/σ_max、cond(A)。
小规模稠密 SVD 仅用于诊断，不改变格式或求解器。

用法：python -m cim_fvm.operator_diagnostics --levels 4,8,16 --out results
"""
import argparse
import csv
import os
import numpy as np

from .run_experiments import MESHES, LAMBDAS, CASES, make_f
from .quadrature import cell_average
import scipy.sparse as sp
import scipy.sparse.linalg as spla


def reference_spd(mesh):
    """参考对称正定椭圆算子（仅用于离散负范数，不是被诊断的 A）。

    内面权 |σ|/dist(x_K,x_L)，边界面权 |σ|/dist(x_K,mid_σ)。
    与 A 一样使用“面通量求和”的行尺度。"""
    B = sp.lil_matrix((mesh.nc, mesh.nc), dtype=float)
    for cA, cB, _, _, mid, ln, _ in mesh.faces:
        if cB >= 0:
            w = ln / max(float(np.linalg.norm(mesh.centroids[cA] - mesh.centroids[cB])), 1e-300)
            B[cA, cA] += w; B[cB, cB] += w
            B[cA, cB] -= w; B[cB, cA] -= w
        else:
            w = ln / max(float(np.linalg.norm(mesh.centroids[cA] - mid)), 1e-300)
            B[cA, cA] += w
    return B.tocsc()


def diagnose(mesh_name, n, lam_name="I", eta0=10.0, degree="P2"):
    from .scheme import Scheme
    mesh = MESHES[mesh_name](n)
    sch = Scheme(mesh, LAMBDAS[lam_name], eta0=eta0, degree=degree)
    A = sch.A.toarray().astype(float)
    AtA = A.T @ A
    normA = np.linalg.norm(A, "fro")
    sym = np.linalg.norm(A - A.T, "fro") / max(normA, 1e-300)
    normal = np.linalg.norm(AtA - A @ A.T, "fro") / max(np.linalg.norm(AtA, "fro"), 1e-300)
    sv = np.linalg.svd(A, compute_uv=False)
    smax, smin = float(sv[0]), float(sv[-1])
    # 同一制造解的实际截断残差与误差放大率（一致性/稳定性分开看）
    uex, uexg, uxx = CASES["u1"]
    f = make_f(uex, uexg, uxx, LAMBDAS[lam_name])
    u = sch.solve(f, uex)
    ubar = np.array([cell_average(mesh, k, uex) for k in range(mesh.nc)])
    r = sch.A @ ubar - sch.rhs(f, uex)
    e = u - ubar
    residual_l2 = float(np.sqrt(np.sum(mesh.areas * r * r)))
    error_l2 = float(np.sqrt(np.sum(mesh.areas * e * e)))
    # 对称主部最小特征值：非正规情形下直接检验能量下界，而不套用 SPD 假设
    S = 0.5 * (A + A.T)
    sym_min = float(np.linalg.eigvalsh(S)[0])
    # 对称主部 + 恢复扰动的 Neumann 条件（与 Lean StabilityPerturbation 对应）
    neumann_rho = float("nan")
    neumann_inverse_factor = float("nan")
    if sym_min > 0:
        perturb = np.linalg.solve(S, A - S)
        neumann_rho = float(np.linalg.svd(perturb, compute_uv=False)[0])
        neumann_inverse_factor = float(1.0 / ((1.0 - neumann_rho) * sym_min)) \
            if neumann_rho < 1.0 else float("inf")
    # 参考 SPD 算子诱导的离散负范数：‖r‖_-1 = sqrt(rᵀ B⁻¹ r)
    B = reference_spd(mesh)
    z = spla.spsolve(B, r)
    dual_sq = max(float(r @ z), 0.0)
    residual_dual = float(np.sqrt(dual_sq))
    return {
        "mesh": mesh_name, "n": n, "lambda": lam_name, "eta0": eta0, "degree": degree,
        "nc": mesh.nc,
        "symmetry_defect": float(sym),
        "normality_defect": float(normal),
        "sigma_min": smin,
        "sigma_max": smax,
        "sigma_min_over_h2": smin * float(n * n),
        "condition": smax / max(smin, 1e-300),
        "trunc_local": float(np.abs(r).max()),
        "trunc_global_mass": float(abs(r.sum())),
        "residual_l2": residual_l2,
        "error_l2avg": error_l2,
        "error_over_residual": error_l2 / max(residual_l2, 1e-300),
        "symmetric_min_eig": sym_min,
        "symmetric_min_eig_over_h2": sym_min * float(n * n),
        "neumann_rho": neumann_rho,
        "neumann_inverse_factor": neumann_inverse_factor,
        "residual_dual_negative": residual_dual,
        "error_over_dual": error_l2 / max(residual_dual, 1e-300),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--levels", default="4,8,16")
    ap.add_argument("--out", default="results")
    ap.add_argument("--eta0", default="10.0")
    ap.add_argument("--mesh", default="quad,tri")
    ap.add_argument("--lambda", dest="lam_name", default="I", choices=list(LAMBDAS))
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    rows = []
    eta0 = float(args.eta0)
    for mesh_name in args.mesh.split(","):
        for n in [int(x) for x in args.levels.split(",")]:
            r = diagnose(mesh_name, n, lam_name=args.lam_name, eta0=eta0)
            rows.append(r)
            print(f"L1.5 {mesh_name:4s} n={n:3d}  sym={r['symmetry_defect']:.3e}  "
                  f"normal={r['normality_defect']:.3e}  σmin={r['sigma_min']:.3e}  "
                  f"cond={r['condition']:.3e}  resid={r['residual_l2']:.3e}  "
                  f"err/res={r['error_over_residual']:.3e}  "
                  f"sym_min={r['symmetric_min_eig']:.3e}  "
                  f"rho={r['neumann_rho']:.3e}  "
                  f"err/dual={r['error_over_dual']:.3e}", flush=True)
    path = os.path.join(args.out, f"operator_diagnostics_eta{eta0:g}.csv")
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    print("wrote", path)


if __name__ == "__main__":
    main()
