"""四模块实验矩阵（规格 §5）：M1 收敛阶 / M2 各向异性罚参数 / M3 守恒残差 / M4 紧致稀疏性。

用法：
  python -m cim_fvm.run_experiments --module all --out results
  python -m cim_fvm.run_experiments --module m1 --levels 8,16,32,64
输出：results/<module>.csv + results/ledger.md（账本行）。
"""
import argparse
import csv
import os
import time
import numpy as np

from .mesh import structured_quad, structured_tri, kershaw_tri
from .scheme import Scheme
from .quadrature import cell_average
from .diagnostics import (l2_error_reconstruction, l2_error_average,
                          h1_error_broken, sparsity_report)
from .progress import Progress

# ---- 算例（规格 §5）----
def u1(x): return np.sin(np.pi * x[0]) * np.sin(np.pi * x[1])
def u1g(x):
    return np.array([np.pi * np.cos(np.pi * x[0]) * np.sin(np.pi * x[1]),
                     np.pi * np.sin(np.pi * x[0]) * np.cos(np.pi * x[1])])

def u2(x): return np.exp(x[0]) * np.sin(x[1])
def u2g(x): return np.array([np.exp(x[0]) * np.sin(x[1]), np.exp(x[0]) * np.cos(x[1])])

def u3(x): return x[0]**2 + 2 * x[0] * x[1] + 3 * x[1]**2
def u3g(x): return np.array([2 * x[0] + 2 * x[1], 2 * x[0] + 6 * x[1]])

def make_f(u, ug, uxx, Lam):
    """f = -div(Lam ∇u)，Lam 常、u 解析二阶已知：f = -tr(Lam H(x))。"""
    def f(x):
        return -float(np.trace(np.asarray(Lam, float) @ uxx(x)))
    return f

CASES = {
    "u1": (u1, u1g, lambda x: np.array([[-np.pi**2 * u1(x), np.pi**2 * np.cos(np.pi*x[0]) * np.cos(np.pi*x[1])],
                                         [np.pi**2 * np.cos(np.pi*x[0]) * np.cos(np.pi*x[1]), -np.pi**2 * u1(x)]])),
    "u2": (u2, u2g, lambda x: np.array([[u2(x), np.exp(x[0])*np.cos(x[1])],[np.exp(x[0])*np.cos(x[1]), -u2(x)]])),
    "u3": (u3, u3g, lambda x: np.array([[2.0, 2.0],[2.0, 6.0]])),
}

MESHES = {
    "quad": lambda n: structured_quad(n),
    "tri": lambda n: structured_tri(n),
    "perturbed": lambda n: structured_tri(n, perturb=0.2, seed=7),
    "kershaw": lambda n: kershaw_tri(n),
}

ROT45 = np.array([[np.cos(np.pi/4), -np.sin(np.pi/4)], [np.sin(np.pi/4), np.cos(np.pi/4)]])
LAMBDAS = {
    "I": np.eye(2),
    "aniso10": np.diag([1.0, 10.0]),
    "aniso100": np.diag([1.0, 100.0]),
    "rot10": ROT45 @ np.diag([1.0, 10.0]) @ ROT45.T,
}


def run_one(mesh_name, n, case, lam_name, eta0, degree="P2", h_sigma_mode="max"):
    mesh = MESHES[mesh_name](n)
    Lam = LAMBDAS[lam_name]
    uex, uexg, uxx = CASES[case]
    f = make_f(uex, uexg, uxx, Lam)
    t0 = time.time()
    sch = Scheme(mesh, Lam, eta0=eta0, degree=degree, h_sigma_mode=h_sigma_mode)
    u = sch.solve(f, uex)
    dt = time.time() - t0
    rec = sch.recover(u)
    row = {
        "mesh": mesh_name, "n": n, "case": case, "lambda": lam_name,
        "eta0": eta0, "degree": degree, "h_sigma_mode": sch.h_sigma_mode,
        "nc": mesh.nc, "h": 1.0 / n,
        "L2_recon": l2_error_reconstruction(mesh, rec, uex),
        "L2_avg": l2_error_average(mesh, rec, uex),
        "H1_broken": h1_error_broken(mesh, rec, uexg),
        "A1_max": max(abs(u[k] - cell_average(mesh, k, uex)) for k in range(mesh.nc))
                    if case == "u3" else float("nan"),
        "smin_rel": float(sch.rec.smin.min()),
        "expand_frac": float((sch.rec.expanded > 0).mean()),
        "time_s": dt,
    }
    # M3 守恒诊断（L0.2：局部方程残差与全局质量残差分开记账）
    scale = max(1.0, float(np.abs(u).max()))
    worst = 0.0
    for (fi, K, L, FK, FL) in sch.face_fluxes(u, ub=uex):
        if FL is not None:
            worst = max(worst, abs(FK + FL))
    r = sch.A @ u - sch.rhs(f, uex)
    local_resid = float(np.abs(r).max())
    global_mass = float(np.abs(r.sum()))
    row["A2_antisym"] = worst / scale
    row["local_residual"] = local_resid / scale
    row["global_mass_residual"] = global_mass / scale
    # M4 稀疏性
    sp = sparsity_report(sch.A)
    row["nnz_row_mean"] = sp["nnz_per_row_mean"]
    row["nnz_row_max"] = sp["nnz_per_row_max"]
    row["bandwidth"] = sp["bandwidth"]
    return row


# ---- 增量落盘钩子：每个算例点跑完立刻写盘并更新 progress.json ----
_P = None
_RESUME = True


def _start(out, module, total, resume=None):
    global _P
    if resume is None:
        resume = _RESUME
    _P = Progress(out, module, total=total, resume=resume)
    print(f"[progress] {module} -> {out}  already_done={_P.done}"
          + (f"/{total}" if total else ""), flush=True)
    return _P


def run_point(mesh_name, n, case, lam_name, eta0, degree="P2", h_sigma_mode="max"):
    """run_one 的可续跑包装：命中已完成的点直接复用，否则算完立即落盘。"""
    if _P is None:
        return run_one(mesh_name, n, case, lam_name, eta0, degree, h_sigma_mode)
    probe = {"mesh": mesh_name, "degree": degree, "case": case, "n": n,
             "lambda": lam_name, "eta0": eta0, "h_sigma_mode": h_sigma_mode}
    hit = _P.cached(probe)
    if hit is not None:
        out = {}
        for k, v in hit.items():
            if k in ("mesh", "degree", "case", "lambda", "h_sigma_mode"):
                out[k] = v
            elif k == "n":
                out[k] = int(v)
            elif k == "eta0":
                out[k] = float(v)
            else:
                try:
                    out[k] = float(v)
                except (TypeError, ValueError):
                    out[k] = v
        print(f"   [resume] skip {mesh_name} {degree} {case} n={n}", flush=True)
        return out
    _P.start_point(f"{mesh_name} {degree} {case} n={n}")
    r = run_one(mesh_name, n, case, lam_name, eta0, degree, h_sigma_mode)
    _P.record(r)
    return r


def write_csv(path, rows):
    if not rows:
        return
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)


def rate(rows, key):
    """相邻细化层的收敛阶（按 h 排序）。"""
    rs = sorted(rows, key=lambda r: -r["h"])
    out = []
    for a, b in zip(rs, rs[1:]):
        if a[key] > 0 and b[key] > 0:
            out.append(np.log(a[key] / b[key]) / np.log(a["h"] / b["h"]))
    return out


def m1(levels, out):
    rows = []
    _start(out, "m1", 4 * 2 * 2 * len(levels))
    for mesh_name in ("quad", "tri", "perturbed", "kershaw"):
        for degree in ("P1", "P2"):
            for case in ("u1", "u2"):
                sub = []
                for n in levels:
                    r = run_point(mesh_name, n, case, "I", 10.0, degree)
                    rows.append(r); sub.append(r)
                    print(f"M1 {mesh_name:9s} {degree} {case} n={n:4d}  L2r={r['L2_recon']:.3e}  H1={r['H1_broken']:.3e}")
                for k in ("L2_recon", "L2_avg", "H1_broken"):
                    rr = rate(sub, k)
                    print(f"   rates {k}: " + " ".join(f"{x:.2f}" for x in rr))
    _P.finish("finished")
    write_csv(os.path.join(out, "m1.csv"), rows)
    return rows


def m2(levels, out):
    rows = []
    _start(out, "m2", len(LAMBDAS) * 4 * len(levels))
    for lam_name in LAMBDAS:
        for eta0 in (1.0, 4.0, 10.0, 40.0):
            sub = []
            for n in levels:
                r = run_point("tri", n, "u1", lam_name, eta0)
                rows.append(r); sub.append(r)
                print(f"M2 Λ={lam_name:8s} η0={eta0:4.1f} n={n:4d}  L2r={r['L2_recon']:.3e}  A2={r['A2_antisym']:.1e}")
            rr = rate(sub, "L2_recon")
            print(f"   L2 rates: " + " ".join(f"{x:.2f}" for x in rr))
    _P.finish("finished")
    write_csv(os.path.join(out, "m2.csv"), rows)
    return rows


def m3(levels, out):
    rows = []
    _start(out, "m3", len(MESHES) * len(LAMBDAS))
    for mesh_name in MESHES:
        for lam_name in LAMBDAS:
            n = max(levels)
            r = run_point(mesh_name, n, "u1", lam_name, 10.0)
            rows.append(r)
            print(f"M3 {mesh_name:9s} Λ={lam_name:8s}  A2={r['A2_antisym']:.2e}  local={r['local_residual']:.2e}  global-mass={r['global_mass_residual']:.2e}")
    _P.finish("finished")
    write_csv(os.path.join(out, "m3.csv"), rows)
    return rows


def m4(levels, out):
    rows = []
    _start(out, "m4", 2 * len(levels))
    for mesh_name in ("quad", "tri"):
        for n in levels:
            r = run_point(mesh_name, n, "u1", "I", 10.0)
            rows.append(r)
            print(f"M4 {mesh_name:9s} n={n:4d}  nnz/row={r['nnz_row_mean']:.1f} (max {r['nnz_row_max']})  bw={r['bandwidth']}")
    _P.finish("finished")
    write_csv(os.path.join(out, "m4.csv"), rows)
    return rows


def m5(levels, out):
    """L0.3 罚参数 min/max 单变量裁决：其余全部冻结（u1、Λ=I、η0=10、P2）。"""
    rows = []
    _start(out, "m5", 4 * 2 * len(levels))
    for mesh_name in ("quad", "tri", "perturbed", "kershaw"):
        for mode in ("min", "max"):
            sub = []
            for n in levels:
                r = run_point(mesh_name, n, "u1", "I", 10.0, "P2", h_sigma_mode=mode)
                rows.append(r); sub.append(r)
                print(f"M5 {mesh_name:9s} h_σ={mode:3s} n={n:4d}  L2r={r['L2_recon']:.3e}  local={r['local_residual']:.1e}  gmass={r['global_mass_residual']:.1e}")
            rr, last = rate(sub, "L2_recon"), None
            print(f"   L2 rates: " + " ".join(f"{x:.2f}" for x in rr))
    _P.finish("finished")
    write_csv(os.path.join(out, "m5.csv"), rows)
    return rows


def m6(levels, out):
    """高阶收敛阶：P3（三阶格式）。4 网格 × u1/u2，Λ=I，η0=10。"""
    rows = []
    _start(out, "m6", 4 * 2 * len(levels))
    for mesh_name in ("quad", "tri", "perturbed", "kershaw"):
        for case in ("u1", "u2"):
            sub = []
            for n in levels:
                r = run_point(mesh_name, n, case, "I", 10.0, "P3")
                rows.append(r); sub.append(r)
                print(f"M6 {mesh_name:9s} {case} n={n:4d}  L2r={r['L2_recon']:.3e}  H1={r['H1_broken']:.3e}")
            for k in ("L2_recon", "L2_avg", "H1_broken"):
                rr = rate(sub, k)
                print(f"   rates {k}: " + " ".join(f"{x:.2f}" for x in rr))
    _P.finish("finished")
    write_csv(os.path.join(out, "m6.csv"), rows)
    return rows


def m7(levels, out):
    """高阶收敛阶：P4（四阶格式）。4 网格 × u1/u2，Λ=I，η0=10。"""
    rows = []
    _start(out, "m7", 4 * 2 * len(levels))
    for mesh_name in ("quad", "tri", "perturbed", "kershaw"):
        for case in ("u1", "u2"):
            sub = []
            for n in levels:
                r = run_point(mesh_name, n, case, "I", 10.0, "P4")
                rows.append(r); sub.append(r)
                print(f"M7 {mesh_name:9s} {case} n={n:4d}  L2r={r['L2_recon']:.3e}  H1={r['H1_broken']:.3e}")
            for k in ("L2_recon", "L2_avg", "H1_broken"):
                rr = rate(sub, k)
                print(f"   rates {k}: " + " ".join(f"{x:.2f}" for x in rr))
    _P.finish("finished")
    write_csv(os.path.join(out, "m7.csv"), rows)
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--module", default="all", choices=["all", "m1", "m2", "m3", "m4", "m5", "m6", "m7"])
    ap.add_argument("--levels", default="8,16,32,64")
    ap.add_argument("--out", default="results")
    ap.add_argument("--no-resume", action="store_true",
                    help="忽略已有 CSV，从头重算（默认跳过已完成的点）")
    args = ap.parse_args()
    levels = [int(x) for x in args.levels.split(",")]
    os.makedirs(args.out, exist_ok=True)
    global _RESUME
    _RESUME = not args.no_resume
    try:
        if args.module in ("all", "m1"): m1(levels, args.out)
        if args.module in ("all", "m2"): m2(levels, args.out)
        if args.module in ("all", "m3"): m3(levels, args.out)
        if args.module in ("all", "m4"): m4(levels, args.out)
        if args.module in ("all", "m5"): m5(levels, args.out)
        if args.module in ("all", "m6"): m6(levels, args.out)
        if args.module in ("all", "m7"): m7(levels, args.out)
    except BaseException:
        if _P is not None:
            _P.finish("failed")
        raise


if __name__ == "__main__":
    main()
