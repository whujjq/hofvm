"""win 战役 driver：全系列跑到 n=256，逐 run 交付三图 + 双口径误差（manifest 驱动、断点续跑）。

每 run 产出（<out>/<degree>/<mesh>_<case>_<lambda>/n<N>/）：
  exact.png / numerical.png / error.png   场云图（逐胞 T7 平均着色，dpi=150，标题含 degree/mesh/case/λ/n）
  metrics.txt                             L2_recon / L2_avg / H1_broken（与 m6/m7 口径一致）
  row.json                                summary.csv 整行（崩溃后可自愈重建 summary）
汇总：<out>/summary.csv（列对齐 results-highorder/m6.csv、m7.csv）、<out>/failures.md。

续跑：已存在 metrics.txt 的 run 直接跳过；summary.csv 在启动时由 row.json 全量重建，
之后逐 run 追加（flush+fsync）。run 队列按 n 升序（小 n 先出交付）。

用法（Windows）：
  python -u -m cim_fvm.campaign --out C:/temp/cim_campaign
  python -u -m cim_fvm.campaign --out C:/temp/cim_campaign --shard 0/2   # 双进程分片
  python -u -m cim_fvm.campaign --out C:/temp/cim_campaign --max-runs 3  # 冒烟
口径：eta0=10.0、h_sigma_mode=max（与 m1/m3/m4/m6/m7 主线一致；全部记入 metrics）。
"""
import argparse
import csv
import json
import os
import time
import traceback

import numpy as np

from .mesh import structured_quad, structured_tri, kershaw_tri
from .scheme import Scheme, _monomials, _mom_val
from .quadrature import fan_triangles, _T7
from .diagnostics import (l2_error_reconstruction, l2_error_average,
                          h1_error_broken, sparsity_report)
from .run_experiments import CASES, MESHES, LAMBDAS, make_f

ETA0 = 10.0
HSIG = "max"
LEVELS = [8, 16, 32, 64, 128, 256]

# manifest：experiments/results-v2/m1-m4.csv（P2，m1 的 P1 行忽略）+ results-highorder/m6.csv（P3）
# + m7.csv（P4）按 (degree, mesh, case, lambda) 去重的全部系列（36 个）。
SERIES = [
    ("P2", "kershaw", "u1", "I"),
    ("P2", "kershaw", "u1", "aniso10"),
    ("P2", "kershaw", "u1", "aniso100"),
    ("P2", "kershaw", "u1", "rot10"),
    ("P2", "kershaw", "u2", "I"),
    ("P2", "perturbed", "u1", "I"),
    ("P2", "perturbed", "u1", "aniso10"),
    ("P2", "perturbed", "u1", "aniso100"),
    ("P2", "perturbed", "u1", "rot10"),
    ("P2", "perturbed", "u2", "I"),
    ("P2", "quad", "u1", "I"),
    ("P2", "quad", "u1", "aniso10"),
    ("P2", "quad", "u1", "aniso100"),
    ("P2", "quad", "u1", "rot10"),
    ("P2", "quad", "u2", "I"),
    ("P2", "tri", "u1", "I"),
    ("P2", "tri", "u1", "aniso10"),
    ("P2", "tri", "u1", "aniso100"),
    ("P2", "tri", "u1", "rot10"),
    ("P2", "tri", "u2", "I"),
    ("P3", "kershaw", "u1", "I"),
    ("P3", "kershaw", "u2", "I"),
    ("P3", "perturbed", "u1", "I"),
    ("P3", "perturbed", "u2", "I"),
    ("P3", "quad", "u1", "I"),
    ("P3", "quad", "u2", "I"),
    ("P3", "tri", "u1", "I"),
    ("P3", "tri", "u2", "I"),
    ("P4", "kershaw", "u1", "I"),
    ("P4", "kershaw", "u2", "I"),
    ("P4", "perturbed", "u1", "I"),
    ("P4", "perturbed", "u2", "I"),
    ("P4", "quad", "u1", "I"),
    ("P4", "quad", "u2", "I"),
    ("P4", "tri", "u1", "I"),
    ("P4", "tri", "u2", "I"),
]

SUMMARY_COLS = ["mesh", "n", "case", "lambda", "eta0", "degree", "h_sigma_mode", "nc", "h",
                "L2_recon", "L2_avg", "H1_broken", "A1_max", "smin_rel", "expand_frac",
                "time_s", "A2_antisym", "local_residual", "global_mass_residual",
                "nnz_row_mean", "nnz_row_max", "bandwidth"]

_DEGORDER = {"P2": 0, "P3": 1, "P4": 2}


def manifest():
    """全部 run：按 (n, degree, mesh, case, lambda) 升序 —— 小 n 先出交付。"""
    runs = []
    for (deg, mesh, case, lam) in SERIES:
        for n in LEVELS:
            runs.append({"degree": deg, "mesh": mesh, "case": case, "lambda": lam, "n": n,
                         "eta0": ETA0, "h_sigma_mode": HSIG,
                         "relpath": f"{deg}/{mesh}_{case}_{lam}/n{n}"})
    runs.sort(key=lambda r: (r["n"], _DEGORDER[r["degree"]], r["mesh"], r["case"], r["lambda"]))
    return runs


# ---- 场采样（逐胞 T7 扇三角平均）----

def cell_field_means(mesh, rec, mom_cents, mons, uex):
    """每胞 (u_h 均值, u 均值, |u-u_h| 均值)，T7 点上取平均，供云图着色。"""
    nc = mesh.nc
    uh = np.zeros(nc); ue = np.zeros(nc); er = np.zeros(nc)
    for k in range(nc):
        d = rec[k]
        xK = mesh.centroids[k]
        cent = mom_cents[k]
        sh = su = se = 0.0
        cnt = 0
        for (a, b, c) in fan_triangles(mesh, k):
            for (l, w) in _T7:
                x = l[0] * a + l[1] * b + l[2] * c
                v = _mom_val(mons, d, x - xK, cent)
                e = uex(x)
                sh += v; su += e; se += abs(e - v); cnt += 1
        uh[k] = sh / cnt; ue[k] = su / cnt; er[k] = se / cnt
    return uh, ue, er


def plot_field(mesh, values, title, path, cmap):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.collections import PolyCollection
    fig, ax = plt.subplots(figsize=(6.0, 5.0), dpi=150)
    polys = [mesh.points[c] for c in mesh.cells]
    pc = PolyCollection(polys, array=np.asarray(values, float), cmap=cmap, edgecolors="none")
    ax.add_collection(pc)
    ax.autoscale()
    ax.set_aspect("equal")
    ax.set_xlim(-0.02, 1.02); ax.set_ylim(-0.02, 1.02)
    fig.colorbar(pc, ax=ax, shrink=0.85)
    ax.set_title(title, fontsize=10)
    fig.savefig(path, dpi=150)
    plt.close(fig)


# ---- 单 run 全量计算（口径与 run_experiments.run_one 一致，另返回场量供绘图）----

def run_full(mesh_name, n, case, lam_name, eta0=ETA0, degree="P2", h_sigma_mode=HSIG):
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
        "A1_max": float("nan"),
        "smin_rel": float(sch.rec.smin.min()),
        "expand_frac": float((sch.rec.expanded > 0).mean()),
        "time_s": dt,
    }
    scale = max(1.0, float(np.abs(u).max()))
    worst = 0.0
    for (fi, K, L, FK, FL) in sch.face_fluxes(u, ub=uex):
        if FL is not None:
            worst = max(worst, abs(FK + FL))
    r = sch.A @ u - sch.rhs(f, uex)
    row["A2_antisym"] = worst / scale
    row["local_residual"] = float(np.abs(r).max()) / scale
    row["global_mass_residual"] = float(np.abs(r.sum())) / scale
    sp = sparsity_report(sch.A)
    row["nnz_row_mean"] = sp["nnz_per_row_mean"]
    row["nnz_row_max"] = sp["nnz_per_row_max"]
    row["bandwidth"] = sp["bandwidth"]
    return row, mesh, sch, rec, uex


# ---- 落盘 ----

def _fsync_write(path, text):
    with open(path, "w") as fh:
        fh.write(text)
        fh.flush()
        os.fsync(fh.fileno())


def write_run(out, run, row, mesh, sch, rec, uex):
    d = os.path.join(out, run["relpath"])
    os.makedirs(d, exist_ok=True)
    tag = (f"{run['degree']} {run['mesh']} {run['case']} lambda={run['lambda']} "
           f"n={run['n']} eta0={run['eta0']:g}")
    uh, ue, er = cell_field_means(mesh, rec, sch.mom_cent, sch.mons, uex)
    plot_field(mesh, ue, f"{tag} | exact u", os.path.join(d, "exact.png"), "viridis")
    plot_field(mesh, uh, f"{tag} | numerical u_h", os.path.join(d, "numerical.png"), "viridis")
    plot_field(mesh, er, f"{tag} | |u-u_h| (cell mean)", os.path.join(d, "error.png"), "magma")
    metrics = "\n".join([
        f"run={run['relpath']}",
        f"degree={run['degree']} mesh={run['mesh']} case={run['case']} "
        f"lambda={run['lambda']} n={run['n']} eta0={run['eta0']} h_sigma_mode={run['h_sigma_mode']}",
        f"nc={row['nc']} h={row['h']:.8g}",
        f"L2_recon={row['L2_recon']:.16e}",
        f"L2_avg={row['L2_avg']:.16e}",
        f"H1_broken={row['H1_broken']:.16e}",
        f"solve_time_s={row['time_s']:.3f}",
        "",
    ])
    _fsync_write(os.path.join(d, "metrics.txt"), metrics)
    _fsync_write(os.path.join(d, "row.json"), json.dumps(row))


def rebuild_summary(out):
    """从各 run 的 row.json 重建 summary.csv（崩溃自愈；顺序按 manifest）。"""
    rows = []
    for run in manifest():
        p = os.path.join(out, run["relpath"], "row.json")
        if os.path.exists(p):
            with open(p) as fh:
                rows.append(json.load(fh))
    path = os.path.join(out, "summary.csv")
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=SUMMARY_COLS)
        w.writeheader()
        for r in rows:
            w.writerow({k: r.get(k, "") for k in SUMMARY_COLS})
        fh.flush(); os.fsync(fh.fileno())
    return len(rows)


def append_summary(out, row):
    path = os.path.join(out, "summary.csv")
    new = not os.path.exists(path)
    with open(path, "a", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=SUMMARY_COLS)
        if new:
            w.writeheader()
        w.writerow({k: row.get(k, "") for k in SUMMARY_COLS})
        fh.flush(); os.fsync(fh.fileno())


def log_failure(out, relpath, symptom, cause, excluded):
    line = f"{relpath} | {symptom} | {cause} | {excluded}\n"
    with open(os.path.join(out, "failures.md"), "a") as fh:
        fh.write(line)
        fh.flush(); os.fsync(fh.fileno())
    print(f"[campaign][FAIL] {line.strip()}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="C:/temp/cim_campaign")
    ap.add_argument("--shard", default="", help="k/m：只跑 index%%m==k 的 run（多进程并行）")
    ap.add_argument("--max-runs", type=int, default=0, help="本次最多新算几个 run（0=不限）")
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    runs = manifest()
    if args.shard:
        k, m = (int(x) for x in args.shard.split("/"))
        runs = [r for i, r in enumerate(runs) if i % m == k]
    done0 = rebuild_summary(args.out)
    todo = [r for r in runs if not os.path.exists(os.path.join(args.out, r["relpath"], "metrics.txt"))]
    print(f"[campaign] out={args.out}  manifest={len(manifest())} runs  "
          f"shard={args.shard or '0/1'}  already_done={done0}  todo={len(todo)}", flush=True)
    n_new = 0
    for i, run in enumerate(todo):
        if args.max_runs and n_new >= args.max_runs:
            break
        t0 = time.time()
        print(f"[campaign] ({n_new+1}/{len(todo)}) {run['relpath']} ...", flush=True)
        try:
            row, mesh, sch, rec, uex = run_full(run["mesh"], run["n"], run["case"],
                                                run["lambda"], run["eta0"],
                                                run["degree"], run["h_sigma_mode"])
            write_run(args.out, run, row, mesh, sch, rec, uex)
            append_summary(args.out, row)
            n_new += 1
            print(f"[campaign] done {run['relpath']}  L2_recon={row['L2_recon']:.3e}  "
                  f"L2_avg={row['L2_avg']:.3e}  H1={row['H1_broken']:.3e}  "
                  f"({time.time()-t0:.1f}s wall)", flush=True)
        except Exception as e:
            traceback.print_exc()
            log_failure(args.out, run["relpath"], repr(e),
                        "见日志 traceback（RankError/NaN/崩溃）",
                        "排除了全局性故障（仅本 run 失败，其余继续）")
    print(f"[campaign] finished: new={n_new}  total_done="
          f"{rebuild_summary(args.out)}/{len(manifest())}", flush=True)


if __name__ == "__main__":
    main()
