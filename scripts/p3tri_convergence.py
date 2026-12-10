#!/usr/bin/env python3
"""P3-tri 收敛阶复测（2/3 圈恢复补丁）。

稳定性恢复 ≠ 阶数恢复：补丁变大也改一致性常数。此脚本对 P3-tri 用
min_rings ∈ {2,3} 重跑收敛矩阵，确认 L² 阶是否随稳定性一起恢复。
对照默认 min_rings=1。
"""
import sys, os, csv, time
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "py"))

from cim_fvm.run_experiments import MESHES, LAMBDAS, CASES, make_f
from cim_fvm.scheme import Scheme
from cim_fvm.recovery import Recovery
from cim_fvm.quadrature import cell_average


def l2_avg_error(mesh, u, uex):
    return float(np.sqrt(sum(mesh.areas[k] * (u[k] - cell_average(mesh, k, uex)) ** 2
                             for k in range(mesh.nc))))


def run(mesh_name, n, eta0, min_rings, degree="P3"):
    mesh = MESHES[mesh_name](n)
    uex, uexg, uxx = CASES["u1"]
    lam = LAMBDAS["I"]
    f = make_f(uex, uexg, uxx, lam)
    sch = Scheme(mesh, lam, eta0=eta0, degree=degree)
    sch.rec = Recovery(mesh, degree=degree, min_rings=min_rings)
    sch._dof_maps()
    sch._assemble()
    u = sch.solve(f, uex)
    return dict(mesh=mesh_name, n=n, eta0=eta0, min_rings=min_rings,
                L2_avg=l2_avg_error(mesh, u, uex))


def main():
    rows = []
    for eta0 in (1.0, 4.0):
        for mr in (1, 2, 3):
            prev = None
            for n in (8, 16, 32, 64):
                t0 = time.time()
                r = run("tri", n, eta0, mr)
                if prev is not None:
                    rate = np.log(prev["L2_avg"] / r["L2_avg"]) / np.log(2)
                else:
                    rate = float("nan")
                r["rate"] = rate
                rows.append(r)
                print(f"tri P3 eta0={eta0:g} min_rings={mr} n={n:2d}: "
                      f"L2={r['L2_avg']:.3e} rate={rate:.2f} "
                      f"({time.time()-t0:.1f}s)", flush=True)
                prev = r
    out = os.path.join(ROOT, "experiments", "results-l1", "p3tri_convergence.csv")
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    print("wrote", out)


if __name__ == "__main__":
    main()
