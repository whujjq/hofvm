#!/usr/bin/env python3
"""P3-tri β_h 衰减诊断：恢复扩圈（条件数）是否是根因。

对 P3-tri，测试强制 min_rings ∈ {1,2,3} 圈恢复补丁下 β_h/α_h 是否恢复，
并报告恢复设计矩阵最小相对奇异值 smin 与每胞实际圈数。
（min_rings=1 对 P3 实际仍会自动扩到 2 圈，因为 1 圈补丁 ~7 胞 < 10 DOF。）
"""
import sys, os, csv, time
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "py"))
sys.path.insert(0, os.path.join(ROOT, "scripts"))

from cim_fvm.run_experiments import MESHES, LAMBDAS
from cim_fvm.scheme import Scheme
from cim_fvm.recovery import Recovery
from infsup_diagnostic import build_gram


def beta_alpha(sch):
    mesh = sch.mesh
    face_n = max(3, sch.pdeg + 1)
    G = build_gram(sch, face_n)
    A_d = sch.A.toarray()
    G_d = G.toarray()
    w, V = np.linalg.eigh(G_d)
    Gh = (V / np.sqrt(w)) @ V.T
    S = Gh @ A_d @ Gh
    beta = float(np.linalg.svd(S, compute_uv=False)[-1])
    alpha = float(np.linalg.eigvalsh(0.5 * (S + S.T))[0])
    return beta, alpha


def run(mesh_name, n, eta0, min_rings, degree="P3"):
    mesh = MESHES[mesh_name](n)
    sch = Scheme(mesh, LAMBDAS["I"], eta0=eta0, degree=degree)
    sch.rec = Recovery(mesh, degree="P3", min_rings=min_rings)
    sch._dof_maps()
    sch._assemble()
    beta, alpha = beta_alpha(sch)
    return dict(mesh=mesh_name, n=n, eta0=eta0, min_rings=min_rings,
                beta=beta, alpha=alpha,
                smin_recovery=float(sch.rec.smin.min()),
                rings_min=int(sch.rec.expanded.min() + 1),
                rings_max=int(sch.rec.expanded.max() + 1))


def main():
    rows = []
    for n in (8, 16, 32):
        for eta0 in (1.0, 4.0):
            for mr in (1, 2, 3):
                t0 = time.time()
                r = run("tri", n, eta0, mr)
                rows.append(r)
                print(f"tri P3 eta0={eta0:g} n={n:2d} min_rings={mr}: "
                      f"beta={r['beta']:.3e} alpha={r['alpha']:.3e} "
                      f"smin_rec={r['smin_recovery']:.3e} "
                      f"rings={r['rings_min']}..{r['rings_max']} "
                      f"({time.time()-t0:.1f}s)", flush=True)
    out = os.path.join(ROOT, "experiments", "results-l1", "p3tri_rings.csv")
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    print("wrote", out)


if __name__ == "__main__":
    main()
