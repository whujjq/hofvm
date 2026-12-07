"""标准 P2-SIPG-DG 基线（与路线 A 同网格/同制造解/同范数）。

用法：python -m cim_fvm.baseline_sipg --levels 8,16,32,64,128 --out results
"""
import argparse
import csv
import math
import os
import numpy as np
import scipy.sparse.linalg as spla

from sipg_p2_experiment import build_mesh, assemble, _geoms_cache, l2_error, h1_error


def uex(x, y):
    return math.sin(math.pi * x) * math.sin(math.pi * y)


def graduex(x, y):
    return np.array([math.pi * math.cos(math.pi * x) * math.sin(math.pi * y),
                     math.pi * math.sin(math.pi * x) * math.cos(math.pi * y)])


def f(x, y):
    uxx = -math.pi**2 * math.sin(math.pi * x) * math.sin(math.pi * y)
    uyy = -math.pi**2 * math.sin(math.pi * x) * math.sin(math.pi * y)
    # Λ=I：-(u_xx+u_yy)，混合导数系数为 0，不得额外加 2u_xy。
    return -(uxx + uyy)


def bandwidth(A):
    coo = A.tocoo()
    return int(np.max(np.abs(coo.row - coo.col))) if coo.nnz else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--levels", default="8,16,32,64,128")
    ap.add_argument("--eta", type=float, default=20.0)
    ap.add_argument("--out", default="results")
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    rows = []
    for n in [int(x) for x in args.levels.split(",")]:
        P, T = build_mesh(n, 0.0, 7)
        Lam = np.eye(2)
        A, b, cents, areas, faces = assemble(P, T, Lam, args.eta, f)
        uh = spla.spsolve(A.tocsc(), b)
        e0 = l2_error(uh, P, T, _geoms_cache(P, T), uex)
        e1 = h1_error(uh, P, T, _geoms_cache(P, T), graduex)
        nc = len(T)
        r = {
            "mesh": "tri", "n": n, "nc": nc, "ndof": 6 * nc, "h": 1.0 / n,
            "eta": args.eta, "L2": e0, "H1": e1,
            "nnz": int(A.nnz), "nnz_row_mean": float(A.nnz / (6 * nc)),
            "bandwidth": bandwidth(A),
        }
        rows.append(r)
        print(f"SIPG-DG n={n:4d} nc={nc:6d} ndof={6*nc:7d} L2={e0:.3e} H1={e1:.3e} "
              f"nnz/row={r['nnz_row_mean']:.1f}", flush=True)
    path = os.path.join(args.out, "baseline_sipg.csv")
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    print("wrote", path)


if __name__ == "__main__":
    main()
