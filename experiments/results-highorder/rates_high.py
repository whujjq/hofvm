#!/usr/bin/env python3
"""Compute observed convergence rates for high-order CIM-FVM runs (P3/P4).

rate_{i} = log(e_i / e_{i+1}) / log(h_i / h_{i+1})  between adjacent refinement levels.

Usage: python3 /tmp/rates_high.py /tmp/m6.csv /tmp/m7.csv
Theory: Pk, L2 -> k+1 (P3: 4, P4: 5); H1 (energy) -> k (P3: 3, P4: 4).
Verdicts:
  - "达到"     : last rate within tol of theory
  - "超阶"     : last rate above theory + tol (superconvergence)
  - "前渐近"   : last rate below theory but still climbing with refinement
  - "未达到"   : otherwise (plateau below theory, decaying, or erratic)
"""
import csv
import math
import sys
from collections import defaultdict

THEORY = {"P3": {"L2_recon": 4, "L2_avg": 4, "H1_broken": 3},
          "P4": {"L2_recon": 5, "L2_avg": 5, "H1_broken": 4}}
TOL = 0.15  # |rate - theory| tolerance for "reached"

def load(path):
    groups = defaultdict(list)  # (mesh, case, degree) -> [(n, h, errs)]
    with open(path) as f:
        for row in csv.DictReader(f):
            key = (row["mesh"], row["case"], row["degree"])
            groups[key].append((int(row["n"]), float(row["h"]),
                                float(row["L2_recon"]), float(row["L2_avg"]),
                                float(row["H1_broken"])))
    for k in groups:
        groups[k].sort()
    return groups

def rates(hs, es):
    out = []
    for i in range(len(hs) - 1):
        out.append(math.log(es[i] / es[i + 1]) / math.log(hs[i] / hs[i + 1]))
    return out

def verdict(rs, theory):
    r_last, r_prev = rs[-1], rs[-2] if len(rs) >= 2 else rs[-1]
    if abs(r_last - theory) <= TOL:
        return "达到"
    if r_last > theory + TOL:
        return "超阶"
    if r_last > r_prev:          # still climbing toward theory
        return "前渐近"
    return "未达到"

METRICS = [("L2_recon", "L2_recon"), ("L2_avg", "L2_avg"), ("H1_broken", "H1_broken")]

def main(paths):
    for path in paths:
        groups = load(path)
        degree = next(iter(groups))[2]
        print(f"\n## {path}  ({degree}, theory L2={THEORY[degree]['L2_recon']}, "
              f"H1={THEORY[degree]['H1_broken']})\n")
        for mesh in ["quad", "tri", "perturbed", "kershaw"]:
            for case in ["u1", "u2"]:
                key = (mesh, case, degree)
                if key not in groups:
                    print(f"| {mesh} | {case} | MISSING | | | | |")
                    continue
                rows = groups[key]
                hs = [r[1] for r in rows]
                for mi, (mname, _) in enumerate(METRICS):
                    es = [r[2 + mi] for r in rows]
                    rs = rates(hs, es)
                    th = THEORY[degree][mname]
                    v = verdict(rs, th)
                    rstr = " | ".join(f"{r:.2f}" for r in rs)
                    estr = " | ".join(f"{e:.2e}" for e in es)
                    print(f"| {mesh} | {case} | {mname} | {th} | {rstr} | {v} | {estr} |")

if __name__ == "__main__":
    print("| mesh | case | metric | theory | rates (8→16, 16→32, 32→64) | verdict | errors |")
    print("|---|---|---|---|---|---|---|")
    main(sys.argv[1:] or ["/tmp/m6.csv", "/tmp/m7.csv"])
