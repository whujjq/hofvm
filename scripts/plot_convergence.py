#!/usr/bin/env python3
"""
Redraw the paper's convergence figure as THREE side-by-side panels, one per
reconstruction degree (P2 / P3 / P4), each showing a single data curve and its
own reference slope.  Splitting the curves into separate panels removes the
legend-vs-lines overlap of the single-plot version: every panel holds exactly
one data curve and one dashed reference line, identified by a small legend.

Conventions:
  * x = mesh size h (log), y = L2 error ||u - p_h||_{L2} (log); finer mesh on
    the right (inverted x axis).  The y-axis is SHARED across panels so the
    slope (order) difference is directly visible: P2 is clearly shallower than
    P3 / P4.
  * coloured marker+line  = measured data, labelled with the finest-pair order.
  * grey dashed line       = reference slope O(h^{k+1}), drawn through the
    curve's finest point.

P1 is dropped: its L2 error nearly coincides with P2 (both ~ order 2).

Data sources (read-only, already harvested on this Mac):
  P2 : experiments/results-l1/m1.csv      (quad, u1, I, eta0=10)
  P3 : experiments/results-highorder/m6.csv
  P4 : experiments/results-highorder/m7.csv
Error metric: L2_recon = ||u - p_h||_{L2(Omega)}.

Output: paper/figures/convergence_plot.png  (overwrites the old figure).

One command:
  ~/miniconda3/envs/py312/bin/python scripts/plot_convergence.py
"""
from __future__ import annotations

import csv
import math
from pathlib import Path

import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parents[1]
SOURCES = {
    "P2": ROOT / "experiments" / "results-l1" / "m1.csv",
    "P3": ROOT / "experiments" / "results-highorder" / "m6.csv",
    "P4": ROOT / "experiments" / "results-highorder" / "m7.csv",
}
OUT = ROOT / "paper" / "figures" / "convergence_plot.png"

MESH, CASE, LAM, ETA0 = "quad", "u1", "I", 10.0

STYLE = {
    "P2": dict(color="#1f77b4", marker="s"),
    "P3": dict(color="#ff7f0e", marker="o"),
    "P4": dict(color="#2ca02c", marker="^"),
}
REF_ORDER = {"P2": 2, "P3": 4, "P4": 5}


def load(degree: str) -> list[tuple[float, float]]:
    pts = []
    with open(SOURCES[degree], newline="") as fh:
        for r in csv.DictReader(fh):
            if (
                r["mesh"] == MESH
                and r["case"] == CASE
                and r["lambda"] == LAM
                and float(r["eta0"]) == ETA0
                and r["degree"] == degree
            ):
                pts.append((float(r["h"]), float(r["L2_recon"])))
    pts.sort(key=lambda t: -t[0])
    return pts


def eoc(p0, p1):
    return math.log(p0[1] / p1[1]) / math.log(p0[0] / p1[0])


plt.rcParams.update({"font.size": 9.5, "axes.labelsize": 10.5, "legend.fontsize": 8.5})

fig, axes = plt.subplots(1, 3, figsize=(6.9, 2.6), sharey=True)

for ax, deg in zip(axes, ("P2", "P3", "P4")):
    pts = load(deg)
    h = np.array([p[0] for p in pts])
    e = np.array([p[1] for p in pts])
    order = eoc(pts[-2], pts[-1])
    kp1 = REF_ORDER[deg]

    # data curve
    ax.loglog(h, e, marker=STYLE[deg]["marker"], markersize=5,
              color=STYLE[deg]["color"], lw=1.6, zorder=3)

    # reference slope O(h^{k+1}) through the finest point
    href, eref = pts[-1]
    C = eref / href ** kp1
    h_ref = np.linspace(h[0], href, 100)
    ax.loglog(h_ref, C * h_ref ** kp1,
              color="#555555", ls=(0, (5, 3)), lw=1.1, zorder=1)

    # per-panel legend: data (with measured order) + reference slope
    handles = [
        Line2D([], [], color=STYLE[deg]["color"], marker=STYLE[deg]["marker"],
               markersize=5, lw=1.6, label=f"measured (%.2f)" % order),
        Line2D([], [], color="#555555", ls=(0, (5, 3)), lw=1.1,
               label=rf"$\mathcal{{O}}(h^{{{kp1}}})$"),
    ]
    ax.legend(handles=handles, loc="upper right", frameon=False,
              handlelength=1.7)

    ax.set_title(f"${deg[0]}_{deg[1]}$", fontsize=11)
    ax.set_xlabel(r"$h$")
    ax.grid(True, which="both", ls=":", lw=0.4, alpha=0.6)
    ax.set_xlim(0.0065, 0.15)
    ax.invert_xaxis()

axes[0].set_ylabel(r"$L^2$ error  $\|u-p_h\|_{L^2(\Omega)}$")
axes[0].set_ylim(4e-6, 6e-1)  # shared range across panels

fig.tight_layout(w_pad=1.4)
fig.savefig(OUT, dpi=300)
print("wrote", OUT)
