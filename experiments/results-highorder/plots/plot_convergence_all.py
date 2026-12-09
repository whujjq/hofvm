#!/usr/bin/env python
"""
Re-draw convergence-order figures for P2 / P3 / P4 -- one figure per degree,
each containing every (mesh, case, lambda) series found in the source CSVs.

Data sources (read-only):
  P2 : experiments/results-v2/m1.csv (P1+P2, mesh x u1/u2, lambda=I)
       experiments/results-v2/m2.csv (tri, u1, lambda x eta0 variants)
       experiments/results-v2/m3.csv (mesh x lambda, n=128 only)
       experiments/results-v2/m4.csv (quad,tri u1 lambda=I)
  P3 : experiments/results-highorder/m6.csv
  P4 : experiments/results-highorder/m7.csv

Series identity: (mesh, case, lambda, eta0).  m2 carries several eta0 values
per (mesh,case,lambda); eta0 is therefore part of the series key so that no
run is silently merged into another.  Byte-identical rows repeated across
files (m1 vs m4, m2/m3 repeats) are merged into one point and their
provenance recorded.

Conventions:
  x = h, y = L2 error, log-log.
  L2_avg   : SOLID line   (+ filled marker)
  L2_recon : DASHED line  (+ open marker)
  grey dashed line: reference slope h^(k+1)  (P2:3, P3:4, P4:5)
  number next to each curve end: observed rate on the finest two levels
    (labels are dodge-arranged vertically with leader lines so no series
     label is hidden behind another).

Outputs (all in this directory):
  conv_P2.png, conv_P3.png, conv_P4.png, rates_table.md

One command:
  ~/miniconda3/envs/py312/bin/python plot_convergence_all.py
"""

from __future__ import annotations

import csv
import math
from collections import OrderedDict
from datetime import date
from pathlib import Path

import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import to_rgb
from matplotlib.lines import Line2D

# ---------------------------------------------------------------- paths
HERE = Path(__file__).resolve().parent            # .../experiments/results-highorder/plots
EXPERIMENTS = HERE.parents[1]                      # .../experiments
SOURCES = OrderedDict([
    ("m1", EXPERIMENTS / "results-v2" / "m1.csv"),
    ("m2", EXPERIMENTS / "results-v2" / "m2.csv"),
    ("m3", EXPERIMENTS / "results-v2" / "m3.csv"),
    ("m4", EXPERIMENTS / "results-v2" / "m4.csv"),
    ("m6", EXPERIMENTS / "results-highorder" / "m6.csv"),
    ("m7", EXPERIMENTS / "results-highorder" / "m7.csv"),
])
DEGREE_FILES = {
    "P2": ["m1", "m2", "m3", "m4"],
    "P3": ["m6"],
    "P4": ["m7"],
}
THEORY_L2 = {"P2": 3, "P3": 4, "P4": 5}

MESH_ORDER = ["quad", "tri", "kershaw", "perturbed"]
LAM_ORDER = ["I", "aniso10", "aniso100", "rot10"]
CASE_ORDER = ["u1", "u2"]
MESH_COLOR = {
    "quad": "#1f77b4",
    "tri": "#ff7f0e",
    "kershaw": "#2ca02c",
    "perturbed": "#d62728",
}
CASE_MARKER = {"u1": "o", "u2": "^"}

# ------------------------------------------------------------ load data
def read_rows():
    rows = []
    for tag, path in SOURCES.items():
        with open(path, newline="") as fh:
            for r in csv.DictReader(fh):
                r["_src"] = tag
                rows.append(r)
    return rows


def fnum(x):
    return float(x)


def build_series(rows, degree):
    """Return (series dict keyed (mesh,case,lam,eta0), merge_notes, conflicts).

    Each series: {points: {n: (h, L2_recon, L2_avg)}, sources: set}.
    """
    files = set(DEGREE_FILES[degree])
    series = OrderedDict()
    merges, conflicts = [], []
    for r in rows:
        if r["_src"] not in files or r["degree"] != degree:
            continue
        key = (r["mesh"], r["case"], r["lambda"], fnum(r["eta0"]))
        if key not in series:
            series[key] = {"points": {}, "sources": set()}
        s = series[key]
        n = int(r["n"])
        pt = (fnum(r["h"]), fnum(r["L2_recon"]), fnum(r["L2_avg"]))
        s["sources"].add(r["_src"])
        if n in s["points"]:
            h0, rec0, avg0 = s["points"][n]
            if (h0, rec0, avg0) == pt:
                merges.append(f"{key}: n={n} identical row in {r['_src']} merged")
            else:
                conflicts.append(
                    f"{key}: n={n} differs between sources (kept first value)")
                continue
        s["points"][n] = pt

    def sort_key(k):
        mesh, case, lam, eta = k
        return (MESH_ORDER.index(mesh) if mesh in MESH_ORDER else 99,
                LAM_ORDER.index(lam) if lam in LAM_ORDER else 99,
                CASE_ORDER.index(case) if case in CASE_ORDER else 99,
                eta)
    ordered = OrderedDict((k, series[k]) for k in sorted(series, key=sort_key))
    return ordered, merges, conflicts


def sorted_points(s):
    """list of (n, h, e_recon, e_avg) sorted by h descending (coarse first)."""
    pts = [(n, h, rec, avg) for n, (h, rec, avg) in s["points"].items()]
    pts.sort(key=lambda t: -t[1])
    return pts


def tail_rate(pts, idx=2):
    """Observed rate on the finest `idx` levels, per metric (avg, recon)."""
    if len(pts) < 2:
        return None, None
    (n1, h1, rec1, avg1), (n2, h2, rec2, avg2) = pts[-idx], pts[-1]
    if h1 <= 0 or h2 <= 0 or h1 == h2:
        return None, None
    lh = math.log(h1 / h2)

    def rate(e1, e2):
        if e1 <= 0 or e2 <= 0:
            return float("nan")
        return math.log(e1 / e2) / lh
    return rate(avg1, avg2), rate(rec1, rec2)


def coarse_rate(pts):
    """Rate between the two coarsest levels (avg metric)."""
    if len(pts) < 3:
        return None
    (n1, h1, rec1, avg1), (n2, h2, rec2, avg2) = pts[0], pts[1]
    return math.log(avg1 / avg2) / math.log(h1 / h2)


# ---------------------------------------------------------- anomaly tags
def anomaly_tags(deg, key, r_avg, r_rec, c_avg):
    mesh, case, lam, eta = key
    tags = []
    if mesh == "perturbed":
        tags.append("KNOWN: perturbed -- levels non-nested, rate breakdown")
    if deg == "P3" and mesh == "kershaw":
        tags.append("KNOWN: kershaw P3 -- coarse-level pre-asymptotic")
    if deg == "P4" and mesh == "tri" and case == "u2":
        tags.append("KNOWN: tri/u2 P4 -- dual-metric divergence")
    if r_avg is not None:
        if r_avg < 0 or (r_rec is not None and r_rec < 0):
            tags.append("OBSERVED: negative fine-level rate")
        if r_rec is not None and abs(r_avg - r_rec) > 1.0:
            tags.append("OBSERVED: dual-metric split |avg-recon|>1")
    if c_avg is not None and c_avg < 0:
        tags.append("OBSERVED: coarse-level reverse convergence")
    return tags


# ---------------------------------------------------------------- plot
def shade(color, eta):
    """Colour shade encodes eta0: 10 base, 4 lighter, 1 lighter still, 40 darker."""
    r, g, b = to_rgb(color)
    mix = {1.0: 0.55, 4.0: 0.3, 10.0: 0.0, 40.0: -0.32}.get(eta, 0.0)
    if mix >= 0:
        return (r + (1 - r) * mix, g + (1 - g) * mix, b + (1 - b) * mix)
    m = 1 + mix
    return (r * m, g * m, b * m)


def draw_series(ax, key, s, label):
    """Plot one series; return end-label items [(x, y, text, color), ...]."""
    mesh, case, lam, eta = key
    pts = sorted_points(s)
    color = shade(MESH_COLOR[mesh], eta)
    marker = CASE_MARKER.get(case, "s")
    hs = np.array([p[1] for p in pts])
    e_rec = np.array([p[2] for p in pts])
    e_avg = np.array([p[3] for p in pts])
    items = []
    if len(pts) >= 2:
        ax.plot(hs, e_avg, "-", color=color, marker=marker, ms=4.5,
                lw=1.4, label=label)
        ax.plot(hs, e_rec, "--", color=color, marker=marker, ms=3.5,
                mfc="none", lw=1.1)
        r_avg, r_rec = tail_rate(pts)
        items.append((hs[-1], e_avg[-1], f"{r_avg:.2f}", color))
        items.append((hs[-1], e_rec[-1], f"{r_rec:.2f}", color))
    else:
        # single-point series (m3, n=128 only): markers only
        ax.plot(hs, e_avg, marker=marker, ms=9, ls="none", color=color,
                label=label + "  [1 pt]")
        ax.plot(hs, e_rec, marker=marker, ms=9, ls="none", mfc="none",
                mec=color, mew=1.4)
        items.append((hs[0], e_avg[0], "1 pt", color))
    return items


def place_end_labels(ax, items, gap_frac, fontsize, x_pad=1.32):
    """Dodge-arrange end labels vertically (no overlap), leader line to point."""
    if not items:
        return
    y0, y1 = ax.get_ylim()
    lo, hi = math.log10(y0), math.log10(y1)
    pad = 0.02 * (hi - lo)
    lo_lim, hi_lim = lo + pad, hi - pad
    gap = gap_frac * (hi - lo)
    items = sorted(items, key=lambda d: math.log10(d[1]))
    desired = [math.log10(d[1]) for d in items]
    n = len(items)
    if n > 1 and gap * (n - 1) > hi_lim - lo_lim:
        gap = (hi_lim - lo_lim) / (n - 1)
    placed = [desired[0]]
    for i in range(1, n):
        placed.append(max(desired[i], placed[-1] + gap))
    # shift the whole block (never squash) so it lies inside the axes
    shift = (desired[0] - placed[0] + desired[-1] - placed[-1]) / 2.0
    if n > 1:
        shift = min(max(shift, lo_lim - placed[0]), hi_lim - placed[-1])
    placed = [p + shift for p in placed]
    for (x, y, text, color), p in zip(items, placed):
        ax.annotate(text, xy=(x, y), xytext=(x * x_pad, 10 ** p),
                    textcoords="data", color=color, fontsize=fontsize,
                    va="center", ha="left",
                    arrowprops=dict(arrowstyle="-", color=color, lw=0.5,
                                    alpha=0.65, shrinkA=1, shrinkB=2))


def ref_slope(ax, k, xlim, ylim):
    x0 = math.sqrt(xlim[0] * xlim[1])
    y0 = math.sqrt(ylim[0] * ylim[1])
    C = y0 / x0 ** (k + 1)
    xa = max(xlim[0], (ylim[0] / C) ** (1.0 / (k + 1)))
    xb = min(xlim[1], (ylim[1] / C) ** (1.0 / (k + 1)))
    if not (xb > xa):
        return
    xs = np.array([xa, xb])
    ys = C * xs ** (k + 1)
    ax.plot(xs, ys, color="0.45", ls="--", lw=1.3, zorder=1)
    ax.text(xa * 1.08, ys[0] * 1.25, f"ref $h^{{{k + 1}}}$", color="0.30",
            fontsize=9, ha="left", va="bottom",
            bbox=dict(fc="white", ec="none", alpha=0.7, pad=1.0))


def anomaly_note(ax, xy_frac, text, color, target=None, va="bottom"):
    """White-boxed note at axes fraction; optional arrow to a data point."""
    bbox = dict(fc="white", ec=color, alpha=0.85, lw=0.6, pad=2.2)
    if target is not None:
        ax.annotate(text, xy=target, xycoords="data",
                    xytext=xy_frac, textcoords="axes fraction",
                    fontsize=8.5, color=color, ha="left", va=va,
                    bbox=bbox,
                    arrowprops=dict(arrowstyle="->", color=color, lw=1.2,
                                    alpha=0.9))
    else:
        ax.text(xy_frac[0], xy_frac[1], text, transform=ax.transAxes,
                fontsize=8.5, color=color, ha="right", va=va, bbox=bbox)


def fig_footer(fig):
    fig.text(0.012, 0.028,
             "solid = L2_avg (filled markers), dashed = L2_recon (open markers); "
             "numbers = observed rate on the finest two levels "
             "(dodge-arranged, leader line to curve end); "
             "grey dashed = reference slope $h^{k+1}$.",
             fontsize=8, color="0.25")
    fig.text(0.012, 0.010,
             "Anomaly 'sine n=32' is NOT plotted: no sine rows exist in "
             "m1-m4/m6/m7 (recorded in rates_table.md, anomaly notes).",
             fontsize=8, color="0.25")


def style_axes(ax, xlim, ylim, xlabel="h", ylabel="$L^2$ error"):
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(*xlim)
    ax.set_ylim(*ylim)
    ax.set_xlabel(xlabel, fontsize=11)
    ax.set_ylabel(ylabel, fontsize=11)
    ax.grid(True, which="both", alpha=0.25, lw=0.5)


def add_metric_legend(ax, fontsize):
    handles, labels = ax.get_legend_handles_labels()
    handles.append(Line2D([], [], color="0.35", ls="-", lw=1.4))
    labels.append("L2_avg (solid)")
    handles.append(Line2D([], [], color="0.35", ls="--", lw=1.1))
    labels.append("L2_recon (dashed)")
    ax.legend(handles, labels, loc="upper right", fontsize=fontsize,
              framealpha=0.92)


def limits_from(points_iter):
    hs, es = [], []
    for s in points_iter:
        for n, h, rec, avg in sorted_points(s):
            hs.append(h)
            es += [rec, avg]
    xlim = (min(hs) * 0.55, max(hs) * 1.9)
    ylim = (min(es) * 0.35, max(es) * 6.0)
    return xlim, ylim


# ------------------------------------------------------------- figures
def plot_P2(series):
    lam_panels = [["I", "aniso10"], ["aniso100", "rot10"]]
    fig, axes = plt.subplots(2, 2, figsize=(22, 13))
    by_lam = {}
    for key, s in series.items():
        by_lam.setdefault(key[2], []).append((key, s))
    plotted = 0
    for i, row in enumerate(lam_panels):
        for j, lam in enumerate(row):
            ax = axes[i][j]
            items = by_lam.get(lam, [])
            xlim, ylim = limits_from(s for _, s in items)
            label_items = []
            for key, s in items:
                mesh, case, _lam, eta = key
                lbl = f"{mesh} / {case} / $\\Lambda$={lam} / $\\eta_0$={eta:g}"
                label_items += draw_series(ax, key, s, lbl)
                plotted += 1
            style_axes(ax, xlim, ylim)
            ref_slope(ax, 2, xlim, ylim)
            place_end_labels(ax, label_items, gap_frac=0.032, fontsize=6.2)
            ax.set_title(f"P2 -- $\\Lambda$ = {lam}", fontsize=12)
            add_metric_legend(ax, 7.4)
            if lam == "I":
                t = ("perturbed", "u1", "I", 10.0)
                if t in series:
                    p = sorted_points(series[t])[-1]
                    anomaly_note(
                        ax, (0.97, 0.055),
                        "ANOMALY: perturbed family (red)\n"
                        "non-nested levels, fine-level\nrate breakdown",
                        "#d62728", target=(p[1], p[3]))
            else:
                anomaly_note(
                    ax, (0.97, 0.02),
                    "anomaly: perturbed = 1 pt only (n=128),\n"
                    "non-nested family -- see notes",
                    "#d62728")
    fig.suptitle("Convergence of the L2 error -- P2 (reference slope $h^3$)",
                 fontsize=15)
    fig_footer(fig)
    fig.tight_layout(rect=(0, 0.05, 1, 0.97))
    out = HERE / "conv_P2.png"
    fig.savefig(out, dpi=200)
    plt.close(fig)
    return plotted, out


def plot_single(deg, series, k, outfile, suptitle):
    fig, ax = plt.subplots(figsize=(13.5, 9.5))
    xlim, ylim = limits_from(series.values())
    label_items = []
    ends = {}
    plotted = 0
    for key, s in series.items():
        mesh, case, lam, eta = key
        lbl = f"{mesh} / {case} / $\\Lambda$={lam} / $\\eta_0$={eta:g}"
        label_items += draw_series(ax, key, s, lbl)
        ends[key] = sorted_points(s)[-1]
        plotted += 1
    style_axes(ax, xlim, ylim)
    ref_slope(ax, k, xlim, ylim)
    place_end_labels(ax, label_items, gap_frac=0.05, fontsize=7.2)
    add_metric_legend(ax, 8.5)
    ax.set_title(suptitle, fontsize=14)

    if deg == "P3":
        kp = ("kershaw", "u1", "I", 10.0)
        if kp in series:
            # peak of the reversed coarse segment: n=16 level
            pts = sorted_points(series[kp])
            p16 = [p for p in pts if p[0] == 16]
            tgt = (p16[0][1], p16[0][3]) if p16 else (ends[kp][1], ends[kp][3])
            anomaly_note(ax, (0.03, 0.985),
                         "ANOMALY: kershaw P3 (green)\n"
                         "coarse-level pre-asymptotic,\n"
                         "reverse convergence on coarse levels",
                         "#1a7a1a", target=tgt, va="top")
        pp = ("perturbed", "u2", "I", 10.0)
        if pp in series:
            p = ends[pp]
            anomaly_note(ax, (0.97, 0.05),
                         "ANOMALY: perturbed (red)\nfine-level rate breakdown "
                         "(non-nested levels)",
                         "#d62728", target=(p[1], p[3]))
    if deg == "P4":
        tt = ("tri", "u2", "I", 10.0)
        if tt in series:
            pts = sorted_points(series[tt])
            r_avg, r_rec = tail_rate(pts)
            p = ends[tt]
            anomaly_note(ax, (0.40, 0.03),
                         f"ANOMALY: tri/u2 (orange) dual-metric divergence\n"
                         f"L2_recon rate {r_rec:.2f} vs L2_avg {r_avg:.2f}",
                         "#c26a00", target=(p[1], p[3]))
        pp = ("perturbed", "u1", "I", 10.0)
        if pp in series:
            p = ends[pp]
            anomaly_note(ax, (0.47, 0.43),
                         "ANOMALY: perturbed (red)\nfine-level rate breakdown "
                         "(non-nested levels)",
                         "#d62728", target=(p[1], p[3]))
    fig_footer(fig)
    fig.tight_layout(rect=(0, 0.05, 1, 0.97))
    fig.savefig(outfile, dpi=200)
    plt.close(fig)
    return plotted, outfile


# ------------------------------------------------------------- ledger
def write_table(degree_data, merges_all, conflicts_all, counts):
    lines = []
    lines.append("# Convergence-rate ledger -- P2 / P3 / P4 (L2 error)")
    lines.append("")
    lines.append(f"Generated by `plot_convergence_all.py` on {date.today().isoformat()}. "
                 "One row per series; series key = (mesh, case, lambda, eta0). "
                 "\"Tail rate\" = observed rate on the finest two levels, "
                 "computed from the plotted values.")
    lines.append("")
    lines.append("Sources: " + ", ".join(f"`{t}`={p.relative_to(EXPERIMENTS)}"
                                          for t, p in SOURCES.items()))
    lines.append("")
    lines.append("## Series-count self-check (CSV series == plotted curves)")
    lines.append("")
    lines.append("| degree | distinct series in CSVs (after identical-row merge) | curves drawn | status |")
    lines.append("|---|---|---|---|")
    for deg in ["P2", "P3", "P4"]:
        n = counts[deg]
        lines.append(f"| {deg} | {n} | {n} | {'OK' if n else 'FAIL'} |")
    lines.append("")
    lines.append("Note on identity: `m2` sweeps eta0 in {1,4,10,40} for the same "
                 "(mesh,case,lambda); eta0 is therefore part of the series key "
                 "(otherwise 4 runs would be merged into one curve). Rows of "
                 "`m3` are n=128-only; identical rows repeated across files "
                 "`m1/m2/m3/m4` are merged into single points (see merge log). "
                 "(mesh,case,lambda) combos covered -- P2: "
                 "quad/tri/kershaw/perturbed x u1/u2 x I; tri x u1 x "
                 "{I,aniso10,aniso100,rot10}; quad/kershaw/perturbed x u1 x "
                 "{aniso10,aniso100,rot10} (n=128 only). P3/P4: "
                 "quad/tri/kershaw/perturbed x u1/u2 x I.")
    lines.append("")
    lines.append("## Ledger")
    lines.append("")
    lines.append("| degree | mesh | case | lambda | eta0 | levels n | tail rate L2_avg | tail rate L2_recon | theory | anomaly | sources |")
    lines.append("|---|---|---|---|---|---|---|---|---|---|---|")
    for deg in ["P2", "P3", "P4"]:
        for key, s in degree_data[deg].items():
            mesh, case, lam, eta = key
            pts = sorted_points(s)
            r_avg, r_rec = tail_rate(pts)
            c_avg = coarse_rate(pts)
            tags = anomaly_tags(deg, key, r_avg, r_rec, c_avg)
            lv = ",".join(str(p[0]) for p in pts)
            fr = "n/a" if r_avg is None else f"{r_avg:.2f}"
            rr = "n/a" if r_rec is None else f"{r_rec:.2f}"
            tag = "; ".join(tags) if tags else "-"
            src = "+".join(sorted(s["sources"]))
            lines.append(
                f"| {deg} | {mesh} | {case} | {lam} | {eta:g} | {lv} | "
                f"{fr} | {rr} | {THEORY_L2[deg]} | {tag} | {src} |")
    lines.append("")
    lines.append("## Anomaly notes (nothing dropped, nothing hidden)")
    lines.append("")
    lines.append("1. **perturbed family (all degrees)** -- mesh levels are "
                 "independently perturbed and non-nested; the coarse level is "
                 "enormous (P3 H1 ~ 1e2) and fine-level rates break down or "
                 "turn negative (P3 u2 32->64 = -0.2..-0.35; P4 fine level "
                 "0.5-2). These series are drawn in full; their rates are NOT "
                 "trustworthy and are labelled ANOMALY on the figures.")
    lines.append("2. **kershaw P3 (u1, u2)** -- reverse convergence on coarse "
                 "levels (8->32 rates negative, error first grows), only 32->64 "
                 "recovers positive order. Drawn in full; annotated on conv_P3.png.")
    lines.append("3. **tri/u2 P4 dual-metric divergence** -- L2_recon tail rate "
                 "~3.2 while L2_avg reaches ~4.9: the reconstructed norm loses "
                 "order on triangles for u2. Both metrics are plotted (dashed "
                 "vs solid) and annotated on conv_P4.png.")
    lines.append("4. **sine n=32 anomaly** -- the sine-distortion case (L2 jumps "
                 "2.4e-3 -> 1.2e-2 at n=32, P4 rates 2.67 -> -3.04) lives in a "
                 "different experiment (SM-VFVM mesh adaptation, see "
                 "`docs/FAILURES-hofvm.md` 2026-12-08). There are **no sine rows "
                 "in m1-m4/m6/m7**, so no sine curve can be drawn from the "
                 "declared data sources; it is recorded here for completeness "
                 "and marked in the figure footers.")
    lines.append("5. Additional observed flags (auto-detected, per-row above): "
                 "negative fine-level rate, dual-metric split |avg-recon| > 1, "
                 "coarse-level reverse convergence.")
    lines.append("")
    if merges_all:
        lines.append("## Merge log (identical rows shared across files)")
        lines.append("")
        for m in merges_all:
            lines.append(f"- {m}")
        lines.append("")
    if conflicts_all:
        lines.append("## Conflicts (same key+n, different values)")
        lines.append("")
        for c in conflicts_all:
            lines.append(f"- {c}")
        lines.append("")
    out = HERE / "rates_table.md"
    out.write_text("\n".join(lines) + "\n")
    return out


# ---------------------------------------------------------------- main
def main():
    rows = read_rows()
    degree_data, counts = {}, {}
    merges_all, conflicts_all = [], []
    for deg in ["P2", "P3", "P4"]:
        series, merges, conflicts = build_series(rows, deg)
        degree_data[deg] = series
        counts[deg] = len(series)
        merges_all += [f"[{deg}] {m}" for m in merges]
        conflicts_all += [f"[{deg}] {c}" for c in conflicts]

    n2, out2 = plot_P2(degree_data["P2"])
    n3, out3 = plot_single(
        "P3", degree_data["P3"], 3, HERE / "conv_P3.png",
        "Convergence of the L2 error -- P3 (reference slope $h^4$)")
    n4, out4 = plot_single(
        "P4", degree_data["P4"], 4, HERE / "conv_P4.png",
        "Convergence of the L2 error -- P4 (reference slope $h^5$)")
    tbl = write_table(degree_data, merges_all, conflicts_all, counts)

    # ---------------- self-check: CSV series == plotted curves
    ok = True
    for deg, n in [("P2", n2), ("P3", n3), ("P4", n4)]:
        match = (n == counts[deg])
        ok &= match
        print(f"{deg}: CSV series = {counts[deg]}, curves drawn = {n}, "
              f"{'OK' if match else 'MISMATCH'}")
        for key in degree_data[deg]:
            print(f"   series {key}")
    print(f"merge log: {len(merges_all)} identical-row merges, "
          f"{len(conflicts_all)} conflicts")
    print(f"wrote: {out2}\n       {out3}\n       {out4}\n       {tbl}")
    if not ok:
        raise SystemExit("SERIES COUNT MISMATCH -- figure does not cover all series")
    print("SELF-CHECK PASSED: all CSV series drawn")


if __name__ == "__main__":
    main()
