#!/usr/bin/env python3
"""Generate standard comp-math convergence tables (h / L2 err / EOC / H1 err / EOC)
from the experiment CSVs, written into paper/tables/.

Reproducible: every number below comes from experiments/results-*/m*.csv.
"""
import csv
import math
import os
from collections import defaultdict

ROOT = os.path.join(os.path.dirname(__file__), "..")
L1 = os.path.join(ROOT, "experiments", "results-l1")
HI = os.path.join(ROOT, "experiments", "results-highorder")
OUT = os.path.join(ROOT, "paper", "tables")
os.makedirs(OUT, exist_ok=True)


def load(path):
    with open(path, newline="") as f:
        return list(csv.DictReader(f))


def rows_for(path, mesh, case, degree, lam="I", eta0=None, hsig="max"):
    """Return list of (n, h, L2_recon, H1) sorted by n ascending."""
    out = []
    for r in load(path):
        if r["mesh"] != mesh or r["case"] != case or r["degree"] != degree:
            continue
        if r["lambda"] != lam or r["h_sigma_mode"] != hsig:
            continue
        if eta0 is not None and float(r["eta0"]) != float(eta0):
            continue
        out.append((int(float(r["n"])), float(r["h"]),
                    float(r["L2_recon"]), float(r["H1_broken"])))
    out.sort(key=lambda t: t[0])
    return out


def eoc(e1, e2, h1, h2):
    """Experimental order of convergence between two levels."""
    if e2 <= 0 or e1 <= 0:
        return None
    return math.log(e1 / e2) / math.log(h1 / h2)


def fmt_e(e):
    return f"{e:.3e}".replace("e-0", "e-").replace("e+0", "e")


def convergence_table(rows):
    """Build a body of rows: n, h, L2 err, EOC(L2), H1 err, EOC(H1)."""
    lines = []
    for i, (n, h, l2, h1) in enumerate(rows):
        l2e = fmt_e(l2)
        h1e = fmt_e(h1)
        if i == 0:
            le, he = "--", "--"
        else:
            _, h0, l20, h10 = rows[i - 1]
            le = f"{eoc(l20, l2, h0, h):.2f}"
            he = f"{eoc(h10, h1, h0, h):.2f}"
        lines.append(f"  {n} & {h:g} & {l2e} & {le} & {h1e} & {he} \\\\")
    return lines


def write_table(fname, header, body, caption_lines, label):
    with open(os.path.join(OUT, fname), "w") as f:
        f.write("\\begin{tabular}{" + header + "}\n\\toprule\n")
        f.write(" & ".join(body[0].split(" & ")[:1]) )  # placeholder removed below
    # simpler: assemble manually
    pass


# ---------------------------------------------------------------- P2 (quad)
m1 = "m1.csv"
quad_p2_u1 = rows_for(os.path.join(L1, m1), "quad", "u1", "P2", eta0=10)
quad_p2_u2 = rows_for(os.path.join(L1, m1), "quad", "u2", "P2", eta0=10)

header = "rrrrrr"
body = ["\\toprule",
        "\\multicolumn{6}{l}{\\emph{Case $u_1=\\sin\\pi x\\,\\sin\\pi y$}} \\\\",
        "\\cmidrule(lr){1-6}",
        "$n$ & $h$ & $\\|u-p_h\\|_{L^2}$ & $L^2$ EOC & $|u-p_h|_{H^1}$ & $H^1$ EOC \\\\",
        "\\midrule"]
body += convergence_table(quad_p2_u1)
body += ["\\midrule",
         "\\multicolumn{6}{l}{\\emph{Case $u_2=e^{x}\\sin y$}} \\\\",
         "\\cmidrule(lr){1-6}",
         "$n$ & $h$ & $\\|u-p_h\\|_{L^2}$ & $L^2$ EOC & $|u-p_h|_{H^1}$ & $H^1$ EOC \\\\",
         "\\midrule"]
body += convergence_table(quad_p2_u2)
body += ["\\bottomrule"]

with open(os.path.join(OUT, "table_conv_p2.tex"), "w") as f:
    f.write("\\begin{tabular}{rrrrrr}\n" + "\n".join(body) + "\n\\end{tabular}\n")

# ---------------------------------------------------------------- P3/P4 (quad)
p3_u1 = rows_for(os.path.join(HI, "m6.csv"), "quad", "u1", "P3", eta0=10)
p3_u2 = rows_for(os.path.join(HI, "m6.csv"), "quad", "u2", "P3", eta0=10)
p4_u1 = rows_for(os.path.join(HI, "m7.csv"), "quad", "u1", "P4", eta0=10)
p4_u2 = rows_for(os.path.join(HI, "m7.csv"), "quad", "u2", "P4", eta0=10)

def l2_only(rows):
    out = []
    for i, (n, h, l2, h1) in enumerate(rows):
        if i == 0:
            e = "--"
        else:
            _, h0, l20, _ = rows[i - 1]
            e = f"{eoc(l20, l2, h0, h):.2f}"
        out.append(f"  {n} & {h:g} & {fmt_e(l2)} & {e} \\\\")
    return out

body = ["\\toprule",
        "\\multicolumn{4}{l}{\\emph{Case $u_1=\\sin\\pi x\\,\\sin\\pi y$}} \\\\",
        "\\cmidrule(lr){1-4}",
        "$n$ & $h$ & $\\|u-p_h\\|_{L^2}$ & $L^2$ EOC \\\\", "\\midrule",
        "\\multicolumn{4}{l}{\\emph{P3}} \\\\", "\\midrule"]
body += l2_only(p3_u1)
body += ["\\midrule", "\\multicolumn{4}{l}{\\emph{P4}} \\\\", "\\midrule"]
body += l2_only(p4_u1)
body += ["\\midrule",
         "\\multicolumn{4}{l}{\\emph{Case $u_2=e^{x}\\sin y$}} \\\\",
         "\\cmidrule(lr){1-4}",
         "$n$ & $h$ & $\\|u-p_h\\|_{L^2}$ & $L^2$ EOC \\\\", "\\midrule",
         "\\multicolumn{4}{l}{\\emph{P3}} \\\\", "\\midrule"]
body += l2_only(p3_u2)
body += ["\\midrule", "\\multicolumn{4}{l}{\\emph{P4}} \\\\", "\\midrule"]
body += l2_only(p4_u2)
body += ["\\bottomrule"]

with open(os.path.join(OUT, "table_conv_high.tex"), "w") as f:
    f.write("\\begin{tabular}{rrrr}\n" + "\n".join(body) + "\n\\end{tabular}\n")

# ---------------------------------------------------------------- family summary (P1/P2 gradient ablation + rates)
fam = {}
for mesh in ("quad", "tri", "perturbed", "kershaw"):
    for case in ("u1", "u2"):
        for deg in ("P1", "P2"):
            rs = rows_for(os.path.join(L1, m1), mesh, case, deg, eta0=10)
            if len(rs) >= 2:
                # finest-pair rates
                (_, h1n, l1, g1), (_, h0n, l0, g0) = rs[-1], rs[-2]
                fam[(mesh, case, deg)] = (eoc(l0, l1, h0n, h1n),
                                          eoc(g0, g1, h0n, h1n),
                                          l1)

body = ["\\toprule",
        "\\multicolumn{5}{l}{\\emph{Case $u_1=\\sin\\pi x\\,\\sin\\pi y$}} \\\\",
        "\\cmidrule(lr){1-5}",
        "mesh & degree & $L^2$ EOC & $H^1$ EOC & $\\|u-p_h\\|_{L^2}$ ($n{=}128$) \\\\",
        "\\midrule"]
for mesh in ("quad", "tri", "perturbed", "kershaw"):
    for deg in ("P1", "P2"):
        lr, gr, lf = fam[(mesh, "u1", deg)]
        body.append(f"  {mesh} & {deg} & {lr:.2f} & {gr:.2f} & {fmt_e(lf)} \\\\")
body += ["\\midrule",
         "\\multicolumn{5}{l}{\\emph{Case $u_2=e^{x}\\sin y$}} \\\\",
         "\\cmidrule(lr){1-5}",
         "mesh & degree & $L^2$ EOC & $H^1$ EOC & $\\|u-p_h\\|_{L^2}$ ($n{=}128$) \\\\",
         "\\midrule"]
for mesh in ("quad", "tri", "perturbed", "kershaw"):
    for deg in ("P1", "P2"):
        lr, gr, lf = fam[(mesh, "u2", deg)]
        body.append(f"  {mesh} & {deg} & {lr:.2f} & {gr:.2f} & {fmt_e(lf)} \\\\")
body += ["\\bottomrule"]

with open(os.path.join(OUT, "table_conv_families.tex"), "w") as f:
    f.write("\\begin{tabular}{llrrr}\n" + "\n".join(body) + "\n\\end{tabular}\n")

print("wrote:", sorted(os.listdir(OUT)))
