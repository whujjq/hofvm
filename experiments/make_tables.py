#!/usr/bin/env python3
"""从实验 CSV 生成论文表格（paper/tables/*.tex）。

用法：python3 experiments/make_tables.py <results_dir> <out_dir>
列口径（L0.2/L0.3 后）：
  local_residual        局部方程残差 max|Au-b|（尺度化）
  global_mass_residual  全局质量残差 |Σ(Au-b)|（尺度化）
  h_sigma_mode          罚参数长度尺度 min/max（L0.3 裁决对象）
"""
import csv
import math
import os
import sys


def load(p):
    with open(p) as f:
        return list(csv.DictReader(f))


F = lambda r, k: float(r[k])


def rates(sub, key):
    s = sorted(sub, key=lambda r: -F(r, "h"))  # h 降序 = n 升序
    out = []
    for a, b in zip(s, s[1:]):
        out.append(math.log(F(a, key) / F(b, key)) / math.log(F(a, "h") / F(b, "h")))
    return out, (s[-1] if s else None)


def table_m1(m1, out):
    lines = [r"\begin{tabular}{llccc}", r"\toprule",
             r"mesh & degree & $L^2$ rate & grad rate & $L^2$ err $(n{=}128)$ \\",
             r"\midrule"]
    for case in ("u1", "u2"):
        lines.append("\\multicolumn{5}{l}{case " + case + "} \\\\")
        lines.append(r"\midrule")
        for mesh in ("quad", "tri", "perturbed", "kershaw"):
            for deg in ("P1", "P2"):
                sub = [r for r in m1 if r["case"] == case and r["mesh"] == mesh
                       and r["degree"] == deg and r.get("h_sigma_mode", "max") == "max"]
                if not sub:
                    continue
                r12, last = rates(sub, "L2_recon")
                rh1, _ = rates(sub, "H1_broken")
                lines.append(f"{mesh} & {deg} & {r12[-1]:.2f} & {rh1[-1]:.2f} "
                             f"& {F(last, 'L2_recon'):.2e} \\\\")
        lines.append(r"\midrule")
    lines[-1] = r"\bottomrule" + "\n" + r"\end{tabular}"
    open(os.path.join(out, "table_m1.tex"), "w").write("\n".join(lines))


def table_m2(m2, out):
    lines = [r"\begin{tabular}{llccc}", r"\toprule",
             r"$\Lambda$ & $\eta_0$ & rate $(n{=}64{\to}128)$ & err $(n{=}128)$ & $A_2$ \\",
             r"\midrule"]
    for lam in ("I", "aniso10", "aniso100", "rot10"):
        for eta in (1.0, 4.0, 10.0, 40.0):
            sub = [r for r in m2 if r["lambda"] == lam
                   and abs(float(r["eta0"]) - eta) < 1e-9]
            if not sub:
                continue
            rr, last = rates(sub, "L2_recon")
            lines.append(f"{lam} & {eta:g} & {rr[-1]:.2f} & {F(last, 'L2_recon'):.2e} "
                         f"& {F(last, 'A2_antisym'):.0e} \\\\")
        lines.append(r"\midrule")
    lines[-1] = r"\bottomrule" + "\n" + r"\end{tabular}"
    open(os.path.join(out, "table_m2.tex"), "w").write("\n".join(lines))


def table_m3(m3, out):
    """L0.2：局部方程残差 / 全局质量残差 两列分别呈现（不再混称"全局守恒"）。"""
    lines = [r"\begin{tabular}{lcccc}", r"\toprule",
             r"mesh & $\Lambda=I$ & diag(1,10) & diag(1,100) & rot(1,10) \\",
             r"\midrule"]
    for label, key in (("local $\\max_K|r_K|$", "local_residual"),
                       ("global $|\\sum_K r_K|$", "global_mass_residual")):
        lines.append(r"\multicolumn{5}{l}{" + label + r"} \\")
        for mesh in ("quad", "tri", "perturbed", "kershaw"):
            cells = []
            for lam in ("I", "aniso10", "aniso100", "rot10"):
                rows = [x for x in m3 if x["mesh"] == mesh and x["lambda"] == lam]
                if rows and key in rows[0]:
                    cells.append(f"{F(rows[0], key):.1e}")
                else:
                    cells.append("--")
            lines.append(f"{mesh} & " + " & ".join(cells) + " \\\\")
        lines.append(r"\midrule")
    lines[-1] = r"\bottomrule" + "\n" + r"\end{tabular}"
    open(os.path.join(out, "table_m3.tex"), "w").write("\n".join(lines))


def table_m4(m4, out):
    lines = [r"\begin{tabular}{lccccc}", r"\toprule",
             r"mesh & $n=8$ & 16 & 32 & 64 & 128 \\",
             r"\midrule"]
    for mesh in ("quad", "tri"):
        sub = sorted([r for r in m4 if r["mesh"] == mesh], key=lambda r: F(r, "h") * -1)
        if not sub:
            continue
        lines.append(f"{mesh} nnz/row & "
                     + " & ".join(f"{F(r, 'nnz_row_mean'):.1f}" for r in sub) + " \\\\")
        lines.append(f"{mesh} bw & "
                     + " & ".join(f"{int(F(r, 'bandwidth'))}" for r in sub) + " \\\\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    open(os.path.join(out, "table_m4.tex"), "w").write("\n".join(lines))


def table_m5(m5, out):
    """L0.3：罚参数 h_σ = min vs max 单变量对照（其余冻结）。"""
    lines = [r"\begin{tabular}{llccc}", r"\toprule",
             r"mesh & $h_\sigma$ & rate $(n{=}64{\to}128)$ & err $(n{=}128)$ & local resid \\",
             r"\midrule"]
    for mesh in ("quad", "tri", "perturbed", "kershaw"):
        for mode in ("min", "max"):
            sub = [r for r in m5 if r["mesh"] == mesh
                   and r.get("h_sigma_mode", "max") == mode]
            if not sub:
                continue
            rr, last = rates(sub, "L2_recon")
            lines.append(f"{mesh} & {mode} & {rr[-1]:.2f} & {F(last, 'L2_recon'):.2e} "
                         f"& {F(last, 'local_residual'):.1e} \\\\")
        lines.append(r"\midrule")
    lines[-1] = r"\bottomrule" + "\n" + r"\end{tabular}"
    open(os.path.join(out, "table_m5.tex"), "w").write("\n".join(lines))


def table_baseline(m1, baseline, out):
    """路线 A P2 vs 标准 P2-SIPG-DG：同网格、同范数、同最细层。"""
    def rate(rows, key):
        return rates(rows, key)[0][-1]
    lines = [r"\begin{tabular}{lccccc}", r"\toprule",
             r"method & DOF & $L^2$ err & grad err & $L^2$ rate & nnz/row \\",
             r"\midrule"]
    sub = [r for r in m1 if r["degree"] == "P2" and r["case"] == "u1" and r["mesh"] == "tri"]
    if sub:
        last = rates(sub, "L2_recon")[1]
        grad = rates(sub, "H1_broken")[1]
        lines.append(f"route A (P2) & {last['nc']} & {F(last, 'L2_recon'):.2e} & "
                     f"{F(grad, 'H1_broken'):.2e} & {rate(sub, 'L2_recon'):.2f} & "
                     f"{F(last, 'nnz_row_mean'):.1f}")
        lines[-1] += " \\\\"
    if baseline:
        last = rates(baseline, "L2")[1]
        grad = rates(baseline, "H1")[1]
        lines.append(f"SIPG-DG (P2) & {last['ndof']} & {F(last, 'L2'):.2e} & "
                     f"{F(grad, 'H1'):.2e} & {rate(baseline, 'L2'):.2f} & "
                     f"{F(last, 'nnz_row_mean'):.1f}")
        lines[-1] += " \\\\"
    lines += [r"\bottomrule", r"\end{tabular}"]
    open(os.path.join(out, "table_baseline.tex"), "w").write("\n".join(lines))


def main():
    res_dir, out_dir = sys.argv[1], sys.argv[2]
    os.makedirs(out_dir, exist_ok=True)
    m1 = load(os.path.join(res_dir, "m1.csv"))
    m2 = load(os.path.join(res_dir, "m2.csv"))
    m3 = load(os.path.join(res_dir, "m3.csv"))
    m4 = load(os.path.join(res_dir, "m4.csv"))
    m5p = os.path.join(res_dir, "m5.csv")
    table_m1(m1, out_dir)
    table_m2(m2, out_dir)
    table_m3(m3, out_dir)
    table_m4(m4, out_dir)
    if os.path.exists(m5p):
        table_m5(load(m5p), out_dir)
    bp = os.path.join(res_dir, "baseline_sipg.csv")
    if os.path.exists(bp):
        table_baseline(m1, load(bp), out_dir)
    print("tables written to", out_dir)


if __name__ == "__main__":
    main()
