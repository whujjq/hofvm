#!/usr/bin/env python3
"""Developer CLI for designing, checking, and comparing FVM schemes (`fvm_lab`).

Created by Gemini (2026-12-06).

Examples:
  python3 scripts/fvm_dev.py list
  python3 scripts/fvm_dev.py check --scheme p2_sipg --problem u3_quad --mesh quad --n 8
  python3 scripts/fvm_dev.py converge --scheme p2_sipg --problem u1_sin --mesh tri --levels 8,16,32
  python3 scripts/fvm_dev.py compare --schemes p1_sipg,p2_sipg,p3_sipg_q2 --problem u1_sin --mesh tri --levels 8,16,32
  python3 scripts/fvm_dev.py opdiag --scheme p2_sipg --problem u1_sin --mesh quad --levels 4,8,16
"""
from __future__ import annotations

import argparse
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PY_DIR = os.path.join(ROOT, "py")
if PY_DIR not in sys.path:
    sys.path.insert(0, PY_DIR)

from fvm_lab import (  # noqa: E402
    BUILTIN_PROBLEMS,
    BUILTIN_SCHEMES,
    FVMScheme,
    MESHES,
    TENSORS,
    check_redlights,
    compare_schemes,
    diagnose_operator,
    get_problem,
    run_convergence,
)


def cmd_list(_args) -> int:
    print("== Built-in Schemes ==")
    for name, cfg in BUILTIN_SCHEMES.items():
        print(f"  {name:18s} deg={cfg.degree} active={cfg.active_degree} "
              f"h_scaled={cfg.h_scaled} flux={cfg.flux.name} | {cfg.description}")
    print("\n== Built-in Problems ==")
    for name, (prob, _) in BUILTIN_PROBLEMS.items():
        print(f"  {name:14s} poly_deg={str(prob.poly_degree):4s} | {prob.description}")
    print("\n== Diffusion Tensors ==")
    print("  " + ", ".join(TENSORS.keys()))
    print("\n== Meshes ==")
    print("  " + ", ".join(MESHES.keys()))
    return 0


def cmd_check(args) -> int:
    cfg = BUILTIN_SCHEMES[args.scheme]
    prob = get_problem(args.problem, args.tensor)
    mesh = MESHES[args.mesh](args.n)
    scheme = FVMScheme(mesh, prob.Lam, cfg)
    res = check_redlights(scheme, prob)
    print(f"== Redlight Check: scheme={args.scheme} mesh={args.mesh}(n={args.n}) problem={args.problem} tensor={args.tensor} ==")
    for k, v in res.items():
        if isinstance(v, float):
            print(f"  {k:18s}: {v:.3e}")
        else:
            print(f"  {k:18s}: {v}")
    ok = bool(res["A2_pass"] and res["A3l_pass"] and res["A3g_pass"] and res["A4_pass"])
    if res["A1_pass"] is False:
        ok = False
    return 0 if ok else 1


def _print_conv_table(rows) -> None:
    print(f"  {'n':>4s} {'nc':>6s} {'L2_recon':>11s} {'rate':>6s} {'L2_avg':>11s} {'rate':>6s} "
          f"{'H1_broken':>11s} {'rate':>6s} {'smin_rel':>10s} {'nnz':>6s} {'t(s)':>6s}")
    for r in rows:
        print(
            f"  {r['n']:4d} {r['nc']:6d} {r['L2_recon']:11.3e} {r['rate_L2']:6.2f} "
            f"{r['L2_avg']:11.3e} {r['rate_avg']:6.2f} {r['H1_broken']:11.3e} {r['rate_H1']:6.2f} "
            f"{r['smin_rel']:10.2e} {r['nnz_mean']:6.1f} {r['time_s']:6.2f}"
        )


def cmd_converge(args) -> int:
    cfg = BUILTIN_SCHEMES[args.scheme]
    prob = get_problem(args.problem, args.tensor)
    levels = [int(x) for x in args.levels.split(",")]
    rows = run_convergence(cfg, MESHES[args.mesh], prob, levels)
    print(f"== Convergence: scheme={args.scheme} mesh={args.mesh} problem={args.problem} tensor={args.tensor} ==")
    _print_conv_table(rows)
    return 0


def cmd_compare(args) -> int:
    names = [s.strip() for s in args.schemes.split(",")]
    cfgs = [BUILTIN_SCHEMES[name] for name in names]
    prob = get_problem(args.problem, args.tensor)
    levels = [int(x) for x in args.levels.split(",")]
    results = compare_schemes(cfgs, MESHES[args.mesh], prob, levels)
    print(f"== Compare Schemes on mesh={args.mesh} problem={args.problem} tensor={args.tensor} ==")
    for name, rows in results.items():
        print(f"\n-- {name} --")
        _print_conv_table(rows)
    return 0


def cmd_opdiag(args) -> int:
    cfg = BUILTIN_SCHEMES[args.scheme]
    prob = get_problem(args.problem, args.tensor)
    levels = [int(x) for x in args.levels.split(",")]
    print(f"== Operator Diagnostics (L1.5): scheme={args.scheme} mesh={args.mesh} problem={args.problem} tensor={args.tensor} ==")
    print(f"  {'n':>4s} {'nc':>5s} {'sym_def':>9s} {'norm_def':>9s} {'sym_lmin':>10s} {'l2_slmin':>10s} "
          f"{'smin':>9s} {'cond':>9s} {'res_L2':>9s} {'err_avg':>9s} {'err/res':>8s}")
    for n in levels:
        mesh = MESHES[args.mesh](n)
        scheme = FVMScheme(mesh, prob.Lam, cfg)
        d = diagnose_operator(scheme, prob)
        print(
            f"  {n:4d} {d['nc']:5d} {d['symmetry_defect']:9.2e} {d['normality_defect']:9.2e} "
            f"{d['sym_lambda_min']:10.2e} {d['l2_sym_lambda_min']:10.2e} "
            f"{d['sigma_min']:9.2e} {d['condition']:9.2e} {d['residual_l2']:9.2e} "
            f"{d['error_l2avg']:9.2e} {d['error_over_residual']:8.2f}"
        )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Gemini `fvm_lab` FVM scheme development & diagnostic tool")
    sub = ap.add_subparsers(dest="cmd", required=True)

    sub.add_parser("list", help="List built-in schemes, problems, tensors, and meshes")

    p_chk = sub.add_parser("check", help="Run structural redlight checks on a scheme")
    p_chk.add_argument("--scheme", default="p2_sipg", choices=sorted(BUILTIN_SCHEMES))
    p_chk.add_argument("--problem", default="u3_quad", choices=sorted(BUILTIN_PROBLEMS))
    p_chk.add_argument("--tensor", default="I", choices=sorted(TENSORS))
    p_chk.add_argument("--mesh", default="quad", choices=sorted(MESHES))
    p_chk.add_argument("--n", type=int, default=8)

    p_conv = sub.add_parser("converge", help="Run multi-level convergence study")
    p_conv.add_argument("--scheme", default="p2_sipg", choices=sorted(BUILTIN_SCHEMES))
    p_conv.add_argument("--problem", default="u1_sin", choices=sorted(BUILTIN_PROBLEMS))
    p_conv.add_argument("--tensor", default="I", choices=sorted(TENSORS))
    p_conv.add_argument("--mesh", default="tri", choices=sorted(MESHES))
    p_conv.add_argument("--levels", default="8,16,32")

    p_cmp = sub.add_parser("compare", help="Compare multiple schemes side-by-side")
    p_cmp.add_argument("--schemes", default="p1_sipg,p2_sipg,p3_sipg_q2")
    p_cmp.add_argument("--problem", default="u1_sin", choices=sorted(BUILTIN_PROBLEMS))
    p_cmp.add_argument("--tensor", default="I", choices=sorted(TENSORS))
    p_cmp.add_argument("--mesh", default="tri", choices=sorted(MESHES))
    p_cmp.add_argument("--levels", default="8,16,32")

    p_op = sub.add_parser("opdiag", help="Run L1.5 operator spectral/coercivity diagnostics")
    p_op.add_argument("--scheme", default="p2_sipg", choices=sorted(BUILTIN_SCHEMES))
    p_op.add_argument("--problem", default="u1_sin", choices=sorted(BUILTIN_PROBLEMS))
    p_op.add_argument("--tensor", default="I", choices=sorted(TENSORS))
    p_op.add_argument("--mesh", default="quad", choices=sorted(MESHES))
    p_op.add_argument("--levels", default="4,8,16")

    args = ap.parse_args()
    return {
        "list": cmd_list,
        "check": cmd_check,
        "converge": cmd_converge,
        "compare": cmd_compare,
        "opdiag": cmd_opdiag,
    }[args.cmd](args)


if __name__ == "__main__":
    raise SystemExit(main())
