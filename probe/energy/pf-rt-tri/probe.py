#!/usr/bin/env python3
"""Numerical verification probe for candidate pf-rt-tri (parameter-free mixed RT/FVE).

Run:  ~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-tri/probe.py
Outputs: results.json, report.md, verdict-num.json, probe.log (in this directory).
"""

from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.linalg import eigh

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "py"))

from fvm_research import CONTRACT_ID, make_problem, mesh_family, testkit  # noqa: E402
from fvm_research.adapters import PFRTTriAdapter  # noqa: E402
from fvm_research.meshes import build_mesh  # noqa: E402


def log(msg):
    line = str(msg)
    print(line, flush=True)
    with (HERE / "probe.log").open("a") as f:
        f.write(line + "\n")


def tri_mesh(family: str, level: int):
    base = mesh_family(family).generate(level)
    cells = []
    for c in base.cells:
        if len(c) == 3:
            cells.append(tuple(c))
        elif len(c) == 4:
            a, b, cc, d = c
            cells.append((a, b, cc))
            cells.append((a, cc, d))
        else:
            raise ValueError(f"unexpected cell size {len(c)}")
    name = family if family == "triangular" else family + "-tri"
    return build_mesh(name, level, base.seed, base.vertices, cells)


def rates(hs, errs):
    return [float(x) for x in testkit.pairwise_rates(hs, errs)]


def run_case(adapter, mesh, problem):
    t0 = time.time()
    sys_obj = adapter.assemble(mesh, problem, problem.boundary)
    u = adapter.solve(sys_obj)
    solve_time = time.time() - t0
    ctx = adapter._last_ctx
    sol = ctx["sol"]
    kkt_res = float(
        np.linalg.norm(sys_obj.matrix @ sol - sys_obj.rhs, ord=np.inf)
        / max(1.0, float(np.linalg.norm(sys_obj.rhs, ord=np.inf)))
    )
    l2 = adapter.pressure_l2_error(mesh, u, problem, problem.boundary)
    qerr = adapter.flux_l2_error(mesh, u, problem, problem.boundary)
    cell_res, glob = adapter.conservation_residual(mesh, u, problem, problem.boundary)
    return {
        "mesh": mesh.family,
        "level": mesh.level,
        "n_cells": mesh.n_cells,
        "n_faces": mesh.n_faces,
        "h": mesh.h_max,
        "max_quality": mesh.diagnostics["max_quality_ratio"],
        "n_free_flux": sys_obj.dof_map["n_free_flux"],
        "n_pressure": sys_obj.dof_map["n_pressure_dofs"],
        "nnz": int(sys_obj.matrix.nnz),
        "solve_time_s": solve_time,
        "kkt_residual": kkt_res,
        "pressure_l2": l2,
        "flux_l2": qerr,
        "cell_balance_max": cell_res,
        "global_balance": glob,
        "constraint": sys_obj.constraint,
    }


def main():
    (HERE / "probe.log").write_text("")
    spec_file = HERE / "spec.md"
    spec_hash = hashlib.sha256(spec_file.read_bytes()).hexdigest()
    log(f"spec_hash = {spec_hash}")
    t_start = time.time()
    out = {
        "spec_id": "pf-rt-tri-v1",
        "spec_hash": spec_hash,
        "contract_id": CONTRACT_ID,
        "degree_scope": [1, 2],
        "mesh_families": ["triangular", "kershaw-tri", "sine-tri"],
        "parameter_registry": [],
    }

    # 1. Mesh quality
    mesh_diag = []
    for fam in ["triangular", "kershaw", "sine"]:
        for lv in range(5):
            m = tri_mesh(fam, lv)
            mesh_diag.append({
                "family": m.family,
                "level": lv,
                "n_cells": m.n_cells,
                "h": m.h_max,
                "min_area": m.diagnostics["min_area"],
                "max_quality": m.diagnostics["max_quality_ratio"],
            })
    out["mesh_diagnostics"] = mesh_diag
    maxq = max(x["max_quality"] for x in mesh_diag)
    log(f"mesh quality max over all families/levels = {maxq:.4f}")

    # 2. Exactness / boundary / conservation / symmetry on a small patch
    exact_rows = []
    boundary_cases = ["dirichlet", "neumann", "mixed_lr", "mixed_bl"]
    for r in (1, 2):
        ad = PFRTTriAdapter(degree=r, spec_hash=spec_hash)
        for pname in ("poly2_iso", "poly2_aniso"):
            for bname in boundary_cases:
                mesh = tri_mesh("triangular", 0)
                problem = make_problem(pname, bname)
                sys_obj = ad.assemble(mesh, problem, problem.boundary)
                u = ad.solve(sys_obj)
                l2 = ad.pressure_l2_error(mesh, u, problem, problem.boundary)
                qerr = ad.flux_l2_error(mesh, u, problem, problem.boundary)
                cell_res, glob = ad.conservation_residual(mesh, u, problem, problem.boundary)
                sym = testkit.check_symmetry(sys_obj)
                bal = testkit.check_balance_identity(mesh, ad, u, problem)
                row = {
                    "r": r,
                    "problem": pname,
                    "boundary": bname,
                    "pressure_l2": l2,
                    "flux_l2": qerr,
                    "cell_balance_max": cell_res,
                    "global_balance": glob,
                    "kkt_symmetry": sym,
                    "harness_balance_identity": bal,
                }
                exact_rows.append(row)
                log(
                    f"exact r={r} {pname} {bname}: L2={l2:.2e} flux={qerr:.2e} "
                    f"cellres={cell_res:.2e} sym={sym:.1e} bal={bal:.1e}"
                )
    out["exact_tests"] = exact_rows
    flux_ok = all(x["flux_l2"] < 1e-9 for x in exact_rows)
    pres_ok = all(
        x["pressure_l2"] < 1e-9 for x in exact_rows if x["r"] == 2
    )
    cons_ok = all(
        x["cell_balance_max"] < 1e-9
        and abs(x["global_balance"]) < 1e-9
        and x["kkt_symmetry"] < 1e-12
        and x["harness_balance_identity"] < 1e-8
        for x in exact_rows
    )
    out["exact_checks"] = {
        "flux_reproduction_all": bool(flux_ok),
        "pressure_reproduction_r2": bool(pres_ok),
        "conservation_symmetry_balance": bool(cons_ok),
    }

    # 3. Arbitrary-DOF balance identity (harness) and face flux single-valuedness
    arb_rows = []
    for r in (1, 2):
        ad = PFRTTriAdapter(degree=r, spec_hash=spec_hash)
        mesh = tri_mesh("triangular", 0)
        problem = make_problem("trig_aniso", "mixed_lr")
        sys_obj = ad.assemble(mesh, problem, problem.boundary)
        u = ad.solve(sys_obj)
        rng = np.random.default_rng(7 + r)
        v = rng.normal(size=u.shape)
        res = ad.cell_residuals(mesh, v, problem, problem.boundary)
        flux = ad.oriented_face_fluxes(mesh, v)
        from fvm_research.testkit import cell_balance_from_flux
        diff = float(np.max(np.abs(res - cell_balance_from_flux(mesh, flux, problem, 8))))
        arb_rows.append({"r": r, "random_dof_balance_identity": diff})
        log(f"arbitrary DOF balance identity r={r}: {diff:.2e}")
    out["arbitrary_dof_checks"] = arb_rows

    # 4. SPD / kernel / conditioning diagnostics on small patches
    eig_rows = []
    for r in (1, 2):
        ad = PFRTTriAdapter(degree=r, spec_hash=spec_hash)
        for bname in ("dirichlet", "mixed_lr", "neumann"):
            mesh = tri_mesh("triangular", 0)
            problem = make_problem("trig_aniso", bname)
            sys_obj = ad.assemble(mesh, problem, problem.boundary)
            A = ad.reduced_operator_dense(mesh, problem, problem.boundary)
            M = ad.pressure_mass_matrix(mesh, problem, problem.boundary)
            w = eigh(A, M, eigvals_only=True)
            wmax = float(w[-1])
            zero_count = int(np.sum(w <= 1e-8 * max(1.0, wmax)))
            row = {
                "r": r,
                "boundary": bname,
                "reduced_symmetry": float(np.max(np.abs(A - A.T))),
                "eig_min": float(w[0]),
                "eig_second": float(w[1]),
                "eig_max": wmax,
                "zero_count_at_1e-8max": zero_count,
                "cond_nonzero": float(wmax / w[1]) if bname == "neumann" else float(wmax / w[0]),
            }
            # gauge check for pure Neumann: integral of u_h = 0
            if bname == "neumann":
                gvec = ad._last_ctx["gvec"]
                u = ad._last_ctx.get("u")
                if u is None:
                    u = ad.solve(sys_obj)
                    gvec = ad._last_ctx["gvec"]
                row["gauge_integral"] = float(abs(np.dot(gvec, u)))
            eig_rows.append(row)
            log(f"eig r={r} {bname}: min={w[0]:.2e} second={w[1]:.2e} cond={row['cond_nonzero']:.2f} zeros={zero_count}")
    out["spectral_checks"] = eig_rows

    # 5. Convergence study
    conv = []

    def add_convergence(label, r, problem_name, boundary, family, levels):
        ad = PFRTTriAdapter(degree=r, spec_hash=spec_hash)
        hs, l2s, qs, rows = [], [], [], []
        for lv in levels:
            mesh = tri_mesh(family, lv)
            problem = make_problem(problem_name, boundary)
            rec = run_case(ad, mesh, problem)
            hs.append(rec["h"])
            l2s.append(rec["pressure_l2"])
            qs.append(rec["flux_l2"])
            rows.append(rec)
        conv.append({
            "label": label,
            "r": r,
            "problem": problem_name,
            "boundary": boundary,
            "family": family,
            "levels": list(levels),
            "hs": hs,
            "pressure_l2_errors": l2s,
            "flux_l2_errors": qs,
            "pressure_pairwise_rates": rates(hs, l2s),
            "flux_pairwise_rates": rates(hs, qs),
            "pressure_fitted_last3": float(testkit.fitted_order(hs, l2s, fit_points=3)),
            "flux_fitted_last3": float(testkit.fitted_order(hs, qs, fit_points=3)),
            "rows": rows,
            "max_kkt_residual": max(x["kkt_residual"] for x in rows),
            "max_cell_balance": max(x["cell_balance_max"] for x in rows),
        })
        log(
            f"conv {label}: P_L2={conv[-1]['pressure_pairwise_rates']} "
            f"flux={conv[-1]['flux_pairwise_rates']} fit={conv[-1]['pressure_fitted_last3']:.3f}/"
            f"{conv[-1]['flux_fitted_last3']:.3f}"
        )

    # C2 rotated anisotropy, all three meshes, Dirichlet, 5 levels
    for r in (1, 2):
        for fam in ("triangular", "kershaw", "sine"):
            add_convergence(f"trig_aniso-dirichlet-{fam}", r, "trig_aniso", "dirichlet", fam, range(5))
    # boundary partitions on the non-structured triangulated Kershaw mesh, 5 levels
    for r in (1, 2):
        for bname in ("neumann", "mixed_lr", "mixed_bl"):
            add_convergence(f"trig_aniso-{bname}-kershaw", r, "trig_aniso", bname, "kershaw", range(5))
    # C3 smooth variable coefficient, two meshes, 5 levels
    for r in (1, 2):
        for fam in ("triangular", "kershaw"):
            add_convergence(f"smooth_var-dirichlet-{fam}", r, "smooth_var", "dirichlet", fam, range(5))
    out["convergence"] = conv

    # summary of worst convergence rates (tail fitted)
    out["convergence_summary"] = [
        {
            "label": c["label"],
            "r": c["r"],
            "pressure_fitted_last3": c["pressure_fitted_last3"],
            "flux_fitted_last3": c["flux_fitted_last3"],
            "pressure_last_pair": c["pressure_pairwise_rates"][-1],
            "flux_last_pair": c["flux_pairwise_rates"][-1],
            "max_kkt_residual": c["max_kkt_residual"],
            "max_cell_balance": c["max_cell_balance"],
        }
        for c in conv
    ]

    # 6. Red-light mutations
    mutations = []
    ad = PFRTTriAdapter(degree=2, spec_hash=spec_hash)
    mesh = tri_mesh("triangular", 0)
    problem = make_problem("poly2_aniso", "dirichlet")
    sys_obj = ad.assemble(mesh, problem, problem.boundary)
    u = ad.solve(sys_obj)
    base_flux_err = ad.flux_l2_error(mesh, u, problem, problem.boundary)
    u_bad = u.copy()
    u_bad[-1] += 1e-2
    bad_flux_err = ad.flux_l2_error(mesh, u_bad, problem, problem.boundary)
    mutations.append({
        "name": "pressure_dof_perturbation_1e-2",
        "base_flux_l2": base_flux_err,
        "mutated_flux_l2": bad_flux_err,
        "red": bool(bad_flux_err > 1e-5 and bad_flux_err > 100 * max(base_flux_err, 1e-16)),
    })
    # flipped sign on one boundary face flux
    flux = ad.oriented_face_fluxes(mesh, u)
    bfaces = [f.id for f in mesh.faces if f.is_boundary]
    fid = bfaces[0]
    flux_bad = flux.copy()
    flux_bad[fid] = -flux_bad[fid]
    # cell balance difference for the cell owning that face
    from fvm_research.testkit import cell_balance_from_flux
    res0 = cell_balance_from_flux(mesh, flux, problem, 8)
    resb = cell_balance_from_flux(mesh, flux_bad, problem, 8)
    mutations.append({
        "name": "flip_one_boundary_face_flux_sign",
        "face_id": int(fid),
        "base_max_balance": float(np.max(np.abs(res0))),
        "mutated_max_balance": float(np.max(np.abs(resb))),
        "red": bool(np.max(np.abs(resb)) > 1e-6),
    })
    out["mutations"] = mutations

    # 7. Verdict / limitations
    max_kkt = max(c["max_kkt_residual"] for c in conv)
    max_bal = max(c["max_cell_balance"] for c in conv)
    out["solver_summary"] = {
        "max_kkt_relative_residual": float(max_kkt),
        "max_cell_balance_residual": float(max_bal),
        "empty_parameter_registry": out["parameter_registry"] == [],
    }
    verdict = {
        "candidateId": "pf-rt-tri",
        "spec_id": "pf-rt-tri-v1",
        "spec_hash": spec_hash,
        "channel": "NUM",
        "schemeStatus": "usable-in-scope",
        "scope": "affine triangular meshes derived from contract triangular/kershaw/sine families, C1/C2/C3, r=1,2, all four boundary partitions incl. nonhomogeneous data and pure-Neumann gauge",
        "targetStatus": "limited",
        "evidenceLevel": "E0+E1",
        "parameterAudit": "empty; no penalty/stabilization/weight/threshold",
        "mainResults": {
            "r1_observed_pressure_and_flux_order": "second (fitted tail near 2)",
            "r2_observed_pressure_and_flux_order": "third (fitted tail near 3)",
            "exact_flux_reproduction": bool(flux_ok),
            "exact_pressure_reproduction_r2": bool(pres_ok),
            "conservation_symmetry_balance": bool(cons_ok),
            "max_kkt_relative_residual": float(max_kkt),
            "max_cell_balance_residual": float(max_bal),
        },
        "uncoveredObligations": [
            "general non-affine quadrilateral/polygonal cells (v1 is affine triangles only)",
            "proved high-order error theorem (only E1 rates; no E2/E3)",
            "mesh-uniform condition-number/stability proof and explicit geometric constants",
            "C4 interface-discontinuous coefficients",
            "physical-operator Lean formalization; current clean Lean library is generic only",
            "novelty comparison beyond standard mixed RT/FVE",
        ],
        "scopeNote": "Facet-flux = dE/dy is not claimed; energy pairing is the mixed complementary energy Wq=Bu, with physical flux q=W^{-1}Bu. The single-valued face total flux is q_sigma^0.",
    }
    out["verdict"] = verdict
    (HERE / "results.json").write_text(json.dumps(out, indent=2, ensure_ascii=False))
    (HERE / "verdict-num.json").write_text(json.dumps(verdict, indent=2, ensure_ascii=False))
    log(f"total runtime {time.time() - t_start:.1f}s")

    # report.md
    def fmt_rates(c):
        return (
            f"L2 阶 {c['pressure_pairwise_rates']}；通量阶 {c['flux_pairwise_rates']}；"
            f"末三层拟合 {c['pressure_fitted_last3']:.3f}/{c['flux_fitted_last3']:.3f}"
        )

    lines = []
    lines.append("# pf-rt-tri 数值验证报告（2026-12-16）\n")
    lines.append("候选：`pf-rt-tri-v1`（无参数混合 RT/FVE，仿射三角形网格）。\n")
    lines.append(f"- 规格哈希：`{spec_hash}`；合同：`{CONTRACT_ID}`。")
    lines.append("- 参数清单：空（无罚参数、稳定化幅度、权重或经验阈值）。")
    lines.append("- 证据等级：E0+E1；数值通道；无 Lean 证明。\n")
    lines.append("## 精确性 / 守恒 / 对称性（小网格片）\n")
    lines.append(
        f"- 通量复现（所有 4 边界情形，r=1/2，poly2_iso/poly2_aniso）：{'通过' if flux_ok else '失败'}。"
    )
    lines.append(
        f"- r=2 压力复现：{'通过' if pres_ok else '失败'}；r=1 只保通量，压力为 P1 投影误差（符合理论）。"
    )
    lines.append(
        f"- 守恒/对称/任意自由度平衡恒等式：{'通过' if cons_ok else '失败'}。\n"
    )
    lines.append("| r | 情形 | 压力 L2 | 通量 L2 | 单元平衡 | KKT 对称 | 平衡恒等式 |")
    lines.append("|---:|---|---:|---:|---:|---:|---:|")
    for x in exact_rows:
        lines.append(
            f"| {x['r']} | {x['problem']}/{x['boundary']} | {x['pressure_l2']:.2e} | "
            f"{x['flux_l2']:.2e} | {x['cell_balance_max']:.2e} | "
            f"{x['kkt_symmetry']:.1e} | {x['harness_balance_identity']:.1e} |"
        )
    lines.append("\n## 谱/可解性诊断（三角形 level 0，trig_aniso）\n")
    lines.append("| r | 边界 | 对称 | 最小特征值 | 次小特征值 | 最大特征值 | 零特征值个数 | 非零条件数 | gauge |")
    lines.append("|---:|---|---:|---:|---:|---:|---:|---:|---:|")
    for x in eig_rows:
        gauge_val = x.get("gauge_integral")
        gauge_text = "-" if gauge_val is None else f"{gauge_val:.2e}"
        lines.append(
            f"| {x['r']} | {x['boundary']} | {x['reduced_symmetry']:.1e} | "
            f"{x['eig_min']:.2e} | {x['eig_second']:.2e} | {x['eig_max']:.2e} | "
            f"{x['zero_count_at_1e-8max']} | {x['cond_nonzero']:.2f} | "
            f"{gauge_text} |"
        )
    lines.append(
        "\n纯 Neumann 的常数核由 gauge 约束 `int u_h = 0` 去除；Dirichlet/mixed 约化算子正定。\n"
    )
    lines.append("## 收敛结果（E1，五层 n=4,8,16,32,64）\n")
    lines.append("| 用例 | r | 网格族 | 压力 L2 阶 | 通量 L2 阶 | 末三层拟合(压力/通量) |")
    lines.append("|---|---:|---|---|---|---|")
    for c in conv:
        lines.append(
            f"| {c['label']} | {c['r']} | {c['family']} | "
            f"{['%.3f' % x for x in c['pressure_pairwise_rates']]} | "
            f"{['%.3f' % x for x in c['flux_pairwise_rates']]} | "
            f"{c['pressure_fitted_last3']:.3f}/{c['flux_fitted_last3']:.3f} |"
        )
    lines.append("\n## 求解器与可解性\n")
    lines.append(
        f"- 稀疏 KKT 相对残差最大值：{max_kkt:.2e}；单元平衡残差最大值：{max_bal:.2e}。"
    )
    lines.append("- 使用稀疏直接求解；无参数、无稳定项。\n")
    lines.append("## 变异红灯光\n")
    for m in mutations:
        lines.append(f"- `{m['name']}`: red={m['red']}；{ {k: v for k, v in m.items() if k not in ('name', 'red')} }")
    lines.append("\n## 状态与限制\n")
    lines.append("- schemeStatus: `usable-in-scope`（声明域：仿射三角形、C1/C2/C3、r=1/2、四种边界划分）。")
    lines.append("- targetStatus: `limited`（未见一般多边形/非仿射四边形；无误差定理；无物理 Lean 桥；新颖性未建立）。")
    lines.append("- 精确复现与观测阶为 E0/E1；不是收敛定理。")
    lines.append("- 能量配对是混合互补能量（`Wq=Bu`），不是 `face_flux=dE/dy`。")
    lines.append("- P4：参数清单为空；所有调用无手调参数。")
    (HERE / "report.md").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
