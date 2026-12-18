# Proof obligation packet: E_error_P3

Project: pf-rt-tri
Link: `I_error` -> `L_P3`
Status: **open**  Priority: 2

## Root / source context

- `I_error` [partial]: 离散解、误差方程与残差
  - 参考胞 P1/P2 load、global cell load/RHS 与 block/reduced load KKT 已定义；完整 stacked coupled boundary/continuity RHS shift、global solution operator 与 discrete error equation 未定义。

## Target / leaf context

- `L_P3` [open]: P3/P4：离散误差阶与根收敛
  - leaf acceptance: 真实插值/压力投影
  - leaf acceptance: 离散误差方程与 h 无关稳定估计
  - leaf acceptance: 由实际离散定义推出声明误差阶（无 LP 假设）

## Current link obligation

从误差方程、稳定性和插值逼近推出 P3/P4 根收敛

## Required next step

P3/P4 root theorem without LP assumption

## Acceptance criteria

- [ ] declared order convergence root
- [ ] (leaf) 真实插值/压力投影
- [ ] (leaf) 离散误差方程与 h 无关稳定估计
- [ ] (leaf) 由实际离散定义推出声明误差阶（无 LP 假设）

## Suggested Lean files

- `HOFVM/PFRTTri/ReferenceGlobalLoadAssembly.lean`
- `HOFVM/PFRTTri/ReferencePhysicalLoad.lean`

## Guardrails

- Do not weaken the theorem statement or swap the target operator.
- Do not add tuning parameters or h-dependent constants.
- Do not use sorry/admit/custom axiom/native_decide.
- Distinguish local/reference-cell results from global scheme-level results.
- New Lean must be checked with `lake build HOFVM`, mutation test, and full `python3 scripts/lean_verify.py gate`.
- Record scope/assumption changes in theorem-tree, assumption-ledger, README and handoff.

## Suggested verification commands

```sh
lake build HOFVM
python3 scripts/lean_verify.py gate
```
