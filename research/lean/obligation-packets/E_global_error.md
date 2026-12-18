# Proof obligation packet: E_global_error

Project: pf-rt-tri
Link: `I_global` -> `I_error`
Status: **open**  Priority: 2

## Root / source context

- `I_global` [partial]: 全局耦合装配接口
  - 通用 finite-index KKT、block W、stacked B,C；两胞 RT1/RT2 全矩连续性实例已证；一般多胞物理 C rank 未证。

## Target / leaf context

- `I_error` [partial]: 离散解、误差方程与残差
  - 参考胞 P1/P2 load moments/functional/reference load KKT 已定义；global source/load lifting、global solution operator 与 discrete error equation 未定义。

## Current link obligation

全局耦合 KKT 解进入误差方程

## Required next step

global solution + load definition + consistency

## Acceptance criteria

- [ ] concrete scheme error equation

## Suggested Lean files

- `HOFVM/PFRTTri/ReferenceGlobalContinuityRT1.lean`
- `HOFVM/PFRTTri/ReferenceGlobalContinuityRT2.lean`
- `HOFVM/PFRTTri/ReferenceGlobalCoupledAssembly.lean`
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
