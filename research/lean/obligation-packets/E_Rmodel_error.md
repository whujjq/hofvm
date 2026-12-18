# Proof obligation packet: E_Rmodel_error

Project: pf-rt-tri
Link: `R_model` -> `I_error`
Status: **partial**  Priority: 2

## Root / source context

- `R_model` [assumption]: 方程、数据、系数与正则性假设
  - Poisson/扩散方程的精确解正则性、统一椭圆系数、源项/边界数据与真解存在性；当前为显式定理参数而非全局形式化。

## Target / leaf context

- `I_error` [partial]: 离散解、误差方程与残差
  - 参考/全局 cell load RHS 与代数混合误差方程已定义；真实 interpolation residual、解析 consistency/approximation 与 global solution error equation 未完成。

## Current link obligation

从方程/数据定义实际离散解、load moments 与离散误差方程

## Required next step

reference/global cell load RHS 已装配；下一步 stacked coupled boundary/continuity RHS shift 与 actual discrete error equation

## Acceptance criteria

- [ ] global physical load/solution and actual discrete error equation

## Suggested Lean files

- `HOFVM/PFRTTri/ReferenceAffineTaylorApprox.lean`
- `HOFVM/PFRTTri/ReferenceDiscreteErrorEquation.lean`
- `HOFVM/PFRTTri/ReferenceGlobalLoadAssembly.lean`
- `HOFVM/PFRTTri/ReferencePhysicalLoad.lean`
- `HOFVM/PFRTTri/ReferenceVariableEnergyRT1.lean`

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
