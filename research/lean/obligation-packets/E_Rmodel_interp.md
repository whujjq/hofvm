# Proof obligation packet: E_Rmodel_interp

Project: pf-rt-tri
Link: `R_model` -> `I_interp`
Status: **open**  Priority: 2

## Root / source context

- `R_model` [assumption]: 方程、数据、系数与正则性假设
  - Poisson/扩散方程的精确解正则性、统一椭圆系数、源项/边界数据与真解存在性；当前为显式定理参数而非全局形式化。

## Target / leaf context

- `I_interp` [open]: 真实 RT/P 插值与压力投影
  - canonical RT/P interpolation、real face moment extension、复曲线/物理 Piola 插值、pressure L2 projection 未定义。

## Current link obligation

从精确解假设构造真实 RT/P 插值与压力投影

## Required next step

定义 real moment extension、canonical RT/P interpolation/projection

## Acceptance criteria

- [ ] interpolation/projection definitions + approximation bridge

## Suggested Lean files

- `HOFVM/PFRTTri/ReferenceAffineTaylorApprox.lean`
- `HOFVM/PFRTTri/ReferenceDyadicGlobalP1.lean`
- `HOFVM/PFRTTri/ReferenceDyadicRT1.lean`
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
