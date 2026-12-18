# Proof obligation packet: E_interp_error

Project: pf-rt-tri
Link: `I_interp` -> `I_error`
Status: **open**  Priority: 2

## Root / source context

- `I_interp` [partial]: 真实 RT/P 插值与压力投影
  - 实系数 RT1/RT2 解析矩泛函、参考胞 RT1/RT2 插值与 P1/P2 symbolic pressure projection 已证；完整 P1 commuting diagram、Lebesgue measure bridge、Piola pullback、global piecewise interpolant/projection 未完成。

## Target / leaf context

- `I_error` [partial]: 离散解、误差方程与残差
  - 参考胞 P1/P2 load、global cell load/RHS 与 block/reduced load KKT 已定义；完整 stacked coupled boundary/continuity RHS shift、global solution operator 与 discrete error equation 未定义。

## Current link obligation

由插值/投影构造离散解误差方程

## Required next step

RT1/RT2 插值与 P1/P2 projection 已定义；下一步组装 actual discrete error equation

## Acceptance criteria

- [ ] error equation

## Suggested Lean files

- `HOFVM/PFRTTri/ReferenceDyadicGlobalP1.lean`
- `HOFVM/PFRTTri/ReferenceDyadicRT1.lean`
- `HOFVM/PFRTTri/ReferenceGlobalLoadAssembly.lean`
- `HOFVM/PFRTTri/ReferenceInterpolationRT1.lean`
- `HOFVM/PFRTTri/ReferenceInterpolationRT2.lean`
- `HOFVM/PFRTTri/ReferencePhysicalLoad.lean`
- `HOFVM/PFRTTri/ReferencePressureProjection.lean`
- `HOFVM/PFRTTri/ReferenceRealMomentFunctional.lean`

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
