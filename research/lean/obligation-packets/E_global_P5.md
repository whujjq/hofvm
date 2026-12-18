# Proof obligation packet: E_global_P5

Project: pf-rt-tri
Link: `I_global` -> `I_P5`
Status: **partial**  Priority: 1

## Root / source context

- `I_global` [partial]: 全局耦合装配接口
  - 通用 finite-index KKT、block W、stacked B,C；两胞 RT1/RT2 全矩连续性实例已证；一般多胞物理 C rank 未证。

## Target / leaf context

- `I_P5` [partial]: 全局 P5 物理桥（全矩）
  - 深度 2 局部守恒与显式 witness 已有；全局 physical flux/pressure 与全矩共享面胶合、全局边界函数未证。

## Current link obligation

由全局耦合 flux/pressure 与共享面粘合连接 P5 全矩物理守恒

## Required next step

从完整 C/Bstack 和 physical face moment 定义全局 P5 balance

## Acceptance criteria

- [ ] global all-moment physical bridge

## Suggested Lean files

- `HOFVM/PFRTTri/ReferenceDyadicDepth2PhysicalConservation.lean`
- `HOFVM/PFRTTri/ReferenceGlobalContinuityFirstLevelRT1.lean`
- `HOFVM/PFRTTri/ReferenceGlobalContinuityFirstLevelRT2.lean`
- `HOFVM/PFRTTri/ReferenceGlobalContinuityRT1.lean`
- `HOFVM/PFRTTri/ReferenceGlobalContinuityRT2.lean`
- `HOFVM/PFRTTri/ReferenceGlobalCoupledAssembly.lean`
- `HOFVM/PFRTTri/ReferenceGlobalCoupledRHS.lean`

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
