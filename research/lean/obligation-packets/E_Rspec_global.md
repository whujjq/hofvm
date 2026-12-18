# Proof obligation packet: E_Rspec_global

Project: pf-rt-tri
Link: `R_spec` -> `I_global`
Status: **partial**  Priority: 1

## Root / source context

- `R_spec` [partial]: 锁定 spec：边界/DOF/零调优/局部守恒口径
  - 研究 spec 固定了 Dirichlet weak load、Neumann essential flux moments、pure-Neumann gauge、无调优参数；Lean 已局部对齐但全局边界行未装配。

## Target / leaf context

- `I_global` [partial]: 全局耦合装配接口
  - 通用 finite-index KKT、block W、stacked B,C；两胞 RT1/RT2 全矩连续性实例已证；一般多胞物理 C rank 未证。

## Current link obligation

从 spec 的全局自由度语义构造 stacked constraint 与耦合 KKT

## Required next step

第一层四胞 RT1/RT2 全矩实例已证；继续一般多胞/多深度/物理朝向全局 C rank

## Acceptance criteria

- [ ] Bstack injective on a non-vacuous full-moment instance

## Suggested Lean files

- `HOFVM/PFRTTri/ReferenceGlobalContinuityFirstLevelRT1.lean`
- `HOFVM/PFRTTri/ReferenceGlobalContinuityFirstLevelRT2.lean`
- `HOFVM/PFRTTri/ReferenceGlobalContinuityRT1.lean`
- `HOFVM/PFRTTri/ReferenceGlobalContinuityRT2.lean`
- `HOFVM/PFRTTri/ReferenceGlobalCoupledAssembly.lean`
- `HOFVM/PFRTTri/ReferenceGlobalCoupledRHS.lean`
- `HOFVM/PFRTTri/ReferenceWeakConstraintBridge.lean`
- `HOFVM/PFRTTri/ReferenceWeakDirichletLoad.lean`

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
