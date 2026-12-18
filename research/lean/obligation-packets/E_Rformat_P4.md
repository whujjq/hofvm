# Proof obligation packet: E_Rformat_P4

Project: pf-rt-tri
Link: `R_format` -> `L_P4`
Status: **open**  Priority: 3

## Root / source context

- `R_format` [partial]: 格式定义：RT1/RT2 reference/local 格式与全局 Piola/KKT 接口
  - 参考胞 RT1/RT2、Piola、质量/约束、块装配、通用 global coupled interface；完整全局物理格式仍未闭合。

## Target / leaf context

- `L_P4` [open]: P4：零调优参数
  - P4 零调优参数目前是 spec 条文与物理格式设计属性；尚无专门 Lean no-tuning 定理/全局格式审计。
  - leaf acceptance: 全局格式定义和边界/装配中无调优参数
  - leaf acceptance: 所有常数 h 无关且不为经验拟合

## Current link obligation

从格式定义证明无调优参数

## Required next step

尚无专门 no-tuning Lean 定理；先完整 global format 再审计所有常数/边界

## Acceptance criteria

- [ ] zero tuning parameters in global format
- [ ] (leaf) 全局格式定义和边界/装配中无调优参数
- [ ] (leaf) 所有常数 h 无关且不为经验拟合

## Suggested Lean files

- `HOFVM/PFRTTri/ReferenceGlobalCoupledAssembly.lean`
- `HOFVM/PFRTTri/ReferenceRT1Integrals.lean`
- `HOFVM/PFRTTri/ReferenceRT2Moments.lean`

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
