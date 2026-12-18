# Proof obligation packet: E_global_P2

Project: pf-rt-tri
Link: `I_global` -> `L_P2`
Status: **partial**  Priority: 1

## Root / source context

- `I_global` [partial]: 全局耦合装配接口
  - 通用 finite-index KKT、block W、stacked B,C；两胞 RT1/RT2 全矩连续性实例已证；一般多胞物理 C rank 未证。

## Target / leaf context

- `L_P2` [partial]: P2：全局 KKT 核/可解性
  - leaf acceptance: 由真实全局 B/C/边界行证明 stacked constraint 单射
  - leaf acceptance: 全局 Schur 正定或等价 mixed inf-sup

## Current link obligation

全局耦合装配解决 P2 的 B/C 单射与 KKT 稳定性

## Required next step

第一层四胞 RT1/RT2 全矩 C/Bstack 已证；下一步一般多胞/多深度、物理朝向与全局 C rank

## Acceptance criteria

- [ ] RT2 and general multi-cell shared-face all-moment C rank proof
- [ ] (leaf) 由真实全局 B/C/边界行证明 stacked constraint 单射
- [ ] (leaf) 全局 Schur 正定或等价 mixed inf-sup

## Suggested Lean files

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
