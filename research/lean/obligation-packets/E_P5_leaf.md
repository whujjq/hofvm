# Proof obligation packet: E_P5_leaf

Project: pf-rt-tri
Link: `I_P5` -> `L_P5`
Status: **partial**  Priority: 2

## Root / source context

- `I_P5` [partial]: 全局 P5 物理桥（全矩）
  - 深度 2 局部守恒与显式 witness 已有；全局 physical flux/pressure 与全矩共享面胶合、全局边界函数未证。

## Target / leaf context

- `L_P5` [partial]: P5：全局物理桥/全矩共享面粘合
  - leaf acceptance: 全矩共享面连续性 C 的 rank 与 Bstack 单射
  - leaf acceptance: 全局物理散度/边界平衡与真实 global solution 连接

## Current link obligation

P5 全局物理桥闭合

## Required next step

all-moment global physical bridge

## Acceptance criteria

- [ ] global P5 root bridge
- [ ] (leaf) 全矩共享面连续性 C 的 rank 与 Bstack 单射
- [ ] (leaf) 全局物理散度/边界平衡与真实 global solution 连接

## Suggested Lean files

- `HOFVM/PFRTTri/ReferenceDyadicDepth2PhysicalConservation.lean`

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
