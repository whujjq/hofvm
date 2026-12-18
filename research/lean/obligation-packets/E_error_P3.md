# Proof obligation packet: E_error_P3

Project: pf-rt-tri
Link: `I_error` -> `L_P3`
Status: **open**  Priority: 2

## Root / source context

- `I_error` [partial]: 离散解、误差方程与残差
  - 参考/全局 cell load RHS 与代数混合误差方程已定义；真实 interpolation residual、解析 consistency/approximation 与 global solution error equation 未完成。

## Target / leaf context

- `L_P3` [partial]: P3/P4：离散误差阶与根收敛
  - 参考胞 RT1/RT2 插值、P1/P2 projection、代数误差方程与 abstract mixed convergence interface 已定义；具体 global 稳定性/逼近/一致性实例与 P3/P4 root 定理未证。
  - leaf acceptance: 真实插值/压力投影
  - leaf acceptance: 离散误差方程与 h 无关稳定估计
  - leaf acceptance: 由实际离散定义推出声明误差阶（无 LP 假设）

## Current link obligation

从误差方程、稳定性和插值逼近推出 P3/P4 根收敛

## Required next step

fixed finite-system KKT stability bound 已证；仍缺 mesh-family-uniform stability、H(div) interpolant、O(h^k) approximation/residual consistency 的具体实例，不能算 P3/P4 根

## Acceptance criteria

- [ ] concrete global stability instance
- [ ] concrete global interpolation/projection approximation
- [ ] concrete residual consistency and h_n→0 root
- [ ] (leaf) 真实插值/压力投影
- [ ] (leaf) 离散误差方程与 h 无关稳定估计
- [ ] (leaf) 由实际离散定义推出声明误差阶（无 LP 假设）

## Suggested Lean files

- `HOFVM/PFRTTri/ReferenceDiscreteErrorEquation.lean`
- `HOFVM/PFRTTri/ReferenceDivergenceConsistency.lean`
- `HOFVM/PFRTTri/ReferenceGlobalKKTStability.lean`
- `HOFVM/PFRTTri/ReferenceGlobalLoadAssembly.lean`
- `HOFVM/PFRTTri/ReferenceGlobalResidualConsistency.lean`
- `HOFVM/PFRTTri/ReferenceInterpolationRT1.lean`
- `HOFVM/PFRTTri/ReferenceInterpolationRT2.lean`
- `HOFVM/PFRTTri/ReferenceInterpolationResidual.lean`
- `HOFVM/PFRTTri/ReferenceMixedConvergenceInterface.lean`
- `HOFVM/PFRTTri/ReferencePhysicalLoad.lean`
- `HOFVM/PFRTTri/ReferencePressureProjection.lean`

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
