# `pf-rt-tri` Lean verification status (2026-12-16)

本次工作继续的是 `pf-rt-tri` 的 **r=1 参考层/局部层** 形式化。下面的
“已证”只指所列 Lean 定理本身；不把它外推为尚未完成的一般网格/变系数/
收敛/物理桥结论。

## 0. 当前证据边界（先读）

1. 已形式化的积分是**符号精确积分**：由多项式系数和单项式积分公式定义；
   与 Mathlib `MeasureTheory`/Lebesgue 积分的同一性尚未证明。
2. 已形式化的能量限于：
   - 参考三角形；
   - 常系数对称 SPD 张量；
   - 仿射 Piola 的代数拉回/显式质量矩阵。
3. 已形式化的约束限于：
   - 参考胞 `r=1` 的显式 `B`；
   - 双胞 + 一个完整共享面矩对（`L0,L1`）的代数 KKT 测试；
   - 抽象纯 Neumann gauge 代数。
4. **没有** 一般变系数 `Λ(x)`、实际网格 incidence、全局面 DOF 全局装配、
   Dirichlet/Neumann/mixed 的具体边界 RHS、`r=2`、P3 误差估计、P4 收敛定理
   或 P5 物理算子桥的 Lean 定理。
5. 已完成的定理的 `#print axioms` 均为标准三公理
   `[propext, Classical.choice, Quot.sound]`；未见 `sorryAx`。

## 1. 模块与已证内容

### 1.1 P0：抽象 KKT 代数

- `HOFVM/PFRTTri/KktAlgebra.lean`
  - `QuadPosDef` 定义及 `QuadPosDef.isUnit`、`schur_quadPosDef`、
    `kktMap_injective`；
  - 前提是抽象 `W` SPD、`B` 列满秩；不包含具体几何。

### 1.2 P1a/P1b：参考 `RT_1` 基、散度、DOF 和矩

- `HOFVM/PFRTTri/ReferenceRT1.lean`
  - 参考 `RT_1` 缩放基、`divRT1`、`div_surjective_on_P1`。
- `HOFVM/PFRTTri/ReferenceRT1DOF.lean`
  - 显式 8×8 `dofMatrix`、显式左逆 `dofLeftInverse`、
    `dofMatrix_mulVec_injective`、`dofMatrix_isUnit`。
- `HOFVM/PFRTTri/ReferenceRT1Integrals.lean`
  - `monomialIntegral`、`polyMoment`、`triIntegral`；
  - 三边法向矩和胞内 `∫ q_x,∫ q_y` 泛函；
  - `dofMatrixMoments_eq_dofMatrix`、
    `massMatrixMoments_eq_massMatrixRT1`；
  - `referenceMomentRow` 线性、`referenceMomentFun_injective`、
    `basisLin_injective`。
- `HOFVM/PFRTTri/ReferenceRT1Mass.lean`
  - 显式参考质量矩阵 `massMatrixRT1` 的有理 `L D Lᵀ` 分解与
    `massMatrixRT1_quadPosDef`。

### 1.3 P2：参考能量、约束和局部 KKT

- `HOFVM/PFRTTri/ReferenceMonomialMass.lean`
  - 六个标量单项式 `{1,x,y,x²,xy,y²}` 的 6×6 质量矩阵 SPD 证书。
- `HOFVM/PFRTTri/ScalarMonomialEnergy.lean`
  - 实符号矩 `triIntegralR`、标量平方展开
    `triIntegralR (p*p)=dᵀGd`、`triIntegralR_scalarPoly_sq_pos`。
- `HOFVM/PFRTTri/ReferenceTensorEnergy.lean`
  - 实际 `rt1MassMatrix a b c`、二次型一致性
    `rt1MassMatrix_dotProduct`、SPD 条件
    `rt1MassMatrix_quadPosDef`（`a>0, ac-b²>0`）。
- `HOFVM/PFRTTri/AffinePiolaEnergy.lean`
  - `affinePiolaM J LamInv = Jᵀ Λ⁻¹ J`、`affinePiolaM_pos`；
  - 拉回能量正性 `affinePiolaEnergy_pos`；
  - 物理局部质量矩阵 `affinePiolaMassMatrix_quadPosDef`。
- `HOFVM/PFRTTri/LocalConstraintRT1.lean`
  - 显式 `divergenceMatrixRT1`/`constraintMatrixRT1`；
    `constraintMatrixRT1_mulVec_injective`；
  - 对实际 `rt1MassMatrix` 的 `referenceRT1_schur_quadPosDef`、
    `referenceRT1_kktMap_injective`、`referenceRT1_kktMap_bijective`。
- `HOFVM/PFRTTri/AffinePiolaKKT.lean`
  - `affinePiolaKKT_bijective`：物理局部质量矩阵 + 参考约束矩阵的
    KKT 映射双射。

### 1.4 P1/P2：守恒、Pila 兼容、双胞装配

- `HOFVM/PFRTTri/ReferenceConservation.lean`
  - 单胞 `basis_local_flux_balance`、`local_flux_balance`；
  - 抽象双胞 `two_cell_global_flux_balance`。
- `HOFVM/PFRTTri/ReferenceDivergenceCompatibility.lean`
  - 实化后的 `divRT1 (basisRT1 j)` 与显式散度矩阵一致。
- `HOFVM/PFRTTri/TwoCellKKT.lean`
  - 双胞 + 单共享面矩 `twoCellKKT_eq_zero`；
  - 双胞 + 完整 `r=1` 共享面矩对 `twoCellKKTFull_eq_zero`；
  - 均为齐次 KKT 核为零的代数装配测试。
- `HOFVM/PFRTTri/GaugeAlgebra.lean`
  - 抽象规范增广 KKT：`gaugeAugmentedKKT_eq_zero`
    （`W` SPD、`ker B=span{1}`、`g·1≠0`）。

### 1.5 P3 复现

- `HOFVM/PFRTTri/ReferenceReproduction.lean`
  - `(P_1)^2` 向量场含于参考 `RT_1` 张成；
  - `referenceP1_flux_unique`：唯一系数复现（配合 `basisLin_injective`）。

## 2. 仍未闭合的根义务

### 2.1 P2 几何与全局

1. **测度积分同一性**：把 `triIntegral`/`triIntegralR` 与 Mathlib
   `MeasureTheory` 参考三角形积分严格连接。
2. **实际多边形/三角形网格**：cell/face incidence、共享面 DOF 编号、
   方向符号和 `r=1` 全部面矩的全局装配矩阵。
3. **物理约束变换**：仿射 Piola 下压力基与散度约束的严格推导
   （当前物理 KKT 的约束矩阵仍用参考 `B`）。
4. **一般变系数 `Λ(x)`**：非 B 样条/多项式积分与求积误差、SPD 证明。
5. **边界条件**：Dirichlet/mixed 的弱边界 RHS、Neumann 固定面矩、
   pure-Neumann 兼容条件，以及实际全局 `B` 的核刻画。
6. **全局 Schur/KKT 双射与 SPD**：目前只有参考局部和双胞代数测试。

### 2.2 P3/P4/P5

1. 通量/压力的局部和全局 L² 逼近估计、插值误差、稳定性和 inf-sup。
2. 直接收敛定理（不把 LP 当根假设）与网格一致常数。
3. 物理算子桥、散度–拉格朗日乘子桥、`#print axioms`/变异测试/独立审查。
4. `r=2` 的参考代数、局部能量、约束和收敛证明；当前 Lean 只形式化 `r=1`。

## 3. 复现/检查

```sh
cd /Users/jage/AI/hofvm
lake build HOFVM
python3 scripts/lean_verify.py check HOFVM/PFRTTri/ReferenceTensorEnergy.lean
python3 scripts/lean_verify.py check HOFVM/PFRTTri/LocalConstraintRT1.lean
python3 scripts/lean_verify.py check HOFVM/PFRTTri/TwoCellKKT.lean
python3 scripts/lean_verify.py check HOFVM/PFRTTri/GaugeAlgebra.lean
python3 scripts/lean_verify.py check HOFVM/PFRTTri/AffinePiolaKKT.lean
```

## 4. 结论

当前 Lean 工作已形成一个**参考 `RT_1`、常张量、局部/双胞的代数闭环**：
基与矩可逆、符号积分与 DOF/质量矩阵对齐、参考/仿射质量矩阵 SPD、
约束矩阵满列秩、局部/双胞 KKT 可解，以及抽象 gauge 代数。

它还不是完整 `pf-rt-tri` 验证：测度积分、实际网格全局装配、
一般变系数、全部边界分区、`r=2`、P3 误差/P4 收敛/P5 物理桥仍需补齐。
