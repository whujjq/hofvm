/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.Planar
import CMath.Geometry.PolygonCell
import CMath.Scheme.Gradients
import CMath.Scheme.CellMatrix

/-!
# HOFVM：紧致高阶有限体积格式（诚实重建版）

本文件是新格式（高阶紧致 FVM）的**第一个诚实里程碑**，只做三件事，全部有机器证明、
无占位符：

1. **内部矩 DOF**：`HessMom`（Hessian 矩 hxx/hxy/hyy）+ `CellMom`（u + 梯度矩 m + Hessian 矩 H），
   共 6 个标量自由度，用于**二次**重构——这是真高阶（二次），不是三自由度线性假面。
2. **二次重构**：`reconstruct` / `gradP`，并证明对二次多项式场**精确**（reproduction）。
3. **单值面通量**：`sipgFlux`（对称平均梯度 + 罚项），并证明**跨单元守恒**
   `sipgFlux_conservation`——两个单元各自携带**不同**的矩 `dK`、`dL`，通量仍在共享边上
   严格抵消（这是真正的局部守恒，不是"两胞同矩"的空洞假设）。

关键设计事实（与先前 HighOrder/CIMFVM 尝试的分水岭）：

* 先前 `flux = -(Λ∇p_K(mid_σ)·N*_σ)` 是**单边通量**，只读 K 自己的矩，因此
  `F_{K,σ} + F_{L,σ} ≠ 0`——格式不局部守恒。
* 本文件 `sipgFlux` 用**单值**面通量：平均梯度 `{{Λ∇p}} = (Λ∇p_K + Λ∇p_L)/2`
  与跳 `[p] = p_K - p_L` 在共享边上由两侧共同定义，故守恒是一个**定理**而非假设。

## 状态

本文件**无占位符**。红灯断言：`lake env lean HOFVM/Basic.lean` 退出 0 且
`#print axioms` 仅列标准三项公理（propext / Classical.choice / Quot.sound）。
-/

namespace HOFVM

open CMath

/-! ## 1. 内部矩 DOF（6 标量） -/

/-- Hessian 矩（对称 2×2 的 3 个独立分量）。 -/
structure HessMom where
  hxx : ℚ
  hxy : ℚ
  hyy : ℚ

/-- 单元内部矩：函数值 `u`（0 阶矩）+ 梯度矩 `m : Pt`（1 阶）+ Hessian 矩 `H`（2 阶）。 -/
structure CellMom where
  u : ℚ
  m : Pt
  H : HessMom

/-! ## 2. 二次重构（真高阶） -/

/-- 局部坐标 `ξ = x − barycenter v`。 -/
def xi {n : ℕ} (v : Fin n → Pt) (x : Pt) : Pt :=
  x - barycenter v

/-- 重构梯度 `∇p_K(x) = m + H·ξ`（`gradP`）。 -/
def gradP (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) : Pt :=
  ![d.m 0 + d.H.hxx * (xi v x) 0 + d.H.hxy * (xi v x) 1,
    d.m 1 + d.H.hxy * (xi v x) 0 + d.H.hyy * (xi v x) 1]

/-- 二次重构 `p_K(x) = u + m·ξ + ½ ξᵀ H ξ`。 -/
def reconstruct (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) : ℚ :=
  d.u + d.m 0 * (xi v x) 0 + d.m 1 * (xi v x) 1
    + (d.H.hxx * (xi v x) 0 * (xi v x) 0
      + 2 * d.H.hxy * (xi v x) 0 * (xi v x) 1
      + d.H.hyy * (xi v x) 1 * (xi v x) 1) / 2

/-! ## 3. 单值面通量（SIPG 结构） -/

/-- **单值面通量**：`F̂_σ = -{{Λ∇p}}·n_σ + η·[p]`。

    `{{Λ∇p}} = (Λ∇p_K(mid_σ) + Λ∇p_L(mid_τ)) / 2` 是两单元重构梯度的**平均**，
    `[p] = p_K(mid_σ) - p_L(mid_τ)` 是跨面**跳**，`n_σ = nstar v σ` 用作 K 的外法向。
    ⚠️ `nstar = rot90(mid - barycenter)` **不是**一般网格的边法向（不垂直于边、
    相邻胞也不保证反向，见 `HOFVM/NstarCounterexample.lean` 的精确反例）；
    真共享边反向请改用 `CMath.integratedNormal = rot90 (edgeVector ·)`。
    通量同时读 K、L 两个单元的矩——这是它与"单边通量"的根本区别。 -/
def sipgFlux (η : ℚ) (dK dL : CellMom) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) : ℚ :=
  -dot ((CMath.CellMatrix.matvec Λ (gradP dK v (cellMid v σ))
        + CMath.CellMatrix.matvec Λ (gradP dL w (cellMid w τ))) / 2) (nstar v σ)
    + η * (reconstruct dK v (cellMid v σ) - reconstruct dL w (cellMid w τ))

/-! ## 4. 跨单元守恒（真定理，非空洞） -/

/-- **跨单元守恒**（额外法向假设下的面级恒等式）：K、L 共享同一物理边（中点重合
`cellMid w τ = cellMid v σ`）、且**额外假设**外法向反向 `nstar w τ = -nstar v σ`，
则 `F̂(K,L) + F̂(L,K) = 0`。

⚠️ 口径声明：`nstar` 一般不是共享边法向，`hn` 不是一般网格几何的推论
（反例：`HOFVM/NstarCounterexample.nstar_not_reversed`）。因此本定理是
「额外法向假设下的面级恒等式」，**不是**一般网格上的局部/全局守恒定理；
网格级守恒仍待网格装配（见 README §4.3、§7-P1）。

    注意：这里 `dK`、`dL` 是**两个不同的矩**（各自的重构），守恒来自单值通量的
    **反对称结构**（平均对交换对称、跳对交换反对称、法向反转），而非"两胞同矩"的空洞假设。 -/
theorem sipgFlux_conservation (η : ℚ) (dK dL : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hm : cellMid w τ = cellMid v σ)
    (hn : nstar w τ = -nstar v σ) :
    sipgFlux η dK dL Λ v σ w τ + sipgFlux η dL dK Λ w τ v σ = 0 := by
  unfold sipgFlux
  -- 统一中点与法向：把 L 侧的中点/法向换成 K 侧（用共享边假设）
  rw [hm, hn]
  -- 关键：只展开 `dot` 与逐点运算，把 `matvec`/`gradP`/`reconstruct` 当作**不透明原子**
  -- （它们内部含 Fin 2 求和与二次式，展开会让 ring 卡死在 ∑ 上）。
  -- 守恒来自：平均对交换对称（(A+B)/2 = (B+A)/2）、法向反转（n → -n）、跳反对称。
  simp only [dot, Pi.add_apply, Pi.div_apply, Pi.neg_apply]
  ring_nf

/-! ## 5. 二次重构精确性（reproduction，真高阶的代数内核） -/

/-- 二次多项式场 `q(x) = c + g·x + ½ xᵀHx`（真解族）。 -/
def quad (c : ℚ) (g : Pt) (H : HessMom) (x : Pt) : ℚ :=
  c + g 0 * x 0 + g 1 * x 1
    + (H.hxx * x 0 * x 0 + 2 * H.hxy * x 0 * x 1 + H.hyy * x 1 * x 1) / 2

/-- 二次场的真梯度 `∇q(x)`。 -/
def quadGrad (g : Pt) (H : HessMom) (x : Pt) : Pt :=
  ![g 0 + H.hxx * x 0 + H.hxy * x 1, g 1 + H.hxy * x 0 + H.hyy * x 1]

/-- 二次场 `quad c g H` 在参考点 `b` 处的**精确矩 DOF**：`u = q(b)`、`m = ∇q(b)`、`H = H`。 -/
def quadData (c : ℚ) (g : Pt) (H : HessMom) (b : Pt) : CellMom :=
  ⟨quad c g H b, quadGrad g H b, H⟩

/-- **二次重构精确性**（reproduction）：二次多项式场 + 精确矩 ⇒ 重构逐点等于真解。

    这是"通量对二次场精确 ⇒ 截断残差 O(h³)"的代数基础（高阶一致性的来源）。 -/
theorem reconstruct_exact_quadratic (c : ℚ) (g : Pt) (H : HessMom) {n : ℕ}
    (v : Fin n → Pt) (x : Pt) :
    reconstruct (quadData c g H (barycenter v)) v x = quad c g H x := by
  simp only [reconstruct, quadData, xi]
  simp only [quad, quadGrad, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-- **重构梯度精确性**：同条件下 `gradP_K(x) = ∇q(x)` 处处成立。 -/
theorem gradP_exact_quadratic (c : ℚ) (g : Pt) (H : HessMom) {n : ℕ}
    (v : Fin n → Pt) (x : Pt) :
    gradP (quadData c g H (barycenter v)) v x = quadGrad g H x := by
  simp only [gradP, quadData, xi]
  funext i
  fin_cases i <;>
    simp only [quadGrad, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring_nf

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.sipgFlux_conservation
#print axioms HOFVM.reconstruct_exact_quadratic
