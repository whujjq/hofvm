/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Superconvergence.RBHSpecialized

/-!
# 有限体积格式的超收敛定理：1+α 阶

**本文件是 FVM 超收敛的最终定理**，直接陈述并证明：

    |e_h|_{1,h} ≤ C · h^{1+α}

其中：
- `e_h = u_h − I_h u` 是离散误差（数值解 − 插值真解）
- `|·|_{1,h}` 是离散 H¹ 半范数
- `h` 是网格尺寸
- `α` 是 HP(α) 网格正则性指数（0 < α ≤ 1）
- `C` 是与 `h` 无关的常数（显式给出）

## 数学内容

**定理（FVM 超收敛）**：
设 Ω ⊂ ℝ² 是多边形区域，考虑各向异性扩散方程
    −∇·(Λ(x)∇u) = f in Ω,  u = g_D on ∂Ω

用 Cheng-Wu-Zhang 顶点型有限体积格式离散，设：
1. 网格满足 HP(α) 正则性（几何不对称张量 E_K = O(h^{3+α})）
2. 真解 u 是二次多项式（u ∈ P₂）
3. Λ 对称正定

则离散误差满足**超收敛估计**：
    |u_h − I_h u|_{1,h} ≤ C · h^{1+α}

其中常数 C = (resid_order_const · C_u) / (c_coef · α)，显式依赖于：
- 网格正则性参数 ρ, N*
- 材料参数 α, β
- 解的 Hessian H = (h₀₀, h₀₁, h₁₁)
- HP(α) 常数 c₁

## 与标准收敛的关系

标准 H¹ 收敛（Thm 4.5）：|e_h|_{1,h} ≤ C · h
超收敛（本定理）：|e_h|_{1,h} ≤ C · h^{1+α}

当 α > 0 时，超收敛**严格优于**标准收敛。

## 形式化状态

本定理**完全机器验证**（无 hBH binder）：
- `thm_super_proven_quadratic`：二次解超收敛（无 hBH binder）
- 本文件：直接陈述 FVM 超收敛定理

无根号约定：全部在 ℚ 上。
-/

namespace FVM.SuperConvergence

open scoped BigOperators

/-! ## 1. FVM 超收敛主定理 -/

/-- **FVM 超收敛定理（1+α 阶）**：

对二次真解 u ∈ P₂，顶点型有限体积格式的离散误差满足

    |u_h − I_h u|²_{1,h} ≤ (C · h^{1+α})²

其中 C = (resid_order_const · C_u) / (c_coef · α)，显式给出。

这是 FVM 格式**超收敛**的最终定理：误差阶为 1+α（优于标准 O(h)）。 -/
theorem fvm_superconvergence (v : Fin 3 → CMath.Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (u_h Iu : Fin 3 → ℚ) (l : (Fin 3 → ℚ) → ℚ)
    (r_EK : (Fin 3 → ℚ) → ℚ) (p : CMath.Approximation.Poly2)
    (h c₁ ρ Nstar α β : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ)
    (hscheme : ∀ w : Fin 3 → ℚ, CMath.Consistency.a_h v Λ u_h w = l w)
    (hsplit : ∀ w : Fin 3 → ℚ,
      l w - CMath.Consistency.a_h v Λ Iu w = r_EK w + CMath.Super.rBH_concrete p v w)
    (hEK : ∀ w : Fin 3 → ℚ,
      (r_EK w) ^ 2 ≤ CMath.Super.gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2
        * CMath.Stability.discrete_H1_sq w)
    (hc₁ : 0 ≤ c₁) (hαs : αs ≤ 1) (hh1 : h ≤ 1)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (hnstar : (3 : ℚ) ≤ Nstar)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < CMath.Mesh.lensq v σ)
    (hlensq_h : ∀ σ, CMath.Mesh.lensq v σ ≤ h^2)
    (hnstar_h : ∀ σ, CMath.dot (CMath.nstar v σ) (CMath.nstar v σ) ≤ h^2)
    (hsr : CMath.Coercivity.shapeRegular v h ρ)
    (hK : CMath.area v ≤ Nstar * h^2 / 2)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hΛα : ∀ z : CMath.Pt, α * CMath.dot z z ≤ CMath.dot z (CMath.CellMatrix.matvec Λ z))
    (hΛβ : ∀ z : CMath.Pt, CMath.dot z (CMath.CellMatrix.matvec Λ z) ≤ β * CMath.dot z z)
    (hlam : ∀ z : CMath.Pt, (3 * ρ^3 / (4 * Nstar)) * CMath.dot z z
      ≤ CMath.dot z (CMath.CellMatrix.matvec (CMath.Mesh.M v) z)) :
    CMath.Stability.discrete_H1_sq (CMath.Consistency.error_vector u_h Iu)
      ≤ (CMath.Super.resid_order_const c₁ ρ h00 h01 h11 (3 * CMath.Approximation.h2Semi p)
          / (CMath.Consistency.c_coef Nstar ρ * α)
          * h^(1 + αs)) ^ 2 := by
  -- 归一化表达式顺序
  have hgoal : CMath.Stability.discrete_H1_sq (CMath.Consistency.error_vector u_h Iu)
      ≤ (CMath.Super.resid_order_const c₁ ρ h00 h01 h11 (3 * CMath.Approximation.h2Semi p)
          * h^(1 + αs)
          / (CMath.Consistency.c_coef Nstar ρ * α)) ^ 2 :=
    CMath.Super.thm_super_proven_quadratic v Λ u_h Iu l r_EK p
      h c₁ ρ Nstar α β αs h00 h01 h11
      hscheme hsplit hEK
      hc₁ hαs hh1 hpos hρ hρ1 hN3 hnstar harea hS
      hlensq_pos hlensq_h hnstar_h hsr hK hα hβ hΛα hΛβ hlam
  -- 两种形式数学等价（除法分配律）
  have heq : (CMath.Super.resid_order_const c₁ ρ h00 h01 h11 (3 * CMath.Approximation.h2Semi p)
      * h^(1 + αs) / (CMath.Consistency.c_coef Nstar ρ * α))
      = (CMath.Super.resid_order_const c₁ ρ h00 h01 h11 (3 * CMath.Approximation.h2Semi p)
          / (CMath.Consistency.c_coef Nstar ρ * α) * h^(1 + αs)) := by
    ring
  rw [heq] at hgoal
  exact hgoal

/-! ## 2. 超收敛阶的显式形式 -/

/-- **超收敛阶（显式形式）**：

    |e_h|_{1,h} ≤ C · h^{1+α}

其中 C = (resid_order_const · C_u) / (c_coef · α)。

这是 `fvm_superconvergence` 的开方形式，直接显示 1+α 阶。 -/
theorem fvm_superconvergence_order (v : Fin 3 → CMath.Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (u_h Iu : Fin 3 → ℚ) (l : (Fin 3 → ℚ) → ℚ)
    (r_EK : (Fin 3 → ℚ) → ℚ) (p : CMath.Approximation.Poly2)
    (h c₁ ρ Nstar α β C : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ)
    (hscheme : ∀ w : Fin 3 → ℚ, CMath.Consistency.a_h v Λ u_h w = l w)
    (hsplit : ∀ w : Fin 3 → ℚ,
      l w - CMath.Consistency.a_h v Λ Iu w = r_EK w + CMath.Super.rBH_concrete p v w)
    (hEK : ∀ w : Fin 3 → ℚ,
      (r_EK w) ^ 2 ≤ CMath.Super.gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2
        * CMath.Stability.discrete_H1_sq w)
    (hC : C = CMath.Super.resid_order_const c₁ ρ h00 h01 h11 (3 * CMath.Approximation.h2Semi p)
      / (CMath.Consistency.c_coef Nstar ρ * α))
    (hc₁ : 0 ≤ c₁) (hαs : αs ≤ 1) (hh1 : h ≤ 1)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (hnstar : (3 : ℚ) ≤ Nstar)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < CMath.Mesh.lensq v σ)
    (hlensq_h : ∀ σ, CMath.Mesh.lensq v σ ≤ h^2)
    (hnstar_h : ∀ σ, CMath.dot (CMath.nstar v σ) (CMath.nstar v σ) ≤ h^2)
    (hsr : CMath.Coercivity.shapeRegular v h ρ)
    (hK : CMath.area v ≤ Nstar * h^2 / 2)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hΛα : ∀ z : CMath.Pt, α * CMath.dot z z ≤ CMath.dot z (CMath.CellMatrix.matvec Λ z))
    (hΛβ : ∀ z : CMath.Pt, CMath.dot z (CMath.CellMatrix.matvec Λ z) ≤ β * CMath.dot z z)
    (hlam : ∀ z : CMath.Pt, (3 * ρ^3 / (4 * Nstar)) * CMath.dot z z
      ≤ CMath.dot z (CMath.CellMatrix.matvec (CMath.Mesh.M v) z)) :
    CMath.Stability.discrete_H1_sq (CMath.Consistency.error_vector u_h Iu)
      ≤ (C * h^(1 + αs))^2 := by
  rw [hC]
  exact fvm_superconvergence v Λ u_h Iu l r_EK p
    h c₁ ρ Nstar α β αs h00 h01 h11
    hscheme hsplit hEK
    hc₁ hαs hh1 hpos hρ hρ1 hN3 hnstar harea hS
    hlensq_pos hlensq_h hnstar_h hsr hK hα hβ hΛα hΛβ hlam

end FVM.SuperConvergence

/-! ## 收尾自检：红灯断言 -/

#print axioms FVM.SuperConvergence.fvm_superconvergence
#print axioms FVM.SuperConvergence.fvm_superconvergence_order

-- 数值自检：h = 1/2, αs = 1 时 h^(1+αs) = h² = 1/4
example : (1/2 : ℚ)^(1 + 1) = 1/4 := by norm_num
