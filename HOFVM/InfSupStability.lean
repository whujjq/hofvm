/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.StabilityPerturbation

/-!
# 离散 inf-sup 稳定性与负范数一致性（L1.5）

当 `‖S⁻¹E‖` 过大、Neumann 小扰动不适用时，直接在真实误差方程上使用
离散 inf-sup。模型为每个误差向量提供一个非退化测试函数 witness：
`‖e‖ ≤ Cstab * (vᵀAe)/‖v‖`。这正对应数值中的离散对偶/负范数诊断，
不要求 `A` 对称、正规或 Neumann 小扰动。
-/

namespace HOFVM

open CMath Matrix

/-- 离散 inf-sup 模型：对任意 `u`，存在非退化测试函数给出下界。 -/
structure InfSupModel {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) (Cstab : ℝ) : Prop where
  nonnegative : 0 ≤ Cstab
  dual_witness : ∀ u : EuclideanSpace ℝ (Fin C), ∃ v : EuclideanSpace ℝ (Fin C),
    (u ≠ 0 → 0 < ‖v‖) ∧ ‖u‖ ≤ Cstab * (dotProduct v (A *ᵥ u)) / ‖v‖

/-- 负范数一致性：残差与任意测试函数的配对均被 `Ccons*h²*‖v‖` 控制。 -/
def DualConsistencyBound {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : EuclideanSpace ℝ (Fin C)) (Ccons h : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin C),
    dotProduct v (truncationResidual A uExact rhs) ≤ Ccons * h ^ 2 * ‖v‖

/-- **离散 inf-sup + 负范数一致性 ⇒ 二阶误差界**，不使用对称性或 Neumann 条件。 -/
theorem error_bound_of_inf_sup {C : ℕ}
    (A : Matrix (Fin C) (Fin C) ℝ) (Cstab : ℝ)
    (model : InfSupModel A Cstab)
    (uExact u_h rhs : EuclideanSpace ℝ (Fin C)) (hh : A *ᵥ u_h = rhs)
    (Ccons h : ℝ) (hC : 0 ≤ Ccons) (hh0 : 0 ≤ h)
    (hcons : DualConsistencyBound A uExact rhs Ccons h) :
    ‖uExact - u_h‖ ≤ Cstab * (Ccons * h ^ 2) := by
  obtain ⟨v, hvpos, hbound⟩ := model.dual_witness (uExact - u_h)
  have he := recovered_error_equation A uExact u_h rhs hh
  have hpair : dotProduct v (A *ᵥ (uExact - u_h)) =
      dotProduct v (truncationResidual A uExact rhs) := by rw [he]
  by_cases hu : uExact - u_h = 0
  · simp only [hu, norm_zero]
    exact mul_nonneg model.nonnegative (mul_nonneg hC (sq_nonneg h))
  · have hvpos' := hvpos hu
    calc
      ‖uExact - u_h‖ ≤ Cstab * dotProduct v (A *ᵥ (uExact - u_h)) / ‖v‖ := hbound
      _ = Cstab * dotProduct v (truncationResidual A uExact rhs) / ‖v‖ := by rw [hpair]
      _ ≤ Cstab * (Ccons * h ^ 2 * ‖v‖) / ‖v‖ := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hvpos')
        exact mul_le_mul_of_nonneg_left (hcons v) model.nonnegative
      _ = Cstab * (Ccons * h ^ 2) := by
        field_simp [ne_of_gt hvpos']

end HOFVM

#print axioms HOFVM.error_bound_of_inf_sup
