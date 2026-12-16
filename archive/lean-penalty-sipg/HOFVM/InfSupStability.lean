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
open scoped InnerProductSpace Matrix.Norms.Operator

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

/-- 欧氏范数下 `uᵀu = ‖u‖²`。 -/
theorem dotProduct_self_norm_sq {C : ℕ} (u : EuclideanSpace ℝ (Fin C)) :
    dotProduct u u = ‖u‖ ^ 2 := by
  change ⟪u, u⟫_ℝ = ‖u‖ ^ 2
  exact real_inner_self_eq_norm_sq u

/-- 逆转置 witness 的双线性恒等式。 -/
theorem inverse_transpose_mulVec_dot {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (hA : IsUnit A.det) (u : EuclideanSpace ℝ (Fin C)) :
    (A⁻¹ᵀ *ᵥ u) ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u := by
  rw [← dotProduct_transpose_mulVec A u (A⁻¹ᵀ *ᵥ u)]
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul A hA, Matrix.transpose_one, Matrix.one_mulVec]

/-- 将矩阵转为连续线性映射；有限维保证有界性。 -/
noncomputable def toEuclideanCLM {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) :
    EuclideanSpace ℝ (Fin C) →L[ℝ] EuclideanSpace ℝ (Fin C) :=
  A.toEuclideanLin.mkContinuousOfExistsBound (by
    have hc : Continuous A.toEuclideanLin := A.toEuclideanLin.continuous_of_finiteDimensional
    obtain ⟨K, hK, hbound⟩ := SemilinearMapClass.bound_of_continuous A.toEuclideanLin hc
    exact ⟨K, hbound⟩)

@[simp] theorem toEuclideanCLM_apply {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (u : EuclideanSpace ℝ (Fin C)) : toEuclideanCLM A u = A *ᵥ u := by
  simp [toEuclideanCLM, LinearMap.mkContinuousOfExistsBound_apply, Matrix.toLpLin_apply]

/-- 可逆矩阵直接给出 inf-sup 模型：取连续逆转置 witness，常数为其算子范数。 -/
theorem infSupModel_of_inverse_bound {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (hA : IsUnit A.det) : InfSupModel A ‖toEuclideanCLM (A⁻¹ᵀ)‖ := by
  refine ⟨norm_nonneg _, ?_⟩
  intro u
  have hpair : dotProduct (toEuclideanCLM (A⁻¹ᵀ) u) (A *ᵥ u) = u ⬝ᵥ u := by
    rw [toEuclideanCLM_apply, inverse_transpose_mulVec_dot A hA]
  refine ⟨toEuclideanCLM (A⁻¹ᵀ) u, ?_, ?_⟩
  · intro hu
    have hpos : 0 < dotProduct (toEuclideanCLM (A⁻¹ᵀ) u) (A *ᵥ u) := by
      rw [hpair, dotProduct_self_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hv : toEuclideanCLM (A⁻¹ᵀ) u ≠ 0 := by
      intro hv
      simp [hv] at hpos
    exact norm_pos_iff.mpr hv
  · by_cases hu : u = 0
    · simp [hu]
    · have hvpos : 0 < ‖toEuclideanCLM (A⁻¹ᵀ) u‖ := by
        have hpos : 0 < dotProduct (toEuclideanCLM (A⁻¹ᵀ) u) (A *ᵥ u) := by
          rw [hpair, dotProduct_self_norm_sq]
          exact sq_pos_of_pos (norm_pos_iff.mpr hu)
        have hv : toEuclideanCLM (A⁻¹ᵀ) u ≠ 0 := by
          intro hv
          simp [hv] at hpos
        exact norm_pos_iff.mpr hv
      apply (le_div_iff₀ hvpos).2
      rw [hpair, dotProduct_self_norm_sq]
      calc
        ‖u‖ * ‖toEuclideanCLM (A⁻¹ᵀ) u‖
            ≤ ‖u‖ * (‖toEuclideanCLM (A⁻¹ᵀ)‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((toEuclideanCLM (A⁻¹ᵀ)).le_opNorm u) (norm_nonneg _)
        _ = ‖toEuclideanCLM (A⁻¹ᵀ)‖ * ‖u‖ ^ 2 := by ring

/-- 可逆算子的直接 inf-sup 误差界：常数由连续逆转置的算子范数给出。 -/
theorem error_bound_of_inf_sup_inverse {C : ℕ}
    (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : EuclideanSpace ℝ (Fin C)) (hh : A *ᵥ u_h = rhs)
    (hA : IsUnit A.det) (Ccons h : ℝ) (hC : 0 ≤ Ccons) (hh0 : 0 ≤ h)
    (hcons : DualConsistencyBound A uExact rhs Ccons h) :
    ‖uExact - u_h‖ ≤ ‖toEuclideanCLM (A⁻¹ᵀ)‖ * (Ccons * h ^ 2) := by
  exact error_bound_of_inf_sup A _ (infSupModel_of_inverse_bound A hA)
    uExact u_h rhs hh Ccons h hC hh0 hcons

end HOFVM

#print axioms HOFVM.error_bound_of_inf_sup
#print axioms HOFVM.infSupModel_of_inverse_bound
#print axioms HOFVM.error_bound_of_inf_sup_inverse
