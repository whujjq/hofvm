/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.RecoveredErrorEquation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# 主部 + 恢复扰动的稳定性路线（L1.5 / Gemini §8.2）

不假设恢复消元算子对称或正规。若主部 `S` 可逆且恢复扰动满足
`‖S⁻¹E‖ < 1`，Neumann 级数保证 `S+E` 可逆。随后可直接接入实际误差方程与
误差逆残差表示。

本文件还给出误差界的精确接口：只要得到真实逆作用的有界性证书，就立即得到
实际截断残差控制的误差界。证书本身仍需从具体格式和分析中卸载，不能当作结论。
-/

namespace HOFVM

open CMath Matrix

open scoped Matrix.Norms.Operator

/-- **Neumann 小扰动可逆性**：主部可逆且 `‖S⁻¹E‖<1`，则 `S+E` 可逆。 -/
theorem isUnit_det_add_of_norm_lt_one {C : ℕ}
    (S E : Matrix (Fin C) (Fin C) ℝ)
    (hS : IsUnit S.det) (hρ : ‖S⁻¹ * E‖ < 1) :
    IsUnit (S + E).det := by
  have hSunit : IsUnit S := (Matrix.isUnit_iff_isUnit_det _).2 hS
  have hOne : IsUnit (1 + S⁻¹ * E) := by
    have hneg : ‖-(S⁻¹ * E)‖ < 1 := by rwa [norm_neg]
    have hu := isUnit_one_sub_of_norm_lt_one hneg
    simpa [sub_eq_add_neg] using hu
  have hprod : IsUnit (S * (1 + S⁻¹ * E)) := hSunit.mul hOne
  have hEq : S + E = S * (1 + S⁻¹ * E) := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv_cancel_left S E hS, Matrix.mul_one]
  rw [hEq]
  exact (Matrix.isUnit_iff_isUnit_det _).1 hprod

/-- 真实逆作用的有界性证书直接给出实际残差控制的误差界。 -/
theorem error_norm_le_of_inverse_bound {C : ℕ}
    (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hh : A *ᵥ u_h = rhs)
    (hA : IsUnit A.det) (Cstab : ℝ)
    (hbound : ∀ r : Fin C → ℝ, ‖A⁻¹ *ᵥ r‖ ≤ Cstab * ‖r‖) :
    ‖uExact - u_h‖ ≤ Cstab * ‖truncationResidual A uExact rhs‖ := by
  rw [error_eq_inv_residual A uExact u_h rhs hh hA]
  exact hbound _

/-- **主部 + 恢复扰动路线**：小扰动先保证可逆，再由逆作用证书得到误差界。
    这把 `IsUnit A.det` 与误差估计同时接入，而不是把标准 SIPG 强制性硬套到非正规算子上。 -/
theorem error_bound_of_symmetric_perturbation {C : ℕ}
    (S E : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hh : (S + E) *ᵥ u_h = rhs)
    (hS : IsUnit S.det) (hρ : ‖S⁻¹ * E‖ < 1) (Cstab : ℝ)
    (hbound : ∀ r : Fin C → ℝ, ‖(S + E)⁻¹ *ᵥ r‖ ≤ Cstab * ‖r‖) :
    IsUnit (S + E).det ∧
      ‖uExact - u_h‖ ≤ Cstab * ‖truncationResidual (S + E) uExact rhs‖ := by
  have hA := isUnit_det_add_of_norm_lt_one S E hS hρ
  exact ⟨hA, error_norm_le_of_inverse_bound (S + E) uExact u_h rhs hh hA Cstab hbound⟩

/-- 主部扰动逆的乘积公式。 -/
theorem nonsing_inv_add {C : ℕ}
    (S E : Matrix (Fin C) (Fin C) ℝ)
    (hS : IsUnit S.det) (hρ : ‖S⁻¹ * E‖ < 1) :
    (S + E)⁻¹ = (1 + S⁻¹ * E)⁻¹ * S⁻¹ := by
  have hSunit : IsUnit S := (Matrix.isUnit_iff_isUnit_det _).2 hS
  have hOne : IsUnit (1 + S⁻¹ * E) := by
    have hneg : ‖-(S⁻¹ * E)‖ < 1 := by rwa [norm_neg]
    have hu := isUnit_one_sub_of_norm_lt_one hneg
    simpa [sub_eq_add_neg] using hu
  have hEq : S + E = S * (1 + S⁻¹ * E) := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv_cancel_left S E hS, Matrix.mul_one]
  rw [hEq, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_mul (Or.inl hSunit)]
  simp only [Matrix.nonsing_inv_eq_ringInverse]

/-- Neumann 级数给出 `1 + S⁻¹E` 的逆。 -/
theorem inverse_one_plus_eq_tsum {C : ℕ}
    (S E : Matrix (Fin C) (Fin C) ℝ) (hρ : ‖S⁻¹ * E‖ < 1) :
    (1 + S⁻¹ * E)⁻¹ = ∑' n : ℕ, (-(S⁻¹ * E)) ^ n := by
  have hneg : ‖-(S⁻¹ * E)‖ < 1 := by rwa [norm_neg]
  have h := (geom_series_eq_inverse (-(S⁻¹ * E)) hneg).symm
  rw [Matrix.nonsing_inv_eq_ringInverse]
  convert h using 1
  · congr 1
    abel
  · rfl

/-- **Neumann 逆范数界**：`‖(S+E)⁻¹r‖ ≤ (1-‖S⁻¹E‖)⁻¹ ‖S⁻¹‖ ‖r‖`。 -/
theorem inverse_mulVec_norm_bound {C : ℕ} [Nonempty (Fin C)]
    (S E : Matrix (Fin C) (Fin C) ℝ)
    (hS : IsUnit S.det) (hρ : ‖S⁻¹ * E‖ < 1) (r : Fin C → ℝ) :
    ‖(S + E)⁻¹ *ᵥ r‖ ≤ (1 - ‖S⁻¹ * E‖)⁻¹ * ‖S⁻¹‖ * ‖r‖ := by
  have hneg : ‖-(S⁻¹ * E)‖ < 1 := by rwa [norm_neg]
  have hnorm : ‖(1 + S⁻¹ * E)⁻¹‖ ≤ (1 - ‖S⁻¹ * E‖)⁻¹ := by
    rw [inverse_one_plus_eq_tsum S E hρ]
    have hb := tsum_geometric_le_of_norm_lt_one (-(S⁻¹ * E)) hneg
    convert hb using 1
    · rfl
    · simp [norm_neg, norm_one]
  rw [nonsing_inv_add S E hS hρ, ← Matrix.mulVec_mulVec]
  calc
    ‖(1 + S⁻¹ * E)⁻¹ *ᵥ (S⁻¹ *ᵥ r)‖
        ≤ ‖(1 + S⁻¹ * E)⁻¹‖ * ‖S⁻¹ *ᵥ r‖ := linfty_opNorm_mulVec _ _
    _ ≤ (1 - ‖S⁻¹ * E‖)⁻¹ * ‖S⁻¹ *ᵥ r‖ := by gcongr
    _ ≤ (1 - ‖S⁻¹ * E‖)⁻¹ * (‖S⁻¹‖ * ‖r‖) := by
      gcongr
      exact linfty_opNorm_mulVec _ _
    _ = (1 - ‖S⁻¹ * E‖)⁻¹ * ‖S⁻¹‖ * ‖r‖ := by ring

/-- **Neumann 稳定性闭包**：可逆性与逆范数界同时成立，无需再另给 `hbound`。 -/
theorem error_bound_of_neumann {C : ℕ} [Nonempty (Fin C)]
    (S E : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hh : (S + E) *ᵥ u_h = rhs)
    (hS : IsUnit S.det) (hρ : ‖S⁻¹ * E‖ < 1) :
    IsUnit (S + E).det ∧
      ‖uExact - u_h‖ ≤
        ((1 - ‖S⁻¹ * E‖)⁻¹ * ‖S⁻¹‖) * ‖truncationResidual (S + E) uExact rhs‖ := by
  have hA := isUnit_det_add_of_norm_lt_one S E hS hρ
  refine ⟨hA, ?_⟩
  rw [error_eq_inv_residual (S + E) uExact u_h rhs hh hA]
  exact inverse_mulVec_norm_bound S E hS hρ _

/-- 实际算子的 Neumann 稳定性模型：`A = S + E`，主部可逆且恢复扰动小。 -/
structure NeumannModel {C : ℕ}
    (A S E : Matrix (Fin C) (Fin C) ℝ) : Prop where
  decomp : A = S + E
  main_invertible : IsUnit S.det
  small_perturbation : ‖S⁻¹ * E‖ < 1

/-- 一致性界单独输入：实际截断残差被 `Ccons * h²` 控制。 -/
def ConsistencyBound {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (Ccons h : ℝ) : Prop :=
  ‖truncationResidual A uExact rhs‖ ≤ Ccons * h ^ 2

/-- 实际算子的对称主部。 -/
noncomputable def symmetricMain {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  (2 : ℝ)⁻¹ • (A + Aᵀ)

/-- 实际算子的恢复扰动（斜对称部）。 -/
noncomputable def recoveryPerturbation {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  (2 : ℝ)⁻¹ • (A - Aᵀ)

/-- 对称主部 + 恢复扰动严格等于原算子。 -/
theorem symmetricMain_add_recoveryPerturbation {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) :
    symmetricMain A + recoveryPerturbation A = A := by
  ext i j
  simp [symmetricMain, recoveryPerturbation]
  ring

/-- 实际 `F ∘ C` 算子的稳定性 + 一致性 ⇒ 明确的二阶误差界。 -/
theorem error_bound_of_neumann_model {C : ℕ} [Nonempty (Fin C)]
    (A S E : Matrix (Fin C) (Fin C) ℝ)
    (model : NeumannModel A S E)
    (uExact u_h rhs : Fin C → ℝ) (hh : A *ᵥ u_h = rhs)
    (Ccons h : ℝ) (hcons : ConsistencyBound A uExact rhs Ccons h) :
    IsUnit A.det ∧
      ‖uExact - u_h‖ ≤
        ((1 - ‖S⁻¹ * E‖)⁻¹ * ‖S⁻¹‖) * (Ccons * h ^ 2) := by
  rw [model.decomp] at hh hcons ⊢
  have hA := isUnit_det_add_of_norm_lt_one S E model.main_invertible model.small_perturbation
  refine ⟨hA, ?_⟩
  have herr := error_bound_of_neumann S E uExact u_h rhs hh model.main_invertible model.small_perturbation
  have hnonneg : 0 ≤ (1 - ‖S⁻¹ * E‖)⁻¹ * ‖S⁻¹‖ := by
    have hpos : 0 < 1 - ‖S⁻¹ * E‖ := sub_pos.mpr model.small_perturbation
    positivity
  exact herr.2.trans (mul_le_mul_of_nonneg_left hcons hnonneg)

end HOFVM

#print axioms HOFVM.isUnit_det_add_of_norm_lt_one
#print axioms HOFVM.error_norm_le_of_inverse_bound
#print axioms HOFVM.error_bound_of_symmetric_perturbation
#print axioms HOFVM.inverse_mulVec_norm_bound
#print axioms HOFVM.error_bound_of_neumann
#print axioms HOFVM.error_bound_of_neumann_model
#print axioms HOFVM.symmetricMain_add_recoveryPerturbation
