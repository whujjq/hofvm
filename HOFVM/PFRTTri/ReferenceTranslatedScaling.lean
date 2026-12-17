/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceUniformScaling

/-!
# Translated uniform scaling

The uniform-scaling RT1 estimate persists when the shrinking affine cell is
translated by a fixed vector.  This gives a finite-patch local convergence
statement for a fixed finite family of shrinking cells around different
centers.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def translatedReferenceField
    (v : Fin 2 → ℝ) (h : ℝ) (u : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x => h * u (v + h • x)

lemma contDiff_translatedReferenceField {n : ℕ} {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiff ℝ n u) (v : Fin 2 → ℝ) (h : ℝ) :
    ContDiff ℝ n (translatedReferenceField v h u) := by
  unfold translatedReferenceField
  have hlin : ContDiff ℝ n (fun z : Fin 2 → ℝ => v + h • z) := by fun_prop
  exact contDiff_const.mul (hu.comp hlin)

lemma iteratedFDeriv_translatedReferenceField
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    (v : Fin 2 → ℝ) (h : ℝ) (x : Fin 2 → ℝ) :
    iteratedFDeriv ℝ n (translatedReferenceField v h u) x =
      (h * h ^ n) • iteratedFDeriv ℝ n u (v + h • x) := by
  unfold translatedReferenceField
  let g : (Fin 2 → ℝ) → ℝ := fun w => u (v + w)
  have hg : ContDiff ℝ n g := by
    unfold g
    exact hu.comp (by fun_prop : ContDiff ℝ n (fun w : Fin 2 → ℝ => v + w))
  have h1 : iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => g (h • z)) x =
      h ^ n • iteratedFDeriv ℝ n g (h • x) := by
    have hcomp := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (f := g) (a := h) (i := n) hg
    simpa using congrFun hcomp x
  have h1' : iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => u (v + h • z)) x =
      h ^ n • iteratedFDeriv ℝ n u (v + h • x) := by
    have htrans : iteratedFDeriv ℝ n g (h • x) =
        iteratedFDeriv ℝ n u (v + h • x) := by
      simpa [g] using
        (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := u) (n := n)
          (a := v) (x := h • x))
    simpa [g] using h1.trans (by rw [htrans])
  have hcomp2 : ContDiffAt ℝ n (fun z : Fin 2 → ℝ => u (v + h • z)) x := by
    have hlin : ContDiff ℝ n (fun z : Fin 2 → ℝ => v + h • z) := by fun_prop
    simpa [Function.comp_def] using (hu.contDiffAt.comp x hlin.contDiffAt)
  have h2 : iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => h • u (v + h • z)) x =
      h • iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => u (v + h • z)) x :=
    iteratedFDeriv_const_smul_apply' (f := fun z : Fin 2 → ℝ => u (v + h • z))
      (x := x) (a := h) (i := n) hcomp2
  rw [h1'] at h2
  simpa [smul_eq_mul, mul_smul, mul_assoc, mul_comm, mul_left_comm] using h2

lemma norm_iteratedFDeriv_translatedReferenceField_le
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M h : ℝ} (hM : ∀ y, ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (hh : 0 ≤ h) (v : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ n (translatedReferenceField v h u) x‖
      ≤ h ^ (n + 1) * M := by
  rw [iteratedFDeriv_translatedReferenceField u n hu v h x]
  rw [norm_smul, Real.norm_eq_abs]
  have habs : |h * h ^ n| = h ^ (n + 1) := by
    rw [abs_of_nonneg (mul_nonneg hh (pow_nonneg hh n))]
    rw [pow_succ']
  rw [habs]
  exact mul_le_mul_of_nonneg_left (hM (v + h • x)) (pow_nonneg hh _)

theorem translatedUniformScaling_RT1_taylor_L2_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 h : ℝ} (hh : 0 < h)
    (hM0 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u0 x‖ ≤ M0)
    (hM1 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u1 x‖ ≤ M1)
    (v : Fin 2 → ℝ) :
    (∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v ''
        referenceTriangleSetFin,
      ∑ j : Fin 2,
        (piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
            (translatedReferenceField v h u0) (translatedReferenceField v h u1) y j -
          MvPolynomial.eval (fun i : Fin 2 => y i)
            (piolaFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
              (by
                have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
                  simp
                rw [hdet]
                exact pow_ne_zero 2 (ne_of_gt hh))
              (rt1FieldComponent
                (referenceP1TaylorCoeffR
                  (translatedReferenceField v h u0)
                  (translatedReferenceField v h u1))) j)) ^ 2
        ∂volume)
      ≤ (h ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2) := by
  have hdet_eq : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by simp
  have h2pos : 0 < h ^ 2 := sq_pos_of_ne_zero (ne_of_gt hh)
  have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [hdet_eq]
    exact h2pos.ne'
  have hnorm : matrixNormSq2 (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) /
      |(h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det| = 2 := by
    have habs : |(h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det| = h ^ 2 := by
      rw [hdet_eq, abs_of_pos h2pos]
    rw [habs]
    simp [matrixNormSq2]
    field_simp [h2pos.ne']
    norm_num
  have hM0' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (translatedReferenceField v h u0) x‖ ≤ h ^ 3 * M0 := by
    intro x hx
    exact norm_iteratedFDeriv_translatedReferenceField_le u0 2 hu0 hM0
      (le_of_lt hh) v x
  have hM1' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (translatedReferenceField v h u1) x‖ ≤ h ^ 3 * M1 := by
    intro x hx
    exact norm_iteratedFDeriv_translatedReferenceField_le u1 2 hu1 hM1
      (le_of_lt hh) v x
  have hU0 : ContDiff ℝ 2 (translatedReferenceField v h u0) :=
    contDiff_translatedReferenceField hu0 v h
  have hU1 : ContDiff ℝ 2 (translatedReferenceField v h u1) :=
    contDiff_translatedReferenceField hu1 v h
  have h := affineImage_RT1_taylor_L2_le_simplified
    (translatedReferenceField v h u0) (translatedReferenceField v h u1)
    (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v hdet hU0 hU1
    (by norm_num : (0 : ℝ) ≤ 1) hM0' hM1' referenceTriangleSetFin_norm_le_one
  refine le_trans h ?_
  rw [hnorm]
  apply le_of_eq
  ring

noncomputable def translatedUniformScalingRT1Error
    (v : Fin 2 → ℝ) (u0 u1 : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) : ℝ :=
  ∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v ''
      referenceTriangleSetFin,
    ∑ j : Fin 2,
      (piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
          (translatedReferenceField v h u0) (translatedReferenceField v h u1) y j -
        MvPolynomial.eval (fun i : Fin 2 => y i)
          (piolaFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
            (by
              have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
                simp
              rw [hdet]
              exact pow_ne_zero 2 (ne_of_gt hh))
            (rt1FieldComponent
              (referenceP1TaylorCoeffR
                (translatedReferenceField v h u0)
                (translatedReferenceField v h u1))) j)) ^ 2
    ∂volume

theorem finite_patch_translatedUniformScaling_RT1_error_tendsto_zero
    {Cell : Type*} [Fintype Cell]
    (v : Cell → Fin 2 → ℝ)
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u0 x‖ ≤ M0)
    (hM1 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u1 x‖ ≤ M1)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ => ∑ c : Cell,
        translatedUniformScalingRT1Error (v c) u0 u1 (hs n) (hh n))
      Filter.atTop (nhds 0) := by
  have hlocal : ∀ n c,
      translatedUniformScalingRT1Error (v c) u0 u1 (hs n) (hh n)
        ≤ (hs n ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2) := by
    intro n c
    simpa [translatedUniformScalingRT1Error] using
      translatedUniformScaling_RT1_taylor_L2_le u0 u1 hu0 hu1
        (hh n) hM0 hM1 (v c)
  have hbound : ∀ n : ℕ,
      (∑ c : Cell, translatedUniformScalingRT1Error (v c) u0 u1 (hs n) (hh n))
        ≤ (Fintype.card Cell : ℝ) *
            ((hs n ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2)) := by
    intro n
    calc
      (∑ c : Cell, translatedUniformScalingRT1Error (v c) u0 u1 (hs n) (hh n))
          ≤ ∑ _c : Cell, (hs n ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2) := by
            apply Finset.sum_le_sum
            intro c hc
            exact hlocal n c
      _ = (Fintype.card Cell : ℝ) *
            ((hs n ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hpow : Filter.Tendsto (fun n : ℕ => (hs n) ^ 6) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hlim.pow 6
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => (Fintype.card Cell : ℝ) *
        ((hs n ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2)))
      Filter.atTop (nhds 0) := by
    have hconst := hpow.mul_const
      ((Fintype.card Cell : ℝ) * ((M0 ^ 2 + M1 ^ 2) / 4))
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hconst
  apply squeeze_zero
  · intro n
    apply Finset.sum_nonneg
    intro c hc
    dsimp [translatedUniformScalingRT1Error]
    apply setIntegral_nonneg_of_ae
    filter_upwards with y
    apply Finset.sum_nonneg
    intro j hj
    positivity
  · intro n
    exact hbound n
  · exact hbound_tendsto

theorem translatedUniformScaling_RT2_taylor_L2_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M0 M1 h : ℝ} (hh : 0 < h)
    (hM0 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u0 x‖ ≤ M0)
    (hM1 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u1 x‖ ≤ M1)
    (v : Fin 2 → ℝ) :
    (∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v ''
        referenceTriangleSetFin,
      ∑ j : Fin 2,
        (piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
            (translatedReferenceField v h u0) (translatedReferenceField v h u1) y j -
          MvPolynomial.eval (fun i : Fin 2 => y i)
            (piolaFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
              (by
                have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
                  simp
                rw [hdet]
                exact pow_ne_zero 2 (ne_of_gt hh))
              (rt2FieldComponent
                (referenceP2TaylorCoeffR
                  (translatedReferenceField v h u0)
                  (translatedReferenceField v h u1))) j)) ^ 2
        ∂volume)
      ≤ (h ^ 8 / (36 : ℝ)) * (M0 ^ 2 + M1 ^ 2) := by
  have hdet_eq : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by simp
  have h2pos : 0 < h ^ 2 := sq_pos_of_ne_zero (ne_of_gt hh)
  have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [hdet_eq]
    exact h2pos.ne'
  have hnorm : matrixNormSq2 (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) /
      |(h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det| = 2 := by
    have habs : |(h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det| = h ^ 2 := by
      rw [hdet_eq, abs_of_pos h2pos]
    rw [habs]
    simp [matrixNormSq2]
    field_simp [h2pos.ne']
    norm_num
  have hM0' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 (translatedReferenceField v h u0) x‖ ≤ h ^ 4 * M0 := by
    intro x hx
    exact norm_iteratedFDeriv_translatedReferenceField_le u0 3 hu0 hM0
      (le_of_lt hh) v x
  have hM1' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 (translatedReferenceField v h u1) x‖ ≤ h ^ 4 * M1 := by
    intro x hx
    exact norm_iteratedFDeriv_translatedReferenceField_le u1 3 hu1 hM1
      (le_of_lt hh) v x
  have hU0 : ContDiff ℝ 3 (translatedReferenceField v h u0) :=
    contDiff_translatedReferenceField hu0 v h
  have hU1 : ContDiff ℝ 3 (translatedReferenceField v h u1) :=
    contDiff_translatedReferenceField hu1 v h
  have h := affineImage_RT2_taylor_L2_le_simplified
    (translatedReferenceField v h u0) (translatedReferenceField v h u1)
    (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v hdet hU0 hU1
    (by norm_num : (0 : ℝ) ≤ 1) hM0' hM1' referenceTriangleSetFin_norm_le_one
  refine le_trans h ?_
  rw [hnorm]
  apply le_of_eq
  ring

noncomputable def translatedUniformScalingRT2Error
    (v : Fin 2 → ℝ) (u0 u1 : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) : ℝ :=
  ∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v ''
      referenceTriangleSetFin,
    ∑ j : Fin 2,
      (piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
          (translatedReferenceField v h u0) (translatedReferenceField v h u1) y j -
        MvPolynomial.eval (fun i : Fin 2 => y i)
          (piolaFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
            (by
              have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
                simp
              rw [hdet]
              exact pow_ne_zero 2 (ne_of_gt hh))
            (rt2FieldComponent
              (referenceP2TaylorCoeffR
                (translatedReferenceField v h u0)
                (translatedReferenceField v h u1))) j)) ^ 2
    ∂volume

theorem finite_patch_translatedUniformScaling_RT2_error_tendsto_zero
    {Cell : Type*} [Fintype Cell]
    (v : Cell → Fin 2 → ℝ)
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u0 x‖ ≤ M0)
    (hM1 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u1 x‖ ≤ M1)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ => ∑ c : Cell,
        translatedUniformScalingRT2Error (v c) u0 u1 (hs n) (hh n))
      Filter.atTop (nhds 0) := by
  have hlocal : ∀ n c,
      translatedUniformScalingRT2Error (v c) u0 u1 (hs n) (hh n)
        ≤ (hs n ^ 8 / (36 : ℝ)) * (M0 ^ 2 + M1 ^ 2) := by
    intro n c
    simpa [translatedUniformScalingRT2Error] using
      translatedUniformScaling_RT2_taylor_L2_le u0 u1 hu0 hu1
        (hh n) hM0 hM1 (v c)
  have hbound : ∀ n : ℕ,
      (∑ c : Cell, translatedUniformScalingRT2Error (v c) u0 u1 (hs n) (hh n))
        ≤ (Fintype.card Cell : ℝ) *
            ((hs n ^ 8 / (36 : ℝ)) * (M0 ^ 2 + M1 ^ 2)) := by
    intro n
    calc
      (∑ c : Cell, translatedUniformScalingRT2Error (v c) u0 u1 (hs n) (hh n))
          ≤ ∑ _c : Cell, (hs n ^ 8 / (36 : ℝ)) * (M0 ^ 2 + M1 ^ 2) := by
            apply Finset.sum_le_sum
            intro c hc
            exact hlocal n c
      _ = (Fintype.card Cell : ℝ) *
            ((hs n ^ 8 / (36 : ℝ)) * (M0 ^ 2 + M1 ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hpow : Filter.Tendsto (fun n : ℕ => (hs n) ^ 8) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hlim.pow 8
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => (Fintype.card Cell : ℝ) *
        ((hs n ^ 8 / (36 : ℝ)) * (M0 ^ 2 + M1 ^ 2)))
      Filter.atTop (nhds 0) := by
    have hconst := hpow.mul_const
      ((Fintype.card Cell : ℝ) * ((M0 ^ 2 + M1 ^ 2) / 36))
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hconst
  apply squeeze_zero
  · intro n
    apply Finset.sum_nonneg
    intro c hc
    dsimp [translatedUniformScalingRT2Error]
    apply setIntegral_nonneg_of_ae
    filter_upwards with y
    apply Finset.sum_nonneg
    intro j hj
    positivity
  · intro n
    exact hbound n
  · exact hbound_tendsto

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.translatedUniformScaling_RT1_taylor_L2_le
#print axioms HOFVM.PFRTTri.finite_patch_translatedUniformScaling_RT1_error_tendsto_zero
#print axioms HOFVM.PFRTTri.translatedUniformScaling_RT2_taylor_L2_le
#print axioms HOFVM.PFRTTri.finite_patch_translatedUniformScaling_RT2_error_tendsto_zero
