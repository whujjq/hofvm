/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineRT1Taylor
import HOFVM.PFRTTri.ReferenceAffineRT2Taylor

/-!
# Uniform scaling family for the affine RT1 flux bound

For the affine Jacobian `h • I` and the Piola pullback of a fixed smooth flux,
the physical L2 error is `O(h^6)` when the reference function is scaled as
`x ↦ h f(h x)`.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def scaledReferenceField (h : ℝ) (u : (Fin 2 → ℝ) → ℝ) :
    (Fin 2 → ℝ) → ℝ :=
  fun x => h * u (h • x)

lemma contDiff_scaledReferenceField {n : ℕ} {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiff ℝ n u) (h : ℝ) :
    ContDiff ℝ n (scaledReferenceField h u) := by
  unfold scaledReferenceField
  have hlin : ContDiff ℝ n (fun z : Fin 2 → ℝ => h • z) := by fun_prop
  exact contDiff_const.mul (hu.comp hlin)

lemma iteratedFDeriv_scaledReferenceField
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    (h : ℝ) (x : Fin 2 → ℝ) :
    iteratedFDeriv ℝ n (scaledReferenceField h u) x =
      (h * h ^ n) • iteratedFDeriv ℝ n u (h • x) := by
  unfold scaledReferenceField
  have hlin : ContDiff ℝ n (fun z : Fin 2 → ℝ => h • z) := by fun_prop
  have hcomp := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (f := u) (a := h) (i := n) hu
  have h1 : iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => u (h • z)) x =
      h ^ n • iteratedFDeriv ℝ n u (h • x) := by
    simpa [hlin] using congrFun hcomp x
  have hcomp2 : ContDiffAt ℝ n (fun z : Fin 2 → ℝ => u (h • z)) x := by
    simpa [Function.comp_def] using (hu.contDiffAt.comp x hlin.contDiffAt)
  have h2 : iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => h • u (h • z)) x =
      h • iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => u (h • z)) x :=
    iteratedFDeriv_const_smul_apply' (f := fun z : Fin 2 → ℝ => u (h • z))
      (x := x) (a := h) (i := n) hcomp2
  rw [h1] at h2
  simpa [smul_eq_mul, mul_smul, mul_assoc, mul_comm, mul_left_comm] using h2

lemma norm_iteratedFDeriv_scaledReferenceField_le
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M h : ℝ} (hM : ∀ y, ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (hh : 0 ≤ h) (x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ n (scaledReferenceField h u) x‖
      ≤ h ^ (n + 1) * M := by
  rw [iteratedFDeriv_scaledReferenceField u n hu h x]
  rw [norm_smul, Real.norm_eq_abs]
  have habs : |h * h ^ n| = h ^ (n + 1) := by
    rw [abs_of_nonneg (mul_nonneg hh (pow_nonneg hh n))]
    rw [pow_succ']
  rw [habs]
  exact mul_le_mul_of_nonneg_left (hM (h • x)) (pow_nonneg hh _)

theorem uniformScaling_RT1_taylor_L2_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 h : ℝ} (hh : 0 < h)
    (hM0 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u0 x‖ ≤ M0)
    (hM1 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u1 x‖ ≤ M1) :
    (∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ''
        referenceTriangleSetFin,
      ∑ j : Fin 2,
        (piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
            (scaledReferenceField h u0) (scaledReferenceField h u1) y j -
          MvPolynomial.eval (fun i : Fin 2 => y i)
            (piolaFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
              (by
                have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
                  simp [Matrix.det_fin_two]
                rw [hdet]
                exact pow_ne_zero 2 (ne_of_gt hh))
              (rt1FieldComponent
                (referenceP1TaylorCoeffR
                  (scaledReferenceField h u0) (scaledReferenceField h u1))) j)) ^ 2
        ∂volume)
      ≤ (h ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2) := by
  have hdet_eq : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
    simp [Matrix.det_fin_two]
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
      ‖iteratedFDeriv ℝ 2 (scaledReferenceField h u0) x‖ ≤ h ^ 3 * M0 := by
    intro x hx
    exact norm_iteratedFDeriv_scaledReferenceField_le u0 2 hu0 hM0
      (le_of_lt hh) x
  have hM1' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (scaledReferenceField h u1) x‖ ≤ h ^ 3 * M1 := by
    intro x hx
    exact norm_iteratedFDeriv_scaledReferenceField_le u1 2 hu1 hM1
      (le_of_lt hh) x
  have hU0 : ContDiff ℝ 2 (scaledReferenceField h u0) :=
    contDiff_scaledReferenceField hu0 h
  have hU1 : ContDiff ℝ 2 (scaledReferenceField h u1) :=
    contDiff_scaledReferenceField hu1 h
  have h := affineImage_RT1_taylor_L2_le_simplified
    (scaledReferenceField h u0) (scaledReferenceField h u1)
    (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 hdet hU0 hU1
    (by norm_num : (0 : ℝ) ≤ 1) hM0' hM1' referenceTriangleSetFin_norm_le_one
  refine le_trans h ?_
  rw [hnorm]
  apply le_of_eq
  ring

noncomputable def uniformScalingRT1Error
    (u0 u1 : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) : ℝ :=
  ∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ''
      referenceTriangleSetFin,
    ∑ j : Fin 2,
      (piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
          (scaledReferenceField h u0) (scaledReferenceField h u1) y j -
        MvPolynomial.eval (fun i : Fin 2 => y i)
          (piolaFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
            (by
              have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
                simp [Matrix.det_fin_two]
              rw [hdet]
              exact pow_ne_zero 2 (ne_of_gt hh))
            (rt1FieldComponent
              (referenceP1TaylorCoeffR
                (scaledReferenceField h u0) (scaledReferenceField h u1))) j)) ^ 2
      ∂volume

theorem uniformScaling_RT1_error_tendsto_zero
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u0 x‖ ≤ M0)
    (hM1 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u1 x‖ ≤ M1)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => uniformScalingRT1Error u0 u1 (hs n) (hh n))
      Filter.atTop (nhds 0) := by
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => (hs n ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (hs n) ^ 6) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using hlim.pow 6
    have hconst := hpow.mul_const ((M0 ^ 2 + M1 ^ 2) / 4)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hconst
  apply squeeze_zero
  · intro n
    dsimp [uniformScalingRT1Error]
    apply setIntegral_nonneg_of_ae
    filter_upwards with y
    apply Finset.sum_nonneg
    intro j hj
    positivity
  · intro n
    dsimp [uniformScalingRT1Error]
    simpa using uniformScaling_RT1_taylor_L2_le u0 u1 hu0 hu1 (hh n) hM0 hM1
  · exact hbound_tendsto

theorem uniformScaling_RT2_taylor_L2_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M0 M1 h : ℝ} (hh : 0 < h)
    (hM0 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u0 x‖ ≤ M0)
    (hM1 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u1 x‖ ≤ M1) :
    (∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ''
        referenceTriangleSetFin,
      ∑ j : Fin 2,
        (piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
            (scaledReferenceField h u0) (scaledReferenceField h u1) y j -
          MvPolynomial.eval (fun i : Fin 2 => y i)
            (piolaFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
              (by
                have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
                  simp [Matrix.det_fin_two]
                rw [hdet]
                exact pow_ne_zero 2 (ne_of_gt hh))
              (rt2FieldComponent
                (referenceP2TaylorCoeffR
                  (scaledReferenceField h u0) (scaledReferenceField h u1))) j)) ^ 2
        ∂volume)
      ≤ (h ^ 8 / (36 : ℝ)) * (M0 ^ 2 + M1 ^ 2) := by
  have hdet_eq : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
    simp [Matrix.det_fin_two]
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
      ‖iteratedFDeriv ℝ 3 (scaledReferenceField h u0) x‖ ≤ h ^ 4 * M0 := by
    intro x hx
    exact norm_iteratedFDeriv_scaledReferenceField_le u0 3 hu0 hM0
      (le_of_lt hh) x
  have hM1' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 (scaledReferenceField h u1) x‖ ≤ h ^ 4 * M1 := by
    intro x hx
    exact norm_iteratedFDeriv_scaledReferenceField_le u1 3 hu1 hM1
      (le_of_lt hh) x
  have hU0 : ContDiff ℝ 3 (scaledReferenceField h u0) :=
    contDiff_scaledReferenceField hu0 h
  have hU1 : ContDiff ℝ 3 (scaledReferenceField h u1) :=
    contDiff_scaledReferenceField hu1 h
  have h := affineImage_RT2_taylor_L2_le_simplified
    (scaledReferenceField h u0) (scaledReferenceField h u1)
    (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 hdet hU0 hU1
    (by norm_num : (0 : ℝ) ≤ 1) hM0' hM1' referenceTriangleSetFin_norm_le_one
  refine le_trans h ?_
  rw [hnorm]
  apply le_of_eq
  ring

noncomputable def uniformScalingRT2Error
    (u0 u1 : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) : ℝ :=
  ∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ''
      referenceTriangleSetFin,
    ∑ j : Fin 2,
      (piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
          (scaledReferenceField h u0) (scaledReferenceField h u1) y j -
        MvPolynomial.eval (fun i : Fin 2 => y i)
          (piolaFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
            (by
              have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
                simp [Matrix.det_fin_two]
              rw [hdet]
              exact pow_ne_zero 2 (ne_of_gt hh))
            (rt2FieldComponent
              (referenceP2TaylorCoeffR
                (scaledReferenceField h u0) (scaledReferenceField h u1))) j)) ^ 2
      ∂volume

theorem uniformScaling_RT2_error_tendsto_zero
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u0 x‖ ≤ M0)
    (hM1 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u1 x‖ ≤ M1)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => uniformScalingRT2Error u0 u1 (hs n) (hh n))
      Filter.atTop (nhds 0) := by
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => (hs n ^ 8 / (36 : ℝ)) * (M0 ^ 2 + M1 ^ 2))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (hs n) ^ 8) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using hlim.pow 8
    have hconst := hpow.mul_const ((M0 ^ 2 + M1 ^ 2) / 36)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hconst
  apply squeeze_zero
  · intro n
    dsimp [uniformScalingRT2Error]
    apply setIntegral_nonneg_of_ae
    filter_upwards with y
    apply Finset.sum_nonneg
    intro j hj
    positivity
  · intro n
    dsimp [uniformScalingRT2Error]
    simpa using uniformScaling_RT2_taylor_L2_le u0 u1 hu0 hu1 (hh n) hM0 hM1
  · exact hbound_tendsto

noncomputable def scaledPressureField (h : ℝ) (u : (Fin 2 → ℝ) → ℝ) :
    (Fin 2 → ℝ) → ℝ :=
  fun x => u (h • x)

lemma contDiff_scaledPressureField {n : ℕ} {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiff ℝ n u) (h : ℝ) :
    ContDiff ℝ n (scaledPressureField h u) := by
  unfold scaledPressureField
  exact hu.comp (by fun_prop : ContDiff ℝ n (fun z : Fin 2 → ℝ => h • z))

lemma iteratedFDeriv_scaledPressureField
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    (h : ℝ) (x : Fin 2 → ℝ) :
    iteratedFDeriv ℝ n (scaledPressureField h u) x =
      h ^ n • iteratedFDeriv ℝ n u (h • x) := by
  unfold scaledPressureField
  have hcomp := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (f := u) (a := h) (i := n) hu
  simpa using congrFun hcomp x

lemma norm_iteratedFDeriv_scaledPressureField_le
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M h : ℝ} (hM : ∀ y, ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (hh : 0 ≤ h) (x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ n (scaledPressureField h u) x‖
      ≤ h ^ n * M := by
  rw [iteratedFDeriv_scaledPressureField u n hu h x]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh n)]
  exact mul_le_mul_of_nonneg_left (hM (h • x)) (pow_nonneg hh n)

theorem uniformScaling_P1_pressure_taylor_L2_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    {M h : ℝ} (hh : 0 < h)
    (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M) :
    (∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ''
        referenceTriangleSetFin,
      (u y - MvPolynomial.eval (fun i : Fin 2 => y i)
        (piolaPressure (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
          (by
            have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
              simp
            rw [hdet]
            exact pow_ne_zero 2 (ne_of_gt hh))
          (referenceP1ScalarPoly (scaledPressureField h u)))) ^ 2 ∂volume)
      ≤ (h ^ 6 / (8 : ℝ)) * M ^ 2 := by
  have hdet_eq : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by simp
  have h2pos : 0 < h ^ 2 := sq_pos_of_ne_zero (ne_of_gt hh)
  have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [hdet_eq]
    exact h2pos.ne'
  have hmap : (fun x : Fin 2 → ℝ =>
      u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 x)) =
      scaledPressureField h u := by
    funext x
    congr 1
    simp [affineMapFin, Matrix.toLin'_apply, Matrix.smul_mulVec]
  have hU : ContDiff ℝ 2 (fun x : Fin 2 → ℝ =>
      u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 x)) := by
    rw [hmap]
    exact contDiff_scaledPressureField hu h
  have hM' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (fun z : Fin 2 → ℝ =>
        u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 z)) x‖
        ≤ h ^ 2 * M := by
    intro x hx
    rw [hmap]
    exact norm_iteratedFDeriv_scaledPressureField_le u 2 hu hM (le_of_lt hh) x
  have hmain := affineImage_P1_taylor_L2_le u
    (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 hdet hU
    (by norm_num : (0 : ℝ) ≤ 1) hM' referenceTriangleSetFin_norm_le_one
  rw [hmap] at hmain
  refine le_trans hmain ?_
  have habs : |(h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det| = h ^ 2 := by
    rw [hdet_eq, abs_of_pos h2pos]
  rw [habs]
  apply le_of_eq
  ring

theorem uniformScaling_P2_pressure_taylor_L2_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    {M h : ℝ} (hh : 0 < h)
    (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M) :
    (∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ''
        referenceTriangleSetFin,
      (u y - MvPolynomial.eval (fun i : Fin 2 => y i)
        (piolaPressure (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
          (by
            have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
              simp
            rw [hdet]
            exact pow_ne_zero 2 (ne_of_gt hh))
          (referenceP2ScalarPoly (scaledPressureField h u)))) ^ 2 ∂volume)
      ≤ (h ^ 8 / (72 : ℝ)) * M ^ 2 := by
  have hdet_eq : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by simp
  have h2pos : 0 < h ^ 2 := sq_pos_of_ne_zero (ne_of_gt hh)
  have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [hdet_eq]
    exact h2pos.ne'
  have hmap : (fun x : Fin 2 → ℝ =>
      u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 x)) =
      scaledPressureField h u := by
    funext x
    congr 1
    simp [affineMapFin, Matrix.toLin'_apply, Matrix.smul_mulVec]
  have hU : ContDiff ℝ 3 (fun x : Fin 2 → ℝ =>
      u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 x)) := by
    rw [hmap]
    exact contDiff_scaledPressureField hu h
  have hM' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 (fun z : Fin 2 → ℝ =>
        u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 z)) x‖
        ≤ h ^ 3 * M := by
    intro x hx
    rw [hmap]
    exact norm_iteratedFDeriv_scaledPressureField_le u 3 hu hM (le_of_lt hh) x
  have hmain := affineImage_P2_taylor_L2_le u
    (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 hdet hU
    (by norm_num : (0 : ℝ) ≤ 1) hM' referenceTriangleSetFin_norm_le_one
  rw [hmap] at hmain
  refine le_trans hmain ?_
  have habs : |(h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det| = h ^ 2 := by
    rw [hdet_eq, abs_of_pos h2pos]
  rw [habs]
  apply le_of_eq
  ring

noncomputable def uniformScalingP1PressureError
    (u : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) : ℝ :=
  ∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ''
      referenceTriangleSetFin,
    (u y - MvPolynomial.eval (fun i : Fin 2 => y i)
      (piolaPressure (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
        (by
          have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
            simp
          rw [hdet]
          exact pow_ne_zero 2 (ne_of_gt hh))
        (referenceP1ScalarPoly (scaledPressureField h u)))) ^ 2 ∂volume

theorem uniformScaling_P1_pressure_error_tendsto_zero
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    {M : ℝ} (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ => uniformScalingP1PressureError u (hs n) (hh n))
      Filter.atTop (nhds 0) := by
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => (hs n ^ 6 / (8 : ℝ)) * M ^ 2)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (hs n) ^ 6) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using hlim.pow 6
    have hconst := hpow.mul_const (M ^ 2 / 8)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hconst
  apply squeeze_zero
  · intro n
    dsimp [uniformScalingP1PressureError]
    apply setIntegral_nonneg_of_ae
    filter_upwards with y
    positivity
  · intro n
    dsimp [uniformScalingP1PressureError]
    simpa using uniformScaling_P1_pressure_taylor_L2_le u hu (hh n) hM
  · exact hbound_tendsto

noncomputable def uniformScalingP2PressureError
    (u : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) : ℝ :=
  ∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ''
      referenceTriangleSetFin,
    (u y - MvPolynomial.eval (fun i : Fin 2 => y i)
      (piolaPressure (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
        (by
          have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
            simp
          rw [hdet]
          exact pow_ne_zero 2 (ne_of_gt hh))
        (referenceP2ScalarPoly (scaledPressureField h u)))) ^ 2 ∂volume

theorem uniformScaling_P2_pressure_error_tendsto_zero
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    {M : ℝ} (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ => uniformScalingP2PressureError u (hs n) (hh n))
      Filter.atTop (nhds 0) := by
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => (hs n ^ 8 / (72 : ℝ)) * M ^ 2)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (hs n) ^ 8) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using hlim.pow 8
    have hconst := hpow.mul_const (M ^ 2 / 72)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hconst
  apply squeeze_zero
  · intro n
    dsimp [uniformScalingP2PressureError]
    apply setIntegral_nonneg_of_ae
    filter_upwards with y
    positivity
  · intro n
    dsimp [uniformScalingP2PressureError]
    simpa using uniformScaling_P2_pressure_taylor_L2_le u hu (hh n) hM
  · exact hbound_tendsto

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.uniformScaling_RT1_taylor_L2_le
#print axioms HOFVM.PFRTTri.uniformScaling_RT1_error_tendsto_zero
#print axioms HOFVM.PFRTTri.uniformScaling_RT2_taylor_L2_le
#print axioms HOFVM.PFRTTri.uniformScaling_RT2_error_tendsto_zero
#print axioms HOFVM.PFRTTri.uniformScaling_P1_pressure_taylor_L2_le
#print axioms HOFVM.PFRTTri.uniformScaling_P2_pressure_taylor_L2_le
#print axioms HOFVM.PFRTTri.uniformScaling_P1_pressure_error_tendsto_zero
#print axioms HOFVM.PFRTTri.uniformScaling_P2_pressure_error_tendsto_zero
