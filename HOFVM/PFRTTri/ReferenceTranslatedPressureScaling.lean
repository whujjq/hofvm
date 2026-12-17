/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceTranslatedScaling

/-!
# Translated scaling for pressure approximation

The P1 pressure Taylor estimate and its finite-patch convergence persist for
cells shrinking around arbitrary translation centers.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def translatedPressureField
    (v : Fin 2 → ℝ) (h : ℝ) (u : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x => u (v + h • x)

lemma contDiff_translatedPressureField {n : ℕ} {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiff ℝ n u) (v : Fin 2 → ℝ) (h : ℝ) :
    ContDiff ℝ n (translatedPressureField v h u) := by
  unfold translatedPressureField
  exact hu.comp (by fun_prop : ContDiff ℝ n (fun z : Fin 2 → ℝ => v + h • z))

lemma iteratedFDeriv_translatedPressureField
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    (v : Fin 2 → ℝ) (h : ℝ) (x : Fin 2 → ℝ) :
    iteratedFDeriv ℝ n (translatedPressureField v h u) x =
      h ^ n • iteratedFDeriv ℝ n u (v + h • x) := by
  unfold translatedPressureField
  let g : (Fin 2 → ℝ) → ℝ := fun w => u (v + w)
  have hg : ContDiff ℝ n g := by
    unfold g
    exact hu.comp (by fun_prop : ContDiff ℝ n (fun w : Fin 2 → ℝ => v + w))
  have h1 : iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => g (h • z)) x =
      h ^ n • iteratedFDeriv ℝ n g (h • x) := by
    have hcomp := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (f := g) (a := h) (i := n) hg
    simpa using congrFun hcomp x
  have htrans : iteratedFDeriv ℝ n g (h • x) =
      iteratedFDeriv ℝ n u (v + h • x) := by
    simpa [g] using
      (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := u) (n := n)
        (a := v) (x := h • x))
  simpa [g] using h1.trans (by rw [htrans])

lemma norm_iteratedFDeriv_translatedPressureField_le
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M h : ℝ} (hM : ∀ y, ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (hh : 0 ≤ h) (v : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ n (translatedPressureField v h u) x‖
      ≤ h ^ n * M := by
  rw [iteratedFDeriv_translatedPressureField u n hu v h x]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh n)]
  exact mul_le_mul_of_nonneg_left (hM (v + h • x)) (pow_nonneg hh n)

theorem translatedUniformScaling_P1_pressure_taylor_L2_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    {M h : ℝ} (hh : 0 < h)
    (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M)
    (v : Fin 2 → ℝ) :
    (∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v ''
        referenceTriangleSetFin,
      (u y - MvPolynomial.eval (fun i : Fin 2 => y i)
        (piolaPressure (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
          (by
            have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
              simp
            rw [hdet]
            exact pow_ne_zero 2 (ne_of_gt hh))
          (referenceP1ScalarPoly (translatedPressureField v h u)))) ^ 2 ∂volume)
      ≤ (h ^ 6 / (8 : ℝ)) * M ^ 2 := by
  have hdet_eq : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by simp
  have h2pos : 0 < h ^ 2 := sq_pos_of_ne_zero (ne_of_gt hh)
  have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [hdet_eq]
    exact h2pos.ne'
  have hmap : (fun x : Fin 2 → ℝ =>
      u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v x)) =
      translatedPressureField v h u := by
    funext x
    congr 1
    simp [affineMapFin, Matrix.toLin'_apply]
  have hU : ContDiff ℝ 2 (fun x : Fin 2 → ℝ =>
      u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v x)) := by
    rw [hmap]
    exact contDiff_translatedPressureField hu v h
  have hM' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (fun z : Fin 2 → ℝ =>
        u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v z)) x‖
        ≤ h ^ 2 * M := by
    intro x hx
    rw [hmap]
    exact norm_iteratedFDeriv_translatedPressureField_le u 2 hu hM
      (le_of_lt hh) v x
  have hmain := affineImage_P1_taylor_L2_le u
    (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v hdet hU
    (by norm_num : (0 : ℝ) ≤ 1) hM' referenceTriangleSetFin_norm_le_one
  rw [hmap] at hmain
  refine le_trans hmain ?_
  have habs : |(h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det| = h ^ 2 := by
    rw [hdet_eq, abs_of_pos h2pos]
  rw [habs]
  apply le_of_eq
  ring

noncomputable def translatedUniformScalingP1PressureError
    (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) : ℝ :=
  ∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v ''
      referenceTriangleSetFin,
    (u y - MvPolynomial.eval (fun i : Fin 2 => y i)
      (piolaPressure (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
        (by
          have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
            simp
          rw [hdet]
          exact pow_ne_zero 2 (ne_of_gt hh))
        (referenceP1ScalarPoly (translatedPressureField v h u)))) ^ 2 ∂volume

theorem finite_patch_translatedUniformScaling_P1_error_tendsto_zero
    {Cell : Type*} [Fintype Cell]
    (v : Cell → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (hu : ContDiff ℝ 2 u)
    {M : ℝ} (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ => ∑ c : Cell,
        translatedUniformScalingP1PressureError (v c) u (hs n) (hh n))
      Filter.atTop (nhds 0) := by
  have hlocal : ∀ n c,
      translatedUniformScalingP1PressureError (v c) u (hs n) (hh n)
        ≤ (hs n ^ 6 / (8 : ℝ)) * M ^ 2 := by
    intro n c
    simpa [translatedUniformScalingP1PressureError] using
      translatedUniformScaling_P1_pressure_taylor_L2_le u hu (hh n) hM (v c)
  have hbound : ∀ n : ℕ,
      (∑ c : Cell, translatedUniformScalingP1PressureError (v c) u (hs n) (hh n))
        ≤ (Fintype.card Cell : ℝ) * ((hs n ^ 6 / (8 : ℝ)) * M ^ 2) := by
    intro n
    calc
      (∑ c : Cell, translatedUniformScalingP1PressureError (v c) u (hs n) (hh n))
          ≤ ∑ _c : Cell, (hs n ^ 6 / (8 : ℝ)) * M ^ 2 := by
            apply Finset.sum_le_sum
            intro c hc
            exact hlocal n c
      _ = (Fintype.card Cell : ℝ) * ((hs n ^ 6 / (8 : ℝ)) * M ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hpow : Filter.Tendsto (fun n : ℕ => (hs n) ^ 6) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hlim.pow 6
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => (Fintype.card Cell : ℝ) * ((hs n ^ 6 / (8 : ℝ)) * M ^ 2))
      Filter.atTop (nhds 0) := by
    have hconst := hpow.mul_const ((Fintype.card Cell : ℝ) * (M ^ 2 / 8))
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hconst
  apply squeeze_zero
  · intro n
    apply Finset.sum_nonneg
    intro c hc
    dsimp [translatedUniformScalingP1PressureError]
    apply setIntegral_nonneg_of_ae
    filter_upwards with y
    positivity
  · intro n
    exact hbound n
  · exact hbound_tendsto

theorem translatedUniformScaling_P2_pressure_taylor_L2_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    {M h : ℝ} (hh : 0 < h)
    (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M)
    (v : Fin 2 → ℝ) :
    (∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v ''
        referenceTriangleSetFin,
      (u y - MvPolynomial.eval (fun i : Fin 2 => y i)
        (piolaPressure (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
          (by
            have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
              simp
            rw [hdet]
            exact pow_ne_zero 2 (ne_of_gt hh))
          (referenceP2ScalarPoly (translatedPressureField v h u)))) ^ 2 ∂volume)
      ≤ (h ^ 8 / (72 : ℝ)) * M ^ 2 := by
  have hdet_eq : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by simp
  have h2pos : 0 < h ^ 2 := sq_pos_of_ne_zero (ne_of_gt hh)
  have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [hdet_eq]
    exact h2pos.ne'
  have hmap : (fun x : Fin 2 → ℝ =>
      u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v x)) =
      translatedPressureField v h u := by
    funext x
    congr 1
    simp [affineMapFin]
  have hU : ContDiff ℝ 3 (fun x : Fin 2 → ℝ =>
      u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v x)) := by
    rw [hmap]
    exact contDiff_translatedPressureField hu v h
  have hM' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 (fun z : Fin 2 → ℝ =>
        u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v z)) x‖
        ≤ h ^ 3 * M := by
    intro x hx
    rw [hmap]
    exact norm_iteratedFDeriv_translatedPressureField_le u 3 hu hM
      (le_of_lt hh) v x
  have hmain := affineImage_P2_taylor_L2_le u
    (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v hdet hU
    (by norm_num : (0 : ℝ) ≤ 1) hM' referenceTriangleSetFin_norm_le_one
  rw [hmap] at hmain
  refine le_trans hmain ?_
  have habs : |(h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det| = h ^ 2 := by
    rw [hdet_eq, abs_of_pos h2pos]
  rw [habs]
  apply le_of_eq
  ring

noncomputable def translatedUniformScalingP2PressureError
    (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) : ℝ :=
  ∫ y in affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v ''
      referenceTriangleSetFin,
    (u y - MvPolynomial.eval (fun i : Fin 2 => y i)
      (piolaPressure (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
        (by
          have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
            simp
          rw [hdet]
          exact pow_ne_zero 2 (ne_of_gt hh))
        (referenceP2ScalarPoly (translatedPressureField v h u)))) ^ 2 ∂volume

theorem finite_patch_translatedUniformScaling_P2_error_tendsto_zero
    {Cell : Type*} [Fintype Cell]
    (v : Cell → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (hu : ContDiff ℝ 3 u)
    {M : ℝ} (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ => ∑ c : Cell,
        translatedUniformScalingP2PressureError (v c) u (hs n) (hh n))
      Filter.atTop (nhds 0) := by
  have hlocal : ∀ n c,
      translatedUniformScalingP2PressureError (v c) u (hs n) (hh n)
        ≤ (hs n ^ 8 / (72 : ℝ)) * M ^ 2 := by
    intro n c
    simpa [translatedUniformScalingP2PressureError] using
      translatedUniformScaling_P2_pressure_taylor_L2_le u hu (hh n) hM (v c)
  have hbound : ∀ n : ℕ,
      (∑ c : Cell, translatedUniformScalingP2PressureError (v c) u (hs n) (hh n))
        ≤ (Fintype.card Cell : ℝ) * ((hs n ^ 8 / (72 : ℝ)) * M ^ 2) := by
    intro n
    calc
      (∑ c : Cell, translatedUniformScalingP2PressureError (v c) u (hs n) (hh n))
          ≤ ∑ _c : Cell, (hs n ^ 8 / (72 : ℝ)) * M ^ 2 := by
            apply Finset.sum_le_sum
            intro c hc
            exact hlocal n c
      _ = (Fintype.card Cell : ℝ) * ((hs n ^ 8 / (72 : ℝ)) * M ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hpow : Filter.Tendsto (fun n : ℕ => (hs n) ^ 8) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hlim.pow 8
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => (Fintype.card Cell : ℝ) * ((hs n ^ 8 / (72 : ℝ)) * M ^ 2))
      Filter.atTop (nhds 0) := by
    have hconst := hpow.mul_const ((Fintype.card Cell : ℝ) * (M ^ 2 / 72))
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hconst
  apply squeeze_zero
  · intro n
    apply Finset.sum_nonneg
    intro c hc
    dsimp [translatedUniformScalingP2PressureError]
    apply setIntegral_nonneg_of_ae
    filter_upwards with y
    positivity
  · intro n
    exact hbound n
  · exact hbound_tendsto

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.translatedUniformScaling_P1_pressure_taylor_L2_le
#print axioms HOFVM.PFRTTri.finite_patch_translatedUniformScaling_P1_error_tendsto_zero
#print axioms HOFVM.PFRTTri.translatedUniformScaling_P2_pressure_taylor_L2_le
#print axioms HOFVM.PFRTTri.finite_patch_translatedUniformScaling_P2_error_tendsto_zero
