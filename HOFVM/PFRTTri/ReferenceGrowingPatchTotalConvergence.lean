/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGrowingPatchConvergence
import HOFVM.PFRTTri.ReferenceTranslatedPressureScaling

/-!
# Combined growing-patch convergence

Under the mesh-count condition `N_n h_n² ≤ C`, all six RT1/RT2 flux and P1/P2
pressure component errors on the growing translated patch tend to zero together.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

lemma translatedUniformScalingRT1Error_nonneg
    (v : Fin 2 → ℝ) (u0 u1 : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) :
    0 ≤ translatedUniformScalingRT1Error v u0 u1 h hh := by
  dsimp [translatedUniformScalingRT1Error]
  apply setIntegral_nonneg_of_ae
  filter_upwards with y
  apply Finset.sum_nonneg
  intro j hj
  positivity

lemma translatedUniformScalingRT2Error_nonneg
    (v : Fin 2 → ℝ) (u0 u1 : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) :
    0 ≤ translatedUniformScalingRT2Error v u0 u1 h hh := by
  dsimp [translatedUniformScalingRT2Error]
  apply setIntegral_nonneg_of_ae
  filter_upwards with y
  apply Finset.sum_nonneg
  intro j hj
  positivity

lemma translatedUniformScalingP1PressureError_nonneg
    (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) :
    0 ≤ translatedUniformScalingP1PressureError v u h hh := by
  dsimp [translatedUniformScalingP1PressureError]
  apply setIntegral_nonneg_of_ae
  filter_upwards with y
  positivity

lemma translatedUniformScalingP2PressureError_nonneg
    (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) :
    0 ≤ translatedUniformScalingP2PressureError v u h hh := by
  dsimp [translatedUniformScalingP2PressureError]
  apply setIntegral_nonneg_of_ae
  filter_upwards with y
  positivity

theorem growing_patch_translatedUniformScaling_total_error_tendsto_zero
    (N : ℕ → ℕ)
    (v : ∀ n : ℕ, Fin (N n) → Fin 2 → ℝ)
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M02 M12 M03 M13 C : ℝ}
    (hM02 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u0 x‖ ≤ M02)
    (hM12 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u1 x‖ ≤ M12)
    (hM03 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u0 x‖ ≤ M03)
    (hM13 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u1 x‖ ≤ M13)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0))
    (hcount : ∀ n : ℕ, (N n : ℝ) * (hs n) ^ 2 ≤ C) :
    Filter.Tendsto
      (fun n : ℕ => ∑ c : Fin (N n),
        (translatedUniformScalingRT1Error (v n c) u0 u1 (hs n) (hh n)
          + translatedUniformScalingRT2Error (v n c) u0 u1 (hs n) (hh n)
          + translatedUniformScalingP1PressureError (v n c) u0 (hs n) (hh n)
          + translatedUniformScalingP1PressureError (v n c) u1 (hs n) (hh n)
          + translatedUniformScalingP2PressureError (v n c) u0 (hs n) (hh n)
          + translatedUniformScalingP2PressureError (v n c) u1 (hs n) (hh n)))
      Filter.atTop (nhds 0) := by
  have hlocalCell : ∀ n (c : Fin (N n)),
      (translatedUniformScalingRT1Error (v n c) u0 u1 (hs n) (hh n)
        + translatedUniformScalingRT2Error (v n c) u0 u1 (hs n) (hh n)
        + translatedUniformScalingP1PressureError (v n c) u0 (hs n) (hh n)
        + translatedUniformScalingP1PressureError (v n c) u1 (hs n) (hh n)
        + translatedUniformScalingP2PressureError (v n c) u0 (hs n) (hh n)
        + translatedUniformScalingP2PressureError (v n c) u1 (hs n) (hh n))
      ≤ (hs n ^ 6 / (4 : ℝ)) * (M02 ^ 2 + M12 ^ 2)
        + (hs n ^ 8 / (36 : ℝ)) * (M03 ^ 2 + M13 ^ 2)
        + (hs n ^ 6 / (8 : ℝ)) * M02 ^ 2
        + (hs n ^ 6 / (8 : ℝ)) * M12 ^ 2
        + (hs n ^ 8 / (72 : ℝ)) * M03 ^ 2
        + (hs n ^ 8 / (72 : ℝ)) * M13 ^ 2 := by
    intro n c
    have h1 : translatedUniformScalingRT1Error (v n c) u0 u1 (hs n) (hh n)
        ≤ (hs n ^ 6 / (4 : ℝ)) * (M02 ^ 2 + M12 ^ 2) := by
      simpa [translatedUniformScalingRT1Error] using
        translatedUniformScaling_RT1_taylor_L2_le u0 u1
          (hu0.of_le (by norm_num)) (hu1.of_le (by norm_num))
          (hh n) hM02 hM12 (v n c)
    have h2 : translatedUniformScalingRT2Error (v n c) u0 u1 (hs n) (hh n)
        ≤ (hs n ^ 8 / (36 : ℝ)) * (M03 ^ 2 + M13 ^ 2) := by
      simpa [translatedUniformScalingRT2Error] using
        translatedUniformScaling_RT2_taylor_L2_le u0 u1 hu0 hu1
          (hh n) hM03 hM13 (v n c)
    have h3 : translatedUniformScalingP1PressureError (v n c) u0 (hs n) (hh n)
        ≤ (hs n ^ 6 / (8 : ℝ)) * M02 ^ 2 := by
      simpa [translatedUniformScalingP1PressureError] using
        translatedUniformScaling_P1_pressure_taylor_L2_le u0
          (hu0.of_le (by norm_num)) (hh n) hM02 (v n c)
    have h4 : translatedUniformScalingP1PressureError (v n c) u1 (hs n) (hh n)
        ≤ (hs n ^ 6 / (8 : ℝ)) * M12 ^ 2 := by
      simpa [translatedUniformScalingP1PressureError] using
        translatedUniformScaling_P1_pressure_taylor_L2_le u1
          (hu1.of_le (by norm_num)) (hh n) hM12 (v n c)
    have h5 : translatedUniformScalingP2PressureError (v n c) u0 (hs n) (hh n)
        ≤ (hs n ^ 8 / (72 : ℝ)) * M03 ^ 2 := by
      simpa [translatedUniformScalingP2PressureError] using
        translatedUniformScaling_P2_pressure_taylor_L2_le u0 hu0
          (hh n) hM03 (v n c)
    have h6 : translatedUniformScalingP2PressureError (v n c) u1 (hs n) (hh n)
        ≤ (hs n ^ 8 / (72 : ℝ)) * M13 ^ 2 := by
      simpa [translatedUniformScalingP2PressureError] using
        translatedUniformScaling_P2_pressure_taylor_L2_le u1 hu1
          (hh n) hM13 (v n c)
    linarith [h1, h2, h3, h4, h5, h6]
  have hboundCell : ∀ n : ℕ,
      (∑ c : Fin (N n),
        (translatedUniformScalingRT1Error (v n c) u0 u1 (hs n) (hh n)
          + translatedUniformScalingRT2Error (v n c) u0 u1 (hs n) (hh n)
          + translatedUniformScalingP1PressureError (v n c) u0 (hs n) (hh n)
          + translatedUniformScalingP1PressureError (v n c) u1 (hs n) (hh n)
          + translatedUniformScalingP2PressureError (v n c) u0 (hs n) (hh n)
          + translatedUniformScalingP2PressureError (v n c) u1 (hs n) (hh n)))
        ≤ (Fintype.card (Fin (N n)) : ℝ) *
            ((hs n ^ 6 / (4 : ℝ)) * (M02 ^ 2 + M12 ^ 2)
              + (hs n ^ 8 / (36 : ℝ)) * (M03 ^ 2 + M13 ^ 2)
              + (hs n ^ 6 / (8 : ℝ)) * M02 ^ 2
              + (hs n ^ 6 / (8 : ℝ)) * M12 ^ 2
              + (hs n ^ 8 / (72 : ℝ)) * M03 ^ 2
              + (hs n ^ 8 / (72 : ℝ)) * M13 ^ 2) := by
    intro n
    calc
      (∑ c : Fin (N n), _)
          ≤ ∑ _c : Fin (N n),
              ((hs n ^ 6 / (4 : ℝ)) * (M02 ^ 2 + M12 ^ 2)
                + (hs n ^ 8 / (36 : ℝ)) * (M03 ^ 2 + M13 ^ 2)
                + (hs n ^ 6 / (8 : ℝ)) * M02 ^ 2
                + (hs n ^ 6 / (8 : ℝ)) * M12 ^ 2
                + (hs n ^ 8 / (72 : ℝ)) * M03 ^ 2
                + (hs n ^ 8 / (72 : ℝ)) * M13 ^ 2) := by
            apply Finset.sum_le_sum
            intro c hc
            exact hlocalCell n c
      _ = (Fintype.card (Fin (N n)) : ℝ) * _ := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
  have hbound : ∀ n : ℕ,
      (∑ c : Fin (N n),
        (translatedUniformScalingRT1Error (v n c) u0 u1 (hs n) (hh n)
          + translatedUniformScalingRT2Error (v n c) u0 u1 (hs n) (hh n)
          + translatedUniformScalingP1PressureError (v n c) u0 (hs n) (hh n)
          + translatedUniformScalingP1PressureError (v n c) u1 (hs n) (hh n)
          + translatedUniformScalingP2PressureError (v n c) u0 (hs n) (hh n)
          + translatedUniformScalingP2PressureError (v n c) u1 (hs n) (hh n)))
        ≤ C * ((hs n) ^ 4 * ((3 / 8 : ℝ) * (M02 ^ 2 + M12 ^ 2))
          + (hs n) ^ 6 * ((1 / 24 : ℝ) * (M03 ^ 2 + M13 ^ 2))) := by
    intro n
    calc
      (∑ c : Fin (N n), _)
          ≤ (Fintype.card (Fin (N n)) : ℝ) *
              ((hs n ^ 6 / (4 : ℝ)) * (M02 ^ 2 + M12 ^ 2)
                + (hs n ^ 8 / (36 : ℝ)) * (M03 ^ 2 + M13 ^ 2)
                + (hs n ^ 6 / (8 : ℝ)) * M02 ^ 2
                + (hs n ^ 6 / (8 : ℝ)) * M12 ^ 2
                + (hs n ^ 8 / (72 : ℝ)) * M03 ^ 2
                + (hs n ^ 8 / (72 : ℝ)) * M13 ^ 2) := hboundCell n
      _ = ((N n : ℝ) * (hs n) ^ 2) *
            ((hs n) ^ 4 * ((3 / 8 : ℝ) * (M02 ^ 2 + M12 ^ 2))
              + (hs n) ^ 6 * ((1 / 24 : ℝ) * (M03 ^ 2 + M13 ^ 2))) := by
            simp [Fintype.card_fin]
            ring
      _ ≤ C * ((hs n) ^ 4 * ((3 / 8 : ℝ) * (M02 ^ 2 + M12 ^ 2))
            + (hs n) ^ 6 * ((1 / 24 : ℝ) * (M03 ^ 2 + M13 ^ 2))) := by
            exact mul_le_mul_of_nonneg_right (hcount n) (by positivity)
  have hpow4 : Filter.Tendsto (fun n : ℕ => (hs n) ^ 4) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hlim.pow 4
  have hpow6 : Filter.Tendsto (fun n : ℕ => (hs n) ^ 6) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hlim.pow 6
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => C * ((hs n) ^ 4 * ((3 / 8 : ℝ) * (M02 ^ 2 + M12 ^ 2))
        + (hs n) ^ 6 * ((1 / 24 : ℝ) * (M03 ^ 2 + M13 ^ 2))))
      Filter.atTop (nhds 0) := by
    have hA := hpow4.mul_const (C * ((3 / 8 : ℝ) * (M02 ^ 2 + M12 ^ 2)))
    have hB := hpow6.mul_const (C * ((1 / 24 : ℝ) * (M03 ^ 2 + M13 ^ 2)))
    have hsum := hA.add hB
    simpa [mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm,
      add_comm, add_left_comm] using hsum
  apply squeeze_zero
  · intro n
    apply Finset.sum_nonneg
    intro c hc
    have h1 := translatedUniformScalingRT1Error_nonneg (v n c) u0 u1 (hs n) (hh n)
    have h2 := translatedUniformScalingRT2Error_nonneg (v n c) u0 u1 (hs n) (hh n)
    have h3 := translatedUniformScalingP1PressureError_nonneg (v n c) u0 (hs n) (hh n)
    have h4 := translatedUniformScalingP1PressureError_nonneg (v n c) u1 (hs n) (hh n)
    have h5 := translatedUniformScalingP2PressureError_nonneg (v n c) u0 (hs n) (hh n)
    have h6 := translatedUniformScalingP2PressureError_nonneg (v n c) u1 (hs n) (hh n)
    linarith [h1, h2, h3, h4, h5, h6]
  · intro n
    exact hbound n
  · exact hbound_tendsto

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.growing_patch_translatedUniformScaling_total_error_tendsto_zero
