/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceTranslatedScaling
import HOFVM.PFRTTri.ReferenceTranslatedPressureScaling

/-!
# Combined finite-patch convergence

The RT1/RT2 flux and P1/P2 pressure errors all tend to zero simultaneously on a
fixed finite family of translated shrinking cells.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

theorem finite_patch_translatedUniformScaling_total_error_tendsto_zero
    {Cell : Type*} [Fintype Cell]
    (v : Cell → Fin 2 → ℝ)
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M02 M12 M03 M13 : ℝ}
    (hM02 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u0 x‖ ≤ M02)
    (hM12 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u1 x‖ ≤ M12)
    (hM03 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u0 x‖ ≤ M03)
    (hM13 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u1 x‖ ≤ M13)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ => ∑ c : Cell,
        (translatedUniformScalingRT1Error (v c) u0 u1 (hs n) (hh n)
          + translatedUniformScalingRT2Error (v c) u0 u1 (hs n) (hh n)
          + translatedUniformScalingP1PressureError (v c) u0 (hs n) (hh n)
          + translatedUniformScalingP1PressureError (v c) u1 (hs n) (hh n)
          + translatedUniformScalingP2PressureError (v c) u0 (hs n) (hh n)
          + translatedUniformScalingP2PressureError (v c) u1 (hs n) (hh n)))
      Filter.atTop (nhds 0) := by
  have hRT1 := finite_patch_translatedUniformScaling_RT1_error_tendsto_zero
    (Cell := Cell) v u0 u1
    (hu0.of_le (by norm_num))
    (hu1.of_le (by norm_num))
    hM02 hM12 hs hh hlim
  have hRT2 := finite_patch_translatedUniformScaling_RT2_error_tendsto_zero
    (Cell := Cell) v u0 u1 hu0 hu1 hM03 hM13 hs hh hlim
  have hP10 := finite_patch_translatedUniformScaling_P1_error_tendsto_zero
    (Cell := Cell) v u0 (hu0.of_le (by norm_num))
    hM02 hs hh hlim
  have hP11 := finite_patch_translatedUniformScaling_P1_error_tendsto_zero
    (Cell := Cell) v u1 (hu1.of_le (by norm_num))
    hM12 hs hh hlim
  have hP20 := finite_patch_translatedUniformScaling_P2_error_tendsto_zero
    (Cell := Cell) v u0 hu0 hM03 hs hh hlim
  have hP21 := finite_patch_translatedUniformScaling_P2_error_tendsto_zero
    (Cell := Cell) v u1 hu1 hM13 hs hh hlim
  have hsum := (((((hRT1.add hRT2).add hP10).add hP11).add hP20).add hP21)
  simpa [Finset.sum_add_distrib, add_assoc, add_comm, add_left_comm] using hsum

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.finite_patch_translatedUniformScaling_total_error_tendsto_zero
