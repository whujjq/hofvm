/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceFinitePatchConvergence

/-!
# Growing finite-patch convergence

If the number of translated shrinking cells grows at most like `h⁻²`, the sum
of the local RT1 physical squared L2 errors tends to zero.  This is the
mesh-count side of a global P4 argument; geometric covering and disjointness
are kept separate.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

theorem growing_patch_translatedUniformScaling_RT1_error_tendsto_zero
    (N : ℕ → ℕ)
    (v : ∀ n : ℕ, Fin (N n) → Fin 2 → ℝ)
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 C : ℝ}
    (hM0 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u0 x‖ ≤ M0)
    (hM1 : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u1 x‖ ≤ M1)
    (hs : ℕ → ℝ) (hh : ∀ n, 0 < hs n)
    (hlim : Filter.Tendsto hs Filter.atTop (nhds 0))
    (hcount : ∀ n : ℕ, (N n : ℝ) * (hs n) ^ 2 ≤ C) :
    Filter.Tendsto
      (fun n : ℕ => ∑ c : Fin (N n),
        translatedUniformScalingRT1Error (v n c) u0 u1 (hs n) (hh n))
      Filter.atTop (nhds 0) := by
  have hlocal : ∀ n (c : Fin (N n)),
      translatedUniformScalingRT1Error (v n c) u0 u1 (hs n) (hh n)
        ≤ (hs n ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2) := by
    intro n c
    simpa [translatedUniformScalingRT1Error] using
      translatedUniformScaling_RT1_taylor_L2_le u0 u1 hu0 hu1
        (hh n) hM0 hM1 (v n c)
  have hbound : ∀ n : ℕ,
      (∑ c : Fin (N n),
        translatedUniformScalingRT1Error (v n c) u0 u1 (hs n) (hh n))
        ≤ C * (((M0 ^ 2 + M1 ^ 2) / 4) * (hs n) ^ 4) := by
    intro n
    calc
      (∑ c : Fin (N n),
        translatedUniformScalingRT1Error (v n c) u0 u1 (hs n) (hh n))
          ≤ ∑ _c : Fin (N n), (hs n ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2) := by
            apply Finset.sum_le_sum
            intro c hc
            exact hlocal n c
      _ = (N n : ℝ) * ((hs n ^ 6 / (4 : ℝ)) * (M0 ^ 2 + M1 ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((N n : ℝ) * (hs n) ^ 2) * (((M0 ^ 2 + M1 ^ 2) / 4) * (hs n) ^ 4) := by
            ring
      _ ≤ C * (((M0 ^ 2 + M1 ^ 2) / 4) * (hs n) ^ 4) := by
            exact mul_le_mul_of_nonneg_right (hcount n) (by positivity)
  have hpow : Filter.Tendsto (fun n : ℕ => (hs n) ^ 4) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hlim.pow 4
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => C * (((M0 ^ 2 + M1 ^ 2) / 4) * (hs n) ^ 4))
      Filter.atTop (nhds 0) := by
    have hconst := hpow.mul_const (C * ((M0 ^ 2 + M1 ^ 2) / 4))
    simpa [mul_assoc, mul_comm, mul_left_comm] using hconst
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

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.growing_patch_translatedUniformScaling_RT1_error_tendsto_zero
