/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicGlobalP1
import HOFVM.PFRTTri.ReferenceSquareP2Error

/-!
# Global P2 pressure error on a dyadic mesh
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def dyadicP2GlobalError
    (u : (Fin 2 → ℝ) → ℝ) (d : ℕ) : (Fin 2 → ℝ) → ℝ :=
  fun y => ∑ c : Fin d → Fin 4,
    (dyadicMap d c '' referenceTriangleSetFin).indicator
      (p2TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
        (dyadicJ_det_ne_zero d c) u) y

theorem dyadicP2GlobalError_integral_eq_sum
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 3 u) (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicP2GlobalError u d y ∂volume)
      = ∑ c : Fin d → Fin 4,
          ∫ y in dyadicMap d c '' referenceTriangleSetFin,
            (p2TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
              (dyadicJ_det_ne_zero d c) u) y ∂volume := by
  unfold dyadicP2GlobalError
  apply setIntegral_piecewise_sum_eq_sum
    (hsub := fun c => dyadicCellSet_subset d c)
    (hmeas := fun c => dyadicCellSet_measurable d c)
    (hint := fun c => integrableOn_indicator_dyadicCellSet d c
      ((continuous_p2TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
        (dyadicJ_det_ne_zero d c) u hu.continuous)))

theorem dyadicP2GlobalError_integral_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    {M : ℝ} (hM : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u y‖ ≤ M)
    (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicP2GlobalError u d y ∂volume)
      ≤ ∑ c : Fin d → Fin 4,
          |(dyadicJ d c).det| *
            ((((1 / 2) ^ d) ^ 3 * M) * 1 ^ 3 / (6 : ℝ)) ^ 2 * (1 / 2) := by
  rw [dyadicP2GlobalError_integral_eq_sum u hu d]
  simpa [p2TaylorErrorFunction, dyadicMap] using
    dyadic_P2_pressure_sum_le u hu hM d

theorem dyadicP2GlobalError_integral_le_closed
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    {M : ℝ} (hM : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u y‖ ≤ M)
    (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicP2GlobalError u d y ∂volume)
      ≤ M ^ 2 / 72 * ((1 / 2) ^ d) ^ 6 := by
  have hbound := dyadicP2GlobalError_integral_le u hu hM d
  have hterm : ∀ c : Fin d → Fin 4,
      |(dyadicJ d c).det| *
        ((((1 / 2) ^ d) ^ 3 * M) * 1 ^ 3 / (6 : ℝ)) ^ 2 * (1 / 2)
        = M ^ 2 / 72 * ((1 / 2) ^ d) ^ 8 := by
    intro c
    rw [abs_det_dyadicJ]
    ring
  have hsum : (∑ c : Fin d → Fin 4,
      |(dyadicJ d c).det| *
        ((((1 / 2) ^ d) ^ 3 * M) * 1 ^ 3 / (6 : ℝ)) ^ 2 * (1 / 2))
      = (Fintype.card (Fin d → Fin 4) : ℝ) *
          (M ^ 2 / 72 * ((1 / 2) ^ d) ^ 8) := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin d → Fin 4) : ℝ) = 4 ^ d := by
    simp [Fintype.card_fun]
  calc
    (∫ y in referenceTriangleSetFin, dyadicP2GlobalError u d y ∂volume)
        ≤ ∑ c : Fin d → Fin 4,
          |(dyadicJ d c).det| *
            ((((1 / 2) ^ d) ^ 3 * M) * 1 ^ 3 / (6 : ℝ)) ^ 2 * (1 / 2) := hbound
    _ = (Fintype.card (Fin d → Fin 4) : ℝ) *
          (M ^ 2 / 72 * ((1 / 2) ^ d) ^ 8) := hsum
    _ = M ^ 2 / 72 * ((1 / 2) ^ d) ^ 6 := by
      rw [hcard]
      have hpow : (4 : ℝ) ^ d * ((1 / 2) ^ d) ^ 8 = ((1 / 2) ^ d) ^ 6 := by
        have hd : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2 : ((1 / 2 : ℝ) ^ d) = ((2 : ℝ) ^ d)⁻¹ := by
          rw [div_pow, one_pow, one_div]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, h2]
        field_simp [hd]
        ring
      calc
        (4 : ℝ) ^ d * (M ^ 2 / 72 * ((1 / 2) ^ d) ^ 8)
            = M ^ 2 / 72 * ((4 : ℝ) ^ d * ((1 / 2) ^ d) ^ 8) := by ring
        _ = M ^ 2 / 72 * ((1 / 2) ^ d) ^ 6 := by rw [hpow]

theorem dyadicP2GlobalError_integral_tendsto_zero
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    {M : ℝ} (hM : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u y‖ ≤ M) :
    Filter.Tendsto (fun d => ∫ y in referenceTriangleSetFin,
      dyadicP2GlobalError u d y ∂volume) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun d : ℕ => M ^ 2 / 72 * ((1 / 2) ^ d) ^ 6)
      Filter.atTop (nhds 0) := by
    have hbase : |((1 / 2 : ℝ) ^ 6)| < 1 := by norm_num
    have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hbase).const_mul (M ^ 2 / 72)
    have hEq : (fun d : ℕ => M ^ 2 / 72 * ((1 / 2) ^ d) ^ 6)
        = fun d : ℕ => M ^ 2 / 72 * ((1 / 2) ^ 6) ^ d := by
      funext d
      congr 1
      rw [← pow_mul, ← pow_mul]
      ring_nf
    rw [hEq]
    simpa using h
  refine squeeze_zero (fun d => ?_)
    (fun d => dyadicP2GlobalError_integral_le_closed u hu hM d) hlim
  exact setIntegral_nonneg referenceTriangleSetFin_measurable
    (fun y hy => by
      unfold dyadicP2GlobalError
      apply Finset.sum_nonneg
      intro c hc
      by_cases hmem : y ∈ dyadicMap d c '' referenceTriangleSetFin
      · simp [Set.indicator, hmem]
        unfold p2TaylorErrorFunction
        positivity
      · simp [Set.indicator, hmem])

theorem dyadicP2GlobalError_integral_tendsto_zero_of_contDiff
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 3 u) :
    Filter.Tendsto (fun d => ∫ y in referenceTriangleSetFin,
      dyadicP2GlobalError u d y ∂volume) Filter.atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_bound_on_referenceTriangle u 3 hu
  exact dyadicP2GlobalError_integral_tendsto_zero u hu hM

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dyadicP2GlobalError_integral_tendsto_zero
