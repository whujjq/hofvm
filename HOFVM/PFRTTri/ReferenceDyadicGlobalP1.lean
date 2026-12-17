/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicTaylor
import HOFVM.PFRTTri.ReferenceSquareP1Error
import HOFVM.PFRTTri.ReferenceFinitePartition

/-!
# Global P1 pressure error on a dyadic mesh

Defines the piecewise global P1 pressure Taylor error as a sum of cell
indicators and identifies its integral over the reference triangle with the
sum of cell-wise errors.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

lemma dyadicCellSet_measurable (n : ℕ) (c : Fin n → Fin 4) :
    MeasurableSet (dyadicMap n c '' referenceTriangleSetFin) := by
  unfold dyadicMap
  exact measurableSet_affineImage_referenceTriangleSetFin (dyadicJ n c) (dyadicV n c)

lemma dyadicCellSet_compact (n : ℕ) (c : Fin n → Fin 4) :
    IsCompact (dyadicMap n c '' referenceTriangleSetFin) := by
  unfold dyadicMap
  exact referenceTriangleSetFin_isCompact.image
    (affineMapFin_continuous (dyadicJ n c) (dyadicV n c))

lemma integrableOn_indicator_dyadicCellSet
    (n : ℕ) (c : Fin n → Fin 4) {e : (Fin 2 → ℝ) → ℝ} (he : Continuous e) :
    IntegrableOn ((dyadicMap n c '' referenceTriangleSetFin).indicator e)
      referenceTriangleSetFin volume := by
  have hsub := dyadicCellSet_subset n c
  have hcompact := dyadicCellSet_compact n c
  have hInt : IntegrableOn e (dyadicMap n c '' referenceTriangleSetFin) volume :=
    he.continuousOn.integrableOn_compact hcompact
  rw [IntegrableOn]
  rw [integrable_indicator_iff (μ := volume.restrict referenceTriangleSetFin)
    (dyadicCellSet_measurable n c)]
  have hrest : (volume.restrict referenceTriangleSetFin).restrict
      (dyadicMap n c '' referenceTriangleSetFin)
      = volume.restrict (dyadicMap n c '' referenceTriangleSetFin) := by
    rw [Measure.restrict_restrict (dyadicCellSet_measurable n c)]
    congr 1
    exact Set.inter_eq_left.mpr hsub
  simpa [IntegrableOn, hrest] using hInt

noncomputable def dyadicP1GlobalError
    (u : (Fin 2 → ℝ) → ℝ) (d : ℕ) : (Fin 2 → ℝ) → ℝ :=
  fun y => ∑ c : Fin d → Fin 4,
    (dyadicMap d c '' referenceTriangleSetFin).indicator
      (p1TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
        (dyadicJ_det_ne_zero d c) u) y

theorem dyadicP1GlobalError_integral_eq_sum
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicP1GlobalError u d y ∂volume)
      = ∑ c : Fin d → Fin 4,
          ∫ y in dyadicMap d c '' referenceTriangleSetFin,
            (p1TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
              (dyadicJ_det_ne_zero d c) u) y ∂volume := by
  unfold dyadicP1GlobalError
  apply setIntegral_piecewise_sum_eq_sum
    (hsub := fun c => dyadicCellSet_subset d c)
    (hmeas := fun c => dyadicCellSet_measurable d c)
    (hint := fun c => integrableOn_indicator_dyadicCellSet d c
      ((continuous_p1TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
        (dyadicJ_det_ne_zero d c) u hu.continuous)))

theorem dyadicP1GlobalError_integral_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    {M : ℝ} (hM : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M)
    (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicP1GlobalError u d y ∂volume)
      ≤ ∑ c : Fin d → Fin 4,
          |(dyadicJ d c).det| *
            ((((1 / 2) ^ d) ^ 2 * M) * 1 ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2) := by
  rw [dyadicP1GlobalError_integral_eq_sum u hu d]
  simpa [p1TaylorErrorFunction, dyadicMap] using
    dyadic_P1_pressure_sum_le u hu hM d

lemma abs_det_dyadicJ (d : ℕ) (c : Fin d → Fin 4) :
    |(dyadicJ d c).det| = ((1 / 2) ^ d) ^ 2 := by
  rw [dyadicJ_eq]
  have hdet : ((((dyadicSign d c * (1 / 2) ^ d) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).det)) =
      (dyadicSign d c * (1 / 2) ^ d) ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    norm_num
  rw [hdet, abs_pow, abs_mul, abs_dyadicSign, one_mul,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d)]

theorem dyadicP1GlobalError_integral_le_closed
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    {M : ℝ} (hM : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M)
    (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicP1GlobalError u d y ∂volume)
      ≤ M ^ 2 / 8 * ((1 / 2) ^ d) ^ 4 := by
  have hbound := dyadicP1GlobalError_integral_le u hu hM d
  have hterm : ∀ c : Fin d → Fin 4,
      |(dyadicJ d c).det| *
        ((((1 / 2) ^ d) ^ 2 * M) * 1 ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2)
        = M ^ 2 / 8 * ((1 / 2) ^ d) ^ 6 := by
    intro c
    rw [abs_det_dyadicJ]
    ring
  have hsum : (∑ c : Fin d → Fin 4,
      |(dyadicJ d c).det| *
        ((((1 / 2) ^ d) ^ 2 * M) * 1 ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2))
      = (Fintype.card (Fin d → Fin 4) : ℝ) * (M ^ 2 / 8 * ((1 / 2) ^ d) ^ 6) := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin d → Fin 4) : ℝ) = 4 ^ d := by
    simp [Fintype.card_fun]
  calc
    (∫ y in referenceTriangleSetFin, dyadicP1GlobalError u d y ∂volume)
        ≤ ∑ c : Fin d → Fin 4,
          |(dyadicJ d c).det| *
            ((((1 / 2) ^ d) ^ 2 * M) * 1 ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2) := hbound
    _ = (Fintype.card (Fin d → Fin 4) : ℝ) *
          (M ^ 2 / 8 * ((1 / 2) ^ d) ^ 6) := hsum
    _ = M ^ 2 / 8 * ((1 / 2) ^ d) ^ 4 := by
      rw [hcard]
      have hpow : (4 : ℝ) ^ d * ((1 / 2) ^ d) ^ 6 = ((1 / 2) ^ d) ^ 4 := by
        have hd : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2 : ((1 / 2 : ℝ) ^ d) = ((2 : ℝ) ^ d)⁻¹ := by
          rw [div_pow, one_pow, one_div]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, h2]
        field_simp [hd]
        ring
      calc
        (4 : ℝ) ^ d * (M ^ 2 / 8 * ((1 / 2) ^ d) ^ 6)
            = M ^ 2 / 8 * ((4 : ℝ) ^ d * ((1 / 2) ^ d) ^ 6) := by ring
        _ = M ^ 2 / 8 * ((1 / 2) ^ d) ^ 4 := by rw [hpow]

theorem dyadicP1GlobalError_integral_tendsto_zero
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    {M : ℝ} (hM : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M) :
    Filter.Tendsto (fun d => ∫ y in referenceTriangleSetFin,
      dyadicP1GlobalError u d y ∂volume) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun d : ℕ => M ^ 2 / 8 * ((1 / 2) ^ d) ^ 4)
      Filter.atTop (nhds 0) := by
    have hbase : |((1 / 2 : ℝ) ^ 4)| < 1 := by norm_num
    have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hbase).const_mul (M ^ 2 / 8)
    have hEq : (fun d : ℕ => M ^ 2 / 8 * ((1 / 2) ^ d) ^ 4)
        = fun d : ℕ => M ^ 2 / 8 * ((1 / 2) ^ 4) ^ d := by
      funext d
      congr 1
      rw [← pow_mul, ← pow_mul]
      ring_nf
    rw [hEq]
    simpa using h
  refine squeeze_zero
    (fun d => ?_)
    (fun d => dyadicP1GlobalError_integral_le_closed u hu hM d)
    hlim
  exact setIntegral_nonneg (referenceTriangleSetFin_measurable)
    (fun y hy => by
      unfold dyadicP1GlobalError
      apply Finset.sum_nonneg
      intro c hc
      by_cases hmem : y ∈ dyadicMap d c '' referenceTriangleSetFin
      · simp [Set.indicator, hmem]
        unfold p1TaylorErrorFunction
        positivity
      · simp [Set.indicator, hmem])

theorem dyadicP1GlobalError_integral_tendsto_zero_of_contDiff
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) :
    Filter.Tendsto (fun d => ∫ y in referenceTriangleSetFin,
      dyadicP1GlobalError u d y ∂volume) Filter.atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_bound_on_referenceTriangle u 2 hu
  exact dyadicP1GlobalError_integral_tendsto_zero u hu hM

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dyadicP1GlobalError_integral_tendsto_zero
#print axioms HOFVM.PFRTTri.dyadicP1GlobalError_integral_le_closed
#print axioms HOFVM.PFRTTri.dyadicP1GlobalError_integral_le
#print axioms HOFVM.PFRTTri.dyadicP1GlobalError_integral_eq_sum
