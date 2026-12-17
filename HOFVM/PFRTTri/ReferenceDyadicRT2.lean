/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicRT1
import HOFVM.PFRTTri.ReferenceAffineRT2Taylor
import HOFVM.PFRTTri.ReferenceSquareRT2Error

/-!
# Global dyadic RT2 flux convergence
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

lemma continuous_rt2TaylorErrorFunction_dyadic
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    (d : ℕ) (c : Fin d → Fin 4) :
    Continuous (rt2TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
      (dyadicJ_det_ne_zero d c)
      (dyadicRT1RefField u0 d c) (dyadicRT1RefField u1 d c)) := by
  apply continuous_rt2TaylorErrorFunction
  intro j
  have hscale := dyadicCellScale_ne_zero d c
  have hJ := dyadicJ_eq d c
  have hc0 : Continuous (dyadicRT1RefField u0 d c) :=
    (contDiff_translatedReferenceField hu0 (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d)).continuous
  have hc1 : Continuous (dyadicRT1RefField u1 d c) :=
    (contDiff_translatedReferenceField hu1 (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d)).continuous
  rw [hJ]
  exact continuous_piolaSmoothFlux_scalar
    (dyadicSign d c * (1 / 2) ^ d) hscale (dyadicV d c)
    _ _ hc0 hc1 j

theorem dyadic_RT2_flux_sum_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u0 y‖ ≤ M0)
    (hM1 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u1 y‖ ≤ M1)
    (d : ℕ) :
    (∑ c : Fin d → Fin 4,
      ∫ y in dyadicMap d c '' referenceTriangleSetFin,
        rt2TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
          (dyadicJ_det_ne_zero d c)
          (dyadicRT1RefField u0 d c) (dyadicRT1RefField u1 d c) y ∂volume)
    ≤ ∑ c : Fin d → Fin 4,
        (matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det|) *
          (((((1 / 2) ^ d) ^ 4 * M0) * 1 ^ 3 / (6 : ℝ)) ^ 2
            + ((((1 / 2) ^ d) ^ 4 * M1) * 1 ^ 3 / (6 : ℝ)) ^ 2) * (1 / 2) := by
  apply Finset.sum_le_sum
  intro c hc
  have hU0 : ContDiff ℝ 3 (dyadicRT1RefField u0 d c) :=
    contDiff_translatedReferenceField hu0 (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d)
  have hU1 : ContDiff ℝ 3 (dyadicRT1RefField u1 d c) :=
    contDiff_translatedReferenceField hu1 (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d)
  have hh0 : (0 : ℝ) ≤ 1 := by norm_num
  have hbound := affineImage_RT2_taylor_L2_le_simplified
    (dyadicRT1RefField u0 d c) (dyadicRT1RefField u1 d c)
    (dyadicJ d c) (dyadicV d c) (dyadicJ_det_ne_zero d c)
    hU0 hU1 (hh := hh0)
    (hM0 := fun x hx => by
      have hmem : dyadicV d c + (dyadicSign d c * (1 / 2) ^ d) • x ∈
          referenceTriangleSetFin := by
        have hF : dyadicMap d c x =
            dyadicV d c + (dyadicSign d c * (1 / 2) ^ d) • x := by
          rw [dyadicMap_eq_scalar, affineMapFin_scalar_apply]
        rw [← hF]
        exact dyadicCellSet_subset d c ⟨x, hx, rfl⟩
      have h := norm_iteratedFDeriv_translatedReferenceField_abs_le_on
        u0 3 hu0 hM0 (dyadicV d c) x
        (dyadicSign d c * (1 / 2) ^ d) hmem
      rw [abs_dyadicCellScale] at h
      simpa [dyadicRT1RefField] using h)
    (hM1 := fun x hx => by
      have hmem : dyadicV d c + (dyadicSign d c * (1 / 2) ^ d) • x ∈
          referenceTriangleSetFin := by
        have hF : dyadicMap d c x =
            dyadicV d c + (dyadicSign d c * (1 / 2) ^ d) • x := by
          rw [dyadicMap_eq_scalar, affineMapFin_scalar_apply]
        rw [← hF]
        exact dyadicCellSet_subset d c ⟨x, hx, rfl⟩
      have h := norm_iteratedFDeriv_translatedReferenceField_abs_le_on
        u1 3 hu1 hM1 (dyadicV d c) x
        (dyadicSign d c * (1 / 2) ^ d) hmem
      rw [abs_dyadicCellScale] at h
      simpa [dyadicRT1RefField] using h)
    (hdiam := fun x hx => by
      simpa using referenceTriangleSetFin_norm_le_one x hx)
  simpa [rt2TaylorErrorFunction, dyadicMap] using hbound

noncomputable def dyadicRT2GlobalError
    (u0 u1 : (Fin 2 → ℝ) → ℝ) (d : ℕ) : (Fin 2 → ℝ) → ℝ :=
  fun y => ∑ c : Fin d → Fin 4,
    (dyadicMap d c '' referenceTriangleSetFin).indicator
      (rt2TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
        (dyadicJ_det_ne_zero d c)
        (dyadicRT1RefField u0 d c) (dyadicRT1RefField u1 d c)) y

theorem dyadicRT2GlobalError_integral_eq_sum
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1) (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicRT2GlobalError u0 u1 d y ∂volume)
      = ∑ c : Fin d → Fin 4,
          ∫ y in dyadicMap d c '' referenceTriangleSetFin,
            (rt2TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
              (dyadicJ_det_ne_zero d c)
              (dyadicRT1RefField u0 d c) (dyadicRT1RefField u1 d c)) y ∂volume := by
  unfold dyadicRT2GlobalError
  apply setIntegral_piecewise_sum_eq_sum
    (hsub := fun c => dyadicCellSet_subset d c)
    (hmeas := fun c => dyadicCellSet_measurable d c)
    (hint := fun c => integrableOn_indicator_dyadicCellSet d c
      (continuous_rt2TaylorErrorFunction_dyadic u0 u1 hu0 hu1 d c))

theorem dyadicRT2GlobalError_integral_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u0 y‖ ≤ M0)
    (hM1 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u1 y‖ ≤ M1)
    (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicRT2GlobalError u0 u1 d y ∂volume)
      ≤ ∑ c : Fin d → Fin 4,
          (matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det|) *
            (((((1 / 2) ^ d) ^ 4 * M0) * 1 ^ 3 / (6 : ℝ)) ^ 2
              + ((((1 / 2) ^ d) ^ 4 * M1) * 1 ^ 3 / (6 : ℝ)) ^ 2) * (1 / 2) := by
  rw [dyadicRT2GlobalError_integral_eq_sum u0 u1 hu0 hu1 d]
  exact dyadic_RT2_flux_sum_le u0 u1 hu0 hu1 hM0 hM1 d

theorem dyadicRT2GlobalError_integral_le_closed
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u0 y‖ ≤ M0)
    (hM1 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u1 y‖ ≤ M1)
    (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicRT2GlobalError u0 u1 d y ∂volume)
      ≤ (M0 ^ 2 + M1 ^ 2) / 36 * ((1 / 2) ^ d) ^ 6 := by
  have hbound := dyadicRT2GlobalError_integral_le u0 u1 hu0 hu1 hM0 hM1 d
  have hterm : ∀ c : Fin d → Fin 4,
      (matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det|) *
        (((((1 / 2) ^ d) ^ 4 * M0) * 1 ^ 3 / (6 : ℝ)) ^ 2
          + ((((1 / 2) ^ d) ^ 4 * M1) * 1 ^ 3 / (6 : ℝ)) ^ 2) * (1 / 2)
        = (M0 ^ 2 + M1 ^ 2) / 36 * ((1 / 2) ^ d) ^ 8 := by
    intro c
    rw [matrixNormSq2_dyadicJ_div_abs_det]
    ring
  have hsum : (∑ c : Fin d → Fin 4,
      (matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det|) *
        (((((1 / 2) ^ d) ^ 4 * M0) * 1 ^ 3 / (6 : ℝ)) ^ 2
          + ((((1 / 2) ^ d) ^ 4 * M1) * 1 ^ 3 / (6 : ℝ)) ^ 2) * (1 / 2))
      = (Fintype.card (Fin d → Fin 4) : ℝ) *
          ((M0 ^ 2 + M1 ^ 2) / 36 * ((1 / 2) ^ d) ^ 8) := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin d → Fin 4) : ℝ) = 4 ^ d := by
    simp [Fintype.card_fun]
  calc
    (∫ y in referenceTriangleSetFin, dyadicRT2GlobalError u0 u1 d y ∂volume)
        ≤ ∑ c : Fin d → Fin 4,
          (matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det|) *
            (((((1 / 2) ^ d) ^ 4 * M0) * 1 ^ 3 / (6 : ℝ)) ^ 2
              + ((((1 / 2) ^ d) ^ 4 * M1) * 1 ^ 3 / (6 : ℝ)) ^ 2) * (1 / 2) := hbound
    _ = (Fintype.card (Fin d → Fin 4) : ℝ) *
          ((M0 ^ 2 + M1 ^ 2) / 36 * ((1 / 2) ^ d) ^ 8) := hsum
    _ = (M0 ^ 2 + M1 ^ 2) / 36 * ((1 / 2) ^ d) ^ 6 := by
      rw [hcard]
      have hpow : (4 : ℝ) ^ d * ((1 / 2) ^ d) ^ 8 = ((1 / 2) ^ d) ^ 6 := by
        have hd : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2 : ((1 / 2 : ℝ) ^ d) = ((2 : ℝ) ^ d)⁻¹ := by
          rw [div_pow, one_pow, one_div]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, h2]
        field_simp [hd]
        ring
      calc
        (4 : ℝ) ^ d * ((M0 ^ 2 + M1 ^ 2) / 36 * ((1 / 2) ^ d) ^ 8)
            = (M0 ^ 2 + M1 ^ 2) / 36 *
              ((4 : ℝ) ^ d * ((1 / 2) ^ d) ^ 8) := by ring
        _ = (M0 ^ 2 + M1 ^ 2) / 36 * ((1 / 2) ^ d) ^ 6 := by rw [hpow]

theorem dyadicRT2GlobalError_integral_tendsto_zero
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u0 y‖ ≤ M0)
    (hM1 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u1 y‖ ≤ M1) :
    Filter.Tendsto (fun d => ∫ y in referenceTriangleSetFin,
      dyadicRT2GlobalError u0 u1 d y ∂volume) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun d : ℕ =>
      (M0 ^ 2 + M1 ^ 2) / 36 * ((1 / 2) ^ d) ^ 6) Filter.atTop (nhds 0) := by
    have hbase : |((1 / 2 : ℝ) ^ 6)| < 1 := by norm_num
    have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hbase).const_mul
      ((M0 ^ 2 + M1 ^ 2) / 36)
    have hEq : (fun d : ℕ => (M0 ^ 2 + M1 ^ 2) / 36 * ((1 / 2) ^ d) ^ 6)
        = fun d : ℕ => (M0 ^ 2 + M1 ^ 2) / 36 * ((1 / 2) ^ 6) ^ d := by
      funext d
      congr 1
      rw [← pow_mul, ← pow_mul]
      ring_nf
    rw [hEq]
    simpa using h
  refine squeeze_zero (fun d => ?_)
    (fun d => dyadicRT2GlobalError_integral_le_closed u0 u1 hu0 hu1 hM0 hM1 d) hlim
  exact setIntegral_nonneg referenceTriangleSetFin_measurable
    (fun y hy => by
      unfold dyadicRT2GlobalError
      apply Finset.sum_nonneg
      intro c hc
      by_cases hmem : y ∈ dyadicMap d c '' referenceTriangleSetFin
      · simp [Set.indicator, hmem]
        unfold rt2TaylorErrorFunction
        positivity
      · simp [Set.indicator, hmem])

theorem dyadicRT2GlobalError_integral_tendsto_zero_of_contDiff
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1) :
    Filter.Tendsto (fun d => ∫ y in referenceTriangleSetFin,
      dyadicRT2GlobalError u0 u1 d y ∂volume) Filter.atTop (nhds 0) := by
  obtain ⟨M0, hM0⟩ := exists_norm_iteratedFDeriv_bound_on_referenceTriangle u0 3 hu0
  obtain ⟨M1, hM1⟩ := exists_norm_iteratedFDeriv_bound_on_referenceTriangle u1 3 hu1
  exact dyadicRT2GlobalError_integral_tendsto_zero u0 u1 hu0 hu1 hM0 hM1

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dyadicRT2GlobalError_integral_tendsto_zero
