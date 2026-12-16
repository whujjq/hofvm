/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePiolaWeakDivergence
import HOFVM.PFRTTri.ReferenceRT1Taylor
import HOFVM.PFRTTri.ReferenceRT2Taylor

/-!
# First-order Taylor approximation on an affine image element

The reference first-order Taylor polynomial is transported to the physical
affine element by `piolaPressure`, giving the expected actual-L2 error bound.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def referenceP1ScalarPoly (u : (Fin 2 → ℝ) → ℝ) : R2PolyR :=
  MvPolynomial.C (u 0) +
    MvPolynomial.C (fderiv ℝ u 0 basisVec0) * MvPolynomial.X 0 +
    MvPolynomial.C (fderiv ℝ u 0 basisVec1) * MvPolynomial.X 1

theorem eval_referenceP1ScalarPoly
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (fun j : Fin 2 => x j) (referenceP1ScalarPoly u) =
      HOFVM.taylorPolyAt u 1 0 x := by
  rw [taylorPolyAt_one_eq_linear u hu x, fderiv_eq_basis_combination u x]
  simp [referenceP1ScalarPoly]
  ring

theorem affineImage_P1_taylor_L2_le
    (u : (Fin 2 → ℝ) → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0)
    (hU : ContDiff ℝ 2 (fun x : Fin 2 → ℝ => u (affineMapFin J v x)))
    {M h : ℝ} (hh : 0 ≤ h)
    (hM : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (fun z : Fin 2 → ℝ => u (affineMapFin J v z)) x‖ ≤ M)
    (hdiam : ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      (u y - MvPolynomial.eval (fun j : Fin 2 => y j)
        (piolaPressure J v hdet
          (referenceP1ScalarPoly
            (fun x : Fin 2 → ℝ => u (affineMapFin J v x))))) ^ 2 ∂volume)
      ≤ |J.det| * (M * h ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2) := by
  let U : (Fin 2 → ℝ) → ℝ := fun x => u (affineMapFin J v x)
  let P : R2PolyR := piolaPressure J v hdet (referenceP1ScalarPoly U)
  have hcov := affine_change_of_variables J v hdet
    (fun y : Fin 2 → ℝ =>
      (u y - MvPolynomial.eval (fun j : Fin 2 => y j) P) ^ 2)
  rw [hcov]
  have hcong : ∀ x ∈ referenceTriangleSetFin,
      |J.det| •
        (u (affineMapFin J v x) -
          MvPolynomial.eval (fun j : Fin 2 => affineMapFin J v x j) P) ^ 2
        = |J.det| *
          (U x - HOFVM.taylorPolyAt U 1 0 x) ^ 2 := by
    intro x hx
    have hpe : MvPolynomial.eval
        (fun j : Fin 2 => affineMapFin J v x j) P =
        HOFVM.taylorPolyAt U 1 0 x := by
      dsimp [P]
      have hp := eval_piolaPressure J v x hdet
        (referenceP1ScalarPoly U)
      rw [hp]
      apply eval_referenceP1ScalarPoly
      simpa [U] using hU
    rw [hpe]
    simp [U, smul_eq_mul]
  have hInt : (∫ x in referenceTriangleSetFin,
      |J.det| •
        (u (affineMapFin J v x) -
          MvPolynomial.eval (fun j : Fin 2 => affineMapFin J v x j) P) ^ 2 ∂volume)
      = ∫ x in referenceTriangleSetFin,
          |J.det| * (U x - HOFVM.taylorPolyAt U 1 0 x) ^ 2 ∂volume := by
    exact setIntegral_congr_fun referenceTriangleSetFin_measurable hcong
  rw [hInt, integral_const_mul]
  have hU' : ContDiff ℝ (1 + 1) U := by
    have hU2 : ContDiff ℝ 2 U := by simpa [U] using hU
    exact hU2.of_le (by norm_num)
  have hM' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ (1 + 1) U x‖ ≤ M := by
    intro x hx
    simpa [U, Nat.reduceAdd] using hM x hx
  have hbound := referenceTriangle_taylor_remainder_L2_le U 1 hU' hh hM' hdiam
  calc
    |J.det| * (∫ x in referenceTriangleSetFin,
        (U x - HOFVM.taylorPolyAt U 1 0 x) ^ 2 ∂volume)
        ≤ |J.det| * ((M * h ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2)) := by
      exact mul_le_mul_of_nonneg_left
        (by simpa [Nat.factorial, Nat.reduceAdd] using hbound) (abs_nonneg _)
    _ = |J.det| * (M * h ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2) := by ring

noncomputable def referenceP2ScalarPoly (u : (Fin 2 → ℝ) → ℝ) : R2PolyR :=
  MvPolynomial.C (u 0) +
    MvPolynomial.C (fderiv ℝ u 0 basisVec0) * MvPolynomial.X 0 +
    MvPolynomial.C (fderiv ℝ u 0 basisVec1) * MvPolynomial.X 1 +
    MvPolynomial.C ((1 / 2 : ℝ) * d2at u basisVec0 basisVec0) *
      MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C ((1 / 2 : ℝ) *
      (d2at u basisVec0 basisVec1 + d2at u basisVec1 basisVec0)) *
      (MvPolynomial.X 0 * MvPolynomial.X 1) +
    MvPolynomial.C ((1 / 2 : ℝ) * d2at u basisVec1 basisVec1) *
      MvPolynomial.X 1 ^ 2

theorem eval_referenceP2ScalarPoly
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (fun j : Fin 2 => x j) (referenceP2ScalarPoly u) =
      HOFVM.taylorPolyAt u 2 0 x := by
  rw [taylorPolyAt_two_eq_quadratic u hu x,
    fderiv_eq_basis_combination u x, hessian_expand_basis u x]
  simp [referenceP2ScalarPoly]
  ring

theorem affineImage_P2_taylor_L2_le
    (u : (Fin 2 → ℝ) → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0)
    (hU : ContDiff ℝ 3 (fun x : Fin 2 → ℝ => u (affineMapFin J v x)))
    {M h : ℝ} (hh : 0 ≤ h)
    (hM : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 (fun z : Fin 2 → ℝ => u (affineMapFin J v z)) x‖ ≤ M)
    (hdiam : ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      (u y - MvPolynomial.eval (fun j : Fin 2 => y j)
        (piolaPressure J v hdet
          (referenceP2ScalarPoly
            (fun x : Fin 2 → ℝ => u (affineMapFin J v x))))) ^ 2 ∂volume)
      ≤ |J.det| * (M * h ^ 3 / (6 : ℝ)) ^ 2 * (1 / 2) := by
  let U : (Fin 2 → ℝ) → ℝ := fun x => u (affineMapFin J v x)
  let P : R2PolyR := piolaPressure J v hdet (referenceP2ScalarPoly U)
  have hcov := affine_change_of_variables J v hdet
    (fun y : Fin 2 → ℝ =>
      (u y - MvPolynomial.eval (fun j : Fin 2 => y j) P) ^ 2)
  rw [hcov]
  have hcong : ∀ x ∈ referenceTriangleSetFin,
      |J.det| •
        (u (affineMapFin J v x) -
          MvPolynomial.eval (fun j : Fin 2 => affineMapFin J v x j) P) ^ 2
        = |J.det| *
          (U x - HOFVM.taylorPolyAt U 2 0 x) ^ 2 := by
    intro x hx
    have hpe : MvPolynomial.eval
        (fun j : Fin 2 => affineMapFin J v x j) P =
        HOFVM.taylorPolyAt U 2 0 x := by
      dsimp [P]
      have hp := eval_piolaPressure J v x hdet (referenceP2ScalarPoly U)
      rw [hp]
      apply eval_referenceP2ScalarPoly
      have hU2 : ContDiff ℝ 2 U := by
        have hU3 : ContDiff ℝ 3 U := by simpa [U] using hU
        exact hU3.of_le (by norm_num)
      simpa [U] using hU2
    rw [hpe]
    simp [U, smul_eq_mul]
  have hInt : (∫ x in referenceTriangleSetFin,
      |J.det| •
        (u (affineMapFin J v x) -
          MvPolynomial.eval (fun j : Fin 2 => affineMapFin J v x j) P) ^ 2 ∂volume)
      = ∫ x in referenceTriangleSetFin,
          |J.det| * (U x - HOFVM.taylorPolyAt U 2 0 x) ^ 2 ∂volume := by
    exact setIntegral_congr_fun referenceTriangleSetFin_measurable hcong
  rw [hInt, integral_const_mul]
  have hU' : ContDiff ℝ (2 + 1) U := by
    have hU3 : ContDiff ℝ 3 U := by simpa [U] using hU
    exact hU3.of_le (by norm_num)
  have hM' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ (2 + 1) U x‖ ≤ M := by
    intro x hx
    have h3 := hM x hx
    simpa [U] using h3
  have hbound := referenceTriangle_taylor_remainder_L2_le U 2 hU' hh hM' hdiam
  calc
    |J.det| * (∫ x in referenceTriangleSetFin,
        (U x - HOFVM.taylorPolyAt U 2 0 x) ^ 2 ∂volume)
        ≤ |J.det| * ((M * h ^ 3 / (6 : ℝ)) ^ 2 * (1 / 2)) := by
      exact mul_le_mul_of_nonneg_left
        (by simpa [Nat.factorial, Nat.reduceAdd] using hbound) (abs_nonneg _)
    _ = |J.det| * (M * h ^ 3 / (6 : ℝ)) ^ 2 * (1 / 2) := by ring

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.affineImage_P1_taylor_L2_le
#print axioms HOFVM.PFRTTri.affineImage_P2_taylor_L2_le
