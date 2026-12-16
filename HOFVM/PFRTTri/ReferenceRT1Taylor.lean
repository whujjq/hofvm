/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceTaylorTriangle
import HOFVM.PFRTTri.ReferenceReproductionNorms

/-!
# First-order Taylor approximation by a reference RT1 field

For a smooth vector field on the reference triangle, its first-order Taylor
polynomial is represented exactly by an `RT_1` coefficient vector.  Hence the
actual L2 Taylor remainder bounds give an L2 approximation bound for this
`RT_1` field.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def basisVec0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
noncomputable def basisVec1 : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0

theorem basis_e0_add_e1 (x : Fin 2 → ℝ) :
    x = x 0 • basisVec0 + x 1 • basisVec1 := by
  funext i
  fin_cases i <;> simp [basisVec0, basisVec1]

theorem fderiv_eq_basis_combination
    (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    fderiv ℝ u 0 x =
      x 0 * fderiv ℝ u 0 basisVec0 + x 1 * fderiv ℝ u 0 basisVec1 := by
  rw [basis_e0_add_e1 x]
  simp [basisVec0, basisVec1, map_add, map_smul, smul_eq_mul]

noncomputable def referenceP1TaylorCoeffR
    (u0 u1 : (Fin 2 → ℝ) → ℝ) : Fin 8 → ℝ :=
  referenceP1CoeffR (u0 0)
    (fderiv ℝ u0 0 basisVec0) (fderiv ℝ u0 0 basisVec1)
    (u1 0) (fderiv ℝ u1 0 basisVec0) (fderiv ℝ u1 0 basisVec1)

theorem eval_rt1Field_referenceP1TaylorCoeffR
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (fun j : Fin 2 => x j)
      (rt1Field (referenceP1TaylorCoeffR u0 u1)).1 =
      HOFVM.taylorPolyAt u0 1 0 x := by
  unfold referenceP1TaylorCoeffR
  rw [rt1Field_referenceP1VectorR]
  simp [referenceP1VectorR]
  rw [taylorPolyAt_one_eq_linear u0 hu0 x,
    fderiv_eq_basis_combination u0 x]
  ring

theorem eval_rt1Field_referenceP1TaylorCoeffR_snd
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu1 : ContDiff ℝ 2 u1) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (fun j : Fin 2 => x j)
      (rt1Field (referenceP1TaylorCoeffR u0 u1)).2 =
      HOFVM.taylorPolyAt u1 1 0 x := by
  unfold referenceP1TaylorCoeffR
  rw [rt1Field_referenceP1VectorR]
  simp [referenceP1VectorR]
  rw [taylorPolyAt_one_eq_linear u1 hu1 x,
    fderiv_eq_basis_combination u1 x]
  ring

theorem referenceP1_taylor_L2_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ) {M0 M1 h : ℝ}
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1) (hh : 0 ≤ h)
    (hM0 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 u0 x‖ ≤ M0)
    (hM1 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 u1 x‖ ≤ M1)
    (hdiam : ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h) :
    (∫ x in referenceTriangleSetFin,
      (u0 x - MvPolynomial.eval (fun j : Fin 2 => x j)
        (rt1Field (referenceP1TaylorCoeffR u0 u1)).1) ^ 2
        + (u1 x - MvPolynomial.eval (fun j : Fin 2 => x j)
          (rt1Field (referenceP1TaylorCoeffR u0 u1)).2) ^ 2 ∂volume)
      ≤ ((M0 * h ^ 2 / (2 : ℝ)) ^ 2
        + (M1 * h ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2) := by
  have h := referenceTriangle_vecTaylor_remainder_L2_le u0 u1 1
    hu0 hu1 hh hM0 hM1 hdiam
  have hEq : ∀ x ∈ referenceTriangleSetFin,
      (u0 x - HOFVM.taylorPolyAt u0 1 0 x) ^ 2
        + (u1 x - HOFVM.taylorPolyAt u1 1 0 x) ^ 2 =
      (u0 x - MvPolynomial.eval (fun j : Fin 2 => x j)
        (rt1Field (referenceP1TaylorCoeffR u0 u1)).1) ^ 2
        + (u1 x - MvPolynomial.eval (fun j : Fin 2 => x j)
          (rt1Field (referenceP1TaylorCoeffR u0 u1)).2) ^ 2 := by
    intro x hx
    rw [eval_rt1Field_referenceP1TaylorCoeffR u0 u1 hu0 x,
      eval_rt1Field_referenceP1TaylorCoeffR_snd u0 u1 hu1 x]
  have hInt : (∫ x in referenceTriangleSetFin,
      (u0 x - HOFVM.taylorPolyAt u0 1 0 x) ^ 2
        + (u1 x - HOFVM.taylorPolyAt u1 1 0 x) ^ 2 ∂volume) =
      (∫ x in referenceTriangleSetFin,
        (u0 x - MvPolynomial.eval (fun j : Fin 2 => x j)
          (rt1Field (referenceP1TaylorCoeffR u0 u1)).1) ^ 2
          + (u1 x - MvPolynomial.eval (fun j : Fin 2 => x j)
            (rt1Field (referenceP1TaylorCoeffR u0 u1)).2) ^ 2 ∂volume) := by
    exact setIntegral_congr_fun referenceTriangleSetFin_measurable hEq
  rw [← hInt]
  simpa [Nat.factorial] using h

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referenceP1_taylor_L2_le
