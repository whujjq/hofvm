/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineRT1Taylor
import HOFVM.PFRTTri.ReferenceAffineRT2Taylor

/-!
# Finite-patch Taylor error bounds for affine Piola RT elements

Summation of the local affine-element approximation bounds over any finite cell
collection.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

theorem finite_patch_RT1_taylor_L2_le {Cell : Type*} [Fintype Cell]
    (u0 u1 : Cell → (Fin 2 → ℝ) → ℝ)
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (hu0 : ∀ c, ContDiff ℝ 2 (u0 c)) (hu1 : ∀ c, ContDiff ℝ 2 (u1 c))
    {M0 M1 h : Cell → ℝ} (hh : ∀ c, 0 ≤ h c)
    (hM0 : ∀ c, ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (u0 c) x‖ ≤ M0 c)
    (hM1 : ∀ c, ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (u1 c) x‖ ≤ M1 c)
    (hdiam : ∀ c, ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h c) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        ∑ j : Fin 2,
          (piolaSmoothFlux (J c) (v c) (u0 c) (u1 c) y j -
            MvPolynomial.eval (fun i : Fin 2 => y i)
              (piolaFlux (J c) (v c) (hdet c)
                (rt1FieldComponent
                  (referenceP1TaylorCoeffR (u0 c) (u1 c))) j)) ^ 2
        ∂volume)
      ≤ ∑ c : Cell,
          |(J c).det| * (1 / (J c).det ^ 2) * matrixNormSq2 (J c) *
            ((M0 c * h c ^ 2 / (2 : ℝ)) ^ 2
              + (M1 c * h c ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2) := by
  apply Finset.sum_le_sum
  intro c hc
  exact affineImage_RT1_taylor_L2_le (u0 c) (u1 c) (J c) (v c) (hdet c)
    (hu0 c) (hu1 c) (hh c) (hM0 c) (hM1 c) (hdiam c)

theorem finite_patch_RT2_taylor_L2_le {Cell : Type*} [Fintype Cell]
    (u0 u1 : Cell → (Fin 2 → ℝ) → ℝ)
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (hu0 : ∀ c, ContDiff ℝ 3 (u0 c)) (hu1 : ∀ c, ContDiff ℝ 3 (u1 c))
    {M0 M1 h : Cell → ℝ} (hh : ∀ c, 0 ≤ h c)
    (hM0 : ∀ c, ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 (u0 c) x‖ ≤ M0 c)
    (hM1 : ∀ c, ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 (u1 c) x‖ ≤ M1 c)
    (hdiam : ∀ c, ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h c) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        ∑ j : Fin 2,
          (piolaSmoothFlux (J c) (v c) (u0 c) (u1 c) y j -
            MvPolynomial.eval (fun i : Fin 2 => y i)
              (piolaFlux (J c) (v c) (hdet c)
                (rt2FieldComponent
                  (referenceP2TaylorCoeffR (u0 c) (u1 c))) j)) ^ 2
        ∂volume)
      ≤ ∑ c : Cell,
          |(J c).det| * (1 / (J c).det ^ 2) * matrixNormSq2 (J c) *
            ((M0 c * h c ^ 3 / (6 : ℝ)) ^ 2
              + (M1 c * h c ^ 3 / (6 : ℝ)) ^ 2) * (1 / 2) := by
  apply Finset.sum_le_sum
  intro c hc
  exact affineImage_RT2_taylor_L2_le (u0 c) (u1 c) (J c) (v c) (hdet c)
    (hu0 c) (hu1 c) (hh c) (hM0 c) (hM1 c) (hdiam c)

theorem finite_patch_P1_pressure_taylor_L2_le {Cell : Type*} [Fintype Cell]
    (u : Cell → (Fin 2 → ℝ) → ℝ)
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (hU : ∀ c, ContDiff ℝ 2 (fun x : Fin 2 → ℝ => u c (affineMapFin (J c) (v c) x)))
    {M h : Cell → ℝ} (hh : ∀ c, 0 ≤ h c)
    (hM : ∀ c, ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (fun z : Fin 2 → ℝ =>
        u c (affineMapFin (J c) (v c) z)) x‖ ≤ M c)
    (hdiam : ∀ c, ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h c) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        (u c y - MvPolynomial.eval (fun j : Fin 2 => y j)
          (piolaPressure (J c) (v c) (hdet c)
            (referenceP1ScalarPoly
              (fun x : Fin 2 → ℝ => u c (affineMapFin (J c) (v c) x))))) ^ 2
        ∂volume)
      ≤ ∑ c : Cell,
          |(J c).det| * (M c * h c ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2) := by
  apply Finset.sum_le_sum
  intro c hc
  exact affineImage_P1_taylor_L2_le (u c) (J c) (v c) (hdet c)
    (hU c) (hh c) (hM c) (hdiam c)

theorem finite_patch_P2_pressure_taylor_L2_le {Cell : Type*} [Fintype Cell]
    (u : Cell → (Fin 2 → ℝ) → ℝ)
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (hU : ∀ c, ContDiff ℝ 3 (fun x : Fin 2 → ℝ => u c (affineMapFin (J c) (v c) x)))
    {M h : Cell → ℝ} (hh : ∀ c, 0 ≤ h c)
    (hM : ∀ c, ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 (fun z : Fin 2 → ℝ =>
        u c (affineMapFin (J c) (v c) z)) x‖ ≤ M c)
    (hdiam : ∀ c, ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h c) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        (u c y - MvPolynomial.eval (fun j : Fin 2 => y j)
          (piolaPressure (J c) (v c) (hdet c)
            (referenceP2ScalarPoly
              (fun x : Fin 2 → ℝ => u c (affineMapFin (J c) (v c) x))))) ^ 2
        ∂volume)
      ≤ ∑ c : Cell,
          |(J c).det| * (M c * h c ^ 3 / (6 : ℝ)) ^ 2 * (1 / 2) := by
  apply Finset.sum_le_sum
  intro c hc
  exact affineImage_P2_taylor_L2_le (u c) (J c) (v c) (hdet c)
    (hU c) (hh c) (hM c) (hdiam c)

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.finite_patch_RT1_taylor_L2_le
#print axioms HOFVM.PFRTTri.finite_patch_RT2_taylor_L2_le
#print axioms HOFVM.PFRTTri.finite_patch_P1_pressure_taylor_L2_le
#print axioms HOFVM.PFRTTri.finite_patch_P2_pressure_taylor_L2_le
