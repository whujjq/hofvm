/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineChange
import HOFVM.PFRTTri.ReferenceMonomialMass3Bridge

/-!
# Lebesgue measure of the reference triangle

The real-valued Lebesgue measure of the reference triangle is `1/2`.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped ENNReal

theorem volume_referenceTriangleSetFin_real :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      referenceTriangleSetFin = 1 / 2 := by
  have h := eval_integral_referenceTriangleSetFin (1 : R2PolyR)
  have hfun : (fun x : Fin 2 → ℝ =>
      MvPolynomial.eval (fun j : Fin 2 => x j) (1 : R2PolyR)) =
      fun _ : Fin 2 → ℝ => (1 : ℝ) := by
    funext x
    simp
  rw [hfun, setIntegral_const, triIntegralR_one] at h
  simpa using h

theorem volume_referenceTriangleSetFin_lt_top :
    (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      referenceTriangleSetFin < ∞ := by
  by_contra h
  have htop : (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      referenceTriangleSetFin = ⊤ :=
    le_antisymm le_top (le_of_not_gt h)
  have hvol' : ((MeasureTheory.volume : Measure (Fin 2 → ℝ))
      referenceTriangleSetFin).toReal = 1 / 2 := by
    simpa [Measure.real] using volume_referenceTriangleSetFin_real
  rw [htop, ENNReal.toReal_top] at hvol'
  norm_num at hvol'

theorem volume_affineImage_referenceTriangleSetFin_real
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0) :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      (affineMapFin J v '' referenceTriangleSetFin)
      = |J.det| * (1 / 2) := by
  have h := affine_change_of_variables J v hdet
    (fun _ : Fin 2 → ℝ => (1 : ℝ))
  have hleft : (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      (1 : ℝ) ∂volume)
      = Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
        (affineMapFin J v '' referenceTriangleSetFin) := by
    rw [setIntegral_const]
    simp
  have hright : (∫ x in referenceTriangleSetFin,
      |J.det| • (1 : ℝ) ∂volume)
      = |J.det| * (1 / 2) := by
    rw [setIntegral_const, volume_referenceTriangleSetFin_real]
    simp [smul_eq_mul]
    ring
  rw [hleft, hright] at h
  exact h

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.volume_referenceTriangleSetFin_real
#print axioms HOFVM.PFRTTri.volume_referenceTriangleSetFin_lt_top
#print axioms HOFVM.PFRTTri.volume_affineImage_referenceTriangleSetFin_real
