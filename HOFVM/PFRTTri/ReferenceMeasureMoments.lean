/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceLebesgueTriangle
import HOFVM.PFRTTri.ReferenceRT2PolynomialMoments

/-!
# Measure-level reference interior moments

The polynomial test functions `1,x,y` are represented by polynomials, so the
two-dimensional Lebesgue integral of a polynomial times a test function is
identified with the corresponding `triIntegralR`.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

theorem interiorMoment_volume_eval (p : R2PolyR) (i : Fin 3) :
    (∫ z in referenceTriangleSet,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2) p)
        * interiorTest i z.1 z.2 ∂volume)
      = triIntegralR (p * interiorTestPoly i) := by
  have h := eval_integral_referenceTriangleSet_volume (p * interiorTestPoly i)
  have hfun : (fun z : ℝ × ℝ =>
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (p * interiorTestPoly i)) =
      fun z : ℝ × ℝ =>
        (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2) p)
          * interiorTest i z.1 z.2 := by
    funext z
    rw [MvPolynomial.eval_mul, eval_interiorTestPoly]
  rwa [hfun] at h

theorem actualInteriorMomentRT2_volume_eq_cast
    (comp : Fin 2) (i : Fin 3) (q : VecPoly) :
    (∫ z in referenceTriangleSet,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (mapRatToReal (if comp = 0 then q.1 else q.2)))
        * interiorTest i z.1 z.2 ∂volume)
      = ((interiorMomentRT2 comp i q : ℚ) : ℝ) := by
  let p : R2PolyR := mapRatToReal (if comp = 0 then q.1 else q.2)
  have hvol : (∫ z in referenceTriangleSet,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2) p)
        * interiorTest i z.1 z.2 ∂volume)
      = triIntegralR (p * interiorTestPoly i) :=
    interiorMoment_volume_eval p i
  have hiter : (∫ x in (0 : ℝ)..1,
      ∫ y in (0 : ℝ)..(1 - x),
        (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y) p)
          * interiorTest i x y ∂volume ∂volume)
      = triIntegralR (p * interiorTestPoly i) := by
    have hprod : (∫ x in (0 : ℝ)..1,
        ∫ y in (0 : ℝ)..(1 - x),
          (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y) p)
            * interiorTest i x y ∂volume ∂volume)
        = iteratedEvalIntegral (p * interiorTestPoly i) := by
      unfold iteratedEvalIntegral
      apply intervalIntegral.integral_congr
      intro x hx
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      rw [MvPolynomial.eval_mul, eval_interiorTestPoly]
    rw [hprod, iteratedEvalIntegral_eq]
  rw [interiorMomentRT2_cast_eq_actual comp i q]
  unfold actualInteriorMomentRT2
  exact hvol.trans hiter.symm

theorem actualInteriorMoment_volume_eq_cast
    (comp : Fin 2) (q : VecPoly) :
    (∫ z in referenceTriangleSet,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (mapRatToReal (if comp = 0 then q.1 else q.2)))
        * interiorTest 0 z.1 z.2 ∂volume)
      = ((interiorMoment comp q : ℚ) : ℝ) := by
  have h := actualInteriorMomentRT2_volume_eq_cast comp 0 q
  have hw : interiorWeightRT2 (0 : Fin 3) = monomialIntegral := by
    funext s
    simp [interiorWeightRT2]
  have heq : interiorMomentRT2 comp 0 q = interiorMoment comp q := by
    by_cases hc : comp = 0 <;>
      simp [interiorMomentRT2, interiorMoment, hw, hc]
  simpa [heq] using h

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.interiorMoment_volume_eval
#print axioms HOFVM.PFRTTri.actualInteriorMomentRT2_volume_eq_cast
#print axioms HOFVM.PFRTTri.actualInteriorMoment_volume_eq_cast
