/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceMonomialMass3Bridge
import HOFVM.PFRTTri.ReferenceRT2Energy
import HOFVM.PFRTTri.ReferenceAffineChange

/-!
# Measure-level `r=2` reference energy

The ten-dimensional degree-3 scalar Gram bridge is used to identify the `r=2`
constant-tensor reference energy with the actual two-dimensional Lebesgue
integral on the reference triangle.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

lemma dot_monomialMassMatrix3_sq (d : Fin 10 → ℝ) :
    dotProduct d (monomialMassMatrix3.mulVec d) =
      triIntegralR (scalarPoly3 d * scalarPoly3 d) := by
  rw [triIntegralR_scalarPoly3_sq,
    scalarMomentMatrix3_eq_monomialMassMatrix3]

lemma dot_monomialMassMatrix3_mul (d e : Fin 10 → ℝ) :
    dotProduct d (monomialMassMatrix3.mulVec e) =
      triIntegralR (scalarPoly3 d * scalarPoly3 e) := by
  rw [triIntegralR_scalarPoly3_mul, scalarMomentMatrix3_eq_monomialMassMatrix3]
  simp [Matrix.mulVec_apply_eq_sum, dotProduct, Finset.mul_sum,
    mul_assoc, mul_comm]

theorem rt2Energy_eq_fin_integral (a b c : ℝ) (v : Fin 15 → ℝ) :
    rt2Energy a b c v =
      ∫ x in referenceTriangleSetFin,
        (a * (MvPolynomial.eval (fun j : Fin 2 => x j)
            (scalarPoly3 (rt2XVec v))) ^ 2
          + (2 * b) *
            (MvPolynomial.eval (fun j : Fin 2 => x j)
              (scalarPoly3 (rt2XVec v))) *
            (MvPolynomial.eval (fun j : Fin 2 => x j)
              (scalarPoly3 (rt2YVec v)))
          + c * (MvPolynomial.eval (fun j : Fin 2 => x j)
              (scalarPoly3 (rt2YVec v))) ^ 2) ∂volume := by
  let d0 := rt2XVec v
  let d1 := rt2YVec v
  let p : R2PolyR :=
    a • (scalarPoly3 d0 * scalarPoly3 d0)
      + (2 * b) • (scalarPoly3 d0 * scalarPoly3 d1)
      + c • (scalarPoly3 d1 * scalarPoly3 d1)
  have hxy : dotProduct d1 (monomialMassMatrix3.mulVec d0) =
      triIntegralR (scalarPoly3 d0 * scalarPoly3 d1) := by
    rw [dot_monomialMassMatrix3_mul d1 d0, mul_comm]
  have hp : rt2Energy a b c v = triIntegralR p := by
    unfold rt2Energy
    change a * dotProduct d0 (monomialMassMatrix3.mulVec d0)
      + b * (dotProduct d0 (monomialMassMatrix3.mulVec d1)
        + dotProduct d1 (monomialMassMatrix3.mulVec d0))
      + c * dotProduct d1 (monomialMassMatrix3.mulVec d1) = triIntegralR p
    rw [dot_monomialMassMatrix3_sq, dot_monomialMassMatrix3_mul,
      hxy, dot_monomialMassMatrix3_sq]
    dsimp [p]
    rw [triIntegralR_add, triIntegralR_add,
      triIntegralR_smul, triIntegralR_smul, triIntegralR_smul]
    ring
  rw [hp, ← eval_integral_referenceTriangleSetFin p]
  apply setIntegral_congr_fun referenceTriangleSetFin_measurable
  intro x hx
  dsimp [p]
  simp [MvPolynomial.eval_add, MvPolynomial.eval_mul]
  ring

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt2Energy_eq_fin_integral
