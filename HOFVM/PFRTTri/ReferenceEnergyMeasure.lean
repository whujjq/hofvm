/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceLebesgueTriangle
import HOFVM.PFRTTri.ReferenceTensorEnergy

/-!
# Measure-level reference energy

The constant-tensor `r=1` reference energy is identified with the actual
two-dimensional Lebesgue integral of the corresponding quadratic polynomial
expression on the reference triangle.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

theorem scalarBilin_eq_volume_integral (d e : Fin 6 → ℝ) :
    scalarBilin d e =
      ∫ z in referenceTriangleSet,
        (MvPolynomial.eval
            (fun j : Fin 2 => if j = 0 then z.1 else z.2)
            (scalarPoly d)) *
          (MvPolynomial.eval
            (fun j : Fin 2 => if j = 0 then z.1 else z.2)
            (scalarPoly e)) ∂volume := by
  rw [scalarBilin,
    ← eval_integral_referenceTriangleSet_volume (scalarPoly d * scalarPoly e)]
  congr 1
  funext z
  simp [MvPolynomial.eval_mul]

theorem rt1Energy_eq_volume_integral (a b c : ℝ) (v : Fin 8 → ℝ) :
    rt1Energy a b c v =
      ∫ z in referenceTriangleSet,
        (a * (MvPolynomial.eval
            (fun j : Fin 2 => if j = 0 then z.1 else z.2)
            (scalarPoly (rt1D0 v))) ^ 2
          + (2 * b) *
            (MvPolynomial.eval
              (fun j : Fin 2 => if j = 0 then z.1 else z.2)
              (scalarPoly (rt1D0 v))) *
            (MvPolynomial.eval
              (fun j : Fin 2 => if j = 0 then z.1 else z.2)
              (scalarPoly (rt1D1 v)))
          + c * (MvPolynomial.eval
              (fun j : Fin 2 => if j = 0 then z.1 else z.2)
              (scalarPoly (rt1D1 v))) ^ 2) ∂volume := by
  let p : R2PolyR :=
    a • (scalarPoly (rt1D0 v) * scalarPoly (rt1D0 v))
      + (2 * b) • (scalarPoly (rt1D0 v) * scalarPoly (rt1D1 v))
      + c • (scalarPoly (rt1D1 v) * scalarPoly (rt1D1 v))
  have hp : rt1Energy a b c v = triIntegralR p := by
    unfold rt1Energy scalarBilin
    dsimp [p]
    rw [triIntegralR_add, triIntegralR_add,
      triIntegralR_smul, triIntegralR_smul, triIntegralR_smul]
  rw [hp]
  rw [← eval_integral_referenceTriangleSet_volume p]
  apply setIntegral_congr_fun referenceTriangleSet_isClosed.measurableSet
  intro z hz
  dsimp [p]
  simp [MvPolynomial.eval_add, MvPolynomial.eval_mul]
  ring

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.scalarBilin_eq_volume_integral
#print axioms HOFVM.PFRTTri.rt1Energy_eq_volume_integral
