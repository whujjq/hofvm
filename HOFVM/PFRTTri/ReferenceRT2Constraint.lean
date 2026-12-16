/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Reference `RT_2` divergence matrix and constraint full rank

With pressure basis `(1,x,y,x²,xy,y²)`, the `6 × 15` explicit divergence matrix
is shown to equal the analytic `divRT2` on the explicit `RT_2` basis, and its
transpose (the mixed constraint matrix) is proved to have full column rank.
-/

namespace HOFVM.PFRTTri

open Matrix
open MvPolynomial
open scoped BigOperators

/-- Explicit `6 × 15` divergence matrix for the reference `RT_2` basis. -/
noncomputable def divergenceMatrixRT2 : Matrix (Fin 6) (Fin 15) ℚ :=
  !![
    0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4
  ]

/-- Mixed constraint matrix `B_2 = (divergenceMatrixRT2)ᵀ`, `15 × 6`. -/
noncomputable def constraintMatrixRT2 : Matrix (Fin 15) (Fin 6) ℚ :=
  divergenceMatrixRT2ᵀ

theorem divergenceMatrixRT2_apply (j : Fin 15) :
    divRT2 (basisRT2 j) =
      C (divergenceMatrixRT2 0 j)
        + C (divergenceMatrixRT2 1 j) * X 0
        + C (divergenceMatrixRT2 2 j) * X 1
        + C (divergenceMatrixRT2 3 j) * X 0 ^ 2
        + C (divergenceMatrixRT2 4 j) * (X 0 * X 1)
        + C (divergenceMatrixRT2 5 j) * X 1 ^ 2 := by
  fin_cases j <;>
    simp [divergenceMatrixRT2, divRT2, basisRT2, pderiv_X, pderiv_one,
      pderiv_mul, pderiv_pow, pderiv_C, map_ofNat] <;>
    ring

theorem constraintMatrixRT2_mulVec_injective :
    Function.Injective constraintMatrixRT2.mulVec := by
  intro u v h
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h12 := congrFun h 12
  have h13 := congrFun h 13
  have h14 := congrFun h 14
  simp [constraintMatrixRT2, divergenceMatrixRT2, Matrix.mulVec_apply_eq_sum,
    Fin.sum_univ_succ] at h1 h3 h4 h12 h13 h14
  ext i
  fin_cases i <;> simp [h1, h3, h4, h12, h13, h14]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.divergenceMatrixRT2_apply
#print axioms HOFVM.PFRTTri.constraintMatrixRT2_mulVec_injective
