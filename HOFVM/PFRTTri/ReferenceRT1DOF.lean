/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Reference `RT_1` DOF matrix (P1b, explicit exact matrix)

Rows are the standard reference face/interior moments:

0. bottom edge (0,0)→(1,0), normal `(0,-1)`, `L_0`
1. bottom edge, `L_1`
2. diagonal edge (1,0)→(0,1), normals `(1,1)/√2`, length `√2`, `L_0`
3. diagonal edge, `L_1`
4. left edge (0,1)→(0,0), normal `(-1,0)`, `L_0`
5. left edge, `L_1`
6. interior `∫_T q_x dξ`
7. interior `∫_T q_y dξ`

Columns are the scaled monomial `RT_1` basis of `ReferenceRT1.lean`.
The entries are exact rational reference moments. This file proves the matrix
is a unit (has a left inverse); the link from the symbolic integral formulas to
these entries is the following P1b sub-obligation.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Explicit exact reference `RT_1` moment/DOF matrix. -/
def dofMatrix : Matrix (Fin 8) (Fin 8) ℚ :=
  !![
    0, 0, 0, -1, -(1 / 2), 0, 0, 0;
    0, 0, 0, 0, -(1 / 6), 0, 0, 0;
    1, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6;
    0, -(1 / 6), 1 / 6, 0, -(1 / 6), 1 / 6, 1 / 18, -(1 / 18);
    -1, 0, -(1 / 2), 0, 0, 0, 0, 0;
    0, 0, 1 / 6, 0, 0, 0, 0, 0;
    1 / 2, 1 / 6, 1 / 6, 0, 0, 0, 1 / 72, 1 / 36;
    0, 0, 0, 1 / 2, 1 / 6, 1 / 6, 1 / 36, 1 / 72
  ]

/-- Exact left inverse of the reference `RT_1` DOF matrix. -/
def dofLeftInverse : Matrix (Fin 8) (Fin 8) ℚ :=
  !![
    0, 0, 0, 0, -1, -3, 0, 0;
    1, -5, -3, 1, 5, 7, 16, 8;
    0, 0, 0, 0, 0, 6, 0, 0;
    -1, 3, 0, 0, 0, 0, 0, 0;
    0, -6, 0, 0, 0, 0, 0, 0;
    5, -7, -3, -1, 1, 5, 8, 16;
    -12, 12, 12, 12, 0, -24, -24, -48;
    0, 24, 12, -12, -12, -12, -48, -24
  ]

/-- Exact verification of the left inverse by computation. -/
theorem dofLeftInverse_mul : dofLeftInverse * dofMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofLeftInverse, dofMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    norm_num

/-- The reference DOF matrix has injective `mulVec`. -/
theorem dofMatrix_mulVec_injective : Function.Injective dofMatrix.mulVec := by
  intro x y hxy
  have h : dofLeftInverse.mulVec (dofMatrix.mulVec x) =
      dofLeftInverse.mulVec (dofMatrix.mulVec y) := congrArg dofLeftInverse.mulVec hxy
  simpa [Matrix.mulVec_mulVec, dofLeftInverse_mul] using h

/-- The reference `RT_1` DOF matrix is a unit (invertible). -/
theorem dofMatrix_isUnit : IsUnit dofMatrix :=
  Matrix.mulVec_injective_iff_isUnit.1 dofMatrix_mulVec_injective

end HOFVM.PFRTTri

-- 红灯断言：应仅列标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dofLeftInverse_mul
#print axioms HOFVM.PFRTTri.dofMatrix_isUnit
