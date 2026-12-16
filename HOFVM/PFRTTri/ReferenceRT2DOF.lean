/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Reference `r=2` DOF matrix (explicit exact matrix)

Rows are the standard reference face/interior moments for `RT_2`:

0–2. bottom edge normal moment against `L_0,L_1,L_2`;
3–5. diagonal edge moment `(q_x+q_y)` against `L_0,L_1,L_2`;
6–8. left edge normal moment `-q_x` against `L_0,L_1,L_2`;
9–14. interior moments of `q_x,q_y` against `1,x,y`.

Columns are the explicit 15-element `basisRT2` basis of `ReferenceRT2.lean`.
This file proves the matrix is invertible via an explicit left inverse; the
moment-functional link and `r=2` unisolvence theorem are the next layer.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Explicit exact reference `RT_2` moment/DOF matrix. -/
noncomputable def dofMatrixRT2 : Matrix (Fin 15) (Fin 15) ℚ :=
  !![
    0, 0, 0, 0, 0, 0, -1, -(1 / 2), 0, -(1 / 3), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -(1 / 6), 0, -(1 / 6), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -(1 / 30), 0, 0, 0, 0, 0;
    1, 1 / 2, 1 / 2, 1 / 3, 1 / 6, 1 / 3, 1, 1 / 2, 1 / 2, 1 / 3, 1 / 6, 1 / 3, 1 / 3, 1 / 6, 1 / 3;
    0, -(1 / 6), 1 / 6, -(1 / 6), 0, 1 / 6, 0, -(1 / 6), 1 / 6, -(1 / 6), 0, 1 / 6, -(1 / 6), 0, 1 / 6;
    0, 0, 0, 1 / 30, -(1 / 30), 1 / 30, 0, 0, 0, 1 / 30, -(1 / 30), 1 / 30, 1 / 30, -(1 / 30), 1 / 30;
    -1, 0, -(1 / 2), 0, 0, -(1 / 3), 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1 / 6, 0, 0, 1 / 6, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -(1 / 30), 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1 / 2, 1 / 6, 1 / 6, 1 / 12, 1 / 24, 1 / 12, 0, 0, 0, 0, 0, 0, 1 / 20, 1 / 60, 1 / 60;
    1 / 6, 1 / 12, 1 / 24, 1 / 20, 1 / 60, 1 / 60, 0, 0, 0, 0, 0, 0, 1 / 30, 1 / 120, 1 / 180;
    1 / 6, 1 / 24, 1 / 12, 1 / 60, 1 / 60, 1 / 20, 0, 0, 0, 0, 0, 0, 1 / 120, 1 / 180, 1 / 120;
    0, 0, 0, 0, 0, 0, 1 / 2, 1 / 6, 1 / 6, 1 / 12, 1 / 24, 1 / 12, 1 / 60, 1 / 60, 1 / 20;
    0, 0, 0, 0, 0, 0, 1 / 6, 1 / 12, 1 / 24, 1 / 20, 1 / 60, 1 / 60, 1 / 120, 1 / 180, 1 / 120;
    0, 0, 0, 0, 0, 0, 1 / 6, 1 / 24, 1 / 12, 1 / 60, 1 / 60, 1 / 20, 1 / 180, 1 / 120, 1 / 30
  ]

/-- Exact left inverse of the reference `RT_2` DOF matrix. -/
noncomputable def dofLeftInverseRT2 : Matrix (Fin 15) (Fin 15) ℚ :=
  !![
    0, 0, 0, 0, 0, 0, -1, -3, -5, 0, 0, 0, 0, 0, 0;
    1, -(9 / 2), 25 / 2, 6, -3, 0, 11, 51 / 2, 35 / 2, 180, -270, -240, 60, -120, -90;
    0, 0, 0, 0, 0, 0, 0, 6, 30, 0, 0, 0, 0, 0, 0;
    0, 15 / 2, -(105 / 2), -20, 45 / 2, -(5 / 2), -25, -45, -20, -450, 810, 510, -150, 390, 180;
    -10, 30, -20, -20, -15, 5, 0, -45, -75, -300, 360, 660, -300, 420, 540;
    0, 0, 0, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 0, 0;
    -1, 3, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -6, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    11, -(51 / 2), 35 / 2, 6, 3, 0, 1, 9 / 2, 25 / 2, 60, -90, -120, 180, -240, -270;
    0, 0, -30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 45, -75, -20, 15, 5, -10, -30, -20, -300, 540, 420, -300, 660, 360;
    -25, 45, -20, -20, -(45 / 2), -(5 / 2), 0, -(15 / 2), -(105 / 2), -150, 180, 390, -450, 510, 810;
    0, 0, 45, 15, -(45 / 2), 15 / 2, 15, 45 / 2, 15 / 2, 270, -540, -270, 90, -270, -90;
    0, -45, 45, 30, 0, -30, 0, 45, 45, 360, -540, -720, 360, -720, -540;
    15, -(45 / 2), 15 / 2, 15, 45 / 2, 15 / 2, 0, 0, 45, 90, -90, -270, 270, -270, -540
  ]

set_option maxHeartbeats 1200000 in
theorem dofLeftInverseRT2_mul : dofLeftInverseRT2 * dofMatrixRT2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofLeftInverseRT2, dofMatrixRT2, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_succ] <;>
    norm_num

theorem dofMatrixRT2_mulVec_injective : Function.Injective dofMatrixRT2.mulVec := by
  intro x y hxy
  have h : dofLeftInverseRT2.mulVec (dofMatrixRT2.mulVec x) =
      dofLeftInverseRT2.mulVec (dofMatrixRT2.mulVec y) := congrArg dofLeftInverseRT2.mulVec hxy
  simpa [Matrix.mulVec_mulVec, dofLeftInverseRT2_mul] using h

theorem dofMatrixRT2_isUnit : IsUnit dofMatrixRT2 :=
  Matrix.mulVec_injective_iff_isUnit.1 dofMatrixRT2_mulVec_injective

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dofMatrixRT2_isUnit
