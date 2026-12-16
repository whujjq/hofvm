/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.LocalConstraintRT1

/-!
# Weak RT1 divergence constraint with zero boundary moments

For the reference `RT_1` cell with all face moments fixed to zero, the two
free flux coefficients span the interior-DOF subspace.  Pairing weak divergence
with the `P_1` basis `{1,x,y}` leaves precisely the constant-pressure kernel.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Mass matrix of the reference `P_1` basis `(1, x, y)`. -/
noncomputable def pressureMassMatrixP1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![
    1 / 2, 1 / 6, 1 / 6;
    1 / 6, 1 / 12, 1 / 24;
    1 / 6, 1 / 24, 1 / 12
  ]

/-- Weak divergence constraint matrix of the reference `RT_1` cell. -/
noncomputable def weakConstraintMatrixRT1 : Matrix (Fin 8) (Fin 3) ℝ :=
  constraintMatrixRT1 * pressureMassMatrixP1

/-- The two free interior flux DOF columns of the reference `RT_1` DOF basis
map (the 6th and 7th columns of `dofLeftInverse`). -/
noncomputable def freeFluxN : Matrix (Fin 8) (Fin 2) ℝ :=
  !![
    0, 0;
    16, 8;
    0, 0;
    0, 0;
    0, 0;
    8, 16;
    -24, -48;
    -48, -24
  ]

/-- Restriction of the weak divergence constraint to free interior flux DOFs. -/
noncomputable def freeWeakConstraintMatrixRT1 : Matrix (Fin 2) (Fin 3) ℝ :=
  freeFluxNᵀ * weakConstraintMatrixRT1

theorem freeWeakConstraintMatrixRT1_eq :
    freeWeakConstraintMatrixRT1 = !![0, -1, 0; 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freeWeakConstraintMatrixRT1, freeFluxN, weakConstraintMatrixRT1,
      pressureMassMatrixP1, constraintMatrixRT1, divergenceMatrixRT1,
      Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals norm_num

theorem freeWeakConstraintMatrixRT1_kernel
    (p : Fin 3 → ℝ)
    (hp : freeWeakConstraintMatrixRT1.mulVec p = 0) :
    ∃ lam : ℝ, p = lam • (fun i : Fin 3 => if i = 0 then 1 else 0) := by
  refine ⟨p 0, ?_⟩
  have h0 : -p 1 = 0 := by
    have := congrFun hp 0
    simpa [freeWeakConstraintMatrixRT1_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using this
  have h1 : -p 2 = 0 := by
    have := congrFun hp 1
    simpa [freeWeakConstraintMatrixRT1_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using this
  have hp1 : p 1 = 0 := by linarith
  have hp2 : p 2 = 0 := by linarith
  funext i
  fin_cases i <;> simp [hp1, hp2]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.freeWeakConstraintMatrixRT1_eq
#print axioms HOFVM.PFRTTri.freeWeakConstraintMatrixRT1_kernel
