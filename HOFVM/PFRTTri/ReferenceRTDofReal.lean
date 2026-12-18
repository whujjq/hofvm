/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT1DOF
import HOFVM.PFRTTri.ReferenceRT2DOF

/-!
# Real-coefficient RT1/RT2 DOF matrices

The rational reference DOF matrices are cast to real matrices.  Their
bijectivity gives existence and uniqueness of a reference RT1/RT2 coefficient
vector for arbitrary real face/interior moment data.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def dofMatrixRT1R : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => (dofMatrix i j : ℝ)

noncomputable def dofLeftInverseRT1R : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => (dofLeftInverse i j : ℝ)

lemma dofLeftInverseRT1R_mul : dofLeftInverseRT1R * dofMatrixRT1R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofLeftInverseRT1R, dofMatrixRT1R, dofMatrix, dofLeftInverse,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    norm_num

lemma dofMatrixRT1R_mul_left_inverse : dofMatrixRT1R * dofLeftInverseRT1R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofLeftInverseRT1R, dofMatrixRT1R, dofMatrix, dofLeftInverse,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    norm_num

theorem dofMatrixRT1R_mulVec_bijective :
    Function.Bijective dofMatrixRT1R.mulVec := by
  constructor
  · intro x y hxy
    have h := congrArg dofLeftInverseRT1R.mulVec hxy
    simpa [Matrix.mulVec_mulVec, dofLeftInverseRT1R_mul] using h
  · intro y
    refine ⟨dofLeftInverseRT1R.mulVec y, ?_⟩
    calc
      dofMatrixRT1R.mulVec (dofLeftInverseRT1R.mulVec y)
          = (dofMatrixRT1R * dofLeftInverseRT1R).mulVec y := by
            rw [Matrix.mulVec_mulVec]
      _ = y := by rw [dofMatrixRT1R_mul_left_inverse, Matrix.one_mulVec]

set_option maxHeartbeats 3000000 in
noncomputable def dofMatrixRT2R : Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j => (dofMatrixRT2 i j : ℝ)

noncomputable def dofLeftInverseRT2R : Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j => (dofLeftInverseRT2 i j : ℝ)

set_option maxHeartbeats 3000000 in
lemma dofLeftInverseRT2R_mul : dofLeftInverseRT2R * dofMatrixRT2R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofLeftInverseRT2R, dofMatrixRT2R, dofMatrixRT2, dofLeftInverseRT2,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    norm_num

set_option maxHeartbeats 3000000 in
lemma dofMatrixRT2R_mul_left_inverse : dofMatrixRT2R * dofLeftInverseRT2R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofLeftInverseRT2R, dofMatrixRT2R, dofMatrixRT2, dofLeftInverseRT2,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    norm_num

theorem dofMatrixRT2R_mulVec_bijective :
    Function.Bijective dofMatrixRT2R.mulVec := by
  constructor
  · intro x y hxy
    have h := congrArg dofLeftInverseRT2R.mulVec hxy
    simpa [Matrix.mulVec_mulVec, dofLeftInverseRT2R_mul] using h
  · intro y
    refine ⟨dofLeftInverseRT2R.mulVec y, ?_⟩
    calc
      dofMatrixRT2R.mulVec (dofLeftInverseRT2R.mulVec y)
          = (dofMatrixRT2R * dofLeftInverseRT2R).mulVec y := by
            rw [Matrix.mulVec_mulVec]
      _ = y := by rw [dofMatrixRT2R_mul_left_inverse, Matrix.one_mulVec]

theorem dofMatrixRT1R_exists_unique (m : Fin 8 → ℝ) :
    ∃! c : Fin 8 → ℝ, dofMatrixRT1R.mulVec c = m := by
  have hb := dofMatrixRT1R_mulVec_bijective
  obtain ⟨c, hc⟩ := hb.2 m
  refine ⟨c, hc, ?_⟩
  intro d hd
  exact hb.1 (by rw [hd, hc])

theorem dofMatrixRT2R_exists_unique (m : Fin 15 → ℝ) :
    ∃! c : Fin 15 → ℝ, dofMatrixRT2R.mulVec c = m := by
  have hb := dofMatrixRT2R_mulVec_bijective
  obtain ⟨c, hc⟩ := hb.2 m
  refine ⟨c, hc, ?_⟩
  intro d hd
  exact hb.1 (by rw [hd, hc])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dofMatrixRT2R_exists_unique
#print axioms HOFVM.PFRTTri.dofMatrixRT1R_exists_unique
#print axioms HOFVM.PFRTTri.dofMatrixRT1R_mulVec_bijective
#print axioms HOFVM.PFRTTri.dofMatrixRT2R_mulVec_bijective
