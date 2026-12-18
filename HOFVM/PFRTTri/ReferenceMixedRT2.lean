/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceReducedKKT
import HOFVM.PFRTTri.ReferenceRT2KKT
import HOFVM.PFRTTri.ReferenceRTDofReal

/-!
# Mixed-boundary reference `RT_2` reduced KKT system

Dirichlet data on edge 0 (rows 0,1,2 of the face-moment DOF vector) is fixed to
zero, while rows 3..14 are free.  The columns of `FRT2` are the corresponding
free coordinates of the RT2 left-inverse map.  We instantiate
`reduced_kkt_bijective` for this concrete mixed subspace.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Free-coordinate map: rows 0,1,2 (edge 0) are fixed to zero, rows 3..14 are
free; column `j` is column `3 + j` of `dofLeftInverseRT2R`. -/
noncomputable def FRT2 : Matrix (Fin 15) (Fin 12) ℝ :=
  fun i j => dofLeftInverseRT2R i ⟨j.val + 3, by omega⟩

/-- `dofMatrixRT2R * FRT2` is the selection matrix keeping rows 3..14. -/
lemma dofMatrixRT2R_mul_F_apply (i : Fin 15) (j : Fin 12) :
    (dofMatrixRT2R * FRT2) i j = if i.val = j.val + 3 then (1 : ℝ) else 0 := by
  have h : (dofMatrixRT2R * FRT2) i j =
      (dofMatrixRT2R * dofLeftInverseRT2R) i ⟨j.val + 3, by omega⟩ := by
    simp [FRT2, Matrix.mul_apply]
  rw [h, dofMatrixRT2R_mul_left_inverse, Matrix.one_apply]
  by_cases hval : i.val = j.val + 3
  · have hi : i = ⟨j.val + 3, by omega⟩ := by ext; simp [hval]
    simp [hi]
  · have hi : i ≠ ⟨j.val + 3, by omega⟩ := by
      intro h
      apply hval
      rw [h]
    simp [hi, hval]

/-- Explicit selection matrix: rows 0,1,2 vanish and rows 3..14 form the 12×12
identity. -/
lemma dofMatrixRT2R_mul_F :
    dofMatrixRT2R * FRT2 = !![
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1
    ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dofMatrixRT2R_mul_F_apply]

lemma dofMatrixRT2R_mul_F_mulVec_apply (x : Fin 12 → ℝ) (j : Fin 12) :
    ((dofMatrixRT2R * FRT2).mulVec x) ⟨j.val + 3, by omega⟩ = x j := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · rw [dofMatrixRT2R_mul_F_apply]
    simp
  · intro k _ hkj
    rw [dofMatrixRT2R_mul_F_apply]
    have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
    simp [hne]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- `FRT2` has injective `mulVec`. -/
theorem FRT2_mulVec_injective : Function.Injective FRT2.mulVec := by
  intro x y hxy
  have h : (dofMatrixRT2R * FRT2).mulVec x = (dofMatrixRT2R * FRT2).mulVec y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg dofMatrixRT2R.mulVec hxy
  ext j
  have hj := congrFun h ⟨j.val + 3, by omega⟩
  rw [dofMatrixRT2R_mul_F_mulVec_apply, dofMatrixRT2R_mul_F_mulVec_apply] at hj
  exact hj

set_option maxHeartbeats 3000000 in
/-- Explicit reduced constraint matrix `FRT2ᵀ * constraintMatrixRT2R`. -/
lemma F_transpose_mul_constraintMatrixRT2R :
    FRT2ᵀ * constraintMatrixRT2R = !![
      12, -60, -60, 60, 120, 60;
      0, 60, -60, -90, 0, 90;
      0, 0, 0, 30, -120, 30;
      12, -60, 0, 60, 0, 0;
      30, -120, -60, 90, 180, 0;
      30, -60, -180, 30, 180, 180;
      240, -1200, -600, 1080, 1440, 360;
      -360, 2160, 720, -2160, -2160, -360;
      -360, 1440, 1440, -1080, -2880, -1080;
      240, -600, -1200, 360, 1440, 1080;
      -360, 1440, 1440, -1080, -2880, -1080;
      -360, 720, 2160, -360, -2160, -2160
    ] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [FRT2, constraintMatrixRT2R, dofLeftInverseRT2R, dofLeftInverseRT2,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;>
    norm_num

/-- The reduced constraint `FRT2ᵀ * constraintMatrixRT2R` has full column rank. -/
theorem F_transpose_constraintMatrixRT2R_mulVec_injective :
    Function.Injective ((FRT2ᵀ * constraintMatrixRT2R).mulVec) := by
  intro u v h
  have h10 := congrFun h 10
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  rw [F_transpose_mul_constraintMatrixRT2R] at h10 h1 h2 h3 h4 h5
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ] at h10 h1 h2 h3 h4 h5
  ext i
  fin_cases i <;> simp
  all_goals linarith

/-- Concrete mixed (Dirichlet on edge 0, Neumann on edges 1,2) reduced KKT
map is bijective. -/
theorem mixed_rt2_kkt_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (FRT2ᵀ * rt2MassMatrix a b c * FRT2) (FRT2ᵀ * constraintMatrixRT2R)) :=
  reduced_kkt_bijective (rt2MassMatrix_quadPosDef ha hdet) FRT2_mulVec_injective
    F_transpose_constraintMatrixRT2R_mulVec_injective

theorem mixed_rt2_kkt_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 12 → ℝ) × (Fin 6 → ℝ)) :
    ∃! z : (Fin 12 → ℝ) × (Fin 6 → ℝ),
      kktMap (FRT2ᵀ * rt2MassMatrix a b c * FRT2) (FRT2ᵀ * constraintMatrixRT2R) z = rhs :=
  reduced_kkt_exists_unique (rt2MassMatrix_quadPosDef ha hdet) FRT2_mulVec_injective
    F_transpose_constraintMatrixRT2R_mulVec_injective rhs

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.FRT2_mulVec_injective
#print axioms HOFVM.PFRTTri.F_transpose_constraintMatrixRT2R_mulVec_injective
#print axioms HOFVM.PFRTTri.mixed_rt2_kkt_bijective
#print axioms HOFVM.PFRTTri.mixed_rt2_kkt_exists_unique
