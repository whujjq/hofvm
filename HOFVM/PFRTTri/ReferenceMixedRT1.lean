/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceReducedKKT
import HOFVM.PFRTTri.LocalConstraintRT1
import HOFVM.PFRTTri.ReferenceRTDofReal

/-!
# Mixed-boundary reference `RT_1` reduced KKT system

Dirichlet data on edge 0 (rows 0,1 of the face-moment DOF vector) is fixed to
zero, while faces 2..7 are free.  The columns of `F` are the corresponding
free coordinates of the RT1 left-inverse map.  We instantiate
`reduced_kkt_bijective` for this concrete mixed subspace.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Free-coordinate map: rows 0,1 (edge 0) are fixed to zero, rows 2..7 are
free; column `j` is column `2 + j` of `dofLeftInverseRT1R`. -/
noncomputable def F : Matrix (Fin 8) (Fin 6) ℝ :=
  fun i j => dofLeftInverseRT1R i ⟨j.val + 2, by omega⟩

/-- `dofMatrixRT1R * F` is the selection matrix keeping rows 2..7. -/
lemma dofMatrixRT1R_mul_F_apply (i : Fin 8) (j : Fin 6) :
    (dofMatrixRT1R * F) i j = if i.val = j.val + 2 then (1 : ℝ) else 0 := by
  have h : (dofMatrixRT1R * F) i j =
      (dofMatrixRT1R * dofLeftInverseRT1R) i ⟨j.val + 2, by omega⟩ := by
    simp [F, Matrix.mul_apply]
  rw [h, dofMatrixRT1R_mul_left_inverse, Matrix.one_apply]
  by_cases hval : i.val = j.val + 2
  · have hi : i = ⟨j.val + 2, by omega⟩ := by ext; simp [hval]
    simp [hi]
  · have hi : i ≠ ⟨j.val + 2, by omega⟩ := by
      intro h
      apply hval
      rw [h]
    simp [hi, hval]

/-- Explicit selection matrix: rows 0,1 vanish and rows 2..7 form the 6×6
identity. -/
lemma dofMatrixRT1R_mul_F :
    dofMatrixRT1R * F = !![
      0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0;
      0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 1
    ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dofMatrixRT1R_mul_F_apply]

lemma dofMatrixRT1R_mul_F_mulVec_apply (x : Fin 6 → ℝ) (j : Fin 6) :
    ((dofMatrixRT1R * F).mulVec x) ⟨j.val + 2, by omega⟩ = x j := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · rw [dofMatrixRT1R_mul_F_apply]
    simp
  · intro k _ hkj
    rw [dofMatrixRT1R_mul_F_apply]
    have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
    simp [hne]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- `F` has injective `mulVec`. -/
theorem F_mulVec_injective : Function.Injective F.mulVec := by
  intro x y hxy
  have h : (dofMatrixRT1R * F).mulVec x = (dofMatrixRT1R * F).mulVec y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg dofMatrixRT1R.mulVec hxy
  ext j
  have hj := congrFun h ⟨j.val + 2, by omega⟩
  rw [dofMatrixRT1R_mul_F_mulVec_apply, dofMatrixRT1R_mul_F_mulVec_apply] at hj
  exact hj

/-- Explicit reduced constraint matrix `Fᵀ * constraintMatrixRT1`. -/
lemma F_transpose_mul_constraintMatrixRT1 :
    Fᵀ * constraintMatrixRT1 = !![
      -6, 12, 12;
      0, -12, 12;
      6, -12, 0;
      12, -12, -24;
      24, -48, -24;
      24, -24, -48
    ] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [F, constraintMatrixRT1, divergenceMatrixRT1, dofLeftInverseRT1R,
      dofLeftInverse, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ] <;>
    norm_num

/-- The reduced constraint `Fᵀ * constraintMatrixRT1` has full column rank. -/
theorem F_transpose_constraintMatrixRT1_mulVec_injective :
    Function.Injective ((Fᵀ * constraintMatrixRT1).mulVec) := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [F_transpose_mul_constraintMatrixRT1] at h0 h1 h2
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three] at h0 h1 h2
  ext i
  fin_cases i <;> simp
  · linarith
  · linarith
  · linarith

/-- Concrete mixed (Dirichlet on edge 0, Neumann on edges 1,2) reduced KKT
map is bijective. -/
theorem mixed_rt1_kkt_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (Fᵀ * rt1MassMatrix a b c * F) (Fᵀ * constraintMatrixRT1)) :=
  reduced_kkt_bijective (rt1MassMatrix_quadPosDef ha hdet) F_mulVec_injective
    F_transpose_constraintMatrixRT1_mulVec_injective

theorem mixed_rt1_kkt_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 6 → ℝ) × (Fin 3 → ℝ)) :
    ∃! z : (Fin 6 → ℝ) × (Fin 3 → ℝ),
      kktMap (Fᵀ * rt1MassMatrix a b c * F) (Fᵀ * constraintMatrixRT1) z = rhs :=
  reduced_kkt_exists_unique (rt1MassMatrix_quadPosDef ha hdet) F_mulVec_injective
    F_transpose_constraintMatrixRT1_mulVec_injective rhs

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.F_mulVec_injective
#print axioms HOFVM.PFRTTri.F_transpose_constraintMatrixRT1_mulVec_injective
#print axioms HOFVM.PFRTTri.mixed_rt1_kkt_bijective
#print axioms HOFVM.PFRTTri.mixed_rt1_kkt_exists_unique
