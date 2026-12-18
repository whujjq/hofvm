/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceWeakConstraintBridge

/-!
# Spec-correct mixed-boundary reference `RT_1`/`RT_2` reduced KKT systems

This is the complementary mixed partition to `ReferenceMixedRT1` /
`ReferenceMixedRT2`: edge 0 carries weak-Dirichlet data (its boundary face
flux moments are free), while edges 1 and 2 are essential-Neumann (their face
flux moments are fixed).  The interior moments are free.

- `RT_1`: free face/interior rows are `0, 1, 6, 7`.
- `RT_2`: free face/interior rows are `0, 1, 2, 9, 10, 11, 12, 13, 14`.

We construct the corresponding free-coordinate maps `Fspec` and `FRspec2` from
the columns of the RT1/RT2 left inverses, prove injectivity, full column rank
of the reduced constraints (unweighted and weak mass-weighted), and transfer
the reduced KKT bijectivity/existence-uniqueness theorems.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## RT1: free rows `0, 1, 6, 7` -/

/-- Selected free moment rows for the spec-correct RT1 mixed partition:
edge 0 boundary moments `0, 1` and interior moments `6, 7`. -/
def freeRowSpecRT1 : Fin 4 → Fin 8 := ![0, 1, 6, 7]

lemma freeRowSpecRT1_injective : Function.Injective freeRowSpecRT1 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [freeRowSpecRT1] at h ⊢

/-- Free-coordinate map: column `j` is column `freeRowSpecRT1 j` of
`dofLeftInverseRT1R`. -/
noncomputable def Fspec : Matrix (Fin 8) (Fin 4) ℝ :=
  fun i j => dofLeftInverseRT1R i (freeRowSpecRT1 j)

/-- `dofMatrixRT1R * Fspec` is the selection matrix keeping rows `0, 1, 6, 7`. -/
lemma dofMatrixRT1R_mul_Fspec_apply (i : Fin 8) (j : Fin 4) :
    (dofMatrixRT1R * Fspec) i j =
      if i = freeRowSpecRT1 j then (1 : ℝ) else 0 := by
  have h : (dofMatrixRT1R * Fspec) i j =
      (dofMatrixRT1R * dofLeftInverseRT1R) i (freeRowSpecRT1 j) := by
    simp [Fspec, Matrix.mul_apply]
  rw [h, dofMatrixRT1R_mul_left_inverse]
  by_cases hij : i = freeRowSpecRT1 j
  · subst hij
    simp
  · simp [hij]

lemma dofMatrixRT1R_mul_Fspec_mulVec_apply (x : Fin 4 → ℝ) (j : Fin 4) :
    ((dofMatrixRT1R * Fspec).mulVec x) (freeRowSpecRT1 j) = x j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [dofMatrixRT1R_mul_Fspec_apply]
    simp
  · intro k _ hkj
    rw [dofMatrixRT1R_mul_Fspec_apply]
    have hne : freeRowSpecRT1 j ≠ freeRowSpecRT1 k :=
      fun h => hkj (freeRowSpecRT1_injective h).symm
    simp [hne]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- `Fspec` has injective `mulVec`. -/
theorem Fspec_mulVec_injective : Function.Injective Fspec.mulVec := by
  intro x y hxy
  have h : (dofMatrixRT1R * Fspec).mulVec x =
      (dofMatrixRT1R * Fspec).mulVec y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg dofMatrixRT1R.mulVec hxy
  ext j
  have hj := congrFun h (freeRowSpecRT1 j)
  rw [dofMatrixRT1R_mul_Fspec_mulVec_apply,
    dofMatrixRT1R_mul_Fspec_mulVec_apply] at hj
  exact hj

/-- Explicit reduced constraint matrix `Fspecᵀ * constraintMatrixRT1`. -/
lemma Fspec_transpose_mul_constraintMatrixRT1 :
    Fspecᵀ * constraintMatrixRT1 = !![
      6, 0, -12;
      -12, 24, 12;
      24, -48, -24;
      24, -24, -48
    ] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [Fspec, freeRowSpecRT1, constraintMatrixRT1, divergenceMatrixRT1,
      dofLeftInverseRT1R, dofLeftInverse, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ] <;>
    norm_num

/-- The reduced constraint `Fspecᵀ * constraintMatrixRT1` has full column rank. -/
theorem Fspec_transpose_constraintMatrixRT1_mulVec_injective :
    Function.Injective ((Fspecᵀ * constraintMatrixRT1).mulVec) := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  rw [Fspec_transpose_mul_constraintMatrixRT1] at h0 h1 h3
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three] at h0 h1 h3
  ext i
  fin_cases i <;> simp
  all_goals linarith

/-- The weak RT1 reduced constraint `Fspecᵀ * weakConstraintMatrixRT1` has full
column rank. -/
theorem Fspec_transpose_weakConstraintMatrixRT1_mulVec_injective :
    Function.Injective ((Fspecᵀ * weakConstraintMatrixRT1).mulVec) := by
  have h : Fspecᵀ * weakConstraintMatrixRT1 =
      (Fspecᵀ * constraintMatrixRT1) * pressureMassMatrixP1 := by
    simp [weakConstraintMatrixRT1, Matrix.mul_assoc]
  rw [h]
  exact mulVec_mul_injective
    Fspec_transpose_constraintMatrixRT1_mulVec_injective
    pressureMassMatrixP1_mulVec_injective

/-- Concrete spec-correct mixed (weak-Dirichlet on edge 0, essential-Neumann
on edges 1,2) RT1 reduced KKT map is bijective. -/
theorem mixed_spec_rt1_kkt_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (Fspecᵀ * rt1MassMatrix a b c * Fspec)
        (Fspecᵀ * constraintMatrixRT1)) :=
  reduced_kkt_bijective (rt1MassMatrix_quadPosDef ha hdet)
    Fspec_mulVec_injective
    Fspec_transpose_constraintMatrixRT1_mulVec_injective

/-- Spec-correct mixed RT1 reduced KKT map with the weak mass-weighted
constraint is bijective. -/
theorem mixed_spec_rt1_kkt_weak_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (Fspecᵀ * rt1MassMatrix a b c * Fspec)
        (Fspecᵀ * weakConstraintMatrixRT1)) :=
  reduced_kkt_bijective (rt1MassMatrix_quadPosDef ha hdet)
    Fspec_mulVec_injective
    Fspec_transpose_weakConstraintMatrixRT1_mulVec_injective

/-- Spec-correct mixed RT1 reduced KKT system has a unique solution for every
right-hand side. -/
theorem mixed_spec_rt1_kkt_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 4 → ℝ) × (Fin 3 → ℝ)) :
    ∃! z : (Fin 4 → ℝ) × (Fin 3 → ℝ),
      kktMap (Fspecᵀ * rt1MassMatrix a b c * Fspec)
        (Fspecᵀ * constraintMatrixRT1) z = rhs :=
  reduced_kkt_exists_unique (rt1MassMatrix_quadPosDef ha hdet)
    Fspec_mulVec_injective
    Fspec_transpose_constraintMatrixRT1_mulVec_injective rhs

/-- Spec-correct mixed RT1 weak-constraint KKT system has a unique solution
for every right-hand side. -/
theorem mixed_spec_rt1_kkt_weak_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 4 → ℝ) × (Fin 3 → ℝ)) :
    ∃! z : (Fin 4 → ℝ) × (Fin 3 → ℝ),
      kktMap (Fspecᵀ * rt1MassMatrix a b c * Fspec)
        (Fspecᵀ * weakConstraintMatrixRT1) z = rhs :=
  reduced_kkt_exists_unique (rt1MassMatrix_quadPosDef ha hdet)
    Fspec_mulVec_injective
    Fspec_transpose_weakConstraintMatrixRT1_mulVec_injective rhs

/-! ## RT2: free rows `0, 1, 2, 9, 10, 11, 12, 13, 14` -/

/-- Selected free moment rows for the spec-correct RT2 mixed partition:
edge 0 face moments `0, 1, 2` and interior moments `9..14`. -/
def freeRowSpecRT2 : Fin 9 → Fin 15 := ![0, 1, 2, 9, 10, 11, 12, 13, 14]

lemma freeRowSpecRT2_injective : Function.Injective freeRowSpecRT2 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [freeRowSpecRT2] at h ⊢

/-- Free-coordinate map: column `j` is column `freeRowSpecRT2 j` of
`dofLeftInverseRT2R`. -/
noncomputable def FRspec2 : Matrix (Fin 15) (Fin 9) ℝ :=
  fun i j => dofLeftInverseRT2R i (freeRowSpecRT2 j)

/-- `dofMatrixRT2R * FRspec2` is the selection matrix keeping rows
`0, 1, 2, 9, 10, 11, 12, 13, 14`. -/
lemma dofMatrixRT2R_mul_FRspec2_apply (i : Fin 15) (j : Fin 9) :
    (dofMatrixRT2R * FRspec2) i j =
      if i = freeRowSpecRT2 j then (1 : ℝ) else 0 := by
  have h : (dofMatrixRT2R * FRspec2) i j =
      (dofMatrixRT2R * dofLeftInverseRT2R) i (freeRowSpecRT2 j) := by
    simp [FRspec2, Matrix.mul_apply]
  rw [h, dofMatrixRT2R_mul_left_inverse]
  by_cases hij : i = freeRowSpecRT2 j
  · subst hij
    simp
  · simp [hij]

lemma dofMatrixRT2R_mul_FRspec2_mulVec_apply (x : Fin 9 → ℝ) (j : Fin 9) :
    ((dofMatrixRT2R * FRspec2).mulVec x) (freeRowSpecRT2 j) = x j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [dofMatrixRT2R_mul_FRspec2_apply]
    simp
  · intro k _ hkj
    rw [dofMatrixRT2R_mul_FRspec2_apply]
    have hne : freeRowSpecRT2 j ≠ freeRowSpecRT2 k :=
      fun h => hkj (freeRowSpecRT2_injective h).symm
    simp [hne]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- `FRspec2` has injective `mulVec`. -/
theorem FRspec2_mulVec_injective : Function.Injective FRspec2.mulVec := by
  intro x y hxy
  have h : (dofMatrixRT2R * FRspec2).mulVec x =
      (dofMatrixRT2R * FRspec2).mulVec y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg dofMatrixRT2R.mulVec hxy
  ext j
  have hj := congrFun h (freeRowSpecRT2 j)
  rw [dofMatrixRT2R_mul_FRspec2_mulVec_apply,
    dofMatrixRT2R_mul_FRspec2_mulVec_apply] at hj
  exact hj

set_option maxHeartbeats 4000000 in
/-- Explicit reduced constraint matrix `FRspec2ᵀ * constraintMatrixRT2R`. -/
lemma FRspec2_transpose_mul_constraintMatrixRT2R :
    FRspec2ᵀ * constraintMatrixRT2R = !![
      12, 0, -60, 0, 0, 60;
      -30, 60, 120, 0, -180, -90;
      30, -180, -60, 180, 180, 30;
      240, -1200, -600, 1080, 1440, 360;
      -360, 2160, 720, -2160, -2160, -360;
      -360, 1440, 1440, -1080, -2880, -1080;
      240, -600, -1200, 360, 1440, 1080;
      -360, 1440, 1440, -1080, -2880, -1080;
      -360, 720, 2160, -360, -2160, -2160
    ] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [FRspec2, freeRowSpecRT2, constraintMatrixRT2R,
      dofLeftInverseRT2R, dofLeftInverseRT2,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;>
    norm_num

/-- The reduced constraint `FRspec2ᵀ * constraintMatrixRT2R` has full column
rank. -/
theorem FRspec2_transpose_constraintMatrixRT2R_mulVec_injective :
    Function.Injective ((FRspec2ᵀ * constraintMatrixRT2R).mulVec) := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h8 := congrFun h 8
  rw [FRspec2_transpose_mul_constraintMatrixRT2R] at h0 h1 h2 h5 h6 h8
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ] at h0 h1 h2 h5 h6 h8
  ext i
  fin_cases i <;> simp
  all_goals linarith

/-- The weak RT2 reduced constraint `FRspec2ᵀ * weakConstraintMatrixRT2` has
full column rank. -/
theorem FRspec2_transpose_weakConstraintMatrixRT2_mulVec_injective :
    Function.Injective ((FRspec2ᵀ * weakConstraintMatrixRT2).mulVec) := by
  have h : FRspec2ᵀ * weakConstraintMatrixRT2 =
      (FRspec2ᵀ * constraintMatrixRT2R) * pressureMassMatrixP2 := by
    rw [weakConstraintMatrixRT2, constraintMatrixRT2Real_eq_constraintMatrixRT2R,
      Matrix.mul_assoc]
  rw [h]
  exact mulVec_mul_injective
    FRspec2_transpose_constraintMatrixRT2R_mulVec_injective
    pressureMassMatrixP2_mulVec_injective

/-- Concrete spec-correct mixed (weak-Dirichlet on edge 0, essential-Neumann
on edges 1,2) RT2 reduced KKT map is bijective. -/
theorem mixed_spec_rt2_kkt_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (FRspec2ᵀ * rt2MassMatrix a b c * FRspec2)
        (FRspec2ᵀ * constraintMatrixRT2R)) :=
  reduced_kkt_bijective (rt2MassMatrix_quadPosDef ha hdet)
    FRspec2_mulVec_injective
    FRspec2_transpose_constraintMatrixRT2R_mulVec_injective

/-- Spec-correct mixed RT2 reduced KKT map with the weak mass-weighted
constraint is bijective. -/
theorem mixed_spec_rt2_kkt_weak_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (FRspec2ᵀ * rt2MassMatrix a b c * FRspec2)
        (FRspec2ᵀ * weakConstraintMatrixRT2)) :=
  reduced_kkt_bijective (rt2MassMatrix_quadPosDef ha hdet)
    FRspec2_mulVec_injective
    FRspec2_transpose_weakConstraintMatrixRT2_mulVec_injective

/-- Spec-correct mixed RT2 reduced KKT system has a unique solution for every
right-hand side. -/
theorem mixed_spec_rt2_kkt_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 9 → ℝ) × (Fin 6 → ℝ)) :
    ∃! z : (Fin 9 → ℝ) × (Fin 6 → ℝ),
      kktMap (FRspec2ᵀ * rt2MassMatrix a b c * FRspec2)
        (FRspec2ᵀ * constraintMatrixRT2R) z = rhs :=
  reduced_kkt_exists_unique (rt2MassMatrix_quadPosDef ha hdet)
    FRspec2_mulVec_injective
    FRspec2_transpose_constraintMatrixRT2R_mulVec_injective rhs

/-- Spec-correct mixed RT2 weak-constraint KKT system has a unique solution
for every right-hand side. -/
theorem mixed_spec_rt2_kkt_weak_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 9 → ℝ) × (Fin 6 → ℝ)) :
    ∃! z : (Fin 9 → ℝ) × (Fin 6 → ℝ),
      kktMap (FRspec2ᵀ * rt2MassMatrix a b c * FRspec2)
        (FRspec2ᵀ * weakConstraintMatrixRT2) z = rhs :=
  reduced_kkt_exists_unique (rt2MassMatrix_quadPosDef ha hdet)
    FRspec2_mulVec_injective
    FRspec2_transpose_weakConstraintMatrixRT2_mulVec_injective rhs

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.Fspec_mulVec_injective
#print axioms HOFVM.PFRTTri.Fspec_transpose_constraintMatrixRT1_mulVec_injective
#print axioms HOFVM.PFRTTri.Fspec_transpose_weakConstraintMatrixRT1_mulVec_injective
#print axioms HOFVM.PFRTTri.mixed_spec_rt1_kkt_bijective
#print axioms HOFVM.PFRTTri.mixed_spec_rt1_kkt_weak_bijective
#print axioms HOFVM.PFRTTri.mixed_spec_rt1_kkt_exists_unique
#print axioms HOFVM.PFRTTri.mixed_spec_rt1_kkt_weak_exists_unique
#print axioms HOFVM.PFRTTri.FRspec2_mulVec_injective
#print axioms HOFVM.PFRTTri.FRspec2_transpose_constraintMatrixRT2R_mulVec_injective
#print axioms HOFVM.PFRTTri.FRspec2_transpose_weakConstraintMatrixRT2_mulVec_injective
#print axioms HOFVM.PFRTTri.mixed_spec_rt2_kkt_bijective
#print axioms HOFVM.PFRTTri.mixed_spec_rt2_kkt_weak_bijective
#print axioms HOFVM.PFRTTri.mixed_spec_rt2_kkt_exists_unique
#print axioms HOFVM.PFRTTri.mixed_spec_rt2_kkt_weak_exists_unique
