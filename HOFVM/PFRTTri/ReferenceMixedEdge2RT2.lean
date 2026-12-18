/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceMixedSpecData

/-!
# Reference RT2 mixed partition with weak-Dirichlet on edge 2

This is the complementary mixed partition to `ReferenceMixedSpecWeakDirichlet`
and `ReferenceMixedSpecData`: edge 2 carries weak-Dirichlet data (its boundary
face-flux moments are free), while edges 0 and 1 are essential-Neumann (their
face-flux moments are fixed).

- The free face/interior rows of the 15 RT2 moments are `6,7,8,9,10,11,12,13,14`.
- The fixed Neumann rows are `0,1,2,3,4,5`.
- `F2RT2` selects the columns `6..14` of `dofLeftInverseRT2R`.

We prove injectivity of `F2RT2`, full column rank of the reduced constraint
(both unweighted and weak mass-weighted), transfer the reduced KKT
bijectivity/existence-uniqueness statements, and close the inhomogeneous
boundary-data interface: the fixed Neumann moments of
`cN + F2RT2 * x` equal the prescribed data `gN`, and the weak-Dirichlet load
for edge 2 is built from reference face-moment rows `6,7,8`.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Free-coordinate map and injectivity -/

/-- Selected free moment rows for the edge-2 weak-Dirichlet RT2 mixed partition:
edge 2 boundary moments `6, 7, 8` and interior moments `9..14`. -/
def freeRowEdge2RT2 : Fin 9 → Fin 15 := ![6, 7, 8, 9, 10, 11, 12, 13, 14]

lemma freeRowEdge2RT2_injective : Function.Injective freeRowEdge2RT2 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [freeRowEdge2RT2] at h ⊢

/-- Free-coordinate map: column `j` is column `freeRowEdge2RT2 j` of
`dofLeftInverseRT2R`. -/
noncomputable def F2RT2 : Matrix (Fin 15) (Fin 9) ℝ :=
  fun i j => dofLeftInverseRT2R i (freeRowEdge2RT2 j)

/-- `dofMatrixRT2R * F2RT2` is the selection matrix keeping rows `6..14`. -/
lemma dofMatrixRT2R_mul_F2RT2_apply (i : Fin 15) (j : Fin 9) :
    (dofMatrixRT2R * F2RT2) i j =
      if i = freeRowEdge2RT2 j then (1 : ℝ) else 0 := by
  have h : (dofMatrixRT2R * F2RT2) i j =
      (dofMatrixRT2R * dofLeftInverseRT2R) i (freeRowEdge2RT2 j) := by
    simp [F2RT2, Matrix.mul_apply]
  rw [h, dofMatrixRT2R_mul_left_inverse]
  by_cases hij : i = freeRowEdge2RT2 j
  · subst hij
    simp
  · simp [hij]

lemma dofMatrixRT2R_mul_F2RT2_mulVec_apply (x : Fin 9 → ℝ) (j : Fin 9) :
    ((dofMatrixRT2R * F2RT2).mulVec x) (freeRowEdge2RT2 j) = x j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [dofMatrixRT2R_mul_F2RT2_apply]
    simp
  · intro k _ hkj
    rw [dofMatrixRT2R_mul_F2RT2_apply]
    have hne : freeRowEdge2RT2 j ≠ freeRowEdge2RT2 k :=
      fun h => hkj (freeRowEdge2RT2_injective h).symm
    simp [hne]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- `F2RT2` has injective `mulVec`. -/
theorem F2RT2_mulVec_injective : Function.Injective F2RT2.mulVec := by
  intro x y hxy
  have h : (dofMatrixRT2R * F2RT2).mulVec x =
      (dofMatrixRT2R * F2RT2).mulVec y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg dofMatrixRT2R.mulVec hxy
  ext j
  have hj := congrFun h (freeRowEdge2RT2 j)
  rw [dofMatrixRT2R_mul_F2RT2_mulVec_apply,
    dofMatrixRT2R_mul_F2RT2_mulVec_apply] at hj
  exact hj

/-! ## Reduced constraint full column rank -/

set_option maxHeartbeats 4000000 in
/-- Explicit reduced constraint matrix `F2RT2ᵀ * constraintMatrixRT2R`. -/
lemma F2RT2_transpose_mul_constraintMatrixRT2R :
    F2RT2ᵀ * constraintMatrixRT2R = !![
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
    simp [F2RT2, freeRowEdge2RT2, constraintMatrixRT2R,
      dofLeftInverseRT2R, dofLeftInverseRT2,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;>
    norm_num

/-- The reduced constraint `F2RT2ᵀ * constraintMatrixRT2R` has full column
rank. -/
theorem F2RT2_transpose_constraintMatrixRT2R_mulVec_injective :
    Function.Injective ((F2RT2ᵀ * constraintMatrixRT2R).mulVec) := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  rw [F2RT2_transpose_mul_constraintMatrixRT2R] at h0 h1 h2 h3 h4 h5
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  ext i
  fin_cases i <;> simp
  all_goals linarith

/-- The weak RT2 reduced constraint `F2RT2ᵀ * weakConstraintMatrixRT2` has
full column rank. -/
theorem F2RT2_transpose_weakConstraintMatrixRT2_mulVec_injective :
    Function.Injective ((F2RT2ᵀ * weakConstraintMatrixRT2).mulVec) := by
  have h : F2RT2ᵀ * weakConstraintMatrixRT2 =
      (F2RT2ᵀ * constraintMatrixRT2R) * pressureMassMatrixP2 := by
    rw [weakConstraintMatrixRT2, constraintMatrixRT2Real_eq_constraintMatrixRT2R,
      Matrix.mul_assoc]
  rw [h]
  exact mulVec_mul_injective
    F2RT2_transpose_constraintMatrixRT2R_mulVec_injective
    pressureMassMatrixP2_mulVec_injective

/-! ## Reduced KKT bijectivity and existence-uniqueness -/

/-- Edge-2 weak-Dirichlet / edges-0,1 essential-Neumann RT2 reduced KKT map
with the unweighted constraint is bijective. -/
theorem mixed_edge2_rt2_kkt_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (F2RT2ᵀ * rt2MassMatrix a b c * F2RT2)
        (F2RT2ᵀ * constraintMatrixRT2R)) :=
  reduced_kkt_bijective (rt2MassMatrix_quadPosDef ha hdet)
    F2RT2_mulVec_injective
    F2RT2_transpose_constraintMatrixRT2R_mulVec_injective

/-- Edge-2 weak-Dirichlet / edges-0,1 essential-Neumann RT2 reduced KKT map
with the weak mass-weighted constraint is bijective. -/
theorem mixed_edge2_rt2_kkt_weak_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (F2RT2ᵀ * rt2MassMatrix a b c * F2RT2)
        (F2RT2ᵀ * weakConstraintMatrixRT2)) :=
  reduced_kkt_bijective (rt2MassMatrix_quadPosDef ha hdet)
    F2RT2_mulVec_injective
    F2RT2_transpose_weakConstraintMatrixRT2_mulVec_injective

/-- Edge-2 weak-Dirichlet / edges-0,1 essential-Neumann RT2 reduced KKT system
has a unique solution for every right-hand side (unweighted constraint). -/
theorem mixed_edge2_rt2_kkt_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 9 → ℝ) × (Fin 6 → ℝ)) :
    ∃! z : (Fin 9 → ℝ) × (Fin 6 → ℝ),
      kktMap (F2RT2ᵀ * rt2MassMatrix a b c * F2RT2)
        (F2RT2ᵀ * constraintMatrixRT2R) z = rhs :=
  reduced_kkt_exists_unique (rt2MassMatrix_quadPosDef ha hdet)
    F2RT2_mulVec_injective
    F2RT2_transpose_constraintMatrixRT2R_mulVec_injective rhs

/-- Edge-2 weak-Dirichlet / edges-0,1 essential-Neumann RT2 reduced KKT system
has a unique solution for every right-hand side (weak constraint). -/
theorem mixed_edge2_rt2_kkt_weak_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 9 → ℝ) × (Fin 6 → ℝ)) :
    ∃! z : (Fin 9 → ℝ) × (Fin 6 → ℝ),
      kktMap (F2RT2ᵀ * rt2MassMatrix a b c * F2RT2)
        (F2RT2ᵀ * weakConstraintMatrixRT2) z = rhs :=
  reduced_kkt_exists_unique (rt2MassMatrix_quadPosDef ha hdet)
    F2RT2_mulVec_injective
    F2RT2_transpose_weakConstraintMatrixRT2_mulVec_injective rhs

/-! ## Boundary-data interface -/

/-- Embed the prescribed edge-0 and edge-1 Neumann face moments in rows
`0,1,2,3,4,5` of the 15 reference RT2 face/interior moment rows.  The free rows
`6..14` are set to zero. -/
def neumannEmbeddingEdge2RT2 (gN : Fin 6 → ℝ) : Fin 15 → ℝ :=
  fun i =>
    if h : (i : ℕ) < 6 then
      gN ⟨(i : ℕ), h⟩
    else 0

/-- A fixed Neumann row (`i < 6`) of the RT2 data embedding. -/
lemma neumannEmbeddingEdge2RT2_apply_fixed (gN : Fin 6 → ℝ) (j : Fin 6) :
    neumannEmbeddingEdge2RT2 gN ⟨(j : ℕ), by have := j.isLt; omega⟩ = gN j := by
  have h : (j : ℕ) < 6 := by have := j.isLt; omega
  simp [neumannEmbeddingEdge2RT2, h]

/-- A non-fixed row of the RT2 data embedding is zero. -/
lemma neumannEmbeddingEdge2RT2_apply_of_not_fixed (gN : Fin 6 → ℝ) (i : Fin 15)
    (hi : ¬ (i : ℕ) < 6) :
    neumannEmbeddingEdge2RT2 gN i = 0 := by
  simp [neumannEmbeddingEdge2RT2, hi]

/-- Lift the RT2 Neumann embedding through the reference left inverse:
`c_N = dofLeftInverseRT2R * e`. -/
noncomputable def cNEdge2RT2 (gN : Fin 6 → ℝ) : Fin 15 → ℝ :=
  dofLeftInverseRT2R.mulVec (neumannEmbeddingEdge2RT2 gN)

/-- Weak-Dirichlet pressure load on edge 2, built from the three reference
boundary face-moment rows `6,7,8`.  Edge 2 has free flux moments, so this
functional enters the reduced KKT right-hand side through `F2RT2ᵀ * G_D`. -/
noncomputable def weakDirichletLoadEdge2RT2 (gD : Fin 3 → ℝ) : Fin 15 → ℝ :=
  weakDirichletLoadRT2 2 gD

/-- The edge-2 load is the explicit face-moment sum on rows `6,7,8`. -/
lemma weakDirichletLoadEdge2RT2_apply (gD : Fin 3 → ℝ) (i : Fin 15) :
    weakDirichletLoadEdge2RT2 gD i =
      ∑ j : Fin 3,
        gD j * ((dofMatrixRT2 ⟨6 + (j : ℕ), by have := j.isLt; omega⟩ i : ℚ) : ℝ) := by
  simp [weakDirichletLoadEdge2RT2, weakDirichletLoadRT2]

/-- The RT2 flux coefficient vector with prescribed edge-0,1 Neumann moments
and free weak-Dirichlet edge-2/interior coordinates: `c = c_N + F2RT2 * x`. -/
noncomputable def edge2RT2FluxWithData (gN : Fin 6 → ℝ) (x : Fin 9 → ℝ) :
    Fin 15 → ℝ :=
  cNEdge2RT2 gN + F2RT2.mulVec x

/-- The free-coordinate part of the selection matrix vanishes on the fixed
Neumann rows `0..5`. -/
lemma fixedRowEdge2RT2_mul_F2RT2_mulVec_apply (x : Fin 9 → ℝ) (j : Fin 6) :
    ((dofMatrixRT2R * F2RT2).mulVec x)
      ⟨(j : ℕ), by have := j.isLt; omega⟩ = 0 := by
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  rw [dofMatrixRT2R_mul_F2RT2_apply]
  have hne :
      (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin 15) ≠ freeRowEdge2RT2 k := by
    fin_cases j <;> fin_cases k <;> simp [freeRowEdge2RT2]
  simp [hne]

/-- The constructed RT2 flux reproduces the prescribed edge-0,1 Neumann
moments in rows `0..5`. -/
theorem edge2RT2FluxWithData_fixed_faceMoment (gN : Fin 6 → ℝ)
    (x : Fin 9 → ℝ) (j : Fin 6) :
    (dofMatrixRT2R.mulVec (edge2RT2FluxWithData gN x))
        ⟨(j : ℕ), by have := j.isLt; omega⟩ = gN j := by
  rw [edge2RT2FluxWithData, Matrix.mulVec_add, cNEdge2RT2, Matrix.mulVec_mulVec,
    dofMatrixRT2R_mul_left_inverse, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hsel := fixedRowEdge2RT2_mul_F2RT2_mulVec_apply x j
  rw [Pi.add_apply, hsel, add_zero]
  exact neumannEmbeddingEdge2RT2_apply_fixed gN j

/-- Mixed RT2 system with weak-Dirichlet on edge 2 and essential-Neumann on
edges 0 and 1, inhomogeneous Neumann data `gN : Fin 6 → ℝ`, weak-Dirichlet
pressure load `gD : Fin 3 → ℝ`, and right-hand side `(rhs0, rhs1)` has a unique
solution.  The reconstructed flux has fixed face moments equal to `gN` in rows
`0..5`. -/
theorem mixed_rt2_edge2_weak_dirichlet_neumann_exists_unique (a b c : ℝ)
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (gN : Fin 6 → ℝ) (gD : Fin 3 → ℝ)
    (rhs0 : Fin 9 → ℝ) (rhs1 : Fin 6 → ℝ) :
    ∃! z : (Fin 9 → ℝ) × (Fin 6 → ℝ),
      kktMap (F2RT2ᵀ * rt2MassMatrix a b c * F2RT2)
          (F2RT2ᵀ * weakConstraintMatrixRT2) z =
        ((rhs0 - F2RT2ᵀ.mulVec ((rt2MassMatrix a b c).mulVec (cNEdge2RT2 gN))
            - F2RT2ᵀ.mulVec (weakDirichletLoadEdge2RT2 gD), rhs1)) ∧
      ∀ j : Fin 6,
        (dofMatrixRT2R.mulVec (edge2RT2FluxWithData gN z.1))
          ⟨(j : ℕ), by have := j.isLt; omega⟩ = gN j := by
  have hb := mixed_edge2_rt2_kkt_weak_exists_unique a b c ha hdet
    ((rhs0 - F2RT2ᵀ.mulVec ((rt2MassMatrix a b c).mulVec (cNEdge2RT2 gN))
      - F2RT2ᵀ.mulVec (weakDirichletLoadEdge2RT2 gD), rhs1))
  obtain ⟨z, hz, huniq⟩ := hb
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · intro j
    exact edge2RT2FluxWithData_fixed_faceMoment gN z.1 j
  · intro w hw
    exact huniq w hw.1

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.F2RT2_mulVec_injective
#print axioms HOFVM.PFRTTri.F2RT2_transpose_constraintMatrixRT2R_mulVec_injective
#print axioms HOFVM.PFRTTri.F2RT2_transpose_weakConstraintMatrixRT2_mulVec_injective
#print axioms HOFVM.PFRTTri.mixed_edge2_rt2_kkt_bijective
#print axioms HOFVM.PFRTTri.mixed_edge2_rt2_kkt_weak_bijective
#print axioms HOFVM.PFRTTri.mixed_edge2_rt2_kkt_exists_unique
#print axioms HOFVM.PFRTTri.mixed_edge2_rt2_kkt_weak_exists_unique
#print axioms HOFVM.PFRTTri.neumannEmbeddingEdge2RT2_apply_fixed
#print axioms HOFVM.PFRTTri.neumannEmbeddingEdge2RT2_apply_of_not_fixed
#print axioms HOFVM.PFRTTri.fixedRowEdge2RT2_mul_F2RT2_mulVec_apply
#print axioms HOFVM.PFRTTri.edge2RT2FluxWithData_fixed_faceMoment
#print axioms HOFVM.PFRTTri.mixed_rt2_edge2_weak_dirichlet_neumann_exists_unique
