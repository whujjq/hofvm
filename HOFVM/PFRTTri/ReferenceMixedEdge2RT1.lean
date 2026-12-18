/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceWeakConstraintBridge
import HOFVM.PFRTTri.ReferenceWeakDirichletLoad
import HOFVM.PFRTTri.ReferenceReducedKKT

/-!
# RT1 mixed partition with weak-Dirichlet on edge 2

This is the third mixed partition of the reference `RT_1` cell, complementary
to the spec-correct partitions of `ReferenceMixedSpecWeakDirichlet`:

- edge 2 is **weak-Dirichlet**: its boundary face-flux moments are free, so the
  free reference moment rows are `4, 5, 6, 7` (edge-2 face moments `4, 5` and
  the two interior moments `6, 7`);
- edges 0 and 1 are **essential-Neumann**: their face-flux moments in rows
  `0, 1, 2, 3` are fixed to prescribed data.

We construct the free-coordinate map `F2` from columns `4, 5, 6, 7` of the RT1
left inverse, prove injectivity of `F2` and of the reduced unweighted and weak
mass-weighted constraints, transfer the reduced KKT bijectivity and
existence-uniqueness theorems, and build the boundary-data interface with
essential-Neumann embedding on rows `0..3` and the weak-Dirichlet load on
edge 2 built from reference face-moment rows `4, 5`.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Free rows `4, 5, 6, 7`: weak-Dirichlet on edge 2 -/

/-- Selected free moment rows for the edge-2 weak-Dirichlet RT1 mixed
partition: edge-2 boundary moments `4, 5` and the interior moments `6, 7`. -/
def freeRowEdge2RT1 : Fin 4 → Fin 8 := ![4, 5, 6, 7]

lemma freeRowEdge2RT1_injective : Function.Injective freeRowEdge2RT1 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [freeRowEdge2RT1] at h ⊢

/-- Free-coordinate map: column `j` is column `freeRowEdge2RT1 j` of
`dofLeftInverseRT1R`. -/
noncomputable def F2 : Matrix (Fin 8) (Fin 4) ℝ :=
  fun i j => dofLeftInverseRT1R i (freeRowEdge2RT1 j)

/-- `dofMatrixRT1R * F2` is the selection matrix keeping rows `4, 5, 6, 7`. -/
lemma dofMatrixRT1R_mul_F2_apply (i : Fin 8) (j : Fin 4) :
    (dofMatrixRT1R * F2) i j =
      if i = freeRowEdge2RT1 j then (1 : ℝ) else 0 := by
  have h : (dofMatrixRT1R * F2) i j =
      (dofMatrixRT1R * dofLeftInverseRT1R) i (freeRowEdge2RT1 j) := by
    simp [F2, Matrix.mul_apply]
  rw [h, dofMatrixRT1R_mul_left_inverse]
  by_cases hij : i = freeRowEdge2RT1 j
  · subst hij
    simp
  · simp [hij]

lemma dofMatrixRT1R_mul_F2_mulVec_apply (x : Fin 4 → ℝ) (j : Fin 4) :
    ((dofMatrixRT1R * F2).mulVec x) (freeRowEdge2RT1 j) = x j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [dofMatrixRT1R_mul_F2_apply]
    simp
  · intro k _ hkj
    rw [dofMatrixRT1R_mul_F2_apply]
    have hne : freeRowEdge2RT1 j ≠ freeRowEdge2RT1 k :=
      fun h => hkj (freeRowEdge2RT1_injective h).symm
    simp [hne]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- `F2` has injective `mulVec`. -/
theorem F2_mulVec_injective : Function.Injective F2.mulVec := by
  intro x y hxy
  have h : (dofMatrixRT1R * F2).mulVec x =
      (dofMatrixRT1R * F2).mulVec y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg dofMatrixRT1R.mulVec hxy
  ext j
  have hj := congrFun h (freeRowEdge2RT1 j)
  rw [dofMatrixRT1R_mul_F2_mulVec_apply,
    dofMatrixRT1R_mul_F2_mulVec_apply] at hj
  exact hj

/-- Explicit reduced constraint matrix `F2ᵀ * constraintMatrixRT1`. -/
lemma F2_transpose_mul_constraintMatrixRT1 :
    F2ᵀ * constraintMatrixRT1 = !![
      6, -12, 0;
      12, -12, -24;
      24, -48, -24;
      24, -24, -48
    ] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [F2, freeRowEdge2RT1, constraintMatrixRT1, divergenceMatrixRT1,
      dofLeftInverseRT1R, dofLeftInverse, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ] <;>
    norm_num

/-- The reduced constraint `F2ᵀ * constraintMatrixRT1` has full column rank. -/
theorem F2_transpose_constraintMatrixRT1_mulVec_injective :
    Function.Injective ((F2ᵀ * constraintMatrixRT1).mulVec) := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [F2_transpose_mul_constraintMatrixRT1] at h0 h1 h2
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three] at h0 h1 h2
  ext i
  fin_cases i <;> simp
  all_goals linarith

/-- The weak RT1 reduced constraint `F2ᵀ * weakConstraintMatrixRT1` has full
column rank. -/
theorem F2_transpose_weakConstraintMatrixRT1_mulVec_injective :
    Function.Injective ((F2ᵀ * weakConstraintMatrixRT1).mulVec) := by
  have h : F2ᵀ * weakConstraintMatrixRT1 =
      (F2ᵀ * constraintMatrixRT1) * pressureMassMatrixP1 := by
    simp [weakConstraintMatrixRT1, Matrix.mul_assoc]
  rw [h]
  exact mulVec_mul_injective
    F2_transpose_constraintMatrixRT1_mulVec_injective
    pressureMassMatrixP1_mulVec_injective

/-! ## Reduced KKT bijectivity and existence-uniqueness -/

/-- Concrete RT1 mixed (weak-Dirichlet on edge 2, essential-Neumann on edges
0,1) reduced KKT map is bijective. -/
theorem mixed_edge2_rt1_kkt_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (F2ᵀ * rt1MassMatrix a b c * F2)
        (F2ᵀ * constraintMatrixRT1)) :=
  reduced_kkt_bijective (rt1MassMatrix_quadPosDef ha hdet)
    F2_mulVec_injective
    F2_transpose_constraintMatrixRT1_mulVec_injective

/-- RT1 edge-2 mixed reduced KKT map with the weak mass-weighted constraint is
bijective. -/
theorem mixed_edge2_rt1_kkt_weak_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (F2ᵀ * rt1MassMatrix a b c * F2)
        (F2ᵀ * weakConstraintMatrixRT1)) :=
  reduced_kkt_bijective (rt1MassMatrix_quadPosDef ha hdet)
    F2_mulVec_injective
    F2_transpose_weakConstraintMatrixRT1_mulVec_injective

/-- RT1 edge-2 mixed reduced KKT system has a unique solution for every
right-hand side. -/
theorem mixed_edge2_rt1_kkt_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 4 → ℝ) × (Fin 3 → ℝ)) :
    ∃! z : (Fin 4 → ℝ) × (Fin 3 → ℝ),
      kktMap (F2ᵀ * rt1MassMatrix a b c * F2)
        (F2ᵀ * constraintMatrixRT1) z = rhs :=
  reduced_kkt_exists_unique (rt1MassMatrix_quadPosDef ha hdet)
    F2_mulVec_injective
    F2_transpose_constraintMatrixRT1_mulVec_injective rhs

/-- RT1 edge-2 mixed weak-constraint KKT system has a unique solution for every
right-hand side. -/
theorem mixed_edge2_rt1_kkt_weak_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 4 → ℝ) × (Fin 3 → ℝ)) :
    ∃! z : (Fin 4 → ℝ) × (Fin 3 → ℝ),
      kktMap (F2ᵀ * rt1MassMatrix a b c * F2)
        (F2ᵀ * weakConstraintMatrixRT1) z = rhs :=
  reduced_kkt_exists_unique (rt1MassMatrix_quadPosDef ha hdet)
    F2_mulVec_injective
    F2_transpose_weakConstraintMatrixRT1_mulVec_injective rhs

/-! ## Boundary data interface -/

/-- Embed the prescribed edge-0 and edge-1 Neumann face moments in rows
`0, 1, 2, 3` of the 8 reference RT1 face/interior moment rows.  The free rows
`4, 5, 6, 7` are set to zero. -/
def neumannEmbeddingEdge2RT1 (gN : Fin 4 → ℝ) : Fin 8 → ℝ :=
  fun i =>
    if h : (i : ℕ) < 4 then
      gN ⟨(i : ℕ), h⟩
    else 0

/-- A fixed Neumann row (`i < 4`) of the edge-2 RT1 data embedding. -/
lemma neumannEmbeddingEdge2RT1_apply_fixed (gN : Fin 4 → ℝ) (j : Fin 4) :
    neumannEmbeddingEdge2RT1 gN ⟨(j : ℕ), by have := j.isLt; omega⟩ = gN j := by
  have h : (j : ℕ) < 4 := j.isLt
  simp [neumannEmbeddingEdge2RT1, h]

/-- A non-fixed row of the edge-2 RT1 data embedding is zero. -/
lemma neumannEmbeddingEdge2RT1_apply_of_not_fixed (gN : Fin 4 → ℝ) (i : Fin 8)
    (hi : ¬ (i : ℕ) < 4) :
    neumannEmbeddingEdge2RT1 gN i = 0 := by
  simp [neumannEmbeddingEdge2RT1, hi]

/-- Lift the edge-2 RT1 Neumann embedding through the reference left inverse:
`c_N = dofLeftInverseRT1R * e`. -/
noncomputable def cNEdge2RT1 (gN : Fin 4 → ℝ) : Fin 8 → ℝ :=
  dofLeftInverseRT1R.mulVec (neumannEmbeddingEdge2RT1 gN)

/-- Weak-Dirichlet pressure load on edge 2, built from the two reference
boundary face-moment rows `4, 5`.  In this partition edge 2 has free flux
moments, so this functional enters the reduced KKT right-hand side through
`F2ᵀ * G_D`. -/
noncomputable def weakDirichletLoadEdge2RT1 (gD : Fin 2 → ℝ) : Fin 8 → ℝ :=
  weakDirichletLoadRT1 2 gD

/-- The RT1 flux coefficient vector with prescribed Neumann moments on edges
0,1 and free weak-Dirichlet/interior coordinates: `c = c_N + F2 * x`. -/
noncomputable def edge2RT1FluxWithData (gN : Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    Fin 8 → ℝ :=
  cNEdge2RT1 gN + F2.mulVec x

/-- The free-coordinate part of the selection matrix vanishes on the fixed
Neumann rows `0, 1, 2, 3`. -/
lemma fixedRowEdge2RT1_mul_F2_mulVec_apply (x : Fin 4 → ℝ) (j : Fin 4) :
    ((dofMatrixRT1R * F2).mulVec x)
        ⟨(j : ℕ), by have := j.isLt; omega⟩ = 0 := by
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  rw [dofMatrixRT1R_mul_F2_apply]
  have hne : (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin 8) ≠ freeRowEdge2RT1 k := by
    fin_cases j <;> fin_cases k <;> simp [freeRowEdge2RT1]
  simp [hne]

/-- The constructed RT1 flux reproduces the prescribed Neumann moments in
rows `0..3`. -/
theorem edge2RT1FluxWithData_fixed_faceMoment (gN : Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (j : Fin 4) :
    (dofMatrixRT1R.mulVec (edge2RT1FluxWithData gN x))
        ⟨(j : ℕ), by have := j.isLt; omega⟩ = gN j := by
  rw [edge2RT1FluxWithData, Matrix.mulVec_add, cNEdge2RT1, Matrix.mulVec_mulVec,
    dofMatrixRT1R_mul_left_inverse, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hsel := fixedRowEdge2RT1_mul_F2_mulVec_apply x j
  rw [Pi.add_apply, hsel, add_zero]
  exact neumannEmbeddingEdge2RT1_apply_fixed gN j

/-- RT1 mixed system with weak-Dirichlet on edge 2 and essential-Neumann on
edges 0 and 1, with inhomogeneous Neumann data `gN`, weak-Dirichlet pressure
load `gD`, and right-hand side `(rhs0, rhs1)` has a unique solution.  The fixed
Neumann face moments of the reconstructed flux equal `gN`. -/
theorem mixed_rt1_edge2_weak_dirichlet_neumann_exists_unique (a b c : ℝ)
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (gN : Fin 4 → ℝ) (gD : Fin 2 → ℝ)
    (rhs0 : Fin 4 → ℝ) (rhs1 : Fin 3 → ℝ) :
    ∃! z : (Fin 4 → ℝ) × (Fin 3 → ℝ),
      kktMap (F2ᵀ * rt1MassMatrix a b c * F2)
          (F2ᵀ * weakConstraintMatrixRT1) z =
        ((rhs0 - F2ᵀ.mulVec ((rt1MassMatrix a b c).mulVec (cNEdge2RT1 gN))
            - F2ᵀ.mulVec (weakDirichletLoadEdge2RT1 gD), rhs1)) ∧
      ∀ j : Fin 4,
        (dofMatrixRT1R.mulVec (edge2RT1FluxWithData gN z.1))
          ⟨(j : ℕ), by have := j.isLt; omega⟩ = gN j := by
  have hb := mixed_edge2_rt1_kkt_weak_exists_unique a b c ha hdet
    ((rhs0 - F2ᵀ.mulVec ((rt1MassMatrix a b c).mulVec (cNEdge2RT1 gN))
      - F2ᵀ.mulVec (weakDirichletLoadEdge2RT1 gD), rhs1))
  obtain ⟨z, hz, huniq⟩ := hb
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · intro j
    exact edge2RT1FluxWithData_fixed_faceMoment gN z.1 j
  · intro w hw
    exact huniq w hw.1

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.F2_mulVec_injective
#print axioms HOFVM.PFRTTri.F2_transpose_constraintMatrixRT1_mulVec_injective
#print axioms HOFVM.PFRTTri.F2_transpose_weakConstraintMatrixRT1_mulVec_injective
#print axioms HOFVM.PFRTTri.mixed_edge2_rt1_kkt_bijective
#print axioms HOFVM.PFRTTri.mixed_edge2_rt1_kkt_weak_bijective
#print axioms HOFVM.PFRTTri.mixed_edge2_rt1_kkt_exists_unique
#print axioms HOFVM.PFRTTri.mixed_edge2_rt1_kkt_weak_exists_unique
#print axioms HOFVM.PFRTTri.mixed_rt1_edge2_weak_dirichlet_neumann_exists_unique
