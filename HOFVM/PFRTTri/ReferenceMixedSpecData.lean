/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceMixedSpecWeakDirichlet
import HOFVM.PFRTTri.ReferenceWeakDirichletLoad

/-!
# Boundary-data interface for the spec-aligned mixed partition

In the spec-correct mixed partition of `ReferenceMixedSpecWeakDirichlet`:

- edge 0 is **weak-Dirichlet**: its boundary face-flux moments are free, and
  the boundary pressure load `G_D` enters the reduced KKT right-hand side;
- edges 1 and 2 are **essential-Neumann**: their boundary face-flux moments are
  fixed to prescribed values.

For `RT_1`, the fixed Neumann rows are `2, 3, 4, 5` and the free rows are
`0, 1, 6, 7`.  For `RT_2`, the fixed Neumann rows are `3, 4, 5, 6, 7, 8` and
the free rows are `0, 1, 2, 9, 10, 11, 12, 13, 14`.

The data embedding `e` places the prescribed Neumann face moments in the fixed
rows and is lifted to a flux coefficient vector by the corresponding reference
left inverse, `c_N = dofLeftInverseRT*R * e`.  Adding the free-coordinate map
then fixes exactly those Neumann moments:

`dofMatrixRT*R * (c_N + Fspec * x) = e + selection * x`.

For the weakly imposed Dirichlet edge 0, `G_D` is the boundary load built from
the reference face-moment rows `0,1` (RT1) or `0,1,2` (RT2); it affects the
reduced KKT right-hand side, not the fixed Neumann moment values.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## RT1 boundary data -/

/-- Embed the prescribed edge-1 and edge-2 Neumann face moments in rows
`2, 3, 4, 5` of the 8 reference RT1 face/interior moment rows.  The free rows
`0, 1, 6, 7` are set to zero. -/
def neumannEmbeddingSpecRT1 (gN : Fin 4 → ℝ) : Fin 8 → ℝ :=
  fun i =>
    if h : 2 ≤ (i : ℕ) ∧ (i : ℕ) < 6 then
      gN ⟨(i : ℕ) - 2, by have := i.isLt; omega⟩
    else 0

/-- A fixed Neumann row (`2 ≤ i < 6`) of the RT1 data embedding. -/
lemma neumannEmbeddingSpecRT1_apply_fixed (gN : Fin 4 → ℝ) (j : Fin 4) :
    neumannEmbeddingSpecRT1 gN ⟨(j : ℕ) + 2, by have := j.isLt; omega⟩ = gN j := by
  have h1 : 2 ≤ (j : ℕ) + 2 := by omega
  have h2 : (j : ℕ) + 2 < 6 := by have := j.isLt; omega
  simp [neumannEmbeddingSpecRT1, h1, h2]

/-- A non-fixed row of the RT1 data embedding is zero. -/
lemma neumannEmbeddingSpecRT1_apply_of_not_fixed (gN : Fin 4 → ℝ) (i : Fin 8)
    (hi : ¬ (2 ≤ (i : ℕ) ∧ (i : ℕ) < 6)) :
    neumannEmbeddingSpecRT1 gN i = 0 := by
  simp [neumannEmbeddingSpecRT1, hi]

/-- Lift the RT1 Neumann embedding through the reference left inverse:
`c_N = dofLeftInverseRT1R * e`. -/
noncomputable def cNSpecRT1 (gN : Fin 4 → ℝ) : Fin 8 → ℝ :=
  dofLeftInverseRT1R.mulVec (neumannEmbeddingSpecRT1 gN)

/-- Weak-Dirichlet pressure load on edge 0, built from the two reference
boundary face-moment rows `0,1`.  In the spec partition edge 0 has free flux
moments, so this functional enters the reduced KKT right-hand side through
`Fspecᵀ * G_D`. -/
noncomputable def weakDirichletLoadSpecRT1 (gD : Fin 2 → ℝ) : Fin 8 → ℝ :=
  weakDirichletLoadRT1 0 gD

/-- The RT1 flux coefficient vector with prescribed Neumann moments and free
weak-Dirichlet/interior coordinates: `c = c_N + Fspec * x`. -/
noncomputable def specRT1FluxWithData (gN : Fin 4 → ℝ) (x : Fin 4 → ℝ) : Fin 8 → ℝ :=
  cNSpecRT1 gN + Fspec.mulVec x

/-- The free-coordinate part of the selection matrix vanishes on the fixed
Neumann rows `2, 3, 4, 5`. -/
lemma fixedRowSpecRT1_mul_Fspec_mulVec_apply (x : Fin 4 → ℝ) (j : Fin 4) :
    ((dofMatrixRT1R * Fspec).mulVec x) ⟨(j : ℕ) + 2, by omega⟩ = 0 := by
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  rw [dofMatrixRT1R_mul_Fspec_apply]
  have hne : (⟨(j : ℕ) + 2, by omega⟩ : Fin 8) ≠ freeRowSpecRT1 k := by
    fin_cases j <;> fin_cases k <;> simp [freeRowSpecRT1]
  simp [hne]

/-- The constructed RT1 flux reproduces the prescribed Neumann moments in
rows `2..5`. -/
theorem specRT1FluxWithData_fixed_faceMoment (gN : Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (j : Fin 4) :
    (dofMatrixRT1R.mulVec (specRT1FluxWithData gN x))
        ⟨(j : ℕ) + 2, by omega⟩ = gN j := by
  rw [specRT1FluxWithData, Matrix.mulVec_add, cNSpecRT1, Matrix.mulVec_mulVec,
    dofMatrixRT1R_mul_left_inverse, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hsel := fixedRowSpecRT1_mul_Fspec_mulVec_apply x j
  rw [Pi.add_apply, hsel, add_zero]
  exact neumannEmbeddingSpecRT1_apply_fixed gN j

/-- Spec-correct mixed RT1 system (weak-Dirichlet on edge 0, essential-Neumann
on edges 1 and 2) with inhomogeneous Neumann data `gN`, weak-Dirichlet
pressure load `gD`, and right-hand side `(rhs0, rhs1)` has a unique solution.
The fixed Neumann face moments of the reconstructed flux equal `gN`. -/
theorem mixed_spec_rt1_weak_dirichlet_neumann_exists_unique (a b c : ℝ)
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (gN : Fin 4 → ℝ) (gD : Fin 2 → ℝ)
    (rhs0 : Fin 4 → ℝ) (rhs1 : Fin 3 → ℝ) :
    ∃! z : (Fin 4 → ℝ) × (Fin 3 → ℝ),
      kktMap (Fspecᵀ * rt1MassMatrix a b c * Fspec)
          (Fspecᵀ * weakConstraintMatrixRT1) z =
        ((rhs0 - Fspecᵀ.mulVec ((rt1MassMatrix a b c).mulVec (cNSpecRT1 gN))
            - Fspecᵀ.mulVec (weakDirichletLoadSpecRT1 gD), rhs1)) ∧
      ∀ j : Fin 4,
        (dofMatrixRT1R.mulVec (specRT1FluxWithData gN z.1))
          ⟨(j : ℕ) + 2, by omega⟩ = gN j := by
  have hb := mixed_spec_rt1_kkt_weak_exists_unique a b c ha hdet
    ((rhs0 - Fspecᵀ.mulVec ((rt1MassMatrix a b c).mulVec (cNSpecRT1 gN))
      - Fspecᵀ.mulVec (weakDirichletLoadSpecRT1 gD), rhs1))
  obtain ⟨z, hz, huniq⟩ := hb
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · intro j
    exact specRT1FluxWithData_fixed_faceMoment gN z.1 j
  · intro w hw
    exact huniq w hw.1

/-! ## RT2 boundary data -/

/-- Embed the prescribed edge-1 and edge-2 Neumann face moments in rows
`3, 4, 5, 6, 7, 8` of the 15 reference RT2 face/interior moment rows.  The free
rows `0, 1, 2, 9, 10, 11, 12, 13, 14` are set to zero. -/
def neumannEmbeddingSpecRT2 (gN : Fin 6 → ℝ) : Fin 15 → ℝ :=
  fun i =>
    if h : 3 ≤ (i : ℕ) ∧ (i : ℕ) < 9 then
      gN ⟨(i : ℕ) - 3, by have := i.isLt; omega⟩
    else 0

/-- A fixed Neumann row (`3 ≤ i < 9`) of the RT2 data embedding. -/
lemma neumannEmbeddingSpecRT2_apply_fixed (gN : Fin 6 → ℝ) (j : Fin 6) :
    neumannEmbeddingSpecRT2 gN ⟨(j : ℕ) + 3, by have := j.isLt; omega⟩ = gN j := by
  have h1 : 3 ≤ (j : ℕ) + 3 := by omega
  have h2 : (j : ℕ) + 3 < 9 := by have := j.isLt; omega
  simp [neumannEmbeddingSpecRT2, h1, h2]

/-- A non-fixed row of the RT2 data embedding is zero. -/
lemma neumannEmbeddingSpecRT2_apply_of_not_fixed (gN : Fin 6 → ℝ) (i : Fin 15)
    (hi : ¬ (3 ≤ (i : ℕ) ∧ (i : ℕ) < 9)) :
    neumannEmbeddingSpecRT2 gN i = 0 := by
  simp [neumannEmbeddingSpecRT2, hi]

/-- Lift the RT2 Neumann embedding through the reference left inverse:
`c_N = dofLeftInverseRT2R * e`. -/
noncomputable def cNSpecRT2 (gN : Fin 6 → ℝ) : Fin 15 → ℝ :=
  dofLeftInverseRT2R.mulVec (neumannEmbeddingSpecRT2 gN)

/-- Weak-Dirichlet pressure load on edge 0, built from the three reference
boundary face-moment rows `0,1,2`.  In the spec partition edge 0 has free flux
moments, so this functional enters the reduced KKT right-hand side through
`FRspec2ᵀ * G_D`. -/
noncomputable def weakDirichletLoadSpecRT2 (gD : Fin 3 → ℝ) : Fin 15 → ℝ :=
  weakDirichletLoadRT2 0 gD

/-- The RT2 flux coefficient vector with prescribed Neumann moments and free
weak-Dirichlet/interior coordinates: `c = c_N + FRspec2 * x`. -/
noncomputable def specRT2FluxWithData (gN : Fin 6 → ℝ) (x : Fin 9 → ℝ) : Fin 15 → ℝ :=
  cNSpecRT2 gN + FRspec2.mulVec x

/-- The free-coordinate part of the selection matrix vanishes on the fixed
Neumann rows `3, 4, 5, 6, 7, 8`. -/
lemma fixedRowSpecRT2_mul_FRspec2_mulVec_apply (x : Fin 9 → ℝ) (j : Fin 6) :
    ((dofMatrixRT2R * FRspec2).mulVec x) ⟨(j : ℕ) + 3, by omega⟩ = 0 := by
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  rw [dofMatrixRT2R_mul_FRspec2_apply]
  have hne : (⟨(j : ℕ) + 3, by omega⟩ : Fin 15) ≠ freeRowSpecRT2 k := by
    fin_cases j <;> fin_cases k <;> simp [freeRowSpecRT2]
  simp [hne]

/-- The constructed RT2 flux reproduces the prescribed Neumann moments in
rows `3..8`. -/
theorem specRT2FluxWithData_fixed_faceMoment (gN : Fin 6 → ℝ) (x : Fin 9 → ℝ)
    (j : Fin 6) :
    (dofMatrixRT2R.mulVec (specRT2FluxWithData gN x))
        ⟨(j : ℕ) + 3, by omega⟩ = gN j := by
  rw [specRT2FluxWithData, Matrix.mulVec_add, cNSpecRT2, Matrix.mulVec_mulVec,
    dofMatrixRT2R_mul_left_inverse, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hsel := fixedRowSpecRT2_mul_FRspec2_mulVec_apply x j
  rw [Pi.add_apply, hsel, add_zero]
  exact neumannEmbeddingSpecRT2_apply_fixed gN j

/-- Spec-correct mixed RT2 system (weak-Dirichlet on edge 0, essential-Neumann
on edges 1 and 2) with inhomogeneous Neumann data `gN`, weak-Dirichlet
pressure load `gD`, and right-hand side `(rhs0, rhs1)` has a unique solution.
The fixed Neumann face moments of the reconstructed flux equal `gN`. -/
theorem mixed_spec_rt2_weak_dirichlet_neumann_exists_unique (a b c : ℝ)
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (gN : Fin 6 → ℝ) (gD : Fin 3 → ℝ)
    (rhs0 : Fin 9 → ℝ) (rhs1 : Fin 6 → ℝ) :
    ∃! z : (Fin 9 → ℝ) × (Fin 6 → ℝ),
      kktMap (FRspec2ᵀ * rt2MassMatrix a b c * FRspec2)
          (FRspec2ᵀ * weakConstraintMatrixRT2) z =
        ((rhs0 - FRspec2ᵀ.mulVec ((rt2MassMatrix a b c).mulVec (cNSpecRT2 gN))
            - FRspec2ᵀ.mulVec (weakDirichletLoadSpecRT2 gD), rhs1)) ∧
      ∀ j : Fin 6,
        (dofMatrixRT2R.mulVec (specRT2FluxWithData gN z.1))
          ⟨(j : ℕ) + 3, by omega⟩ = gN j := by
  have hb := mixed_spec_rt2_kkt_weak_exists_unique a b c ha hdet
    ((rhs0 - FRspec2ᵀ.mulVec ((rt2MassMatrix a b c).mulVec (cNSpecRT2 gN))
      - FRspec2ᵀ.mulVec (weakDirichletLoadSpecRT2 gD), rhs1))
  obtain ⟨z, hz, huniq⟩ := hb
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · intro j
    exact specRT2FluxWithData_fixed_faceMoment gN z.1 j
  · intro w hw
    exact huniq w hw.1

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.neumannEmbeddingSpecRT1_apply_fixed
#print axioms HOFVM.PFRTTri.neumannEmbeddingSpecRT1_apply_of_not_fixed
#print axioms HOFVM.PFRTTri.fixedRowSpecRT1_mul_Fspec_mulVec_apply
#print axioms HOFVM.PFRTTri.specRT1FluxWithData_fixed_faceMoment
#print axioms HOFVM.PFRTTri.mixed_spec_rt1_weak_dirichlet_neumann_exists_unique
#print axioms HOFVM.PFRTTri.neumannEmbeddingSpecRT2_apply_fixed
#print axioms HOFVM.PFRTTri.neumannEmbeddingSpecRT2_apply_of_not_fixed
#print axioms HOFVM.PFRTTri.fixedRowSpecRT2_mul_FRspec2_mulVec_apply
#print axioms HOFVM.PFRTTri.specRT2FluxWithData_fixed_faceMoment
#print axioms HOFVM.PFRTTri.mixed_spec_rt2_weak_dirichlet_neumann_exists_unique
