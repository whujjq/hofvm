/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceMixedRT1
import HOFVM.PFRTTri.ReferenceMixedRT2

/-!
# Inhomogeneous mixed-boundary data

For the concrete RT1/RT2 mixed spaces (Dirichlet on edge 0), lift arbitrary
edge-0 face-moment data into the fixed moment coordinates, then shift its mass
contribution out of the reduced KKT right-hand side.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def edge0DataEmbeddingRT1 (g : Fin 2 → ℝ) : Fin 8 → ℝ :=
  fun i => if h : (i : ℕ) < 2 then g ⟨i, h⟩ else 0

noncomputable def edge0FaceLiftRT1 (g : Fin 2 → ℝ) : Fin 8 → ℝ :=
  dofLeftInverseRT1R.mulVec (edge0DataEmbeddingRT1 g)

noncomputable def mixedRT1FluxWithData (g : Fin 2 → ℝ) (x : Fin 6 → ℝ) : Fin 8 → ℝ :=
  edge0FaceLiftRT1 g + F.mulVec x

theorem mixedRT1FluxWithData_faceMoment (g : Fin 2 → ℝ) (x : Fin 6 → ℝ) (j : Fin 2) :
    (dofMatrixRT1R.mulVec (mixedRT1FluxWithData g x))
      ⟨(j : ℕ), by have := j.isLt; omega⟩ = g j := by
  rw [mixedRT1FluxWithData, Matrix.mulVec_add, edge0FaceLiftRT1,
    Matrix.mulVec_mulVec, dofMatrixRT1R_mul_left_inverse, Matrix.one_mulVec,
    Matrix.mulVec_mulVec]
  have hsel : ((dofMatrixRT1R * F).mulVec x)
      ⟨(j : ℕ), by have := j.isLt; omega⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro k _
    rw [dofMatrixRT1R_mul_F_apply]
    have hne : (j : ℕ) ≠ (k : ℕ) + 2 := by
      have := j.isLt; have := k.isLt; omega
    simp [hne]
  rw [Pi.add_apply, hsel, add_zero]
  simp [edge0DataEmbeddingRT1, j.isLt]

theorem mixed_rt1_kkt_with_edge0_data_exists_unique (a b c : ℝ)
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (g : Fin 2 → ℝ) (rhs0 : Fin 6 → ℝ) (rhs1 : Fin 3 → ℝ) :
    ∃! z : (Fin 6 → ℝ) × (Fin 3 → ℝ),
      kktMap (Fᵀ * rt1MassMatrix a b c * F) (Fᵀ * constraintMatrixRT1) z =
        ((rhs0 - Fᵀ.mulVec ((rt1MassMatrix a b c).mulVec (edge0FaceLiftRT1 g)), rhs1)) ∧
      ∀ j : Fin 2,
        (dofMatrixRT1R.mulVec (mixedRT1FluxWithData g z.1))
          ⟨(j : ℕ), by have := j.isLt; omega⟩ = g j := by
  have hb := mixed_rt1_kkt_exists_unique a b c ha hdet
    ((rhs0 - Fᵀ.mulVec ((rt1MassMatrix a b c).mulVec (edge0FaceLiftRT1 g)), rhs1))
  obtain ⟨z, hz, huniq⟩ := hb
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · intro j
    exact mixedRT1FluxWithData_faceMoment g z.1 j
  · intro w hw
    exact huniq w hw.1

noncomputable def edge0DataEmbeddingRT2 (g : Fin 3 → ℝ) : Fin 15 → ℝ :=
  fun i => if h : (i : ℕ) < 3 then g ⟨i, h⟩ else 0

noncomputable def edge0FaceLiftRT2 (g : Fin 3 → ℝ) : Fin 15 → ℝ :=
  dofLeftInverseRT2R.mulVec (edge0DataEmbeddingRT2 g)

noncomputable def mixedRT2FluxWithData (g : Fin 3 → ℝ) (x : Fin 12 → ℝ) : Fin 15 → ℝ :=
  edge0FaceLiftRT2 g + FRT2.mulVec x

theorem mixedRT2FluxWithData_faceMoment (g : Fin 3 → ℝ) (x : Fin 12 → ℝ) (j : Fin 3) :
    (dofMatrixRT2R.mulVec (mixedRT2FluxWithData g x))
      ⟨(j : ℕ), by have := j.isLt; omega⟩ = g j := by
  rw [mixedRT2FluxWithData, Matrix.mulVec_add, edge0FaceLiftRT2,
    Matrix.mulVec_mulVec, dofMatrixRT2R_mul_left_inverse, Matrix.one_mulVec,
    Matrix.mulVec_mulVec]
  have hsel : ((dofMatrixRT2R * FRT2).mulVec x)
      ⟨(j : ℕ), by have := j.isLt; omega⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro k _
    rw [dofMatrixRT2R_mul_F_apply]
    have hne : (j : ℕ) ≠ (k : ℕ) + 3 := by
      have := j.isLt; have := k.isLt; omega
    simp [hne]
  rw [Pi.add_apply, hsel, add_zero]
  simp [edge0DataEmbeddingRT2, j.isLt]

theorem mixed_rt2_kkt_with_edge0_data_exists_unique (a b c : ℝ)
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (g : Fin 3 → ℝ) (rhs0 : Fin 12 → ℝ) (rhs1 : Fin 6 → ℝ) :
    ∃! z : (Fin 12 → ℝ) × (Fin 6 → ℝ),
      kktMap (FRT2ᵀ * rt2MassMatrix a b c * FRT2)
          (FRT2ᵀ * constraintMatrixRT2R) z =
        ((rhs0 - FRT2ᵀ.mulVec ((rt2MassMatrix a b c).mulVec (edge0FaceLiftRT2 g)), rhs1)) ∧
      ∀ j : Fin 3,
        (dofMatrixRT2R.mulVec (mixedRT2FluxWithData g z.1))
          ⟨(j : ℕ), by have := j.isLt; omega⟩ = g j := by
  have hb := mixed_rt2_kkt_exists_unique a b c ha hdet
    ((rhs0 - FRT2ᵀ.mulVec ((rt2MassMatrix a b c).mulVec (edge0FaceLiftRT2 g)), rhs1))
  obtain ⟨z, hz, huniq⟩ := hb
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · intro j
    exact mixedRT2FluxWithData_faceMoment g z.1 j
  · intro w hw
    exact huniq w hw.1

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.mixed_rt1_kkt_with_edge0_data_exists_unique
#print axioms HOFVM.PFRTTri.mixed_rt2_kkt_with_edge0_data_exists_unique
end HOFVM.PFRTTri
