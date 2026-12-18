/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGlobalCoupledAssembly
import HOFVM.PFRTTri.ReferenceRTDofReal
import HOFVM.PFRTTri.ReferenceRT2KKT

/-!
# Two-cell `RT_2` all-moment shared-face continuity instance

This is the `r=2` analog of `ReferenceGlobalContinuityRT1.lean`.  Each cell has
the `RT_2` flux coordinate `Fin 15 → ℝ` (the coordinate of `rt2MassMatrix` and
`constraintMatrixRT2R`).  The shared reference face is edge `1` (the diagonal
`x 0 + x 1 = 1`), whose three face moments are rows `3,4,5` of the reference
`RT_2` moment/DOF matrix `dofMatrixRT2R`.

The continuity matrix `sharedFaceMomentRT2C` is

* cell `0`: `C ((0, j), k) = dofMatrixRT2R (3 + k) j`;
* cell `1`: the same three rows with the opposite sign.

Thus `C.mulVec uC = 0` is the difference-zero convention for all three
shared-edge moments.

Unlike `RT_1`, rows `0, 2, 5` of `constraintMatrixRT2R` are zero but rows
`3, 4, 5` are not.  Evaluating the stacked constraint at the zero constraint
rows `(cell 0, 0)`, `(cell 0, 2)`, `(cell 0, 5)` isolates the three continuity
multipliers through the triangular `3 × 3` minor

  `[[1, 0, 0], [1/2, 1/6, 0], [1/3, 1/6, 1/30]]`

whose diagonal entries are all nonzero.  Hence `uC = 0`; the local
block-diagonal constraint is injective, so the stacked constraint is injective.
The generic coupled KKT theorems then give bijectivity and existence/uniqueness
for the concrete two-cell `RT_2` all-moment instance.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Zero rows `0, 2, 5` of the local `RT_2` constraint -/

/-- Rows `0`, `2` and `5` of the reference `RT_2` pressure constraint are zero. -/
lemma constraintMatrixRT2R_apply_shared (r : Fin 15)
    (hr : r = (0 : Fin 15) ∨ r = (2 : Fin 15) ∨ r = (5 : Fin 15))
    (j : Fin 6) : constraintMatrixRT2R r j = 0 := by
  rcases hr with rfl | rfl | rfl <;> fin_cases j <;>
    simp [constraintMatrixRT2R]

/-! ## The shared-face all-moment continuity matrix -/

/-- All-moment continuity matrix for the three shared reference face moments
(rows `3,4,5` of `dofMatrixRT2R`) of edge `1`.

The first cell carries the three face-moment rows and the second cell carries
their negatives, so `sharedFaceMomentRT2C.mulVec uC = 0` is the difference-zero
convention `moment_0 - moment_1 = 0` for all three shared moments. -/
noncomputable def sharedFaceMomentRT2C : Matrix (Fin 2 × Fin 15) (Fin 3) ℝ :=
  fun x k =>
    if x.1 = 0 then
      dofMatrixRT2R ⟨k.val + 3, by omega⟩ x.2
    else
      -(dofMatrixRT2R ⟨k.val + 3, by omega⟩ x.2)

/-- Action of `sharedFaceMomentRT2C` on reference row `0` of cell `0`. -/
lemma sharedFaceMomentRT2C_mulVec_cell0_row0 (uC : Fin 3 → ℝ) :
    (sharedFaceMomentRT2C.mulVec uC) ((0 : Fin 2), (0 : Fin 15)) = uC 0 := by
  simp [Matrix.mulVec, dotProduct, sharedFaceMomentRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]

/-- Action of `sharedFaceMomentRT2C` on reference row `2` of cell `0`. -/
lemma sharedFaceMomentRT2C_mulVec_cell0_row2 (uC : Fin 3 → ℝ) :
    (sharedFaceMomentRT2C.mulVec uC) ((0 : Fin 2), (2 : Fin 15)) =
      (1 / 2 : ℝ) * uC 0 + (1 / 6 : ℝ) * uC 1 := by
  simp [Matrix.mulVec, dotProduct, sharedFaceMomentRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]

/-- Action of `sharedFaceMomentRT2C` on reference row `5` of cell `0`. -/
lemma sharedFaceMomentRT2C_mulVec_cell0_row5 (uC : Fin 3 → ℝ) :
    (sharedFaceMomentRT2C.mulVec uC) ((0 : Fin 2), (5 : Fin 15)) =
      (1 / 3 : ℝ) * uC 0 + (1 / 6 : ℝ) * uC 1 + (1 / 30 : ℝ) * uC 2 := by
  simp [Matrix.mulVec, dotProduct, sharedFaceMomentRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]
  ring

/-! ## Local zero rows and separation -/

/-- The local block-diagonal constraint vanishes on the shared zero constraint
rows `0`, `2`, `5` of cell `0`. -/
lemma blockDiagRect_constraintMatrixRT2_mulVec_apply_cell0
    (r : Fin 15) (hr : r = (0 : Fin 15) ∨ r = (2 : Fin 15) ∨ r = (5 : Fin 15))
    (uL : Fin 2 × Fin 6 → ℝ) :
    ((blockDiagRect (fun _ : Fin 2 => constraintMatrixRT2R)).mulVec uL)
      ((0 : Fin 2), r) = 0 := by
  have hrow : ∀ c : Fin 2 × Fin 6,
      (blockDiagRect (fun _ : Fin 2 => constraintMatrixRT2R))
        ((0 : Fin 2), r) c = 0 := by
    intro c
    obtain ⟨cell, j⟩ := c
    by_cases hc : (0 : Fin 2) = cell
    · subst hc
      simp [blockDiagRect, constraintMatrixRT2R_apply_shared r hr]
    · simp [blockDiagRect, hc]
  simp [Matrix.mulVec, dotProduct, hrow]

/-- The continuity multipliers are separated from the local pressure
constraints: if a local constraint vector plus a continuity vector is zero,
the continuity vector is zero. -/
theorem sharedFaceMomentRT2C_separation
    (uL : Fin 2 × Fin 6 → ℝ) (uC : Fin 3 → ℝ)
    (h : (blockDiagRect (fun _ : Fin 2 => constraintMatrixRT2R)).mulVec uL +
        sharedFaceMomentRT2C.mulVec uC = 0) :
    uC = 0 := by
  have h0 : ((blockDiagRect (fun _ : Fin 2 => constraintMatrixRT2R)).mulVec uL +
      sharedFaceMomentRT2C.mulVec uC) ((0 : Fin 2), (0 : Fin 15)) = 0 := by
    have := congrFun h ((0 : Fin 2), (0 : Fin 15))
    simpa using this
  have h2 : ((blockDiagRect (fun _ : Fin 2 => constraintMatrixRT2R)).mulVec uL +
      sharedFaceMomentRT2C.mulVec uC) ((0 : Fin 2), (2 : Fin 15)) = 0 := by
    have := congrFun h ((0 : Fin 2), (2 : Fin 15))
    simpa using this
  have h5 : ((blockDiagRect (fun _ : Fin 2 => constraintMatrixRT2R)).mulVec uL +
      sharedFaceMomentRT2C.mulVec uC) ((0 : Fin 2), (5 : Fin 15)) = 0 := by
    have := congrFun h ((0 : Fin 2), (5 : Fin 15))
    simpa using this
  rw [Pi.add_apply, blockDiagRect_constraintMatrixRT2_mulVec_apply_cell0
      (0 : Fin 15) (Or.inl rfl) uL, sharedFaceMomentRT2C_mulVec_cell0_row0] at h0
  rw [Pi.add_apply, blockDiagRect_constraintMatrixRT2_mulVec_apply_cell0
      (2 : Fin 15) (Or.inr (Or.inl rfl)) uL,
    sharedFaceMomentRT2C_mulVec_cell0_row2] at h2
  rw [Pi.add_apply, blockDiagRect_constraintMatrixRT2_mulVec_apply_cell0
      (5 : Fin 15) (Or.inr (Or.inr rfl)) uL,
    sharedFaceMomentRT2C_mulVec_cell0_row5] at h5
  simp only [zero_add] at h0 h2 h5
  have hC0 : uC 0 = 0 := by linarith
  have hC1 : uC 1 = 0 := by linarith
  have hC2 : uC 2 = 0 := by linarith
  funext k
  fin_cases k
  · simpa using hC0
  · simpa using hC1
  · simpa using hC2

/-- The all-moment continuity matrix itself has full column rank (injective
`mulVec`). -/
theorem sharedFaceMomentRT2C_mulVec_injective :
    Function.Injective sharedFaceMomentRT2C.mulVec := by
  intro u v huv
  have hzero : sharedFaceMomentRT2C.mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hsep := sharedFaceMomentRT2C_separation 0 (u - v) (by
    simpa [Matrix.mulVec_zero] using hzero)
  exact sub_eq_zero.1 hsep

/-! ## The stacked constraint and the concrete coupled KKT instance -/

/-- The concrete stacked constraint for two `RT_2` cells and all three shared
reference edge-`1` face moment rows. -/
noncomputable def sharedFaceMomentRT2Bstack :
    Matrix (Fin 2 × Fin 15) (Sum (Fin 2 × Fin 6) (Fin 3)) ℝ :=
  stackedConstraint (fun _ : Fin 2 => constraintMatrixRT2R) sharedFaceMomentRT2C

/-- The all-moment two-cell stacked constraint has injective `mulVec` (full
column rank), verified by explicit finite-coordinate elimination. -/
theorem sharedFaceMomentRT2Bstack_mulVec_injective :
    Function.Injective sharedFaceMomentRT2Bstack.mulVec := by
  unfold sharedFaceMomentRT2Bstack
  apply stackedConstraint_mulVec_injective_of_separation
  · exact blockDiagRect_mulVec_injective
      (fun _ : Fin 2 => constraintMatrixRT2R)
      (fun _ => constraintMatrixRT2R_mulVec_injective)
  · intro uL uC h
    exact sharedFaceMomentRT2C_separation uL uC h

/-- Fully concrete coupled KKT bijectivity for two constant-tensor `RT_2`
cells with mass `rt2MassMatrix 1 0 1` and all shared-face moment continuity
rows on edge `1`. -/
theorem sharedFaceMomentRT2_kkt_bijective :
    Function.Bijective
      (kktMapGen
        (blockDiagMatrix (fun _ : Fin 2 => rt2MassMatrix 1 0 1))
        sharedFaceMomentRT2Bstack) := by
  apply global_coupled_kkt_bijective
  · intro c
    exact rt2MassMatrix_quadPosDef (a := 1) (b := 0) (c := 1)
      (by norm_num) (by norm_num)
  · exact sharedFaceMomentRT2Bstack_mulVec_injective

/-- Existence and uniqueness for every right-hand side of the concrete
two-cell all-moment coupled `RT_2` KKT system. -/
theorem sharedFaceMomentRT2_kkt_exists_unique
    (rhs : (Fin 2 × Fin 15 → ℝ) ×
      (Sum (Fin 2 × Fin 6) (Fin 3) → ℝ)) :
    ∃! z : (Fin 2 × Fin 15 → ℝ) ×
        (Sum (Fin 2 × Fin 6) (Fin 3) → ℝ),
      kktMapGen
        (blockDiagMatrix (fun _ : Fin 2 => rt2MassMatrix 1 0 1))
        sharedFaceMomentRT2Bstack z = rhs := by
  have hb := sharedFaceMomentRT2_kkt_bijective
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.constraintMatrixRT2R_apply_shared
#print axioms HOFVM.PFRTTri.sharedFaceMomentRT2C_mulVec_cell0_row0
#print axioms HOFVM.PFRTTri.sharedFaceMomentRT2C_mulVec_cell0_row2
#print axioms HOFVM.PFRTTri.sharedFaceMomentRT2C_mulVec_cell0_row5
#print axioms HOFVM.PFRTTri.blockDiagRect_constraintMatrixRT2_mulVec_apply_cell0
#print axioms HOFVM.PFRTTri.sharedFaceMomentRT2C_separation
#print axioms HOFVM.PFRTTri.sharedFaceMomentRT2C_mulVec_injective
#print axioms HOFVM.PFRTTri.sharedFaceMomentRT2Bstack_mulVec_injective
#print axioms HOFVM.PFRTTri.sharedFaceMomentRT2_kkt_bijective
#print axioms HOFVM.PFRTTri.sharedFaceMomentRT2_kkt_exists_unique
