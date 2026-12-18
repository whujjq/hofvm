/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGlobalCoupledAssembly
import HOFVM.PFRTTri.ReferenceRTDofReal

/-!
# Two-cell `RT_1` all-moment shared-face continuity instance

`ReferenceGlobalCoupledAssembly.lean` couples two `RT_1` cells with a single
continuity row on flux-coordinate `0`.  This file replaces that minimal example
by the two actual shared reference face moments of reference edge `1` (the
diagonal `x 0 + x 1 = 1`), which are rows `2` and `3` of the reference `RT_1`
moment/DOF matrix `dofMatrix`.

The local flux unknown of each cell is the `RT_1` coefficient vector
`Fin 8 → ℝ` (the same coordinate used by `rt1MassMatrix` and
`constraintMatrixRT1`).  Hence a shared face moment is not a single coordinate
row of the coefficient vector: it is the corresponding row of `dofMatrixRT1R`.
The continuity matrix `sharedFaceMomentC` is therefore defined by

* cell `0`: `C ((0, j), 0) = dofMatrixRT1R 2 j`,
  `C ((0, j), 1) = dofMatrixRT1R 3 j`;
* cell `1`: the same rows with the opposite sign.

Thus `C.mulVec uC = 0` imposes the *difference-zero* convention: the two
shared reference edge-`1` face moments of cell `0` and cell `1` agree for both
moment test functions.  (Using the opposite normal orientation would replace
the difference by a sum; the finite-rank argument only uses the two rows of
cell `0`, so the rank conclusion is unchanged.)

Since rows `2` and `3` of `constraintMatrixRT1` are zero rows, evaluating the
stacked constraint at the coefficient rows `(0, 2)` and `(0, 3)` isolates the
two continuity multipliers.  The resulting `2 × 2` minor

  `[[1/2, 1/6], [1, 0]]`

has determinant `-1/6 ≠ 0`, so `uC = 0`; the local block-diagonal constraint is
injective, hence the stacked constraint is injective.  The generic coupled KKT
theorems then give bijectivity and existence/uniqueness for the all-moment
two-cell instance.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Rows `2` and `3` of the local constraint -/

/-- Rows `2` and `3` of the reference `RT_1` pressure constraint are zero. -/
lemma constraintMatrixRT1_apply_shared (r : Fin 8)
    (hr : r = (2 : Fin 8) ∨ r = (3 : Fin 8)) (j : Fin 3) :
    constraintMatrixRT1 r j = 0 := by
  rcases hr with rfl | rfl <;> fin_cases j <;>
    simp [constraintMatrixRT1, divergenceMatrixRT1]

/-! ## The shared-face all-moment continuity matrix -/

/-- All-moment continuity matrix for the two shared reference face moments
(rows `2` and `3` of `dofMatrixRT1R`) of edge `1`.

The first cell carries the two face-moment rows and the second cell carries
their negatives, so `sharedFaceMomentC.mulVec uC = 0` is the difference-zero
convention `moment_0 - moment_1 = 0` for both shared moments. -/
noncomputable def sharedFaceMomentC : Matrix (Fin 2 × Fin 8) (Fin 2) ℝ :=
  fun x k =>
    if x.1 = 0 then
      if k = 0 then dofMatrixRT1R (2 : Fin 8) x.2
      else dofMatrixRT1R (3 : Fin 8) x.2
    else
      -(if k = 0 then dofMatrixRT1R (2 : Fin 8) x.2
        else dofMatrixRT1R (3 : Fin 8) x.2)

/-- Action of `sharedFaceMomentC` on the first shared pair of moment rows. -/
lemma sharedFaceMomentC_mulVec_cell0_row2 (uC : Fin 2 → ℝ) :
    (sharedFaceMomentC.mulVec uC) ((0 : Fin 2), (2 : Fin 8)) =
      (1 / 2 : ℝ) * uC 0 + (1 / 6 : ℝ) * uC 1 := by
  simp [Matrix.mulVec, dotProduct, sharedFaceMomentC, dofMatrixRT1R, dofMatrix]

/-- Action of `sharedFaceMomentC` on the second shared pair of moment rows. -/
lemma sharedFaceMomentC_mulVec_cell0_row3 (uC : Fin 2 → ℝ) :
    (sharedFaceMomentC.mulVec uC) ((0 : Fin 2), (3 : Fin 8)) = uC 0 := by
  simp [Matrix.mulVec, dotProduct, sharedFaceMomentC, dofMatrixRT1R, dofMatrix]

/-! ## Local zero rows and separation -/

/-- The local block-diagonal constraint vanishes on the two shared-face
reference rows of cell `0`. -/
lemma blockDiagRect_constraintMatrixRT1_mulVec_apply_cell0
    (r : Fin 8) (hr : r = (2 : Fin 8) ∨ r = (3 : Fin 8))
    (uL : Fin 2 × Fin 3 → ℝ) :
    ((blockDiagRect (fun _ : Fin 2 => constraintMatrixRT1)).mulVec uL)
      ((0 : Fin 2), r) = 0 := by
  have hrow : ∀ c : Fin 2 × Fin 3,
      (blockDiagRect (fun _ : Fin 2 => constraintMatrixRT1))
        ((0 : Fin 2), r) c = 0 := by
    intro c
    obtain ⟨cell, j⟩ := c
    by_cases hc : (0 : Fin 2) = cell
    · subst hc
      simp [blockDiagRect, constraintMatrixRT1_apply_shared r hr]
    · simp [blockDiagRect, hc]
  simp [Matrix.mulVec, dotProduct, hrow]

/-- The continuity multipliers are separated from the local pressure
constraints: if a local constraint vector plus a continuity vector is zero,
the continuity vector is zero. -/
theorem sharedFaceMomentC_separation
    (uL : Fin 2 × Fin 3 → ℝ) (uC : Fin 2 → ℝ)
    (h : (blockDiagRect (fun _ : Fin 2 => constraintMatrixRT1)).mulVec uL +
        sharedFaceMomentC.mulVec uC = 0) :
    uC = 0 := by
  have h2 : ((blockDiagRect (fun _ : Fin 2 => constraintMatrixRT1)).mulVec uL +
      sharedFaceMomentC.mulVec uC) ((0 : Fin 2), (2 : Fin 8)) = 0 := by
    have := congrFun h ((0 : Fin 2), (2 : Fin 8))
    simpa using this
  have h3 : ((blockDiagRect (fun _ : Fin 2 => constraintMatrixRT1)).mulVec uL +
      sharedFaceMomentC.mulVec uC) ((0 : Fin 2), (3 : Fin 8)) = 0 := by
    have := congrFun h ((0 : Fin 2), (3 : Fin 8))
    simpa using this
  rw [Pi.add_apply, blockDiagRect_constraintMatrixRT1_mulVec_apply_cell0
      (2 : Fin 8) (Or.inl rfl) uL, sharedFaceMomentC_mulVec_cell0_row2] at h2
  rw [Pi.add_apply, blockDiagRect_constraintMatrixRT1_mulVec_apply_cell0
      (3 : Fin 8) (Or.inr rfl) uL, sharedFaceMomentC_mulVec_cell0_row3] at h3
  simp only [zero_add] at h2 h3
  have hC0 : uC 0 = 0 := by linarith
  have hC1 : uC 1 = 0 := by linarith
  funext k
  fin_cases k
  · simpa using hC0
  · simpa using hC1

/-- The all-moment continuity matrix itself has full column rank (injective
`mulVec`). -/
theorem sharedFaceMomentC_mulVec_injective :
    Function.Injective sharedFaceMomentC.mulVec := by
  intro u v huv
  have hzero : sharedFaceMomentC.mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hsep := sharedFaceMomentC_separation 0 (u - v) (by
    simpa [Matrix.mulVec_zero] using hzero)
  exact sub_eq_zero.1 hsep

/-! ## The stacked constraint and the concrete coupled KKT instance -/

/-- The concrete stacked constraint for two `RT_1` cells and both shared
reference edge-`1` face moment rows. -/
noncomputable def sharedFaceMomentBstack :
    Matrix (Fin 2 × Fin 8) (Sum (Fin 2 × Fin 3) (Fin 2)) ℝ :=
  stackedConstraint (fun _ : Fin 2 => constraintMatrixRT1) sharedFaceMomentC

/-- The all-moment two-cell stacked constraint has injective `mulVec` (full
column rank), verified by explicit finite-coordinate elimination. -/
theorem sharedFaceMomentBstack_mulVec_injective :
    Function.Injective sharedFaceMomentBstack.mulVec := by
  unfold sharedFaceMomentBstack
  apply stackedConstraint_mulVec_injective_of_separation
  · exact blockDiagRect_mulVec_injective
      (fun _ : Fin 2 => constraintMatrixRT1)
      (fun _ => constraintMatrixRT1_mulVec_injective)
  · intro uL uC h
    exact sharedFaceMomentC_separation uL uC h

/-- Fully concrete coupled KKT bijectivity for two constant-tensor `RT_1`
cells with mass `rt1MassMatrix 1 0 1` and all shared-face moment continuity
rows on edge `1`. -/
theorem sharedFaceMoment_kkt_bijective :
    Function.Bijective
      (kktMapGen
        (blockDiagMatrix (fun _ : Fin 2 => rt1MassMatrix 1 0 1))
        sharedFaceMomentBstack) := by
  apply global_coupled_kkt_bijective
  · intro c
    exact rt1MassMatrix_quadPosDef (a := 1) (b := 0) (c := 1)
      (by norm_num) (by norm_num)
  · exact sharedFaceMomentBstack_mulVec_injective

/-- Existence and uniqueness for every right-hand side of the concrete
two-cell all-moment coupled KKT system. -/
theorem sharedFaceMoment_kkt_exists_unique
    (rhs : (Fin 2 × Fin 8 → ℝ) ×
      (Sum (Fin 2 × Fin 3) (Fin 2) → ℝ)) :
    ∃! z : (Fin 2 × Fin 8 → ℝ) ×
        (Sum (Fin 2 × Fin 3) (Fin 2) → ℝ),
      kktMapGen
        (blockDiagMatrix (fun _ : Fin 2 => rt1MassMatrix 1 0 1))
        sharedFaceMomentBstack z = rhs := by
  have hb := sharedFaceMoment_kkt_bijective
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.constraintMatrixRT1_apply_shared
#print axioms HOFVM.PFRTTri.sharedFaceMomentC_mulVec_cell0_row2
#print axioms HOFVM.PFRTTri.sharedFaceMomentC_mulVec_cell0_row3
#print axioms HOFVM.PFRTTri.blockDiagRect_constraintMatrixRT1_mulVec_apply_cell0
#print axioms HOFVM.PFRTTri.sharedFaceMomentC_separation
#print axioms HOFVM.PFRTTri.sharedFaceMomentC_mulVec_injective
#print axioms HOFVM.PFRTTri.sharedFaceMomentBstack_mulVec_injective
#print axioms HOFVM.PFRTTri.sharedFaceMoment_kkt_bijective
#print axioms HOFVM.PFRTTri.sharedFaceMoment_kkt_exists_unique
