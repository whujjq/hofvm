/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGlobalCoupledAssembly
import HOFVM.PFRTTri.ReferenceDyadicIncidence
import HOFVM.PFRTTri.ReferenceRTDofReal

/-!
# First-level four-cell `RT_1` all-moment shared-face continuity instance

`ReferenceGlobalContinuityRT1.lean` treats two cells sharing one face.  This
file treats the first-level dyadic incidence of `ReferenceDyadicIncidence.lean`:
four children of the reference triangle, with the three interior shared faces

* child `0` edge `1`  ↔ child `3` edge `1`  (diagonal `x 0 + x 1 = 1`);
* child `1` edge `2`  ↔ child `3` edge `2`  (left edge `x 0 = 0`);
* child `2` edge `0`  ↔ child `3` edge `0`  (bottom edge `x 1 = 0`).

For each shared local edge `e` we impose both reference face moments, i.e. rows
`2e` and `2e+1` of `dofMatrixRT1R`.  Thus there are six continuity equations,
stored as the six columns of `firstLevelContinuityC` (whose transpose is the
literal `6 × (Fin 4 × Fin 8)` row matrix `firstLevelContinuityRows`).

## Sign convention

The first cell of each pair (`0`, `1`, `2`, respectively) carries the face
moment rows with the positive sign and the central child `3` carries their
negatives.  Therefore, for a continuity multiplier vector `uC : Fin 6 → ℝ`,
the residual `firstLevelContinuityC.mulVec uC` has the *difference-zero*
convention: vanishing on the cells of a shared face says

  `moment_{first}(uC) - moment_{central}(uC) = 0`,

i.e. the two cells' face moments agree for both moment test functions.  The
opposite normal orientation on a shared face would replace the difference by a
sum; the finite-rank separation argument only uses the rows of the first cell,
so the rank conclusion is insensitive to that choice.

## Separation/rank argument

Rows `0`, `2`, `3`, `4` of `constraintMatrixRT1` are zero.  For each shared
pair we evaluate the stacked constraint at two of these local pressure rows of
the *first* cell of the pair, where the block-diagonal local constraint is
zero.  The resulting `2 × 2` minors are

* pair `(0,1) ↔ (3,1)`, rows `(0,2)`, `(0,3)`: `[[1/2, 1/6], [1, 0]]`,
  determinant `-1/6`;
* pair `(1,2) ↔ (3,2)`, rows `(1,0)`, `(1,2)`: `[[-1, 0], [-1/2, 1/6]]`,
  determinant `-1/6`;
* pair `(2,0) ↔ (3,0)`, rows `(2,3)`, `(2,4)`: `[[-1, 0], [-1/2, -1/6]]`,
  determinant `1/6`.

Hence `uC = 0`, the stacked constraint is injective, and the generic coupled
KKT theorem gives bijectivity and existence/uniqueness for four constant-tensor
`RT_1` cells with mass `rt1MassMatrix 1 0 1`.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Incidence pairs and the all-moment continuity matrix -/

/-- The three first-level interior shared faces are exactly the interior pairs
of the dyadic face involution `faceMate`. -/
lemma faceMate_firstLevelPairs :
    faceMate ((0 : Fin 4), (1 : Fin 3)) = ((3 : Fin 4), (1 : Fin 3)) ∧
    faceMate ((1 : Fin 4), (2 : Fin 3)) = ((3 : Fin 4), (2 : Fin 3)) ∧
    faceMate ((2 : Fin 4), (0 : Fin 3)) = ((3 : Fin 4), (0 : Fin 3)) := by
  simp [faceMate]

/-- All-moment continuity matrix on the four first-level cells.

Columns `0,1` are the two moments of the shared face `(0,1) ↔ (3,1)` (rows
`2,3` of `dofMatrixRT1R`), columns `2,3` the two moments of
`(1,2) ↔ (3,2)` (rows `4,5`), and columns `4,5` the two moments of
`(2,0) ↔ (3,0)` (rows `0,1`).  The first cell of each pair gets the positive
sign and child `3` gets the negative sign (difference-zero convention). -/
noncomputable def firstLevelContinuityC : Matrix (Fin 4 × Fin 8) (Fin 6) ℝ :=
  fun x k =>
    if k = 0 then
      if x.1 = 0 then dofMatrixRT1R (2 : Fin 8) x.2
      else if x.1 = 3 then -dofMatrixRT1R (2 : Fin 8) x.2
      else 0
    else if k = 1 then
      if x.1 = 0 then dofMatrixRT1R (3 : Fin 8) x.2
      else if x.1 = 3 then -dofMatrixRT1R (3 : Fin 8) x.2
      else 0
    else if k = 2 then
      if x.1 = 1 then dofMatrixRT1R (4 : Fin 8) x.2
      else if x.1 = 3 then -dofMatrixRT1R (4 : Fin 8) x.2
      else 0
    else if k = 3 then
      if x.1 = 1 then dofMatrixRT1R (5 : Fin 8) x.2
      else if x.1 = 3 then -dofMatrixRT1R (5 : Fin 8) x.2
      else 0
    else if k = 4 then
      if x.1 = 2 then dofMatrixRT1R (0 : Fin 8) x.2
      else if x.1 = 3 then -dofMatrixRT1R (0 : Fin 8) x.2
      else 0
    else
      if x.1 = 2 then dofMatrixRT1R (1 : Fin 8) x.2
      else if x.1 = 3 then -dofMatrixRT1R (1 : Fin 8) x.2
      else 0

/-- Literal `6 × (4 × 8)` orientation of the continuity matrix: six face-moment
continuity rows acting on the 32 flux coefficients. -/
noncomputable def firstLevelContinuityRows : Matrix (Fin 6) (Fin 4 × Fin 8) ℝ :=
  firstLevelContinuityCᵀ

lemma firstLevelContinuityRows_apply (k : Fin 6) (x : Fin 4 × Fin 8) :
    firstLevelContinuityRows k x = firstLevelContinuityC x k := rfl

/-! ## Face-row action lemmas -/

lemma firstLevelContinuityC_mulVec_cell0_row2 (uC : Fin 6 → ℝ) :
    (firstLevelContinuityC.mulVec uC) ((0 : Fin 4), (2 : Fin 8)) =
      (1 / 2 : ℝ) * uC 0 + (1 / 6 : ℝ) * uC 1 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityC, dofMatrixRT1R,
    dofMatrix, Fin.sum_univ_six]

lemma firstLevelContinuityC_mulVec_cell0_row3 (uC : Fin 6 → ℝ) :
    (firstLevelContinuityC.mulVec uC) ((0 : Fin 4), (3 : Fin 8)) = uC 0 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityC, dofMatrixRT1R,
    dofMatrix]

lemma firstLevelContinuityC_mulVec_cell1_row0 (uC : Fin 6 → ℝ) :
    (firstLevelContinuityC.mulVec uC) ((1 : Fin 4), (0 : Fin 8)) = -uC 2 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityC, dofMatrixRT1R,
    dofMatrix, Fin.sum_univ_six]

lemma firstLevelContinuityC_mulVec_cell1_row2 (uC : Fin 6 → ℝ) :
    (firstLevelContinuityC.mulVec uC) ((1 : Fin 4), (2 : Fin 8)) =
      -(1 / 2 : ℝ) * uC 2 + (1 / 6 : ℝ) * uC 3 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityC, dofMatrixRT1R,
    dofMatrix, Fin.sum_univ_six]

lemma firstLevelContinuityC_mulVec_cell2_row3 (uC : Fin 6 → ℝ) :
    (firstLevelContinuityC.mulVec uC) ((2 : Fin 4), (3 : Fin 8)) = -uC 4 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityC, dofMatrixRT1R,
    dofMatrix, Fin.sum_univ_six]

lemma firstLevelContinuityC_mulVec_cell2_row4 (uC : Fin 6 → ℝ) :
    (firstLevelContinuityC.mulVec uC) ((2 : Fin 4), (4 : Fin 8)) =
      -(1 / 2 : ℝ) * uC 4 + -(1 / 6 : ℝ) * uC 5 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityC, dofMatrixRT1R,
    dofMatrix, Fin.sum_univ_six]

/-! ## Local zero rows and separation -/

/-- Rows `0`, `2`, `3`, `4` of the reference `RT_1` pressure constraint are
zero. -/
lemma constraintMatrixRT1_apply_shared_zero (r : Fin 8)
    (hr : r = (0 : Fin 8) ∨ r = (2 : Fin 8) ∨ r = (3 : Fin 8) ∨
      r = (4 : Fin 8)) (j : Fin 3) :
    constraintMatrixRT1 r j = 0 := by
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [constraintMatrixRT1, divergenceMatrixRT1]

/-- The local block-diagonal constraint vanishes on a flux row whose local
pressure constraint row is zero. -/
private lemma blockDiagRect_constraintMatrixRT1_mulVec_apply_of_zero
    (uL : Fin 4 × Fin 3 → ℝ) (cell : Fin 4) (j : Fin 8)
    (hj : j = (0 : Fin 8) ∨ j = (2 : Fin 8) ∨ j = (3 : Fin 8) ∨
      j = (4 : Fin 8)) :
    ((blockDiagRect (fun _ : Fin 4 => constraintMatrixRT1)).mulVec uL)
      (cell, j) = 0 := by
  have hrow : ∀ c : Fin 4 × Fin 3,
      (blockDiagRect (fun _ : Fin 4 => constraintMatrixRT1)) (cell, j) c = 0 := by
    intro c
    obtain ⟨c', k⟩ := c
    by_cases hc : cell = c'
    · simp [blockDiagRect, hc, constraintMatrixRT1_apply_shared_zero j hj]
    · simp [blockDiagRect, hc]
  simp [Matrix.mulVec, dotProduct, hrow]

/-- Evaluation of the stacked constraint at a zero local pressure row leaves
the continuity residual unchanged. -/
private lemma firstLevelContinuityC_mulVec_apply_of_local_zero
    (uL : Fin 4 × Fin 3 → ℝ) (uC : Fin 6 → ℝ)
    (h : (blockDiagRect (fun _ : Fin 4 => constraintMatrixRT1)).mulVec uL +
        firstLevelContinuityC.mulVec uC = 0)
    (cell : Fin 4) (j : Fin 8)
    (hj : j = (0 : Fin 8) ∨ j = (2 : Fin 8) ∨ j = (3 : Fin 8) ∨
      j = (4 : Fin 8)) :
    (firstLevelContinuityC.mulVec uC) (cell, j) = 0 := by
  have hloc := blockDiagRect_constraintMatrixRT1_mulVec_apply_of_zero uL cell j hj
  have hh := congrFun h (cell, j)
  simp only [Pi.add_apply, hloc, zero_add] at hh
  exact hh

/-- The six continuity multipliers are separated from the local pressure
constraints. -/
theorem firstLevelContinuityC_separation
    (uL : Fin 4 × Fin 3 → ℝ) (uC : Fin 6 → ℝ)
    (h : (blockDiagRect (fun _ : Fin 4 => constraintMatrixRT1)).mulVec uL +
        firstLevelContinuityC.mulVec uC = 0) :
    uC = 0 := by
  have h03 : (firstLevelContinuityC.mulVec uC) ((0 : Fin 4), (3 : Fin 8)) = 0 :=
    firstLevelContinuityC_mulVec_apply_of_local_zero uL uC h 0 3 (by decide)
  have h02 : (firstLevelContinuityC.mulVec uC) ((0 : Fin 4), (2 : Fin 8)) = 0 :=
    firstLevelContinuityC_mulVec_apply_of_local_zero uL uC h 0 2 (by decide)
  have h10 : (firstLevelContinuityC.mulVec uC) ((1 : Fin 4), (0 : Fin 8)) = 0 :=
    firstLevelContinuityC_mulVec_apply_of_local_zero uL uC h 1 0 (by decide)
  have h12 : (firstLevelContinuityC.mulVec uC) ((1 : Fin 4), (2 : Fin 8)) = 0 :=
    firstLevelContinuityC_mulVec_apply_of_local_zero uL uC h 1 2 (by decide)
  have h23 : (firstLevelContinuityC.mulVec uC) ((2 : Fin 4), (3 : Fin 8)) = 0 :=
    firstLevelContinuityC_mulVec_apply_of_local_zero uL uC h 2 3 (by decide)
  have h24 : (firstLevelContinuityC.mulVec uC) ((2 : Fin 4), (4 : Fin 8)) = 0 :=
    firstLevelContinuityC_mulVec_apply_of_local_zero uL uC h 2 4 (by decide)
  rw [firstLevelContinuityC_mulVec_cell0_row3] at h03
  rw [firstLevelContinuityC_mulVec_cell0_row2] at h02
  rw [firstLevelContinuityC_mulVec_cell1_row0] at h10
  rw [firstLevelContinuityC_mulVec_cell1_row2] at h12
  rw [firstLevelContinuityC_mulVec_cell2_row3] at h23
  rw [firstLevelContinuityC_mulVec_cell2_row4] at h24
  have hC0 : uC 0 = 0 := by linarith
  have hC1 : uC 1 = 0 := by linarith
  have hC2 : uC 2 = 0 := by linarith
  have hC3 : uC 3 = 0 := by linarith
  have hC4 : uC 4 = 0 := by linarith
  have hC5 : uC 5 = 0 := by linarith
  funext k
  fin_cases k <;> simp [hC0, hC1, hC2, hC3, hC4, hC5]

/-- The six-row all-moment continuity matrix has full column rank (injective
`mulVec`). -/
theorem firstLevelContinuityC_mulVec_injective :
    Function.Injective firstLevelContinuityC.mulVec := by
  intro u v huv
  have hzero : firstLevelContinuityC.mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hsep := firstLevelContinuityC_separation 0 (u - v) (by
    simpa [Matrix.mulVec_zero] using hzero)
  exact sub_eq_zero.1 hsep

/-! ## The stacked constraint and the concrete coupled KKT instance -/

/-- The concrete stacked constraint for four `RT_1` cells and all six shared
first-level face-moment continuity rows. -/
noncomputable def firstLevelRT1Bstack :
    Matrix (Fin 4 × Fin 8) (Sum (Fin 4 × Fin 3) (Fin 6)) ℝ :=
  stackedConstraint (fun _ : Fin 4 => constraintMatrixRT1) firstLevelContinuityC

/-- The four-cell first-level stacked constraint has injective `mulVec` (full
column rank), verified by explicit finite-coordinate elimination. -/
theorem firstLevelRT1Bstack_mulVec_injective :
    Function.Injective firstLevelRT1Bstack.mulVec := by
  unfold firstLevelRT1Bstack
  apply stackedConstraint_mulVec_injective_of_separation
  · exact blockDiagRect_mulVec_injective
      (fun _ : Fin 4 => constraintMatrixRT1)
      (fun _ => constraintMatrixRT1_mulVec_injective)
  · intro uL uC h
    exact firstLevelContinuityC_separation uL uC h

/-- Fully concrete coupled KKT bijectivity for four constant-tensor `RT_1`
cells with mass `rt1MassMatrix 1 0 1` and all first-level shared-face moment
continuity rows. -/
theorem firstLevelRT1_kkt_bijective :
    Function.Bijective
      (kktMapGen
        (blockDiagMatrix (fun _ : Fin 4 => rt1MassMatrix 1 0 1))
        firstLevelRT1Bstack) := by
  apply global_coupled_kkt_bijective
  · intro c
    exact rt1MassMatrix_quadPosDef (a := 1) (b := 0) (c := 1)
      (by norm_num) (by norm_num)
  · exact firstLevelRT1Bstack_mulVec_injective

/-- Existence and uniqueness for every right-hand side of the concrete
four-cell first-level coupled KKT system. -/
theorem firstLevelRT1_kkt_exists_unique
    (rhs : (Fin 4 × Fin 8 → ℝ) ×
      (Sum (Fin 4 × Fin 3) (Fin 6) → ℝ)) :
    ∃! z : (Fin 4 × Fin 8 → ℝ) ×
        (Sum (Fin 4 × Fin 3) (Fin 6) → ℝ),
      kktMapGen
        (blockDiagMatrix (fun _ : Fin 4 => rt1MassMatrix 1 0 1))
        firstLevelRT1Bstack z = rhs := by
  have hb := firstLevelRT1_kkt_bijective
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.faceMate_firstLevelPairs
#print axioms HOFVM.PFRTTri.firstLevelContinuityRows_apply
#print axioms HOFVM.PFRTTri.firstLevelContinuityC_mulVec_cell0_row2
#print axioms HOFVM.PFRTTri.firstLevelContinuityC_mulVec_cell0_row3
#print axioms HOFVM.PFRTTri.firstLevelContinuityC_mulVec_cell1_row0
#print axioms HOFVM.PFRTTri.firstLevelContinuityC_mulVec_cell1_row2
#print axioms HOFVM.PFRTTri.firstLevelContinuityC_mulVec_cell2_row3
#print axioms HOFVM.PFRTTri.firstLevelContinuityC_mulVec_cell2_row4
#print axioms HOFVM.PFRTTri.constraintMatrixRT1_apply_shared_zero
#print axioms HOFVM.PFRTTri.firstLevelContinuityC_separation
#print axioms HOFVM.PFRTTri.firstLevelContinuityC_mulVec_injective
#print axioms HOFVM.PFRTTri.firstLevelRT1Bstack_mulVec_injective
#print axioms HOFVM.PFRTTri.firstLevelRT1_kkt_bijective
#print axioms HOFVM.PFRTTri.firstLevelRT1_kkt_exists_unique
