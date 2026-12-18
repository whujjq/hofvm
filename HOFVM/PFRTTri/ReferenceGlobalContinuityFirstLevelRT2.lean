/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGlobalContinuityFirstLevelRT1
import HOFVM.PFRTTri.ReferenceGlobalContinuityRT2
import HOFVM.PFRTTri.ReferenceRT2KKT

/-!
# First-level four-cell `RT_2` all-moment shared-face continuity instance

This is the `r=2` analog of `ReferenceGlobalContinuityFirstLevelRT1.lean`.
The first-level dyadic incidence of `ReferenceDyadicIncidence.lean` has four
children of the reference triangle and the three interior shared faces

* child `0` edge `1`  ↔ child `3` edge `1`  (diagonal `x 0 + x 1 = 1`);
* child `1` edge `2`  ↔ child `3` edge `2`  (left edge `x 0 = 0`);
* child `2` edge `0`  ↔ child `3` edge `0`  (bottom edge `x 1 = 0`).

Each `RT_2` cell has the fifteen flux coordinates `Fin 15 → ℝ`.  For each
shared local edge `e` we impose all three reference face moments, i.e. rows
`3e, 3e+1, 3e+2` of `dofMatrixRT2R`.  Thus there are nine continuity
equations, stored as the nine columns of `firstLevelContinuityRT2C` (whose
transpose is the literal `9 × (Fin 4 × Fin 15)` row matrix
`firstLevelContinuityRT2Rows`).

## Sign convention

The first cell of each pair (`0`, `1`, `2`, respectively) carries the face
moment rows with the positive sign and the central child `3` carries their
negatives.  Therefore, for a continuity multiplier vector `uC : Fin 9 → ℝ`,
the residual `firstLevelContinuityRT2C.mulVec uC` has the *difference-zero*
convention: vanishing on the cells of a shared face says

  `moment_{first}(uC) - moment_{central}(uC) = 0`,

i.e. the two cells' face moments agree for all three moment test functions.

## Separation/rank argument

Rows `0`, `2`, `5`, `6`, `7`, `9` of `constraintMatrixRT2R` are zero.  For
each shared pair we evaluate the stacked constraint at three of these local
pressure rows of the *first* cell of the pair, where the block-diagonal local
constraint is zero.  The resulting `3 × 3` minors are

* pair `(0,1) ↔ (3,1)`, rows `(0,2,5)` of cell `0`, multipliers `(0,1,2)`:
  `[[1, 0, 0], [1/2, 1/6, 0], [1/3, 1/6, 1/30]]`, determinant `1/180`;
* pair `(1,2) ↔ (3,2)`, rows `(0,2,5)` of cell `1`, multipliers `(3,4,5)`:
  `[[-1, 0, 0], [-1/2, 1/6, 0], [-1/3, 1/6, -1/30]]`, determinant `1/180`;
* pair `(2,0) ↔ (3,0)`, rows `(6,7,9)` of cell `2`, multipliers `(6,7,8)`:
  `[[-1, 0, 0], [-1/2, -1/6, 0], [-1/3, -1/6, -1/30]]`, determinant `-1/180`.

Hence `uC = 0`, the stacked constraint is injective, and the generic coupled
KKT theorem gives bijectivity and existence/uniqueness for four constant-tensor
`RT_2` cells with mass `rt2MassMatrix 1 0 1`.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## The all-moment continuity matrix -/

/-- All-moment continuity matrix on the four first-level `RT_2` cells.

Columns `0,1,2` are the three moments of the shared face `(0,1) ↔ (3,1)`
(rows `3,4,5` of `dofMatrixRT2R`), columns `3,4,5` the three moments of
`(1,2) ↔ (3,2)` (rows `6,7,8`), and columns `6,7,8` the three moments of
`(2,0) ↔ (3,0)` (rows `0,1,2`).  The first cell of each pair gets the positive
sign and child `3` gets the negative sign (difference-zero convention). -/
noncomputable def firstLevelContinuityRT2C : Matrix (Fin 4 × Fin 15) (Fin 9) ℝ :=
  fun x k =>
    if k = 0 then
      if x.1 = 0 then dofMatrixRT2R (3 : Fin 15) x.2
      else if x.1 = 3 then -dofMatrixRT2R (3 : Fin 15) x.2
      else 0
    else if k = 1 then
      if x.1 = 0 then dofMatrixRT2R (4 : Fin 15) x.2
      else if x.1 = 3 then -dofMatrixRT2R (4 : Fin 15) x.2
      else 0
    else if k = 2 then
      if x.1 = 0 then dofMatrixRT2R (5 : Fin 15) x.2
      else if x.1 = 3 then -dofMatrixRT2R (5 : Fin 15) x.2
      else 0
    else if k = 3 then
      if x.1 = 1 then dofMatrixRT2R (6 : Fin 15) x.2
      else if x.1 = 3 then -dofMatrixRT2R (6 : Fin 15) x.2
      else 0
    else if k = 4 then
      if x.1 = 1 then dofMatrixRT2R (7 : Fin 15) x.2
      else if x.1 = 3 then -dofMatrixRT2R (7 : Fin 15) x.2
      else 0
    else if k = 5 then
      if x.1 = 1 then dofMatrixRT2R (8 : Fin 15) x.2
      else if x.1 = 3 then -dofMatrixRT2R (8 : Fin 15) x.2
      else 0
    else if k = 6 then
      if x.1 = 2 then dofMatrixRT2R (0 : Fin 15) x.2
      else if x.1 = 3 then -dofMatrixRT2R (0 : Fin 15) x.2
      else 0
    else if k = 7 then
      if x.1 = 2 then dofMatrixRT2R (1 : Fin 15) x.2
      else if x.1 = 3 then -dofMatrixRT2R (1 : Fin 15) x.2
      else 0
    else
      if x.1 = 2 then dofMatrixRT2R (2 : Fin 15) x.2
      else if x.1 = 3 then -dofMatrixRT2R (2 : Fin 15) x.2
      else 0

/-- Literal `9 × (4 × 15)` orientation of the continuity matrix: nine
face-moment continuity rows acting on the 60 flux coefficients. -/
noncomputable def firstLevelContinuityRT2Rows :
    Matrix (Fin 9) (Fin 4 × Fin 15) ℝ :=
  firstLevelContinuityRT2Cᵀ

lemma firstLevelContinuityRT2Rows_apply (k : Fin 9) (x : Fin 4 × Fin 15) :
    firstLevelContinuityRT2Rows k x = firstLevelContinuityRT2C x k := rfl

/-! ## Face-row action lemmas -/

lemma firstLevelContinuityRT2C_mulVec_cell0_row0 (uC : Fin 9 → ℝ) :
    (firstLevelContinuityRT2C.mulVec uC) ((0 : Fin 4), (0 : Fin 15)) = uC 0 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityRT2C, dofMatrixRT2R,
    dofMatrixRT2]

lemma firstLevelContinuityRT2C_mulVec_cell0_row2 (uC : Fin 9 → ℝ) :
    (firstLevelContinuityRT2C.mulVec uC) ((0 : Fin 4), (2 : Fin 15)) =
      (1 / 2 : ℝ) * uC 0 + (1 / 6 : ℝ) * uC 1 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]

lemma firstLevelContinuityRT2C_mulVec_cell0_row5 (uC : Fin 9 → ℝ) :
    (firstLevelContinuityRT2C.mulVec uC) ((0 : Fin 4), (5 : Fin 15)) =
      (1 / 3 : ℝ) * uC 0 + (1 / 6 : ℝ) * uC 1 + (1 / 30 : ℝ) * uC 2 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]
  ring

lemma firstLevelContinuityRT2C_mulVec_cell1_row0 (uC : Fin 9 → ℝ) :
    (firstLevelContinuityRT2C.mulVec uC) ((1 : Fin 4), (0 : Fin 15)) = -uC 3 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]

lemma firstLevelContinuityRT2C_mulVec_cell1_row2 (uC : Fin 9 → ℝ) :
    (firstLevelContinuityRT2C.mulVec uC) ((1 : Fin 4), (2 : Fin 15)) =
      -(1 / 2 : ℝ) * uC 3 + (1 / 6 : ℝ) * uC 4 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]

lemma firstLevelContinuityRT2C_mulVec_cell1_row5 (uC : Fin 9 → ℝ) :
    (firstLevelContinuityRT2C.mulVec uC) ((1 : Fin 4), (5 : Fin 15)) =
      -(1 / 3 : ℝ) * uC 3 + (1 / 6 : ℝ) * uC 4 + -(1 / 30 : ℝ) * uC 5 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]
  ring

lemma firstLevelContinuityRT2C_mulVec_cell2_row6 (uC : Fin 9 → ℝ) :
    (firstLevelContinuityRT2C.mulVec uC) ((2 : Fin 4), (6 : Fin 15)) = -uC 6 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]

lemma firstLevelContinuityRT2C_mulVec_cell2_row7 (uC : Fin 9 → ℝ) :
    (firstLevelContinuityRT2C.mulVec uC) ((2 : Fin 4), (7 : Fin 15)) =
      -(1 / 2 : ℝ) * uC 6 + -(1 / 6 : ℝ) * uC 7 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]

lemma firstLevelContinuityRT2C_mulVec_cell2_row9 (uC : Fin 9 → ℝ) :
    (firstLevelContinuityRT2C.mulVec uC) ((2 : Fin 4), (9 : Fin 15)) =
      -(1 / 3 : ℝ) * uC 6 + -(1 / 6 : ℝ) * uC 7 + -(1 / 30 : ℝ) * uC 8 := by
  simp [Matrix.mulVec, dotProduct, firstLevelContinuityRT2C, dofMatrixRT2R,
    dofMatrixRT2, Fin.sum_univ_succ]
  ring

/-! ## Local zero rows and separation -/

/-- Rows `0`, `2`, `5`, `6`, `7` and `9` of the reference `RT_2` pressure
constraint are zero. -/
lemma constraintMatrixRT2R_apply_firstLevel_zero (r : Fin 15)
    (hr : r = (0 : Fin 15) ∨ r = (2 : Fin 15) ∨ r = (5 : Fin 15) ∨
      r = (6 : Fin 15) ∨ r = (7 : Fin 15) ∨ r = (9 : Fin 15))
    (j : Fin 6) :
    constraintMatrixRT2R r j = 0 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [constraintMatrixRT2R]

/-- The local block-diagonal constraint vanishes on a flux row whose local
pressure constraint row is zero. -/
private lemma blockDiagRect_constraintMatrixRT2R_mulVec_apply_of_zero
    (uL : Fin 4 × Fin 6 → ℝ) (cell : Fin 4) (j : Fin 15)
    (hj : j = (0 : Fin 15) ∨ j = (2 : Fin 15) ∨ j = (5 : Fin 15) ∨
      j = (6 : Fin 15) ∨ j = (7 : Fin 15) ∨ j = (9 : Fin 15)) :
    ((blockDiagRect (fun _ : Fin 4 => constraintMatrixRT2R)).mulVec uL)
      (cell, j) = 0 := by
  have hrow : ∀ c : Fin 4 × Fin 6,
      (blockDiagRect (fun _ : Fin 4 => constraintMatrixRT2R)) (cell, j) c = 0 := by
    intro c
    obtain ⟨c', k⟩ := c
    by_cases hc : cell = c'
    · simp [blockDiagRect, hc, constraintMatrixRT2R_apply_firstLevel_zero j hj]
    · simp [blockDiagRect, hc]
  simp [Matrix.mulVec, dotProduct, hrow]

/-- Evaluation of the stacked constraint at a zero local pressure row leaves
the continuity residual unchanged. -/
private lemma firstLevelContinuityRT2C_mulVec_apply_of_local_zero
    (uL : Fin 4 × Fin 6 → ℝ) (uC : Fin 9 → ℝ)
    (h : (blockDiagRect (fun _ : Fin 4 => constraintMatrixRT2R)).mulVec uL +
        firstLevelContinuityRT2C.mulVec uC = 0)
    (cell : Fin 4) (j : Fin 15)
    (hj : j = (0 : Fin 15) ∨ j = (2 : Fin 15) ∨ j = (5 : Fin 15) ∨
      j = (6 : Fin 15) ∨ j = (7 : Fin 15) ∨ j = (9 : Fin 15)) :
    (firstLevelContinuityRT2C.mulVec uC) (cell, j) = 0 := by
  have hloc := blockDiagRect_constraintMatrixRT2R_mulVec_apply_of_zero uL cell j hj
  have hh := congrFun h (cell, j)
  simp only [Pi.add_apply, hloc, zero_add] at hh
  exact hh

/-- The nine continuity multipliers are separated from the local pressure
constraints. -/
theorem firstLevelContinuityRT2C_separation
    (uL : Fin 4 × Fin 6 → ℝ) (uC : Fin 9 → ℝ)
    (h : (blockDiagRect (fun _ : Fin 4 => constraintMatrixRT2R)).mulVec uL +
        firstLevelContinuityRT2C.mulVec uC = 0) :
    uC = 0 := by
  have h00 : (firstLevelContinuityRT2C.mulVec uC) ((0 : Fin 4), (0 : Fin 15)) = 0 :=
    firstLevelContinuityRT2C_mulVec_apply_of_local_zero uL uC h 0 0 (by decide)
  have h02 : (firstLevelContinuityRT2C.mulVec uC) ((0 : Fin 4), (2 : Fin 15)) = 0 :=
    firstLevelContinuityRT2C_mulVec_apply_of_local_zero uL uC h 0 2 (by decide)
  have h05 : (firstLevelContinuityRT2C.mulVec uC) ((0 : Fin 4), (5 : Fin 15)) = 0 :=
    firstLevelContinuityRT2C_mulVec_apply_of_local_zero uL uC h 0 5 (by decide)
  have h10 : (firstLevelContinuityRT2C.mulVec uC) ((1 : Fin 4), (0 : Fin 15)) = 0 :=
    firstLevelContinuityRT2C_mulVec_apply_of_local_zero uL uC h 1 0 (by decide)
  have h12 : (firstLevelContinuityRT2C.mulVec uC) ((1 : Fin 4), (2 : Fin 15)) = 0 :=
    firstLevelContinuityRT2C_mulVec_apply_of_local_zero uL uC h 1 2 (by decide)
  have h15 : (firstLevelContinuityRT2C.mulVec uC) ((1 : Fin 4), (5 : Fin 15)) = 0 :=
    firstLevelContinuityRT2C_mulVec_apply_of_local_zero uL uC h 1 5 (by decide)
  have h26 : (firstLevelContinuityRT2C.mulVec uC) ((2 : Fin 4), (6 : Fin 15)) = 0 :=
    firstLevelContinuityRT2C_mulVec_apply_of_local_zero uL uC h 2 6 (by decide)
  have h27 : (firstLevelContinuityRT2C.mulVec uC) ((2 : Fin 4), (7 : Fin 15)) = 0 :=
    firstLevelContinuityRT2C_mulVec_apply_of_local_zero uL uC h 2 7 (by decide)
  have h29 : (firstLevelContinuityRT2C.mulVec uC) ((2 : Fin 4), (9 : Fin 15)) = 0 :=
    firstLevelContinuityRT2C_mulVec_apply_of_local_zero uL uC h 2 9 (by decide)
  rw [firstLevelContinuityRT2C_mulVec_cell0_row0] at h00
  rw [firstLevelContinuityRT2C_mulVec_cell0_row2] at h02
  rw [firstLevelContinuityRT2C_mulVec_cell0_row5] at h05
  rw [firstLevelContinuityRT2C_mulVec_cell1_row0] at h10
  rw [firstLevelContinuityRT2C_mulVec_cell1_row2] at h12
  rw [firstLevelContinuityRT2C_mulVec_cell1_row5] at h15
  rw [firstLevelContinuityRT2C_mulVec_cell2_row6] at h26
  rw [firstLevelContinuityRT2C_mulVec_cell2_row7] at h27
  rw [firstLevelContinuityRT2C_mulVec_cell2_row9] at h29
  have hC0 : uC 0 = 0 := by linarith
  have hC1 : uC 1 = 0 := by linarith
  have hC2 : uC 2 = 0 := by linarith
  have hC3 : uC 3 = 0 := by linarith
  have hC4 : uC 4 = 0 := by linarith
  have hC5 : uC 5 = 0 := by linarith
  have hC6 : uC 6 = 0 := by linarith
  have hC7 : uC 7 = 0 := by linarith
  have hC8 : uC 8 = 0 := by linarith
  funext k
  fin_cases k <;>
    simp [hC0, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8]

/-- The nine-row all-moment continuity matrix has full column rank (injective
`mulVec`). -/
theorem firstLevelContinuityRT2C_mulVec_injective :
    Function.Injective firstLevelContinuityRT2C.mulVec := by
  intro u v huv
  have hzero : firstLevelContinuityRT2C.mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hsep := firstLevelContinuityRT2C_separation 0 (u - v) (by
    simpa [Matrix.mulVec_zero] using hzero)
  exact sub_eq_zero.1 hsep

/-! ## The stacked constraint and the concrete coupled KKT instance -/

/-- The concrete stacked constraint for four `RT_2` cells and all nine shared
first-level face-moment continuity rows. -/
noncomputable def firstLevelRT2Bstack :
    Matrix (Fin 4 × Fin 15) (Sum (Fin 4 × Fin 6) (Fin 9)) ℝ :=
  stackedConstraint (fun _ : Fin 4 => constraintMatrixRT2R) firstLevelContinuityRT2C

/-- The four-cell first-level stacked constraint has injective `mulVec` (full
column rank), verified by explicit finite-coordinate elimination. -/
theorem firstLevelRT2Bstack_mulVec_injective :
    Function.Injective firstLevelRT2Bstack.mulVec := by
  unfold firstLevelRT2Bstack
  apply stackedConstraint_mulVec_injective_of_separation
  · exact blockDiagRect_mulVec_injective
      (fun _ : Fin 4 => constraintMatrixRT2R)
      (fun _ => constraintMatrixRT2R_mulVec_injective)
  · intro uL uC h
    exact firstLevelContinuityRT2C_separation uL uC h

/-- Fully concrete coupled KKT bijectivity for four constant-tensor `RT_2`
cells with mass `rt2MassMatrix 1 0 1` and all first-level shared-face moment
continuity rows. -/
theorem firstLevelRT2_kkt_bijective :
    Function.Bijective
      (kktMapGen
        (blockDiagMatrix (fun _ : Fin 4 => rt2MassMatrix 1 0 1))
        firstLevelRT2Bstack) := by
  apply global_coupled_kkt_bijective
  · intro c
    exact rt2MassMatrix_quadPosDef (a := 1) (b := 0) (c := 1)
      (by norm_num) (by norm_num)
  · exact firstLevelRT2Bstack_mulVec_injective

/-- Existence and uniqueness for every right-hand side of the concrete
four-cell first-level coupled KKT system. -/
theorem firstLevelRT2_kkt_exists_unique
    (rhs : (Fin 4 × Fin 15 → ℝ) ×
      (Sum (Fin 4 × Fin 6) (Fin 9) → ℝ)) :
    ∃! z : (Fin 4 × Fin 15 → ℝ) ×
        (Sum (Fin 4 × Fin 6) (Fin 9) → ℝ),
      kktMapGen
        (blockDiagMatrix (fun _ : Fin 4 => rt2MassMatrix 1 0 1))
        firstLevelRT2Bstack z = rhs := by
  have hb := firstLevelRT2_kkt_bijective
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2Rows_apply
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_mulVec_cell0_row0
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_mulVec_cell0_row2
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_mulVec_cell0_row5
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_mulVec_cell1_row0
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_mulVec_cell1_row2
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_mulVec_cell1_row5
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_mulVec_cell2_row6
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_mulVec_cell2_row7
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_mulVec_cell2_row9
#print axioms HOFVM.PFRTTri.constraintMatrixRT2R_apply_firstLevel_zero
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_separation
#print axioms HOFVM.PFRTTri.firstLevelContinuityRT2C_mulVec_injective
#print axioms HOFVM.PFRTTri.firstLevelRT2Bstack_mulVec_injective
#print axioms HOFVM.PFRTTri.firstLevelRT2_kkt_bijective
#print axioms HOFVM.PFRTTri.firstLevelRT2_kkt_exists_unique
