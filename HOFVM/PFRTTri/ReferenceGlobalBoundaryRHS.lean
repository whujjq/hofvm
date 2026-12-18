/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGlobalBoundary
import HOFVM.PFRTTri.ReferenceGlobalLoadAssembly
import HOFVM.PFRTTri.ReferenceGlobalCoupledAssembly
import HOFVM.PFRTTri.ReferenceMixedSpecData

/-!
# Global boundary right-hand sides from face partition selectors

`ReferenceGlobalBoundary.lean` provides, on the first-level face partition
`Fin 4 × Fin 3` and on the depth-two face partition `(Fin 2 → Fin 4) × Fin 3`,

* face classification into `interior`, weak-Dirichlet, and essential-Neumann
  faces from an edge partition `tag : Fin 3 → BoundaryCondition`;
* per-face selectors: essential-Neumann face-moment embeddings
  (`faceNeumannDataRT1`, `depth2FaceNeumannDataRT2`) and weak-Dirichlet load
  selectors (`faceWeakDirichletLoadRT1/RT2`,
  `depth2FaceWeakDirichletLoadRT1/RT2`).

This file assembles those face selectors into per-cell and global boundary
data/right-hand-side blocks for the block-diagonal / stacked KKT systems of
`ReferenceGlobalCoupledAssembly.lean`.

## Exact sign and orientation convention

For a cell `a` (first-level) or `c` (depth-two), let

* `e_N = firstLevelCellNeumannMomentRT1 tag data a`
  (`depth2CellNeumannMomentRT2 tag data c` for RT2 on depth-two cells) be the
  sum of the essential-Neumann face-moment embeddings over the three local
  faces of that cell;
* `G_D = firstLevelCellDirichletLoadRT1 tag g a`
  (`depth2CellDirichletLoadRT2 tag g c` for RT2) be the sum of the
  weak-Dirichlet load selectors over those faces;
* `c_N = dofLeftInverseRT1R *ᵥ e_N` (`dofLeftInverseRT2R *ᵥ e_N` for RT2),
  the coefficient lift of the prescribed Neumann moments;
* `W = rt1MassMatrix a b c` (`rt2MassMatrix a b c` for RT2).

The boundary flux right-hand-side *shift* added to an arbitrary prescribed
flux block is

`b_flux = -(W *ᵥ c_N + G_D)`.

Thus the full flux block is `fFlux + b_flux = fFlux - W *ᵥ c_N - G_D`, which is
exactly the `rhs0 - Fᵀ * W * c_N - Fᵀ * G_D` orientation of the reduced
mixed-boundary systems in `ReferenceMixedBoundaryData.lean` and
`ReferenceMixedSpecData.lean` (the reduction matrix `Fᵀ` is applied
afterwards).  The boundary data contribute **only** to the flux block: the
pressure-multiplier / continuity-multiplier block of the stacked system has
zero boundary contribution, and may carry an arbitrary prescribed source
multiplier right-hand side.  No pressure boundary trace or other boundary
semantics beyond the explicitly defined face selectors is claimed here.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Per-cell boundary data gathered from the face selectors -/

/-- Per-cell essential-Neumann face-moment data on the first-level `RT_1`
partition: sum `faceNeumannDataRT1` over the three local faces `(a,e)`. -/
noncomputable def firstLevelCellNeumannMomentRT1 (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ) (a : Fin 4) : Fin 8 → ℝ :=
  ∑ e : Fin 3, faceNeumannDataRT1 tag (data a) (a, e)

/-- Per-cell weak-Dirichlet boundary load on the first-level `RT_1` partition:
sum `faceWeakDirichletLoadRT1` over the three local faces `(a,e)`. -/
noncomputable def firstLevelCellDirichletLoadRT1 (tag : EdgeBoundaryPartition)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) (a : Fin 4) : Fin 8 → ℝ :=
  ∑ e : Fin 3, faceWeakDirichletLoadRT1 tag (g a) (a, e)

/-- Per-cell weak-Dirichlet boundary load on the first-level `RT_2` partition:
sum `faceWeakDirichletLoadRT2` over the three local faces `(a,e)`. -/
noncomputable def firstLevelCellDirichletLoadRT2 (tag : EdgeBoundaryPartition)
    (g : Fin 4 → Fin 3 → Fin 3 → ℝ) (a : Fin 4) : Fin 15 → ℝ :=
  ∑ e : Fin 3, faceWeakDirichletLoadRT2 tag (g a) (a, e)

/-- Per-cell essential-Neumann face-moment data on the depth-two `RT_2`
partition: sum `depth2FaceNeumannDataRT2` over the three local faces `(c,e)`. -/
noncomputable def depth2CellNeumannMomentRT2 (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (c : Fin 2 → Fin 4) :
    Fin 15 → ℝ :=
  ∑ e : Fin 3, depth2FaceNeumannDataRT2 tag (data c) (c, e)

/-- Per-cell weak-Dirichlet boundary load on the depth-two `RT_2` partition:
sum `depth2FaceWeakDirichletLoadRT2` over the three local faces `(c,e)`. -/
noncomputable def depth2CellDirichletLoadRT2 (tag : EdgeBoundaryPartition)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (c : Fin 2 → Fin 4) :
    Fin 15 → ℝ :=
  ∑ e : Fin 3, depth2FaceWeakDirichletLoadRT2 tag (g c) (c, e)

/-- Per-cell weak-Dirichlet boundary load on the depth-two `RT_1` partition:
sum `depth2FaceWeakDirichletLoadRT1` over the three local faces `(c,e)`. -/
noncomputable def depth2CellDirichletLoadRT1 (tag : EdgeBoundaryPartition)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 2 → ℝ) (c : Fin 2 → Fin 4) :
    Fin 8 → ℝ :=
  ∑ e : Fin 3, depth2FaceWeakDirichletLoadRT1 tag (g c) (c, e)

/-! ## Global boundary data blocks -/

/-- Global first-level `RT_1` essential-Neumann face-moment data vector. -/
noncomputable def globalNeumannMomentRT1 (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ) : Fin 4 × Fin 8 → ℝ :=
  fun z => firstLevelCellNeumannMomentRT1 tag data z.1 z.2

/-- Global first-level `RT_1` weak-Dirichlet boundary load vector. -/
noncomputable def globalDirichletLoadRT1 (tag : EdgeBoundaryPartition)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) : Fin 4 × Fin 8 → ℝ :=
  fun z => firstLevelCellDirichletLoadRT1 tag g z.1 z.2

/-- Global first-level `RT_2` weak-Dirichlet boundary load vector. -/
noncomputable def firstLevelGlobalDirichletLoadRT2 (tag : EdgeBoundaryPartition)
    (g : Fin 4 → Fin 3 → Fin 3 → ℝ) : Fin 4 × Fin 15 → ℝ :=
  fun z => firstLevelCellDirichletLoadRT2 tag g z.1 z.2

/-- Global depth-two `RT_2` essential-Neumann face-moment data vector. -/
noncomputable def depth2NeumannMomentRT2 (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    (Fin 2 → Fin 4) × Fin 15 → ℝ :=
  fun z => depth2CellNeumannMomentRT2 tag data z.1 z.2

/-- Global depth-two `RT_2` weak-Dirichlet boundary load vector. -/
noncomputable def depth2DirichletLoadRT2 (tag : EdgeBoundaryPartition)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    (Fin 2 → Fin 4) × Fin 15 → ℝ :=
  fun z => depth2CellDirichletLoadRT2 tag g z.1 z.2

/-- Global depth-two `RT_1` weak-Dirichlet boundary load vector. -/
noncomputable def depth2GlobalDirichletLoadRT1 (tag : EdgeBoundaryPartition)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 2 → ℝ) :
    (Fin 2 → Fin 4) × Fin 8 → ℝ :=
  fun z => depth2CellDirichletLoadRT1 tag g z.1 z.2

/-! ## Flux lifts and boundary right-hand-side shifts -/

/-- First-level `RT_1` mass-weighted lift of the prescribed Neumann moments:
`W *ᵥ (dofLeftInverseRT1R *ᵥ e_N)`. -/
noncomputable def firstLevelCellNeumannFluxLiftRT1 (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ) (cell : Fin 4) : Fin 8 → ℝ :=
  (rt1MassMatrix a b c).mulVec
    (dofLeftInverseRT1R.mulVec (firstLevelCellNeumannMomentRT1 tag data cell))

/-- First-level `RT_1` boundary flux RHS shift
`-(W *ᵥ c_N + G_D)`. -/
noncomputable def firstLevelCellBoundaryFluxShiftRT1 (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) (cell : Fin 4) : Fin 8 → ℝ :=
  - (firstLevelCellNeumannFluxLiftRT1 a b c tag data cell
      + firstLevelCellDirichletLoadRT1 tag g cell)

/-- Global first-level `RT_1` mass-weighted Neumann lift. -/
noncomputable def globalNeumannFluxLiftRT1 (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ) : Fin 4 × Fin 8 → ℝ :=
  fun z => firstLevelCellNeumannFluxLiftRT1 a b c tag data z.1 z.2

/-- Global first-level `RT_1` boundary flux RHS shift. -/
noncomputable def globalBoundaryFluxShiftRT1 (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) : Fin 4 × Fin 8 → ℝ :=
  fun z => firstLevelCellBoundaryFluxShiftRT1 a b c tag data g z.1 z.2

/-- Depth-two `RT_2` mass-weighted lift of the prescribed Neumann moments:
`W *ᵥ (dofLeftInverseRT2R *ᵥ e_N)`. -/
noncomputable def depth2CellNeumannFluxLiftRT2 (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (cell : Fin 2 → Fin 4) :
    Fin 15 → ℝ :=
  (rt2MassMatrix a b c).mulVec
    (dofLeftInverseRT2R.mulVec (depth2CellNeumannMomentRT2 tag data cell))

/-- Depth-two `RT_2` boundary flux RHS shift `-(W *ᵥ c_N + G_D)`. -/
noncomputable def depth2CellBoundaryFluxShiftRT2 (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (cell : Fin 2 → Fin 4) :
    Fin 15 → ℝ :=
  - (depth2CellNeumannFluxLiftRT2 a b c tag data cell
      + depth2CellDirichletLoadRT2 tag g cell)

/-- Global depth-two `RT_2` mass-weighted Neumann lift. -/
noncomputable def depth2NeumannFluxLiftRT2 (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    (Fin 2 → Fin 4) × Fin 15 → ℝ :=
  fun z => depth2CellNeumannFluxLiftRT2 a b c tag data z.1 z.2

/-- Global depth-two `RT_2` boundary flux RHS shift. -/
noncomputable def depth2BoundaryFluxShiftRT2 (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    (Fin 2 → Fin 4) × Fin 15 → ℝ :=
  fun z => depth2CellBoundaryFluxShiftRT2 a b c tag data g z.1 z.2

lemma globalBoundaryFluxShiftRT1_eq (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    globalBoundaryFluxShiftRT1 a b c tag data g =
      - (globalNeumannFluxLiftRT1 a b c tag data + globalDirichletLoadRT1 tag g) := rfl

lemma depth2BoundaryFluxShiftRT2_eq (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    depth2BoundaryFluxShiftRT2 a b c tag data g =
      - (depth2NeumannFluxLiftRT2 a b c tag data + depth2DirichletLoadRT2 tag g) := rfl

/-! ## Global boundary RHS pairs for stacked KKT systems -/

/-- Boundary right-hand-side pair for a first-level `RT_1` stacked KKT system
with `nc` continuity multipliers: flux block equal to the boundary shift,
local-pressure and continuity multiplier blocks both zero. -/
noncomputable def globalBoundaryRHSRT1 {nc : ℕ}
    (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    (Fin 4 × Fin 8 → ℝ) × (Sum (Fin 4 × Fin 3) (Fin nc) → ℝ) :=
  (globalBoundaryFluxShiftRT1 a b c tag data g, 0)

/-- Boundary right-hand-side pair for a depth-two `RT_2` stacked KKT system
with `nc` continuity multipliers. -/
noncomputable def depth2BoundaryRHSRT2 {nc : ℕ}
    (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    ((Fin 2 → Fin 4) × Fin 15 → ℝ) ×
      (Sum ((Fin 2 → Fin 4) × Fin 6) (Fin nc) → ℝ) :=
  (depth2BoundaryFluxShiftRT2 a b c tag data g, 0)

/-- Full first-level `RT_1` coupled RHS with an arbitrary prescribed source
flux block, an arbitrary prescribed pressure/continuity multiplier block, and
the boundary flux shift added in the flux block. -/
noncomputable def globalCoupledRHSWithBoundaryRT1 {nc : ℕ}
    (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (fFlux : Fin 4 × Fin 8 → ℝ)
    (fMult : Sum (Fin 4 × Fin 3) (Fin nc) → ℝ) :
    (Fin 4 × Fin 8 → ℝ) × (Sum (Fin 4 × Fin 3) (Fin nc) → ℝ) :=
  (fFlux + globalBoundaryFluxShiftRT1 a b c tag data g, fMult)

/-- Full depth-two `RT_2` coupled RHS with an arbitrary prescribed source
flux block, an arbitrary prescribed pressure/continuity multiplier block, and
the boundary flux shift added in the flux block. -/
noncomputable def depth2CoupledRHSWithBoundaryRT2 {nc : ℕ}
    (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (fFlux : (Fin 2 → Fin 4) × Fin 15 → ℝ)
    (fMult : Sum ((Fin 2 → Fin 4) × Fin 6) (Fin nc) → ℝ) :
    ((Fin 2 → Fin 4) × Fin 15 → ℝ) ×
      (Sum ((Fin 2 → Fin 4) × Fin 6) (Fin nc) → ℝ) :=
  (fFlux + depth2BoundaryFluxShiftRT2 a b c tag data g, fMult)

@[simp] theorem globalBoundaryRHSRT1_fst {nc : ℕ}
    (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    (globalBoundaryRHSRT1 (nc := nc) a b c tag data g).1 =
      globalBoundaryFluxShiftRT1 a b c tag data g := rfl

@[simp] theorem globalBoundaryRHSRT1_snd {nc : ℕ}
    (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    (globalBoundaryRHSRT1 (nc := nc) a b c tag data g).2 = 0 := rfl

@[simp] theorem depth2BoundaryRHSRT2_fst {nc : ℕ}
    (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    (depth2BoundaryRHSRT2 (nc := nc) a b c tag data g).1 =
      depth2BoundaryFluxShiftRT2 a b c tag data g := rfl

@[simp] theorem depth2BoundaryRHSRT2_snd {nc : ℕ}
    (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    (depth2BoundaryRHSRT2 (nc := nc) a b c tag data g).2 = 0 := rfl

lemma globalCoupledRHSWithBoundaryRT1_eq_add {nc : ℕ}
    (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (fFlux : Fin 4 × Fin 8 → ℝ)
    (fMult : Sum (Fin 4 × Fin 3) (Fin nc) → ℝ) :
    globalCoupledRHSWithBoundaryRT1 a b c tag data g fFlux fMult =
      (fFlux, fMult) + globalBoundaryRHSRT1 (nc := nc) a b c tag data g := by
  apply Prod.ext
  · simp [globalCoupledRHSWithBoundaryRT1, globalBoundaryRHSRT1]
  · simp [globalCoupledRHSWithBoundaryRT1, globalBoundaryRHSRT1]

lemma depth2CoupledRHSWithBoundaryRT2_eq_add {nc : ℕ}
    (a b c : ℝ) (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (fFlux : (Fin 2 → Fin 4) × Fin 15 → ℝ)
    (fMult : Sum ((Fin 2 → Fin 4) × Fin 6) (Fin nc) → ℝ) :
    depth2CoupledRHSWithBoundaryRT2 a b c tag data g fFlux fMult =
      (fFlux, fMult) + depth2BoundaryRHSRT2 (nc := nc) a b c tag data g := by
  apply Prod.ext
  · simp [depth2CoupledRHSWithBoundaryRT2, depth2BoundaryRHSRT2]
  · simp [depth2CoupledRHSWithBoundaryRT2, depth2BoundaryRHSRT2]

/-! ## Linearity in the boundary data -/

lemma weakDirichletLoadRT1_add (e : Fin 3) (g h : Fin 2 → ℝ) :
    weakDirichletLoadRT1 e (g + h) =
      weakDirichletLoadRT1 e g + weakDirichletLoadRT1 e h := by
  funext i
  simp [weakDirichletLoadRT1, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma weakDirichletLoadRT1_smul (e : Fin 3) (r : ℝ) (g : Fin 2 → ℝ) :
    weakDirichletLoadRT1 e (r • g) = r • weakDirichletLoadRT1 e g := by
  funext i
  simp [weakDirichletLoadRT1, Pi.smul_apply, mul_assoc, mul_add]

lemma weakDirichletLoadRT2_add (e : Fin 3) (g h : Fin 3 → ℝ) :
    weakDirichletLoadRT2 e (g + h) =
      weakDirichletLoadRT2 e g + weakDirichletLoadRT2 e h := by
  funext i
  simp [weakDirichletLoadRT2, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma weakDirichletLoadRT2_smul (e : Fin 3) (r : ℝ) (g : Fin 3 → ℝ) :
    weakDirichletLoadRT2 e (r • g) = r • weakDirichletLoadRT2 e g := by
  funext i
  simp [weakDirichletLoadRT2, Pi.smul_apply, Finset.mul_sum, mul_assoc]

lemma edgeMomentEmbeddingRT1_add (e : Fin 3) (g h : Fin 2 → ℝ) :
    edgeMomentEmbeddingRT1 e (g + h) =
      edgeMomentEmbeddingRT1 e g + edgeMomentEmbeddingRT1 e h := by
  funext i
  by_cases hi : 2 * (e : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < 2 * (e : ℕ) + 2
  · simp [edgeMomentEmbeddingRT1, hi, Pi.add_apply]
  · simp [edgeMomentEmbeddingRT1, hi]

lemma edgeMomentEmbeddingRT1_smul (e : Fin 3) (r : ℝ) (g : Fin 2 → ℝ) :
    edgeMomentEmbeddingRT1 e (r • g) = r • edgeMomentEmbeddingRT1 e g := by
  funext i
  by_cases hi : 2 * (e : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < 2 * (e : ℕ) + 2
  · simp [edgeMomentEmbeddingRT1, hi, Pi.smul_apply]
  · simp [edgeMomentEmbeddingRT1, hi]

lemma edgeMomentEmbeddingRT2_add (e : Fin 3) (g h : Fin 3 → ℝ) :
    edgeMomentEmbeddingRT2 e (g + h) =
      edgeMomentEmbeddingRT2 e g + edgeMomentEmbeddingRT2 e h := by
  funext i
  by_cases hi : 3 * (e : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < 3 * (e : ℕ) + 3
  · simp [edgeMomentEmbeddingRT2, hi, Pi.add_apply]
  · simp [edgeMomentEmbeddingRT2, hi]

lemma edgeMomentEmbeddingRT2_smul (e : Fin 3) (r : ℝ) (g : Fin 3 → ℝ) :
    edgeMomentEmbeddingRT2 e (r • g) = r • edgeMomentEmbeddingRT2 e g := by
  funext i
  by_cases hi : 3 * (e : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < 3 * (e : ℕ) + 3
  · simp [edgeMomentEmbeddingRT2, hi, Pi.smul_apply]
  · simp [edgeMomentEmbeddingRT2, hi]

lemma faceNeumannDataRT1_add (tag : EdgeBoundaryPartition)
    (data₁ data₂ : Fin 3 → Fin 2 → ℝ) (x : FirstLevelFace) :
    faceNeumannDataRT1 tag (data₁ + data₂) x =
      faceNeumannDataRT1 tag data₁ x + faceNeumannDataRT1 tag data₂ x := by
  by_cases hx : faceCategory tag x = .neumannEssential
  · simp [faceNeumannDataRT1, hx, edgeMomentEmbeddingRT1_add]
  · simp [faceNeumannDataRT1, hx]

lemma faceNeumannDataRT1_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (data : Fin 3 → Fin 2 → ℝ) (x : FirstLevelFace) :
    faceNeumannDataRT1 tag (r • data) x =
      r • faceNeumannDataRT1 tag data x := by
  by_cases hx : faceCategory tag x = .neumannEssential
  · simp [faceNeumannDataRT1, hx, edgeMomentEmbeddingRT1_smul]
  · simp [faceNeumannDataRT1, hx]

lemma faceWeakDirichletLoadRT1_add (tag : EdgeBoundaryPartition)
    (g h : Fin 3 → Fin 2 → ℝ) (x : FirstLevelFace) :
    faceWeakDirichletLoadRT1 tag (g + h) x =
      faceWeakDirichletLoadRT1 tag g x + faceWeakDirichletLoadRT1 tag h x := by
  by_cases hx : faceCategory tag x = .dirichletWeak
  · simp [faceWeakDirichletLoadRT1, hx, weakDirichletLoadRT1_add]
  · simp [faceWeakDirichletLoadRT1, hx]

lemma faceWeakDirichletLoadRT1_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (g : Fin 3 → Fin 2 → ℝ) (x : FirstLevelFace) :
    faceWeakDirichletLoadRT1 tag (r • g) x =
      r • faceWeakDirichletLoadRT1 tag g x := by
  by_cases hx : faceCategory tag x = .dirichletWeak
  · simp [faceWeakDirichletLoadRT1, hx, weakDirichletLoadRT1_smul]
  · simp [faceWeakDirichletLoadRT1, hx]

lemma faceWeakDirichletLoadRT2_add (tag : EdgeBoundaryPartition)
    (g h : Fin 3 → Fin 3 → ℝ) (x : FirstLevelFace) :
    faceWeakDirichletLoadRT2 tag (g + h) x =
      faceWeakDirichletLoadRT2 tag g x + faceWeakDirichletLoadRT2 tag h x := by
  by_cases hx : faceCategory tag x = .dirichletWeak
  · simp [faceWeakDirichletLoadRT2, hx, weakDirichletLoadRT2_add]
  · simp [faceWeakDirichletLoadRT2, hx]

lemma faceWeakDirichletLoadRT2_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (g : Fin 3 → Fin 3 → ℝ) (x : FirstLevelFace) :
    faceWeakDirichletLoadRT2 tag (r • g) x =
      r • faceWeakDirichletLoadRT2 tag g x := by
  by_cases hx : faceCategory tag x = .dirichletWeak
  · simp [faceWeakDirichletLoadRT2, hx, weakDirichletLoadRT2_smul]
  · simp [faceWeakDirichletLoadRT2, hx]

lemma depth2FaceNeumannDataRT2_add (tag : EdgeBoundaryPartition)
    (data₁ data₂ : Fin 3 → Fin 3 → ℝ) (x : Depth2Face) :
    depth2FaceNeumannDataRT2 tag (data₁ + data₂) x =
      depth2FaceNeumannDataRT2 tag data₁ x + depth2FaceNeumannDataRT2 tag data₂ x := by
  by_cases hx : depth2FaceCategory tag x = .neumannEssential
  · simp [depth2FaceNeumannDataRT2, hx, edgeMomentEmbeddingRT2_add]
  · simp [depth2FaceNeumannDataRT2, hx]

lemma depth2FaceNeumannDataRT2_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (data : Fin 3 → Fin 3 → ℝ) (x : Depth2Face) :
    depth2FaceNeumannDataRT2 tag (r • data) x =
      r • depth2FaceNeumannDataRT2 tag data x := by
  by_cases hx : depth2FaceCategory tag x = .neumannEssential
  · simp [depth2FaceNeumannDataRT2, hx, edgeMomentEmbeddingRT2_smul]
  · simp [depth2FaceNeumannDataRT2, hx]

lemma depth2FaceWeakDirichletLoadRT1_add (tag : EdgeBoundaryPartition)
    (g h : Fin 3 → Fin 2 → ℝ) (x : Depth2Face) :
    depth2FaceWeakDirichletLoadRT1 tag (g + h) x =
      depth2FaceWeakDirichletLoadRT1 tag g x +
        depth2FaceWeakDirichletLoadRT1 tag h x := by
  by_cases hx : depth2FaceCategory tag x = .dirichletWeak
  · simp [depth2FaceWeakDirichletLoadRT1, hx, weakDirichletLoadRT1_add]
  · simp [depth2FaceWeakDirichletLoadRT1, hx]

lemma depth2FaceWeakDirichletLoadRT1_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (g : Fin 3 → Fin 2 → ℝ) (x : Depth2Face) :
    depth2FaceWeakDirichletLoadRT1 tag (r • g) x =
      r • depth2FaceWeakDirichletLoadRT1 tag g x := by
  by_cases hx : depth2FaceCategory tag x = .dirichletWeak
  · simp [depth2FaceWeakDirichletLoadRT1, hx, weakDirichletLoadRT1_smul]
  · simp [depth2FaceWeakDirichletLoadRT1, hx]

lemma depth2FaceWeakDirichletLoadRT2_add (tag : EdgeBoundaryPartition)
    (g h : Fin 3 → Fin 3 → ℝ) (x : Depth2Face) :
    depth2FaceWeakDirichletLoadRT2 tag (g + h) x =
      depth2FaceWeakDirichletLoadRT2 tag g x +
        depth2FaceWeakDirichletLoadRT2 tag h x := by
  by_cases hx : depth2FaceCategory tag x = .dirichletWeak
  · simp [depth2FaceWeakDirichletLoadRT2, hx, weakDirichletLoadRT2_add]
  · simp [depth2FaceWeakDirichletLoadRT2, hx]

lemma depth2FaceWeakDirichletLoadRT2_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (g : Fin 3 → Fin 3 → ℝ) (x : Depth2Face) :
    depth2FaceWeakDirichletLoadRT2 tag (r • g) x =
      r • depth2FaceWeakDirichletLoadRT2 tag g x := by
  by_cases hx : depth2FaceCategory tag x = .dirichletWeak
  · simp [depth2FaceWeakDirichletLoadRT2, hx, weakDirichletLoadRT2_smul]
  · simp [depth2FaceWeakDirichletLoadRT2, hx]

lemma firstLevelCellNeumannMomentRT1_add (tag : EdgeBoundaryPartition)
    (data₁ data₂ : Fin 4 → Fin 3 → Fin 2 → ℝ) (a : Fin 4) :
    firstLevelCellNeumannMomentRT1 tag (data₁ + data₂) a =
      firstLevelCellNeumannMomentRT1 tag data₁ a +
        firstLevelCellNeumannMomentRT1 tag data₂ a := by
  simp [firstLevelCellNeumannMomentRT1, faceNeumannDataRT1_add,
    Finset.sum_add_distrib]

lemma firstLevelCellNeumannMomentRT1_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ) (a : Fin 4) :
    firstLevelCellNeumannMomentRT1 tag (r • data) a =
      r • firstLevelCellNeumannMomentRT1 tag data a := by
  simp [firstLevelCellNeumannMomentRT1, faceNeumannDataRT1_smul, Finset.smul_sum]

lemma firstLevelCellDirichletLoadRT1_add (tag : EdgeBoundaryPartition)
    (g h : Fin 4 → Fin 3 → Fin 2 → ℝ) (a : Fin 4) :
    firstLevelCellDirichletLoadRT1 tag (g + h) a =
      firstLevelCellDirichletLoadRT1 tag g a +
        firstLevelCellDirichletLoadRT1 tag h a := by
  simp [firstLevelCellDirichletLoadRT1, faceWeakDirichletLoadRT1_add,
    Finset.sum_add_distrib]

lemma firstLevelCellDirichletLoadRT1_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) (a : Fin 4) :
    firstLevelCellDirichletLoadRT1 tag (r • g) a =
      r • firstLevelCellDirichletLoadRT1 tag g a := by
  simp [firstLevelCellDirichletLoadRT1, faceWeakDirichletLoadRT1_smul,
    Finset.smul_sum]

lemma firstLevelCellDirichletLoadRT2_add (tag : EdgeBoundaryPartition)
    (g h : Fin 4 → Fin 3 → Fin 3 → ℝ) (a : Fin 4) :
    firstLevelCellDirichletLoadRT2 tag (g + h) a =
      firstLevelCellDirichletLoadRT2 tag g a +
        firstLevelCellDirichletLoadRT2 tag h a := by
  simp [firstLevelCellDirichletLoadRT2, faceWeakDirichletLoadRT2_add,
    Finset.sum_add_distrib]

lemma firstLevelCellDirichletLoadRT2_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (g : Fin 4 → Fin 3 → Fin 3 → ℝ) (a : Fin 4) :
    firstLevelCellDirichletLoadRT2 tag (r • g) a =
      r • firstLevelCellDirichletLoadRT2 tag g a := by
  simp [firstLevelCellDirichletLoadRT2, faceWeakDirichletLoadRT2_smul,
    Finset.smul_sum]

lemma depth2CellNeumannMomentRT2_add (tag : EdgeBoundaryPartition)
    (data₁ data₂ : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (c : Fin 2 → Fin 4) :
    depth2CellNeumannMomentRT2 tag (data₁ + data₂) c =
      depth2CellNeumannMomentRT2 tag data₁ c +
        depth2CellNeumannMomentRT2 tag data₂ c := by
  simp [depth2CellNeumannMomentRT2, depth2FaceNeumannDataRT2_add,
    Finset.sum_add_distrib]

lemma depth2CellNeumannMomentRT2_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (c : Fin 2 → Fin 4) :
    depth2CellNeumannMomentRT2 tag (r • data) c =
      r • depth2CellNeumannMomentRT2 tag data c := by
  simp [depth2CellNeumannMomentRT2, depth2FaceNeumannDataRT2_smul,
    Finset.smul_sum]

lemma depth2CellDirichletLoadRT2_add (tag : EdgeBoundaryPartition)
    (g h : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (c : Fin 2 → Fin 4) :
    depth2CellDirichletLoadRT2 tag (g + h) c =
      depth2CellDirichletLoadRT2 tag g c +
        depth2CellDirichletLoadRT2 tag h c := by
  simp [depth2CellDirichletLoadRT2, depth2FaceWeakDirichletLoadRT2_add,
    Finset.sum_add_distrib]

lemma depth2CellDirichletLoadRT2_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (c : Fin 2 → Fin 4) :
    depth2CellDirichletLoadRT2 tag (r • g) c =
      r • depth2CellDirichletLoadRT2 tag g c := by
  simp [depth2CellDirichletLoadRT2, depth2FaceWeakDirichletLoadRT2_smul,
    Finset.smul_sum]

lemma depth2CellDirichletLoadRT1_add (tag : EdgeBoundaryPartition)
    (g h : (Fin 2 → Fin 4) → Fin 3 → Fin 2 → ℝ) (c : Fin 2 → Fin 4) :
    depth2CellDirichletLoadRT1 tag (g + h) c =
      depth2CellDirichletLoadRT1 tag g c +
        depth2CellDirichletLoadRT1 tag h c := by
  simp [depth2CellDirichletLoadRT1, depth2FaceWeakDirichletLoadRT1_add,
    Finset.sum_add_distrib]

lemma depth2CellDirichletLoadRT1_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 2 → ℝ) (c : Fin 2 → Fin 4) :
    depth2CellDirichletLoadRT1 tag (r • g) c =
      r • depth2CellDirichletLoadRT1 tag g c := by
  simp [depth2CellDirichletLoadRT1, depth2FaceWeakDirichletLoadRT1_smul,
    Finset.smul_sum]

/-! ## Global linearity -/

lemma globalNeumannMomentRT1_add (tag : EdgeBoundaryPartition)
    (data₁ data₂ : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    globalNeumannMomentRT1 tag (data₁ + data₂) =
      globalNeumannMomentRT1 tag data₁ + globalNeumannMomentRT1 tag data₂ := by
  funext z
  rcases z with ⟨a, i⟩
  exact congrFun (firstLevelCellNeumannMomentRT1_add tag data₁ data₂ a) i

lemma globalNeumannMomentRT1_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    globalNeumannMomentRT1 tag (r • data) =
      r • globalNeumannMomentRT1 tag data := by
  funext z
  rcases z with ⟨a, i⟩
  exact congrFun (firstLevelCellNeumannMomentRT1_smul tag r data a) i

lemma globalDirichletLoadRT1_add (tag : EdgeBoundaryPartition)
    (g h : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    globalDirichletLoadRT1 tag (g + h) =
      globalDirichletLoadRT1 tag g + globalDirichletLoadRT1 tag h := by
  funext z
  rcases z with ⟨a, i⟩
  exact congrFun (firstLevelCellDirichletLoadRT1_add tag g h a) i

lemma globalDirichletLoadRT1_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    globalDirichletLoadRT1 tag (r • g) =
      r • globalDirichletLoadRT1 tag g := by
  funext z
  rcases z with ⟨a, i⟩
  exact congrFun (firstLevelCellDirichletLoadRT1_smul tag r g a) i

lemma depth2NeumannMomentRT2_add (tag : EdgeBoundaryPartition)
    (data₁ data₂ : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    depth2NeumannMomentRT2 tag (data₁ + data₂) =
      depth2NeumannMomentRT2 tag data₁ + depth2NeumannMomentRT2 tag data₂ := by
  funext z
  rcases z with ⟨c, i⟩
  exact congrFun (depth2CellNeumannMomentRT2_add tag data₁ data₂ c) i

lemma depth2NeumannMomentRT2_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    depth2NeumannMomentRT2 tag (r • data) =
      r • depth2NeumannMomentRT2 tag data := by
  funext z
  rcases z with ⟨c, i⟩
  exact congrFun (depth2CellNeumannMomentRT2_smul tag r data c) i

lemma depth2DirichletLoadRT2_add (tag : EdgeBoundaryPartition)
    (g h : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    depth2DirichletLoadRT2 tag (g + h) =
      depth2DirichletLoadRT2 tag g + depth2DirichletLoadRT2 tag h := by
  funext z
  rcases z with ⟨c, i⟩
  exact congrFun (depth2CellDirichletLoadRT2_add tag g h c) i

lemma depth2DirichletLoadRT2_smul (tag : EdgeBoundaryPartition) (r : ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) :
    depth2DirichletLoadRT2 tag (r • g) =
      r • depth2DirichletLoadRT2 tag g := by
  funext z
  rcases z with ⟨c, i⟩
  exact congrFun (depth2CellDirichletLoadRT2_smul tag r g c) i

/-! ## Flux-lift and boundary-shift linearity -/

lemma firstLevelCellNeumannFluxLiftRT1_add (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data₁ data₂ : Fin 4 → Fin 3 → Fin 2 → ℝ) (cell : Fin 4) :
    firstLevelCellNeumannFluxLiftRT1 a b c tag (data₁ + data₂) cell =
      firstLevelCellNeumannFluxLiftRT1 a b c tag data₁ cell +
        firstLevelCellNeumannFluxLiftRT1 a b c tag data₂ cell := by
  simp [firstLevelCellNeumannFluxLiftRT1,
    firstLevelCellNeumannMomentRT1_add, Matrix.mulVec_add]

lemma firstLevelCellNeumannFluxLiftRT1_smul (a b c r : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ) (cell : Fin 4) :
    firstLevelCellNeumannFluxLiftRT1 a b c tag (r • data) cell =
      r • firstLevelCellNeumannFluxLiftRT1 a b c tag data cell := by
  simp [firstLevelCellNeumannFluxLiftRT1,
    firstLevelCellNeumannMomentRT1_smul, Matrix.mulVec_smul]

lemma firstLevelCellBoundaryFluxShiftRT1_add (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data₁ data₂ : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g₁ g₂ : Fin 4 → Fin 3 → Fin 2 → ℝ) (cell : Fin 4) :
    firstLevelCellBoundaryFluxShiftRT1 a b c tag (data₁ + data₂) (g₁ + g₂) cell =
      firstLevelCellBoundaryFluxShiftRT1 a b c tag data₁ g₁ cell +
        firstLevelCellBoundaryFluxShiftRT1 a b c tag data₂ g₂ cell := by
  funext i
  simp [firstLevelCellBoundaryFluxShiftRT1,
    firstLevelCellNeumannFluxLiftRT1_add,
    firstLevelCellDirichletLoadRT1_add]
  ring

lemma firstLevelCellBoundaryFluxShiftRT1_smul (a b c r : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) (cell : Fin 4) :
    firstLevelCellBoundaryFluxShiftRT1 a b c tag (r • data) (r • g) cell =
      r • firstLevelCellBoundaryFluxShiftRT1 a b c tag data g cell := by
  funext i
  simp [firstLevelCellBoundaryFluxShiftRT1,
    firstLevelCellNeumannFluxLiftRT1_smul,
    firstLevelCellDirichletLoadRT1_smul]
  ring

lemma depth2CellNeumannFluxLiftRT2_add (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data₁ data₂ : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (cell : Fin 2 → Fin 4) :
    depth2CellNeumannFluxLiftRT2 a b c tag (data₁ + data₂) cell =
      depth2CellNeumannFluxLiftRT2 a b c tag data₁ cell +
        depth2CellNeumannFluxLiftRT2 a b c tag data₂ cell := by
  simp [depth2CellNeumannFluxLiftRT2,
    depth2CellNeumannMomentRT2_add, Matrix.mulVec_add]

lemma depth2CellNeumannFluxLiftRT2_smul (a b c r : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (cell : Fin 2 → Fin 4) :
    depth2CellNeumannFluxLiftRT2 a b c tag (r • data) cell =
      r • depth2CellNeumannFluxLiftRT2 a b c tag data cell := by
  simp [depth2CellNeumannFluxLiftRT2,
    depth2CellNeumannMomentRT2_smul, Matrix.mulVec_smul]

lemma depth2CellBoundaryFluxShiftRT2_add (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data₁ data₂ : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g₁ g₂ : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (cell : Fin 2 → Fin 4) :
    depth2CellBoundaryFluxShiftRT2 a b c tag (data₁ + data₂) (g₁ + g₂) cell =
      depth2CellBoundaryFluxShiftRT2 a b c tag data₁ g₁ cell +
        depth2CellBoundaryFluxShiftRT2 a b c tag data₂ g₂ cell := by
  funext i
  simp [depth2CellBoundaryFluxShiftRT2,
    depth2CellNeumannFluxLiftRT2_add,
    depth2CellDirichletLoadRT2_add]
  ring

lemma depth2CellBoundaryFluxShiftRT2_smul (a b c r : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (cell : Fin 2 → Fin 4) :
    depth2CellBoundaryFluxShiftRT2 a b c tag (r • data) (r • g) cell =
      r • depth2CellBoundaryFluxShiftRT2 a b c tag data g cell := by
  funext i
  simp [depth2CellBoundaryFluxShiftRT2,
    depth2CellNeumannFluxLiftRT2_smul,
    depth2CellDirichletLoadRT2_smul]
  ring

/-! ## Vanishing and support on the declared boundary classes -/

lemma firstLevelCellNeumannMomentRT1_eq_zero_of_allDirichlet
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ) (a : Fin 4) :
    firstLevelCellNeumannMomentRT1 allDirichletPartition data a = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  apply faceNeumannDataRT1_of_not_neumann
  intro hc
  have h := (faceCategory_eq_neumannEssential_iff allDirichletPartition
    (a, e)).mp hc
  simp [allDirichletPartition] at h

lemma firstLevelCellDirichletLoadRT1_eq_zero_of_allNeumann
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) (a : Fin 4) :
    firstLevelCellDirichletLoadRT1 allNeumannPartition g a = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  apply faceWeakDirichletLoadRT1_of_not_dirichlet
  intro hc
  have h := (faceCategory_eq_dirichletWeak_iff allNeumannPartition
    (a, e)).mp hc
  simp [allNeumannPartition] at h

lemma depth2CellNeumannMomentRT2_eq_zero_of_allDirichlet
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (c : Fin 2 → Fin 4) :
    depth2CellNeumannMomentRT2 allDirichletPartition data c = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  apply depth2FaceNeumannDataRT2_of_not_neumann
  intro hc
  have h := (depth2FaceCategory_eq_neumannEssential_iff allDirichletPartition
    (c, e)).mp hc
  simp [allDirichletPartition] at h

lemma depth2CellDirichletLoadRT2_eq_zero_of_allNeumann
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ) (c : Fin 2 → Fin 4) :
    depth2CellDirichletLoadRT2 allNeumannPartition g c = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  apply depth2FaceWeakDirichletLoadRT2_of_not_dirichlet
  intro hc
  have h := (depth2FaceCategory_eq_dirichletWeak_iff allNeumannPartition
    (c, e)).mp hc
  simp [allNeumannPartition] at h

lemma firstLevelCellNeumannMomentRT1_three (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    firstLevelCellNeumannMomentRT1 tag data 3 = 0 := by
  simp [firstLevelCellNeumannMomentRT1, faceNeumannDataRT1, faceCategory,
    dyadicBoundary_eq]

lemma firstLevelCellDirichletLoadRT1_three (tag : EdgeBoundaryPartition)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) :
    firstLevelCellDirichletLoadRT1 tag g 3 = 0 := by
  simp [firstLevelCellDirichletLoadRT1, faceWeakDirichletLoadRT1, faceCategory,
    dyadicBoundary_eq]

/-! ## Exact sign check against the spec mixed reduced convention -/

theorem Fspec_transpose_cellBoundaryFluxShiftRT1 (a b c : ℝ)
    (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ) (cell : Fin 4) :
    Fspecᵀ.mulVec (firstLevelCellBoundaryFluxShiftRT1 a b c tag data g cell) =
      - (Fspecᵀ.mulVec (firstLevelCellNeumannFluxLiftRT1 a b c tag data cell) +
          Fspecᵀ.mulVec (firstLevelCellDirichletLoadRT1 tag g cell)) := by
  simp [firstLevelCellBoundaryFluxShiftRT1, Matrix.mulVec_neg,
    Matrix.mulVec_add]

/-! ## Existence and uniqueness of the coupled KKT systems with boundary shifts -/

/-- The globally coupled first-level `RT_1` stacked KKT system with boundary
flux shift and arbitrary prescribed source RHS is uniquely solvable, assuming
SPD reference mass and injectivity of the stacked constraint. -/
theorem global_coupled_rt1_boundary_kkt_exists_unique
    {nc : ℕ} {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (tag : EdgeBoundaryPartition)
    (data : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (g : Fin 4 → Fin 3 → Fin 2 → ℝ)
    (B : Fin 4 → Matrix (Fin 8) (Fin 3) ℝ)
    (C : Matrix (Fin 4 × Fin 8) (Fin nc) ℝ)
    (hBstack : Function.Injective (stackedConstraint B C).mulVec)
    (fFlux : Fin 4 × Fin 8 → ℝ)
    (fMult : Sum (Fin 4 × Fin 3) (Fin nc) → ℝ) :
    ∃! z : (Fin 4 × Fin 8 → ℝ) × (Sum (Fin 4 × Fin 3) (Fin nc) → ℝ),
      kktMapGen
          (blockDiagMatrix (fun _ : Fin 4 => rt1MassMatrix a b c))
          (stackedConstraint B C) z =
        globalCoupledRHSWithBoundaryRT1 a b c tag data g fFlux fMult :=
  global_coupled_kkt_exists_unique
    (fun _ : Fin 4 => rt1MassMatrix a b c) B C
    (fun _ => rt1MassMatrix_quadPosDef ha hdet) hBstack _

/-- The globally coupled depth-two `RT_2` stacked KKT system with boundary
flux shift and arbitrary prescribed source RHS is uniquely solvable, assuming
SPD reference mass and injectivity of the stacked constraint. -/
theorem depth2_coupled_rt2_boundary_kkt_exists_unique
    {nc : ℕ} {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (tag : EdgeBoundaryPartition)
    (data : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (g : (Fin 2 → Fin 4) → Fin 3 → Fin 3 → ℝ)
    (B : (Fin 2 → Fin 4) → Matrix (Fin 15) (Fin 6) ℝ)
    (C : Matrix ((Fin 2 → Fin 4) × Fin 15) (Fin nc) ℝ)
    (hBstack : Function.Injective (stackedConstraint B C).mulVec)
    (fFlux : (Fin 2 → Fin 4) × Fin 15 → ℝ)
    (fMult : Sum ((Fin 2 → Fin 4) × Fin 6) (Fin nc) → ℝ) :
    ∃! z : ((Fin 2 → Fin 4) × Fin 15 → ℝ) ×
        (Sum ((Fin 2 → Fin 4) × Fin 6) (Fin nc) → ℝ),
      kktMapGen
          (blockDiagMatrix (fun _ : Fin 2 → Fin 4 => rt2MassMatrix a b c))
          (stackedConstraint B C) z =
        depth2CoupledRHSWithBoundaryRT2 a b c tag data g fFlux fMult :=
  global_coupled_kkt_exists_unique
    (fun _ : Fin 2 → Fin 4 => rt2MassMatrix a b c) B C
    (fun _ => rt2MassMatrix_quadPosDef ha hdet) hBstack _

end HOFVM.PFRTTri

-- Standard axioms only.
#print axioms HOFVM.PFRTTri.firstLevelCellNeumannMomentRT1_add
#print axioms HOFVM.PFRTTri.firstLevelCellNeumannMomentRT1_smul
#print axioms HOFVM.PFRTTri.firstLevelCellDirichletLoadRT1_add
#print axioms HOFVM.PFRTTri.firstLevelCellDirichletLoadRT1_smul
#print axioms HOFVM.PFRTTri.depth2CellNeumannMomentRT2_add
#print axioms HOFVM.PFRTTri.depth2CellNeumannMomentRT2_smul
#print axioms HOFVM.PFRTTri.depth2CellDirichletLoadRT2_add
#print axioms HOFVM.PFRTTri.depth2CellDirichletLoadRT2_smul
#print axioms HOFVM.PFRTTri.globalNeumannMomentRT1_add
#print axioms HOFVM.PFRTTri.globalDirichletLoadRT1_add
#print axioms HOFVM.PFRTTri.depth2NeumannMomentRT2_add
#print axioms HOFVM.PFRTTri.depth2DirichletLoadRT2_add
#print axioms HOFVM.PFRTTri.firstLevelCellNeumannFluxLiftRT1_add
#print axioms HOFVM.PFRTTri.firstLevelCellNeumannFluxLiftRT1_smul
#print axioms HOFVM.PFRTTri.firstLevelCellBoundaryFluxShiftRT1_add
#print axioms HOFVM.PFRTTri.firstLevelCellBoundaryFluxShiftRT1_smul
#print axioms HOFVM.PFRTTri.depth2CellNeumannFluxLiftRT2_add
#print axioms HOFVM.PFRTTri.depth2CellNeumannFluxLiftRT2_smul
#print axioms HOFVM.PFRTTri.depth2CellBoundaryFluxShiftRT2_add
#print axioms HOFVM.PFRTTri.depth2CellBoundaryFluxShiftRT2_smul
#print axioms HOFVM.PFRTTri.firstLevelCellNeumannMomentRT1_eq_zero_of_allDirichlet
#print axioms HOFVM.PFRTTri.firstLevelCellDirichletLoadRT1_eq_zero_of_allNeumann
#print axioms HOFVM.PFRTTri.depth2CellNeumannMomentRT2_eq_zero_of_allDirichlet
#print axioms HOFVM.PFRTTri.depth2CellDirichletLoadRT2_eq_zero_of_allNeumann
#print axioms HOFVM.PFRTTri.firstLevelCellNeumannMomentRT1_three
#print axioms HOFVM.PFRTTri.firstLevelCellDirichletLoadRT1_three
#print axioms HOFVM.PFRTTri.Fspec_transpose_cellBoundaryFluxShiftRT1
#print axioms HOFVM.PFRTTri.global_coupled_rt1_boundary_kkt_exists_unique
#print axioms HOFVM.PFRTTri.depth2_coupled_rt2_boundary_kkt_exists_unique
