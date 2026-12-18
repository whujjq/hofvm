/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A concrete centroid-dual vertex-centered four-cell patch

This file formalizes the smallest Cartesian instance of
`pf-rt-vertex-dual-v1`.  The primal mesh is one unit-square quadrilateral.
Its four primal vertices own the four dual cells, ordered bottom-left,
bottom-right, top-left, top-right exactly as in `centroid_dual_quad_mesh`.
The dual vertices are the primal cell center, four boundary-edge midpoints,
and four original corners.  No triangulation or free geometric parameter occurs.

The proved statements are deliberately concrete:

* the four CCW dual quadrilaterals each have signed area `1/4`, with sum `1`;
* the four interior faces have identical single-valued face indices and opposite
  outward incidence signs in their two owner cells;
* for **arbitrary** face fluxes and cell loads, the sum of the four dual-cell
  residuals equals the outward boundary flux minus the total load.  This is an
  algebraic identity, not merely a property of a converged KKT solution.

This is a finite-patch E2 topology/conservation result.  It does not prove
point-set coverage for a general distorted mesh, local or reduced SPD, RT/Piola
approximation, inf-sup stability, or a convergence-order root theorem.
-/

namespace HOFVM.PFRTVertexDual

open scoped BigOperators

/-- The nine geometric vertices of the one-primal-cell centroid dual patch.
They are ordered as a `3 × 3` grid with coordinates `0, 1/2, 1`. -/
noncomputable def dualPoint : Fin 9 → Fin 2 → ℝ :=
  ![![0, 0], ![1 / 2, 0], ![1, 0],
    ![0, 1 / 2], ![1 / 2, 1 / 2], ![1, 1 / 2],
    ![0, 1], ![1 / 2, 1], ![1, 1]]

/-- CCW geometric vertex indices of the four primal-vertex-owned dual cells. -/
def dualCell : Fin 4 → Fin 4 → Fin 9 :=
  ![![0, 1, 4, 3], ![1, 2, 5, 4],
    ![3, 4, 7, 6], ![4, 5, 8, 7]]

/-- Geometric vertex `k` of dual cell `c`. -/
noncomputable def dualCellVertex (c k : Fin 4) : Fin 2 → ℝ :=
  dualPoint (dualCell c k)

/-- Signed shoelace area of a quadrilateral with CCW vertex order. -/
noncomputable def polygon4SignedArea (p : Fin 4 → Fin 2 → ℝ) : ℝ :=
  ((p 0 0 * p 1 1 - p 1 0 * p 0 1) +
   (p 1 0 * p 2 1 - p 2 0 * p 1 1) +
   (p 2 0 * p 3 1 - p 3 0 * p 2 1) +
   (p 3 0 * p 0 1 - p 0 0 * p 3 1)) / 2

/-- Every concrete dual cell is positively oriented and has area `1/4`. -/
theorem dualCell_signedArea (c : Fin 4) :
    polygon4SignedArea (dualCellVertex c) = 1 / 4 := by
  fin_cases c <;>
    norm_num [polygon4SignedArea, dualCellVertex, dualPoint, dualCell]

/-- The four dual-cell signed areas sum to the unit-square area. -/
theorem dualPatch_total_signedArea :
    ∑ c : Fin 4, polygon4SignedArea (dualCellVertex c) = 1 := by
  norm_num [Fin.sum_univ_four, dualCell_signedArea]

/-- The twelve canonical faces.  Their endpoint pairs, in face-id order, are
`(0,1),(1,2),(0,3),(1,4),(2,5),(3,4),(3,6),(4,5),(4,7),(5,8),(6,7),(7,8)`.
The four interior faces are exactly ids `3,5,7,8`. -/
def incidentFace : Fin 4 → Fin 4 → Fin 12 :=
  ![![0, 3, 5, 2], ![1, 4, 7, 3],
    ![5, 8, 10, 6], ![7, 9, 11, 8]]

/-- Outward canonical-face signs for the four CCW dual cells. -/
noncomputable def incidentSign : Fin 4 → Fin 4 → ℝ :=
  ![![1, 1, -1, -1], ![1, 1, -1, -1],
    ![1, 1, -1, -1], ![1, 1, -1, -1]]

/-- The four shared-face certificates: equal canonical face id and opposite
outward signs.  Unlike an abstract incidence interface, all indices and signs
are explicit and computationally checked here. -/
theorem dualPatch_sharedFaces_opposite (F : Fin 12 → ℝ) :
    (incidentFace 0 1 = 3 ∧ incidentFace 1 3 = 3 ∧
      incidentSign 0 1 * F (incidentFace 0 1) +
        incidentSign 1 3 * F (incidentFace 1 3) = 0) ∧
    (incidentFace 0 2 = 5 ∧ incidentFace 2 0 = 5 ∧
      incidentSign 0 2 * F (incidentFace 0 2) +
        incidentSign 2 0 * F (incidentFace 2 0) = 0) ∧
    (incidentFace 1 2 = 7 ∧ incidentFace 3 0 = 7 ∧
      incidentSign 1 2 * F (incidentFace 1 2) +
        incidentSign 3 0 * F (incidentFace 3 0) = 0) ∧
    (incidentFace 2 1 = 8 ∧ incidentFace 3 3 = 8 ∧
      incidentSign 2 1 * F (incidentFace 2 1) +
        incidentSign 3 3 * F (incidentFace 3 3) = 0) := by
  norm_num [incidentFace, incidentSign]

/-- Outward boundary flux after the four interior-face cancellations. -/
noncomputable def dualPatch_boundaryOutwardFlux (F : Fin 12 → ℝ) : ℝ :=
  F 0 + F 1 - F 2 + F 4 - F 6 + F 9 - F 10 - F 11

/-- Residual of the dual cell owned by primal vertex `c`.  `F` is a single
canonical face-flux vector; no solution or polynomial-reproduction hypothesis
is imposed. -/
noncomputable def dualCellResidual (F : Fin 12 → ℝ) (load : Fin 4 → ℝ)
    (c : Fin 4) : ℝ :=
  (∑ k : Fin 4, incidentSign c k * F (incidentFace c k)) - load c

/-- **Arbitrary-state vertex-dual conservation on the concrete patch.**
The sum of the four local residuals is the outward boundary flux minus the
sum of the loads.  All shared-face terms cancel algebraically. -/
theorem dualPatch_global_balance (F : Fin 12 → ℝ) (load : Fin 4 → ℝ) :
    (∑ c : Fin 4, dualCellResidual F load c) =
      dualPatch_boundaryOutwardFlux F - ∑ c : Fin 4, load c := by
  simp [dualCellResidual, dualPatch_boundaryOutwardFlux,
    incidentFace, incidentSign, Fin.sum_univ_four]
  ring

/-- If all four local balances vanish, global load equals outward boundary flux. -/
theorem dualPatch_conservative_solution
    (F : Fin 12 → ℝ) (load : Fin 4 → ℝ)
    (hlocal : ∀ c, dualCellResidual F load c = 0) :
    dualPatch_boundaryOutwardFlux F = ∑ c : Fin 4, load c := by
  have hglobal := dualPatch_global_balance F load
  simp [hlocal] at hglobal
  linarith

end HOFVM.PFRTVertexDual

#print axioms HOFVM.PFRTVertexDual.dualCell_signedArea
#print axioms HOFVM.PFRTVertexDual.dualPatch_total_signedArea
#print axioms HOFVM.PFRTVertexDual.dualPatch_sharedFaces_opposite
#print axioms HOFVM.PFRTVertexDual.dualPatch_global_balance
#print axioms HOFVM.PFRTVertexDual.dualPatch_conservative_solution
