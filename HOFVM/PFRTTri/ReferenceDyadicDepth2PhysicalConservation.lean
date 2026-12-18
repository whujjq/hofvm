/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicIncidenceDepth2
import HOFVM.PFRTTri.ReferenceDyadicFirstPatchWitness
import HOFVM.PFRTTri.ReferenceDyadicFirstPatchWitnessRT2

/-!
# Depth-two dyadic physical patch conservation

The depth-two cell map of `ReferenceDyadicIncidenceDepth2` is
`depth2CellMap c = dyadicChildMap (c 0) ∘ dyadicChildMap (c 1)`.  Its affine
representation is `affineMapFin (depth2J c) (depth2V c)` with

* `depth2J c = dyadicChildJ (c 0) * dyadicChildJ (c 1)`,
* `depth2V c = dyadicChildV (c 0) + dyadicChildJ (c 0) *ᵥ dyadicChildV (c 1)`.

This file lifts the first-level physical patch balance to the complete
depth-two mesh of `16` cells using the depth-two incidence `depth2Boundary`
and the involution `faceMate2`.

Two concrete rational witnesses are provided: a single depth-two cell carries
a unit normal face moment on the bottom boundary face, all other cells vanish,
and the physical divergence sum equals `1`.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

/-! ## Depth-two affine data -/

/-- The matrix of the depth-two cell map, composing the parent matrix outside
the subchild matrix. -/
noncomputable def depth2J (c : Fin 2 → Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  dyadicChildJ (c 0) * dyadicChildJ (c 1)

/-- The translation of the depth-two cell map. -/
noncomputable def depth2V (c : Fin 2 → Fin 4) : Fin 2 → ℝ :=
  dyadicChildV (c 0) + (dyadicChildJ (c 0)).mulVec (dyadicChildV (c 1))

/-- The depth-two cell map is the affine map determined by `depth2J`,
`depth2V`. -/
lemma depth2CellMap_eq_affineMap (c : Fin 2 → Fin 4) :
    depth2CellMap c = affineMapFin (depth2J c) (depth2V c) := by
  funext x
  rw [depth2CellMap_apply, dyadicChildMap, dyadicChildMap, affineMapFin_comp]
  rfl

lemma depth2J_eq_dyadicJ (c : Fin 2 → Fin 4) :
    depth2J c =
      dyadicJ 2 (fun i : Fin 2 => if i = 0 then c 1 else c 0) := by
  simp [depth2J, dyadicJ, Fin.tail]

lemma depth2V_eq_dyadicV (c : Fin 2 → Fin 4) :
    depth2V c =
      dyadicV 2 (fun i : Fin 2 => if i = 0 then c 1 else c 0) := by
  simp [depth2V, dyadicV, dyadicJ, Fin.tail, Matrix.one_mulVec]

/-- Every depth-two cell map has strictly positive Jacobian determinant. -/
lemma depth2J_det_pos (c : Fin 2 → Fin 4) : 0 < (depth2J c).det := by
  rw [depth2J, Matrix.det_mul]
  exact mul_pos (dyadicChildJ_det_pos (c 0)) (dyadicChildJ_det_pos (c 1))

/-! ## Conditional depth-two physical conservation -/

/-- Depth-two dyadic physical balance for RT1, conditional on the shared-face
zeroth-moment anti-symmetry hypothesis. -/
theorem depth2_dyadic_physical_balanceRT1
    (coeff : (Fin 2 → Fin 4) → Fin 8 → ℚ)
    (hanti : ∀ x : (Fin 2 → Fin 4) × Fin 3, x ∉ depth2Boundary →
      actualFaceMoment (faceMate2 x).2 0
          (basisLin (coeff (faceMate2 x).1))
        = - actualFaceMoment x.2 0 (basisLin (coeff x.1))) :
    (∑ c : Fin 2 → Fin 4,
      ∫ y in affineMapFin (depth2J c) (depth2V c) ''
          referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (depth2J c) (depth2V c)
            (ne_of_gt (depth2J_det_pos c))
            (realVec (basisLin (coeff c))))) ∂volume)
      = ∑ x ∈ depth2Boundary,
        physicalFaceMoment (depth2J x.1) (depth2V x.1)
          (ne_of_gt (depth2J_det_pos x.1)) (basisLin (coeff x.1)) x.2
          (legendre2 0) := by
  apply finite_patch_physical_measure_balance_physicalFaceRT1
    (Cell := Fin 2 → Fin 4)
    (J := depth2J) (v := depth2V)
    (hpos := depth2J_det_pos)
    (coeff := coeff)
    (boundary := depth2Boundary) (mate := faceMate2)
  · intro x
    exact mem_depth2Boundary_iff x
  · intro x
    exact faceMate2_mate x
  · intro x
    exact hanti x

/-- Depth-two dyadic physical balance for RT2, conditional on the shared-face
zeroth-moment anti-symmetry hypothesis. -/
theorem depth2_dyadic_physical_balanceRT2
    (coeff : (Fin 2 → Fin 4) → Fin 15 → ℚ)
    (hanti : ∀ x : (Fin 2 → Fin 4) × Fin 3, x ∉ depth2Boundary →
      actualFaceMomentRT2 (faceMate2 x).2 0
          (basisLinRT2 (coeff (faceMate2 x).1))
        = - actualFaceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1))) :
    (∑ c : Fin 2 → Fin 4,
      ∫ y in affineMapFin (depth2J c) (depth2V c) ''
          referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (depth2J c) (depth2V c)
            (ne_of_gt (depth2J_det_pos c))
            (realVec (basisLinRT2 (coeff c))))) ∂volume)
      = ∑ x ∈ depth2Boundary,
        physicalFaceMoment (depth2J x.1) (depth2V x.1)
          (ne_of_gt (depth2J_det_pos x.1)) (basisLinRT2 (coeff x.1)) x.2
          (legendre2 0) := by
  apply finite_patch_physical_measure_balance_physicalFaceRT2
    (Cell := Fin 2 → Fin 4)
    (J := depth2J) (v := depth2V)
    (hpos := depth2J_det_pos)
    (coeff := coeff)
    (boundary := depth2Boundary) (mate := faceMate2)
  · intro x
    exact mem_depth2Boundary_iff x
  · intro x
    exact faceMate2_mate x
  · intro x
    exact hanti x

/-! ## Explicit nonzero RT1 witness -/

/-- The bottom boundary depth-two cell: parent child `0` and subchild `0`. -/
noncomputable def depth2WitnessCoeff : (Fin 2 → Fin 4) → Fin 8 → ℚ :=
  fun c => if c 0 = 0 ∧ c 1 = 0 then firstPatchCoeffA else 0

lemma actualFaceMoment_depth2WitnessCoeff (c : Fin 2 → Fin 4) (e : Fin 3)
    (i : Fin 2) :
    actualFaceMoment e i (basisLin (depth2WitnessCoeff c)) =
      if c 0 = 0 ∧ c 1 = 0 ∧ faceRow e i = 0 then 1 else 0 := by
  unfold depth2WitnessCoeff
  by_cases h : c 0 = 0 ∧ c 1 = 0
  · rw [ite_eq_left h]
    simp [h, actualFaceMoment_firstPatchCoeffA]
  · rw [ite_eq_right h]
    have hzero : basisLin (0 : Fin 8 → ℚ) = 0 := by simp [basisLin]
    rw [hzero, actualFaceMoment_zero]
    have hfalse : ¬ (c 0 = 0 ∧ c 1 = 0 ∧ faceRow e i = 0) :=
      fun hc => h ⟨hc.1, hc.2.1⟩
    simp [hfalse]

lemma faceRow_zero_eq (e : Fin 3) : faceRow e 0 = 0 ↔ e = 0 := by
  fin_cases e <;> simp [faceRow]

lemma actualFaceMoment_depth2WitnessCoeff_zero (c : Fin 2 → Fin 4) (e : Fin 3) :
    actualFaceMoment e 0 (basisLin (depth2WitnessCoeff c)) =
      if c 0 = 0 ∧ c 1 = 0 ∧ e = 0 then 1 else 0 := by
  rw [actualFaceMoment_depth2WitnessCoeff]
  simp [faceRow_zero_eq]

lemma depth2WitnessCell_mem_boundary :
    (depth2Cell 0 0, (0 : Fin 3)) ∈ depth2Boundary := by
  rw [mem_depth2Boundary_iff_boundaryChildren]
  simp [depth2EdgeFirstBoundary, depth2EdgeSecondBoundary]

lemma depth2WitnessCoeff_hanti :
    ∀ x : (Fin 2 → Fin 4) × Fin 3, x ∉ depth2Boundary →
      actualFaceMoment (faceMate2 x).2 0
          (basisLin (depth2WitnessCoeff (faceMate2 x).1))
        = - actualFaceMoment x.2 0
            (basisLin (depth2WitnessCoeff x.1)) := by
  intro x hx
  have hx0 : ¬ (x.1 0 = 0 ∧ x.1 1 = 0 ∧ x.2 = 0) := by
    rintro ⟨h0, h1, he⟩
    apply hx
    have hc : x.1 = depth2Cell 0 0 := by
      rw [← depth2Cell_eta x.1]
      exact depth2Cell_injective_pair.mpr ⟨h0, h1⟩
    have hxe : x = (depth2Cell 0 0, (0 : Fin 3)) := Prod.ext hc he
    rw [hxe]
    exact depth2WitnessCell_mem_boundary
  have hxm0 : ¬ ((faceMate2 x).1 0 = 0 ∧ (faceMate2 x).1 1 = 0 ∧
      (faceMate2 x).2 = 0) := by
    rintro ⟨h0, h1, he⟩
    have hc : (faceMate2 x).1 = depth2Cell 0 0 := by
      rw [← depth2Cell_eta (faceMate2 x).1]
      exact depth2Cell_injective_pair.mpr ⟨h0, h1⟩
    have hmate : faceMate2 x = (depth2Cell 0 0, (0 : Fin 3)) := Prod.ext hc he
    have hxeq : x = faceMate2 (depth2Cell 0 0, (0 : Fin 3)) := by
      calc
        x = faceMate2 (faceMate2 x) := (faceMate2_mate x).symm
        _ = faceMate2 (depth2Cell 0 0, (0 : Fin 3)) := by rw [hmate]
    have hfix : faceMate2 (depth2Cell 0 0, (0 : Fin 3)) =
        (depth2Cell 0 0, (0 : Fin 3)) :=
      (mem_depth2Boundary_iff _).mp depth2WitnessCell_mem_boundary
    have hxe : x = (depth2Cell 0 0, (0 : Fin 3)) := by rw [hxeq, hfix]
    apply hx
    rw [hxe]
    exact depth2WitnessCell_mem_boundary
  rw [actualFaceMoment_depth2WitnessCoeff_zero,
    actualFaceMoment_depth2WitnessCoeff_zero]
  simp [hx0, hxm0]

/-- The explicit depth-two RT1 witness has physical divergence sum `1`. -/
theorem depth2_dyadic_physical_balanceRT1_witness :
    (∑ c : Fin 2 → Fin 4,
      ∫ y in affineMapFin (depth2J c) (depth2V c) ''
          referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (depth2J c) (depth2V c)
            (ne_of_gt (depth2J_det_pos c))
            (realVec (basisLin (depth2WitnessCoeff c))))) ∂volume) = 1 := by
  rw [depth2_dyadic_physical_balanceRT1 depth2WitnessCoeff
    depth2WitnessCoeff_hanti]
  have hleg : legendre2 (0 : Fin 3) =
      legendre2 (fin2ToFin3 (0 : Fin 2)) := by
    simp [fin2ToFin3]
  have hphys : ∀ (c : Fin 2 → Fin 4) (q : VecPoly) (edge : Fin 3),
      physicalFaceMoment (depth2J c) (depth2V c)
        (ne_of_gt (depth2J_det_pos c)) q edge
        (legendre2 (fin2ToFin3 (0 : Fin 2))) = actualFaceMoment edge 0 q := by
    intro c q edge
    exact physicalFaceMomentRT1_eq_actual (depth2J c) (depth2V c)
      (depth2J_det_pos c) q edge 0
  simp only [hleg, hphys, actualFaceMoment_depth2WitnessCoeff_zero]
  rw [Finset.sum_eq_single (depth2Cell 0 0, (0 : Fin 3))]
  · simp
  · intro x _ hne
    have hcond : ¬ (x.1 0 = 0 ∧ x.1 1 = 0 ∧ x.2 = 0) := by
      rintro ⟨h0, h1, he⟩
      apply hne
      have hc : x.1 = depth2Cell 0 0 := by
        rw [← depth2Cell_eta x.1]
        exact depth2Cell_injective_pair.mpr ⟨h0, h1⟩
      exact Prod.ext hc he
    simp [hcond]
  · intro hmem
    exact absurd depth2WitnessCell_mem_boundary hmem

/-! ## Explicit nonzero RT2 witness -/

noncomputable def depth2WitnessCoeffRT2 : (Fin 2 → Fin 4) → Fin 15 → ℚ :=
  fun c => if c 0 = 0 ∧ c 1 = 0 then firstPatchCoeffART2 else 0

lemma actualFaceMomentRT2_depth2WitnessCoeff (c : Fin 2 → Fin 4) (e : Fin 3)
    (i : Fin 3) :
    actualFaceMomentRT2 e i (basisLinRT2 (depth2WitnessCoeffRT2 c)) =
      if c 0 = 0 ∧ c 1 = 0 ∧ faceRowRT2 e i = 0 then 1 else 0 := by
  unfold depth2WitnessCoeffRT2
  by_cases h : c 0 = 0 ∧ c 1 = 0
  · rw [ite_eq_left h]
    simp [h, actualFaceMomentRT2_firstPatchCoeffART2]
  · rw [ite_eq_right h]
    have hzero : basisLinRT2 (0 : Fin 15 → ℚ) = 0 := by simp [basisLinRT2]
    rw [hzero, actualFaceMomentRT2_zero]
    have hfalse : ¬ (c 0 = 0 ∧ c 1 = 0 ∧ faceRowRT2 e i = 0) :=
      fun hc => h ⟨hc.1, hc.2.1⟩
    simp [hfalse]

lemma faceRowRT2_zero_eq (e : Fin 3) : faceRowRT2 e 0 = 0 ↔ e = 0 := by
  fin_cases e <;> simp [faceRowRT2]

lemma actualFaceMomentRT2_depth2WitnessCoeff_zero (c : Fin 2 → Fin 4) (e : Fin 3) :
    actualFaceMomentRT2 e 0 (basisLinRT2 (depth2WitnessCoeffRT2 c)) =
      if c 0 = 0 ∧ c 1 = 0 ∧ e = 0 then 1 else 0 := by
  rw [actualFaceMomentRT2_depth2WitnessCoeff]
  simp [faceRowRT2_zero_eq]

lemma depth2WitnessCoeffRT2_hanti :
    ∀ x : (Fin 2 → Fin 4) × Fin 3, x ∉ depth2Boundary →
      actualFaceMomentRT2 (faceMate2 x).2 0
          (basisLinRT2 (depth2WitnessCoeffRT2 (faceMate2 x).1))
        = - actualFaceMomentRT2 x.2 0
            (basisLinRT2 (depth2WitnessCoeffRT2 x.1)) := by
  intro x hx
  have hx0 : ¬ (x.1 0 = 0 ∧ x.1 1 = 0 ∧ x.2 = 0) := by
    rintro ⟨h0, h1, he⟩
    apply hx
    have hc : x.1 = depth2Cell 0 0 := by
      rw [← depth2Cell_eta x.1]
      exact depth2Cell_injective_pair.mpr ⟨h0, h1⟩
    have hxe : x = (depth2Cell 0 0, (0 : Fin 3)) := Prod.ext hc he
    rw [hxe]
    exact depth2WitnessCell_mem_boundary
  have hxm0 : ¬ ((faceMate2 x).1 0 = 0 ∧ (faceMate2 x).1 1 = 0 ∧
      (faceMate2 x).2 = 0) := by
    rintro ⟨h0, h1, he⟩
    have hc : (faceMate2 x).1 = depth2Cell 0 0 := by
      rw [← depth2Cell_eta (faceMate2 x).1]
      exact depth2Cell_injective_pair.mpr ⟨h0, h1⟩
    have hmate : faceMate2 x = (depth2Cell 0 0, (0 : Fin 3)) := Prod.ext hc he
    have hxeq : x = faceMate2 (depth2Cell 0 0, (0 : Fin 3)) := by
      calc
        x = faceMate2 (faceMate2 x) := (faceMate2_mate x).symm
        _ = faceMate2 (depth2Cell 0 0, (0 : Fin 3)) := by rw [hmate]
    have hfix : faceMate2 (depth2Cell 0 0, (0 : Fin 3)) =
        (depth2Cell 0 0, (0 : Fin 3)) :=
      (mem_depth2Boundary_iff _).mp depth2WitnessCell_mem_boundary
    have hxe : x = (depth2Cell 0 0, (0 : Fin 3)) := by rw [hxeq, hfix]
    apply hx
    rw [hxe]
    exact depth2WitnessCell_mem_boundary
  rw [actualFaceMomentRT2_depth2WitnessCoeff_zero,
    actualFaceMomentRT2_depth2WitnessCoeff_zero]
  simp [hx0, hxm0]

/-- The explicit depth-two RT2 witness has physical divergence sum `1`. -/
theorem depth2_dyadic_physical_balanceRT2_witness :
    (∑ c : Fin 2 → Fin 4,
      ∫ y in affineMapFin (depth2J c) (depth2V c) ''
          referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (depth2J c) (depth2V c)
            (ne_of_gt (depth2J_det_pos c))
            (realVec (basisLinRT2 (depth2WitnessCoeffRT2 c))))) ∂volume) = 1 := by
  rw [depth2_dyadic_physical_balanceRT2 depth2WitnessCoeffRT2
    depth2WitnessCoeffRT2_hanti]
  have hphys : ∀ (c : Fin 2 → Fin 4) (q : VecPoly) (edge : Fin 3),
      physicalFaceMoment (depth2J c) (depth2V c)
        (ne_of_gt (depth2J_det_pos c)) q edge (legendre2 0)
        = actualFaceMomentRT2 edge 0 q := by
    intro c q edge
    exact physicalFaceMomentRT2_eq_actual (depth2J c) (depth2V c)
      (depth2J_det_pos c) q edge 0
  simp only [hphys, actualFaceMomentRT2_depth2WitnessCoeff_zero]
  rw [Finset.sum_eq_single (depth2Cell 0 0, (0 : Fin 3))]
  · simp
  · intro x _ hne
    have hcond : ¬ (x.1 0 = 0 ∧ x.1 1 = 0 ∧ x.2 = 0) := by
      rintro ⟨h0, h1, he⟩
      apply hne
      have hc : x.1 = depth2Cell 0 0 := by
        rw [← depth2Cell_eta x.1]
        exact depth2Cell_injective_pair.mpr ⟨h0, h1⟩
      exact Prod.ext hc he
    simp [hcond]
  · intro hmem
    exact absurd depth2WitnessCell_mem_boundary hmem

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.depth2CellMap_eq_affineMap
#print axioms HOFVM.PFRTTri.depth2J_eq_dyadicJ
#print axioms HOFVM.PFRTTri.depth2V_eq_dyadicV
#print axioms HOFVM.PFRTTri.depth2J_det_pos
#print axioms HOFVM.PFRTTri.depth2_dyadic_physical_balanceRT1
#print axioms HOFVM.PFRTTri.depth2_dyadic_physical_balanceRT2
#print axioms HOFVM.PFRTTri.depth2_dyadic_physical_balanceRT1_witness
#print axioms HOFVM.PFRTTri.depth2_dyadic_physical_balanceRT2_witness
