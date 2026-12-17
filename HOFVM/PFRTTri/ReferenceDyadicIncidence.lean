/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicMesh

/-!
# Dyadic face incidence on the reference triangle

Reference edges are indexed by `Fin 3`: edge `0` is the bottom edge `x 1 = 0`,
edge `1` is the diagonal `x 0 + x 1 = 1`, and edge `2` is the left edge
`x 0 = 0`.  A face is a pair `(a, e)` of a child index `a : Fin 4` and a local
edge index `e : Fin 3`, and its image is `dyadicChildFace a e`.

Conformal face matching is the involution `faceMate`: the three interior
segments pair children `0`, `1`, `2` with the central child `3`, and the six
remaining faces are fixed (boundary faces).
-/

namespace HOFVM.PFRTTri

open scoped BigOperators

noncomputable def referenceEdge (e : Fin 3) : Set (Fin 2 → ℝ) :=
  if e = 0 then {x | x ∈ referenceTriangleSetFin ∧ x 1 = 0}
  else if e = 1 then {x | x ∈ referenceTriangleSetFin ∧ x 0 + x 1 = 1}
  else {x | x ∈ referenceTriangleSetFin ∧ x 0 = 0}

lemma mem_referenceEdge_zero {x : Fin 2 → ℝ} :
    x ∈ referenceEdge 0 ↔ x ∈ referenceTriangleSetFin ∧ x 1 = 0 := by
  simp [referenceEdge]

lemma mem_referenceEdge_one {x : Fin 2 → ℝ} :
    x ∈ referenceEdge 1 ↔ x ∈ referenceTriangleSetFin ∧ x 0 + x 1 = 1 := by
  simp [referenceEdge]

lemma mem_referenceEdge_two {x : Fin 2 → ℝ} :
    x ∈ referenceEdge 2 ↔ x ∈ referenceTriangleSetFin ∧ x 0 = 0 := by
  simp [referenceEdge]

noncomputable def dyadicChildFace (a : Fin 4) (e : Fin 3) : Set (Fin 2 → ℝ) :=
  dyadicChildMap a '' referenceEdge e

noncomputable def faceMate (x : Fin 4 × Fin 3) : Fin 4 × Fin 3 :=
  if x = (0, 1) then (3, 1)
  else if x = (3, 1) then (0, 1)
  else if x = (1, 2) then (3, 2)
  else if x = (3, 2) then (1, 2)
  else if x = (2, 0) then (3, 0)
  else if x = (3, 0) then (2, 0)
  else x

noncomputable def dyadicBoundary : Finset (Fin 4 × Fin 3) :=
  Finset.univ.filter (fun x => faceMate x = x)

noncomputable def referenceTriangleBoundary : Set (Fin 2 → ℝ) :=
  {x | x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1}

lemma faceMate_mate (x : Fin 4 × Fin 3) : faceMate (faceMate x) = x := by
  rcases x with ⟨a, e⟩
  fin_cases a <;> fin_cases e <;> simp [faceMate]

lemma mem_dyadicBoundary_iff (x : Fin 4 × Fin 3) :
    x ∈ dyadicBoundary ↔ faceMate x = x := by
  simp [dyadicBoundary]

lemma dyadicBoundary_eq :
    dyadicBoundary = {((0 : Fin 4), (0 : Fin 3)), (0, 2), (1, 0), (1, 1),
      (2, 1), (2, 2)} := by
  ext x
  rw [mem_dyadicBoundary_iff]
  rcases x with ⟨a, e⟩
  fin_cases a <;> fin_cases e <;>
    simp [faceMate]

lemma dyadicChildFace_0_1_eq_3_1 :
    dyadicChildFace 0 1 = dyadicChildFace 3 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_referenceEdge_one] at hx
    rcases hx with ⟨hxT, hxsum⟩
    rcases hxT with ⟨hx0, hx1, hx2, hx3⟩
    let z : Fin 2 → ℝ := fun j => if j = 0 then 1 - x 0 else 1 - x 1
    refine ⟨z, ?_, ?_⟩
    · rw [mem_referenceEdge_one]
      refine ⟨?_, ?_⟩
      · simp only [referenceTriangleSetFin, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z] <;> linarith
      · simp [z]
        linarith
    · rw [dyadicChildMap_three, dyadicChildMap_zero, triMMap_apply,
        triHalfMap_apply]
      funext j
      fin_cases j <;> simp [z]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_referenceEdge_one] at hx
    rcases hx with ⟨hxT, hxsum⟩
    rcases hxT with ⟨hx0, hx1, hx2, hx3⟩
    let z : Fin 2 → ℝ := fun j => if j = 0 then 1 - x 0 else 1 - x 1
    refine ⟨z, ?_, ?_⟩
    · rw [mem_referenceEdge_one]
      refine ⟨?_, ?_⟩
      · simp only [referenceTriangleSetFin, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z] <;> linarith
      · simp [z]
        linarith
    · rw [dyadicChildMap_three, dyadicChildMap_zero, triMMap_apply,
        triHalfMap_apply]
      funext j
      fin_cases j <;> simp [z]

lemma dyadicChildFace_1_2_eq_3_2 :
    dyadicChildFace 1 2 = dyadicChildFace 3 2 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_referenceEdge_two] at hx
    rcases hx with ⟨hxT, hx0⟩
    rcases hxT with ⟨hx0', hx1', hx2', hx3'⟩
    let z : Fin 2 → ℝ := fun j => if j = 0 then 0 else 1 - x 1
    refine ⟨z, ?_, ?_⟩
    · rw [mem_referenceEdge_two]
      refine ⟨?_, ?_⟩
      · simp only [referenceTriangleSetFin, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z] <;> linarith
      · simp [z]
    · rw [dyadicChildMap_three, dyadicChildMap_one, triMMap_apply,
        triQMap_apply]
      funext j
      fin_cases j <;> simp [z, hx0]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_referenceEdge_two] at hx
    rcases hx with ⟨hxT, hx0⟩
    rcases hxT with ⟨hx0', hx1', hx2', hx3'⟩
    let z : Fin 2 → ℝ := fun j => if j = 0 then 0 else 1 - x 1
    refine ⟨z, ?_, ?_⟩
    · rw [mem_referenceEdge_two]
      refine ⟨?_, ?_⟩
      · simp only [referenceTriangleSetFin, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z] <;> linarith
      · simp [z]
    · rw [dyadicChildMap_three, dyadicChildMap_one, triMMap_apply,
        triQMap_apply]
      funext j
      fin_cases j <;> simp [z, hx0]

lemma dyadicChildFace_2_0_eq_3_0 :
    dyadicChildFace 2 0 = dyadicChildFace 3 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_referenceEdge_zero] at hx
    rcases hx with ⟨hxT, hx1⟩
    rcases hxT with ⟨hx0', hx1', hx2', hx3'⟩
    let z : Fin 2 → ℝ := fun j => if j = 0 then 1 - x 0 else 0
    refine ⟨z, ?_, ?_⟩
    · rw [mem_referenceEdge_zero]
      refine ⟨?_, ?_⟩
      · simp only [referenceTriangleSetFin, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z] <;> linarith
      · simp [z]
    · rw [dyadicChildMap_three, dyadicChildMap_two, triMMap_apply,
        triRMap_apply]
      funext j
      fin_cases j <;> simp [z, hx1]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_referenceEdge_zero] at hx
    rcases hx with ⟨hxT, hx1⟩
    rcases hxT with ⟨hx0', hx1', hx2', hx3'⟩
    let z : Fin 2 → ℝ := fun j => if j = 0 then 1 - x 0 else 0
    refine ⟨z, ?_, ?_⟩
    · rw [mem_referenceEdge_zero]
      refine ⟨?_, ?_⟩
      · simp only [referenceTriangleSetFin, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z] <;> linarith
      · simp [z]
    · rw [dyadicChildMap_three, dyadicChildMap_two, triMMap_apply,
        triRMap_apply]
      funext j
      fin_cases j <;> simp [z, hx1]

lemma dyadicChildFace_subset_referenceBoundary
    {a : Fin 4} {e : Fin 3} (h : faceMate (a, e) = (a, e)) :
    dyadicChildFace a e ⊆ referenceTriangleBoundary := by
  fin_cases a <;> fin_cases e <;> simp [faceMate] at h ⊢
  all_goals
    rintro y ⟨x, hx, rfl⟩
    simp [referenceEdge] at hx
    rcases hx with ⟨hxT, hxline⟩
    rcases hxT with ⟨hx0, hx1, hx2, hx3⟩
    simp [dyadicChildMap_zero, dyadicChildMap_one, dyadicChildMap_two,
      triHalfMap_apply, triQMap_apply, triRMap_apply, referenceTriangleBoundary]
    first
      | (left; linarith)
      | (right; left; linarith)
      | (right; right; linarith)

lemma dyadicChildFace_subset_referenceBoundary_of_mem
    {x : Fin 4 × Fin 3} (hx : x ∈ dyadicBoundary) :
    dyadicChildFace x.1 x.2 ⊆ referenceTriangleBoundary := by
  rw [mem_dyadicBoundary_iff] at hx
  exact dyadicChildFace_subset_referenceBoundary hx

end HOFVM.PFRTTri

-- Standard axioms only.
#print axioms HOFVM.PFRTTri.faceMate_mate
#print axioms HOFVM.PFRTTri.mem_dyadicBoundary_iff
#print axioms HOFVM.PFRTTri.dyadicChildFace_0_1_eq_3_1
#print axioms HOFVM.PFRTTri.dyadicChildFace_1_2_eq_3_2
#print axioms HOFVM.PFRTTri.dyadicChildFace_2_0_eq_3_0
#print axioms HOFVM.PFRTTri.dyadicChildFace_subset_referenceBoundary_of_mem
