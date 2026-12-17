/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceTriangleSubdivision

/-!
# Recursive dyadic cell maps

A depth `n` cell is a word `Fin n → Fin 4`; each word composes the four
homothetic reference sub-triangle maps.  Each cell map is represented as a
single `affineMapFin`.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

noncomputable def dyadicChildJ : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | 1 => (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | 2 => (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | 3 => triMMatrix

noncomputable def dyadicChildV : Fin 4 → Fin 2 → ℝ
  | 0 => 0
  | 1 => fun j : Fin 2 => if j = 0 then (1 / 2 : ℝ) else 0
  | 2 => fun j : Fin 2 => if j = 0 then (0 : ℝ) else 1 / 2
  | 3 => fun _ : Fin 2 => (1 / 2 : ℝ)

noncomputable def dyadicChildMap (i : Fin 4) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  affineMapFin (dyadicChildJ i) (dyadicChildV i)

lemma dyadicChildMap_zero : dyadicChildMap 0 = triHalfMap := rfl
lemma dyadicChildMap_one : dyadicChildMap 1 = triQMap := rfl
lemma dyadicChildMap_two : dyadicChildMap 2 = triRMap := rfl
lemma dyadicChildMap_three : dyadicChildMap 3 = triMMap := rfl

lemma affineMapFin_comp (J1 J2 : Matrix (Fin 2) (Fin 2) ℝ)
    (v1 v2 x : Fin 2 → ℝ) :
    affineMapFin J1 v1 (affineMapFin J2 v2 x)
      = affineMapFin (J1 * J2) (v1 + J1.mulVec v2) x := by
  simp [affineMapFin, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

noncomputable def dyadicJ : (n : ℕ) → (Fin n → Fin 4) → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | n + 1, c => dyadicJ n (Fin.tail c) * dyadicChildJ (c 0)

noncomputable def dyadicV : (n : ℕ) → (Fin n → Fin 4) → Fin 2 → ℝ
  | 0, _ => 0
  | n + 1, c => dyadicV n (Fin.tail c)
      + (dyadicJ n (Fin.tail c)).mulVec (dyadicChildV (c 0))

noncomputable def dyadicMap (n : ℕ) (c : Fin n → Fin 4) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  affineMapFin (dyadicJ n c) (dyadicV n c)

lemma dyadicMap_succ (n : ℕ) (c : Fin (n + 1) → Fin 4) :
    dyadicMap (n + 1) c
      = fun x => dyadicMap n (Fin.tail c) (dyadicChildMap (c 0) x) := by
  funext x
  unfold dyadicMap dyadicChildMap
  rw [affineMapFin_comp]
  rfl

noncomputable def dyadicChildSet (i : Fin 4) : Set (Fin 2 → ℝ) :=
  dyadicChildMap i '' referenceTriangleSetFin

lemma dyadicChildSet_union :
    (⋃ i : Fin 4, dyadicChildSet i) = referenceTriangleSetFin := by
  rw [referenceTriangle_cover_four]
  ext y
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;>
      simp [dyadicChildSet, dyadicChildMap_zero, dyadicChildMap_one,
        dyadicChildMap_two, dyadicChildMap_three,
        triQMap_image_eq_triBMap_image, triRMap_image_eq_triCMap_image] at hi ⊢
    · exact Or.inl (Or.inl (Or.inl hi))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · intro hy
    rcases hy with ((hA | hB) | hC) | hM
    · exact ⟨0, by simpa [dyadicChildSet, dyadicChildMap_zero] using hA⟩
    · exact ⟨1, by
        simpa [dyadicChildSet, dyadicChildMap_one,
          triQMap_image_eq_triBMap_image] using hB⟩
    · exact ⟨2, by
        simpa [dyadicChildSet, dyadicChildMap_two,
          triRMap_image_eq_triCMap_image] using hC⟩
    · exact ⟨3, by simpa [dyadicChildSet, dyadicChildMap_three] using hM⟩

lemma dyadicChildSet_pairwise_null {i j : Fin 4} (hij : i ≠ j) :
    volume (dyadicChildSet i ∩ dyadicChildSet j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [dyadicChildSet, dyadicChildMap_zero, dyadicChildMap_one,
      dyadicChildMap_two, dyadicChildMap_three,
      triQMap_image_eq_triBMap_image, triRMap_image_eq_triCMap_image]
  all_goals
    first
    | exact volume_triHalf_inter_triB_eq_zero
    | exact volume_triHalf_inter_triC_eq_zero
    | exact volume_triHalf_inter_triM_eq_zero
    | exact volume_triB_inter_triC_eq_zero
    | exact volume_triB_inter_triM_eq_zero
    | exact volume_triC_inter_triM_eq_zero
    | simpa [Set.inter_comm] using volume_triHalf_inter_triB_eq_zero
    | simpa [Set.inter_comm] using volume_triHalf_inter_triC_eq_zero
    | simpa [Set.inter_comm] using volume_triHalf_inter_triM_eq_zero
    | simpa [Set.inter_comm] using volume_triB_inter_triC_eq_zero
    | simpa [Set.inter_comm] using volume_triB_inter_triM_eq_zero
    | simpa [Set.inter_comm] using volume_triC_inter_triM_eq_zero

lemma dyadicChildSet_subset (i : Fin 4) : dyadicChildSet i ⊆ referenceTriangleSetFin := by
  intro y hy
  have hU : y ∈ ⋃ j : Fin 4, dyadicChildSet j := Set.mem_iUnion.mpr ⟨i, hy⟩
  simpa [dyadicChildSet_union] using hU

lemma dyadicMap_zero_apply (c : Fin 0 → Fin 4) (x : Fin 2 → ℝ) :
    dyadicMap 0 c x = x := by
  unfold dyadicMap
  simp [dyadicJ, dyadicV, affineMapFin]

lemma dyadicCellSet_subset : ∀ (n : ℕ) (c : Fin n → Fin 4),
    dyadicMap n c '' referenceTriangleSetFin ⊆ referenceTriangleSetFin
  | 0, c => by
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa [dyadicMap_zero_apply c x] using hx
  | n + 1, c => by
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [dyadicMap_succ]
      have hchild : dyadicChildMap (c 0) x ∈ referenceTriangleSetFin :=
        dyadicChildSet_subset (c 0) ⟨x, hx, rfl⟩
      exact dyadicCellSet_subset n (Fin.tail c) ⟨_, hchild, rfl⟩

lemma dyadicCellSet_cover : ∀ (n : ℕ),
    (⋃ c : Fin n → Fin 4, dyadicMap n c '' referenceTriangleSetFin)
      = referenceTriangleSetFin
  | 0 => by
      ext y
      constructor
      · intro hy
        rcases Set.mem_iUnion.mp hy with ⟨c, hc⟩
        exact dyadicCellSet_subset 0 c hc
      · intro hy
        refine Set.mem_iUnion.mpr ⟨fun i : Fin 0 => i.elim0, ?_⟩
        exact ⟨y, hy, dyadicMap_zero_apply (fun i : Fin 0 => i.elim0) y⟩
  | n + 1 => by
      ext y
      constructor
      · intro hy
        rcases Set.mem_iUnion.mp hy with ⟨c, hc⟩
        exact dyadicCellSet_subset (n + 1) c hc
      · intro hy
        have hyU : y ∈ ⋃ t : Fin n → Fin 4,
            dyadicMap n t '' referenceTriangleSetFin := by
          rw [dyadicCellSet_cover n]
          exact hy
        rcases Set.mem_iUnion.mp hyU with ⟨t, ht⟩
        rcases ht with ⟨z, hz, hzmap⟩
        have hzU : z ∈ ⋃ a : Fin 4, dyadicChildSet a := by
          rw [dyadicChildSet_union]
          exact hz
        rcases Set.mem_iUnion.mp hzU with ⟨a, ha⟩
        rcases ha with ⟨x, hx, hxmap⟩
        refine Set.mem_iUnion.mpr ⟨Fin.cons a t, ?_⟩
        refine ⟨x, hx, ?_⟩
        rw [dyadicMap_succ]
        simp [hxmap, hzmap]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dyadicCellSet_cover
#print axioms HOFVM.PFRTTri.dyadicChildSet_union
#print axioms HOFVM.PFRTTri.dyadicChildSet_pairwise_null
#print axioms HOFVM.PFRTTri.dyadicMap_succ
