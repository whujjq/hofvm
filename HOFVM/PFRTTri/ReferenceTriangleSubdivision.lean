/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceLineMeasure

/-!
# First dyadic sub-triangle of the reference triangle

The map `x ↦ x / 2` maps the reference triangle onto the corner sub-triangle
of area `1/8`.  This is the first geometric ingredient for recursive dyadic
refinement.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

noncomputable def triHalfMap :=
  affineMapFin ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0

lemma triHalfMap_apply (x : Fin 2 → ℝ) :
    triHalfMap x = fun j => x j / 2 := by
  unfold triHalfMap
  funext j
  fin_cases j <;> simp [affineMapFin, Matrix.toLin'_apply, Matrix.mulVec] <;> ring

lemma triHalfMap_image_subset :
    triHalfMap '' referenceTriangleSetFin ⊆ referenceTriangleSetFin := by
  rintro y ⟨x, hx, rfl⟩
  rw [triHalfMap_apply]
  simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hx ⊢
  refine ⟨by linarith [hx.1], ?_, ?_, ?_⟩
  · linarith [hx.2.1]
  · linarith [hx.2.2.1]
  · linarith [hx.2.2.2]

lemma volume_triHalfMap_image_real :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      (triHalfMap '' referenceTriangleSetFin) = 1 / 8 := by
  unfold triHalfMap
  have hdet : (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).det ≠ 0 := by
    norm_num [Matrix.det_fin_two]
  have h := volume_affineImage_referenceTriangleSetFin_real
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 hdet
  have hEq : (2 ^ 2)⁻¹ * 2⁻¹ = (8 : ℝ)⁻¹ := by norm_num
  simpa [Matrix.det_fin_two, hEq] using h

noncomputable def triBMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j => if i = 0 then if j = 0 then (-1 / 2 : ℝ) else -1 / 2
    else if j = 0 then (1 / 2 : ℝ) else 0)

noncomputable def triBMap :=
  affineMapFin triBMatrix (fun j : Fin 2 => if j = 0 then (1 : ℝ) else 0)

lemma triBMap_apply (x : Fin 2 → ℝ) :
    triBMap x = fun j => if j = 0 then 1 - (x 0 + x 1) / 2 else x 0 / 2 := by
  unfold triBMap
  funext j
  fin_cases j <;>
    simp [triBMatrix, affineMapFin, Matrix.toLin'_apply, Matrix.mulVec] <;> ring

noncomputable def triCMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j => if i = 0 then if j = 0 then (0 : ℝ) else 1 / 2
    else if j = 0 then (-1 / 2 : ℝ) else -1 / 2)

noncomputable def triCMap :=
  affineMapFin triCMatrix (fun j : Fin 2 => if j = 0 then (0 : ℝ) else 1)

lemma triCMap_apply (x : Fin 2 → ℝ) :
    triCMap x = fun j => if j = 0 then x 1 / 2 else 1 - (x 0 + x 1) / 2 := by
  unfold triCMap
  funext j
  fin_cases j <;>
    simp [triCMatrix, affineMapFin, Matrix.toLin'_apply, Matrix.mulVec] <;> ring

noncomputable def triMMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (-1)

noncomputable def triMMap :=
  affineMapFin triMMatrix (fun _ : Fin 2 => (1 / 2 : ℝ))

lemma triMMap_apply (x : Fin 2 → ℝ) :
    triMMap x = fun j => (1 - x j) / 2 := by
  unfold triMMap
  funext j
  fin_cases j <;>
    simp [triMMatrix, affineMapFin, Matrix.toLin'_apply, Matrix.mulVec] <;> ring

lemma triBMap_image_subset :
    triBMap '' referenceTriangleSetFin ⊆ referenceTriangleSetFin := by
  rintro y ⟨x, hx, rfl⟩
  have h0 : (triBMap x) 0 = 1 - (x 0 + x 1) / 2 := by
    rw [triBMap_apply]
    simp
  have h1 : (triBMap x) 1 = x 0 / 2 := by
    rw [triBMap_apply]
    simp
  simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hx ⊢
  rw [h0, h1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

lemma triCMap_image_subset :
    triCMap '' referenceTriangleSetFin ⊆ referenceTriangleSetFin := by
  rintro y ⟨x, hx, rfl⟩
  have h0 : (triCMap x) 0 = x 1 / 2 := by
    rw [triCMap_apply]
    simp
  have h1 : (triCMap x) 1 = 1 - (x 0 + x 1) / 2 := by
    rw [triCMap_apply]
    simp
  simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hx ⊢
  rw [h0, h1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

lemma triMMap_image_subset :
    triMMap '' referenceTriangleSetFin ⊆ referenceTriangleSetFin := by
  rintro y ⟨x, hx, rfl⟩
  have h0 : (triMMap x) 0 = (1 - x 0) / 2 := by
    rw [triMMap_apply]
  have h1 : (triMMap x) 1 = (1 - x 1) / 2 := by
    rw [triMMap_apply]
  simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hx ⊢
  rw [h0, h1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.triBMap_image_subset
#print axioms HOFVM.PFRTTri.triCMap_image_subset
#print axioms HOFVM.PFRTTri.triMMap_image_subset
#print axioms HOFVM.PFRTTri.triHalfMap_image_subset
#print axioms HOFVM.PFRTTri.volume_triHalfMap_image_real
