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

theorem referenceTriangle_cover_four :
    referenceTriangleSetFin =
      triHalfMap '' referenceTriangleSetFin ∪ triBMap '' referenceTriangleSetFin ∪
        triCMap '' referenceTriangleSetFin ∪ triMMap '' referenceTriangleSetFin := by
  ext y
  constructor
  · intro hy
    simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hy
    have hsumle : y 0 + y 1 ≤ 1 := by linarith [hy.2.2.2]
    have hmem : y ∈ triHalfMap '' referenceTriangleSetFin ∨
        y ∈ triBMap '' referenceTriangleSetFin ∨
        y ∈ triCMap '' referenceTriangleSetFin ∨
        y ∈ triMMap '' referenceTriangleSetFin := by
      by_cases hA : y 0 + y 1 ≤ 1 / 2
      · left
        refine ⟨fun j => 2 * y j, ?_, ?_⟩
        · simp only [referenceTriangleSetFin, Set.mem_setOf_eq]
          refine ⟨by linarith [hy.1], ?_, by linarith [hy.2.2.1], ?_⟩
          · linarith [hA, hy.2.2.1]
          · linarith [hA]
        · rw [triHalfMap_apply]
          funext j
          fin_cases j <;> simp <;> ring
      · right
        by_cases hB : (1 / 2 : ℝ) ≤ y 0
        · left
          refine ⟨fun j => if j = 0 then 2 * y 1 else 2 * (1 - y 0 - y 1), ?_, ?_⟩
          · simp [referenceTriangleSetFin, Set.mem_setOf_eq]
            refine ⟨by linarith [hy.2.2.1], ?_, by linarith [hsumle], ?_⟩
            · linarith [hB, hsumle]
            · linarith [hB]
          · rw [triBMap_apply]
            funext j
            fin_cases j <;> simp <;> ring
        · right
          by_cases hC : (1 / 2 : ℝ) ≤ y 1
          · left
            refine ⟨fun j => if j = 0 then 2 * (1 - y 0 - y 1) else 2 * y 0, ?_, ?_⟩
            · simp [referenceTriangleSetFin, Set.mem_setOf_eq]
              refine ⟨by linarith [hsumle], ?_, by linarith [hy.1], ?_⟩
              · linarith [hA]
              · linarith [hB]
            · rw [triCMap_apply]
              funext j
              fin_cases j <;> simp <;> ring
          · right
            refine ⟨fun j => 1 - 2 * y j, ?_, ?_⟩
            · simp [referenceTriangleSetFin, Set.mem_setOf_eq]
              refine ⟨by linarith [hB], ?_, by linarith [hC], ?_⟩
              · linarith [hy.1]
              · linarith [hA]
            · rw [triMMap_apply]
              funext j
              ring
    simpa [Set.mem_union, or_assoc] using hmem
  · intro hy
    simp only [Set.mem_union, or_assoc] at hy
    rcases hy with hA | hB | hC | hD
    · exact triHalfMap_image_subset hA
    · exact triBMap_image_subset hB
    · exact triCMap_image_subset hC
    · exact triMMap_image_subset hD

lemma volume_triBMap_image_real :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      (triBMap '' referenceTriangleSetFin) = 1 / 8 := by
  unfold triBMap
  have hdet : triBMatrix.det ≠ 0 := by
    norm_num [triBMatrix, Matrix.det_fin_two]
  have h := volume_affineImage_referenceTriangleSetFin_real
    triBMatrix (fun j : Fin 2 => if j = 0 then (1 : ℝ) else 0) hdet
  have hdetval : |triBMatrix.det| = 1 / 4 := by
    norm_num [triBMatrix, Matrix.det_fin_two]
  rw [hdetval] at h
  have hEq : (4 : ℝ)⁻¹ * 2⁻¹ = (8 : ℝ)⁻¹ := by norm_num
  simpa [hEq] using h

lemma volume_triCMap_image_real :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      (triCMap '' referenceTriangleSetFin) = 1 / 8 := by
  unfold triCMap
  have hdet : triCMatrix.det ≠ 0 := by
    norm_num [triCMatrix, Matrix.det_fin_two]
  have h := volume_affineImage_referenceTriangleSetFin_real
    triCMatrix (fun j : Fin 2 => if j = 0 then (0 : ℝ) else 1) hdet
  have hdetval : |triCMatrix.det| = 1 / 4 := by
    norm_num [triCMatrix, Matrix.det_fin_two]
  rw [hdetval] at h
  have hEq : (4 : ℝ)⁻¹ * 2⁻¹ = (8 : ℝ)⁻¹ := by norm_num
  simpa [hEq] using h

lemma volume_triMMap_image_real :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      (triMMap '' referenceTriangleSetFin) = 1 / 8 := by
  unfold triMMap
  have hdet : triMMatrix.det ≠ 0 := by
    norm_num [triMMatrix, Matrix.det_fin_two]
  have h := volume_affineImage_referenceTriangleSetFin_real
    triMMatrix (fun _ : Fin 2 => (1 / 2 : ℝ)) hdet
  have hdetval : |triMMatrix.det| = 1 / 4 := by
    norm_num [triMMatrix, Matrix.det_fin_two]
  rw [hdetval] at h
  have hEq : (4 : ℝ)⁻¹ * 2⁻¹ = (8 : ℝ)⁻¹ := by norm_num
  simpa [hEq] using h

lemma sum_le_half_of_mem_triHalfMap_image
    {y : Fin 2 → ℝ} (hy : y ∈ triHalfMap '' referenceTriangleSetFin) :
    y 0 + y 1 ≤ 1 / 2 := by
  rcases hy with ⟨x, hx, rfl⟩
  rw [triHalfMap_apply]
  simp only
  linarith [hx.2.2.2]

lemma half_le_zero_of_mem_triBMap_image
    {y : Fin 2 → ℝ} (hy : y ∈ triBMap '' referenceTriangleSetFin) :
    (1 / 2 : ℝ) ≤ y 0 := by
  rcases hy with ⟨x, hx, rfl⟩
  simp [triBMap_apply]
  linarith [hx.2.2.2]

lemma half_le_one_of_mem_triCMap_image
    {y : Fin 2 → ℝ} (hy : y ∈ triCMap '' referenceTriangleSetFin) :
    (1 / 2 : ℝ) ≤ y 1 := by
  rcases hy with ⟨x, hx, rfl⟩
  simp [triCMap_apply]
  linarith [hx.2.2.2]

lemma half_le_sum_of_mem_triMMap_image
    {y : Fin 2 → ℝ} (hy : y ∈ triMMap '' referenceTriangleSetFin) :
    (1 / 2 : ℝ) ≤ y 0 + y 1 := by
  rcases hy with ⟨x, hx, rfl⟩
  rw [triMMap_apply]
  simp only
  linarith [hx.2.2.2]

lemma zero_le_half_of_mem_triMMap_image
    {y : Fin 2 → ℝ} (hy : y ∈ triMMap '' referenceTriangleSetFin) :
    y 0 ≤ 1 / 2 := by
  rcases hy with ⟨x, hx, rfl⟩
  rw [triMMap_apply]
  simp only
  linarith [hx.1]

lemma one_le_half_of_mem_triMMap_image
    {y : Fin 2 → ℝ} (hy : y ∈ triMMap '' referenceTriangleSetFin) :
    y 1 ≤ 1 / 2 := by
  rcases hy with ⟨x, hx, rfl⟩
  rw [triMMap_apply]
  simp only
  linarith [hx.2.2.1]

lemma volume_triHalf_inter_triB_eq_zero :
    volume (triHalfMap '' referenceTriangleSetFin ∩ triBMap '' referenceTriangleSetFin) = 0 := by
  have hsub : triHalfMap '' referenceTriangleSetFin ∩ triBMap '' referenceTriangleSetFin
      ⊆ {y : Fin 2 → ℝ | y 1 = 0} := by
    rintro y ⟨hA, hB⟩
    have hsum := sum_le_half_of_mem_triHalfMap_image hA
    have hy0 := half_le_zero_of_mem_triBMap_image hB
    have hyT := triHalfMap_image_subset hA
    simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hyT
    simp only [Set.mem_setOf_eq]
    linarith [hyT.2.2.1]
  apply measure_mono_null hsub
  simpa using volume_line_eq_zero 0 1 0 (by norm_num)

lemma volume_triHalf_inter_triC_eq_zero :
    volume (triHalfMap '' referenceTriangleSetFin ∩ triCMap '' referenceTriangleSetFin) = 0 := by
  have hsub : triHalfMap '' referenceTriangleSetFin ∩ triCMap '' referenceTriangleSetFin
      ⊆ {y : Fin 2 → ℝ | y 0 = 0} := by
    rintro y ⟨hA, hC⟩
    have hsum := sum_le_half_of_mem_triHalfMap_image hA
    have hy1 := half_le_one_of_mem_triCMap_image hC
    have hyT := triHalfMap_image_subset hA
    simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hyT
    simp only [Set.mem_setOf_eq]
    linarith [hyT.2.2.1]
  apply measure_mono_null hsub
  simpa using volume_line_eq_zero 1 0 0 (by norm_num)

lemma volume_triHalf_inter_triM_eq_zero :
    volume (triHalfMap '' referenceTriangleSetFin ∩ triMMap '' referenceTriangleSetFin) = 0 := by
  have hsub : triHalfMap '' referenceTriangleSetFin ∩ triMMap '' referenceTriangleSetFin
      ⊆ {y : Fin 2 → ℝ | y 0 + y 1 = 1 / 2} := by
    rintro y ⟨hA, hM⟩
    have hle := sum_le_half_of_mem_triHalfMap_image hA
    have hge := half_le_sum_of_mem_triMMap_image hM
    simp only [Set.mem_setOf_eq]
    linarith
  apply measure_mono_null hsub
  simpa using volume_line_eq_zero 1 1 (1 / 2) (by norm_num)

lemma volume_triB_inter_triC_eq_zero :
    volume (triBMap '' referenceTriangleSetFin ∩ triCMap '' referenceTriangleSetFin) = 0 := by
  have hsub : triBMap '' referenceTriangleSetFin ∩ triCMap '' referenceTriangleSetFin
      ⊆ {y : Fin 2 → ℝ | y 0 = 1 / 2} := by
    rintro y ⟨hB, hC⟩
    have hy0 := half_le_zero_of_mem_triBMap_image hB
    have hy1 := half_le_one_of_mem_triCMap_image hC
    have hyT := triBMap_image_subset hB
    simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hyT
    simp only [Set.mem_setOf_eq]
    linarith [hyT.2.2.2]
  apply measure_mono_null hsub
  simpa using volume_line_eq_zero 1 0 (1 / 2) (by norm_num)

lemma volume_triB_inter_triM_eq_zero :
    volume (triBMap '' referenceTriangleSetFin ∩ triMMap '' referenceTriangleSetFin) = 0 := by
  have hsub : triBMap '' referenceTriangleSetFin ∩ triMMap '' referenceTriangleSetFin
      ⊆ {y : Fin 2 → ℝ | y 0 = 1 / 2} := by
    rintro y ⟨hB, hM⟩
    have hge := half_le_zero_of_mem_triBMap_image hB
    have hle := zero_le_half_of_mem_triMMap_image hM
    simp only [Set.mem_setOf_eq]
    linarith
  apply measure_mono_null hsub
  simpa using volume_line_eq_zero 1 0 (1 / 2) (by norm_num)

lemma volume_triC_inter_triM_eq_zero :
    volume (triCMap '' referenceTriangleSetFin ∩ triMMap '' referenceTriangleSetFin) = 0 := by
  have hsub : triCMap '' referenceTriangleSetFin ∩ triMMap '' referenceTriangleSetFin
      ⊆ {y : Fin 2 → ℝ | y 1 = 1 / 2} := by
    rintro y ⟨hC, hM⟩
    have hge := half_le_one_of_mem_triCMap_image hC
    have hle := one_le_half_of_mem_triMMap_image hM
    simp only [Set.mem_setOf_eq]
    linarith
  apply measure_mono_null hsub
  simpa using volume_line_eq_zero 0 1 (1 / 2) (by norm_num)

noncomputable def triQMap :=
  affineMapFin ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun j : Fin 2 => if j = 0 then (1 / 2 : ℝ) else 0)

lemma triQMap_apply (x : Fin 2 → ℝ) :
    triQMap x = fun j => if j = 0 then (1 + x 0) / 2 else x 1 / 2 := by
  unfold triQMap
  funext j
  fin_cases j <;>
    simp [affineMapFin, Matrix.toLin'_apply, Matrix.mulVec] <;> ring

noncomputable def triRMap :=
  affineMapFin ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun j : Fin 2 => if j = 0 then (0 : ℝ) else 1 / 2)

lemma triRMap_apply (x : Fin 2 → ℝ) :
    triRMap x = fun j => if j = 0 then x 0 / 2 else (1 + x 1) / 2 := by
  unfold triRMap
  funext j
  fin_cases j <;>
    simp [affineMapFin, Matrix.toLin'_apply, Matrix.mulVec] <;> ring

lemma mem_triBMap_image_of_half_le {y : Fin 2 → ℝ}
    (hyT : y ∈ referenceTriangleSetFin) (h0 : (1 / 2 : ℝ) ≤ y 0) :
    y ∈ triBMap '' referenceTriangleSetFin := by
  have hsumle : y 0 + y 1 ≤ 1 := by linarith [hyT.2.2.2]
  refine ⟨fun j => if j = 0 then 2 * y 1 else 2 * (1 - y 0 - y 1), ?_, ?_⟩
  · simp [referenceTriangleSetFin, Set.mem_setOf_eq]
    refine ⟨by linarith [hyT.2.2.1], ?_, by linarith [hsumle], ?_⟩
    · linarith [h0, hsumle]
    · linarith [h0]
  · rw [triBMap_apply]
    funext j
    fin_cases j <;> simp <;> ring

lemma triQMap_image_subset_region :
    triQMap '' referenceTriangleSetFin ⊆
      {y : Fin 2 → ℝ | y ∈ referenceTriangleSetFin ∧ (1 / 2 : ℝ) ≤ y 0} := by
  rintro y ⟨x, hx, rfl⟩
  have h0 : (triQMap x) 0 = (1 + x 0) / 2 := by rw [triQMap_apply]; simp
  have h1 : (triQMap x) 1 = x 1 / 2 := by rw [triQMap_apply]; simp
  simp only [Set.mem_setOf_eq]
  constructor
  · simp only [referenceTriangleSetFin, Set.mem_setOf_eq]
    rw [h0, h1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  · rw [h0]
    linarith [hx.1]

lemma triQMap_image_eq_triBMap_image :
    triQMap '' referenceTriangleSetFin = triBMap '' referenceTriangleSetFin := by
  ext y
  constructor
  · intro hy
    have h := triQMap_image_subset_region hy
    exact mem_triBMap_image_of_half_le h.1 h.2
  · intro hy
    have hyT := triBMap_image_subset hy
    have h0 := half_le_zero_of_mem_triBMap_image hy
    refine ⟨fun j => if j = 0 then 2 * y 0 - 1 else 2 * y 1, ?_, ?_⟩
    · simp [referenceTriangleSetFin, Set.mem_setOf_eq]
      refine ⟨by linarith [h0], ?_, by linarith [hyT.2.2.1], ?_⟩
      · linarith [hyT.2.1]
      · linarith [hyT.2.2.2]
    · rw [triQMap_apply]
      funext j
      fin_cases j <;> simp <;> ring

lemma mem_triCMap_image_of_half_le {y : Fin 2 → ℝ}
    (hyT : y ∈ referenceTriangleSetFin) (h1 : (1 / 2 : ℝ) ≤ y 1) :
    y ∈ triCMap '' referenceTriangleSetFin := by
  have hsumle : y 0 + y 1 ≤ 1 := by linarith [hyT.2.2.2]
  refine ⟨fun j => if j = 0 then 2 * (1 - y 0 - y 1) else 2 * y 0, ?_, ?_⟩
  · simp [referenceTriangleSetFin, Set.mem_setOf_eq]
    refine ⟨by linarith [hsumle], ?_, by linarith [hyT.1], ?_⟩
    · linarith [h1, hyT.1]
    · linarith [h1]
  · rw [triCMap_apply]
    funext j
    fin_cases j <;> simp <;> ring

lemma triRMap_image_subset_region :
    triRMap '' referenceTriangleSetFin ⊆
      {y : Fin 2 → ℝ | y ∈ referenceTriangleSetFin ∧ (1 / 2 : ℝ) ≤ y 1} := by
  rintro y ⟨x, hx, rfl⟩
  have h0 : (triRMap x) 0 = x 0 / 2 := by rw [triRMap_apply]; simp
  have h1 : (triRMap x) 1 = (1 + x 1) / 2 := by rw [triRMap_apply]; simp
  simp only [Set.mem_setOf_eq]
  constructor
  · simp only [referenceTriangleSetFin, Set.mem_setOf_eq]
    rw [h0, h1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  · rw [h1]
    linarith [hx.2.2.1]

lemma triRMap_image_eq_triCMap_image :
    triRMap '' referenceTriangleSetFin = triCMap '' referenceTriangleSetFin := by
  ext y
  constructor
  · intro hy
    have h := triRMap_image_subset_region hy
    exact mem_triCMap_image_of_half_le h.1 h.2
  · intro hy
    have hyT := triCMap_image_subset hy
    have h1 := half_le_one_of_mem_triCMap_image hy
    have hsumle : y 0 + y 1 ≤ 1 := by linarith [hyT.2.2.2]
    refine ⟨fun j => if j = 0 then 2 * y 0 else 2 * y 1 - 1, ?_, ?_⟩
    · simp [referenceTriangleSetFin, Set.mem_setOf_eq]
      refine ⟨by linarith [hyT.1], ?_, by linarith [h1], ?_⟩
      · linarith [h1, hsumle]
      · linarith [hsumle]
    · rw [triRMap_apply]
      funext j
      fin_cases j <;> simp <;> ring

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.triRMap_image_eq_triCMap_image
#print axioms HOFVM.PFRTTri.triQMap_image_eq_triBMap_image
#print axioms HOFVM.PFRTTri.volume_triHalf_inter_triB_eq_zero
#print axioms HOFVM.PFRTTri.volume_triHalf_inter_triC_eq_zero
#print axioms HOFVM.PFRTTri.volume_triHalf_inter_triM_eq_zero
#print axioms HOFVM.PFRTTri.volume_triB_inter_triC_eq_zero
#print axioms HOFVM.PFRTTri.volume_triB_inter_triM_eq_zero
#print axioms HOFVM.PFRTTri.volume_triC_inter_triM_eq_zero
#print axioms HOFVM.PFRTTri.referenceTriangle_cover_four
#print axioms HOFVM.PFRTTri.volume_triBMap_image_real
#print axioms HOFVM.PFRTTri.volume_triCMap_image_real
#print axioms HOFVM.PFRTTri.volume_triMMap_image_real
#print axioms HOFVM.PFRTTri.triBMap_image_subset
#print axioms HOFVM.PFRTTri.triCMap_image_subset
#print axioms HOFVM.PFRTTri.triMMap_image_subset
#print axioms HOFVM.PFRTTri.triHalfMap_image_subset
#print axioms HOFVM.PFRTTri.volume_triHalfMap_image_real
