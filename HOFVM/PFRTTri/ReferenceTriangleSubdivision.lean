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

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.triHalfMap_image_subset
#print axioms HOFVM.PFRTTri.volume_triHalfMap_image_real
