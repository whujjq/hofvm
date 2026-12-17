/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceLineMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two-triangle mesh of the unit square

The unit square is covered by two affine images of the reference triangle; their
intersection is contained in the diagonal line `x₀ + x₁ = 1`, hence has measure
zero.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

noncomputable def unitSquare : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

noncomputable def Jdown : Matrix (Fin 2) (Fin 2) ℝ := -1

noncomputable def upImage : Set (Fin 2 → ℝ) :=
  affineMapFin (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 '' referenceTriangleSetFin

noncomputable def downImage : Set (Fin 2 → ℝ) :=
  affineMapFin Jdown (fun _ : Fin 2 => (1 : ℝ)) '' referenceTriangleSetFin

lemma affineMapFin_one_zero (x : Fin 2 → ℝ) :
    affineMapFin (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x = x := by
  simp [affineMapFin]

lemma affineMapFin_down_apply (x : Fin 2 → ℝ) :
    affineMapFin Jdown (fun _ : Fin 2 => (1 : ℝ)) x = fun j => 1 - x j := by
  funext j
  fin_cases j <;> simp [affineMapFin, Jdown, Matrix.toLin'_apply, Matrix.mulVec] <;> ring

lemma upImage_subset_square : upImage ⊆ unitSquare := by
  rintro y ⟨x, hx, rfl⟩
  rw [affineMapFin_one_zero]
  simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hx
  simp only [unitSquare, Set.mem_setOf_eq]
  exact ⟨hx.1, hx.2.1, hx.2.2.1, by linarith [hx.2.2.2, hx.1]⟩

lemma referenceTriangleSetFin_subset_unitSquare :
    referenceTriangleSetFin ⊆ unitSquare := by
  intro y hy
  simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hy
  simp only [unitSquare, Set.mem_setOf_eq]
  exact ⟨hy.1, hy.2.1, hy.2.2.1, by linarith [hy.2.2.2, hy.1]⟩

lemma upImage_eq_referenceTriangleSetFin :
    upImage = referenceTriangleSetFin := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [affineMapFin_one_zero] using hx
  · intro hy
    exact ⟨y, hy, affineMapFin_one_zero y⟩


lemma downImage_subset_square : downImage ⊆ unitSquare := by
  rintro y ⟨x, hx, rfl⟩
  rw [affineMapFin_down_apply]
  simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hx
  simp only [unitSquare, Set.mem_setOf_eq]
  exact ⟨by linarith [hx.2.1], by linarith [hx.1],
    by linarith [hx.2.2.2, hx.1], by linarith [hx.2.2.1]⟩

lemma downImage_eq :
    downImage = {y : Fin 2 → ℝ | y ∈ unitSquare ∧ 1 ≤ y 0 + y 1} := by
  ext y
  constructor
  · intro hy
    have hsq : y ∈ unitSquare := downImage_subset_square hy
    rcases hy with ⟨x, hx, rfl⟩
    simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hx
    rw [affineMapFin_down_apply] at hsq ⊢
    refine ⟨hsq, ?_⟩
    simp only
    linarith [hx.2.2.2]
  · rintro ⟨hy, hsum⟩
    simp only [unitSquare, Set.mem_setOf_eq] at hy
    refine ⟨fun j => 1 - y j, ?_, ?_⟩
    · simp only [referenceTriangleSetFin, Set.mem_setOf_eq]
      exact ⟨by linarith [hy.2.1], by linarith [hy.1],
        by linarith [hy.2.2.2], by linarith [hsum]⟩
    · rw [affineMapFin_down_apply]
      funext j
      ring

lemma unitSquare_subset_union : unitSquare ⊆ upImage ∪ downImage := by
  intro y hy
  simp only [unitSquare, Set.mem_setOf_eq] at hy
  by_cases hsum : y 0 + y 1 ≤ 1
  · left
    refine ⟨y, ?_, affineMapFin_one_zero y⟩
    simp only [referenceTriangleSetFin, Set.mem_setOf_eq]
    exact ⟨hy.1, hy.2.1, hy.2.2.1, by linarith [hsum]⟩
  · right
    push_neg at hsum
    refine ⟨fun j => 1 - y j, ?_, ?_⟩
    · simp only [referenceTriangleSetFin, Set.mem_setOf_eq]
      exact ⟨by linarith [hy.2.1], by linarith [hy.1],
        by linarith [hy.2.2.2], by linarith [hsum]⟩
    · rw [affineMapFin_down_apply]
      funext j
      ring

theorem unitSquare_eq_union : unitSquare = upImage ∪ downImage := by
  ext y
  constructor
  · intro hy
    exact unitSquare_subset_union hy
  · intro hy
    rcases hy with hy | hy
    · exact upImage_subset_square hy
    · exact downImage_subset_square hy

lemma upImage_inter_downImage_subset_diagonal :
    upImage ∩ downImage ⊆ {y : Fin 2 → ℝ | y 0 + y 1 = 1} := by
  rintro y ⟨⟨x, hx, rfl⟩, ⟨z, hz, hzmap⟩⟩
  simp only [referenceTriangleSetFin, Set.mem_setOf_eq] at hx hz
  rw [affineMapFin_one_zero] at hzmap
  have hF := affineMapFin_down_apply z
  have hsum_le : x 0 + x 1 ≤ 1 := by linarith [hx.2.2.2]
  have hsum_ge : 1 ≤ x 0 + x 1 := by
    rw [← hzmap]
    simp only [hF]
    linarith [hz.2.2.2]
  simp only [Set.mem_setOf_eq]
  rw [affineMapFin_one_zero]
  exact le_antisymm hsum_le hsum_ge


lemma unitSquare_eq_Icc :
    unitSquare = Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ)) := by
  ext x
  simp only [unitSquare, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def]
  constructor
  · intro h
    constructor
    · intro i
      fin_cases i <;> simp [h]
    · intro i
      fin_cases i <;> simp [h]
  · intro h
    exact ⟨h.1 0, h.2 0, h.1 1, h.2 1⟩

lemma isCompact_unitSquare : IsCompact unitSquare := by
  rw [unitSquare_eq_Icc]
  exact isCompact_Icc

lemma measurableSet_unitSquare : MeasurableSet unitSquare :=
  isCompact_unitSquare.measurableSet

lemma volume_unitSquare_real :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ)) unitSquare = 1 := by
  rw [Measure.real, unitSquare_eq_Icc, Real.volume_Icc_pi]
  simp


lemma upImage_inter_downImage_eq_diagonal :
    upImage ∩ downImage = {y : Fin 2 → ℝ | y ∈ unitSquare ∧ y 0 + y 1 = 1} := by
  ext y
  constructor
  · intro hy
    exact ⟨upImage_subset_square hy.1, upImage_inter_downImage_subset_diagonal hy⟩
  · rintro ⟨hy, hdiag⟩
    constructor
    · rw [upImage_eq_referenceTriangleSetFin]
      simp only [referenceTriangleSetFin, Set.mem_setOf_eq]
      simp only [unitSquare, Set.mem_setOf_eq] at hy
      exact ⟨hy.1, hy.2.1, hy.2.2.1, by linarith [hdiag]⟩
    · rw [downImage_eq]
      exact ⟨hy, by linarith [hdiag]⟩

lemma volume_upImage_inter_downImage_eq_zero :
    volume (upImage ∩ downImage) = 0 := by
  apply measure_mono_null upImage_inter_downImage_subset_diagonal
  simpa using volume_line_eq_zero 1 1 1 (by norm_num)

lemma volume_upImage_real :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ)) upImage = 1 / 2 := by
  simpa [upImage] using
    volume_affineImage_referenceTriangleSetFin_real
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (by norm_num)

lemma volume_downImage_real :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ)) downImage = 1 / 2 := by
  have hdet : Jdown.det ≠ 0 := by
    norm_num [Jdown, Matrix.det_fin_two]
  have h := volume_affineImage_referenceTriangleSetFin_real Jdown
    (fun _ : Fin 2 => (1 : ℝ)) hdet
  simpa [downImage, Jdown, Matrix.det_fin_two] using h

lemma setIntegral_unitSquare_eq_sum
    (f : (Fin 2 → ℝ) → ℝ)
    (hf_up : IntegrableOn f upImage volume)
    (hf_down : IntegrableOn f downImage volume) :
    (∫ y in unitSquare, f y ∂volume)
      = (∫ y in upImage, f y ∂volume) + (∫ y in downImage, f y ∂volume) := by
  rw [unitSquare_eq_union]
  have hae : AEDisjoint volume upImage downImage := by
    change volume (upImage ∩ downImage) = 0
    exact volume_upImage_inter_downImage_eq_zero
  have hmeas : NullMeasurableSet downImage volume :=
    (measurableSet_affineImage_referenceTriangleSetFin Jdown
      (fun _ : Fin 2 => (1 : ℝ))).nullMeasurableSet
  rw [setIntegral_union₀ hae hmeas hf_up hf_down]


noncomputable def upDownPiecewise
    (fup fdown : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) : ℝ := by
  classical
  exact if y ∈ upImage then fup y else fdown y

lemma setIntegral_unitSquare_piecewise_eq_sum
    (fup fdown : (Fin 2 → ℝ) → ℝ)
    (hup : IntegrableOn fup upImage volume)
    (hdown : IntegrableOn fdown downImage volume) :
    (∫ y in unitSquare, upDownPiecewise fup fdown y ∂volume)
      = (∫ y in upImage, fup y ∂volume)
        + (∫ y in downImage, fdown y ∂volume) := by
  classical
  let g : (Fin 2 → ℝ) → ℝ := upDownPiecewise fup fdown
  have hmeas_up : MeasurableSet upImage :=
    measurableSet_affineImage_referenceTriangleSetFin
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
  have hmeas_down : MeasurableSet downImage :=
    measurableSet_affineImage_referenceTriangleSetFin Jdown
      (fun _ : Fin 2 => (1 : ℝ))
  have hg_up : IntegrableOn g upImage volume := by
    refine hup.congr ?_
    refine ae_restrict_of_forall_mem hmeas_up ?_
    intro y hy
    simp [g, upDownPiecewise, hy]
  have hnot : ∀ᵐ y ∂(volume.restrict downImage), y ∉ upImage := by
    rw [ae_iff]
    have hset : {y : Fin 2 → ℝ | ¬ y ∉ upImage} = upImage := by
      ext y
      simp
    rw [hset, Measure.restrict_apply hmeas_up]
    simpa [Set.inter_comm] using volume_upImage_inter_downImage_eq_zero
  have hg_down : IntegrableOn g downImage volume := by
    refine hdown.congr ?_
    filter_upwards [hnot] with y hy
    simp [g, upDownPiecewise, hy]
  have hInt_up : (∫ y in upImage, g y ∂volume)
      = ∫ y in upImage, fup y ∂volume := by
    apply setIntegral_congr_fun hmeas_up
    intro y hy
    simp [g, upDownPiecewise, hy]
  have hInt_down : (∫ y in downImage, g y ∂volume)
      = ∫ y in downImage, fdown y ∂volume := by
    apply integral_congr_ae
    filter_upwards [hnot] with y hy
    simp [g, upDownPiecewise, hy]
  calc
    (∫ y in unitSquare, upDownPiecewise fup fdown y ∂volume)
        = ∫ y in unitSquare, g y ∂volume := rfl
    _ = (∫ y in upImage, g y ∂volume) + (∫ y in downImage, g y ∂volume) :=
          setIntegral_unitSquare_eq_sum g hg_up hg_down
    _ = (∫ y in upImage, fup y ∂volume)
        + (∫ y in downImage, fdown y ∂volume) := by rw [hInt_up, hInt_down]

lemma volume_unitSquare_edges_eq_zero :
    volume {y : Fin 2 → ℝ |
      y ∈ unitSquare ∧ (y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1)} = 0 := by
  have h0 : volume {y : Fin 2 → ℝ | y 0 = 0} = 0 := by
    simpa using volume_line_eq_zero 1 0 0 (by norm_num)
  have h1 : volume {y : Fin 2 → ℝ | y 0 = 1} = 0 := by
    simpa using volume_line_eq_zero 1 0 1 (by norm_num)
  have h2 : volume {y : Fin 2 → ℝ | y 1 = 0} = 0 := by
    simpa using volume_line_eq_zero 0 1 0 (by norm_num)
  have h3 : volume {y : Fin 2 → ℝ | y 1 = 1} = 0 := by
    simpa using volume_line_eq_zero 0 1 1 (by norm_num)
  have hsubset :
      {y : Fin 2 → ℝ |
        y ∈ unitSquare ∧ (y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1)} ⊆
        {y : Fin 2 → ℝ | y 0 = 0} ∪ {y : Fin 2 → ℝ | y 0 = 1} ∪
          {y : Fin 2 → ℝ | y 1 = 0} ∪ {y : Fin 2 → ℝ | y 1 = 1} := by
    rintro y ⟨hy, h⟩
    simp only [Set.mem_union, Set.mem_setOf_eq] at h ⊢
    tauto
  exact measure_mono_null hsubset
    (measure_union_null (measure_union_null (measure_union_null h0 h1) h2) h3)

lemma volume_unitSquare_diagonal_eq_zero :
    volume {y : Fin 2 → ℝ | y ∈ unitSquare ∧ y 0 + y 1 = 1} = 0 := by
  apply measure_mono_null _ (by simpa using volume_line_eq_zero 1 1 1 (by norm_num))
  intro y hy
  exact hy.2

lemma volume_unitSquare_sdiff_diagonal_real :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      (unitSquare \ {y : Fin 2 → ℝ | y 0 + y 1 = 1}) = 1 := by
  have hinter : unitSquare ∩ {y : Fin 2 → ℝ | y 0 + y 1 = 1} =
      {y : Fin 2 → ℝ | y ∈ unitSquare ∧ y 0 + y 1 = 1} := by
    ext y
    simp [Set.mem_inter_iff, and_comm]
  have h := measure_sdiff_null' (μ := volume) (s₁ := unitSquare)
    (s₂ := {y : Fin 2 → ℝ | y 0 + y 1 = 1})
    (by rw [hinter]; exact volume_unitSquare_diagonal_eq_zero)
  rw [Measure.real, h]
  exact volume_unitSquare_real

lemma volume_unitSquare_sdiff_edges_real :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      (unitSquare \ {y : Fin 2 → ℝ |
        y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1}) = 1 := by
  have hinter : unitSquare ∩ {y : Fin 2 → ℝ |
      y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1} =
      {y : Fin 2 → ℝ |
        y ∈ unitSquare ∧ (y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1)} := by
    ext y
    simp [Set.mem_inter_iff, and_comm]
  have h := measure_sdiff_null' (μ := volume) (s₁ := unitSquare)
    (s₂ := {y : Fin 2 → ℝ | y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1})
    (by rw [hinter]; exact volume_unitSquare_edges_eq_zero)
  rw [Measure.real, h]
  exact volume_unitSquare_real

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.downImage_eq
#print axioms HOFVM.PFRTTri.unitSquare_eq_union
#print axioms HOFVM.PFRTTri.volume_unitSquare_real
#print axioms HOFVM.PFRTTri.upImage_inter_downImage_eq_diagonal
#print axioms HOFVM.PFRTTri.volume_unitSquare_diagonal_eq_zero
#print axioms HOFVM.PFRTTri.volume_unitSquare_sdiff_diagonal_real
#print axioms HOFVM.PFRTTri.volume_unitSquare_sdiff_edges_real
#print axioms HOFVM.PFRTTri.volume_unitSquare_edges_eq_zero
#print axioms HOFVM.PFRTTri.volume_upImage_inter_downImage_eq_zero
#print axioms HOFVM.PFRTTri.volume_upImage_real
#print axioms HOFVM.PFRTTri.volume_downImage_real
#print axioms HOFVM.PFRTTri.setIntegral_unitSquare_eq_sum
#print axioms HOFVM.PFRTTri.setIntegral_unitSquare_piecewise_eq_sum
