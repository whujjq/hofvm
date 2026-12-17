/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineChange
import HOFVM.PFRTTri.ReferenceAffinePullback
import HOFVM.PFRTTri.ReferenceTriangleVolume
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Zero measure of affine lines in the plane

A nondegenerate affine line in `Fin 2 → ℝ` has two-dimensional Lebesgue measure zero.
This is a basic geometric tool for later mesh boundary/overlap arguments.
-/

namespace HOFVM.PFRTTri

open MeasureTheory

lemma volume_line_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {x : Fin 2 → ℝ | a * x 0 + b * x 1 = c} = 0 := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => a * x 0 + b * x 1
      map_add' := by intro x y; simp [mul_add, add_assoc, add_left_comm, add_comm]
      map_smul' := by intro r x; simp [Pi.smul_apply, smul_eq_mul]; ring }
  let S : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker L
  have hS : S ≠ ⊤ := by
    intro htop
    rcases hab with ha | hb
    · have hmem : (fun j : Fin 2 => if j = 0 then (1 : ℝ) else 0) ∈ S := by
        rw [htop]; trivial
      have : a = 0 := by simpa [S, L] using hmem
      exact ha this
    · have hmem : (fun j : Fin 2 => if j = 0 then (0 : ℝ) else 1) ∈ S := by
        rw [htop]; trivial
      have : b = 0 := by simpa [S, L] using hmem
      exact hb this
  have hzero : volume (S : Set (Fin 2 → ℝ)) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume S hS
  have hpoint : ∃ p : Fin 2 → ℝ, a * p 0 + b * p 1 = c := by
    rcases hab with ha | hb
    · refine ⟨fun j : Fin 2 => if j.val = 0 then c / a else 0, ?_⟩
      simp [ha]
      field_simp [ha]
    · refine ⟨fun j : Fin 2 => if j.val = 0 then 0 else c / b, ?_⟩
      simp [hb]
      field_simp [hb]
  obtain ⟨p, hp⟩ := hpoint
  have hset : {x : Fin 2 → ℝ | a * x 0 + b * x 1 = c}
      = (fun x : Fin 2 → ℝ => p + x) '' (S : Set (Fin 2 → ℝ)) := by
    ext x
    constructor
    · intro hx
      refine ⟨x - p, ?_, ?_⟩
      · simp only [S, LinearMap.mem_ker, L]
        calc
          a * (x 0 - p 0) + b * (x 1 - p 1)
              = (a * x 0 + b * x 1) - (a * p 0 + b * p 1) := by ring
          _ = 0 := by rw [hx, hp]; ring
      · simp
    · rintro ⟨y, hy, rfl⟩
      have hy' : a * y 0 + b * y 1 = 0 := by
        simpa [S, L] using hy
      calc
        a * (p 0 + y 0) + b * (p 1 + y 1)
            = (a * p 0 + b * p 1) + (a * y 0 + b * y 1) := by ring
        _ = c := by rw [hp, hy']; ring
  rw [hset]
  rw [← measure_preimage_add volume p ((fun x : Fin 2 → ℝ => p + x) '' (S : Set (Fin 2 → ℝ)))]
  have hpre : (fun h : Fin 2 → ℝ => p + h) ⁻¹'
      ((fun x : Fin 2 → ℝ => p + x) '' (S : Set (Fin 2 → ℝ))) = (S : Set (Fin 2 → ℝ)) := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨y, hy, hxy⟩
      have hxy' : y = x := by simpa using hxy
      simpa [hxy'] using hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [hpre]
  exact hzero

lemma volume_three_reference_lines_eq_zero :
    volume {x : Fin 2 → ℝ | x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1} = 0 := by
  have h0 : volume {x : Fin 2 → ℝ | x 0 = 0} = 0 := by
    simpa using volume_line_eq_zero 1 0 0 (by norm_num)
  have h1 : volume {x : Fin 2 → ℝ | x 1 = 0} = 0 := by
    simpa using volume_line_eq_zero 0 1 0 (by norm_num)
  have h2 : volume {x : Fin 2 → ℝ | x 0 + x 1 = 1} = 0 := by
    simpa using volume_line_eq_zero 1 1 1 (by norm_num)
  have hsubset :
      {x : Fin 2 → ℝ | x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1} ⊆
        {x : Fin 2 → ℝ | x 0 = 0} ∪ {x : Fin 2 → ℝ | x 1 = 0} ∪
          {x : Fin 2 → ℝ | x 0 + x 1 = 1} := by
    intro x hx
    simp only [Set.mem_union, Set.mem_setOf_eq] at hx ⊢
    tauto
  exact measure_mono_null hsubset (measure_union_null (measure_union_null h0 h1) h2)

lemma volume_referenceTriangle_edges_eq_zero :
    volume {x : Fin 2 → ℝ |
      x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)} = 0 := by
  apply measure_mono_null _ volume_three_reference_lines_eq_zero
  intro x hx
  exact hx.2

lemma volume_affine_image_line_eq_zero
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume (affineMapFin J v '' {x : Fin 2 → ℝ | a * x 0 + b * x 1 = c}) = 0 := by
  let A : ℝ := a * J 1 1 - b * J 1 0
  let B : ℝ := -a * J 0 1 + b * J 0 0
  let Δ : ℝ := J 0 0 * J 1 1 - J 0 1 * J 1 0
  let C : ℝ := c * Δ + A * v 0 + B * v 1
  have hΔ : Δ ≠ 0 := by simpa [Δ, Matrix.det_fin_two] using hdet
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push_neg at h
    rcases h with ⟨hA, hB⟩
    have h1 : a * Δ = 0 := by
      calc
        a * Δ = A * J 0 0 + B * J 1 0 := by dsimp [A, B, Δ]; ring
        _ = 0 := by rw [hA, hB]; ring
    have h2 : b * Δ = 0 := by
      calc
        b * Δ = A * J 0 1 + B * J 1 1 := by dsimp [A, B, Δ]; ring
        _ = 0 := by rw [hA, hB]; ring
    rcases hab with ha | hb
    · exact ha ((mul_eq_zero.mp h1).resolve_right hΔ)
    · exact hb ((mul_eq_zero.mp h2).resolve_right hΔ)
  have hcoef : ∀ x : Fin 2 → ℝ,
      A * (affineMapFin J v x 0) + B * (affineMapFin J v x 1)
        = (A * v 0 + B * v 1) + Δ * (a * x 0 + b * x 1) := by
    intro x
    simp only [affineMapFin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Pi.add_apply, A, B, Δ]
    ring
  have himage : affineMapFin J v '' {x : Fin 2 → ℝ | a * x 0 + b * x 1 = c}
      = {y : Fin 2 → ℝ | A * y 0 + B * y 1 = C} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [hcoef x, hx]
      dsimp [C]
      ring
    · intro hy
      simp only [Set.mem_setOf_eq] at hy
      obtain ⟨x, rfl⟩ := affineMapFin_surjective J v hdet y
      refine ⟨x, ?_, rfl⟩
      have hxy : A * (affineMapFin J v x 0) + B * (affineMapFin J v x 1) = C := hy
      have h := hcoef x
      have h' : Δ * (a * x 0 + b * x 1) = c * Δ := by
        dsimp [C] at hxy
        nlinarith [h, hxy]
      exact (mul_right_cancel₀ hΔ (by simpa [mul_comm] using h'))
  rw [himage]
  exact volume_line_eq_zero A B C hAB

lemma volume_affine_image_referenceTriangle_edges_eq_zero
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0) :
    volume (affineMapFin J v ''
      {x : Fin 2 → ℝ |
        x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)}) = 0 := by
  have h0 : volume (affineMapFin J v '' {x : Fin 2 → ℝ | x 0 = 0}) = 0 := by
    simpa using volume_affine_image_line_eq_zero J v hdet 1 0 0 (by norm_num)
  have h1 : volume (affineMapFin J v '' {x : Fin 2 → ℝ | x 1 = 0}) = 0 := by
    simpa using volume_affine_image_line_eq_zero J v hdet 0 1 0 (by norm_num)
  have h2 : volume (affineMapFin J v '' {x : Fin 2 → ℝ | x 0 + x 1 = 1}) = 0 := by
    simpa using volume_affine_image_line_eq_zero J v hdet 1 1 1 (by norm_num)
  have hsubset :
      affineMapFin J v ''
        {x : Fin 2 → ℝ |
          x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)} ⊆
        (affineMapFin J v '' {x : Fin 2 → ℝ | x 0 = 0}) ∪
          (affineMapFin J v '' {x : Fin 2 → ℝ | x 1 = 0}) ∪
          (affineMapFin J v '' {x : Fin 2 → ℝ | x 0 + x 1 = 1}) := by
    rintro y ⟨x, hx, rfl⟩
    rcases hx.2 with hx0 | hx1 | hxsum
    · exact Or.inl (Or.inl ⟨x, hx0, rfl⟩)
    · exact Or.inl (Or.inr ⟨x, hx1, rfl⟩)
    · exact Or.inr ⟨x, hxsum, rfl⟩
  exact measure_mono_null hsubset (measure_union_null (measure_union_null h0 h1) h2)

lemma volume_referenceTriangleSetFin_sdiff_edges :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      (referenceTriangleSetFin \
        {x : Fin 2 → ℝ | x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1}) = 1 / 2 := by
  have hinter : referenceTriangleSetFin ∩
      {x : Fin 2 → ℝ | x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1} =
      {x : Fin 2 → ℝ |
        x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)} := by
    ext x
    simp [Set.mem_inter_iff, and_comm]
  have h := measure_sdiff_null'
    (μ := volume) (s₁ := referenceTriangleSetFin)
    (s₂ := {x : Fin 2 → ℝ | x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1})
    (by rw [hinter]; exact volume_referenceTriangle_edges_eq_zero)
  rw [Measure.real, h]
  exact volume_referenceTriangleSetFin_real

lemma volume_affineImage_sdiff_edges_real
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0) :
    Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      (affineMapFin J v '' referenceTriangleSetFin \
        affineMapFin J v ''
          {x : Fin 2 → ℝ |
            x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)})
      = |J.det| * (1 / 2) := by
  have hsubset : affineMapFin J v ''
      {x : Fin 2 → ℝ |
        x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)} ⊆
      affineMapFin J v '' referenceTriangleSetFin := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩
  have hinter : (affineMapFin J v '' referenceTriangleSetFin) ∩
      (affineMapFin J v ''
        {x : Fin 2 → ℝ |
          x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)}) =
      affineMapFin J v ''
        {x : Fin 2 → ℝ |
          x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)} :=
    Set.inter_eq_right.mpr hsubset
  have h := measure_sdiff_null' (μ := volume)
    (s₁ := affineMapFin J v '' referenceTriangleSetFin)
    (s₂ := affineMapFin J v ''
      {x : Fin 2 → ℝ |
        x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)})
    (by rw [hinter]; exact volume_affine_image_referenceTriangle_edges_eq_zero J v hdet)
  rw [Measure.real, h]
  exact volume_affineImage_referenceTriangleSetFin_real J v hdet

lemma measurableSet_affineImage_referenceTriangleSetFin
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    MeasurableSet (affineMapFin J v '' referenceTriangleSetFin) :=
  (referenceTriangleSetFin_isCompact.image (affineMapFin_continuous J v)).measurableSet

lemma measurableSet_affineImage_referenceTriangle_edges
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    MeasurableSet (affineMapFin J v ''
      {x : Fin 2 → ℝ |
        x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)}) := by
  have hcompact : IsCompact
      {x : Fin 2 → ℝ |
        x ∈ referenceTriangleSetFin ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1)} := by
    have h0 : IsClosed {x : Fin 2 → ℝ | x 0 = 0} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {x : Fin 2 → ℝ | x 1 = 0} :=
      isClosed_eq (continuous_apply 1) continuous_const
    have h2 : IsClosed {x : Fin 2 → ℝ | x 0 + x 1 = 1} :=
      isClosed_eq ((continuous_apply 0).add (continuous_apply 1)) continuous_const
    have hclosed : IsClosed
        {x : Fin 2 → ℝ | x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1} := by
      have hset : {x : Fin 2 → ℝ | x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1} =
          {x : Fin 2 → ℝ | x 0 = 0} ∪ {x : Fin 2 → ℝ | x 1 = 0} ∪
            {x : Fin 2 → ℝ | x 0 + x 1 = 1} := by
        ext x
        simp [or_assoc]
      rw [hset]
      exact (h0.union h1).union h2
    exact referenceTriangleSetFin_isCompact.inter_right hclosed
  exact (hcompact.image (affineMapFin_continuous J v)).measurableSet

lemma volume_affine_image_null
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    {s : Set (Fin 2 → ℝ)} (hs : volume s = 0) :
    volume (affineMapFin J v '' s) = 0 := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' J
  have hdetL : LinearMap.det L ≠ 0 := by
    simpa [L, LinearMap.det_toLin'] using hdet
  have hlin : volume (L '' s) = 0 := by
    rw [Measure.addHaar_image_linearMap (μ := volume) L s,
      hs, mul_zero]
  have himg : affineMapFin J v '' s
      = (fun x : Fin 2 → ℝ => v + x) '' (L '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, by simp [affineMapFin, L]⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [affineMapFin, L]⟩
  rw [himg]
  have hpre : (fun x : Fin 2 → ℝ => v + x) ⁻¹'
      ((fun x : Fin 2 → ℝ => v + x) '' (L '' s)) = L '' s := by
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      have : z = x := by simpa using hzx
      simpa [this] using hz
    · intro hx
      exact ⟨x, hx, rfl⟩
  have h := measure_preimage_add volume v ((fun x : Fin 2 → ℝ => v + x) '' (L '' s))
  rw [hpre, hlin] at h
  exact h.symm

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.volume_line_eq_zero
#print axioms HOFVM.PFRTTri.volume_three_reference_lines_eq_zero
#print axioms HOFVM.PFRTTri.volume_referenceTriangle_edges_eq_zero
#print axioms HOFVM.PFRTTri.volume_affine_image_null
#print axioms HOFVM.PFRTTri.volume_affine_image_line_eq_zero
#print axioms HOFVM.PFRTTri.volume_affine_image_referenceTriangle_edges_eq_zero
#print axioms HOFVM.PFRTTri.volume_referenceTriangleSetFin_sdiff_edges
#print axioms HOFVM.PFRTTri.volume_affineImage_sdiff_edges_real
#print axioms HOFVM.PFRTTri.measurableSet_affineImage_referenceTriangleSetFin
#print axioms HOFVM.PFRTTri.measurableSet_affineImage_referenceTriangle_edges
