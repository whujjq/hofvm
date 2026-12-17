/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineChange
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

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.volume_line_eq_zero
#print axioms HOFVM.PFRTTri.volume_three_reference_lines_eq_zero
#print axioms HOFVM.PFRTTri.volume_referenceTriangle_edges_eq_zero
