/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceTriangleVolume
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import HOFVM.PFRTTri.ReferenceVariableEnergyRT1
import HOFVM.PFRTTri.ReferenceVariableEnergyRT2

/-!
# Pointwise positive quadratic forms have uniform coercivity

A continuous 2×2 coefficient field on the compact reference triangle which is
pointwise strictly positive admits a single coercivity constant `α > 0`.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

lemma exists_uniform_coercivity_of_pointwise_pos_on
    {X : Type*} [TopologicalSpace X] (K : Set X) (hKc : IsCompact K) (hneK : K.Nonempty)
    (a00 a01 a10 a11 : X → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    (hpos : ∀ z ∈ K, ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 z * w 0 ^ 2 + a01 z * w 0 * w 1
        + a10 z * w 1 * w 0 + a11 z * w 1 ^ 2) :
    ∃ α : ℝ, 0 < α ∧ ∀ z ∈ K, ∀ w : Fin 2 → ℝ,
      α * (w 0 ^ 2 + w 1 ^ 2)
        ≤ a00 z * w 0 ^ 2 + a01 z * w 0 * w 1
          + a10 z * w 1 * w 0 + a11 z * w 1 ^ 2 := by
  let q : X → (Fin 2 → ℝ) → ℝ := fun z w =>
    a00 z * w 0 ^ 2 + a01 z * w 0 * w 1
      + a10 z * w 1 * w 0 + a11 z * w 1 ^ 2
  let S : Set (X × (Fin 2 → ℝ)) :=
    K ×ˢ Metric.sphere (0 : Fin 2 → ℝ) 1
  have hK : IsCompact S :=
    hKc.prod (isCompact_sphere 0 1)
  have hneS : S.Nonempty := by
    obtain ⟨z0, hz0⟩ := hneK
    obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (E := Fin 2 → ℝ)).mpr (zero_le_one)
    exact ⟨(z0, w), hz0, hw⟩
  have hcont : Continuous (fun p : X × (Fin 2 → ℝ) => q p.1 p.2) := by
    have hz : Continuous (fun p : X × (Fin 2 → ℝ) => p.1) := continuous_fst
    have hw : Continuous (fun p : X × (Fin 2 → ℝ) => p.2) := continuous_snd
    have h00' : Continuous (fun p : X × (Fin 2 → ℝ) => a00 p.1) := h00.comp hz
    have h01' : Continuous (fun p : X × (Fin 2 → ℝ) => a01 p.1) := h01.comp hz
    have h10' : Continuous (fun p : X × (Fin 2 → ℝ) => a10 p.1) := h10.comp hz
    have h11' : Continuous (fun p : X × (Fin 2 → ℝ) => a11 p.1) := h11.comp hz
    have hw0 : Continuous (fun p : X × (Fin 2 → ℝ) => p.2 0) :=
      (continuous_apply 0).comp hw
    have hw1 : Continuous (fun p : X × (Fin 2 → ℝ) => p.2 1) :=
      (continuous_apply 1).comp hw
    unfold q
    fun_prop
  obtain ⟨p, hpS, hpmin⟩ := hK.exists_isMinOn hneS hcont.continuousOn
  have hpT : p.1 ∈ K := hpS.1
  have hpw : p.2 ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := hpS.2
  have hpnorm : ‖p.2‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hpw
  have hpne : p.2 ≠ 0 := by
    intro h0
    have := hpnorm
    rw [h0, norm_zero] at this
    norm_num at this
  have hmpos : 0 < q p.1 p.2 := hpos p.1 hpT p.2 hpne
  let α : ℝ := q p.1 p.2 / 2
  have hα : 0 < α := by positivity
  refine ⟨α, hα, ?_⟩
  intro z hz w
  by_cases hw : w = 0
  · subst hw
    simp [q]
  · let n : ℝ := ‖w‖
    have hnpos : 0 < n := norm_pos_iff.mpr hw
    let u : Fin 2 → ℝ := (n⁻¹) • w
    have hunorm : ‖u‖ = 1 := by
      dsimp [u, n]
      exact norm_smul_inv_norm hw
    have huS : u ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := by
      simp [Metric.mem_sphere, dist_eq_norm, hunorm]
    have hmin : q p.1 p.2 ≤ q z u := by
      exact hpmin (show (z, u) ∈ S from ⟨hz, huS⟩)
    have hu_sum_le : u 0 ^ 2 + u 1 ^ 2 ≤ 2 := by
      have h0 : ‖u 0‖ ≤ 1 := by
        simpa [hunorm] using norm_le_pi_norm u 0
      have h1 : ‖u 1‖ ≤ 1 := by
        simpa [hunorm] using norm_le_pi_norm u 1
      have h0' : |u 0| ≤ 1 := by simpa using h0
      have h1' : |u 1| ≤ 1 := by simpa using h1
      nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1)]
    have hcoeru : α * (u 0 ^ 2 + u 1 ^ 2) ≤ q z u := by
      have : α * (u 0 ^ 2 + u 1 ^ 2) ≤ q p.1 p.2 := by
        dsimp [α]
        nlinarith [hmpos, hu_sum_le]
      exact this.trans hmin
    have hwdecomp : w = n • u := by
      ext j
      dsimp [u, n]
      rw [← mul_assoc, mul_inv_cancel₀ (by
        exact norm_ne_zero_iff.mpr hw), one_mul]
    have hscale : q z w = n ^ 2 * q z u := by
      rw [hwdecomp]
      dsimp [q, u]
      ring
    have hsumscale : w 0 ^ 2 + w 1 ^ 2 = n ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by
      rw [hwdecomp]
      simp [Pi.smul_apply, smul_eq_mul]
      ring
    change α * (w 0 ^ 2 + w 1 ^ 2) ≤ q z w
    rw [hscale, hsumscale]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hcoeru (sq_nonneg n)

lemma referenceTriangleSet_nonempty_variable : referenceTriangleSet.Nonempty := by
  refine ⟨(0, 0), ?_⟩
  norm_num [referenceTriangleSet]

lemma referenceTriangleSetFin_nonempty_variable : referenceTriangleSetFin.Nonempty := by
  refine ⟨fun _ : Fin 2 => (0 : ℝ), ?_⟩
  simp [referenceTriangleSetFin]

theorem rt1VarMassMatrix_quadPosDef_of_pointwise
    (a00 a01 a10 a11 : ℝ × ℝ → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    (hsym : a01 = a10)
    (hpos : ∀ z ∈ referenceTriangleSet, ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 z * w 0 ^ 2 + a01 z * w 0 * w 1
        + a10 z * w 1 * w 0 + a11 z * w 1 ^ 2) :
    QuadPosDef (rt1VarMassMatrix a00 a01 a10 a11) := by
  obtain ⟨α, hα, hcoer⟩ := exists_uniform_coercivity_of_pointwise_pos_on
    referenceTriangleSet referenceTriangleSet_isCompact
    referenceTriangleSet_nonempty_variable a00 a01 a10 a11 h00 h01 h10 h11 hpos
  exact rt1VarMassMatrix_quadPosDef a00 a01 a10 a11 h00 h01 h10 h11 hsym hα hcoer

theorem rt2VarEnergy_pos_of_pointwise
    (a00 a01 a10 a11 : (Fin 2 → ℝ) → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    (hpos : ∀ x ∈ referenceTriangleSetFin, ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 x * w 0 ^ 2 + a01 x * w 0 * w 1
        + a10 x * w 1 * w 0 + a11 x * w 1 ^ 2)
    {v : Fin 15 → ℝ} (hv : v ≠ 0) :
    0 < rt2VarEnergy a00 a01 a10 a11 v := by
  obtain ⟨α, hα, hcoer⟩ := exists_uniform_coercivity_of_pointwise_pos_on
    referenceTriangleSetFin referenceTriangleSetFin_isCompact
    referenceTriangleSetFin_nonempty_variable a00 a01 a10 a11 h00 h01 h10 h11 hpos
  exact rt2VarEnergy_pos a00 a01 a10 a11 h00 h01 h10 h11 hα hcoer hv

theorem rt2VarMassMatrix_quadPosDef_of_pointwise
    (a00 a01 a10 a11 : (Fin 2 → ℝ) → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    (hsym : a01 = a10)
    (hpos : ∀ x ∈ referenceTriangleSetFin, ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 x * w 0 ^ 2 + a01 x * w 0 * w 1
        + a10 x * w 1 * w 0 + a11 x * w 1 ^ 2) :
    QuadPosDef (rt2VarMassMatrix a00 a01 a10 a11) := by
  obtain ⟨α, hα, hcoer⟩ := exists_uniform_coercivity_of_pointwise_pos_on
    referenceTriangleSetFin referenceTriangleSetFin_isCompact
    referenceTriangleSetFin_nonempty_variable a00 a01 a10 a11 h00 h01 h10 h11 hpos
  exact rt2VarMassMatrix_quadPosDef a00 a01 a10 a11 h00 h01 h10 h11 hsym hα hcoer

theorem rt1VarEnergy_pos_of_pointwise
    (a00 a01 a10 a11 : ℝ × ℝ → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    (hpos : ∀ z ∈ referenceTriangleSet, ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 z * w 0 ^ 2 + a01 z * w 0 * w 1
        + a10 z * w 1 * w 0 + a11 z * w 1 ^ 2)
    {v : Fin 8 → ℝ} (hv : v ≠ 0) :
    0 < rt1VarEnergy a00 a01 a10 a11 v := by
  obtain ⟨α, hα, hcoer⟩ := exists_uniform_coercivity_of_pointwise_pos_on
    referenceTriangleSet referenceTriangleSet_isCompact
    referenceTriangleSet_nonempty_variable a00 a01 a10 a11 h00 h01 h10 h11 hpos
  exact rt1VarEnergy_pos a00 a01 a10 a11 h00 h01 h10 h11 hα hcoer hv

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt2VarMassMatrix_quadPosDef_of_pointwise
#print axioms HOFVM.PFRTTri.rt1VarMassMatrix_quadPosDef_of_pointwise
#print axioms HOFVM.PFRTTri.rt2VarEnergy_pos_of_pointwise
#print axioms HOFVM.PFRTTri.exists_uniform_coercivity_of_pointwise_pos_on
