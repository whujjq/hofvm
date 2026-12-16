/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.BrambleHilbert
import HOFVM.PFRTTri.ReferenceTriangleVolume

/-!
# Taylor remainder on the finite-dimensional reference triangle

This specializes the generic Bramble–Hilbert/Taylor remainder estimate to the
reference triangle `Fin 2 → ℝ` with the origin as expansion point.
-/

namespace HOFVM.PFRTTri

open Set
open MeasureTheory
open scoped BigOperators
open scoped ENNReal

theorem referenceTriangleSetFin_starConvex :
    StarConvex ℝ (0 : Fin 2 → ℝ) referenceTriangleSetFin := by
  intro y hy a b ha hb hab
  have hb1 : b ≤ 1 := by nlinarith
  simp [referenceTriangleSetFin, Pi.smul_apply, smul_eq_mul]
  constructor
  · nlinarith [hy.1, hb]
  constructor
  · nlinarith [hy.2.1, hb, hb1]
  constructor
  · nlinarith [hy.2.2.1, hb]
  · nlinarith [hy.2.2.2, hb, hb1, hab]

theorem referenceTriangleSetFin_norm_le_one :
    ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ 1 := by
  intro x hx
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  fin_cases i
  · simp [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.1
  · simp [Real.norm_eq_abs, abs_of_nonneg hx.2.2.1]
    linarith [hx.1, hx.2.2.2]

theorem referenceTriangle_taylor_remainder_le
    (u : (Fin 2 → ℝ) → ℝ) (k : ℕ) {M h : ℝ}
    (hu : ContDiff ℝ (k + 1) u) (hh : 0 ≤ h)
    (hM : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ (k + 1) u x‖ ≤ M)
    (hdiam : ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h) :
    ∀ x ∈ referenceTriangleSetFin,
      |u x - HOFVM.taylorPolyAt u k 0 x| ≤
        M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  intro x hx
  have hdiam' : ∀ y ∈ referenceTriangleSetFin, ‖y - 0‖ ≤ h := by
    intro y hy
    simpa using hdiam y hy
  have h := HOFVM.bh_taylor_remainder_on_le u 0
    (ωK := referenceTriangleSetFin) hu hh hM
    referenceTriangleSetFin_starConvex hdiam' x hx
  simpa using h

theorem taylorPolyAt_one_eq_linear
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (x : Fin 2 → ℝ) :
    HOFVM.taylorPolyAt u 1 0 x = u 0 + fderiv ℝ u 0 x := by
  unfold HOFVM.taylorPolyAt
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, Finset.range_one]
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hlin : ContDiff ℝ 1 (fun s : ℝ => s • x) := by fun_prop
  have hcont : ContDiff ℝ 1 (fun s : ℝ => u (s • x)) := hu1.comp hlin
  have hderiv : derivWithin (fun s : ℝ => u (s • x))
      (Icc (0 : ℝ) 1) 0 = fderiv ℝ u 0 x := by
    rw [← iteratedDerivWithin_one]
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 1)
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hcont.contDiffAt (by simp)]
    simpa [iteratedFDeriv_one_apply] using
      HOFVM.iteratedDeriv_line_eq u 0 x 1 0 hu1
  rw [hderiv]

theorem referenceTriangle_taylor_remainder_L2_le
    (u : (Fin 2 → ℝ) → ℝ) (k : ℕ) {M h : ℝ}
    (hu : ContDiff ℝ (k + 1) u) (hh : 0 ≤ h)
    (hM : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ (k + 1) u x‖ ≤ M)
    (hdiam : ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h) :
    (∫ x in referenceTriangleSetFin,
      (u x - HOFVM.taylorPolyAt u k 0 x) ^ 2 ∂volume)
      ≤ (M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) ^ 2 * (1 / 2) := by
  let C : ℝ := M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
  have hM0 : 0 ≤ M := by
    have h0 : (0 : Fin 2 → ℝ) ∈ referenceTriangleSetFin := by
      simp [referenceTriangleSetFin]
    have hb := hM 0 h0
    have : 0 ≤ ‖iteratedFDeriv ℝ (k + 1) u 0‖ := norm_nonneg _
    linarith
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hvol : Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      referenceTriangleSetFin = 1 / 2 :=
    volume_referenceTriangleSetFin_real
  have hfinite : (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      referenceTriangleSetFin < ∞ := by
    by_contra h
    have htop : (MeasureTheory.volume : Measure (Fin 2 → ℝ))
        referenceTriangleSetFin = ⊤ := by
      exact le_antisymm le_top (le_of_not_gt h)
    have hvol' : ((MeasureTheory.volume : Measure (Fin 2 → ℝ))
        referenceTriangleSetFin).toReal = 1 / 2 := by
      simpa [Measure.real] using hvol
    rw [htop, ENNReal.toReal_top] at hvol'
    norm_num at hvol'
  have hpoint := referenceTriangle_taylor_remainder_le u k hu hh hM hdiam
  have hbounded : ∀ x ∈ referenceTriangleSetFin,
      ‖(u x - HOFVM.taylorPolyAt u k 0 x) ^ 2‖ ≤ C ^ 2 := by
    intro x hx
    have h := hpoint x hx
    have hsq := pow_le_pow_left₀ (abs_nonneg (u x - HOFVM.taylorPolyAt u k 0 x))
      (by simpa [C] using h) 2
    have habs : |u x - HOFVM.taylorPolyAt u k 0 x| ^ 2 =
        (u x - HOFVM.taylorPolyAt u k 0 x) ^ 2 := by
      rw [sq_abs]
    have hsquare : (u x - HOFVM.taylorPolyAt u k 0 x) ^ 2 ≤ C ^ 2 := by
      simpa [habs] using hsq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsquare
  have hint := norm_setIntegral_le_of_norm_le_const
    (μ := (MeasureTheory.volume : Measure (Fin 2 → ℝ)))
    (s := referenceTriangleSetFin)
    (f := fun x : Fin 2 → ℝ =>
      (u x - HOFVM.taylorPolyAt u k 0 x) ^ 2)
    (C := C ^ 2) hfinite hbounded
  have hnonneg : 0 ≤ (∫ x in referenceTriangleSetFin,
      (u x - HOFVM.taylorPolyAt u k 0 x) ^ 2 ∂(MeasureTheory.volume : Measure (Fin 2 → ℝ))) :=
    setIntegral_nonneg referenceTriangleSetFin_measurable
      (fun x hx => sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hvol] at hint
  simpa [C] using hint

theorem referenceTriangle_vecTaylor_remainder_L2_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ) (k : ℕ) {M0 M1 h : ℝ}
    (hu0 : ContDiff ℝ (k + 1) u0) (hu1 : ContDiff ℝ (k + 1) u1)
    (hh : 0 ≤ h)
    (hM0 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ (k + 1) u0 x‖ ≤ M0)
    (hM1 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ (k + 1) u1 x‖ ≤ M1)
    (hdiam : ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h) :
    (∫ x in referenceTriangleSetFin,
      (u0 x - HOFVM.taylorPolyAt u0 k 0 x) ^ 2
        + (u1 x - HOFVM.taylorPolyAt u1 k 0 x) ^ 2
        ∂volume)
      ≤ ((M0 * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) ^ 2
        + (M1 * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) ^ 2)
        * (1 / 2) := by
  let C0 : ℝ := M0 * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
  let C1 : ℝ := M1 * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
  have hM00 : 0 ≤ M0 := by
    have h0 : (0 : Fin 2 → ℝ) ∈ referenceTriangleSetFin := by
      simp [referenceTriangleSetFin]
    have hb := hM0 0 h0
    have : 0 ≤ ‖iteratedFDeriv ℝ (k + 1) u0 0‖ := norm_nonneg _
    linarith
  have hM10 : 0 ≤ M1 := by
    have h0 : (0 : Fin 2 → ℝ) ∈ referenceTriangleSetFin := by
      simp [referenceTriangleSetFin]
    have hb := hM1 0 h0
    have : 0 ≤ ‖iteratedFDeriv ℝ (k + 1) u1 0‖ := norm_nonneg _
    linarith
  have hC00 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hC10 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hvol : Measure.real (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      referenceTriangleSetFin = 1 / 2 :=
    volume_referenceTriangleSetFin_real
  have hfinite : (MeasureTheory.volume : Measure (Fin 2 → ℝ))
      referenceTriangleSetFin < ∞ := by
    by_contra h
    have htop : (MeasureTheory.volume : Measure (Fin 2 → ℝ))
        referenceTriangleSetFin = ⊤ :=
      le_antisymm le_top (le_of_not_gt h)
    have hvol' : ((MeasureTheory.volume : Measure (Fin 2 → ℝ))
        referenceTriangleSetFin).toReal = 1 / 2 := by
      simpa [Measure.real] using hvol
    rw [htop, ENNReal.toReal_top] at hvol'
    norm_num at hvol'
  have hp0 := referenceTriangle_taylor_remainder_le u0 k hu0 hh hM0 hdiam
  have hp1 := referenceTriangle_taylor_remainder_le u1 k hu1 hh hM1 hdiam
  have hbounded : ∀ x ∈ referenceTriangleSetFin,
      ‖(u0 x - HOFVM.taylorPolyAt u0 k 0 x) ^ 2
        + (u1 x - HOFVM.taylorPolyAt u1 k 0 x) ^ 2‖ ≤ C0 ^ 2 + C1 ^ 2 := by
    intro x hx
    have h0 := hp0 x hx
    have h1 := hp1 x hx
    have hs0 := pow_le_pow_left₀ (abs_nonneg (u0 x - HOFVM.taylorPolyAt u0 k 0 x))
      (by simpa [C0] using h0) 2
    have hs1 := pow_le_pow_left₀ (abs_nonneg (u1 x - HOFVM.taylorPolyAt u1 k 0 x))
      (by simpa [C1] using h1) 2
    have habs0 : |u0 x - HOFVM.taylorPolyAt u0 k 0 x| ^ 2 =
        (u0 x - HOFVM.taylorPolyAt u0 k 0 x) ^ 2 := by rw [sq_abs]
    have habs1 : |u1 x - HOFVM.taylorPolyAt u1 k 0 x| ^ 2 =
        (u1 x - HOFVM.taylorPolyAt u1 k 0 x) ^ 2 := by rw [sq_abs]
    have hsq0 : (u0 x - HOFVM.taylorPolyAt u0 k 0 x) ^ 2 ≤ C0 ^ 2 := by
      simpa [habs0] using hs0
    have hsq1 : (u1 x - HOFVM.taylorPolyAt u1 k 0 x) ^ 2 ≤ C1 ^ 2 := by
      simpa [habs1] using hs1
    have hnonneg' : 0 ≤ (u0 x - HOFVM.taylorPolyAt u0 k 0 x) ^ 2
        + (u1 x - HOFVM.taylorPolyAt u1 k 0 x) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg']
    linarith [hsq0, hsq1]
  have hint := norm_setIntegral_le_of_norm_le_const
    (μ := (MeasureTheory.volume : Measure (Fin 2 → ℝ)))
    (s := referenceTriangleSetFin)
    (f := fun x : Fin 2 → ℝ =>
      (u0 x - HOFVM.taylorPolyAt u0 k 0 x) ^ 2
        + (u1 x - HOFVM.taylorPolyAt u1 k 0 x) ^ 2)
    (C := C0 ^ 2 + C1 ^ 2) hfinite hbounded
  have hnonneg : 0 ≤ (∫ x in referenceTriangleSetFin,
      (u0 x - HOFVM.taylorPolyAt u0 k 0 x) ^ 2
        + (u1 x - HOFVM.taylorPolyAt u1 k 0 x) ^ 2 ∂volume) := by
    apply setIntegral_nonneg referenceTriangleSetFin_measurable
    intro x hx
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hvol] at hint
  simpa [C0, C1] using hint

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referenceTriangle_taylor_remainder_le
#print axioms HOFVM.PFRTTri.referenceTriangle_taylor_remainder_L2_le
#print axioms HOFVM.PFRTTri.referenceTriangle_vecTaylor_remainder_L2_le
#print axioms HOFVM.PFRTTri.taylorPolyAt_one_eq_linear
