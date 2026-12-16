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
open scoped BigOperators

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

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referenceTriangle_taylor_remainder_le
