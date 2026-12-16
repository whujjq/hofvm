/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceBetaIntegral
import HOFVM.PFRTTri.ScalarMonomialEnergy

/-!
# Iterated reference-triangle monomial integrals

This file proves the iterated interval-integral formula

`∫₀¹ ∫₀^{1-x} x^a y^b dy dx = a! b! / (a+b+2)!`

using the beta-integral formula.  This is the analytic 1D-to-2D iterated-integral
bridge; the identification with Mathlib's 2D Lebesgue integral on the triangle
is still a separate (Fubini/change-of-variables) obligation.
-/

namespace HOFVM.PFRTTri

open intervalIntegral
open MeasureTheory
open scoped Interval
open scoped BigOperators

lemma iterated_inner_integral (b : ℕ) (x : ℝ) :
    (∫ y in (0 : ℝ)..(1 - x), y ^ b) =
      (1 - x) ^ (b + 1) / ((b : ℝ) + 1) := by
  rw [integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero b), sub_zero]

lemma iterated_triangle_monomial (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b) =
      (((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) /
        ((Nat.factorial (a + b + 2) : ℕ) : ℝ)) := by
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b) =
        x ^ a * ((1 - x) ^ (b + 1) / ((b : ℝ) + 1)) := by
    intro x
    rw [intervalIntegral.integral_const_mul, iterated_inner_integral]
  have houter : (∫ x in (0 : ℝ)..1, x ^ a * ((1 - x) ^ (b + 1) / ((b : ℝ) + 1))) =
      (1 / ((b : ℝ) + 1)) * betaInt a (b + 1) := by
    rw [betaInt]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    ring
  have hrewrite : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b) =
      ∫ x in (0 : ℝ)..1, x ^ a * ((1 - x) ^ (b + 1) / ((b : ℝ) + 1)) := by
    congr 1
    ext x
    exact hinner x
  rw [hrewrite, houter, betaInt_formula a (b + 1)]
  have hfac : Nat.factorial (b + 1) = (b + 1) * Nat.factorial b :=
    Nat.factorial_succ b
  have hsum : a + (b + 1) + 1 = a + b + 2 := by omega
  rw [hfac, hsum]
  push_cast
  have hb : ((b : ℝ) + 1) ≠ 0 := by positivity
  have hfac2 : ((Nat.factorial (a + b + 2) : ℕ) : ℝ) ≠ 0 := by positivity
  have hfacb : ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hb, hfac2, hfacb]

/-- Actual iterated interval integral of a reference monomial `x^a y^b`. -/
noncomputable def actualMonomialIntegralR (s : Fin 2 →₀ ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ y in (0 : ℝ)..(1 - x), x ^ (s 0) * y ^ (s 1)

lemma actualMonomialIntegralR_eq (s : Fin 2 →₀ ℕ) :
    actualMonomialIntegralR s = monomialIntegralR s := by
  unfold actualMonomialIntegralR monomialIntegralR
  exact iterated_triangle_monomial (s 0) (s 1)

/-- The symbolic polynomial moment functional equals the coefficientwise
linear combination of actual iterated monomial integrals. -/
theorem triIntegralR_eq_actualMonomialPolyMoment (p : R2PolyR) :
    triIntegralR p = polyMomentR actualMonomialIntegralR p := by
  simp [triIntegralR, polyMomentR, actualMonomialIntegralR_eq]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.iterated_triangle_monomial
#print axioms HOFVM.PFRTTri.triIntegralR_eq_actualMonomialPolyMoment
