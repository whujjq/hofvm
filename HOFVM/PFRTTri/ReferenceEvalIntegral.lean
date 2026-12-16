/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceTriangleIntegral

/-!
# Iterated integral of evaluated reference polynomials

This file proves that the Mathlib iterated `intervalIntegral` of the evaluation
of a reference polynomial agrees with the coefficientwise polynomial moment
functional built from actual monomial integrals.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open intervalIntegral
open MeasureTheory
open scoped Interval
open scoped BigOperators

noncomputable def iteratedEvalIntegral (p : R2PolyR) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ y in (0 : ℝ)..(1 - x),
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) p

lemma eval_eq_sum_coeff (p : R2PolyR) (x y : ℝ) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) p =
      ∑ s ∈ p.support, p.coeff s * x ^ (s 0) * y ^ (s 1) := by
  nth_rewrite 1 [p.as_sum]
  rw [MvPolynomial.eval_sum]
  simp [MvPolynomial.eval_sum, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

lemma actualMonomialIntegralR_eq_outer (s : Fin 2 →₀ ℕ) :
    actualMonomialIntegralR s =
      ∫ x in (0 : ℝ)..1,
        x ^ (s 0) * ((1 - x) ^ (s 1 + 1) / ((s 1 : ℝ) + 1)) := by
  rw [actualMonomialIntegralR]
  simp_rw [intervalIntegral.integral_const_mul, iterated_inner_integral]

theorem iteratedEvalIntegral_eq (p : R2PolyR) :
    iteratedEvalIntegral p = triIntegralR p := by
  rw [triIntegralR_eq_actualMonomialPolyMoment p]
  unfold iteratedEvalIntegral
  simp_rw [eval_eq_sum_coeff]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..(1 - x),
        ∑ s ∈ p.support, p.coeff s * x ^ (s 0) * y ^ (s 1)) =
        ∑ s ∈ p.support,
          p.coeff s * x ^ (s 0) * ((1 - x) ^ (s 1 + 1) / ((s 1 : ℝ) + 1)) := by
    intro x
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [intervalIntegral.integral_const_mul, iterated_inner_integral]
    · intro s hs
      exact (by continuity :
        Continuous fun y : ℝ => p.coeff s * x ^ (s 0) * y ^ (s 1)).intervalIntegrable
        (μ := volume) (0 : ℝ) (1 - x)
  simp_rw [hinner]
  have houter :
      (∫ x in (0 : ℝ)..1,
        ∑ s ∈ p.support,
          p.coeff s * x ^ (s 0) * ((1 - x) ^ (s 1 + 1) / ((s 1 : ℝ) + 1))) =
        ∑ s ∈ p.support,
          p.coeff s * (∫ x in (0 : ℝ)..1,
            x ^ (s 0) * ((1 - x) ^ (s 1 + 1) / ((s 1 : ℝ) + 1))) := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      ext x
      ring
    · intro s hs
      exact (by continuity :
        Continuous fun x : ℝ =>
          p.coeff s * x ^ (s 0) * ((1 - x) ^ (s 1 + 1) / ((s 1 : ℝ) + 1))).intervalIntegrable
        (μ := volume) (0 : ℝ) 1
  rw [houter]
  simp [polyMomentR, Finsupp.sum, actualMonomialIntegralR_eq_outer,
    MvPolynomial.support]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.iteratedEvalIntegral_eq
