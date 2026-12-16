/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2AnalyticMoments
import HOFVM.PFRTTri.ReferenceEvalIntegral

/-!
# Polynomial-level analytic diagonal face moment for `r=2`

This file lifts the monomial diagonal-edge weight identity to all real
reference polynomials by expanding `eval` in the monomial basis and using
finite-sum integration.  Bottom/left polynomial lifts are the next layer.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open intervalIntegral
open MeasureTheory
open scoped Interval
open scoped BigOperators

lemma continuous_legendre2 (i : Fin 3) : Continuous (legendre2 i) := by
  unfold legendre2
  split_ifs <;> continuity

lemma monoExponent_finsupp (s : Fin 2 →₀ ℕ) :
    monoExponent (s 0) (s 1) = s := by
  ext i
  fin_cases i <;> simp [monoExponent]

noncomputable def diagEdgeEvalMoment (i : Fin 3) (p : R2PolyR) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 1 - t else t) p) *
      legendre2 i t

theorem diagonal_weightRT2_polyMoment_eq_eval (i : Fin 3) (p : R2PolyR) :
    polyMomentR (fun s => ((edgeDiagWeightRT2 i s : ℚ) : ℝ)) p =
      diagEdgeEvalMoment i p := by
  unfold polyMomentR diagEdgeEvalMoment
  have heval_int : (∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 1 - t else t) p) *
        legendre2 i t) =
      ∫ t in (0 : ℝ)..1,
        (∑ s ∈ p.support,
          p.coeff s * ((1 - t) ^ (s 0) * t ^ (s 1))) * legendre2 i t := by
    congr 1
    funext t
    rw [eval_eq_sum_coeff p (1 - t) t]
    simp [mul_assoc]
  have hInt : (∫ t in (0 : ℝ)..1,
      (∑ s ∈ p.support,
        p.coeff s * ((1 - t) ^ (s 0) * t ^ (s 1))) * legendre2 i t) =
      ∑ s ∈ p.support,
        p.coeff s * ((edgeDiagWeightRT2 i s : ℚ) : ℝ) := by
    have hfun : (fun t : ℝ =>
        (∑ s ∈ p.support,
          p.coeff s * ((1 - t) ^ (s 0) * t ^ (s 1))) * legendre2 i t) =
        (fun t : ℝ => ∑ s ∈ p.support,
          p.coeff s * ((1 - t) ^ (s 0) * t ^ (s 1) * legendre2 i t)) := by
      funext t
      simp [Finset.sum_mul, mul_assoc]
    rw [hfun]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [← diagonal_weightRT2_eq_integral i (s 0) (s 1)]
      simp [monoExponent_finsupp]
    · intro s hs
      have hc : Continuous fun t : ℝ =>
          p.coeff s * ((1 - t) ^ (s 0) * t ^ (s 1) * legendre2 i t) := by
        exact continuous_const.mul
          ((((continuous_const.sub continuous_id).pow (s 0)).mul
            (continuous_id.pow (s 1))).mul (continuous_legendre2 i))
      exact hc.intervalIntegrable (μ := volume) (0 : ℝ) 1
  calc
    p.coeff.sum (fun s a => a * ((edgeDiagWeightRT2 i s : ℚ) : ℝ)) =
        ∑ s ∈ p.support,
          p.coeff s * ((edgeDiagWeightRT2 i s : ℚ) : ℝ) := by
      simp [Finsupp.sum, MvPolynomial.support]
    _ = ∫ t in (0 : ℝ)..1,
        (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 1 - t else t) p) *
          legendre2 i t := by
      rw [heval_int, hInt]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.diagonal_weightRT2_polyMoment_eq_eval
