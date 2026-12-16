/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffinePullback
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Derivative of the affine polynomial pullback

The chain rule for `pderiv` under `p ↦ p ∘ (v + J·)`.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

set_option maxHeartbeats 800000 in
theorem pderiv_affinePullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (p : R2PolyR) (k : Fin 2) :
    MvPolynomial.pderiv k (affinePullback J v p) =
      ∑ i : Fin 2,
        MvPolynomial.C (J i k) * affinePullback J v (MvPolynomial.pderiv i p) := by
  have hFadd : ∀ p q : R2PolyR,
      affinePullback J v (p + q) = affinePullback J v p + affinePullback J v q := by
    intro p q; simp [affinePullback]
  have hFmul : ∀ p q : R2PolyR,
      affinePullback J v (p * q) = affinePullback J v p * affinePullback J v q := by
    intro p q; simp [affinePullback]
  have hFone : affinePullback J v (1 : R2PolyR) = 1 := by simp [affinePullback]
  have hFzero : affinePullback J v (0 : R2PolyR) = 0 := by simp [affinePullback]
  have hFX : ∀ n : Fin 2,
      affinePullback J v (MvPolynomial.X n) =
        MvPolynomial.C (v n) +
          ∑ j : Fin 2, MvPolynomial.C (J n j) * MvPolynomial.X j := by
    intro n; simp [affinePullback]
  have hdX : ∀ n : Fin 2,
      MvPolynomial.pderiv k (MvPolynomial.X n : R2PolyR) =
        if n = k then (1 : R2PolyR) else 0 := by
    intro n
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hnk), hnk]
  have hlin : ∀ n : Fin 2,
      MvPolynomial.pderiv k
        (MvPolynomial.C (v n) +
          ∑ j : Fin 2, MvPolynomial.C (J n j) * MvPolynomial.X j) =
        MvPolynomial.C (J n k) := by
    intro n
    fin_cases k <;> fin_cases n <;>
      simp [MvPolynomial.pderiv_X, Finset.sum_range_succ, Finset.sum_range_zero,
        Pi.single_apply]
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [affinePullback]
  | add p q hp hq =>
      rw [hFadd, map_add, hp, hq]
      simp only [map_add, hFadd, Fin.sum_univ_two]
      ring
  | mul_X p n hp =>
      rw [hFmul, hFX, MvPolynomial.pderiv_mul, hp, hlin n]
      fin_cases k <;> fin_cases n <;>
        simp [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, hdX, hFmul, hFX,
          hFadd, hFone, hFzero, Finset.mul_sum, Finset.sum_add_distrib,
          mul_add, add_mul, Fin.sum_univ_two, Pi.single_apply]
      all_goals ring

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.pderiv_affinePullback
