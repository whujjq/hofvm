/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2Moments
import HOFVM.PFRTTri.ReferenceEdgeIntegral
import HOFVM.PFRTTri.ReferenceBetaIntegral
import HOFVM.PFRTTri.ReferenceTriangleIntegral

/-!
# Analytic realization of the `r=2` symbolic edge weights

This file identifies the symbolic `L_0,L_1,L_2` edge weights on monomials with
the corresponding one-dimensional interval integrals.  The diagonal edge is
proved first; bottom/left edge monomial identifications are the next layer.
-/

namespace HOFVM.PFRTTri

open intervalIntegral
open scoped Interval
open scoped BigOperators

noncomputable def legendre2 (i : Fin 3) (t : ℝ) : ℝ :=
  if i = 0 then 1
  else if i = 1 then 2 * t - 1
  else 6 * t ^ 2 - 6 * t + 1

noncomputable def monoExponent (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

lemma monoExponent_0 (a b : ℕ) : monoExponent a b 0 = a := by
  simp [monoExponent]

lemma monoExponent_1 (a b : ℕ) : monoExponent a b 1 = b := by
  simp [monoExponent]

lemma diagonal_weightRT2_eq_integral (i : Fin 3) (a b : ℕ) :
    ((edgeDiagWeightRT2 i (monoExponent a b) : ℚ) : ℝ) =
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ a * t ^ b * legendre2 i t := by
  fin_cases i
  · simp only [edgeDiagWeightRT2, legendre2]
    simp [monoExponent]
    rw [diagonal_edge_L0_integral a b]
    push_cast
    ring
  · simp only [edgeDiagWeightRT2, legendre2]
    simp [monoExponent]
    rw [diagonal_edge_L1_integral a b]
    push_cast
    ring
  · simp only [edgeDiagWeightRT2, legendre2]
    simp [monoExponent]
    rw [diagonal_edge_L2_integral a b]
    push_cast
    ring

lemma bottom_weightRT2_eq_integral (i : Fin 3) (a b : ℕ) :
    ((edgeBottomWeightRT2 i (monoExponent a b) : ℚ) : ℝ) =
      -(∫ t in (0 : ℝ)..1,
        if b = 0 then t ^ a * legendre2 i t else 0) := by
  fin_cases i
  · by_cases hb : b = 0
    · subst b
      simp [edgeBottomWeightRT2, monoExponent_0, monoExponent_1, legendre2]
    · simp [edgeBottomWeightRT2, monoExponent, hb]
  · by_cases hb : b = 0
    · subst b
      simp [edgeBottomWeightRT2, monoExponent_0, monoExponent_1, legendre2]
      exact (integral_t_pow_legendre1 a).symm
    · simp [edgeBottomWeightRT2, monoExponent, hb]
  · by_cases hb : b = 0
    · subst b
      simp [edgeBottomWeightRT2, monoExponent_0, monoExponent_1, legendre2]
      exact (bottom_edge_L2_integral a).symm
    · simp [edgeBottomWeightRT2, monoExponent, hb]

lemma left_weightRT2_eq_integral (i : Fin 3) (a b : ℕ) :
    ((edgeLeftWeightRT2 i (monoExponent a b) : ℚ) : ℝ) =
      -(∫ t in (0 : ℝ)..1,
        if a = 0 then (1 - t) ^ b * legendre2 i t else 0) := by
  fin_cases i
  · by_cases ha : a = 0
    · subst a
      simp [edgeLeftWeightRT2, monoExponent_0, monoExponent_1, legendre2]
      have h : (∫ t in (0 : ℝ)..1, (1 - t) ^ b) = 1 / ((b : ℝ) + 1) := by
        have h0 := diagonal_edge_L0_integral b 0
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
          Nat.cast_add, Nat.add_zero, Nat.cast_mul] at h0
        rw [h0]
        have hfac : Nat.factorial (b + 1) = (b + 1) * Nat.factorial b :=
          Nat.factorial_succ b
        rw [hfac]
        push_cast
        have hb : ((b : ℝ) + 1) ≠ 0 := by positivity
        have hfb : ((Nat.factorial b : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hb, hfb]
      simpa using h.symm
    · simp [edgeLeftWeightRT2, monoExponent, ha]
  · by_cases ha : a = 0
    · subst a
      simp [edgeLeftWeightRT2, monoExponent_0, monoExponent_1, legendre2]
      have h : (∫ t in (0 : ℝ)..1, (1 - t) ^ b * (2 * t - 1)) =
          -((b : ℝ) / (((b : ℝ) + 1) * ((b : ℝ) + 2))) := by
        have h0 := diagonal_edge_L1_integral b 0
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
          Nat.cast_add, Nat.add_zero, Nat.cast_mul] at h0
        rw [h0]
        have hfac : Nat.factorial (b + 2) = (b + 2) * (b + 1) * Nat.factorial b := by
          rw [show b + 2 = (b + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]
          ring
        rw [hfac]
        push_cast
        have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
        have hb2 : ((b : ℝ) + 2) ≠ 0 := by positivity
        have hfb : ((Nat.factorial b : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hb1, hb2, hfb]
        ring
      rw [h]
      ring
    · simp [edgeLeftWeightRT2, monoExponent, ha]
  · by_cases ha : a = 0
    · subst a
      simp [edgeLeftWeightRT2, monoExponent_0, monoExponent_1, legendre2]
      have h : (∫ t in (0 : ℝ)..1,
          (1 - t) ^ b * (6 * t ^ 2 - 6 * t + 1)) =
          (b : ℝ) * ((b : ℝ) - 1) /
            (((b : ℝ) + 1) * ((b : ℝ) + 2) * ((b : ℝ) + 3)) := by
        have h0 := diagonal_edge_L2_integral b 0
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
          Nat.cast_add, Nat.add_zero, Nat.cast_mul, Nat.cast_zero, zero_mul,
          zero_add, add_zero] at h0
        rw [h0]
        have hfac : Nat.factorial (b + 3) =
            (b + 3) * (b + 2) * (b + 1) * Nat.factorial b := by
          rw [show b + 3 = (b + 2) + 1 by omega, Nat.factorial_succ,
            show b + 2 = (b + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]
          ring
        rw [hfac]
        push_cast
        have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
        have hb2 : ((b : ℝ) + 2) ≠ 0 := by positivity
        have hb3 : ((b : ℝ) + 3) ≠ 0 := by positivity
        have hfb : ((Nat.factorial b : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hb1, hb2, hb3, hfb]
        ring
      rw [h]
    · simp [edgeLeftWeightRT2, monoExponent, ha]

noncomputable def interiorTest (i : Fin 3) (x y : ℝ) : ℝ :=
  if i = 0 then 1
  else if i = 1 then x
  else y

lemma interior_weightRT2_eq_integral (i : Fin 3) (a b : ℕ) :
    ((interiorWeightRT2 i (monoExponent a b) : ℚ) : ℝ) =
      ∫ x in (0 : ℝ)..1,
        ∫ y in (0 : ℝ)..(1 - x),
          x ^ a * y ^ b * interiorTest i x y := by
  fin_cases i
  · simp [interiorWeightRT2, monoExponent, interiorTest, monomialIntegral]
    have houter : (∫ x in (0 : ℝ)..1,
        x ^ a * ((1 - x) ^ (b + 1) / ((b : ℝ) + 1))) =
        ∫ x in (0 : ℝ)..1,
          ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b := by
      congr 1
      funext x
      rw [intervalIntegral.integral_const_mul, iterated_inner_integral]
    rw [houter, iterated_triangle_monomial a b]
    push_cast
    ring
  · simp [interiorWeightRT2, monoExponent, interiorTest]
    have houter : (∫ x in (0 : ℝ)..1,
        x ^ a * ((1 - x) ^ (b + 1) / ((b : ℝ) + 1)) * x) =
        ∫ x in (0 : ℝ)..1,
          ∫ y in (0 : ℝ)..(1 - x), x ^ (a + 1) * y ^ b := by
      congr 1
      funext x
      rw [show x ^ a * ((1 - x) ^ (b + 1) / ((b : ℝ) + 1)) * x =
          x ^ (a + 1) * ((1 - x) ^ (b + 1) / ((b : ℝ) + 1)) by ring]
      rw [intervalIntegral.integral_const_mul, iterated_inner_integral]
    rw [houter, iterated_triangle_monomial (a + 1) b]
    have hsum : a + 1 + b + 2 = a + b + 3 := by omega
    rw [hsum]
    push_cast
    ring
  · simp [interiorWeightRT2, monoExponent, interiorTest]
    have hcongr : (∫ x in (0 : ℝ)..1,
        ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b * y) =
        ∫ x in (0 : ℝ)..1,
          ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ (b + 1) := by
      congr 1
      funext x
      congr 1
      funext y
      ring
    rw [hcongr, iterated_triangle_monomial a (b + 1)]
    have hsum : a + (b + 1) + 2 = a + b + 3 := by omega
    rw [hsum]
    push_cast
    ring

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.diagonal_weightRT2_eq_integral
#print axioms HOFVM.PFRTTri.bottom_weightRT2_eq_integral
#print axioms HOFVM.PFRTTri.left_weightRT2_eq_integral
#print axioms HOFVM.PFRTTri.interior_weightRT2_eq_integral
