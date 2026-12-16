/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Reference edge monomial integrals (bottom and left edges)

The reference bottom and left edges are parameterized by `t ∈ [0,1]`.  This
file proves the exact interval-integral formulas for the constant and linear
Legendre normal-moment weights used by the symbolic `RT_1` face moments.
The diagonal-edge beta integral and the 2D triangle measure identity are later
analytic obligations.
-/

namespace HOFVM.PFRTTri

open intervalIntegral
open scoped BigOperators

lemma integral_t_pow (a : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ a) = 1 / ((a : ℝ) + 1) := by
  rw [integral_pow]
  norm_num

lemma integral_t_pow_legendre1 (a : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ a * (2 * t - 1)) =
      (a : ℝ) / (((a : ℝ) + 1) * ((a : ℝ) + 2)) := by
  have h1 : (∫ t in (0 : ℝ)..1, t ^ a * (2 * t - 1)) =
      2 * (∫ t in (0 : ℝ)..1, t ^ (a + 1)) -
        (∫ t in (0 : ℝ)..1, t ^ a) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · congr 1
      ext t
      ring
    · exact (continuous_const.mul (continuous_id.pow (a + 1))).intervalIntegrable 0 1
    · exact (continuous_id.pow a).intervalIntegrable 0 1
  rw [h1, integral_pow, integral_pow]
  norm_num
  have h1' : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2' : ((a + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h1', h2']
  ring

lemma integral_t_pow_one_sub_two (b : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ b * (1 - 2 * t)) =
      -((b : ℝ) / (((b : ℝ) + 1) * ((b : ℝ) + 2))) := by
  have h := integral_t_pow_legendre1 b
  have hneg : (∫ t in (0 : ℝ)..1, t ^ b * (1 - 2 * t)) =
      -(∫ t in (0 : ℝ)..1, t ^ b * (2 * t - 1)) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    ext t
    ring
  rw [hneg, h]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.integral_t_pow
#print axioms HOFVM.PFRTTri.integral_t_pow_legendre1
#print axioms HOFVM.PFRTTri.integral_t_pow_one_sub_two
