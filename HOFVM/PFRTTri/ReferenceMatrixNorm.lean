/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Elementary 2×2 matrix norm estimate

A Frobenius-norm-squared bound for the Euclidean square norm of `J.mulVec x`.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def matrixNormSq2 (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  J 0 0 ^ 2 + J 0 1 ^ 2 + J 1 0 ^ 2 + J 1 1 ^ 2

lemma cauchy_row_two_sq (a b x y : ℝ) :
    (a * x + b * y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (a * y - b * x)]

theorem matrixNormSq2_mulVec_sq_le
    (J : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    ∑ j : Fin 2, (J.mulVec x j) ^ 2
      ≤ matrixNormSq2 J * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [Fin.sum_univ_two]
  have h0 := cauchy_row_two_sq (J 0 0) (J 0 1) (x 0) (x 1)
  have h1 := cauchy_row_two_sq (J 1 0) (J 1 1) (x 0) (x 1)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrixNormSq2]
  nlinarith [h0, h1]

lemma abs_mul_one_div_sq_eq_one_div_abs (d : ℝ) (hd : d ≠ 0) :
    |d| * (1 / d ^ 2) = 1 / |d| := by
  field_simp [hd, abs_ne_zero.mpr hd]
  rw [sq_abs]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.matrixNormSq2_mulVec_sq_le
#print axioms HOFVM.PFRTTri.abs_mul_one_div_sq_eq_one_div_abs
