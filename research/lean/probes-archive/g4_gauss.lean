import Mathlib

open scoped Interval
open intervalIntegral

noncomputable section

/-! # Exactness of 3-point Gauss–Legendre quadrature on [-1, 1]

The three-point Gauss–Legendre rule uses nodes `-√(3/5)`, `0`, `√(3/5)` with weights
`5/9`, `8/9`, `5/9`. Here we prove it is exact for every polynomial of degree at most 5,
i.e. `∫ x in -1..1, p x = gauss3 p` for any `p` with coefficients `Fin 6 → ℝ`.
-/

/-- The positive Gauss–Legendre node `√(3/5)`. -/
def gaussNode : ℝ := Real.sqrt (3 / 5)

/-- `gaussNode ^ 2 = 3 / 5`. -/
lemma gaussNode_sq : gaussNode ^ 2 = (3 / 5 : ℝ) := by
  rw [gaussNode]
  exact Real.sq_sqrt (by norm_num)

/-- `gaussNode ^ 4 = 9 / 25`. -/
lemma gaussNode_pow_four : gaussNode ^ 4 = (9 / 25 : ℝ) := by
  calc
    gaussNode ^ 4 = (gaussNode ^ 2) ^ 2 := by ring
    _ = ((3 / 5 : ℝ)) ^ 2 := by rw [gaussNode_sq]
    _ = (9 / 25 : ℝ) := by norm_num

/-- Three-point Gauss–Legendre quadrature on [-1, 1]. -/
def gauss3 (f : ℝ → ℝ) : ℝ :=
  (5 / 9 : ℝ) * f (-gaussNode) + (8 / 9 : ℝ) * f 0 + (5 / 9 : ℝ) * f gaussNode

/-- Evaluation of a polynomial with coefficients `Fin 6 → ℝ` (degree at most 5). -/
def polyAt (c : Fin 6 → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 6, c i * x ^ (i : ℕ)

/-- The Gauss rule is exact on each monomial `x ↦ x ^ n` for `n = 0, …, 5`. -/
lemma gauss3_monomial (n : Fin 6) :
    ∫ x in (-1 : ℝ)..1, x ^ (n : ℕ) = gauss3 (fun x => x ^ (n : ℕ)) := by
  fin_cases n <;> norm_num [gauss3, gaussNode_sq, gaussNode_pow_four] <;> ring

/-- The Gauss rule is exact on every polynomial of degree at most 5. -/
theorem gauss3_exact (c : Fin 6 → ℝ) :
    ∫ x in (-1 : ℝ)..1, polyAt c x = gauss3 (polyAt c) := by
  simp only [polyAt, gauss3]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [gauss3_monomial i]
    simp only [gauss3]
    ring
  · intro i hi
    exact (continuous_const.mul (continuous_id.pow (i : ℕ))).intervalIntegrable (-1 : ℝ) 1

end
