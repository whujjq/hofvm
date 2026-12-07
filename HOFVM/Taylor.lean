/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# ℝ 层 Taylor 展开基础设施（L1.5 Bramble–Hilton 路线）

一元核心：显式 n = 1/2 Taylor 展开 + Lagrange 余项界。这是「分量余项界」
（`|δu| ≲ h³`、`|δm| ≲ h²`、`|δH| ≲ h`、`|δg| ≲ h²`）的分析层地基。

* `taylorWithinEval_one` / `taylorWithinEval_two`：一阶 / 二阶显式展开；
* `abs_taylor_remainder_le`：Lagrange 余项界（任意 n，全局 `ContDiff`）；
* `abs_taylor2_value_remainder_le`：值三阶余项界（δu 型，h³）；
* `abs_deriv_remainder_le`：一阶导二阶余项界（δm/δg 型，h²）；
* `abs_deriv2_remainder_le`：二阶导一阶余项界（δH 型，h）。

二元沿边/沿线段化归到一元后由本文件的界提供常数。全部 0 sorry。
-/

namespace HOFVM

open Set

/-! ## 显式 Taylor 展开 -/

/-- 一阶显式展开：`taylorWithinEval f 1 s x₀ x = f(x₀) + (x − x₀)·f'(x₀)`（within 导数）。 -/
theorem taylorWithinEval_one (f : ℝ → ℝ) (s : Set ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 1 s x₀ x = f x₀ + (x - x₀) * derivWithin f s x₀ := by
  conv_lhs => rw [show (1:ℕ) = 0 + 1 from rfl]
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one]
  simp [smul_eq_mul]

/-- 二阶显式展开（`iteratedDerivWithin 2` 形）。 -/
theorem taylorWithinEval_two (f : ℝ → ℝ) (s : Set ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 2 s x₀ x =
      f x₀ + (x - x₀) * derivWithin f s x₀
        + (x - x₀) ^ 2 * iteratedDerivWithin 2 f s x₀ / 2 := by
  conv_lhs => rw [show (2:ℕ) = 1 + 1 from rfl]
  rw [taylorWithinEval_succ, taylorWithinEval_one]
  simp [smul_eq_mul, Nat.factorial, div_eq_mul_inv]
  ring

/-! ## Lagrange 余项界 -/

/-- **一元 Taylor 余项界**（Lagrange 形）：`f ∈ C^{n+1}` 且 `|f^{(n+1)}| ≤ C` 于 `[x₀, x]`
蕴含 `|f(x) − Pₙ(f)(x₀, x)| ≤ C·|x−x₀|^{n+1}/(n+1)!`。 -/
theorem abs_taylor_remainder_le {f : ℝ → ℝ} {x x₀ C : ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1) f) (hC : ∀ y ∈ uIcc x₀ x, |iteratedDeriv (n + 1) f y| ≤ C) :
    |f x - taylorWithinEval f n (uIcc x₀ x) x₀ x| ≤
      C * |x - x₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  rcases eq_or_ne x₀ x with rfl | hx
  · have hL : f x₀ - taylorWithinEval f n (uIcc x₀ x₀) x₀ x₀ = 0 := by
      rw [taylorWithinEval_self, sub_self]
    have hR : C * |x₀ - x₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) = 0 := by
      rw [sub_self, abs_zero, zero_pow (show n + 1 ≠ 0 from by omega), mul_zero, zero_div]
    rw [hL, abs_zero, hR]
    all_goals exact le_rfl
  obtain ⟨x', hx', h⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv hx hf.contDiffOn
  rw [h]
  have hx'mem : x' ∈ uIcc x₀ x := uIoo_subset_uIcc_self hx'
  have h1 : |iteratedDeriv (n + 1) f x'| ≤ C := hC x' hx'mem
  have hfact : |((Nat.factorial (n + 1) : ℝ))| = (Nat.factorial (n + 1) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_div, abs_mul, abs_pow, hfact]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg _) _)

/-! ## 分量余项界的三具名界（δu / δm·δg / δH） -/

/-- **值三阶余项界**（δu 型）：
`|f(x) − (f(x₀) + f'(x₀)(x−x₀) + f''(x₀)(x−x₀)²/2)| ≤ C·|x−x₀|³/6`。 -/
theorem abs_taylor2_value_remainder_le {f : ℝ → ℝ} {x x₀ C : ℝ}
    (hf : ContDiff ℝ 3 f) (hC : ∀ y ∈ uIcc x₀ x, |iteratedDeriv 3 f y| ≤ C) :
    |f x - (f x₀ + (x - x₀) * deriv f x₀ + (x - x₀) ^ 2 * deriv (deriv f) x₀ / 2)| ≤
      C * |x - x₀| ^ 3 / 6 := by
  rcases eq_or_ne x₀ x with rfl | hx
  · simp [sub_self]
  have hgen := abs_taylor_remainder_le (n := 2) hf hC
  have hd1 : derivWithin f (uIcc x₀ x) x₀ = deriv f x₀ := by
    have h1 : iteratedDerivWithin 1 f (uIcc x₀ x) x₀ = iteratedDeriv 1 f x₀ :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        ((hf.of_le (by norm_num)).contDiffAt) (by simp)
    rw [iteratedDerivWithin_one, iteratedDeriv_one] at h1
    exact h1
  have hd2 : iteratedDerivWithin 2 f (uIcc x₀ x) x₀ = deriv (deriv f) x₀ := by
    have h2 : iteratedDerivWithin 2 f (uIcc x₀ x) x₀ = iteratedDeriv 2 f x₀ :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        ((hf.of_le (by norm_num)).contDiffAt) (by simp)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    exact h2
  have hexp : taylorWithinEval f 2 (uIcc x₀ x) x₀ x =
      f x₀ + (x - x₀) * deriv f x₀ + (x - x₀) ^ 2 * deriv (deriv f) x₀ / 2 := by
    rw [taylorWithinEval_two, hd1, hd2]
  rw [hexp] at hgen
  norm_num [Nat.factorial] at hgen
  exact hgen

/-- **一阶导二阶余项界**（δm/δg 型）：
`|f'(x) − (f'(x₀) + f''(x₀)(x−x₀))| ≤ C·(x−x₀)²/2`（平方与绝对值幂相等）。 -/
theorem abs_deriv_remainder_le {f : ℝ → ℝ} {x x₀ C : ℝ}
    (hf : ContDiff ℝ 3 f) (hC : ∀ y ∈ uIcc x₀ x, |iteratedDeriv 3 f y| ≤ C) :
    |deriv f x - (deriv f x₀ + (x - x₀) * deriv (deriv f) x₀)| ≤ C * (x - x₀) ^ 2 / 2 := by
  rcases eq_or_ne x₀ x with rfl | hx
  · simp [sub_self]
  have hg : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have hCg : ∀ y ∈ uIcc x₀ x, |iteratedDeriv 2 (deriv f) y| ≤ C := by
    intro y hy
    have key : iteratedDeriv 2 (deriv f) = iteratedDeriv 3 f :=
      (iteratedDeriv_succ' (f := f) (n := 2)).symm
    rw [key]
    exact hC y hy
  have hgen := abs_taylor_remainder_le (f := deriv f) (n := 1) hg hCg
  have hd : derivWithin (deriv f) (uIcc x₀ x) x₀ = deriv (deriv f) x₀ := by
    have h1 : iteratedDerivWithin 1 (deriv f) (uIcc x₀ x) x₀
        = iteratedDeriv 1 (deriv f) x₀ :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        ((hg.of_le (by norm_num)).contDiffAt) (by simp)
    rw [iteratedDerivWithin_one, iteratedDeriv_one] at h1
    exact h1
  have hexp : taylorWithinEval (deriv f) 1 (uIcc x₀ x) x₀ x =
      deriv f x₀ + (x - x₀) * deriv (deriv f) x₀ := by
    rw [taylorWithinEval_one, hd]
  rw [hexp] at hgen
  norm_num [Nat.factorial] at hgen
  exact hgen

/-- **二阶导一阶余项界**（δH 型）：`|f''(x) − f''(x₀)| ≤ C·|x−x₀|`。 -/
theorem abs_deriv2_remainder_le {f : ℝ → ℝ} {x x₀ C : ℝ}
    (hf : ContDiff ℝ 3 f) (hC : ∀ y ∈ uIcc x₀ x, |iteratedDeriv 3 f y| ≤ C) :
    |deriv (deriv f) x - deriv (deriv f) x₀| ≤ C * |x - x₀| := by
  have hg : ContDiff ℝ 1 (deriv (deriv f)) := hf.deriv'.deriv'
  have hCg : ∀ y ∈ uIcc x₀ x, |iteratedDeriv 1 (deriv (deriv f)) y| ≤ C := by
    intro y hy
    have key : iteratedDeriv 1 (deriv (deriv f)) = iteratedDeriv 3 f := by
      rw [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [key]
    exact hC y hy
  have hgen := abs_taylor_remainder_le (f := deriv (deriv f)) (n := 0) hg hCg
  rw [taylor_within_zero_eval] at hgen
  norm_num [Nat.factorial, pow_one] at hgen
  exact hgen

end HOFVM

#print axioms HOFVM.taylorWithinEval_one
#print axioms HOFVM.taylorWithinEval_two
#print axioms HOFVM.abs_taylor_remainder_le
#print axioms HOFVM.abs_taylor2_value_remainder_le
#print axioms HOFVM.abs_deriv_remainder_le
#print axioms HOFVM.abs_deriv2_remainder_le
