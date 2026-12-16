/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.LineRestriction
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# 三阶方向导的标度与范数界（L1.5 缺口 4）

把 segment 界里的三阶方向导常数 `C` 显式化为 `M·‖d‖³`：

* `dirDeriv_smul` / `dirDeriv2_smul` / `dirDeriv3_smul`：方向导对方向是 1/2/3 次齐次
  （标度关系核心，纯 fderiv 线性性）；
* `dirDeriv3_line_bound_of_smooth`：光滑性前提 `∀ d x, |dirDeriv3 f d x| ≤ M·‖d‖³`
  与边长 `‖d‖ ≤ h` 组合，给沿线段的三阶导界 `M·h³`。

由此 `C = M·h³`，`M` 为三阶导范数（光滑性常数），不依赖网格尺寸 `h`。全部 0 sorry。
-/

namespace HOFVM

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 方向导的齐次性 -/

/-- 一阶方向导对方向线性。 -/
theorem dirDeriv_smul (f : E → ℝ) (d x : E) (r : ℝ) :
    dirDeriv f (r • d) x = r * dirDeriv f d x := by
  unfold dirDeriv
  rw [map_smul, smul_eq_mul]

/-- 二阶方向导对方向二次齐次。 -/
theorem dirDeriv2_smul (f : E → ℝ) (d x : E) (r : ℝ) (hf : ContDiff ℝ 2 f) :
    dirDeriv2 f (r • d) x = r ^ 2 * dirDeriv2 f d x := by
  unfold dirDeriv2
  have hlin : dirDeriv f (r • d) = r • dirDeriv f d := by
    funext y
    exact dirDeriv_smul f d y r
  rw [hlin]
  have hdiff : DifferentiableAt ℝ (dirDeriv f d) x :=
    (differentiable_dirDeriv f d hf).differentiableAt
  rw [fderiv_const_smul hdiff r]
  calc
    (r • fderiv ℝ (dirDeriv f d) x) (r • d)
        = r • (fderiv ℝ (dirDeriv f d) x (r • d)) := by rfl
    _ = r • (r • (fderiv ℝ (dirDeriv f d) x d)) := by rw [map_smul]
    _ = r ^ 2 * (fderiv ℝ (dirDeriv f d) x d) := by
        ring

/-- 三阶方向导对方向三次齐次。 -/
theorem dirDeriv3_smul (f : E → ℝ) (d x : E) (r : ℝ) (hf : ContDiff ℝ 3 f) :
    dirDeriv3 f (r • d) x = r ^ 3 * dirDeriv3 f d x := by
  unfold dirDeriv3
  have hlin : dirDeriv2 f (r • d) = r ^ 2 • dirDeriv2 f d := by
    funext y
    exact dirDeriv2_smul f d y r (hf.of_le (by norm_num))
  rw [hlin]
  have hdiff : DifferentiableAt ℝ (dirDeriv2 f d) x :=
    (differentiable_dirDeriv2 f d hf).differentiableAt
  rw [fderiv_const_smul hdiff (r ^ 2)]
  calc
    (r ^ 2 • fderiv ℝ (dirDeriv2 f d) x) (r • d)
        = r ^ 2 • (fderiv ℝ (dirDeriv2 f d) x (r • d)) := by rfl
    _ = r ^ 2 • (r • (fderiv ℝ (dirDeriv2 f d) x d)) := by rw [map_smul]
    _ = r ^ 3 * (fderiv ℝ (dirDeriv2 f d) x d) := by
        ring

/-! ## 光滑性前提 → 线段三阶导界 -/

/-- **光滑性常数到线段界**：`|dirDeriv3 f d x| ≤ M·‖d‖³` 且 `‖d‖ ≤ h`（M、h 非负）
蕴含沿线段（t ∈ [0,1]）三阶导 `≤ M·h³`。 -/
theorem dirDeriv3_line_bound_of_smooth (f : E → ℝ) (M h : ℝ) (c d : E)
    (hM : ∀ d x, |dirDeriv3 f d x| ≤ M * ‖d‖ ^ 3) (hd : ‖d‖ ≤ h) (hM0 : 0 ≤ M) (hh : 0 ≤ h) :
    ∀ t ∈ uIcc (0 : ℝ) 1, |dirDeriv3 f d (c + t • d)| ≤ M * h ^ 3 := by
  intro t _
  have h1 := hM d (c + t • d)
  have hnorm : 0 ≤ ‖d‖ := norm_nonneg _
  have hcube : ‖d‖ ^ 3 ≤ h ^ 3 := by
    have hdiff : 0 ≤ h - ‖d‖ := by linarith
    have hq : 0 ≤ h ^ 2 + h * ‖d‖ + ‖d‖ ^ 2 := by
      nlinarith [sq_nonneg h, sq_nonneg ‖d‖, mul_nonneg hh hnorm]
    have hfact : (h - ‖d‖) * (h ^ 2 + h * ‖d‖ + ‖d‖ ^ 2) = h ^ 3 - ‖d‖ ^ 3 := by ring
    nlinarith [mul_nonneg hdiff hq, hfact]
  exact le_trans h1 (mul_le_mul_of_nonneg_left hcube hM0)

end HOFVM

#print axioms HOFVM.dirDeriv_smul
#print axioms HOFVM.dirDeriv2_smul
#print axioms HOFVM.dirDeriv3_smul
#print axioms HOFVM.dirDeriv3_line_bound_of_smooth
