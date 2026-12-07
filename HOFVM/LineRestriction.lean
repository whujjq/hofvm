/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# 沿线段限制：二元 → 一元的链式化（L1.5 component-bounds）

对 `f : E → ℝ`（`E` 为实赋范空间，应用时取 `Fin 2 → ℝ`）与方向 `d`，
沿线段 `t ↦ c + t•d` 的限制 `g(t) = f(c + t•d)` 的各阶导数由**方向导数**给出：

* `dirDeriv f d x = fderiv f x d`（一阶方向导数，对应梯度·d）；
* `dirDeriv2` / `dirDeriv3`：迭代方向导数（对应 Hessian / 三阶张量作用于 d）。

主定理：把一元 Taylor 余项界（`HOFVM/Taylor.lean`）搬运到线段两端，
得到 **segment 级分量余项界**（t ∈ [0,1] 参数化，长度信息吸收进 `dirDeriv3` 的界 C）：

* `segment_value_remainder_le`：值三阶余项（δu 型）`|R| ≤ C/6`；
* `segment_grad_remainder_le`：一阶导二阶余项（δm/δg 型）`|R| ≤ C/2`；
* `segment_hess_remainder_le`：二阶导一阶余项（δH 型）`|R| ≤ C`。

全部 0 sorry。
-/

namespace HOFVM

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 方向导数 -/

/-- 一阶方向导数 `D_d f(x) = f'(x)(d)`。 -/
noncomputable def dirDeriv (f : E → ℝ) (d x : E) : ℝ := fderiv ℝ f x d

/-- 二阶方向导数 `D_d² f(x)`。 -/
noncomputable def dirDeriv2 (f : E → ℝ) (d x : E) : ℝ := fderiv ℝ (dirDeriv f d) x d

/-- 三阶方向导数 `D_d³ f(x)`。 -/
noncomputable def dirDeriv3 (f : E → ℝ) (d x : E) : ℝ := fderiv ℝ (dirDeriv2 f d) x d

/-! ## 方向导数的光滑性 -/

/-- `f ∈ C²` ⇒ 一阶方向导数场可微。 -/
theorem differentiable_dirDeriv (f : E → ℝ) (d : E) (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (dirDeriv f d) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (dirDeriv f d) := h1.clm_apply contDiff_const
  exact h2.differentiable (by norm_num)

/-- `f ∈ C³` ⇒ 二阶方向导数场可微。 -/
theorem differentiable_dirDeriv2 (f : E → ℝ) (d : E) (hf : ContDiff ℝ 3 f) :
    Differentiable ℝ (dirDeriv2 f d) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 2 (dirDeriv f d) := h1.clm_apply contDiff_const
  exact differentiable_dirDeriv (dirDeriv f d) d h2

/-! ## 线段限制的链式法则 -/

/-- 线段参数化映射光滑。 -/
theorem contDiff_line {n : ℕ∞} (f : E → ℝ) (hf : ContDiff ℝ n f) (c d : E) :
    ContDiff ℝ n (fun s : ℝ => f (c + s • d)) :=
  hf.comp (contDiff_const.add (contDiff_id.smul_const d))

/-- **一阶链式**：`(f(c+t•d))' = D_d f(c+t•d)`。 -/
theorem hasDerivAt_line (f : E → ℝ) (hf : Differentiable ℝ f) (c d : E) (t : ℝ) :
    HasDerivAt (fun s => f (c + s • d)) (dirDeriv f d (c + t • d)) t := by
  have h1 : HasDerivAt (fun s : ℝ => c + s • d) d t := by
    simpa using (((hasDerivAt_id' (𝕜 := ℝ) t).smul_const d).const_add c)
  exact (hf (c + t • d)).hasFDerivAt.comp_hasDerivAt t h1

/-- **二阶链式**：一阶方向导数场沿线段的导数 = 二阶方向导数。 -/
theorem hasDerivAt_line_dirDeriv (f : E → ℝ) (d : E) (hf : ContDiff ℝ 2 f) (c : E) (t : ℝ) :
    HasDerivAt (fun s => dirDeriv f d (c + s • d)) (dirDeriv2 f d (c + t • d)) t :=
  hasDerivAt_line (dirDeriv f d) (differentiable_dirDeriv f d hf) c d t

/-- **三阶链式**。 -/
theorem hasDerivAt_line_dirDeriv2 (f : E → ℝ) (d : E) (hf : ContDiff ℝ 3 f) (c : E) (t : ℝ) :
    HasDerivAt (fun s => dirDeriv2 f d (c + s • d)) (dirDeriv3 f d (c + t • d)) t :=
  hasDerivAt_line (dirDeriv2 f d) (differentiable_dirDeriv2 f d hf) c d t

/-! ## deriv 的显式等式 -/

/-- 线段限制的一阶导函数。 -/
theorem deriv_line (f : E → ℝ) (hf : Differentiable ℝ f) (c d : E) :
    deriv (fun s : ℝ => f (c + s • d)) = fun t => dirDeriv f d (c + t • d) :=
  funext fun t => (hasDerivAt_line f hf c d t).deriv

/-- 线段限制的二阶导函数。 -/
theorem deriv2_line (f : E → ℝ) (hf : ContDiff ℝ 2 f) (c d : E) :
    deriv (deriv (fun s : ℝ => f (c + s • d))) = fun t => dirDeriv2 f d (c + t • d) := by
  rw [deriv_line f (hf.differentiable (by norm_num)) c d]
  exact funext fun t => (hasDerivAt_line_dirDeriv f d hf c t).deriv

/-- 线段限制的三阶导函数。 -/
theorem deriv3_line (f : E → ℝ) (hf : ContDiff ℝ 3 f) (c d : E) :
    deriv (deriv (deriv (fun s : ℝ => f (c + s • d)))) = fun t => dirDeriv3 f d (c + t • d) := by
  rw [deriv2_line f (hf.of_le (by norm_num)) c d]
  exact funext fun t => (hasDerivAt_line_dirDeriv2 f d hf c t).deriv

/-- 三阶 iteratedDeriv 的显式形。 -/
theorem iteratedDeriv3_line (f : E → ℝ) (hf : ContDiff ℝ 3 f) (c d : E) :
    iteratedDeriv 3 (fun s : ℝ => f (c + s • d)) = fun t => dirDeriv3 f d (c + t • d) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv3_line f hf c d

/-! ## Segment 级分量余项界（t ∈ [0,1]） -/

/-- **值三阶余项界**（δu 型）：
`|f(c+d) − (f(c) + D_d f(c) + D_d²f(c)/2)| ≤ C/6`，
其中 `C` 为三阶方向导数沿线段的界。 -/
theorem segment_value_remainder_le {f : E → ℝ} {c d : E} {C : ℝ}
    (hf : ContDiff ℝ 3 f)
    (hC : ∀ t ∈ uIcc (0:ℝ) 1, |dirDeriv3 f d (c + t • d)| ≤ C) :
    |f (c + d) - (f c + dirDeriv f d c + dirDeriv2 f d c / 2)| ≤ C / 6 := by
  have hg : ContDiff ℝ 3 (fun s : ℝ => f (c + s • d)) := contDiff_line f hf c d
  have hCg : ∀ y ∈ uIcc (0:ℝ) 1, |iteratedDeriv 3 (fun s : ℝ => f (c + s • d)) y| ≤ C := by
    intro y hy
    rw [iteratedDeriv3_line f hf c d]
    exact hC y hy
  have h := abs_taylor2_value_remainder_le hg hCg
  rw [deriv2_line f (hf.of_le (by norm_num)) c d,
    deriv_line f (hf.differentiable (by norm_num)) c d] at h
  norm_num [one_smul, zero_smul] at h
  convert h using 1 <;> ring

/-- **一阶导二阶余项界**（δm/δg 型）：
`|D_d f(c+d) − (D_d f(c) + D_d²f(c))| ≤ C/2`。 -/
theorem segment_grad_remainder_le {f : E → ℝ} {c d : E} {C : ℝ}
    (hf : ContDiff ℝ 3 f)
    (hC : ∀ t ∈ uIcc (0:ℝ) 1, |dirDeriv3 f d (c + t • d)| ≤ C) :
    |dirDeriv f d (c + d) - (dirDeriv f d c + dirDeriv2 f d c)| ≤ C / 2 := by
  have hg : ContDiff ℝ 3 (fun s : ℝ => f (c + s • d)) := contDiff_line f hf c d
  have hCg : ∀ y ∈ uIcc (0:ℝ) 1, |iteratedDeriv 3 (fun s : ℝ => f (c + s • d)) y| ≤ C := by
    intro y hy
    rw [iteratedDeriv3_line f hf c d]
    exact hC y hy
  have h := abs_deriv_remainder_le hg hCg
  rw [deriv2_line f (hf.of_le (by norm_num)) c d,
    deriv_line f (hf.differentiable (by norm_num)) c d] at h
  norm_num [one_smul, zero_smul] at h
  convert h using 1 <;> ring

/-- **二阶导一阶余项界**（δH 型）：`|D_d² f(c+d) − D_d² f(c)| ≤ C`。 -/
theorem segment_hess_remainder_le {f : E → ℝ} {c d : E} {C : ℝ}
    (hf : ContDiff ℝ 3 f)
    (hC : ∀ t ∈ uIcc (0:ℝ) 1, |dirDeriv3 f d (c + t • d)| ≤ C) :
    |dirDeriv2 f d (c + d) - dirDeriv2 f d c| ≤ C := by
  have hg : ContDiff ℝ 3 (fun s : ℝ => f (c + s • d)) := contDiff_line f hf c d
  have hCg : ∀ y ∈ uIcc (0:ℝ) 1, |iteratedDeriv 3 (fun s : ℝ => f (c + s • d)) y| ≤ C := by
    intro y hy
    rw [iteratedDeriv3_line f hf c d]
    exact hC y hy
  have h := abs_deriv2_remainder_le hg hCg
  rw [deriv2_line f (hf.of_le (by norm_num)) c d] at h
  norm_num [one_smul, zero_smul] at h
  convert h using 1 <;> ring

end HOFVM

#print axioms HOFVM.hasDerivAt_line
#print axioms HOFVM.deriv3_line
#print axioms HOFVM.segment_value_remainder_le
#print axioms HOFVM.segment_grad_remainder_le
#print axioms HOFVM.segment_hess_remainder_le
