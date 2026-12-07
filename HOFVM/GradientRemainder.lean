/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.LineRestriction
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# 梯度限制的链式法则（L1.5 缺口 1 分析地基 · 第一块）

把 fluxDefect 所需的**分量余项**（δm = O(h²)、δH = O(h)）以**向量值范数**形式给出
（路线 a，保持抽象赋范空间 E，避免坐标基）。本文件先落地链式法则：

* `fderiv_line_hasDeriv`：梯度限制 `g(t) = ∇f(c+tξ)` 的一阶链式 `g'(t) = Hf(c+tξ)·ξ`；
* `fderiv_line_hasDeriv2`：二阶链式 `g''(t) = fderiv³ f (c+tξ)·(ξ,ξ)`（`.flip ξ ξ` 形）。

全部 0 sorry。

## 已知障碍（诚实记录，待后续）

梯度 / Hessian **余项范数界**（`gradient_remainder_le`、`hessian_remainder_le`）的完整
形式化被 Mathlib 的一个类型类缺口卡住：`fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x` 是三重
`ContinuousLinearMap`（`E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ`），而该类型的 `Norm` 实例**不存在**
（`#check (inferInstance : Norm (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))` 报 synthInstanceFailed，
加 `CompleteSpace E` 亦然）。因此 `‖fderiv³ f x‖` 无法表述。

**出路**：改用 `iteratedFDeriv ℝ 3 f x`（`ContinuousMultilinearMap`，有 `opNorm` 与
`le_opNorm_mul_pow_of_le`），经由 `iteratedFDeriv_succ_apply_left` 与 curry 等距把
`g''(t) = fun e ↦ iteratedFDeriv 3 f (c+tξ) ![ξ, ξ, e]` 写出，再对 partial apply 取范数。
这是标准分析引理（向量值 Taylor 定理）的 Lean 化，本文件的两条链式法则是其前置。
-/

namespace HOFVM

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 一阶链式：`(∇f(c+tξ))' = Hf(c+tξ)·ξ`。 -/
theorem fderiv_line_hasDeriv (f : E → ℝ) (c ξ : E) (t : ℝ) (hf : ContDiff ℝ 2 f) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (c + s • ξ))
      ((fderiv ℝ (fderiv ℝ f) (c + t • ξ)) ξ) t := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (c + t • ξ)) (c + t • ξ) := by
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => c + s • ξ) ξ t := by
    simpa using (((hasDerivAt_id' (𝕜 := ℝ) t).smul_const ξ).const_add c)
  exact HasFDerivAt.comp_hasDerivAt t hfd hline

/-- 二阶链式：`(Hf(c+tξ)·ξ)' = fderiv³ f (c+tξ)·(ξ,ξ)`。 -/
theorem fderiv_line_hasDeriv2 (f : E → ℝ) (c ξ : E) (t : ℝ) (hf : ContDiff ℝ 3 f) :
    HasDerivAt (fun s : ℝ => (fderiv ℝ (fderiv ℝ f) (c + s • ξ)) ξ)
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (c + t • ξ)).flip ξ) ξ) t := by
  let L : E → (E →L[ℝ] (E →L[ℝ] ℝ)) := fderiv ℝ (fderiv ℝ f)
  have hL : HasFDerivAt L (fderiv ℝ L (c + t • ξ)) (c + t • ξ) := by
    dsimp [L]
    have hdiff : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    exact (hdiff.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hu : HasFDerivAt (fun _ : E => ξ) (0 : E →L[ℝ] E) (c + t • ξ) :=
    hasFDerivAt_const ξ (c + t • ξ)
  have hclm : HasFDerivAt (fun y : E => (L y) ξ)
      ((fderiv ℝ L (c + t • ξ)).flip ξ) (c + t • ξ) := by
    have := hL.clm_apply hu
    simpa [ContinuousLinearMap.comp_zero, add_zero] using this
  have hline : HasDerivAt (fun s : ℝ => c + s • ξ) ξ t := by
    simpa using (((hasDerivAt_id' (𝕜 := ℝ) t).smul_const ξ).const_add c)
  exact HasFDerivAt.comp_hasDerivAt t hclm hline

end HOFVM

#print axioms HOFVM.fderiv_line_hasDeriv
#print axioms HOFVM.fderiv_line_hasDeriv2
