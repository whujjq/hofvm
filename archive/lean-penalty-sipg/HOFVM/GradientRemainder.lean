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
open scoped Fin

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

/-- 泛化一阶链式（任意值域 F）：`(fderiv f(c+tξ))' = fderiv(fderiv f)(c+tξ)·ξ`。 -/
theorem fderiv_line_hasDeriv_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c ξ : E) (t : ℝ) (hfd_diff : Differentiable ℝ (fderiv ℝ f)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (c + s • ξ))
      ((fderiv ℝ (fderiv ℝ f) (c + t • ξ)) ξ) t := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (c + t • ξ)) (c + t • ξ) :=
    hfd_diff.differentiableAt.hasFDerivAt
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

/-! ## 二阶链式的范数界 -/

/-- 三阶 `fderiv` 与 `iteratedFDeriv 3` 逐点相等（外层导数在前）。 -/
lemma iteratedFDeriv_three_apply (f : E → ℝ) (x a b c : E) :
    iteratedFDeriv ℝ 3 f x ![a, b, c] = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c := by
  rw [iteratedFDeriv_succ_apply_right]
  rw [iteratedFDeriv_two_apply]
  simp [Fin.init_def]

/-- `‖g''(t)‖ ≤ ‖fderiv³ f (c+tξ)‖ · ‖ξ‖²`。 -/
theorem norm_fderiv_line_second_le (f : E → ℝ) (c ξ : E) (t : ℝ) (hf : ContDiff ℝ 3 f) :
    ‖deriv (fun s : ℝ => (fderiv ℝ (fderiv ℝ f) (c + s • ξ)) ξ) t‖
      ≤ ‖iteratedFDeriv ℝ 3 f (c + t • ξ)‖ * ‖ξ‖ ^ 2 := by
  have hd : deriv (fun s : ℝ => (fderiv ℝ (fderiv ℝ f) (c + s • ξ)) ξ) t
      = ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (c + t • ξ)).flip ξ) ξ :=
    (fderiv_line_hasDeriv2 f c ξ t hf).deriv
  rw [hd]
  have hval : ∀ e : E, ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (c + t • ξ)).flip ξ) ξ e
      = iteratedFDeriv ℝ 3 f (c + t • ξ) ![ξ, ξ, e] := by
    intro e
    rw [ContinuousLinearMap.flip_apply]
    rw [← iteratedFDeriv_three_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun e => ?_)
  rw [hval]
  have h := (iteratedFDeriv ℝ 3 f (c + t • ξ)).le_opNorm ![ξ, ξ, e]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  have h2 : ‖iteratedFDeriv ℝ 3 f (c + t • ξ)‖ * (‖ξ‖ * ‖ξ‖ * ‖e‖)
      = (‖iteratedFDeriv ℝ 3 f (c + t • ξ)‖ * ‖ξ‖ ^ 2) * ‖e‖ := by ring
  rw [h2] at h
  exact h

/-! ## 梯度 / Hessian 余项范数界 -/

/-- **梯度余项范数界**（δm 型，保守常数）：`‖∇f(x) − (∇f(c) + Hf(c)(x−c))‖ ≤ M·‖x−c‖²`。 -/
theorem gradient_remainder_le (f : E → ℝ) (c ξ : E) (M : ℝ) (hf : ContDiff ℝ 3 f)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (c + t • ξ)‖ ≤ M) :
    ‖fderiv ℝ f (c + ξ) - (fderiv ℝ f c + (fderiv ℝ (fderiv ℝ f) c) ξ)‖ ≤ M * ‖ξ‖ ^ 2 := by
  let g : ℝ → (E →L[ℝ] ℝ) := fun s => fderiv ℝ f (c + s • ξ)
  have hg2 : ContDiff ℝ 2 g := by
    dsimp [g]
    exact (hf.fderiv_right (m := 2) (by norm_num)).comp
      (contDiff_const.add (contDiff_id.smul_const ξ))
  have hC : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) y‖ ≤ M * ‖ξ‖ ^ 2 := by
    intro y hy
    have hbridge : iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) y = iteratedDeriv 2 g y :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
        (hg2.contDiffAt) (by simpa using hy)
    rw [hbridge]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderivg : deriv g = fun s : ℝ => (fderiv ℝ (fderiv ℝ f) (c + s • ξ)) ξ := by
      funext s
      exact (fderiv_line_hasDeriv f c ξ s (hf.of_le (by norm_num))).deriv
    rw [hderivg]
    exact le_trans (norm_fderiv_line_second_le f c ξ y hf)
      (mul_le_mul_of_nonneg_right (hM y hy) (sq_nonneg ‖ξ‖))
  have hmain := taylor_mean_remainder_bound (f := g) (a := (0 : ℝ)) (b := 1) (n := 1)
    (C := M * ‖ξ‖ ^ 2) (x := 1) (by norm_num) hg2.contDiffOn (by norm_num) hC
  have hexp : taylorWithinEval g 1 (Icc (0 : ℝ) 1) 0 1 =
      fderiv ℝ f c + (fderiv ℝ (fderiv ℝ f) c) ξ := by
    rw [show (1 : ℕ) = 0 + 1 from rfl]
    rw [taylorWithinEval_succ]
    rw [taylor_within_zero_eval]
    have hd : iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) 0 = (fderiv ℝ (fderiv ℝ f) c) ξ := by
      rw [iteratedDerivWithin_one]
      dsimp [g]
      have hderiv := fderiv_line_hasDeriv f c ξ (0 : ℝ) (hf.of_le (by norm_num))
      have hw := hderiv.hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)).uniqueDiffWithinAt (by norm_num))
      simpa [zero_smul, add_zero] using hw
    rw [hd]
    dsimp [g]
    rw [zero_smul, add_zero]
    norm_num
  rw [hexp] at hmain
  norm_num at hmain
  simpa [g, zero_smul, one_smul] using hmain

/-- `‖(Hf(c+tξ)·)'‖ ≤ ‖fderiv³ f (c+tξ)‖ · ‖ξ‖`（一层 partial apply 的范数界）。 -/
lemma norm_fderiv_line_first_le (f : E → ℝ) (c ξ : E) (t : ℝ) (hf : ContDiff ℝ 3 f) :
    ‖deriv (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ)) t‖
      ≤ ‖iteratedFDeriv ℝ 3 f (c + t • ξ)‖ * ‖ξ‖ := by
  have hd : deriv (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ)) t
      = (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (c + t • ξ)) ξ := by
    have hfd_diff : Differentiable ℝ (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
        |>.differentiable (by norm_num)
    exact (fderiv_line_hasDeriv_gen (fderiv ℝ f) c ξ t hfd_diff).deriv
  rw [hd]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun e => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [← iteratedFDeriv_three_apply]
  have h := (iteratedFDeriv ℝ 3 f (c + t • ξ)).le_opNorm ![ξ, e, v]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  have h2 : ‖iteratedFDeriv ℝ 3 f (c + t • ξ)‖ * (‖ξ‖ * ‖e‖ * ‖v‖)
      = (‖iteratedFDeriv ℝ 3 f (c + t • ξ)‖ * ‖ξ‖ * ‖e‖) * ‖v‖ := by ring
  rw [h2] at h
  exact h

/-- **Hessian 余项范数界**（δH 型）：`‖Hf(x) − Hf(c)‖ ≤ M·‖x−c‖`。 -/
theorem hessian_remainder_le (f : E → ℝ) (c ξ : E) (M : ℝ) (hf : ContDiff ℝ 3 f)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (c + t • ξ)‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ f) (c + ξ) - fderiv ℝ (fderiv ℝ f) c‖ ≤ M * ‖ξ‖ := by
  let g : ℝ → (E →L[ℝ] (E →L[ℝ] ℝ)) := fun s => fderiv ℝ (fderiv ℝ f) (c + s • ξ)
  have hg1 : ContDiff ℝ 1 g := by
    dsimp [g]
    have hL1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    exact hL1.comp (contDiff_const.add (contDiff_id.smul_const ξ))
  have hC : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) y‖ ≤ M * ‖ξ‖ := by
    intro y hy
    have hbridge : iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) y = iteratedDeriv 1 g y :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
        (hg1.contDiffAt) (by simpa using hy)
    rw [hbridge, iteratedDeriv_one]
    exact le_trans (norm_fderiv_line_first_le f c ξ y hf)
      (mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg ξ))
  have hmain := taylor_mean_remainder_bound (f := g) (a := (0 : ℝ)) (b := 1) (n := 0)
    (C := M * ‖ξ‖) (x := 1) (by norm_num) hg1.contDiffOn (by norm_num) hC
  rw [taylor_within_zero_eval] at hmain
  norm_num at hmain
  simpa [g, zero_smul, one_smul] using hmain

end HOFVM

#print axioms HOFVM.fderiv_line_hasDeriv
#print axioms HOFVM.fderiv_line_hasDeriv2
#print axioms HOFVM.iteratedFDeriv_three_apply
#print axioms HOFVM.norm_fderiv_line_second_le
#print axioms HOFVM.gradient_remainder_le
#print axioms HOFVM.norm_fderiv_line_first_le
#print axioms HOFVM.hessian_remainder_le
