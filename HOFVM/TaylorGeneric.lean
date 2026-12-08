/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
探针：局部重构余项的泛型 k 阶分析（只写 /tmp，不改 HOFVM/ 正式文件）
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.LineRestriction
import HOFVM.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs


namespace HOFVM

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. 一元泛型预备 -/

/-- 迭代导数的合成：`m` 阶导数作用在 `j` 阶导数上 = `m+j` 阶导数。 -/
theorem iteratedDeriv_iteratedDeriv (m j : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv m (iteratedDeriv j f) = iteratedDeriv (m + j) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

/-- `f ∈ C^{n+j}` ⇒ `f^{(j)} ∈ C^n`（一元）。 -/
theorem contDiff_iteratedDeriv_of {f : ℝ → ℝ} {n j : ℕ} (hf : ContDiff ℝ ((n + j : ℕ)) f) :
    ContDiff ℝ (n : ℕ) (iteratedDeriv j f) := by
  induction j generalizing n with
  | zero => rw [iteratedDeriv_zero]; exact hf
  | succ j ih =>
    have h1 : ContDiff ℝ ((n + 1 : ℕ)) (iteratedDeriv j f) := by
      have heq : n + (j + 1) = n + 1 + j := by omega
      rw [heq] at hf
      exact ih (n := n + 1) hf
    have h1' : ContDiff ℝ (((n : ℕ) : ℕ∞ω) + 1) (iteratedDeriv j f) := by
      have hcast : ((n + 1 : ℕ) : ℕ∞ω) = ((n : ℕ) : ℕ∞ω) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [← hcast]
      exact h1
    rw [iteratedDeriv_succ]
    exact h1'.deriv'

/-! ## 2. ℝ 层泛型 (k, j) 余项族（multi-index 沿线形式）-/

/-- **泛型 k 阶分量余项界**（sharp 阶乘常数）：`f ∈ C^{k+1}`、`j ≤ k`、`|ξ| ≤ h`、
`|f^{(k+1)}| ≤ M` 于 `[c, c+ξ]` 蕴含
`|δ_j| = |f^{(j)}(c+ξ) − P_{k−j}(f^{(j)};c,ξ)| ≤ M·h^{k+1−j}/(k+1−j)!`。

`j = 0` 值余项 δu；`j = 1` 一阶矩 δm；`j = 2` 二阶矩 δH；`j = 3` 三阶矩 δT。 -/
theorem abs_taylor_component_remainder_le {f : ℝ → ℝ} {c ξ M h : ℝ} {k j : ℕ}
    (hf : ContDiff ℝ ((k + 1 : ℕ)) f) (hj : j ≤ k) (_hh : 0 ≤ h) (hξ : |ξ| ≤ h)
    (hM : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv (k + 1) f y| ≤ M) :
    |iteratedDeriv j f (c + ξ) -
        taylorWithinEval (iteratedDeriv j f) (k - j) (uIcc c (c + ξ)) c (c + ξ)|
      ≤ M * h ^ (k - j + 1) / (Nat.factorial (k - j + 1) : ℝ) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM c (left_mem_uIcc (a := c) (b := c + ξ)))
  have hf2 : ContDiff ℝ (((k - j + 1) + j : ℕ)) f := by
    have hkey : k + 1 = (k - j + 1) + j := by omega
    rw [← hkey]
    exact hf
  have hgf : ContDiff ℝ ((k - j + 1 : ℕ)) (iteratedDeriv j f) :=
    contDiff_iteratedDeriv_of (n := k - j + 1) (j := j) (f := f) hf2
  have hC : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv (k - j + 1) (iteratedDeriv j f) y| ≤ M := by
    intro y hy
    have hcomp : (k - j + 1 : ℕ) + j = k + 1 := by omega
    rw [iteratedDeriv_iteratedDeriv, hcomp]
    exact hM y hy
  have hgf' : ContDiff ℝ (((k - j : ℕ) : ℕ∞ω) + 1) (fun x => iteratedDeriv j f x) := by
    have hcast : ((k - j + 1 : ℕ) : ℕ∞ω) = ((k - j : ℕ) : ℕ∞ω) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [← hcast]
    exact hgf
  have hgen := abs_taylor_remainder_le (f := fun x => iteratedDeriv j f x) (x := c + ξ) (x₀ := c)
    (n := k - j) (C := M) hgf' hC
  have hpow : |c + ξ - c| ^ (k - j + 1) ≤ h ^ (k - j + 1) := by
    rw [add_sub_cancel_left]
    exact pow_le_pow_left₀ (abs_nonneg _) hξ _
  have hle : M * |c + ξ - c| ^ (k - j + 1) / (Nat.factorial (k - j + 1) : ℝ)
      ≤ M * h ^ (k - j + 1) / (Nat.factorial (k - j + 1) : ℝ) := by
    gcongr
  exact le_trans hgen hle

/-- 保守形式（去阶乘）：`|δ_j| ≤ M·h^{k+1−j}`（`h ≥ 0` 时阶乘 ≥ 1 直接丢掉）。 -/
theorem abs_taylor_component_remainder_le_nofact {f : ℝ → ℝ} {c ξ M h : ℝ} {k j : ℕ}
    (hf : ContDiff ℝ ((k + 1 : ℕ)) f) (hj : j ≤ k) (hh : 0 ≤ h) (hξ : |ξ| ≤ h)
    (hM : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv (k + 1) f y| ≤ M) :
    |iteratedDeriv j f (c + ξ) -
        taylorWithinEval (iteratedDeriv j f) (k - j) (uIcc c (c + ξ)) c (c + ξ)|
      ≤ M * h ^ (k - j + 1) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM c (left_mem_uIcc (a := c) (b := c + ξ)))
  have h1 := abs_taylor_component_remainder_le hf hj hh hξ hM
  have hfact : (1 : ℝ) ≤ (Nat.factorial (k - j + 1) : ℝ) := by
    norm_cast
    exact Nat.one_le_of_lt (Nat.factorial_pos _)
  have hdiv : M * h ^ (k - j + 1) / (Nat.factorial (k - j + 1) : ℝ) ≤ M * h ^ (k - j + 1) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial (k - j + 1) : ℝ))]
    exact le_mul_of_one_le_right (mul_nonneg hM0 (pow_nonneg hh _)) hfact
  exact le_trans h1 hdiv

/-! ## 3. 泛型桥接引理 -/

/-- **泛型线限制桥**（`deriv3_line` / `iteratedFDeriv_three_apply` 的任意阶版）：
`(f(c+tξ))^{(j)} = D^j f(c+tξ)[ξ^j]`，只需 `f ∈ C^j`（比归纳所需低一阶）。 -/
theorem iteratedDeriv_line_eq (f : E → ℝ) (c ξ : E) :
    ∀ (j : ℕ) (t : ℝ), ContDiff ℝ ((j : ℕ)) f →
      iteratedDeriv j (fun s : ℝ => f (c + s • ξ)) t
        = iteratedFDeriv ℝ j f (c + t • ξ) (fun _ => ξ) := by
  intro j
  induction j with
  | zero =>
    intro t hf
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro t hf
    rw [iteratedDeriv_succ]
    have hcd : ContDiff ℝ ((j : ℕ)) f := hf.of_le (by norm_num)
    rw [funext fun s => ih s hcd]
    have hsm : ContDiff ℝ 1 (iteratedFDeriv ℝ j f) := by
      refine ContDiff.iteratedFDeriv_right' (m := (1 : ℕ∞ω)) (i := j) (f := f) ?_
      have hcast : ((j + 1 : ℕ) : ℕ∞ω) = ((j : ℕ) : ℕ∞ω) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast] at hf
      rw [add_comm]
      exact hf
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (c + t • ξ) :=
      (hsm.differentiable (by norm_num)).differentiableAt
    have hG : DifferentiableAt ℝ (fun y => iteratedFDeriv ℝ j f y (fun _ : Fin j => ξ))
        (c + t • ξ) := hdiff.continuousMultilinear_apply_const (fun _ : Fin j => ξ)
    have hline : HasDerivAt (fun s : ℝ => c + s • ξ) ξ t := by
      simpa using (((hasDerivAt_id' (𝕜 := ℝ) t).smul_const ξ).const_add c)
    have hcomp : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (c + s • ξ) (fun _ => ξ))
        (fderiv ℝ (fun y => iteratedFDeriv ℝ j f y (fun _ => ξ)) (c + t • ξ) ξ) t := by
      exact hG.hasFDerivAt.comp_hasDerivAt t hline
    have hderiv : deriv (fun s : ℝ => iteratedFDeriv ℝ j f (c + s • ξ) (fun _ => ξ)) t
        = fderiv ℝ (fun y => iteratedFDeriv ℝ j f y (fun _ => ξ)) (c + t • ξ) ξ := hcomp.deriv
    rw [hderiv]
    have key := DifferentiableAt.iteratedFDeriv_succ_apply_left' (n := j) (f := f)
      (x := c + t • ξ) hdiff (m := fun _ : Fin (j + 1) => ξ)
    rw [show (Fin.tail fun _ : Fin (j + 1) => ξ) = fun _ : Fin j => ξ from rfl] at key
    exact key.symm

/-- Taylor 多项式与常向量 CLM 作用交换：`P_n(g)·u = P_n(g·u)`（需 `UniqueDiffOn`）。 -/
lemma taylorWithinEval_clm_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (g : ℝ → (F →L[ℝ] G)) (s : Set ℝ) (x₀ x : ℝ) (u : F)
    (hs : UniqueDiffOn ℝ s) (hx : x₀ ∈ s) :
    ∀ (n : ℕ), ContDiff ℝ n g →
      (taylorWithinEval g n s x₀ x) u = taylorWithinEval (fun t => g t u) n s x₀ x := by
  intro n
  induction n with
  | zero =>
    intro hg
    simp
  | succ n ih =>
    intro hg
    have hds : iteratedDerivWithin (n + 1) (fun t => g t u) s x₀
        = (iteratedDerivWithin (n + 1) g s x₀) u := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact iteratedFDerivWithin_clm_apply_const_apply hs hg.contDiffOn le_rfl hx
    rw [taylorWithinEval_succ, taylorWithinEval_succ]
    have hrec : (taylorWithinEval g n s x₀ x) u = taylorWithinEval (fun t => g t u) n s x₀ x :=
      ih (hg.of_le (by norm_num))
    simp only [add_apply, smul_apply]
    rw [hrec, hds]

/-! ## 4. E 层泛型 k 分量余项（δu / δm / δH）-/

/-- `uIcc 0 1 = Icc 0 1`。 -/
lemma uIcc_zero_one : uIcc (0:ℝ) 1 = Icc (0:ℝ) 1 := uIcc_of_le (by norm_num)

/-- **值余项（δu 型，E 层泛型 k）**：`f ∈ C^{k+1}`、`‖ξ‖ ≤ h`、沿线 `‖D^{k+1}f‖ ≤ M` ⇒
`‖f(c+ξ) − P_k(f;c,ξ)‖ ≤ M·h^{k+1}/(k+1)!`，其中
`P_k(f;c,ξ) = taylorWithinEval (fun s => f(c+s•ξ)) k [0,1] 0 1 = Σ_{j≤k} D^j f(c)[ξ^j]/j!`。 -/
theorem value_remainder_le (f : E → ℝ) (c ξ : E) {k : ℕ} {M h : ℝ}
    (hf : ContDiff ℝ ((k + 1 : ℕ)) f) (_hh : 0 ≤ h) (hξ : ‖ξ‖ ≤ h)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (k + 1) f (c + t • ξ)‖ ≤ M) :
    ‖f (c + ξ) - taylorWithinEval (fun s : ℝ => f (c + s • ξ)) k (Icc (0:ℝ) 1) 0 1‖
      ≤ M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
  have hlineC : ∀ y ∈ uIcc (0:ℝ) 1,
      |iteratedDeriv (k + 1) (fun s : ℝ => f (c + s • ξ)) y| ≤ M * ‖ξ‖ ^ (k + 1) := by
    intro y hy
    have hbr : iteratedDeriv (k + 1) (fun s : ℝ => f (c + s • ξ)) y
        = iteratedFDeriv ℝ (k + 1) f (c + y • ξ) (fun _ : Fin (k + 1) => ξ) :=
      iteratedDeriv_line_eq f c ξ (k + 1) y hf
    rw [hbr, ← Real.norm_eq_abs]
    have hle := (iteratedFDeriv ℝ (k + 1) f (c + y • ξ)).le_opNorm (fun _ : Fin (k + 1) => ξ)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    exact le_trans hle
      (mul_le_mul_of_nonneg_right (hM y (by rwa [uIcc_zero_one] at hy))
        (pow_nonneg (norm_nonneg _) _))
  have hgen' : |f (c + ξ) - taylorWithinEval (fun s : ℝ => f (c + s • ξ)) k (Icc (0:ℝ) 1) 0 1|
      ≤ M * ‖ξ‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
    have hgen := abs_taylor_component_remainder_le (f := fun s : ℝ => f (c + s • ξ))
      (c := 0) (ξ := 1) (h := 1) (M := M * ‖ξ‖ ^ (k + 1)) (k := k) (j := 0)
      (hf.fun_comp (contDiff_const.add (contDiff_id.smul_const ξ))) (by norm_num)
      (by norm_num) (by norm_num)
      (by intro y hy; rw [zero_add] at hy; exact hlineC y hy)
    simp only [iteratedDeriv_zero, zero_add, one_smul, Nat.sub_zero, one_pow, mul_one,
      uIcc_zero_one] at hgen
    exact hgen
  have hpow : ‖ξ‖ ^ (k + 1) ≤ h ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hξ _
  have hfin : M * ‖ξ‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
      ≤ M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by gcongr
  rw [Real.norm_eq_abs]
  exact le_trans hgen' hfin

/-- **梯度余项（δm 型，E 层泛型 k）**：`k ≥ 1` ⇒
`‖∇f(c+ξ) − P_{k−1}(∇f;c,ξ)‖ ≤ M·h^k/k!`（sharp；P2 版 `gradient_remainder_le` 常数保守 k! 倍）。 -/
theorem gradient_remainder_generic_le (f : E → ℝ) (c ξ : E) {k : ℕ} {M h : ℝ}
    (hf : ContDiff ℝ ((k + 1 : ℕ)) f) (hk : 1 ≤ k) (_hh : 0 ≤ h) (hξ : ‖ξ‖ ≤ h)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (k + 1) f (c + t • ξ)‖ ≤ M) :
    ‖fderiv ℝ f (c + ξ) -
        taylorWithinEval (fun s : ℝ => fderiv ℝ f (c + s • ξ)) (k - 1) (Icc (0:ℝ) 1) 0 1‖
      ≤ M * h ^ k / (Nat.factorial k : ℝ) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
  have hfd1 : ContDiff ℝ ((k : ℕ)) (fderiv ℝ f) := by
    have hcast : ((k + 1 : ℕ) : ℕ∞ω) = ((k : ℕ) : ℕ∞ω) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    refine ContDiff.fderiv_right hf ?_
    rw [hcast]
  have hkey : ∀ e : E, ‖(fderiv ℝ f (c + ξ) -
        taylorWithinEval (fun s : ℝ => fderiv ℝ f (c + s • ξ)) (k - 1) (Icc (0:ℝ) 1) 0 1) e‖
      ≤ (M * ‖ξ‖ ^ k / (Nat.factorial k : ℝ)) * ‖e‖ := by
    intro e
    have hCe : ContDiff ℝ ((k : ℕ)) (fun y => fderiv ℝ f y e) := hfd1.clm_apply contDiff_const
    have hCeline : ContDiff ℝ ((k : ℕ)) (fun s : ℝ => fderiv ℝ f (c + s • ξ) e) :=
      hCe.fun_comp (contDiff_const.add (contDiff_id.smul_const ξ))
    have hpsi : ∀ y ∈ uIcc (0:ℝ) 1,
        |iteratedDeriv k (fun s : ℝ => fderiv ℝ f (c + s • ξ) e) y| ≤ M * ‖ξ‖ ^ k * ‖e‖ := by
      intro y hy
      have hbr : iteratedDeriv k (fun s : ℝ => fderiv ℝ f (c + s • ξ) e) y
          = iteratedFDeriv ℝ k (fun y => fderiv ℝ f y e) (c + y • ξ) (fun _ : Fin k => ξ) :=
        iteratedDeriv_line_eq (fun y => fderiv ℝ f y e) c ξ k y hCe
      rw [hbr]
      have hcomm : iteratedFDeriv ℝ k (fun y => fderiv ℝ f y e) (c + y • ξ) (fun _ : Fin k => ξ)
          = (iteratedFDeriv ℝ k (fderiv ℝ f) (c + y • ξ)) (fun _ : Fin k => ξ) e :=
        iteratedFDeriv_clm_apply_const_apply hfd1 le_rfl
      rw [hcomm, ← Real.norm_eq_abs]
      have hle1 : ‖(iteratedFDeriv ℝ k (fderiv ℝ f) (c + y • ξ)) (fun _ : Fin k => ξ) e‖
          ≤ ‖(iteratedFDeriv ℝ k (fderiv ℝ f) (c + y • ξ)) (fun _ : Fin k => ξ)‖ * ‖e‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hle2 : ‖(iteratedFDeriv ℝ k (fderiv ℝ f) (c + y • ξ)) (fun _ : Fin k => ξ)‖
          ≤ ‖iteratedFDeriv ℝ k (fderiv ℝ f) (c + y • ξ)‖ * ‖ξ‖ ^ k := by
        have h := (iteratedFDeriv ℝ k (fderiv ℝ f) (c + y • ξ)).le_opNorm (fun _ : Fin k => ξ)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        exact h
      have hM' : ‖iteratedFDeriv ℝ k (fderiv ℝ f) (c + y • ξ)‖ ≤ M := by
        rw [norm_iteratedFDeriv_fderiv]
        exact hM y (by rwa [uIcc_zero_one] at hy)
      calc ‖(iteratedFDeriv ℝ k (fderiv ℝ f) (c + y • ξ)) (fun _ : Fin k => ξ) e‖
          ≤ ‖(iteratedFDeriv ℝ k (fderiv ℝ f) (c + y • ξ)) (fun _ : Fin k => ξ)‖ * ‖e‖ := hle1
        _ ≤ (‖iteratedFDeriv ℝ k (fderiv ℝ f) (c + y • ξ)‖ * ‖ξ‖ ^ k) * ‖e‖ :=
          mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
        _ ≤ (M * ‖ξ‖ ^ k) * ‖e‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hM' (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
    have hkl : (k - 1) + 1 = k := by omega
    have hgen := abs_taylor_component_remainder_le
      (f := fun s : ℝ => fderiv ℝ f (c + s • ξ) e)
      (c := 0) (ξ := 1) (h := 1) (M := M * ‖ξ‖ ^ k * ‖e‖) (k := k - 1) (j := 0)
      (by rw [hkl]; exact hCeline) (by omega)
      (by norm_num) (by norm_num)
      (by intro y hy; rw [zero_add] at hy; rw [hkl]; exact hpsi y hy)
    simp only [iteratedDeriv_zero, zero_add, one_smul, Nat.sub_zero, one_pow, mul_one,
      uIcc_zero_one] at hgen
    rw [hkl] at hgen
    rw [Real.norm_eq_abs, sub_apply]
    have hcomm2 : (taylorWithinEval (fun s : ℝ => fderiv ℝ f (c + s • ξ)) (k - 1)
        (Icc (0:ℝ) 1) 0 1) e
        = taylorWithinEval (fun s : ℝ => fderiv ℝ f (c + s • ξ) e) (k - 1) (Icc (0:ℝ) 1) 0 1 :=
      taylorWithinEval_clm_apply (fun s : ℝ => fderiv ℝ f (c + s • ξ)) (Icc (0:ℝ) 1) 0 1 e
        (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)) (by norm_num) (k - 1)
        ((hfd1.fun_comp (contDiff_const.add (contDiff_id.smul_const ξ))).of_le
          (by exact_mod_cast (by omega : k - 1 ≤ k)))
    rw [hcomm2]
    rw [div_mul_eq_mul_div]
    exact hgen
  have hnorm : ‖fderiv ℝ f (c + ξ) -
      taylorWithinEval (fun s : ℝ => fderiv ℝ f (c + s • ξ)) (k - 1) (Icc (0:ℝ) 1) 0 1‖
      ≤ M * ‖ξ‖ ^ k / (Nat.factorial k : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _
      (div_nonneg (mul_nonneg hM0 (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)) hkey
  have hpow : ‖ξ‖ ^ k ≤ h ^ k := pow_le_pow_left₀ (norm_nonneg _) hξ _
  have hfin : M * ‖ξ‖ ^ k / (Nat.factorial k : ℝ)
      ≤ M * h ^ k / (Nat.factorial k : ℝ) := by gcongr
  exact le_trans hnorm hfin

/-- **Hessian 余项（δH 型，E 层泛型 k）**：`k ≥ 2` ⇒
`‖Hf(c+ξ) − P_{k−2}(Hf;c,ξ)‖ ≤ M·h^{k−1}/(k−1)!`。 -/
theorem hessian_remainder_generic_le (f : E → ℝ) (c ξ : E) {k : ℕ} {M h : ℝ}
    (hf : ContDiff ℝ ((k + 1 : ℕ)) f) (hk : 2 ≤ k) (_hh : 0 ≤ h) (hξ : ‖ξ‖ ≤ h)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (k + 1) f (c + t • ξ)‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ f) (c + ξ) -
        taylorWithinEval (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ)) (k - 2)
          (Icc (0:ℝ) 1) 0 1‖
      ≤ M * h ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
  have hkl : (k - 1) + 1 = k := by omega
  have hkl2 : (k - 2) + 1 = k - 1 := by omega
  have hfd1 : ContDiff ℝ ((k : ℕ)) (fderiv ℝ f) := by
    have hcast : ((k + 1 : ℕ) : ℕ∞ω) = ((k : ℕ) : ℕ∞ω) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    refine ContDiff.fderiv_right hf ?_
    rw [hcast]
  have hfd2 : ContDiff ℝ ((k - 1 : ℕ)) (fderiv ℝ (fderiv ℝ f)) := by
    have hcast2 : ((k : ℕ) : ℕ∞ω) = ((k - 1 : ℕ) : ℕ∞ω) + 1 := by
      have h1 : ((k - 1 : ℕ) : ℕ∞ω) + 1 = ((k - 1 : ℕ) : ℕ∞ω) + ((1 : ℕ) : ℕ∞ω) := by
        rw [Nat.cast_one]
      rw [h1, ← Nat.cast_add, hkl]
    refine ContDiff.fderiv_right hfd1 ?_
    rw [hcast2]
  have hkey : ∀ e v : E, |((fderiv ℝ (fderiv ℝ f) (c + ξ)
        - taylorWithinEval (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ)) (k - 2)
            (Icc (0:ℝ) 1) 0 1) e) v|
      ≤ M * ‖ξ‖ ^ (k - 1) * ‖e‖ * ‖v‖ / (Nat.factorial (k - 1) : ℝ) := by
    intro e v
    have h1ev : ContDiff ℝ ((k - 1 : ℕ)) (fun y => fderiv ℝ (fderiv ℝ f) y e) :=
      hfd2.clm_apply contDiff_const
    have hCev : ContDiff ℝ ((k - 1 : ℕ)) (fun y => fderiv ℝ (fderiv ℝ f) y e v) :=
      h1ev.clm_apply contDiff_const
    have hCevline : ContDiff ℝ ((k - 1 : ℕ))
        (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ) e v) :=
      hCev.fun_comp (contDiff_const.add (contDiff_id.smul_const ξ))
    have hpsi : ∀ y ∈ uIcc (0:ℝ) 1,
        |iteratedDeriv (k - 1) (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ) e v) y|
          ≤ M * ‖ξ‖ ^ (k - 1) * ‖e‖ * ‖v‖ := by
      intro y hy
      have hbr : iteratedDeriv (k - 1) (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ) e v) y
          = iteratedFDeriv ℝ (k - 1) (fun y => fderiv ℝ (fderiv ℝ f) y e v) (c + y • ξ)
              (fun _ : Fin (k - 1) => ξ) :=
        iteratedDeriv_line_eq (fun y => fderiv ℝ (fderiv ℝ f) y e v) c ξ (k - 1) y hCev
      rw [hbr]
      have hcomm1 : iteratedFDeriv ℝ (k - 1) (fun y => fderiv ℝ (fderiv ℝ f) y e v)
          (c + y • ξ) (fun _ : Fin (k - 1) => ξ)
          = (iteratedFDeriv ℝ (k - 1) (fun y => fderiv ℝ (fderiv ℝ f) y e) (c + y • ξ))
              (fun _ : Fin (k - 1) => ξ) v :=
        iteratedFDeriv_clm_apply_const_apply h1ev le_rfl
      rw [hcomm1]
      have hcomm2 : iteratedFDeriv ℝ (k - 1) (fun y => fderiv ℝ (fderiv ℝ f) y e)
          (c + y • ξ) (fun _ : Fin (k - 1) => ξ)
          = ((iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ))
              (fun _ : Fin (k - 1) => ξ)) e :=
        iteratedFDeriv_clm_apply_const_apply hfd2 le_rfl
      rw [hcomm2, ← Real.norm_eq_abs]
      have hl1 : ‖((iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ))
          (fun _ : Fin (k - 1) => ξ) e) v‖
          ≤ ‖(iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ))
              (fun _ : Fin (k - 1) => ξ) e‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hl2 : ‖(iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ))
          (fun _ : Fin (k - 1) => ξ) e‖
          ≤ ‖(iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ))
              (fun _ : Fin (k - 1) => ξ)‖ * ‖e‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hl3 : ‖(iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ))
          (fun _ : Fin (k - 1) => ξ)‖
          ≤ ‖iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ)‖ * ‖ξ‖ ^ (k - 1) := by
        have h := (iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ)).le_opNorm
          (fun _ : Fin (k - 1) => ξ)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        exact h
      have hM' : ‖iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ)‖ ≤ M := by
        rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv, hkl]
        exact hM y (by rwa [uIcc_zero_one] at hy)
      calc ‖((iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ))
          (fun _ : Fin (k - 1) => ξ) e) v‖
          ≤ ‖(iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ))
              (fun _ : Fin (k - 1) => ξ) e‖ * ‖v‖ := hl1
        _ ≤ (‖(iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ))
              (fun _ : Fin (k - 1) => ξ)‖ * ‖e‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hl2 (norm_nonneg _)
        _ ≤ ((‖iteratedFDeriv ℝ (k - 1) (fderiv ℝ (fderiv ℝ f)) (c + y • ξ)‖ * ‖ξ‖ ^ (k - 1))
              * ‖e‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl3 (norm_nonneg _))
            (norm_nonneg _)
        _ ≤ (M * ‖ξ‖ ^ (k - 1) * ‖e‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hM' (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _))
            (norm_nonneg _)
    have hgen := abs_taylor_component_remainder_le
      (f := fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ) e v)
      (c := 0) (ξ := 1) (h := 1) (M := M * ‖ξ‖ ^ (k - 1) * ‖e‖ * ‖v‖) (k := k - 2) (j := 0)
      (by rw [hkl2]; exact hCevline) (by omega)
      (by norm_num) (by norm_num)
      (by intro y hy; rw [zero_add] at hy; rw [hkl2]; exact hpsi y hy)
    simp only [iteratedDeriv_zero, zero_add, one_smul, Nat.sub_zero, one_pow, mul_one,
      uIcc_zero_one] at hgen
    rw [hkl2] at hgen
    rw [sub_apply, sub_apply]
    have hcommA : (taylorWithinEval (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ)) (k - 2)
        (Icc (0:ℝ) 1) 0 1) e
        = taylorWithinEval (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ) e) (k - 2)
          (Icc (0:ℝ) 1) 0 1 :=
      taylorWithinEval_clm_apply (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ)) (Icc (0:ℝ) 1)
        0 1 e (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)) (by norm_num) (k - 2)
        ((hfd2.fun_comp (contDiff_const.add (contDiff_id.smul_const ξ))).of_le
          (by exact_mod_cast (by omega : k - 2 ≤ k - 1)))
    rw [hcommA]
    have hcommB : (taylorWithinEval (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ) e) (k - 2)
        (Icc (0:ℝ) 1) 0 1) v
        = taylorWithinEval (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ) e v) (k - 2)
          (Icc (0:ℝ) 1) 0 1 :=
      taylorWithinEval_clm_apply (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ) e) (Icc (0:ℝ) 1)
        0 1 v (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)) (by norm_num) (k - 2)
        ((h1ev.fun_comp (contDiff_const.add (contDiff_id.smul_const ξ))).of_le
          (by exact_mod_cast (by omega : k - 2 ≤ k - 1)))
    rw [hcommB]
    exact hgen
  have hC0 : 0 ≤ M * ‖ξ‖ ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) :=
    div_nonneg (mul_nonneg hM0 (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  have hnorm : ‖fderiv ℝ (fderiv ℝ f) (c + ξ) -
      taylorWithinEval (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ)) (k - 2)
        (Icc (0:ℝ) 1) 0 1‖
      ≤ M * ‖ξ‖ ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC0 (fun e => ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg _)) (fun v => ?_)
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact hkey e v
  have hpow : ‖ξ‖ ^ (k - 1) ≤ h ^ (k - 1) := pow_le_pow_left₀ (norm_nonneg _) hξ _
  have hfin : M * ‖ξ‖ ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)
      ≤ M * h ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) := by gcongr
  exact le_trans hnorm hfin

/-! ## 5. P3 / P4 例化（显式常数验证）-/

-- **P3（k = 3）· 1D 四分量**

theorem abs_component_k3_value {f : ℝ → ℝ} {c ξ M h : ℝ}
    (hf : ContDiff ℝ 4 f) (hh : 0 ≤ h) (hξ : |ξ| ≤ h)
    (hM : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv 4 f y| ≤ M) :
    |f (c + ξ) - taylorWithinEval f 3 (uIcc c (c + ξ)) c (c + ξ)| ≤ M * h ^ 4 / 24 := by
  have hgen := abs_taylor_component_remainder_le (k := 3) (j := 0) hf (by norm_num) hh hξ hM
  simpa [iteratedDeriv_zero, Nat.factorial] using hgen

theorem abs_component_k3_moment1 {f : ℝ → ℝ} {c ξ M h : ℝ}
    (hf : ContDiff ℝ 4 f) (hh : 0 ≤ h) (hξ : |ξ| ≤ h)
    (hM : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv 4 f y| ≤ M) :
    |deriv f (c + ξ) - taylorWithinEval (deriv f) 2 (uIcc c (c + ξ)) c (c + ξ)|
      ≤ M * h ^ 3 / 6 := by
  have hgen := abs_taylor_component_remainder_le (k := 3) (j := 1) hf (by norm_num) hh hξ hM
  simpa [iteratedDeriv_one, Nat.factorial] using hgen

theorem abs_component_k3_moment2 {f : ℝ → ℝ} {c ξ M h : ℝ}
    (hf : ContDiff ℝ 4 f) (hh : 0 ≤ h) (hξ : |ξ| ≤ h)
    (hM : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv 4 f y| ≤ M) :
    |deriv (deriv f) (c + ξ) - taylorWithinEval (deriv (deriv f)) 1 (uIcc c (c + ξ)) c (c + ξ)|
      ≤ M * h ^ 2 / 2 := by
  have hgen := abs_taylor_component_remainder_le (k := 3) (j := 2) hf (by norm_num) hh hξ hM
  simpa [iteratedDeriv_succ, iteratedDeriv_one, Nat.factorial] using hgen

theorem abs_component_k3_moment3 {f : ℝ → ℝ} {c ξ M h : ℝ}
    (hf : ContDiff ℝ 4 f) (hh : 0 ≤ h) (hξ : |ξ| ≤ h)
    (hM : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv 4 f y| ≤ M) :
    |iteratedDeriv 3 f (c + ξ) - iteratedDeriv 3 f c| ≤ M * h := by
  have hgen := abs_taylor_component_remainder_le (k := 3) (j := 3) hf (by norm_num) hh hξ hM
  simpa [taylor_within_zero_eval, Nat.factorial, pow_one, div_one] using hgen

-- **P4（k = 4）· 1D 四分量**

theorem abs_component_k4_value {f : ℝ → ℝ} {c ξ M h : ℝ}
    (hf : ContDiff ℝ 5 f) (hh : 0 ≤ h) (hξ : |ξ| ≤ h)
    (hM : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv 5 f y| ≤ M) :
    |f (c + ξ) - taylorWithinEval f 4 (uIcc c (c + ξ)) c (c + ξ)| ≤ M * h ^ 5 / 120 := by
  have hgen := abs_taylor_component_remainder_le (k := 4) (j := 0) hf (by norm_num) hh hξ hM
  simpa [iteratedDeriv_zero, Nat.factorial] using hgen

theorem abs_component_k4_moment1 {f : ℝ → ℝ} {c ξ M h : ℝ}
    (hf : ContDiff ℝ 5 f) (hh : 0 ≤ h) (hξ : |ξ| ≤ h)
    (hM : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv 5 f y| ≤ M) :
    |deriv f (c + ξ) - taylorWithinEval (deriv f) 3 (uIcc c (c + ξ)) c (c + ξ)|
      ≤ M * h ^ 4 / 24 := by
  have hgen := abs_taylor_component_remainder_le (k := 4) (j := 1) hf (by norm_num) hh hξ hM
  simpa [iteratedDeriv_one, Nat.factorial] using hgen

theorem abs_component_k4_moment2 {f : ℝ → ℝ} {c ξ M h : ℝ}
    (hf : ContDiff ℝ 5 f) (hh : 0 ≤ h) (hξ : |ξ| ≤ h)
    (hM : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv 5 f y| ≤ M) :
    |deriv (deriv f) (c + ξ) - taylorWithinEval (deriv (deriv f)) 2 (uIcc c (c + ξ)) c (c + ξ)|
      ≤ M * h ^ 3 / 6 := by
  have hgen := abs_taylor_component_remainder_le (k := 4) (j := 2) hf (by norm_num) hh hξ hM
  simpa [iteratedDeriv_succ, iteratedDeriv_one, Nat.factorial] using hgen

theorem abs_component_k4_moment3 {f : ℝ → ℝ} {c ξ M h : ℝ}
    (hf : ContDiff ℝ 5 f) (hh : 0 ≤ h) (hξ : |ξ| ≤ h)
    (hM : ∀ y ∈ uIcc c (c + ξ), |iteratedDeriv 5 f y| ≤ M) :
    |iteratedDeriv 3 f (c + ξ) - taylorWithinEval (iteratedDeriv 3 f) 1 (uIcc c (c + ξ)) c (c + ξ)|
      ≤ M * h ^ 2 / 2 := by
  have hgen := abs_taylor_component_remainder_le (k := 4) (j := 3) hf (by norm_num) hh hξ hM
  simpa [Nat.factorial] using hgen

-- **P3 / P4 · E 层**

theorem value_remainder_k3 (f : E → ℝ) (c ξ : E) {M h : ℝ}
    (hf : ContDiff ℝ 4 f) (hh : 0 ≤ h) (hξ : ‖ξ‖ ≤ h)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 4 f (c + t • ξ)‖ ≤ M) :
    ‖f (c + ξ) - taylorWithinEval (fun s : ℝ => f (c + s • ξ)) 3 (Icc (0:ℝ) 1) 0 1‖
      ≤ M * h ^ 4 / 24 := by
  have hgen := value_remainder_le (k := 3) f c ξ hf hh hξ hM
  simpa [Nat.factorial] using hgen

theorem gradient_remainder_k3 (f : E → ℝ) (c ξ : E) {M h : ℝ}
    (hf : ContDiff ℝ 4 f) (hh : 0 ≤ h) (hξ : ‖ξ‖ ≤ h)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 4 f (c + t • ξ)‖ ≤ M) :
    ‖fderiv ℝ f (c + ξ) -
        taylorWithinEval (fun s : ℝ => fderiv ℝ f (c + s • ξ)) 2 (Icc (0:ℝ) 1) 0 1‖
      ≤ M * h ^ 3 / 6 := by
  have hgen := gradient_remainder_generic_le (k := 3) f c ξ hf (by norm_num) hh hξ hM
  simpa [Nat.factorial] using hgen

theorem hessian_remainder_k3 (f : E → ℝ) (c ξ : E) {M h : ℝ}
    (hf : ContDiff ℝ 4 f) (hh : 0 ≤ h) (hξ : ‖ξ‖ ≤ h)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 4 f (c + t • ξ)‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ f) (c + ξ) -
        taylorWithinEval (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (c + s • ξ)) 1
          (Icc (0:ℝ) 1) 0 1‖
      ≤ M * h ^ 2 / 2 := by
  have hgen := hessian_remainder_generic_le (k := 3) f c ξ hf (by norm_num) hh hξ hM
  simpa [Nat.factorial] using hgen

theorem value_remainder_k4 (f : E → ℝ) (c ξ : E) {M h : ℝ}
    (hf : ContDiff ℝ 5 f) (hh : 0 ≤ h) (hξ : ‖ξ‖ ≤ h)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 5 f (c + t • ξ)‖ ≤ M) :
    ‖f (c + ξ) - taylorWithinEval (fun s : ℝ => f (c + s • ξ)) 4 (Icc (0:ℝ) 1) 0 1‖
      ≤ M * h ^ 5 / 120 := by
  have hgen := value_remainder_le (k := 4) f c ξ hf hh hξ hM
  simpa [Nat.factorial] using hgen

/-! ## 6. 诚实边界

以上全部是**局部层**（单元/面级重构余项，喂给一致性的中间量）估计，
**不等于全局收敛阶**：全局能量范数收敛需强制性 + 一致性链（已有 P2 版），
全局 L² 需对偶论证。本文件只提供第一层的泛型 k 阶输入。-/

end HOFVM

#print axioms HOFVM.iteratedDeriv_iteratedDeriv
#print axioms HOFVM.contDiff_iteratedDeriv_of
#print axioms HOFVM.abs_taylor_component_remainder_le
#print axioms HOFVM.abs_taylor_component_remainder_le_nofact
#print axioms HOFVM.iteratedDeriv_line_eq
#print axioms HOFVM.taylorWithinEval_clm_apply
#print axioms HOFVM.value_remainder_le
#print axioms HOFVM.gradient_remainder_generic_le
#print axioms HOFVM.hessian_remainder_generic_le
#print axioms HOFVM.abs_component_k3_value
#print axioms HOFVM.abs_component_k3_moment3
#print axioms HOFVM.abs_component_k4_value
#print axioms HOFVM.value_remainder_k3
#print axioms HOFVM.gradient_remainder_k3
#print axioms HOFVM.hessian_remainder_k3
#print axioms HOFVM.value_remainder_k4
