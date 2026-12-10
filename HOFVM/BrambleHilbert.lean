/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.TaylorGeneric
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Star
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic

/-!
# Bramble–Hilbert / 多项式逼近（`hdata` 输入的分析层 discharge）

本文件把 `HOFVM/RecoverySpectral.lean` 的 `moment_remainder_le` 所依赖的
**Bramble–Hilbert 数据界 binder**

    hdata : sqNorm ((Aᵀ * W).mulVec (b - A.mulVec d_ref)) ≤ E ^ 2

在 `C^{k+1}` 逐点半范数口径下**无条件 discharge**（诚实边界：不引入 Sobolev
`|u|_{H^{k+1}(ω_K)}`，用论文既有的 `M = sup_x ‖iteratedFDeriv ℝ (k+1) u x‖`
逐点口径——这正是 `EndToEnd` / `EndToEndHigh` / `DefectBoundsR` 的既定约定）。

## 数学内容

* `taylorPolyAt u k xK ξ`：度 `k` 参考 Taylor 多项式在 `xK + ξ` 的取值
  `Σ_{j ≤ k} D^j u(xK)[ξ^j]/j!`（用 `taylorWithinEval` 沿线段写出）。
* `bh_taylor_remainder_le`：线段版多点余项 `|u(xK+ξ) - πu(xK+ξ)| ≤ M·h^{k+1}/(k+1)!`
  ——直接由 `TaylorGeneric.value_remainder_le` 得到（**不重复 Taylor 链**）。
* `bh_taylor_remainder_on_le`：星形 patch `ωK`（直径 `≤ h`）上的逐点界。
* `abs_average_le_of_abs_le`：逐点界 ⇒ 单元平均界（`|⨍_K g| ≤ C`）。
* `cellAverage_remainder_le`：单元平均余项 `|⨍_K (u - πu)| ≤ M·h^{k+1}/(k+1)!`。
* `moment_remainder_bh_le`：**discharge `hdata`**——给定逐胞余项界 `|b_L - (A·d_ref)_L| ≤ E0`
  （即上式 `cellAverage_remainder_le` 的结论）与矩矩阵/权重的有界性，给出
  `sqNorm ((Aᵀ*W).mulVec (b - A.mulVec d_ref)) ≤ E²`，其中
  `E = √N · C · wb · E0`、`E0 = M·h^{k+1}/(k+1)!`。

全部 0 sorry。红灯断言：`lake env lean HOFVM/BrambleHilbert.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

open Set
open scoped BigOperators

open Matrix
open MeasureTheory
open scoped ENNReal

/-! ## 0. 环境（α = 点空间，如 `Fin 2 → ℝ`；u : α → ℝ） -/

variable {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]

/-- 平方欧氏范数 `‖d‖² = ∑ᵢ dᵢ²`。与 `RecoverySpectral.sqNorm` 同一定义
（`dotProduct d d` 展开后即此）；为保持本文件可独立 `lake env lean` 编译且不与其重复声明，
命名为 `bhSqNorm`。 -/
def bhSqNorm {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, d i * d i

/-! ## 1. 参考 Taylor 多项式 -/

/-- 度 `k` 参考 Taylor 多项式 `πu` 在 `xK + ξ` 的取值：
`Σ_{j ≤ k} D^j u(xK)[ξ^j]/j!`（沿线段 `s ↦ u(xK + s·ξ)` 的 `taylorWithinEval`）。 -/
noncomputable def taylorPolyAt (u : α → ℝ) (k : ℕ) (xK ξ : α) : ℝ :=
  taylorWithinEval (fun s : ℝ => u (xK + s • ξ)) k (Icc (0:ℝ) 1) 0 1

/-! ## 2. 线段版多点 Taylor 余项（复用 `TaylorGeneric.value_remainder_le`） -/

/-- **局部多项式逼近（线段版）**：`u ∈ C^{k+1}`、`‖ξ‖ ≤ h`、沿线
`‖D^{k+1}u‖ ≤ M` 蕴含 `|u(xK+ξ) - πu(xK+ξ)| ≤ M·h^{k+1}/(k+1)!`。

直接消费 `value_remainder_le`（`TaylorGeneric`），**不重复 Taylor 余项链**。 -/
theorem bh_taylor_remainder_le (u : α → ℝ) (xK ξ : α) {k : ℕ} {M h : ℝ}
    (hu : ContDiff ℝ (k + 1) u) (hh : 0 ≤ h) (hξ : ‖ξ‖ ≤ h)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (k + 1) u (xK + t • ξ)‖ ≤ M) :
    |u (xK + ξ) - taylorPolyAt u k xK ξ| ≤ M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  have h := value_remainder_le u xK ξ (k := k) (M := M) (h := h) hu hh hξ hM
  simpa [taylorPolyAt, Real.norm_eq_abs] using h

/-! ## 3. 星形 patch 上的逐点界 -/

/-- **局部多项式逼近（patch 版）**：`ωK` 关于 `xK` 星形、直径 `≤ h`（`∀ x ∈ ωK, ‖x-xK‖ ≤ h`）、
且 `‖D^{k+1}u‖ ≤ M` 于 `ωK`，则 `∀ x ∈ ωK, |u x - πu x| ≤ M·h^{k+1}/(k+1)!`。

星形性把 patch 假设折成 `bh_taylor_remainder_le` 需要的沿线 `hM`（线段在 patch 内）。 -/
theorem bh_taylor_remainder_on_le (u : α → ℝ) (xK : α) {k : ℕ} {M h : ℝ} (ωK : Set α)
    (hu : ContDiff ℝ (k + 1) u) (hh : 0 ≤ h)
    (hM : ∀ x ∈ ωK, ‖iteratedFDeriv ℝ (k + 1) u x‖ ≤ M)
    (hstar : StarConvex ℝ xK ωK)
    (hdiam : ∀ x ∈ ωK, ‖x - xK‖ ≤ h) :
    ∀ x ∈ ωK, |u x - taylorPolyAt u k xK (x - xK)| ≤
      M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  intro x hx
  have hξle : ‖x - xK‖ ≤ h := hdiam x hx
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (k + 1) u (xK + t • (x - xK))‖ ≤ M := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hsum : (1 - t) + t = 1 := by ring
    have hmem := hstar hx (a := 1 - t) (b := t) h1t ht0 hsum
    have helem : (1 - t) • xK + t • x = xK + t • (x - xK) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    exact hM (xK + t • (x - xK)) (by simpa [helem] using hmem)
  have hmain := bh_taylor_remainder_le u xK (x - xK) (k := k) (M := M) (h := h) hu hh hξle hseg
  simpa [add_comm, sub_add_cancel] using hmain

/-! ## 4. 逐点界 ⇒ 单元平均界（测度层） -/

section CellAverage

variable [MeasurableSpace α]

/-- **平均保持逐点界**：`|g x| ≤ C`（x ∈ K）、`C ≥ 0`、`μ K` 有限非零，则
`|⨍ x in K, g x ∂μ| ≤ C`。由 `norm_setIntegral_le_of_norm_le_const` + `setAverage_eq`。 -/
theorem abs_average_le_of_abs_le (μ : Measure α) (g : α → ℝ) (K : Set α) (C : ℝ) (_hC : 0 ≤ C)
    (hKtop : μ K < ∞) (hK0 : μ K ≠ 0) (h : ∀ x ∈ K, |g x| ≤ C) :
    |⨍ x in K, g x ∂μ| ≤ C := by
  have hn : ‖∫ x in K, g x ∂μ‖ ≤ C * μ.real K :=
    norm_setIntegral_le_of_norm_le_const (μ := μ) (f := g) (s := K) (C := C) hKtop
      (fun x hx => by simpa [Real.norm_eq_abs] using h x hx)
  have hmain : |∫ x in K, g x ∂μ| ≤ C * μ.real K := by
    simpa [Real.norm_eq_abs] using hn
  have hinv_nonneg : 0 ≤ (μ.real K)⁻¹ :=
    inv_nonneg.mpr (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)
  have hpos : 0 < μ.real K := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hK0 (ne_of_lt hKtop)
  rw [MeasureTheory.setAverage_eq (μ := μ) (f := g) K]
  change |(μ.real K)⁻¹ * ∫ x in K, g x ∂μ| ≤ C
  rw [abs_mul, abs_inv, abs_of_nonneg (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)]
  calc (μ.real K)⁻¹ * |∫ x in K, g x ∂μ| ≤ (μ.real K)⁻¹ * (C * μ.real K) :=
      mul_le_mul_of_nonneg_left hmain hinv_nonneg
    _ = C := by
      field_simp [ne_of_gt hpos]

end CellAverage

/-! ## 5. 单元平均余项（Theorem B：`cellAverage_remainder_le`） -/

section CellAverageRemainder

variable [MeasureSpace α]

/-- **单元平均余项界**：`u ∈ C^{k+1}`、patch `ωK` 星形（于 `xK`）且直径 `≤ h`、
`‖D^{k+1}u‖ ≤ M` 于 `ωK`，则对 `K ⊆ ωK`（有限非零体积），
`|⨍ x in K, (u x - πu x) ∂volume| ≤ M·h^{k+1}/(k+1)!`。

`b_L := ⨍_L u`、`(A.mulVec d_ref)_L := ⨍_L πu` 时，本定理即
`|(b - A·d_ref)_L| ≤ E0`，`E0 = M·h^{k+1}/(k+1)!`。 -/
theorem cellAverage_remainder_le (u : α → ℝ) (xK : α) {k : ℕ} {M h : ℝ} (K ωK : Set α)
    (hu : ContDiff ℝ (k + 1) u) (hh : 0 ≤ h) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ ωK, ‖iteratedFDeriv ℝ (k + 1) u x‖ ≤ M)
    (hstar : StarConvex ℝ xK ωK) (hKsub : K ⊆ ωK)
    (hdiam : ∀ x ∈ ωK, ‖x - xK‖ ≤ h)
    (hKtop : volume K < ∞) (hK0 : volume K ≠ 0) :
    |⨍ x in K, (u x - taylorPolyAt u k xK (x - xK)) ∂volume| ≤
      M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  have hpoint : ∀ x ∈ K, |u x - taylorPolyAt u k xK (x - xK)| ≤
      M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
    intro x hx
    exact (bh_taylor_remainder_on_le u xK (k := k) (M := M) (h := h) ωK hu hh hM hstar hdiam) x
      (hKsub hx)
  have hC0 : 0 ≤ M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
    div_nonneg (mul_nonneg hM0 (pow_nonneg hh _)) (Nat.cast_nonneg _)
  exact abs_average_le_of_abs_le volume (fun x => u x - taylorPolyAt u k xK (x - xK)) K
    (M * h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) hC0 hKtop hK0 hpoint

end CellAverageRemainder

/-! ## 6. discharge `hdata`：`moment_remainder_bh_le` -/

/-- **Bramble–Hilbert 数据界（discharge `RecoverySpectral.moment_remainder_le` 的 `hdata`）**。

设 `C` 个胞、`N` 个缩放矩基函数，`A : Matrix (Fin C) (Fin N) ℝ`（`A L α = ⨍_L ψ_α`）、
`W = diagonal w`（对角权重）、`b L = ⨍_L u`、`A.mulVec d_ref L = ⨍_L πu`。给定

* `hcell`：逐胞平均余项 `|b_L - (A·d_ref)_L| ≤ E0`（即 `cellAverage_remainder_le` 的结论）；
* `hA`：缩放矩 `|A L α| ≤ 1`（`|ψ_α| ≤ 1` 于 patch）；
* `hw`：权重 `|w L| ≤ wb`；

则 `bhSqNorm ((Aᵀ * W).mulVec (b - A.mulVec d_ref)) ≤ E²`，其中
`E = √N · C · wb · E0`。代入 `E0 = M·h^{k+1}/(k+1)!` 即得
`E = C' · h^{k+1} · M`，**恰好是 `hdata`**。 -/
theorem moment_remainder_bh_le {C N : ℕ}
    (A : Matrix (Fin C) (Fin N) ℝ) (w : Fin C → ℝ)
    (b : Fin C → ℝ) (d_ref : Fin N → ℝ) (E0 wb E : ℝ)
    (hE : E = Real.sqrt (Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin C) : ℝ) * wb * E0)
    (hcell : ∀ L : Fin C, |b L - (A.mulVec d_ref) L| ≤ E0)
    (hA : ∀ L : Fin C, ∀ α : Fin N, |A L α| ≤ 1)
    (hw : ∀ L : Fin C, |w L| ≤ wb) (hE0 : 0 ≤ E0) (hwb : 0 ≤ wb) :
    bhSqNorm ((Aᵀ * Matrix.diagonal w).mulVec (b - A.mulVec d_ref)) ≤ E ^ 2 := by
  set r : Fin C → ℝ := b - A.mulVec d_ref
  have hr : ∀ L : Fin C, |r L| ≤ E0 := by intro L; simpa [r] using hcell L
  have hmul : ∀ α L, (Aᵀ * Matrix.diagonal w) α L = A L α * w L := by
    intro α L
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single L]
    · simp [Matrix.transpose_apply]
    · intro L' _ hL'
      simp [Matrix.transpose_apply, hL']
    · intro h
      simp at h
  have hs_α : ∀ α : Fin N, |((Aᵀ * Matrix.diagonal w).mulVec r) α| ≤
      (Fintype.card (Fin C) : ℝ) * wb * E0 := by
    intro α
    calc |((Aᵀ * Matrix.diagonal w).mulVec r) α|
        = |∑ L : Fin C, (Aᵀ * Matrix.diagonal w) α L * r L| := by
            rw [Matrix.mulVec_apply_eq_sum]
      _ = |∑ L : Fin C, A L α * w L * r L| := by
            simp_rw [hmul α]
      _ ≤ ∑ L : Fin C, |A L α * w L * r L| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ L : Fin C, (wb * E0) := by
            refine Finset.sum_le_sum (fun L _ => ?_)
            have h1 : |A L α| ≤ 1 := hA L α
            have h2 : |w L| ≤ wb := hw L
            have h3 : |r L| ≤ E0 := hr L
            have h4 : |A L α * w L * r L| = |A L α| * |w L| * |r L| := by
              rw [abs_mul, abs_mul]
            rw [h4]
            have hprod1 : |A L α| * |w L| ≤ 1 * wb :=
              mul_le_mul h1 h2 (abs_nonneg (w L)) zero_le_one
            have hprod2 : (|A L α| * |w L|) * |r L| ≤ (1 * wb) * E0 :=
              mul_le_mul hprod1 h3 (abs_nonneg (r L)) (mul_nonneg zero_le_one hwb)
            simpa using hprod2
      _ = (Fintype.card (Fin C) : ℝ) * wb * E0 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            ring
  have hsq : ∀ α : Fin N,
      ((Aᵀ * Matrix.diagonal w).mulVec r) α * ((Aᵀ * Matrix.diagonal w).mulVec r) α
        ≤ ((Fintype.card (Fin C) : ℝ) * wb * E0) ^ 2 := by
    intro α
    have hs := hs_α α
    have hB : 0 ≤ (Fintype.card (Fin C) : ℝ) * wb * E0 := by positivity
    have hxx : ((Aᵀ * Matrix.diagonal w).mulVec r) α * ((Aᵀ * Matrix.diagonal w).mulVec r) α
        = |((Aᵀ * Matrix.diagonal w).mulVec r) α| * |((Aᵀ * Matrix.diagonal w).mulVec r) α| := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    rw [hxx]
    simpa [pow_two] using (mul_le_mul hs hs (abs_nonneg _) hB)
  have hsum : bhSqNorm ((Aᵀ * Matrix.diagonal w).mulVec r) ≤
      (Fintype.card (Fin N) : ℝ) * ((Fintype.card (Fin C) : ℝ) * wb * E0) ^ 2 := by
    unfold bhSqNorm
    calc (∑ α : Fin N, ((Aᵀ * Matrix.diagonal w).mulVec r) α *
          ((Aᵀ * Matrix.diagonal w).mulVec r) α)
        ≤ ∑ α : Fin N, ((Fintype.card (Fin C) : ℝ) * wb * E0) ^ 2 :=
            Finset.sum_le_sum (fun α _ => hsq α)
      _ = (Fintype.card (Fin N) : ℝ) * ((Fintype.card (Fin C) : ℝ) * wb * E0) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hE2 : (Fintype.card (Fin N) : ℝ) * ((Fintype.card (Fin C) : ℝ) * wb * E0) ^ 2 = E ^ 2 := by
    rw [hE]
    rw [show (Real.sqrt (Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin C) : ℝ) * wb * E0) ^ 2
        = (Real.sqrt (Fintype.card (Fin N) : ℝ)) ^ 2 * ((Fintype.card (Fin C) : ℝ) * wb * E0) ^ 2
        by ring]
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hE2] at hsum
  exact hsum

end HOFVM

#print axioms HOFVM.taylorPolyAt
#print axioms HOFVM.bh_taylor_remainder_le
#print axioms HOFVM.bh_taylor_remainder_on_le
#print axioms HOFVM.abs_average_le_of_abs_le
#print axioms HOFVM.cellAverage_remainder_le
#print axioms HOFVM.moment_remainder_bh_le
