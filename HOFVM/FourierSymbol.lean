/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# P2 内部矩格式 Fourier 符号的代数下界（μ = 1）

合作者独立推导的 P2 内部矩格式 Fourier 符号（周期 uniform Cartesian 网格，
P2 恢复 = 3×3 九胞 cell-average 最小二乘；`μ = η0`，`h_K = √|K|`）：

    λ(θx,θy) = (2/9)·[ 9s − 12p + μ(3s² + 6p − 2ps) ],
    s = qx + qy,  p = qx·qy,  qx = 1 − cos θx,  qy = 1 − cos θy。

本文件形式化「Lean-friendly 的核心」：最终多项式不等式。数值验证见
`docs/fourier-symbol.md` 与 `scripts/audit/fourier_symbol.py`。

## 主结果

* `fourier_symbol_ge` —— 对 `0 ≤ s`、`s ≤ 4`、`0 ≤ p`、`p ≤ s²/4`：
  `9s + 3s² − (6+2s)p ≥ 7s`（等价于 `(2/9)(9s+3s²−(6+2s)p) ≥ (14/9)s`）。
* `fourier_symbol_pos` —— μ=1 符号下界 `(2/9)(9s+3s²−(6+2s)p) ≥ (14/9)s`，
  以及 `fourier_symbol_nonneg`（≥ 0）。
* `fourier_symbol_pos_of_pos` —— `s > 0` 时 `0 < λ`（非常数模式严格正）。
* `fourier_symbol_gen_ge_one` —— 一般 μ 符号在 μ=1 处退化为 μ=1 符号并继承下界；
  `fourier_symbol_gen_ge_bound` 是**一般 μ 的下界断言**（本文件仅对 μ=1 证明，
  一般 μ 留作待证命题，见 §4 说明）。

红灯断言：`lake env lean HOFVM/FourierSymbol.lean` 退出 0，且
`#print axioms` 仅列 `propext` / `Classical.choice` / `Quot.sound`。
-/

noncomputable section

namespace HOFVM

/-! ## 1. 三角层定义与三角范围 -/

/-- `q_x(θx) = 1 − cos θx`。 -/
def qx (θx : ℝ) : ℝ := 1 - Real.cos θx

/-- `q_y(θy) = 1 − cos θy`。 -/
def qy (θy : ℝ) : ℝ := 1 - Real.cos θy

/-- `s = q_x + q_y`。 -/
def ssum (θx θy : ℝ) : ℝ := qx θx + qy θy

/-- `p = q_x · q_y`。 -/
def pprod (θx θy : ℝ) : ℝ := qx θx * qy θy

/-- 三角范围：`0 ≤ q_x ≤ 2`（由 `cos ≤ 1`）。 -/
theorem qx_nonneg (θx : ℝ) : 0 ≤ qx θx := by
  unfold qx
  nlinarith [Real.cos_le_one θx]

/-- 三角范围：`q_x ≤ 2`（由 `-1 ≤ cos`）。 -/
theorem qx_le_two (θx : ℝ) : qx θx ≤ 2 := by
  unfold qx
  nlinarith [Real.neg_one_le_cos θx]

/-- 三角范围：`0 ≤ q_y ≤ 2`（由 `cos ≤ 1`）。 -/
theorem qy_nonneg (θy : ℝ) : 0 ≤ qy θy := by
  unfold qy
  nlinarith [Real.cos_le_one θy]

/-- 三角范围：`q_y ≤ 2`（由 `-1 ≤ cos`）。 -/
theorem qy_le_two (θy : ℝ) : qy θy ≤ 2 := by
  unfold qy
  nlinarith [Real.neg_one_le_cos θy]

/-- 由三角范围导出 s,p 的四条界：`0 ≤ s`、`s ≤ 4`、`0 ≤ p`、`p ≤ s²/4`
    （末条即 AM–GM：`4 qx qy ≤ (qx+qy)²`）。 -/
theorem s_p_bounds (θx θy : ℝ) :
    0 ≤ ssum θx θy ∧ ssum θx θy ≤ 4 ∧ 0 ≤ pprod θx θy ∧
      pprod θx θy ≤ (ssum θx θy) ^ 2 / 4 := by
  have hqx0 : 0 ≤ qx θx := qx_nonneg θx
  have hqy0 : 0 ≤ qy θy := qy_nonneg θy
  have hqx2 : qx θx ≤ 2 := qx_le_two θx
  have hqy2 : qy θy ≤ 2 := qy_le_two θy
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ssum; nlinarith [hqx0, hqy0]
  · unfold ssum; nlinarith [hqx2, hqy2]
  · unfold pprod; exact mul_nonneg hqx0 hqy0
  · unfold pprod ssum
    nlinarith [sq_nonneg (qx θx - qy θy)]

/-! ## 2. 符号（多项式层） -/

/-- μ=1 符号：`λ(s,p) = (2/9)(9s + 3s² − (6+2s)p)`。 -/
def fourierSymbol (s p : ℝ) : ℝ := (2 / 9 : ℝ) * (9 * s + 3 * s ^ 2 - (6 + 2 * s) * p)

/-- 一般 μ 符号：`λ(μ;s,p) = (2/9)(9s − 12p + μ(3s² + 6p − 2ps))`。 -/
def fourierSymbolGen (mu s p : ℝ) : ℝ :=
  (2 / 9 : ℝ) * (9 * s - 12 * p + mu * (3 * s ^ 2 + 6 * p - 2 * p * s))

/-! ## 3. 核心多项式不等式 -/

/-- **`fourier_symbol_ge`**：`0 ≤ s`、`s ≤ 4`、`0 ≤ p`、`p ≤ s²/4` 下
    `9s + 3s² − (6+2s)p ≥ 7s`。 -/
theorem fourier_symbol_ge (s p : ℝ)
    (hs0 : 0 ≤ s) (hs4 : s ≤ 4) (_hp0 : 0 ≤ p) (hps : p ≤ s ^ 2 / 4) :
    9 * s + 3 * s ^ 2 - (6 + 2 * s) * p ≥ 7 * s := by
  have hcoef : 0 ≤ 6 + 2 * s := by nlinarith [hs0]
  have hmul : (6 + 2 * s) * p ≤ (6 + 2 * s) * (s ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left hps hcoef
  have h4s : 0 ≤ 4 - s := by nlinarith [hs4]
  have h1s : 0 ≤ 1 + s := by nlinarith [hs0]
  have hbase : 0 ≤ s * (4 - s) := mul_nonneg hs0 h4s
  have hbase2 : 0 ≤ (s * (4 - s)) * (1 + s) := mul_nonneg hbase h1s
  have htarget : 0 ≤ (1 / 2 : ℝ) * s * (4 - s) * (1 + s) := by
    have hsplit : (1 / 2 : ℝ) * s * (4 - s) * (1 + s)
        = (1 / 2 : ℝ) * ((s * (4 - s)) * (1 + s)) := by ring
    rw [hsplit]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hbase2
  have hkey : 9 * s + 3 * s ^ 2 - (6 + 2 * s) * (s ^ 2 / 4) ≥ 7 * s := by
    have hdiff : (1 / 2 : ℝ) * s * (4 - s) * (1 + s)
        = 9 * s + 3 * s ^ 2 - (6 + 2 * s) * (s ^ 2 / 4) - 7 * s := by ring
    nlinarith [htarget]
  nlinarith [hmul, hkey]

/-- **`fourier_symbol_pos`**：μ=1 符号下界
    `(2/9)(9s + 3s² − (6+2s)p) ≥ (14/9)s`。 -/
theorem fourier_symbol_pos (s p : ℝ)
    (hs0 : 0 ≤ s) (hs4 : s ≤ 4) (hp0 : 0 ≤ p) (hps : p ≤ s ^ 2 / 4) :
    (2 / 9 : ℝ) * (9 * s + 3 * s ^ 2 - (6 + 2 * s) * p) ≥ (14 / 9 : ℝ) * s := by
  have hge := fourier_symbol_ge s p hs0 hs4 hp0 hps
  have h2 : 0 ≤ (2 / 9 : ℝ) := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hge h2
  nlinarith [hmul]

/-- μ=1 符号非负：`0 ≤ λ(s,p)`（由 `≥ (14/9)s` 且 `s ≥ 0`）。 -/
theorem fourier_symbol_nonneg (s p : ℝ)
    (hs0 : 0 ≤ s) (hs4 : s ≤ 4) (hp0 : 0 ≤ p) (hps : p ≤ s ^ 2 / 4) :
    0 ≤ (2 / 9 : ℝ) * (9 * s + 3 * s ^ 2 - (6 + 2 * s) * p) := by
  have hge := fourier_symbol_pos s p hs0 hs4 hp0 hps
  have h14 : 0 ≤ (14 / 9 : ℝ) * s := by
    have hpos : (0 : ℝ) ≤ 14 / 9 := by norm_num
    exact mul_nonneg hpos hs0
  nlinarith [hge, h14]

/-- **`fourier_symbol_pos_of_pos`**：`s > 0`（非常数模式）时 `0 < λ`。 -/
theorem fourier_symbol_pos_of_pos (s p : ℝ)
    (hs0 : 0 < s) (hs4 : s ≤ 4) (hp0 : 0 ≤ p) (hps : p ≤ s ^ 2 / 4) :
    0 < (2 / 9 : ℝ) * (9 * s + 3 * s ^ 2 - (6 + 2 * s) * p) := by
  have hs0' : 0 ≤ s := le_of_lt hs0
  have hge := fourier_symbol_pos s p hs0' hs4 hp0 hps
  have h14 : 0 < (14 / 9 : ℝ) * s := by
    have hpos : (0 : ℝ) < 14 / 9 := by norm_num
    exact mul_pos hpos hs0
  nlinarith [hge, h14]

/-! ## 4. 一般 μ：μ=1 退化 + 待证的一般 μ 断言 -/

/-- 一般 μ 符号在 μ=1 处退化为 μ=1 符号（`ring` 恒等）。 -/
theorem fourier_symbol_gen_one (s p : ℝ) :
    fourierSymbolGen 1 s p = fourierSymbol s p := by
  unfold fourierSymbolGen fourierSymbol
  ring

/-- 一般 μ 符号在 μ=1 处继承下界 `λ(1;s,p) ≥ (14/9)s`。 -/
theorem fourier_symbol_gen_ge_one (s p : ℝ)
    (hs0 : 0 ≤ s) (hs4 : s ≤ 4) (hp0 : 0 ≤ p) (hps : p ≤ s ^ 2 / 4) :
    (14 / 9 : ℝ) * s ≤ fourierSymbolGen 1 s p := by
  rw [fourier_symbol_gen_one]
  unfold fourierSymbol
  exact fourier_symbol_pos s p hs0 hs4 hp0 hps

/-- **一般 μ 的下界断言**（待证命题，本文件仅对 μ=1 证明）。

    即：`λ(μ;s,p) ≥ (14/9)s` 对哪些 μ 成立？μ=1 已证；对一般 μ，需单独论证
    `9s − 12p + μ(3s² + 6p − 2ps)` 在 `0 ≤ s ≤ 4, 0 ≤ p ≤ s²/4` 上的下界
    （μ 项 `3s² + 6p − 2ps ≥ s²(3 − s/2) ≥ 0` 当 μ ≥ 0 时非负，但 −12p 与 μ 项
    的耦合使一般 μ 的完整下界需另行处理，此处不断言）。 -/
def fourier_symbol_gen_ge_bound (mu s p : ℝ) : Prop :=
  (14 / 9 : ℝ) * s ≤ fourierSymbolGen mu s p

/-! ## 4b. 一般 μ 的精确下界（2026-12-13 闭合：精确区间 [1, +∞)） -/

/-- **μ-项非负**：约束区域上 `0 ≤ 3s² + 6p − 2ps`。 -/
theorem fourier_symbol_gen_mu_term_nonneg (s p : ℝ)
    (hs0 : 0 ≤ s) (hs4 : s ≤ 4) (hp0 : 0 ≤ p) (hps : p ≤ s ^ 2 / 4) :
    0 ≤ 3 * s ^ 2 + 6 * p - 2 * p * s := by
  have h2s : 0 ≤ 2 * s := by nlinarith [hs0]
  have hps2 : p * (2 * s) ≤ (s ^ 2 / 4) * (2 * s) :=
    mul_le_mul_of_nonneg_right hps h2s
  have hs24 : s - 4 ≤ 0 := by nlinarith [hs4]
  have hs2nonneg : 0 ≤ s ^ 2 := sq_nonneg s
  have hprod : s ^ 2 * (s - 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs2nonneg hs24
  have h_s3 : (s ^ 2 / 4) * (2 * s) ≤ 2 * s ^ 2 := by
    have hdiff : (s ^ 2 / 4) * (2 * s) - 2 * s ^ 2
        = (1 / 2 : ℝ) * (s ^ 2 * (s - 4)) := by ring
    nlinarith [hprod, hdiff]
  have h2ps : 2 * p * s ≤ 2 * s ^ 2 := by
    nlinarith [hps2, h_s3]
  have htarget : 2 * s ^ 2 ≤ 3 * s ^ 2 + 6 * p := by
    nlinarith [sq_nonneg s, hp0]
  nlinarith [h2ps, htarget]

/-- **一般-μ 下界（充分方向）**：`1 ≤ μ` 时，`fourier_symbol_gen_ge_bound mu s p`
    （即 `λ(μ;s,p) ≥ (14/9)s`）对整个约束区域成立。`F(μ) = F(1) + (μ−1)·T`，
    `F(1) ≥ 7s` 由 `fourier_symbol_ge` 给出，`T ≥ 0` 单调提升。 -/
theorem fourier_symbol_gen_ge_bound_of_ge_one (mu s p : ℝ)
    (hmu : 1 ≤ mu)
    (hs0 : 0 ≤ s) (hs4 : s ≤ 4) (hp0 : 0 ≤ p) (hps : p ≤ s ^ 2 / 4) :
    fourier_symbol_gen_ge_bound mu s p := by
  unfold fourier_symbol_gen_ge_bound fourierSymbolGen
  have hge := fourier_symbol_ge s p hs0 hs4 hp0 hps
  have hT : 0 ≤ 3 * s ^ 2 + 6 * p - 2 * p * s :=
    fourier_symbol_gen_mu_term_nonneg s p hs0 hs4 hp0 hps
  have hmu1 : 0 ≤ mu - 1 := by nlinarith [hmu]
  have hmul : 0 ≤ (mu - 1) * (3 * s ^ 2 + 6 * p - 2 * p * s) :=
    mul_nonneg hmu1 hT
  have hF : 9 * s + 3 * s ^ 2 - (6 + 2 * s) * p
        + (mu - 1) * (3 * s ^ 2 + 6 * p - 2 * p * s)
        = 9 * s - 12 * p + mu * (3 * s ^ 2 + 6 * p - 2 * p * s) := by ring
  have hsum : 7 * s ≤ 9 * s - 12 * p + mu * (3 * s ^ 2 + 6 * p - 2 * p * s) := by
    nlinarith [hge, hmul, hF]
  have h2 : 0 ≤ (2 / 9 : ℝ) := by norm_num
  have hmul2 := mul_le_mul_of_nonneg_left hsum h2
  have h14 : (2 / 9 : ℝ) * (7 * s) = (14 / 9 : ℝ) * s := by norm_num; ring
  nlinarith [hmul2, h14]

/-- **棋盘格紧**：`λ(μ;4,4) ≥ (14/9)·4 ⟺ 1 ≤ μ`。 -/
theorem fourier_symbol_gen_checkerboard_iff (mu : ℝ) :
    fourier_symbol_gen_ge_bound mu 4 4 ↔ 1 ≤ mu := by
  unfold fourier_symbol_gen_ge_bound fourierSymbolGen
  constructor
  · intro h
    norm_num at h
    nlinarith
  · intro hmu
    norm_num
    nlinarith

/-- **精确区间**：下界对所有约束区域内的 (s,p) 成立，当且仅当 `1 ≤ μ`。
    即精确 μ 区间为 `[1, +∞)`：`μ_min = 1`，无上界。 -/
theorem fourier_symbol_gen_ge_bound_uniform_iff (mu : ℝ) :
    (∀ s p, 0 ≤ s → s ≤ 4 → 0 ≤ p → p ≤ s ^ 2 / 4 →
      fourier_symbol_gen_ge_bound mu s p) ↔ 1 ≤ mu := by
  constructor
  · intro h
    have hc : fourier_symbol_gen_ge_bound mu 4 4 :=
      h 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (fourier_symbol_gen_checkerboard_iff mu).1 hc
  · intro hmu s p hs0 hs4 hp0 hps
    exact fourier_symbol_gen_ge_bound_of_ge_one mu s p hmu hs0 hs4 hp0 hps

/-! ## 5. 端到端：非恒定模式的符号严格正（连接三角层与多项式层） -/

/-- 端到端：对任意 Fourier 模式，只要 `s > 0`（非恒定），符号 `λ = fourierSymbol s p`
    严格正。`s`、`p` 由 `ssum`/`pprod` 经三角范围自动满足四条界。 -/
theorem fourier_symbol_trig_pos (θx θy : ℝ) (hs : 0 < ssum θx θy) :
    0 < fourierSymbol (ssum θx θy) (pprod θx θy) := by
  rcases s_p_bounds θx θy with ⟨hs0, hs4, hp0, hps⟩
  unfold fourierSymbol
  exact fourier_symbol_pos_of_pos (ssum θx θy) (pprod θx θy) hs hs4 hp0 hps

end HOFVM

end

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.fourier_symbol_ge
#print axioms HOFVM.fourier_symbol_pos
#print axioms HOFVM.fourier_symbol_nonneg
#print axioms HOFVM.fourier_symbol_pos_of_pos
#print axioms HOFVM.fourier_symbol_gen_one
#print axioms HOFVM.fourier_symbol_gen_ge_one
#print axioms HOFVM.fourier_symbol_trig_pos
