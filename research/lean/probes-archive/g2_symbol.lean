import Mathlib
import HOFVM.FourierSymbol

/-!
# P2 内部矩格式 Fourier 符号的一般-μ 下界（G2 periodic-symbol 部分）

沿用 `HOFVM/FourierSymbol.lean` 的符号

    λ(μ;s,p) = (2/9)·[ 9s − 12p + μ(3s² + 6p − 2ps) ],   μ = η₀

在约束区域 `0 ≤ s ≤ 4`、`0 ≤ p ≤ s²/4` 上，本文件确定并证明使

    λ(μ;s,p) ≥ (14/9)·s

对所有 (s,p) 成立的一般-μ 精确区间。

## 解析推导（一句话）

把内层不等价写成 `F(μ;s,p) := 9s − 12p + μ(3s² + 6p − 2ps) ≥ 7s`。注意到

    F(μ;s,p) = F(1;s,p) + (μ−1)·T(s,p),   T := 3s² + 6p − 2ps,

其中 `F(1) ≥ 7s` 即已有的 `fourier_symbol_ge`；而 `T ≥ 0` 在整个区域成立
（`T = 3s² + 2p(3−s) ≥ 3s² − 2ps ≥ s²(3−s/2) ≥ 0`，因 `s ≤ 4`）。故 `μ ≥ 1` 时
`F(μ) ≥ F(1) ≥ 7s`，下界对一切 (s,p) 成立。

**精确性**：棋盘格 `(s,p) = (4,4)` 落在区域内，且
`F(μ;4,4) = 40(μ−1)`，故 `μ < 1` 时下界在棋盘格处失效。因此精确区间是
**`μ ∈ [1, +∞)`**（即 `μ ≥ 1`，`μ_min = 1`，无上界）。

与 η₀∈[0.62,10] 的关系见文件末尾注释（`(14/9)s` 是「梯度-only」的 bulk 界，
比满能量范数强制更强，故下阈为 1 > 0.62；周期符号不感知有界域边界罚项，故无
上阈 10）。
-/

noncomputable section

namespace HOFVM

/-! ## 1. μ-项非负：`T = 3s² + 6p − 2ps ≥ 0` -/

/-- **μ-项非负**：约束区域上 `0 ≤ 3s² + 6p − 2ps`。

    证：`T ≥ 3s² − 2ps`（丢弃 `6p ≥ 0`），再由 `p ≤ s²/4` 与 `s ≥ 0` 得
    `2ps ≤ s³/2`，故 `T ≥ s²(3 − s/2) ≥ 0`（因 `s ≤ 4`）。 -/
theorem fourier_symbol_gen_mu_term_nonneg (s p : ℝ)
    (hs0 : 0 ≤ s) (hs4 : s ≤ 4) (hp0 : 0 ≤ p) (hps : p ≤ s ^ 2 / 4) :
    0 ≤ 3 * s ^ 2 + 6 * p - 2 * p * s := by
  -- 2ps ≤ (s²/4)·(2s) = s³/2（p ≤ s²/4，右乘非负 2s）
  have h2s : 0 ≤ 2 * s := by nlinarith [hs0]
  have hps2 : p * (2 * s) ≤ (s ^ 2 / 4) * (2 * s) :=
    mul_le_mul_of_nonneg_right hps h2s
  -- s³/2 ≤ 2s²（等价于 s²(s−4) ≤ 0，因 s ≥ 0 且 s ≤ 4）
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

/-! ## 2. 主定理：`μ ≥ 1 ⟹ λ(μ;s,p) ≥ (14/9)s` -/

/-- **一般-μ 下界（充分方向）**：`1 ≤ μ` 时，
    `fourier_symbol_gen_ge_bound mu s p`（即 `λ(μ;s,p) ≥ (14/9)s`）对整个约束区域成立。

    这是待证命题 `fourier_symbol_gen_ge_bound`（`HOFVM/FourierSymbol.lean` §4）的
    一般-μ 解答：`μ = 1` 由 `fourier_symbol_ge` 给出，`μ ≥ 1` 由
    `F(μ) = F(1) + (μ−1)·T` 且 `T ≥ 0` 单调提升。 -/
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

/-! ## 3. 精确性：棋盘格是紧的（`μ < 1` 失效） -/

/-- **棋盘格紧**：`λ(μ;4,4) ≥ (14/9)·4 ⟺ 1 ≤ μ`（在 `(s,p)=(4,4)` 处下界精确刻画
    `μ ≥ 1`）。 -/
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

/-! ## 4. 精确区间：`μ ≥ 1` 是充要条件 -/

/-- **精确区间**：下界对**所有**约束区域内的 (s,p) 成立，当且仅当 `1 ≤ μ`。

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

end HOFVM

end

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.fourier_symbol_gen_mu_term_nonneg
#print axioms HOFVM.fourier_symbol_gen_ge_bound_of_ge_one
#print axioms HOFVM.fourier_symbol_gen_checkerboard_iff
#print axioms HOFVM.fourier_symbol_gen_ge_bound_uniform_iff
