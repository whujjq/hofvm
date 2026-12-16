/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Lemma 1.1：多项位移恒等式与一阶矩消去

对应 `docs/deepseek-audit/02-corrected-proofs.md` §1.1 的代数内核（修正版）。

对单元 `L`（形心 `x_L`）、参考单元 `K`（形心 `x_K`），令 `ξ' = x - x_L`、`Δ = x_L - x_K`、
`ξ = ξ' + Δ`。形心矩展开为

    `μ_L(ξ^α) = Σ_{β ≤ α} binom(α,β) · Δ^{α-β} · m_β`，`m_β = (1/|L|)∫_L (ξ')^β dx`。

本文件在干净的多指标抽象层（`Fin d → ℝ` / `Fin d → ℕ`）上证明：

* `binomial_shift`：多项位移恒等式
  `monomial (ξ'+Δ) α = Σ_{β ∈ boundedMonomials α} binom(α,β)·Δ^{α-β}·monomial ξ' β`；
* `shiftedMoment_monomial`：其矩形式；
* `shiftedMoment_no_first_order`：形心假设 `m β = 0`（`|β| = 1`）下消去一阶项。

**重要更正（2026-12-10）**：`μ_L(ξ^α) = O(h^{|α|})` 是**平凡界**（`β = 0` 项 `Δ^α = O(h^{|α|})`
是主项，一阶矩消去只去掉更低阶的 `|β| = 1` 项），**不额外给出 h 因子**。因此它**不能**推出
胞平均残差 `|(1/|L|)∫_L(u−π_Ku)dx| = O(h^{k+1})`：后者由 Cauchy–Schwarz + Bramble–Hilbert
给 `O(h^k)|u|_{H^{k+1}}`（`|L|^{-1/2}=O(h^{-1})` 归一化所致，见论文 Remark `rem:cellavg`
的 `u=x²`、`k=1` 反例）。故本文件只保留**恒等式**（`binomial_shift`）与**结构消去**
（`shiftedMoment_no_first_order`），不再声称一个非平凡的高阶界。

红灯断言：`lake env lean HOFVM/MomentCancellation.lean` 退出 0，且
`#print axioms` 仅列 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace HOFVM

open scoped BigOperators

/-! ## 多指标与单项式 -/

/-- 多指标总阶 `|α| = ∑ᵢ αᵢ`。 -/
def degree {d : ℕ} (α : Fin d → ℕ) : ℕ := ∑ i : Fin d, α i

/-- 单项式 `ξ^α = ∏ᵢ ξᵢ^{αᵢ}`。 -/
def monomial {d : ℕ} (ξ : Fin d → ℝ) (α : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, ξ i ^ α i

/-- 多项系数 `binom(α,β) = ∏ᵢ C(αᵢ,βᵢ)`（ℝ 值）。 -/
def mChoose {d : ℕ} (α β : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, ((α i).choose (β i) : ℝ)

/-- 位移幂 `Δ^{α-β} = ∏ᵢ Δᵢ^{αᵢ-βᵢ}`。 -/
def shiftPow {d : ℕ} (Δ : Fin d → ℝ) (α β : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, Δ i ^ (α i - β i)

/-- 有界单项式集 `{β : β ≤ α}`。 -/
def boundedMonomials {d : ℕ} (α : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (α i + 1))

/-- 形心矩 `μ_L(ξ^α) = Σ_{β ≤ α} binom(α,β) · Δ^{α-β} · m_β`。 -/
def shiftedMoment {d : ℕ} (Δ : Fin d → ℝ) (α : Fin d → ℕ) (m : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑ β ∈ boundedMonomials α, mChoose α β * shiftPow Δ α β * m β

/-! ## 多项位移恒等式（binomial shift） -/

/-- **多项位移恒等式**：`monomial (ξ'+Δ) α = Σ_{β ∈ boundedMonomials α} binom(α,β)·Δ^{α-β}·monomial ξ' β`。 -/
theorem binomial_shift {d : ℕ} (ξ' Δ : Fin d → ℝ) (α : Fin d → ℕ) :
    monomial (ξ' + Δ) α =
      ∑ β ∈ boundedMonomials α, mChoose α β * shiftPow Δ α β * monomial ξ' β := by
  unfold monomial boundedMonomials
  rw [Finset.sum_congr rfl (fun β hβ => by
        unfold mChoose shiftPow
        calc
          (∏ i : Fin d, ((α i).choose (β i) : ℝ)) * (∏ i : Fin d, Δ i ^ (α i - β i))
              * (∏ i : Fin d, ξ' i ^ β i)
            = ∏ i : Fin d, ξ' i ^ β i * Δ i ^ (α i - β i) * ((α i).choose (β i) : ℝ) := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro x hx
              ring)]
  rw [← Finset.prod_univ_sum (t := fun i => Finset.range (α i + 1))
        (f := fun i m => ξ' i ^ m * Δ i ^ (α i - m) * ((α i).choose m : ℝ))]
  apply Finset.prod_congr rfl
  intro i hi
  simpa only [Pi.add_apply] using (add_pow (ξ' i) (Δ i) (α i))

/-- `binomial_shift` 的矩形式。 -/
theorem shiftedMoment_monomial {d : ℕ} (ξ' Δ : Fin d → ℝ) (α : Fin d → ℕ) :
    shiftedMoment Δ α (fun β => monomial ξ' β) = monomial (ξ' + Δ) α := by
  simpa [shiftedMoment] using (binomial_shift ξ' Δ α).symm

/-! ## 一阶矩消去 -/

/-- **消去一阶矩**：`m β = 0`（`|β| = 1`）下，和式仅需对 `|β| ≠ 1` 的项求和。 -/
theorem shiftedMoment_no_first_order {d : ℕ} (Δ : Fin d → ℝ) (α : Fin d → ℕ) (m : (Fin d → ℕ) → ℝ)
    (hm1 : ∀ β : Fin d → ℕ, degree β = 1 → m β = 0) :
    shiftedMoment Δ α m =
      ∑ β ∈ (boundedMonomials α).filter (fun β => degree β ≠ 1),
        mChoose α β * shiftPow Δ α β * m β := by
  unfold shiftedMoment
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro β hβ
  by_cases h : degree β = 1
  · simp [h, hm1 β h]
  · simp [h]

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.binomial_shift
#print axioms HOFVM.shiftedMoment_monomial
#print axioms HOFVM.shiftedMoment_no_first_order
