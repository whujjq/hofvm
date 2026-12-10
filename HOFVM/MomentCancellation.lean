/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Lemma 1.1：多项位移恒等式（binomial shift）

对应 `docs/deepseek-audit/02-corrected-proofs.md` §1.1 的代数内核。

对单元 `L`（形心 `x_L`）、参考单元 `K`（形心 `x_K`），令 `ξ' = x - x_L`、`Δ = x_L - x_K`、
`ξ = ξ' + Δ`。形心矩展开为

    `μ_L(ξ^α) = Σ_{β ≤ α} binom(α,β) · Δ^{α-β} · m_β`，`m_β = (1/|L|)∫_L (ξ')^β dx`。

本文件在干净的多指标抽象层（`Fin d → ℝ` / `Fin d → ℕ`）上证明：

* **`binomial_shift`**：多项位移恒等式
  `monomial (ξ'+Δ) α = Σ_{β ∈ boundedMonomials α} binom(α,β)·Δ^{α-β}·monomial ξ' β`；
* `shiftedMoment_monomial`：其矩形式。

这是 Lemma 1.1 的数学核心（`|β|=1` 项在形心消失 → 和式只留 `|β|≠1` 项，从而
`|μ_L(ξ^α)| ≤ C·h^{|α|}`）。**尚未形式化**的部分（一阶矩消去的逐项界组装
`shiftedMoment_no_first_order` 与 `moment_cancellation_le`）留待后续，不作 sorry。

红灯断言：`lake env lean HOFVM/MomentCancellation.lean` 退出 0，且
`#print axioms` 仅列 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace HOFVM

open scoped BigOperators

/-! ## 多指标与单项式 -/

/-- 单项式 `ξ^α = ∏ᵢ ξᵢ^{αᵢ}`。 -/
def monomial {d : ℕ} (ξ : Fin d → ℝ) (α : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, ξ i ^ α i

/-- 多项系数 `binom(α,β) = ∏ᵢ C(αᵢ,βᵢ)`（ℝ 值）。 -/
def mChoose {d : ℕ} (α β : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, ((α i).choose (β i) : ℝ)

/-- 位移幂 `Δ^{α-β} = ∏ᵢ Δᵢ^{αᵢ-βᵢ}`。 -/
def shiftPow {d : ℕ} (Δ : Fin d → ℝ) (α β : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, Δ i ^ (α i - β i)

/-- 有界单项式集 `{β : β ≤ α}`（`βᵢ ∈ range (αᵢ+1)` 即 `βᵢ ≤ αᵢ`）。 -/
def boundedMonomials {d : ℕ} (α : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (α i + 1))

/-- 形心矩 `μ_L(ξ^α) = Σ_{β ≤ α} binom(α,β) · Δ^{α-β} · m_β`（`m` 是矩映射）。 -/
def shiftedMoment {d : ℕ} (Δ : Fin d → ℝ) (α : Fin d → ℕ) (m : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑ β ∈ boundedMonomials α, mChoose α β * shiftPow Δ α β * m β

/-! ## 多项位移恒等式（binomial shift） -/

/-- **多项位移恒等式**：`monomial (ξ'+Δ) α = Σ_{β ∈ boundedMonomials α} binom(α,β)·Δ^{α-β}·monomial ξ' β`。

    逐维 `(ξ'ᵢ + Δᵢ)^{αᵢ}` 用 `add_pow` 展开后，用 `prod_univ_sum` 交换「积」与「和」，
    再把每项 `∏ (a·b·c)` 拆成三个积的乘积（`ring`）。 -/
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

/-- `binomial_shift` 的矩形式：`shiftedMoment Δ α (monomial ξ') = monomial (ξ'+Δ) α`。 -/
theorem shiftedMoment_monomial {d : ℕ} (ξ' Δ : Fin d → ℝ) (α : Fin d → ℕ) :
    shiftedMoment Δ α (fun β => monomial ξ' β) = monomial (ξ' + Δ) α := by
  simpa [shiftedMoment] using (binomial_shift ξ' Δ α).symm

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.binomial_shift
#print axioms HOFVM.shiftedMoment_monomial
