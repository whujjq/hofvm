/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import CMath.Stability.DiscreteCoercivity

/-!
# 离散 Poincaré 逆不等式（Dirichlet 版，纯 ℚ 无根号）

「去公理化 Bramble-Hilbert」目标 B 的关键桥梁：连接离散 H¹ 半范数 `discrete_H1_sq`
（边差分平方和）与顶点 L² 范数（顶点值平方和）。

**定理（Dirichlet 版）**：若 `u 0 = 0`，则

  `∑_σ (u σ)² ≤ n² · ∑_σ (δ u σ)²`。

**证明结构**（Fin n 循环）：

1. 把 `Fin n` 上的函数零延拓到 `ℕ`（`extend`），并定义 `ℕ` 指标化的边差分 `edgeDiff`
   （超出范围取 0）；
2. 非循环路径恒等式（`path_identity`）：`u σ = u 0 - ∑_{k < σ} δ u k`（对 `u 0 = 0`
   即 `u σ = -∑_{k<σ} δ u k`），用 `Finset.sum_range_sub'` 的望远镜和式；
3. Cauchy-Schwarz（`sq_sum_le_card_mul_sum_sq`）：`(∑_{k<σ} a k)² ≤ σ · ∑_{k<σ} (a k)²`；
4. 部分和 ≤ 全和 + `σ ≤ n`：`σ · ∑_{k<σ} (δ u k)² ≤ n · discrete_H1_sq u`；
5. 对 `σ` 求和：`∑_σ (u σ)² ≤ n · (n · discrete_H1_sq u) = n² · discrete_H1_sq u`。

常数取 `n²`（比保守估计 `n³` 更优）。全部在 ℚ 上，无根号。
-/

namespace CMath.Approximation

open scoped BigOperators

/-- 把 `Fin n` 上的函数零延拓到 `ℕ`（路径累加的辅助函数）。 -/
def extend {n : ℕ} (u : Fin n → ℚ) (k : ℕ) : ℚ :=
  if h : k < n then u ⟨k, h⟩ else 0

/-- `ℕ` 指标化的边差分（超出范围取 0），用于沿 `0 → 1 → …` 的非循环路径累加。 -/
def edgeDiff {n : ℕ} (u : Fin n → ℚ) (k : ℕ) : ℚ :=
  if h : k < n then CMath.Scheme.delta u ⟨k, h⟩ else 0

/-- 在定义域内的延拓值。 -/
lemma extend_of_lt {n : ℕ} (u : Fin n → ℚ) (k : ℕ) (hk : k < n) :
    extend u k = u ⟨k, hk⟩ := by
  simp [extend, hk]

/-- 在定义域内的边差分值。 -/
lemma edgeDiff_of_lt {n : ℕ} (u : Fin n → ℚ) (k : ℕ) (hk : k < n) :
    edgeDiff u k = CMath.Scheme.delta u ⟨k, hk⟩ := by
  simp [edgeDiff, hk]

/-- 非循环边差分：`delta u ⟨k, hk⟩ = u ⟨k, hk⟩ - u ⟨k+1, hk'⟩`（`k+1 < n` 时轮转不绕回）。 -/
lemma delta_nat {n : ℕ} [NeZero n] (u : Fin n → ℚ) (k : ℕ) (hk : k < n) (hk' : k + 1 < n) :
    CMath.Scheme.delta u ⟨k, hk⟩ = u ⟨k, hk⟩ - u ⟨k + 1, hk'⟩ := by
  unfold CMath.Scheme.delta
  rw [finRotate_apply]
  congr 1
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  simpa [Fin.val_one] using (Nat.mod_eq_of_lt hk')

/-- 延拓差 = 边差分（非循环范围）。 -/
lemma extend_sub_eq_edgeDiff {n : ℕ} [NeZero n] (u : Fin n → ℚ) (k : ℕ)
    (hk : k < n) (hk' : k + 1 < n) :
    extend u k - extend u (k + 1) = edgeDiff u k := by
  rw [edgeDiff_of_lt u k hk]
  rw [delta_nat u k hk hk']
  rw [extend_of_lt u k hk, extend_of_lt u (k + 1) hk']

/-- 延拓在 0 处的值与 `u 0` 一致。 -/
lemma extend_zero {n : ℕ} [NeZero n] (u : Fin n → ℚ) : extend u 0 = u 0 := by
  rw [extend_of_lt u 0 (Nat.pos_of_ne_zero (NeZero.ne n))]
  congr 1

/-- 延拓在 `(σ : ℕ)` 处的值与 `u σ` 一致。 -/
lemma extend_val {n : ℕ} (u : Fin n → ℚ) (σ : Fin n) : extend u (σ : ℕ) = u σ := by
  rw [extend_of_lt u (σ : ℕ) σ.isLt]

/-- 路径恒等式：`u σ = u 0 - ∑_{k<σ} δ u k`（沿非循环路径 `0 → σ` 累加）。 -/
lemma path_identity {n : ℕ} [NeZero n] (u : Fin n → ℚ) (σ : Fin n) :
    u σ = u 0 - ∑ k ∈ Finset.range (σ : ℕ), edgeDiff u k := by
  calc
    u σ = u 0 - (u 0 - u σ) := by ring
    _ = u 0 - (extend u 0 - extend u (σ : ℕ)) := by
      rw [extend_zero u, extend_val u σ]
    _ = u 0 - ∑ k ∈ Finset.range (σ : ℕ), (extend u k - extend u (k + 1)) := by
      rw [Finset.sum_range_sub']
    _ = u 0 - ∑ k ∈ Finset.range (σ : ℕ), edgeDiff u k := by
      congr 1
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hk' : k < n := lt_trans (Finset.mem_range.mp hk) σ.isLt
      have hk'' : k + 1 < n := by
        exact lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_range.mp hk)) σ.isLt
      exact extend_sub_eq_edgeDiff u k hk' hk''

/-- **离散 Poincaré（Dirichlet 版）**：`u 0 = 0` 时顶点值平方和被边差分平方和控制，
常数为 `n²`。 -/
theorem discrete_poincare {n : ℕ} [NeZero n] (u : Fin n → ℚ) (h0 : u 0 = 0) :
    (∑ σ : Fin n, (u σ)^2) ≤ (n : ℚ)^2 * CMath.Stability.discrete_H1_sq u := by
  -- 逐点 Cauchy-Schwarz：`(u σ)² ≤ σ · ∑_{k<σ} (δ u k)²`
  have hpoint : ∀ σ : Fin n,
      (u σ)^2 ≤ (σ : ℚ) * (∑ k ∈ Finset.range (σ : ℕ), (edgeDiff u k)^2) := by
    intro σ
    rw [path_identity u σ, h0]
    have hsq : (0 - ∑ k ∈ Finset.range (σ : ℕ), edgeDiff u k)^2
        = (∑ k ∈ Finset.range (σ : ℕ), edgeDiff u k)^2 := by
      ring
    rw [hsq]
    simpa [Finset.card_range] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range (σ : ℕ)) (f := edgeDiff u))
  -- 部分和 ≤ 全和
  have hinner : ∀ σ : Fin n,
      (∑ k ∈ Finset.range (σ : ℕ), (edgeDiff u k)^2) ≤ CMath.Stability.discrete_H1_sq u := by
    intro σ
    have hsub : Finset.range (σ : ℕ) ⊆ Finset.range n := by
      rw [Finset.range_subset]
      intro x hx
      exact Finset.mem_range.mpr (lt_trans hx σ.isLt)
    calc
      (∑ k ∈ Finset.range (σ : ℕ), (edgeDiff u k)^2)
          ≤ ∑ k ∈ Finset.range n, (edgeDiff u k)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro k hk hk'; exact sq_nonneg (edgeDiff u k))
      _ = ∑ τ : Fin n, (CMath.Scheme.delta u τ)^2 := by
        rw [← Fin.sum_univ_eq_sum_range (f := fun k : ℕ => (edgeDiff u k)^2)]
        apply Finset.sum_congr rfl
        intro τ hτ
        have hτ' : (edgeDiff u (τ : ℕ))^2 = (CMath.Scheme.delta u τ)^2 := by
          rw [edgeDiff_of_lt u (τ : ℕ) τ.isLt]
        exact hτ'
      _ = CMath.Stability.discrete_H1_sq u := by
        rfl
  -- 逐点合成：`(u σ)² ≤ n · discrete_H1_sq u`
  have hpt : ∀ σ : Fin n, (u σ)^2 ≤ (n : ℚ) * CMath.Stability.discrete_H1_sq u := by
    intro σ
    have hp := hpoint σ
    have hi := hinner σ
    have hσn : (σ : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (Nat.le_of_lt σ.isLt)
    have hstep : (σ : ℚ) * (∑ k ∈ Finset.range (σ : ℕ), (edgeDiff u k)^2)
        ≤ (n : ℚ) * CMath.Stability.discrete_H1_sq u := by
      calc
        (σ : ℚ) * (∑ k ∈ Finset.range (σ : ℕ), (edgeDiff u k)^2)
            ≤ (n : ℚ) * (∑ k ∈ Finset.range (σ : ℕ), (edgeDiff u k)^2) := by
              exact mul_le_mul_of_nonneg_right hσn (by
                exact Finset.sum_nonneg (by intro k hk; exact sq_nonneg (edgeDiff u k)))
        _ ≤ (n : ℚ) * CMath.Stability.discrete_H1_sq u := by
              exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)
    exact le_trans hp hstep
  -- 对 σ 求和
  calc
    (∑ σ : Fin n, (u σ)^2) ≤ ∑ σ : Fin n, (n : ℚ) * CMath.Stability.discrete_H1_sq u := by
      exact Finset.sum_le_sum (by intro σ hσ; exact hpt σ)
    _ = (n : ℚ)^2 * CMath.Stability.discrete_H1_sq u := by
      rw [Finset.sum_const, Finset.card_fin]
      rw [nsmul_eq_mul]
      ring

end CMath.Approximation

-- 红灯断言：主定理无 sorry，axioms 干净。
#print axioms CMath.Approximation.discrete_poincare
#print axioms CMath.Approximation.path_identity

-- 自检：n=4, u=[0,1,2,3]，验证 `∑ (u σ)² = 14 ≤ 16 · 12 = 192`。
#eval
  let u : Fin 4 → ℚ := ![0, 1, 2, 3]
  ((∑ σ : Fin 4, (u σ)^2) ≤ (4 : ℚ)^2 * CMath.Stability.discrete_H1_sq u)
