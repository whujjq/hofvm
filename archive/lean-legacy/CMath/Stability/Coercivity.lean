/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Stability.Lemma34
import CMath.Scheme.Positive

/-!
# Lemma 3.5 强制性上下界（无根号 ℚ 版）

论文 Lemma 3.5：`c α |δ|² ≤ δᵀ A_K δ ≤ c̄ β |δ|²`，
`c = ρ²/(2C₀²)`，`c̄ = (9/2)N*κ²`，`C₀ = √(N*(1+8N*/(3ρ³)))`，`κ = 1/ρ + 2√N*/(3ρ²)`。
ℚ 上避开 sqrt：

* `C0_sq Nstar ρ = N* (1 + 8N*/(3ρ³))²`（C₀² 本身，与 Lemma 3.4 主定理常数一致）。
* `kappa_sq Nstar ρ = (1/ρ + 2N*/(3ρ³))²`（用 N* 代替 √N*、ρ³ 代替 ρ² 的**保守放大**，
  见 `kappa_dominates`：放大后的常数确实支配实际系数）。

## 证明链

**上界** `δᵀAδ ≤ c̄ β |δ|²`：

1. `Lambda_PD_upper`：`Λ ≤ βI` 时 `B(δ,δ) = Σ S GᵀΛG ≤ β Σ S|G|²`。
2. `G_bound_by_delta`：`|G_σ|² ≤ 9 κ_sq |δ|²/h²`（从 G 定义链：
   `|g|² ≤ gCoef·|δ|²/h²`（Cauchy–Schwarz + `|K| ≥ (3/2)ρ²h²`），
   `|w|² ≤ (2 gCoef+2)|δ|²`，`|(w/|σ|²)e|² ≤ (2 gCoef+2)|δ|²/(ρ²h²)`，
   `|ς|² ≤ (2 gCoef+2/ρ²)|δ|²/h²`（`corr_term_bound`），三角不等式 + `kappa_dominates`）。
3. `sum_SG_sq_le`：`Σ S|G|² ≤ |K|·9κ_sq |δ|²/h²`；
   粗界 `|K| ≤ N*h²/2`（假设 `hK`，由 `S_σ ≤ h²/2` 与 `n ≤ N*` 可得）给 `(9/2)N*κ_sq |δ|²`。

**下界** `c α |δ|² ≤ δᵀAδ`：

1. `Lambda_PD_lower`：`Λ ≥ αI` 时 `α Σ S|G|² ≤ B(δ,δ)`。
2. `Σ S|G|² ≥ (min S)(max|G|²) ≥ ½ρ²h²·max|G|²`（`ringArea_ge` + 取最大边）。
3. Lemma 3.4 `g_controls_delta`：`|δ|² ≤ C₀_sq h² max|G|²`，即
   `max|G|² ≥ |δ|²/(C₀_sq h²)`。
4. 组合：`δᵀAδ ≥ α·½ρ²h²·|δ|²/(C₀_sq h²) = α ρ²|δ|²/(2 C₀_sq)`。

主定理 `coercivity_local`（`quad_form_AK` 把 `ΣΣ δσ AK στ δτ` 换成 `B(δ,δ)`）。
无根号约定：`|σ|² = lensq`，全部 ℚ。本文件只用
`propext / Classical.choice / Quot.sound`（见文件末尾 `#print axioms`）。
-/

namespace CMath.Stability

open scoped BigOperators

/-! ## 0. 常数（无根号） -/

/-- `C₀² = N* (1 + 8N*/(3ρ³))²`（Lemma 3.4 常数 C₀ 的平方形式）。 -/
def C0_sq (Nstar ρ : ℚ) : ℚ := Nstar * (1 + 8 * Nstar / (3 * ρ^3))^2

/-- `κ² = (1/ρ + 2N*/(3ρ³))²`（论文 `κ = 1/ρ + 2√N*/(3ρ²)` 的保守放大）。 -/
def kappa_sq (Nstar ρ : ℚ) : ℚ := (1 / ρ + 2 * Nstar / (3 * ρ^3))^2

/-- `g` 的系数：`|g_K|² ≤ gCoef · |δ|²/h²`。 -/
def gCoef (Nstar ρ : ℚ) : ℚ := 4 * Nstar / (9 * ρ^4)

/-! ## 1. 点积辅助 -/

/-- `|−a|² = |a|²`。 -/
lemma dot_neg_self (a : CMath.Pt) : CMath.dot (-a) (-a) = CMath.dot a a := by
  simp only [CMath.dot, Pi.neg_apply]
  ring

/-- `|a+b|² ≤ 2|a|² + 2|b|²`。 -/
lemma dot_add_two (a b : CMath.Pt) :
    CMath.dot (a + b) (a + b) ≤ 2 * CMath.dot a a + 2 * CMath.dot b b := by
  simp only [CMath.dot, Pi.add_apply]
  nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]

/-- `|a+b+c|² ≤ 3(|a|² + |b|² + |c|²)`。 -/
lemma dot_three_sq_le (a b c : CMath.Pt) :
    CMath.dot (a + b + c) (a + b + c)
      ≤ 3 * (CMath.dot a a + CMath.dot b b + CMath.dot c c) := by
  simp only [CMath.dot, Pi.add_apply]
  nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (b 0 - c 0), sq_nonneg (a 0 - c 0),
    sq_nonneg (a 1 - b 1), sq_nonneg (b 1 - c 1), sq_nonneg (a 1 - c 1)]

/-- 向量 Cauchy–Schwarz：`|∑ a_σ x_σ|² ≤ (∑ a_σ²)(∑ |x_σ|²)`。 -/
lemma dot_sum_smul_sq_le {n : ℕ} (a : Fin n → ℚ) (x : Fin n → CMath.Pt) :
    CMath.dot (∑ σ : Fin n, a σ • x σ) (∑ σ : Fin n, a σ • x σ)
      ≤ (∑ σ : Fin n, a σ ^ 2) * (∑ σ : Fin n, CMath.dot (x σ) (x σ)) := by
  have h0 : (∑ σ : Fin n, a σ • x σ) 0 = ∑ σ : Fin n, a σ * x σ 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ σ : Fin n, a σ • x σ) 1 = ∑ σ : Fin n, a σ * x σ 1 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hc0 : (∑ σ : Fin n, a σ * x σ 0) ^ 2
      ≤ (∑ σ : Fin n, a σ ^ 2) * (∑ σ : Fin n, (x σ 0) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun σ => a σ) (fun σ => x σ 0)
  have hc1 : (∑ σ : Fin n, a σ * x σ 1) ^ 2
      ≤ (∑ σ : Fin n, a σ ^ 2) * (∑ σ : Fin n, (x σ 1) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun σ => a σ) (fun σ => x σ 1)
  have hsplit : (∑ σ : Fin n, CMath.dot (x σ) (x σ))
      = (∑ σ : Fin n, x σ 0 ^ 2) + (∑ σ : Fin n, x σ 1 ^ 2) := by
    simp only [CMath.dot, pow_two]
    exact Finset.sum_add_distrib
  simp only [CMath.dot] at hsplit ⊢
  rw [h0, h1]
  have hp : (∑ σ : Fin n, a σ * x σ 0) * ∑ σ : Fin n, a σ * x σ 0
      = (∑ σ : Fin n, a σ * x σ 0) ^ 2 := by ring
  have hq : (∑ σ : Fin n, a σ * x σ 1) * ∑ σ : Fin n, a σ * x σ 1
      = (∑ σ : Fin n, a σ * x σ 1) ^ 2 := by ring
  rw [hp, hq, hsplit, mul_add]
  linarith [hc0, hc1]

/-! ## 2. 常数支配：组装系数 ≤ 9 κ_sq -/

/-- 组装系数的支配：`3(gCoef + (2gCoef+2)/ρ² + (2gCoef + 2/ρ²)) ≤ 9 κ²`。 -/
lemma kappa_dominates (Nstar ρ : ℚ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar) :
    3 * (gCoef Nstar ρ + (2 * gCoef Nstar ρ + 2) / ρ^2
      + (2 * gCoef Nstar ρ + 2 / ρ^2))
    ≤ 9 * kappa_sq Nstar ρ := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hNpos : 0 < Nstar := lt_of_lt_of_le (by norm_num) hN3
  have h6 : 0 < ρ^6 := by positivity
  -- 两边乘 ρ⁶ 化多项式
  have key : (3 * (gCoef Nstar ρ + (2 * gCoef Nstar ρ + 2) / ρ^2
        + (2 * gCoef Nstar ρ + 2 / ρ^2))) * ρ^6
      = 12 * ρ^4 + 4 * Nstar * ρ^2 + 8 * Nstar / 3 := by
    unfold gCoef
    field_simp [hρ0]
    ring
  have key2 : (9 * kappa_sq Nstar ρ) * ρ^6
      = 9 * ρ^4 + 12 * Nstar * ρ^2 + 4 * Nstar^2 := by
    unfold kappa_sq
    field_simp [hρ0]
    ring
  have hcleared : 12 * ρ^4 + 4 * Nstar * ρ^2 + 8 * Nstar / 3
      ≤ 9 * ρ^4 + 12 * Nstar * ρ^2 + 4 * Nstar^2 := by
    have e1 : 0 ≤ Nstar * ρ^2 := mul_nonneg (le_of_lt hNpos) (sq_nonneg ρ)
    have e2 : (28 : ℚ) ≤ 4 * Nstar^2 - 8 * Nstar / 3 := by
      nlinarith [hN3, sq_nonneg (Nstar - 3)]
    have e3 : ρ^4 ≤ 1 := by
      have hρ2 : ρ^2 ≤ 1 := by
        have hmul : (ρ - 1) * (ρ + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hρ1]) (by linarith [hρ])
        nlinarith
      have hsq : ρ^2 * ρ^2 ≤ (1 : ℚ) * 1 :=
        mul_le_mul hρ2 hρ2 (sq_nonneg ρ) (by norm_num)
      nlinarith
    nlinarith [e1, e2, e3]
  apply le_of_mul_le_mul_right _ h6
  rw [key, key2]
  exact hcleared

/-! ## 3. G_bound_by_delta：|G_σ|² ≤ 9 κ_sq |δ|²/h² -/

/-- **`G_bound_by_delta`**：从 G 定义链（Lemma 3.4 工具）得
  `|G_σ|² ≤ 9 κ_sq |δ|² / h²`，`|δ|² = ∑_τ δ_τ²`。 -/
lemma G_bound_by_delta {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (h Nstar ρ : ℚ)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (hn : 3 ≤ n) (hnstar : (n : ℚ) ≤ Nstar)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < CMath.Mesh.lensq v σ)
    (hlensq_h : ∀ σ, CMath.Mesh.lensq v σ ≤ h^2)
    (hnstar_h : ∀ σ, CMath.dot (CMath.nstar v σ) (CMath.nstar v σ) ≤ h^2)
    (hsr : CMath.Coercivity.shapeRegular v h ρ) :
    ∀ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)
      ≤ 9 * kappa_sq Nstar ρ * (∑ τ : Fin n, (δ τ)^2) / h^2 := by
  intro σ
  set D2 : ℚ := (∑ τ : Fin n, (δ τ)^2) with hD2
  set X : CMath.Pt := (∑ τ : Fin n, δ τ • CMath.nstar v τ) with hX
  have hD2pos : 0 ≤ D2 := by
    rw [hD2]
    exact Finset.sum_nonneg (fun τ _ => sq_nonneg (δ τ))
  have hNpos : 0 < Nstar := lt_of_lt_of_le (by norm_num) hN3
  -- (1) |g|² ≤ gCoef · D2 / h²
  have hg : CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
      ≤ gCoef Nstar ρ * D2 / h^2 := by
    have hXX : CMath.dot X X
        ≤ D2 * (∑ τ : Fin n, CMath.dot (CMath.nstar v τ) (CMath.nstar v τ)) := by
      rw [hX, hD2]
      exact dot_sum_smul_sq_le δ (CMath.nstar v)
    have hNsum : (∑ τ : Fin n, CMath.dot (CMath.nstar v τ) (CMath.nstar v τ))
        ≤ (n : ℚ) * h^2 := by
      have h1 : (∑ τ : Fin n, CMath.dot (CMath.nstar v τ) (CMath.nstar v τ))
          ≤ ∑ τ : Fin n, h^2 := Finset.sum_le_sum (fun τ _ => hnstar_h τ)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hX2 : CMath.dot X X ≤ Nstar * h^2 * D2 := by
      have h1 : D2 * (∑ τ : Fin n, CMath.dot (CMath.nstar v τ) (CMath.nstar v τ))
          ≤ D2 * ((n : ℚ) * h^2) := mul_le_mul_of_nonneg_left hNsum hD2pos
      have h2 : D2 * ((n : ℚ) * h^2) ≤ D2 * (Nstar * h^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnstar (sq_nonneg h)) hD2pos
      nlinarith [hXX, h1, h2]
    have hgK : CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
        = (CMath.area v)⁻¹ * (CMath.area v)⁻¹ * CMath.dot X X := by
      rw [hX]
      unfold CMath.CellMatrix.gKδ
      rw [dot_smul_self, dot_neg_self]
    have hA := CMath.Coercivity.area_ge v h ρ hn (le_of_lt hρ) hS hsr
    have hA2 : (9 / 4 : ℚ) * ρ^4 * h^4 ≤ CMath.area v * CMath.area v := by
      have hnn : 0 ≤ (3 / 2 : ℚ) * ρ^2 * h^2 := by positivity
      have hsq := mul_le_mul hA hA hnn (le_of_lt harea)
      have hpow : ((3 / 2 : ℚ) * ρ^2 * h^2) * ((3 / 2 : ℚ) * ρ^2 * h^2)
          = (9 / 4 : ℚ) * ρ^4 * h^4 := by ring
      rw [hpow] at hsq
      exact hsq
    have hstep : CMath.dot X X * (9 * ρ^4 * h^2)
        ≤ 4 * Nstar * D2 * (CMath.area v * CMath.area v) := by
      have e1 : 0 ≤ 9 * ρ^4 * h^2 := by positivity
      have e2 : 0 ≤ 4 * Nstar * D2 :=
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 4) (le_of_lt hNpos)) hD2pos
      have h1 : CMath.dot X X * (9 * ρ^4 * h^2)
          ≤ (Nstar * h^2 * D2) * (9 * ρ^4 * h^2) :=
        mul_le_mul_of_nonneg_right hX2 e1
      have h2 : (4 * Nstar * D2) * ((9 / 4 : ℚ) * ρ^4 * h^4)
          ≤ (4 * Nstar * D2) * (CMath.area v * CMath.area v) :=
        mul_le_mul_of_nonneg_left hA2 e2
      have heq : (Nstar * h^2 * D2) * (9 * ρ^4 * h^2)
          = (4 * Nstar * D2) * ((9 / 4 : ℚ) * ρ^4 * h^4) := by ring
      nlinarith [h1, h2, heq]
    have hall : CMath.dot X X * (9 * ρ^4 * h^2)
        = CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
            * (9 * ρ^4 * h^2) * (CMath.area v * CMath.area v) := by
      rw [hgK]
      field_simp [ne_of_gt harea]
      -- (goal already closed by previous tactic)
    have hprod : CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
          * (9 * ρ^4 * h^2) * (CMath.area v * CMath.area v)
        ≤ 4 * Nstar * D2 * (CMath.area v * CMath.area v) := by
      rw [← hall]
      exact hstep
    have hcleared : CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
        * (9 * ρ^4 * h^2) ≤ 4 * Nstar * D2 :=
      le_of_mul_le_mul_right hprod (mul_pos harea harea)
    have hpos2 : 0 < 9 * ρ^4 * h^2 := by positivity
    have hcancel : (gCoef Nstar ρ * D2 / h^2) * (9 * ρ^4 * h^2) = 4 * Nstar * D2 := by
      unfold gCoef
      field_simp [hρ.ne', hpos.ne']
      -- (goal already closed by previous tactic)
    apply le_of_mul_le_mul_right _ hpos2
    rw [hcancel]
    exact hcleared
  -- (2) |w_σ|² ≤ (2 gCoef + 2) D2
  have hw : (CMath.CellMatrix.wδ v δ σ)^2 ≤ (2 * gCoef Nstar ρ + 2) * D2 := by
    have hcs : (CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ))^2
        ≤ CMath.Mesh.lensq v σ * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ) := by
      have h0 := CMath.Stability.cauchy_sq (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ)
      have hls : CMath.dot (CMath.edgeVector v σ) (CMath.edgeVector v σ)
          = CMath.Mesh.lensq v σ := rfl
      have h0' : CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ) ^ 2
          ≤ CMath.dot (CMath.edgeVector v σ) (CMath.edgeVector v σ)
              * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ) := by
        rw [pow_two]
        exact h0
      rw [hls] at h0'
      exact h0'
    have hcs2 : (CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ))^2
        ≤ h^2 * (gCoef Nstar ρ * D2 / h^2) := by
      have h2a : CMath.Mesh.lensq v σ * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
          ≤ h^2 * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ) :=
        mul_le_mul_of_nonneg_right (hlensq_h σ) (dot_self_nonneg _)
      have h2b : h^2 * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
          ≤ h^2 * (gCoef Nstar ρ * D2 / h^2) :=
        mul_le_mul_of_nonneg_left hg (sq_nonneg h)
      nlinarith [hcs, h2a, h2b]
    have hδ2 : (δ σ)^2 ≤ D2 := by
      rw [hD2]
      exact Finset.single_le_sum (fun τ _ => sq_nonneg (δ τ)) (Finset.mem_univ σ)
    have hwsq : (CMath.CellMatrix.wδ v δ σ)^2
        ≤ 2 * (CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ))^2 + 2 * (δ σ)^2 := by
      have hsum : (CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ) + δ σ)^2
          ≤ 2 * (CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ))^2 + 2 * (δ σ)^2 := by
        nlinarith [sq_nonneg (CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ) - δ σ)]
      rw [CMath.CellMatrix.wδ]
      exact hsum
    have h2 : 2 * (CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ))^2 + 2 * (δ σ)^2
        ≤ 2 * (h^2 * (gCoef Nstar ρ * D2 / h^2)) + 2 * D2 := by
      nlinarith [hcs2, hδ2]
    have hident : 2 * (h^2 * (gCoef Nstar ρ * D2 / h^2)) + 2 * D2
        = (2 * gCoef Nstar ρ + 2) * D2 := by
      field_simp [hpos.ne']
      -- (goal already closed by previous tactic)
    nlinarith [hwsq, h2, hident]
  -- (3) |(w/|σ|²)e|² ≤ (2 gCoef + 2) D2/(ρ²h²)
  have hmid : CMath.dot
        ((CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ)
        ((CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ)
      ≤ (2 * gCoef Nstar ρ + 2) * D2 / (ρ^2 * h^2) := by
    have hsm : CMath.dot
          ((CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ)
          ((CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ)
        = (CMath.CellMatrix.wδ v δ σ)^2 / CMath.Mesh.lensq v σ := by
      rw [dot_smul_self]
      rw [show CMath.dot (CMath.edgeVector v σ) (CMath.edgeVector v σ)
          = CMath.Mesh.lensq v σ from rfl]
      rw [lensq_bridge]
      field_simp [ne_of_gt (hlensq_pos σ)]
      -- (goal already closed by previous tactic)
    have hL : ρ^2 * h^2 ≤ CMath.Mesh.lensq v σ := hsr.1 σ
    have h1 : (CMath.CellMatrix.wδ v δ σ)^2 / CMath.Mesh.lensq v σ
        ≤ (CMath.CellMatrix.wδ v δ σ)^2 / (ρ^2 * h^2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hL
    have h2 : (CMath.CellMatrix.wδ v δ σ)^2 / (ρ^2 * h^2)
        ≤ (2 * gCoef Nstar ρ + 2) * D2 / (ρ^2 * h^2) :=
      div_le_div_of_nonneg_right hw (by positivity)
    rw [hsm]
    nlinarith [h1, h2]
  -- (4) |ς|² ≤ (2 gCoef + 2/ρ²) D2/h²（corr_term_bound）
  set f : Fin n → CMath.Pt := (fun τ => CMath.CellMatrix.gKδ v δ
      + (δ τ / CMath.Scheme.lensq v τ) • CMath.edgeVector v τ) with hfdef
  have hfeq : ∀ τ : Fin n, CMath.CellMatrix.wδ v δ τ
      = CMath.dot (CMath.edgeVector v τ) (f τ) := by
    intro τ
    simp only [CMath.CellMatrix.wδ, hfdef]
    rw [CMath.CellMatrix.dot_add, CMath.CellMatrix.dot_smul]
    have hls : CMath.dot (CMath.edgeVector v τ) (CMath.edgeVector v τ)
        = CMath.Mesh.lensq v τ := rfl
    rw [hls, lensq_bridge]
    rw [div_mul_cancel₀ (δ τ) (ne_of_gt (hlensq_pos τ))]
  have hf : ∀ τ : Fin n, CMath.dot (f τ) (f τ)
      ≤ (2 * gCoef Nstar ρ + 2 / ρ^2) * D2 / h^2 := by
    intro τ
    have hsm : CMath.dot
          ((δ τ / CMath.Scheme.lensq v τ) • CMath.edgeVector v τ)
          ((δ τ / CMath.Scheme.lensq v τ) • CMath.edgeVector v τ)
        = (δ τ)^2 / CMath.Mesh.lensq v τ := by
      rw [dot_smul_self]
      rw [show CMath.dot (CMath.edgeVector v τ) (CMath.edgeVector v τ)
          = CMath.Mesh.lensq v τ from rfl]
      rw [lensq_bridge]
      field_simp [ne_of_gt (hlensq_pos τ)]
    have hδ2 : (δ τ)^2 ≤ D2 := by
      rw [hD2]
      exact Finset.single_le_sum (fun τ' _ => sq_nonneg (δ τ')) (Finset.mem_univ τ)
    have hL : ρ^2 * h^2 ≤ CMath.Mesh.lensq v τ := hsr.1 τ
    have hm1 : (δ τ)^2 / CMath.Mesh.lensq v τ ≤ D2 / (ρ^2 * h^2) := by
      have h1 : (δ τ)^2 / CMath.Mesh.lensq v τ ≤ (δ τ)^2 / (ρ^2 * h^2) :=
        div_le_div_of_nonneg_left (sq_nonneg (δ τ)) (by positivity) hL
      have h2 : (δ τ)^2 / (ρ^2 * h^2) ≤ D2 / (ρ^2 * h^2) :=
        div_le_div_of_nonneg_right hδ2 (by positivity)
      nlinarith
    have hcs : (CMath.dot (CMath.edgeVector v τ) (CMath.CellMatrix.gKδ v δ))^2
        ≤ h^2 * (gCoef Nstar ρ * D2 / h^2) := by
      have h0 := CMath.Stability.cauchy_sq (CMath.edgeVector v τ) (CMath.CellMatrix.gKδ v δ)
      have hls : CMath.dot (CMath.edgeVector v τ) (CMath.edgeVector v τ)
          = CMath.Mesh.lensq v τ := rfl
      have hcs1 : (CMath.dot (CMath.edgeVector v τ) (CMath.CellMatrix.gKδ v δ))^2
          ≤ CMath.Mesh.lensq v τ * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ) := by
        rw [← hls, pow_two]
        exact h0
      have h2a : CMath.Mesh.lensq v τ * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
          ≤ h^2 * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ) :=
        mul_le_mul_of_nonneg_right (hlensq_h τ) (dot_self_nonneg _)
      have h2b : h^2 * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
          ≤ h^2 * (gCoef Nstar ρ * D2 / h^2) :=
        mul_le_mul_of_nonneg_left hg (sq_nonneg h)
      nlinarith [hcs1, h2a, h2b]
    have hfsq : CMath.dot (f τ) (f τ)
        ≤ 2 * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
          + 2 * ((δ τ)^2 / CMath.Mesh.lensq v τ) := by
      simp only [hfdef]
      have hadd := dot_add_two (CMath.CellMatrix.gKδ v δ)
        ((δ τ / CMath.Scheme.lensq v τ) • CMath.edgeVector v τ)
      rw [hsm] at hadd
      exact hadd
    have hstep : CMath.dot (f τ) (f τ)
        ≤ 2 * (gCoef Nstar ρ * D2 / h^2) + 2 * (D2 / (ρ^2 * h^2)) := by
      nlinarith [hfsq, hg, hm1]
    have hident : 2 * (gCoef Nstar ρ * D2 / h^2) + 2 * (D2 / (ρ^2 * h^2))
        = (2 * gCoef Nstar ρ + 2 / ρ^2) * D2 / h^2 := by
      field_simp [hρ.ne', hpos.ne']
    nlinarith [hstep, hident]
  have hzform : CMath.CellMatrix.zetaδ v δ = (CMath.area v)⁻¹ • (∑ τ : Fin n,
      ((CMath.ringArea v τ / CMath.Mesh.lensq v τ) * CMath.dot (CMath.edgeVector v τ) (f τ))
        • CMath.edgeVector v τ) := by
    unfold CMath.CellMatrix.zetaδ
    refine congrArg (fun t : CMath.Pt => (CMath.area v)⁻¹ • t) ?_
    refine Finset.sum_congr rfl ?_
    intro τ _
    rw [lensq_bridge, hfeq τ, smul_smul]
  have hzeta : CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
      ≤ (2 * gCoef Nstar ρ + 2 / ρ^2) * D2 / h^2 := by
    rw [hzform]
    exact CMath.Stability.corr_term_bound v f ((2 * gCoef Nstar ρ + 2 / ρ^2) * D2 / h^2)
      harea hS hlensq_pos hf
  -- (5) 组装
  set m : CMath.Pt := (CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ)
      • CMath.edgeVector v σ with hmdef
  have hGform : CMath.CellMatrix.Gδ v δ σ
      = CMath.CellMatrix.gKδ v δ + -m + CMath.CellMatrix.zetaδ v δ := by
    rw [hmdef]
    simp only [CMath.CellMatrix.Gδ, sub_eq_add_neg]
  have hG3 : CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)
      ≤ 3 * (CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
          + CMath.dot m m
          + CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)) := by
    rw [hGform]
    have h3 := dot_three_sq_le (CMath.CellMatrix.gKδ v δ) (-m) (CMath.CellMatrix.zetaδ v δ)
    rw [dot_neg_self] at h3
    exact h3
  have hmid' : CMath.dot m m ≤ (2 * gCoef Nstar ρ + 2) * D2 / (ρ^2 * h^2) := by
    rw [hmdef]
    exact hmid
  have hcoef : 3 * (gCoef Nstar ρ + (2 * gCoef Nstar ρ + 2) / ρ^2
      + (2 * gCoef Nstar ρ + 2 / ρ^2)) ≤ 9 * kappa_sq Nstar ρ :=
    kappa_dominates Nstar ρ hρ hρ1 hN3
  have hnonneg : 0 ≤ D2 / h^2 := div_nonneg hD2pos (sq_nonneg h)
  calc CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)
      ≤ 3 * (CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
          + CMath.dot m m
          + CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)) := hG3
    _ ≤ 3 * (gCoef Nstar ρ * D2 / h^2 + (2 * gCoef Nstar ρ + 2) * D2 / (ρ^2 * h^2)
          + (2 * gCoef Nstar ρ + 2 / ρ^2) * D2 / h^2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          nlinarith [hg, hmid', hzeta]
    _ = 3 * (gCoef Nstar ρ + (2 * gCoef Nstar ρ + 2) / ρ^2
          + (2 * gCoef Nstar ρ + 2 / ρ^2)) * (D2 / h^2) := by
          field_simp [hρ.ne', hpos.ne']
    _ ≤ 9 * kappa_sq Nstar ρ * (D2 / h^2) :=
          mul_le_mul_of_nonneg_right hcoef hnonneg
    _ = 9 * kappa_sq Nstar ρ * D2 / h^2 := by rw [mul_div_assoc]

/-! ## 4. Lambda_PD_lower / Lambda_PD_upper -/

/-- **`Lambda_PD_lower`**：`Λ ≥ αI` 时 `α Σ S|G|² ≤ Σ S GᵀΛG`（B 的被加项）。 -/
lemma Lambda_PD_lower {n : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (α : ℚ)
    (v : Fin n → CMath.Pt) (G : Fin n → CMath.Pt)
    (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hΛ : ∀ z : CMath.Pt, α * CMath.dot z z
      ≤ CMath.dot z (CMath.CellMatrix.matvec Λ z)) :
    α * (∑ σ : Fin n, CMath.ringArea v σ * CMath.dot (G σ) (G σ))
      ≤ (∑ σ : Fin n, CMath.ringArea v σ
          * CMath.dot (G σ) (CMath.CellMatrix.matvec Λ (G σ))) := by
  have hterm : ∀ σ : Fin n,
      α * (CMath.ringArea v σ * CMath.dot (G σ) (G σ))
        ≤ CMath.ringArea v σ * CMath.dot (G σ) (CMath.CellMatrix.matvec Λ (G σ)) := by
    intro σ
    nlinarith [hΛ (G σ), hS σ]
  have hsum : (∑ σ : Fin n, α * (CMath.ringArea v σ * CMath.dot (G σ) (G σ)))
      ≤ (∑ σ : Fin n, CMath.ringArea v σ
          * CMath.dot (G σ) (CMath.CellMatrix.matvec Λ (G σ))) :=
    Finset.sum_le_sum (fun σ _ => hterm σ)
  rw [Finset.mul_sum]
  exact hsum

/-- **`Lambda_PD_upper`**：`Λ ≤ βI` 时 `Σ S GᵀΛG ≤ β Σ S|G|²`。 -/
lemma Lambda_PD_upper {n : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (β : ℚ)
    (v : Fin n → CMath.Pt) (G : Fin n → CMath.Pt)
    (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hΛ : ∀ z : CMath.Pt, CMath.dot z (CMath.CellMatrix.matvec Λ z)
      ≤ β * CMath.dot z z) :
    (∑ σ : Fin n, CMath.ringArea v σ
        * CMath.dot (G σ) (CMath.CellMatrix.matvec Λ (G σ)))
      ≤ β * (∑ σ : Fin n, CMath.ringArea v σ * CMath.dot (G σ) (G σ)) := by
  have hterm : ∀ σ : Fin n,
      CMath.ringArea v σ * CMath.dot (G σ) (CMath.CellMatrix.matvec Λ (G σ))
        ≤ β * (CMath.ringArea v σ * CMath.dot (G σ) (G σ)) := by
    intro σ
    nlinarith [hΛ (G σ), hS σ]
  have hsum : (∑ σ : Fin n, CMath.ringArea v σ
        * CMath.dot (G σ) (CMath.CellMatrix.matvec Λ (G σ)))
      ≤ (∑ σ : Fin n, β * (CMath.ringArea v σ * CMath.dot (G σ) (G σ))) :=
    Finset.sum_le_sum (fun σ _ => hterm σ)
  rw [Finset.mul_sum]
  exact hsum

/-! ## 5. sum_SG_sq_le：Σ S|G|² 的上界 -/

/-- **`sum_SG_sq_le`**：`Σ_σ S_σ|G_σ|² ≤ |K| · 9κ_sq |δ|²/h²`。 -/
lemma sum_SG_sq_le {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (h Nstar ρ : ℚ)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (hn : 3 ≤ n) (hnstar : (n : ℚ) ≤ Nstar)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < CMath.Mesh.lensq v σ)
    (hlensq_h : ∀ σ, CMath.Mesh.lensq v σ ≤ h^2)
    (hnstar_h : ∀ σ, CMath.dot (CMath.nstar v σ) (CMath.nstar v σ) ≤ h^2)
    (hsr : CMath.Coercivity.shapeRegular v h ρ) :
    (∑ σ : Fin n, CMath.ringArea v σ
        * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
      ≤ CMath.area v * (9 * kappa_sq Nstar ρ * (∑ τ : Fin n, (δ τ)^2) / h^2) := by
  have hper := G_bound_by_delta v δ h Nstar ρ hpos hρ hρ1 hN3 hn hnstar
    harea hS hlensq_pos hlensq_h hnstar_h hsr
  have h1 : (∑ σ : Fin n, CMath.ringArea v σ
        * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
      ≤ ∑ σ : Fin n, CMath.ringArea v σ
          * (9 * kappa_sq Nstar ρ * (∑ τ : Fin n, (δ τ)^2) / h^2) :=
    Finset.sum_le_sum (fun σ _ =>
      mul_le_mul_of_nonneg_left (hper σ) (hS σ))
  rw [← Finset.sum_mul] at h1
  rw [CMath.sum_ringArea_eq_area] at h1
  exact h1

/-! ## 6. 主定理：coercivity_local -/

/-- **主定理（Lemma 3.5 强制性上下界）**：

  `(ρ²/(2 C₀²)) α |δ|² ≤ δᵀ A_K δ ≤ ((9/2) N* κ²) β |δ|²`，
  `|δ|² = ∑_σ (δ u σ)²`，`C₀² = C0_sq Nstar ρ`，`κ² = kappa_sq Nstar ρ`。

  假设：`0 < h`、`0 < ρ ≤ 1`、`3 ≤ N*`、`3 ≤ n`、`n ≤ N*`、`0 < |K|`、
  `0 ≤ S_σ`、`0 < |σ|² ≤ h²`、`|N*_σ|² ≤ h²`（对偶边长 ≤ 单元直径）、
  `shapeRegular v h ρ`（(A1) 无根号版）、粗界 `|K| ≤ N* h²/2`（`hK`）、
  `0 < α`、`0 ≤ β`、`Λ ≥ αI`（`hΛα`）、`Λ ≤ βI`（`hΛβ`）、
  Rayleigh 下界 `hlam`（`λ_min(M) ≥ 3ρ³/(4N*)`，EigenBound 供给，此处作假设）。 -/
theorem coercivity_local {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (δ : Fin n → ℚ) (h Nstar ρ α β : ℚ)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (hn : 3 ≤ n) (hnstar : (n : ℚ) ≤ Nstar)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < CMath.Mesh.lensq v σ)
    (hlensq_h : ∀ σ, CMath.Mesh.lensq v σ ≤ h^2)
    (hnstar_h : ∀ σ, CMath.dot (CMath.nstar v σ) (CMath.nstar v σ) ≤ h^2)
    (hsr : CMath.Coercivity.shapeRegular v h ρ)
    (hK : CMath.area v ≤ Nstar * h^2 / 2)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hΛα : ∀ z : CMath.Pt, α * CMath.dot z z
      ≤ CMath.dot z (CMath.CellMatrix.matvec Λ z))
    (hΛβ : ∀ z : CMath.Pt, CMath.dot z (CMath.CellMatrix.matvec Λ z)
      ≤ β * CMath.dot z z)
    (hlam : ∀ z : CMath.Pt, (3 * ρ^3 / (4 * Nstar)) * CMath.dot z z
      ≤ CMath.dot z (CMath.CellMatrix.matvec (CMath.Mesh.M v) z)) :
    (ρ^2 / (2 * C0_sq Nstar ρ)) * α * (∑ σ : Fin n, (δ σ)^2)
        ≤ (∑ σ : Fin n, ∑ τ : Fin n,
            δ σ * CMath.CellMatrix.AK v Λ σ τ * δ τ)
    ∧ (∑ σ : Fin n, ∑ τ : Fin n, δ σ * CMath.CellMatrix.AK v Λ σ τ * δ τ)
        ≤ ((9 : ℚ) / 2 * Nstar * kappa_sq Nstar ρ) * β
            * (∑ σ : Fin n, (δ σ)^2) := by
  have hNpos : 0 < Nstar := lt_of_lt_of_le (by norm_num) hN3
  haveI : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le (by norm_num) hn⟩⟩
  -- max |G|²
  set sG : Finset ℚ := Finset.univ.image
    (fun σ : Fin n => CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
    with hsG
  have hne : sG.Nonempty := by
    rw [hsG, Finset.image_nonempty]
    exact Finset.univ_nonempty
  set mG : ℚ := sG.max' hne with hmG
  have hmax : ∀ σ : Fin n,
      CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ) ≤ mG := by
    intro σ
    exact Finset.le_max' sG _
      (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)
  have hex : ∃ σm : Fin n,
      CMath.dot (CMath.CellMatrix.Gδ v δ σm) (CMath.CellMatrix.Gδ v δ σm) = mG := by
    have hm : mG ∈ sG := Finset.max'_mem sG hne
    rw [hsG, Finset.mem_image] at hm
    obtain ⟨σm, _, hσm⟩ := hm
    exact ⟨σm, hσm⟩
  have hmG0 : 0 ≤ mG := by
    obtain ⟨σm, hσm⟩ := hex
    rw [← hσm]
    exact dot_self_nonneg _
  -- Lemma 3.4
  have hgcd := g_controls_delta v δ h Nstar ρ mG harea hS hlensq_pos hlensq_h
    hnstar hN3 hρ hρ1 hmax hmG0 hlam
  have hgcd' : (∑ σ : Fin n, (δ σ)^2) ≤ C0_sq Nstar ρ * h^2 * mG := by
    have hdef : C0_sq Nstar ρ = Nstar * (1 + 8 * Nstar / (3 * ρ^3))^2 := rfl
    rw [hdef]
    exact hgcd
  have hC0pos : 0 < C0_sq Nstar ρ := by
    have h1 : 0 < (1 + 8 * Nstar / (3 * ρ^3) : ℚ) := by positivity
    unfold C0_sq
    nlinarith [sq_nonneg (1 + 8 * Nstar / (3 * ρ^3)), hNpos]
  have hmGle : (∑ σ : Fin n, (δ σ)^2) / (C0_sq Nstar ρ * h^2) ≤ mG := by
    rw [div_le_iff₀ (mul_pos hC0pos (sq_pos_of_pos hpos))]
    nlinarith [hgcd']
  -- min S
  have hsmin : ∀ σ : Fin n, (1 / 2 : ℚ) * ρ^2 * h^2 ≤ CMath.ringArea v σ :=
    CMath.Coercivity.ringArea_ge v h ρ (le_of_lt hρ) hS hsr
  obtain ⟨σm, hσm⟩ := hex
  have hsingle : (1 / 2 : ℚ) * ρ^2 * h^2 * mG
      ≤ ∑ σ : Fin n, CMath.ringArea v σ
          * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ) := by
    have h1 : CMath.ringArea v σm
          * CMath.dot (CMath.CellMatrix.Gδ v δ σm) (CMath.CellMatrix.Gδ v δ σm)
        ≤ ∑ σ : Fin n, CMath.ringArea v σ
            * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ) :=
      Finset.single_le_sum
        (fun σ _ => mul_nonneg (hS σ) (dot_self_nonneg _)) (Finset.mem_univ σm)
    have h2 : (1 / 2 : ℚ) * ρ^2 * h^2 * mG
        ≤ CMath.ringArea v σm
            * CMath.dot (CMath.CellMatrix.Gδ v δ σm) (CMath.CellMatrix.Gδ v δ σm) := by
      rw [hσm]
      exact mul_le_mul_of_nonneg_right (hsmin σm) hmG0
    linarith [h1, h2]
  constructor
  · -- 下界
    rw [CMath.Positive.quad_form_AK v Λ δ]
    have hB : α * (∑ σ : Fin n, CMath.ringArea v σ
          * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
        ≤ CMath.CellMatrix.B v Λ δ δ :=
      Lambda_PD_lower Λ α v (CMath.CellMatrix.Gδ v δ) hS hΛα
    have hC0 : (ρ^2 / (2 * C0_sq Nstar ρ)) * α * (∑ σ : Fin n, (δ σ)^2)
        = α * ((1 / 2 : ℚ) * ρ^2 * h^2
            * ((∑ σ : Fin n, (δ σ)^2) / (C0_sq Nstar ρ * h^2))) := by
      field_simp [hpos.ne', hC0pos.ne']
    calc
      (ρ^2 / (2 * C0_sq Nstar ρ)) * α * (∑ σ : Fin n, (δ σ)^2)
          = α * ((1 / 2 : ℚ) * ρ^2 * h^2
              * ((∑ σ : Fin n, (δ σ)^2) / (C0_sq Nstar ρ * h^2))) := hC0
      _ ≤ α * ((1 / 2 : ℚ) * ρ^2 * h^2 * mG) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmGle (by positivity)) (le_of_lt hα)
      _ ≤ α * (∑ σ : Fin n, CMath.ringArea v σ
              * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) :=
            mul_le_mul_of_nonneg_left hsingle (le_of_lt hα)
      _ ≤ CMath.CellMatrix.B v Λ δ δ := hB
  · -- 上界
    rw [CMath.Positive.quad_form_AK v Λ δ]
    have hSG := sum_SG_sq_le v δ h Nstar ρ hpos hρ hρ1 hN3 hn hnstar
      harea hS hlensq_pos hlensq_h hnstar_h hsr
    have hB : CMath.CellMatrix.B v Λ δ δ
        ≤ β * (∑ σ : Fin n, CMath.ringArea v σ
            * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) :=
      Lambda_PD_upper Λ β v (CMath.CellMatrix.Gδ v δ) hS hΛβ
    have hnn : 0 ≤ 9 * kappa_sq Nstar ρ * (∑ τ : Fin n, (δ τ)^2) / h^2 := by
      apply div_nonneg
      · have hsq : 0 ≤ (9 : ℚ) * kappa_sq Nstar ρ := by
          unfold kappa_sq
          exact mul_nonneg (by norm_num) (sq_nonneg _)
        exact mul_nonneg hsq
          (Finset.sum_nonneg (fun τ _ => sq_nonneg (δ τ)))
      · exact sq_nonneg h
    have hcancel : (Nstar * h^2 / 2)
          * (9 * kappa_sq Nstar ρ * (∑ τ : Fin n, (δ τ)^2) / h^2)
        = ((9 : ℚ) / 2 * Nstar * kappa_sq Nstar ρ)
            * (∑ τ : Fin n, (δ τ)^2) := by
      field_simp [hpos.ne']
    calc
      CMath.CellMatrix.B v Λ δ δ
          ≤ β * (∑ σ : Fin n, CMath.ringArea v σ
              * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) := hB
      _ ≤ β * (CMath.area v
              * (9 * kappa_sq Nstar ρ * (∑ τ : Fin n, (δ τ)^2) / h^2)) :=
            mul_le_mul_of_nonneg_left hSG hβ
      _ ≤ β * ((Nstar * h^2 / 2)
              * (9 * kappa_sq Nstar ρ * (∑ τ : Fin n, (δ τ)^2) / h^2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hK hnn) hβ
      _ = ((9 : ℚ) / 2 * Nstar * kappa_sq Nstar ρ) * β
            * (∑ τ : Fin n, (δ τ)^2) := by
            rw [hcancel]
            ring

/-! ## 7. 自检与红灯断言 -/

-- 自检：单位正方形、Λ = I、δ = (1,2,3,4)、h = 1、ρ = 1/2、N* = 4、α = β = 1。
-- 打印 (下界值, δᵀA_Kδ, 上界值) 与两个布尔判定（都应为 true）。
#eval
  let v : Fin 4 → CMath.Pt := ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]
  let δ : Fin 4 → ℚ := ![1, 2, 3, 4]
  let Λ : Matrix (Fin 2) (Fin 2) ℚ := 1
  let h : ℚ := 1
  let ρ : ℚ := 1 / 2
  let Nstar : ℚ := 4
  let α : ℚ := 1
  let β : ℚ := 1
  let d2 := ∑ σ : Fin 4, (δ σ)^2
  let q := ∑ σ : Fin 4, ∑ τ : Fin 4, δ σ * CMath.CellMatrix.AK v Λ σ τ * δ τ
  let low := (ρ^2 / (2 * C0_sq Nstar ρ)) * α * d2
  let up := ((9 : ℚ) / 2 * Nstar * kappa_sq Nstar ρ) * β * d2
  (low, q, up)

#eval
  let v : Fin 4 → CMath.Pt := ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]
  let δ : Fin 4 → ℚ := ![1, 2, 3, 4]
  let Λ : Matrix (Fin 2) (Fin 2) ℚ := 1
  let h : ℚ := 1
  let ρ : ℚ := 1 / 2
  let Nstar : ℚ := 4
  let α : ℚ := 1
  let β : ℚ := 1
  let d2 := ∑ σ : Fin 4, (δ σ)^2
  let q := ∑ σ : Fin 4, ∑ τ : Fin 4, δ σ * CMath.CellMatrix.AK v Λ σ τ * δ τ
  let low := (ρ^2 / (2 * C0_sq Nstar ρ)) * α * d2
  let up := ((9 : ℚ) / 2 * Nstar * kappa_sq Nstar ρ) * β * d2
  (decide (low ≤ q), decide (q ≤ up))

end CMath.Stability

-- 红灯断言：`lake env lean CMath/Stability/Coercivity.lean` 退出 0，
-- 且 axioms ⊆ {propext, Classical.choice, Quot.sound}。
#print axioms CMath.Stability.coercivity_local
