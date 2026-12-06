/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Mesh.Coercivity
import CMath.Geometry.PolygonN

/-!
# M 矩阵最小特征值的 Rayleigh 下界（论文 Lemma 3.4 的几何核心）

主结果 `rayleigh_lower`：

```
∀ z : Pt, (3 * ρ^3 / (4 * N*)) * dot z z ≤ ∑ i j, z i * M v i j * z j
```

即 `λ_min(M) ≥ 3ρ³/(4N*)` 的无根号 ℚ 版（Rayleigh 商形式；ℚ 上不引入特征值与 sqrt）。

## 证明路线（全 ℚ，无 sqrt）

1. `dot_sq_le`：点积 Cauchy–Schwarz `(z·a)² ≤ (z·z)(a·a)`（二维恒等式配 `nlinarith`）。
2. `fan_dot_dot`：散度恒等式的标量形式 `∑_σ (z·N*_σ)(z·e_σ) = |K|·(z·z)`，
   由 `fan_weighted_normal_n` 取参考点 `o = barycenter v`。
3. `absEdgeSum_bound`：关键几何不等式 `|K|²·(z·z) ≤ h²·(∑_σ |z·e_σ|)²`。
   加权 Cauchy–Schwarz（Mathlib `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`）
   把 `∑ |z·N*||z·e|` 控制到 `h√(z·z)·∑|z·e|` 的**平方形式**，平方恰好消掉根号，全程 ℚ。
4. `ringArea_div_lensq_ge`：由 `inradius_lb`（`4S² ≥ ρ²h²|σ|²`）得
   `S_σ/|σ|² ≥ ρ²h²/(4S_σ)`（ℚ 上按 `S_σ = 0` 分情况；零时两边皆 0）。
5. Titu（Mathlib `Finset.sq_sum_div_le_sum_sq_div`）：
   `∑_σ (z·e_σ)²/S_σ ≥ (∑_σ |z·e_σ|)²/|K|`。
6. 组装（`rayleigh_quarter_sq`）：`zᵀ M z ≥ (ρ²/4)·(z·z)`；
   再由 `3 ≤ n ≤ N*`、`ρ ≤ 1` 得 `3ρ ≤ N*`，即 `ρ²/4 ≥ 3ρ³/(4N*)`，合成主定理。

假设（论文 (A1) 的无根号版 + 必要非退化条件）：
`shapeRegular v h ρ`、`∀ σ, 0 ≤ ringArea v σ`、`3 ≤ n`、`0 ≤ ρ ≤ 1`、`0 < h`、
`(n : ℚ) ≤ Nstar`、`area v ≠ 0`、`∀ σ, lensq v σ ≠ 0`，
以及 `∀ σ, dot (nstar v σ) (nstar v σ) ≤ h²`（"对偶边长 ≤ 单元直径"，论文链条同款）。
-/

namespace CMath.EigenBound

open Matrix Finset

/-! ## 点积工具 -/

/-- 点积自内积非负。 -/
theorem dot_nonneg (a : Pt) : 0 ≤ dot a a := by
  simp only [dot]
  nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]

/-- 点积展开成 `Fin 2` 求和。 -/
theorem dot_eq_sum (a b : Pt) : dot a b = ∑ i : Fin 2, a i * b i := by
  simp [dot, Fin.sum_univ_two]

/-- 二维 Cauchy–Schwarz（点积形式）：`(a·b)² ≤ (a·a)(b·b)`。 -/
theorem dot_sq_le (a b : Pt) : dot a b ^ 2 ≤ dot a a * dot b b := by
  simp only [dot]
  have key : (a 0 * b 0 + a 1 * b 1) ^ 2 + (a 0 * b 1 - a 1 * b 0) ^ 2
      = (a 0 ^ 2 + a 1 ^ 2) * (b 0 ^ 2 + b 1 ^ 2) := by ring
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0)]

/-! ## 散度恒等式的标量形式 -/

/-- 散度恒等式（`fan_weighted_normal_n`，参考点取形心）：
    `∑_σ (z·N*_σ)(z·e_σ) = |K|·(z·z)`。 -/
theorem fan_dot_dot {n : ℕ} (v : Fin n → Pt) (z : Pt) :
    (∑ σ : Fin n, dot z (nstar v σ) * dot z (edgeVector v σ)) = area v * dot z z := by
  have hmat : MmatO_n v (barycenter v) = area v • (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
    fan_weighted_normal_n v (barycenter v)
  -- 分量形式
  have hcomp : ∀ i j : Fin 2,
      (∑ σ : Fin n, nstar v σ i * edgeVector v σ j)
        = area v * (if i = j then (1 : ℚ) else 0) := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M i j) hmat
    simp only [Matrix.smul_apply, Matrix.one_apply] at hij
    have hdef : MmatO_n v (barycenter v) i j
        = ∑ σ : Fin n, nstar v σ i * edgeVector v σ j := by
      rfl
    rw [hdef] at hij
    exact hij
  -- 逐项展开点积
  have hsum1 : (∑ σ : Fin n, dot z (nstar v σ) * dot z (edgeVector v σ))
      = ∑ σ : Fin n, ∑ i : Fin 2, ∑ j : Fin 2,
          (z i * nstar v σ i) * (z j * edgeVector v σ j) := by
    refine sum_congr rfl fun σ _ => ?_
    rw [dot_eq_sum z (nstar v σ), dot_eq_sum z (edgeVector v σ), sum_mul_sum]
  -- 换序
  have hsum2 : (∑ σ : Fin n, ∑ i : Fin 2, ∑ j : Fin 2,
        (z i * nstar v σ i) * (z j * edgeVector v σ j))
      = ∑ i : Fin 2, ∑ j : Fin 2,
          z i * z j * (∑ σ : Fin n, nstar v σ i * edgeVector v σ j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have hterm : ∀ σ : Fin n,
        (z i * nstar v σ i) * (z j * edgeVector v σ j)
          = z i * z j * (nstar v σ i * edgeVector v σ j) := fun σ => by ring
    rw [sum_congr rfl (fun σ _ => hterm σ), ← mul_sum]
  -- 代入 δ 归约
  have hsum3 : (∑ i : Fin 2, ∑ j : Fin 2,
        z i * z j * (∑ σ : Fin n, nstar v σ i * edgeVector v σ j))
      = area v * dot z z := by
    simp only [hcomp, Fin.sum_univ_two]
    simp [dot]
    ring
  rw [hsum1, hsum2, hsum3]

/-! ## 关键几何不等式：`(∑_σ |z·e_σ|)²` 的下界 -/

/-- 关键几何不等式（无根号）：`|K|²·(z·z) ≤ h²·(∑_σ |z·e_σ|)²`。

  由 `fan_dot_dot`、`(z·N*_σ)² ≤ h²·(z·z)` 与加权 Cauchy–Schwarz 得到；
  全程只出现有理数运算（`|·|` 与平方把 `√(z·z)` 消掉）。 -/
theorem absEdgeSum_bound {n : ℕ} (v : Fin n → Pt) (h : ℚ) (z : Pt)
    (hNstar : ∀ σ, dot (nstar v σ) (nstar v σ) ≤ h ^ 2) :
    (area v) ^ 2 * dot z z
      ≤ h ^ 2 * (∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2 := by
  by_cases hD : dot z z = 0
  · rw [hD, mul_zero]
    exact mul_nonneg (sq_nonneg h) (sq_nonneg _)
  have hDpos : 0 < dot z z := lt_of_le_of_ne (dot_nonneg z) (Ne.symm hD)
  -- 逐项：(z·N*_σ)² ≤ h²·(z·z)
  have hNbound : ∀ σ, dot z (nstar v σ) ^ 2 ≤ h ^ 2 * dot z z := by
    intro σ
    have h1 := dot_sq_le z (nstar v σ)
    have h2 := hNstar σ
    nlinarith
  -- |K|·(z·z) 的绝对值 ≤ ∑ |z·N*||z·e|
  have hle1 : |area v * dot z z|
      ≤ ∑ σ : Fin n, |dot z (nstar v σ)| * |dot z (edgeVector v σ)| := by
    rw [← fan_dot_dot v z]
    refine le_trans
      (abs_sum_le_sum_abs (fun σ : Fin n => dot z (nstar v σ) * dot z (edgeVector v σ))
        Finset.univ) ?_
    refine sum_le_sum fun σ _ => ?_
    rw [abs_mul]
  -- 加权 Cauchy–Schwarz：(∑ |z·N*||z·e|)² ≤ (∑ (z·N*)²|z·e|)·(∑ |z·e|)
  have hcs : (∑ σ : Fin n, |dot z (nstar v σ)| * |dot z (edgeVector v σ)|) ^ 2
      ≤ (∑ σ : Fin n, (dot z (nstar v σ)) ^ 2 * |dot z (edgeVector v σ)|)
          * (∑ σ : Fin n, |dot z (edgeVector v σ)|) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun σ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (fun σ _ => abs_nonneg _)
      (fun σ _ => ?_)
    apply le_of_eq
    rw [mul_pow, sq_abs, mul_assoc, ← pow_two, sq_abs]
  -- 求和放缩：(z·N*)² ≤ h²(z·z)
  have hsum : (∑ σ : Fin n, (dot z (nstar v σ)) ^ 2 * |dot z (edgeVector v σ)|)
      ≤ h ^ 2 * dot z z * (∑ σ : Fin n, |dot z (edgeVector v σ)|) := by
    calc
      (∑ σ : Fin n, (dot z (nstar v σ)) ^ 2 * |dot z (edgeVector v σ)|)
          ≤ ∑ σ : Fin n, (h ^ 2 * dot z z) * |dot z (edgeVector v σ)| := by
            refine sum_le_sum fun σ _ => ?_
            exact mul_le_mul_of_nonneg_right (hNbound σ) (abs_nonneg _)
      _ = h ^ 2 * dot z z * (∑ σ : Fin n, |dot z (edgeVector v σ)|) := by
            rw [← mul_sum]
  -- 组装：(|K|·D)² ≤ (∑ (z·N*)²|z·e|)·(∑|z·e|) ≤ h²·D·E²
  have hsq : (area v * dot z z) ^ 2
      ≤ (∑ σ : Fin n, |dot z (nstar v σ)| * |dot z (edgeVector v σ)|) ^ 2 := by
    have e1 : (area v * dot z z) ^ 2 = |area v * dot z z| ^ 2 := by rw [sq_abs]
    rw [e1]
    exact (sq_le_sq₀ (abs_nonneg _)
      (le_trans (abs_nonneg _) hle1)).mpr hle1
  have hend : (∑ σ : Fin n, (dot z (nstar v σ)) ^ 2 * |dot z (edgeVector v σ)|)
        * (∑ σ : Fin n, |dot z (edgeVector v σ)|)
      ≤ (h ^ 2 * dot z z * (∑ σ : Fin n, |dot z (edgeVector v σ)|))
        * (∑ σ : Fin n, |dot z (edgeVector v σ)|) :=
    mul_le_mul_of_nonneg_right hsum (sum_nonneg fun _ _ => abs_nonneg _)
  have hstep := le_trans (le_trans hsq hcs) hend
  -- 多项式形状：|K|²·D² ≤ h²·D·E²
  have hpoly : (area v) ^ 2 * dot z z ^ 2
      ≤ h ^ 2 * dot z z * (∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2 := by
    have e1 : (area v * dot z z) ^ 2 = (area v) ^ 2 * dot z z ^ 2 := by ring
    have e2 : (h ^ 2 * dot z z * (∑ σ : Fin n, |dot z (edgeVector v σ)|))
          * (∑ σ : Fin n, |dot z (edgeVector v σ)|)
        = h ^ 2 * dot z z * (∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2 := by ring
    rw [e1, e2] at hstep
    exact hstep
  -- 约掉 D > 0
  have hmul : ((area v) ^ 2 * dot z z) * dot z z
      ≤ (h ^ 2 * (∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2) * dot z z := by
    have e1 : ((area v) ^ 2 * dot z z) * dot z z = (area v) ^ 2 * dot z z ^ 2 := by ring
    have e2 : (h ^ 2 * (∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2) * dot z z
        = h ^ 2 * dot z z * (∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2 := by ring
    rw [e1, e2]
    exact hpoly
  exact (mul_le_mul_iff_of_pos_right hDpos).mp hmul

/-! ## 环面积 / 边长平方的逐项下界 -/

/-- 由 `inradius_lb`：`S_σ/|σ|² ≥ ρ²h²/(4 S_σ)`（`S_σ = 0` 时两边皆 0）。 -/
theorem ringArea_div_lensq_ge {n : ℕ} (v : Fin n → Pt) (h ρ : ℚ) (σ : Fin n)
    (hS : 0 ≤ ringArea v σ) (hl : 0 < Mesh.lensq v σ)
    (hin : ρ ^ 2 * h ^ 2 * Mesh.lensq v σ ≤ 4 * (ringArea v σ) ^ 2) :
    ρ ^ 2 * h ^ 2 / (4 * ringArea v σ) ≤ ringArea v σ / Mesh.lensq v σ := by
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · rw [← hS0]
    simp
  · have h4S : 0 < (4 : ℚ) * ringArea v σ := by positivity
    rw [div_le_div_iff₀ h4S hl]
    have heq : ringArea v σ * (4 * ringArea v σ) = 4 * (ringArea v σ) ^ 2 := by ring
    rw [heq]
    exact hin

/-! ## 主链：`zᵀ M z ≥ (ρ²/4)·(z·z)` -/

/-- 中间主定理（不含 `N*`）：`zᵀ M z ≥ (ρ²/4)·(z·z)`。

  证据链：`quad_form_of_M` → 逐项 `S/|σ|² ≥ ρ²h²/(4S)` → Titu（Engel）→ `absEdgeSum_bound`。 -/
theorem rayleigh_quarter_sq {n : ℕ} (v : Fin n → Pt) (h ρ : ℚ) (z : Pt)
    (hn : 3 ≤ n) (hρ : 0 ≤ ρ) (h0 : 0 < h)
    (hS : ∀ σ, 0 ≤ ringArea v σ)
    (harea : area v ≠ 0) (hlensq : ∀ σ, Mesh.lensq v σ ≠ 0)
    (hsr : Coercivity.shapeRegular v h ρ)
    (hNstar : ∀ σ, dot (nstar v σ) (nstar v σ) ≤ h ^ 2) :
    (ρ ^ 2 / 4) * dot z z ≤ ∑ i : Fin 2, ∑ j : Fin 2, z i * Mesh.M v i j * z j := by
  -- 面积为正
  have hApos : 0 < area v := by
    have hge := Coercivity.area_ge v h ρ hn hρ hS hsr
    have hnn : 0 ≤ (3 / 2 : ℚ) * ρ ^ 2 * h ^ 2 := by
      nlinarith [sq_nonneg ρ, sq_nonneg h]
    exact lt_of_le_of_ne (le_trans hnn hge) (Ne.symm harea)
  -- 边长平方为正
  have hlpos : ∀ σ, 0 < Mesh.lensq v σ := by
    intro σ
    have hnn : 0 ≤ Mesh.lensq v σ := by
      simp only [Mesh.lensq_eq]
      nlinarith [sq_nonneg (edgeVector v σ 0), sq_nonneg (edgeVector v σ 1)]
    exact lt_of_le_of_ne hnn (Ne.symm (hlensq σ))
  -- ρ = 0 时目标平凡
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have hq := Mesh.M_psd v z hApos hS hlpos
    simp only [pow_two, zero_mul, zero_div] at hq ⊢
    exact hq
  have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
  -- 每个环三角形面积为正（否则 inradius_lb 与 ρh > 0、lensq > 0 矛盾）
  have hSpos : ∀ σ, 0 < ringArea v σ := by
    intro σ
    have hne : ringArea v σ ≠ 0 := by
      intro hS0
      have hin := hsr.2 σ
      rw [hS0] at hin
      rw [show (4 : ℚ) * (0 : ℚ) ^ 2 = 0 from by norm_num] at hin
      have hpos : 0 < ρ ^ 2 * h ^ 2 * Mesh.lensq v σ :=
        mul_pos (mul_pos (pow_pos hρpos 2) (pow_pos h0 2)) (hlpos σ)
      linarith
    exact lt_of_le_of_ne (hS σ) (Ne.symm hne)
  -- 逐项下界
  have hterm : ∀ σ : Fin n,
      ρ ^ 2 * h ^ 2 / (4 * ringArea v σ) ≤ ringArea v σ / Mesh.lensq v σ := fun σ =>
    ringArea_div_lensq_ge v h ρ σ (hS σ) (hlpos σ) (hsr.2 σ)
  -- Titu（Engel 形式）：(∑|z·e|)²/|K| ≤ ∑ (z·e)²/S
  have htitu : (∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2 / area v
      ≤ ∑ σ : Fin n, (dot z (edgeVector v σ)) ^ 2 / ringArea v σ := by
    have h := sq_sum_div_le_sum_sq_div Finset.univ
      (fun σ : Fin n => |dot z (edgeVector v σ)|)
      (g := fun σ : Fin n => ringArea v σ) (fun σ _ => hSpos σ)
    rw [sum_ringArea_eq_area] at h
    have hcong : (∑ σ : Fin n, |dot z (edgeVector v σ)| ^ 2 / ringArea v σ)
        = ∑ σ : Fin n, (dot z (edgeVector v σ)) ^ 2 / ringArea v σ := by
      refine sum_congr rfl fun σ _ => ?_
      rw [sq_abs]
    rw [hcong] at h
    exact h
  -- (ρ²h²/4)·∑(z·e)²/S = ∑ (ρ²h²/(4S))·(z·e)²
  have hfactor : (ρ ^ 2 * h ^ 2 / 4)
        * (∑ σ : Fin n, (dot z (edgeVector v σ)) ^ 2 / ringArea v σ)
      = ∑ σ : Fin n, (ρ ^ 2 * h ^ 2 / (4 * ringArea v σ))
          * (dot z (edgeVector v σ)) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    field_simp
  -- 逐项放缩到 quad_form_of_M 的被求和式
  have hterms : (∑ σ : Fin n, (ρ ^ 2 * h ^ 2 / (4 * ringArea v σ))
          * (dot z (edgeVector v σ)) ^ 2)
      ≤ ∑ σ : Fin n, (ringArea v σ / Mesh.lensq v σ)
          * dot z (edgeVector v σ) * dot z (edgeVector v σ) := by
    refine sum_le_sum fun σ _ => ?_
    have hle := mul_le_mul_of_nonneg_right (hterm σ) (sq_nonneg (dot z (edgeVector v σ)))
    have e1 : ρ ^ 2 * h ^ 2 / (4 * ringArea v σ) * (dot z (edgeVector v σ)) ^ 2
        = ρ ^ 2 * h ^ 2 / (4 * ringArea v σ) * (dot z (edgeVector v σ))
            * dot z (edgeVector v σ) := by ring
    have e2 : ringArea v σ / Mesh.lensq v σ * (dot z (edgeVector v σ)) ^ 2
        = ringArea v σ / Mesh.lensq v σ * dot z (edgeVector v σ)
            * dot z (edgeVector v σ) := by ring
    rw [← e2]
    exact hle
  -- 下界链：(ρ²h²/4)·(E²/|K|) ≤ 被求和式
  have hlow : (ρ ^ 2 * h ^ 2 / 4)
        * ((∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2 / area v)
      ≤ ∑ σ : Fin n, (ringArea v σ / Mesh.lensq v σ)
          * dot z (edgeVector v σ) * dot z (edgeVector v σ) := by
    have h4 : (0 : ℚ) ≤ ρ ^ 2 * h ^ 2 / 4 := by
      apply div_nonneg (mul_nonneg (sq_nonneg ρ) (sq_nonneg h))
      norm_num
    have hmul := mul_le_mul_of_nonneg_left htitu h4
    rw [hfactor] at hmul
    exact le_trans hmul hterms
  -- 转成二次型
  have hchain : (ρ ^ 2 * h ^ 2 / 4)
        * ((∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2 / area v) / area v
      ≤ ∑ i : Fin 2, ∑ j : Fin 2, z i * Mesh.M v i j * z j := by
    rw [Mesh.quad_form_of_M]
    exact div_le_div_of_nonneg_right hlow (le_of_lt hApos)
  -- 由 |K|²·(z·z) ≤ h²·E² 得 (ρ²/4)(z·z) ≤ (ρ²h²/4)(E²/|K|)/|K|
  have hfin : (ρ ^ 2 / 4) * dot z z
      ≤ (ρ ^ 2 * h ^ 2 / 4)
          * ((∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2 / area v) / area v := by
    have hE2 := absEdgeSum_bound v h z hNstar
    have ha2 : 0 < area v ^ 2 := sq_pos_of_ne_zero harea
    have h4a : 0 < (4 : ℚ) * area v ^ 2 := by positivity
    have e1 : (ρ ^ 2 / 4) * dot z z
        = (ρ ^ 2 * (area v ^ 2 * dot z z)) / (4 * area v ^ 2) := by
      field_simp
    have e2 : (ρ ^ 2 * h ^ 2 / 4)
          * ((∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2 / area v) / area v
        = (ρ ^ 2 * (h ^ 2 * (∑ σ : Fin n, |dot z (edgeVector v σ)|) ^ 2))
            / (4 * area v ^ 2) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE2 (sq_nonneg ρ)) (le_of_lt h4a)
  exact le_trans hfin hchain

/-! ## 主定理：`λ_min(M) ≥ 3ρ³/(4N*)` 的 Rayleigh 商形式 -/

/-- **论文 Lemma 3.4 的几何核心（无根号 ℚ 版）**：

    对所有 `z : Pt`，`(3ρ³/(4N*))·(z·z) ≤ zᵀ M v z`。 -/
theorem rayleigh_lower {n : ℕ} (v : Fin n → Pt) (h ρ Nstar : ℚ)
    (hn : 3 ≤ n) (hN : (n : ℚ) ≤ Nstar) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h0 : 0 < h)
    (hS : ∀ σ, 0 ≤ ringArea v σ)
    (harea : area v ≠ 0) (hlensq : ∀ σ, Mesh.lensq v σ ≠ 0)
    (hsr : Coercivity.shapeRegular v h ρ)
    (hNstar : ∀ σ, dot (nstar v σ) (nstar v σ) ≤ h ^ 2) :
    ∀ z : Pt, (3 * ρ ^ 3 / (4 * Nstar)) * dot z z
      ≤ ∑ i : Fin 2, ∑ j : Fin 2, z i * Mesh.M v i j * z j := by
  intro z
  -- 3ρ ≤ N*（由 3 ≤ n ≤ N* 与 ρ ≤ 1）
  have hNpos : 0 < Nstar := by
    have h1 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have h2 : (3 : ℚ) ≤ Nstar := le_trans h1 hN
    have h3 : (0 : ℚ) < 3 := by norm_num
    linarith
  have hNρ : 3 * ρ ≤ Nstar := by
    have h1 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have h2 : (3 : ℚ) ≤ Nstar := le_trans h1 hN
    have h3 : 3 * ρ ≤ 3 := by nlinarith [hρ1]
    linarith
  -- ρ²/4 ≥ 3ρ³/(4N*)
  have hcmp : 3 * ρ ^ 3 / (4 * Nstar) ≤ ρ ^ 2 / 4 := by
    have hdn : 0 < (4 * Nstar : ℚ) := by positivity
    rw [div_le_div_iff₀ hdn (by norm_num : (0:ℚ) < 4)]
    -- 目标：3 * ρ^3 * 4 ≤ ρ^2 * (4 * Nstar)
    have e1 : 3 * ρ ^ 3 * 4 = (ρ ^ 2 * (3 * ρ)) * 4 := by ring
    have e2 : ρ ^ 2 * (4 * Nstar) = (ρ ^ 2 * Nstar) * 4 := by ring
    rw [e1, e2]
    have h4 : ρ ^ 2 * (3 * ρ) ≤ ρ ^ 2 * Nstar :=
      mul_le_mul_of_nonneg_left hNρ (sq_nonneg ρ)
    exact mul_le_mul_of_nonneg_right h4 (by norm_num)
  have hq := rayleigh_quarter_sq v h ρ z hn hρ h0 hS harea hlensq hsr hNstar
  calc
    (3 * ρ ^ 3 / (4 * Nstar)) * dot z z ≤ (ρ ^ 2 / 4) * dot z z :=
      mul_le_mul_of_nonneg_right hcmp (dot_nonneg z)
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, z i * Mesh.M v i j * z j := hq

/-! ## 具体实例自检：单位正方形（h = 1，ρ = 1/2，N* = 4） -/

/-- 单位正方形 `(0,0),(1,0),(1,1),(0,1)`。 -/
def squareV : Fin 4 → Pt := ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]

-- M = ½ I，λ_min = 1/2；下界 3ρ³/(4N*) = 3/128
#eval Mesh.M squareV 0 0
#eval Mesh.M squareV 0 1
#eval Mesh.M squareV 1 0
#eval Mesh.M squareV 1 1

-- 具体 z = (1, 3)：下界值 vs 二次型值
#eval (3 * (1 / 2 : ℚ) ^ 3 / (4 * 4)) * dot ![1, 3] ![1, 3]
#eval ∑ i : Fin 2, ∑ j : Fin 2, (![1, 3] : Pt) i * Mesh.M squareV i j * (![1, 3] : Pt) j

-- 另一组 z = (2, -1)
#eval (3 * (1 / 2 : ℚ) ^ 3 / (4 * 4)) * dot ![2, -1] ![2, -1]
#eval ∑ i : Fin 2, ∑ j : Fin 2, (![2, -1] : Pt) i * Mesh.M squareV i j * (![2, -1] : Pt) j

#print axioms CMath.EigenBound.rayleigh_lower
#print axioms CMath.EigenBound.rayleigh_quarter_sq
#print axioms CMath.EigenBound.fan_dot_dot

end CMath.EigenBound
