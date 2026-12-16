/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Superconvergence.RBHSpecialized
import CMath.Analysis.Sobolev.H2

/-!
# thm_super_proven_full：一般 H² 函数的超收敛（最终定理框架，S7.1）

目标 C 的最终定理：真解 `u ∈ H²`（顶点值 `u : Fin n → ℚ`）的超收敛

    |e_h|²_{1,h} ≤ (C · h^{1+α} / (c_coef · α))²

**无 hBH binder**：与 `thm_super_proven_quadratic`（二次解）同法，hBH 不进假设列表，
而是由配对代数核 `pairing_sq_le`（内含离散 Poincaré `discrete_poincare`）推导的推论
`rBH_full_sq_le`。与二次解版的差别：残差 BH 部分不再由 `Poly2` 的精确二次余项
给出，而由**一般 u 的插值误差** `u − I_u` 给出，其大小由 **H2Semi**（S4，一次齐次半范数）控制。

## 常数 C 的显式表达式

    C = super_full_const c₁ ρ h₀₀ h₀₁ h₁₁ C_u u
      = 2c₁/(3ρ²)·(|h₀₀|+2|h₀₁|+|h₁₁|) + n²·C_u·H2Semi(u)

即 `resid_order_const c₁ ρ h₀₀ h₀₁ h₁₁ C_BH` 中取显式 `C_BH = n²·C_u·H2Semi(u)`
（`bh_const_full`；非负性由 `H2Semi_nonneg` + `0 ≤ C_u` 保证）。
`C_u` 是逐点插值误差界的**一次齐次振幅常数**（`|u|_{H²}` 形态），
随 `u ↦ c·u` 线性缩放——见下方「设计修正」第 3 条。

## 证明框架（任务书：bh_inequality（S2）+ discrete_poincare（S2）+ H2Semi（S4））

1. **逐点余项界**（`h_u_H2` 假设）：`|u σ − Iu σ| ≤ C_u·h²·H2Semi(u)`。
   这是 `interpError_pointwise`（L2.2：`½|p|_{H²}·diamSq ≤ ½|p|_{H²}·h²`）的一般 u 版，
   预期由 `bh_inequality`（S2）的一般 u 版 + 连续↔离散桥（L3）导出；
2. **配对代数核**（已证，`pairing_sq_le` = Cauchy–Schwarz + `discrete_poincare`）：
   `(∑σ (u σ−Iu σ)(w σ−w 0))² ≤ M²·n³·|w|²_{1,h}`；
3. **系数比较**（已证，`rBH_full_sq_le`）：`n³ ≤ n⁴` ⟹ hBH 形态
   `(rBH_full u Iu w)² ≤ (bh_const_full C_u u·h²)²·|w|²_{1,h}`；
4. **代入** `thm_super_proven`（已证）：`C_BH := bh_const_full C_u u`，得主定理。

## 设计修正（vs 任务书 sketch，见 docs/FAILURES.md 第十四波）

* 任务书写 `(h_u_H2 : H2NormSq u < ∞)`：ℚ 离散设置下 `< ∞` **无类型**且恒真
  （H2NormSq 返回 ℚ，见 H1.lean 注记），不能充当 u ∈ H² 的可用假设；
* 更强的事实：**任意 (u, Iu) 形态的陈述为假**。反例构造（在 `a_h` 的 δ-语言内）：
  取 `u = 0`、`Iu = M·e₁`、`δz = M·(P A_K|_V)⁻¹(P e₀)`（`P` 为到 `1⊥` 的正交投影，
  `V = im δ`），则 `r_EK ≡ 0` 满足 hsplit/hEK，而 `|u_h − Iu|²_{1,h} = M²|w₀|²` 无界，
  右端 `C = 2c₁/(3ρ²)(…)` 固定——结论被违反。缺口正是 **u 与 Iu 的链接**
  （`Iu = I_h u` 的装配机器，L3 待补）；
* 故 `h_u_H2` 取**离散 BH 逐点界**形态（`interpError_pointwise` 的直接一般化），
  这是 u ∈ H² 在离散世界里可用的内容。
* **审查 2 修正（齐次性与半范数）**：原 `h_u_H2` 取
  `|u σ−Iu σ| ≤ ½·H2NormSq(u)·h²`，但 `H2NormSq` 是**二次齐次**
  （`u ↦ c·u` 时平方增长）而左端一次齐次——小振幅 H² 解必违反该假设；
  且 `H2NormSq = H1NormSq + ∑(δ²u)²` 含 H1 项，是范数非半范数。
  修正为 `|u σ−Iu σ| ≤ C_u·h²·H2Semi(u)`：`H2Semi u = ∑σ|δ²u σ|`（H2.lean）
  是**一次齐次半范数**（不含 H1 项；ℚ 无开方，取 ℓ¹ 形作 `√H2SemiSq` 的
  有理替身，`H2SemiSq u = ∑σ(δ²u σ)²` 为其平方形接口，
  `H2SemiSq_le_H2Semi_sq` 给出相容性）。两端对振幅同为一次齐次
  （`H2Semi_smul`），小振幅不破坏假设。
  在此假设下主定理**完全证明**（无占位符），剩余待补只有 `h_u_H2` 的来源
  （L3 连续理论）与 `hsplit`/`hEK` 装配（与 `thm_super_proven` 注释同性质的诚实边界）。

## 与 thm_super_proven_quadratic 的结构对照

* `rBH_concrete p v w`（二次解，`Fin 3`）→ `rBH_full u Iu w`（一般 u，`Fin n`）；
* `C_BH = 3·|p|_{H²}`（三角形逐点界）→ `C_BH = n²·C_u·H2Semi(u)`（一般 n 代数核）；
* 常数平移 `w − w(0)`（第九波：hBH 对常值 w 的必要修正）原样保留。
-/

namespace CMath.Super

open scoped BigOperators
open CMath.Approximation CMath.Sobolev

/-! ## 1. 一般 u 的残差 BH 部分与显式常数 -/

/-- **r_BH 具体化（一般 u）**：插值误差 `u − Iu` 与去常数平移测试函数的内积

    rBH_full u Iu w = ∑σ (u σ − Iu σ)·(w σ − w(0))。

平移 `w − w(0)` 消掉常数模态（hBH 对一切 `w` 量化，常值 `w` 的
`discrete_H1_sq = 0`，左端必须同时消失；`discrete_H1_sq_shift`），
使 `w − w(0)` 满足离散 Poincaré 的 Dirichlet 条件（`shift_zero`）。
与二次解版 `rBH_concrete` 同构，只是误差项从 `interpError` 换成采样差 `u − Iu`。 -/
def rBH_full {n : ℕ} [NeZero n] (u Iu : Fin n → ℚ) (w : Fin n → ℚ) : ℚ :=
  ∑ σ : Fin n, (u σ - Iu σ) * (w σ - w 0)

/-- **显式 BH 常数（一般 u）**：`C_BH = n²·C_u·H2Semi(u)`。

由 H2Semi（S4，一次齐次半范数）控制；非负性由 `H2Semi_nonneg` + `0 ≤ C_u`
保证（`bh_const_full_nonneg`）。二次解版的 `C_BH = 3·|p|_{H²}` 是三角形特化。 -/
def bh_const_full {n : ℕ} (C_u : ℚ) (u : Fin n → ℚ) : ℚ :=
  (n : ℚ) ^ 2 * (C_u * H2Semi u)

/-- **总残差常数 C（显式）**：

    super_full_const c₁ ρ h₀₀ h₀₁ h₁₁ C_u u
      = 2c₁/(3ρ²)·(|h₀₀|+2|h₀₁|+|h₁₁|) + n²·C_u·H2Semi(u)
      = resid_order_const c₁ ρ h₀₀ h₀₁ h₁₁ (bh_const_full C_u u)。 -/
def super_full_const {n : ℕ} (c₁ ρ h00 h01 h11 C_u : ℚ) (u : Fin n → ℚ) : ℚ :=
  resid_order_const c₁ ρ h00 h01 h11 (bh_const_full C_u u)

/-- 显式 BH 常数非负（`H2Semi_nonneg` + `0 ≤ C_u`）。 -/
theorem bh_const_full_nonneg {n : ℕ} (C_u : ℚ) (hC : 0 ≤ C_u) (u : Fin n → ℚ) :
    0 ≤ bh_const_full C_u u := by
  unfold bh_const_full
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 2)
    (mul_nonneg hC (H2Semi_nonneg u))

/-- 总常数 C 非负（`resid_order_const_nonneg` + `bh_const_full_nonneg`）。 -/
theorem super_full_const_nonneg {n : ℕ} (c₁ ρ h00 h01 h11 C_u : ℚ)
    (hc₁ : 0 ≤ c₁) (hρ : 0 < ρ) (hC : 0 ≤ C_u) (u : Fin n → ℚ) :
    0 ≤ super_full_const c₁ ρ h00 h01 h11 C_u u := by
  unfold super_full_const
  exact resid_order_const_nonneg c₁ ρ h00 h01 h11 (bh_const_full C_u u)
    hc₁ hρ (bh_const_full_nonneg C_u hC u)

/-! ## 2. hBH 的推论（无 binder）：逐点界 + 配对代数核 -/

/-- **hBH 推论（一般 u，无 binder）**：

    (rBH_full u Iu w)² ≤ (bh_const_full C_u u · h²)² · |w|²_{1,h}。

证明链（全部 ℚ 代数，无根号、无公理）：

1. 配对代数核 `pairing_sq_le`（一般 n；内含 Cauchy–Schwarz + 离散 Poincaré
   `discrete_poincare`）：`|e σ| ≤ M = C_u·h²·H2Semi(u)` 时
   `(∑σ e σ(w σ−w 0))² ≤ M²·n³·|w|²_{1,h}`；
2. 系数比较：`n³ ≤ n⁴`（`n ≥ 1`）⟹ `M²·n³ ≤ (n²·M/h²·h²)²`，
   即 `M²·n³ ≤ (bh_const_full C_u u·h²)²`。

`h_u_H2` 是逐点余项界（`interpError_pointwise` 的一般 u 版，两端对振幅
`u ↦ c·u` 同为**一次齐次**——H2Semi 是半范数，见「设计修正」审查 2 条目）；其来源
（bh_inequality 一般 u 版 + L3 连续↔离散桥）是 S7.1 的诚实边界，见文件头。 -/
theorem rBH_full_sq_le {n : ℕ} [NeZero n] (u Iu : Fin n → ℚ) (h C_u : ℚ)
    (h_u_H2 : ∀ σ : Fin n, |u σ - Iu σ| ≤ C_u * h ^ 2 * H2Semi u) :
    ∀ w : Fin n → ℚ,
      (rBH_full u Iu w) ^ 2
        ≤ (bh_const_full C_u u * h ^ 2) ^ 2 * Stability.discrete_H1_sq w := by
  intro w
  -- ① 配对代数核（含离散 Poincaré）：M = C_u·h²·H2Semi(u)
  have hkey : (rBH_full u Iu w) ^ 2
      ≤ (C_u * h ^ 2 * H2Semi u) ^ 2 * (n : ℚ) ^ 3 * Stability.discrete_H1_sq w := by
    unfold rBH_full
    exact pairing_sq_le (fun σ : Fin n => u σ - Iu σ) w (C_u * h ^ 2 * H2Semi u) h_u_H2
  -- ② 系数比较：n³ ≤ n⁴ ⟹ M²·n³ ≤ (n²·M)²
  have hcoef : (C_u * h ^ 2 * H2Semi u) ^ 2 * (n : ℚ) ^ 3
      ≤ (bh_const_full C_u u * h ^ 2) ^ 2 := by
    have hX : 0 ≤ (C_u * H2Semi u) ^ 2 * h ^ 4 :=
      mul_nonneg (sq_nonneg (C_u * H2Semi u)) (by positivity)
    have hL : (C_u * h ^ 2 * H2Semi u) ^ 2 * (n : ℚ) ^ 3
        = (C_u * H2Semi u) ^ 2 * h ^ 4 * (n : ℚ) ^ 3 := by ring
    have hR : (bh_const_full C_u u * h ^ 2) ^ 2
        = (C_u * H2Semi u) ^ 2 * h ^ 4 * (n : ℚ) ^ 4 := by
      unfold bh_const_full
      ring
    have hn1 : (1 : ℚ) ≤ (n : ℚ) :=
      Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
    have hn34 : (n : ℚ) ^ 3 ≤ (n : ℚ) ^ 4 := by
      have hstep : (n : ℚ) ^ 3 * 1 ≤ (n : ℚ) ^ 3 * (n : ℚ) :=
        mul_le_mul_of_nonneg_left hn1 (pow_nonneg (Nat.cast_nonneg n) 3)
      simpa [pow_succ] using hstep
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hn34 hX
  -- ③ 合成
  exact le_trans hkey
    (mul_le_mul_of_nonneg_right hcoef (Consistency.discrete_H1_sq_nonneg w))

/-! ## 3. thm_super_proven_full：一般 H² 函数的超收敛（无 hBH binder） -/

/-- **超收敛主定理（一般 H² 函数，无 hBH binder）**：

    |e_h|²_{1,h} ≤ (super_full_const c₁ ρ h₀₀ h₀₁ h₁₁ u · h^{1+αs}
                     / (c_coef Nstar ρ · α))²

其中显式常数

    C = super_full_const c₁ ρ h₀₀ h₀₁ h₁₁ C_u u
      = 2c₁/(3ρ²)·(|h₀₀|+2|h₀₁|+|h₁₁|) + n²·C_u·H2Semi(u)。

与 `thm_super_proven_quadratic` 相比：

* `u : Fin n → ℚ` 是**一般 H² 函数**的顶点值（不只是二次多项式）；
* 残差 BH 部分是 `rBH_full u Iu`（采样差配对），由 `h_u_H2`（离散 BH 逐点界，
  一次齐次半范数 H2Semi 控制）+ `rBH_full_sq_le` 给出 hBH——**hBH 不是 binder**；
* `C_BH := bh_const_full C_u u = n²·C_u·H2Semi(u)` 显式，`hCBH` 由
  `bh_const_full_nonneg C_u hCu` 证出；代数核 `pairing_sq_le` 是一般 n 的。

残差侧仍剩 `hsplit`（装配拆分）与 `hEK`（E_K 装配）两条 binder——
它们属于全局装配层（仓库内无 `a_h ↔ gK` 装配机器，与 `thm_super_proven`
注释同性质的诚实边界）。几何/Λ 假设与 `thm_super_proven` 逐字相同。

`h_u_H2` 的来源（bh_inequality 一般 u 版 + L3 连续↔离散桥，即 `Iu = I_h u`
的装配机器）是剩余的分析缺口；**任意 (u, Iu) 形态的陈述为假**
（反例见文件头与 docs/FAILURES.md 第十四波），故逐点链接必须进假设。 -/
theorem thm_super_proven_full {n : ℕ} [NeZero n] (v : Fin n → Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (u_h Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ)
    (u : Fin n → ℚ) (C_u : ℚ) (r_EK : (Fin n → ℚ) → ℚ)
    (h c₁ ρ Nstar α β : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ)
    (hscheme : ∀ w : Fin n → ℚ, Consistency.a_h v Λ u_h w = l w)
    (hsplit : ∀ w : Fin n → ℚ,
      l w - Consistency.a_h v Λ Iu w = r_EK w + rBH_full u Iu w)
    (hEK : ∀ w : Fin n → ℚ,
      (r_EK w) ^ 2 ≤ gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2
        * Stability.discrete_H1_sq w)
    (h_u_H2 : ∀ σ : Fin n, |u σ - Iu σ| ≤ C_u * h ^ 2 * H2Semi u)
    (hCu : 0 ≤ C_u)
    (hc₁ : 0 ≤ c₁) (hαs : αs ≤ 1) (hh1 : h ≤ 1)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (hn : 3 ≤ n) (hnstar : (n : ℚ) ≤ Nstar)
    (harea : 0 < area v) (hS : ∀ σ, 0 ≤ ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < Mesh.lensq v σ)
    (hlensq_h : ∀ σ, Mesh.lensq v σ ≤ h^2)
    (hnstar_h : ∀ σ, dot (nstar v σ) (nstar v σ) ≤ h^2)
    (hsr : Coercivity.shapeRegular v h ρ)
    (hK : area v ≤ Nstar * h^2 / 2)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hΛα : ∀ z : Pt, α * dot z z ≤ dot z (CellMatrix.matvec Λ z))
    (hΛβ : ∀ z : Pt, dot z (CellMatrix.matvec Λ z) ≤ β * dot z z)
    (hlam : ∀ z : Pt, (3 * ρ^3 / (4 * Nstar)) * dot z z
      ≤ dot z (CellMatrix.matvec (Mesh.M v) z)) :
    Stability.discrete_H1_sq (Consistency.error_vector u_h Iu)
      ≤ (super_full_const c₁ ρ h00 h01 h11 C_u u * h^(1 + αs)
          / (Consistency.c_coef Nstar ρ * α)) ^ 2 := by
  -- 步骤 1（已证）：hBH 形态由逐点界 + 配对代数核（含离散 Poincaré）导出
  have hBH : ∀ w : Fin n → ℚ,
      (rBH_full u Iu w) ^ 2
        ≤ (bh_const_full C_u u * h ^ 2) ^ 2 * Stability.discrete_H1_sq w :=
    rBH_full_sq_le u Iu h C_u h_u_H2
  -- 步骤 2：代入 thm_super_proven（r_BH := rBH_full u Iu，C_BH := bh_const_full C_u u；
  -- hCBH 由 bh_const_full_nonneg 证出）
  exact thm_super_proven v Λ u_h Iu l r_EK (rBH_full u Iu)
    h c₁ ρ Nstar α β αs h00 h01 h11 (bh_const_full C_u u)
    hscheme hsplit hEK hBH
    hc₁ (bh_const_full_nonneg C_u hCu u) hαs hh1
    hpos hρ hρ1 hN3 hn hnstar
    harea hS hlensq_pos hlensq_h hnstar_h hsr hK hα hβ hΛα hΛβ hlam

end CMath.Super

/-! ## 收尾自检：红灯断言（退出码 0 ∧ 无占位符 ∧ #print axioms ⊆ 三项标准公理） -/

-- 数值自检：零函数的显式常数 C_BH = 0（bh_const_full C_u 0 = n²·(C_u·H2Semi 0) = 0）。
example (C_u : ℚ) : CMath.Super.bh_const_full C_u (0 : Fin 4 → ℚ) = 0 := by
  rw [CMath.Super.bh_const_full, CMath.Sobolev.H2Semi_zero]
  ring

-- 数值自检：Iu = u 时残差配对恒为 0（rBH_full u u = 0，hBH 平凡成立）。
example (u : Fin 3 → ℚ) (w : Fin 3 → ℚ) :
    CMath.Super.rBH_full u u w = 0 := by
  unfold CMath.Super.rBH_full
  simp

#print axioms CMath.Super.rBH_full_sq_le
#print axioms CMath.Super.bh_const_full_nonneg
#print axioms CMath.Super.super_full_const_nonneg
#print axioms CMath.Super.thm_super_proven_full
