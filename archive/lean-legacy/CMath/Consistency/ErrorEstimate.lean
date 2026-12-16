/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Stability.Coercivity
import CMath.Stability.DiscreteCoercivity

/-!
# Thm 4.5 H¹ 一阶误差估计（代数骨架 + 公理化一致性）

论文 Thm 4.5：`|u_h - I_h u|_{1,h} ≤ C h M₁`。证明链（论文 §4）：

1. **误差方程**（本文件 `error_equation`，纯代数）：
   `a_h(e_h, v_h) = l_h(v_h) - a_h(I_h u, v_h)`。
   由格式方程 `a_h(u_h, w) = l_h(w)`（`hscheme`）与 `a_h` 第一变量的线性
   （`a_h_sub_left`）得到。
2. **一致性 Lemma 4.3**（连续分析）：`|l_h(v_h) - a_h(I_h u, v_h)| ≤ C h M₁ |v_h|_{1,h}`。
   连续分析无法在纯 ℚ 代数上形式化，**公理化为定理假设 `hresid`**（平方形式，
   对应上式两边平方、`|v_h|²_{1,h} = discrete_H1_sq v_h`；不是 `axiom`，
   是 `variable`/binder 假设——见文末 `#print axioms`，三项标准公理之外无泄漏）。
3. **强制性**（Lemma 3.5，已有）：`CMath.Stability.coercivity_local` 下界
   `c α |δ|² ≤ δᵀ A_K δ`，`c = ρ²/(2 C₀²)`（本文件缩写 `c_coef`），
   经 `coercivity_a_h` 换成 `a_h` 语言：`c_coef Nstar ρ * α * |z|²_{1,h} ≤ a_h(z, z)`。
4. **组合**（本文件 `h1_estimate_core`，纯代数）：取 `v_h = e_h`，
   `cα D ≤ R` 且 `R² ≤ C² D`（`D = |e_h|²_{1,h} ≥ 0`）⟹ `D ≤ (C/(cα))²`。

无根号约定：结论写平方形式 `discrete_H1_sq e_h ≤ (C_res / (c_coef Nstar ρ * α))^2`，
即 `|e_h|_{1,h} ≤ C_res/(cα)` 的两边平方。全部 ℚ，`Fin n` 后继用 `finRotate n`。
-/

namespace CMath.Consistency

open scoped BigOperators

/-! ## 0. 强制性常数（无根号） -/

/-- 强制性常数 `c = ρ²/(2 C₀²)`（`coercivity_local` 下界系数 `(ρ²/(2 C₀²))·α` 中的 `c`）。 -/
def c_coef (Nstar ρ : ℚ) : ℚ := ρ^2 / (2 * CMath.Stability.C0_sq Nstar ρ)

/-! ## 1. 离散双线性型 `a_h`（AK 的求和形式） -/

/-- 离散双线性型 `a_h(u, w) = ∑_σ ∑_τ δu_σ (A_K)_{στ} δw_τ`。

论文 `a_h(u,v) = ∑_K B(δu_K, δv_K)` 的单元级；由 `AK = B(basis σ, basis τ)`
（`CellMatrix.AK`）给出，是 `δᵀ A_K δ` 的双线性化。 -/
def a_h {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u w : Fin n → ℚ) : ℚ :=
  ∑ σ : Fin n, ∑ τ : Fin n,
    CMath.Scheme.delta u σ * CMath.CellMatrix.AK v Λ σ τ * CMath.Scheme.delta w τ

/-- `a_h(u,u)` 就是二次型 `δᵀ A_K δ = B(δu, δu)`（`Positive.quad_form_AK`）。 -/
theorem a_h_self_eq_B {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u : Fin n → ℚ) :
    a_h v Λ u u
      = CMath.CellMatrix.B v Λ (CMath.Scheme.delta u) (CMath.Scheme.delta u) := by
  unfold a_h
  exact CMath.Positive.quad_form_AK v Λ (CMath.Scheme.delta u)

/-! ## 2. `δ` 与 `a_h` 的线性 -/

/-- `δ` 对差分线性：`δ(u₁ - u₂) = δu₁ - δu₂`（逐点；`finRotate` 后继结构自动保持）。 -/
theorem delta_sub {n : ℕ} (u₁ u₂ : Fin n → ℚ) (σ : Fin n) :
    CMath.Scheme.delta (u₁ - u₂) σ
      = CMath.Scheme.delta u₁ σ - CMath.Scheme.delta u₂ σ := by
  unfold CMath.Scheme.delta
  simp only [Pi.sub_apply]
  ring

/-- `a_h` 对第一变量的线性（差分形式）：
`a_h(u₁ - u₂, w) = a_h(u₁, w) - a_h(u₂, w)`。 -/
theorem a_h_sub_left {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u₁ u₂ w : Fin n → ℚ) :
    a_h v Λ (u₁ - u₂) w = a_h v Λ u₁ w - a_h v Λ u₂ w := by
  have hdelta : ∀ σ : Fin n, CMath.Scheme.delta (u₁ - u₂) σ
      = CMath.Scheme.delta u₁ σ - CMath.Scheme.delta u₂ σ :=
    fun σ => delta_sub u₁ u₂ σ
  unfold a_h
  have hterm : ∀ σ : Fin n,
      (∑ τ : Fin n, CMath.Scheme.delta (u₁ - u₂) σ * CMath.CellMatrix.AK v Λ σ τ
          * CMath.Scheme.delta w τ)
        = (∑ τ : Fin n, CMath.Scheme.delta u₁ σ * CMath.CellMatrix.AK v Λ σ τ
            * CMath.Scheme.delta w τ)
          - (∑ τ : Fin n, CMath.Scheme.delta u₂ σ * CMath.CellMatrix.AK v Λ σ τ
              * CMath.Scheme.delta w τ) := by
    intro σ
    rw [hdelta σ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro τ _
    ring
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  exact Finset.sum_sub_distrib _ _

/-! ## 3. 误差向量与误差方程 -/

/-- 误差向量 `e_h = u_h - I_h u`（顶点值之差；`Iu = I_h u` 为插值）。
误差的边差分自动满足 `δ e_h = δu_h - δ(I_h u)`（`error_vector_delta`）。 -/
def error_vector {n : ℕ} (u_h Iu : Fin n → ℚ) : Fin n → ℚ := u_h - Iu

/-- `error_vector` 就是逐点差（定义展开）。 -/
theorem error_vector_eq {n : ℕ} (u_h Iu : Fin n → ℚ) :
    error_vector u_h Iu = u_h - Iu := rfl

/-- 误差的边差分：`δ e_h = δu_h - δ(I_h u)`。 -/
theorem error_vector_delta {n : ℕ} (u_h Iu : Fin n → ℚ) (σ : Fin n) :
    CMath.Scheme.delta (error_vector u_h Iu) σ
      = CMath.Scheme.delta u_h σ - CMath.Scheme.delta Iu σ := by
  rw [error_vector_eq]
  exact delta_sub u_h Iu σ

/-- **误差方程**（论文 §4 第 1 步，纯代数）：

`a_h(e_h, v_h) = l_h(v_h) - a_h(I_h u, v_h)` 对一切顶点值 `v_h`。

由格式方程 `hscheme : a_h(u_h, w) = l_h(w)`（离散分部求和后 `F = A_K δ` 的
Galerkin 形式）与 `a_h_sub_left` 直接得到。边界条件 `U_h⁰` 的限制在单元级
签名中不显式出现（`w` 取遍 `Fin n → ℚ`，装配备齐后可收窄）。 -/
theorem error_equation {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ)
    (hscheme : ∀ w : Fin n → ℚ, a_h v Λ u_h w = l w) (w : Fin n → ℚ) :
    a_h v Λ (error_vector u_h Iu) w = l w - a_h v Λ Iu w := by
  rw [error_vector_eq, a_h_sub_left, hscheme]

/-! ## 4. 半范数非负与代数组合（组合是纯代数的） -/

/-- `|u|²_{1,h} = discrete_H1_sq u ≥ 0`（平方和）。 -/
theorem discrete_H1_sq_nonneg {n : ℕ} (u : Fin n → ℚ) :
    0 ≤ CMath.Stability.discrete_H1_sq u := by
  unfold CMath.Stability.discrete_H1_sq
  exact Finset.sum_nonneg fun σ _ => sq_nonneg _

/-- **代数组合核**（论文 §4 第 4 步的 ℚ 平方形式）：

强制性 `ca · D ≤ R` 与残差界 `R² ≤ Cres² · D`（`D ≥ 0`、`ca > 0`）⟹
`D ≤ (Cres / ca)²`。

这是 `cα |e|²_{1,h} ≤ a_h(e,e) = R(e)`、`R(e)² ≤ C² |e|²_{1,h}`
⟹ `|e|_{1,h} ≤ C/(cα)` 两边平方后的纯代数内核。 -/
theorem h1_estimate_core {ca D R Cres : ℚ}
    (hca : 0 < ca) (hD : 0 ≤ D) (hcoer : ca * D ≤ R) (hresid : R ^ 2 ≤ Cres ^ 2 * D) :
    D ≤ (Cres / ca) ^ 2 := by
  have hcaD : 0 ≤ ca * D := mul_nonneg (le_of_lt hca) hD
  have hR0 : 0 ≤ R := by linarith
  -- (ca·D)² ≤ R² ≤ Cres²·D（乘法保序，不引 nlinarith 高次单项式）
  have hstep1 : (ca * D) * (ca * D) ≤ R * (ca * D) :=
    mul_le_mul_of_nonneg_right hcoer hcaD
  have hstep2 : R * (ca * D) ≤ R * R :=
    mul_le_mul_of_nonneg_left hcoer hR0
  have hresid' : R * R ≤ Cres ^ 2 * D := by rw [← pow_two]; exact hresid
  have hkey : (ca * D) * (ca * D) ≤ Cres ^ 2 * D :=
    le_trans hstep1 (le_trans hstep2 hresid')
  have hconv : (ca * D) * (ca * D) = ca ^ 2 * D ^ 2 := by ring
  rw [hconv] at hkey
  -- 分 D = 0 / D > 0
  by_cases hD0 : D = 0
  · rw [hD0]
    exact sq_nonneg _
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    have hkey2 : (ca ^ 2 * D) * D ≤ Cres ^ 2 * D := by
      have hconv2 : (ca ^ 2 * D) * D = ca ^ 2 * D ^ 2 := by rw [pow_two]; ring
      rw [hconv2]
      exact hkey
    have hkey3 : ca ^ 2 * D ≤ Cres ^ 2 :=
      le_of_mul_le_mul_right hkey2 hDpos
    have hcapos : 0 < ca ^ 2 := by rw [pow_two]; exact mul_pos hca hca
    rw [div_pow]
    rw [le_div_iff₀ hcapos, mul_comm]
    exact hkey3

/-! ## 5. 强制性在 `a_h` 语言中的形式（消费 `coercivity_local`） -/

/-- **`a_h` 强制性**（论文 Thm 3.6 / Lemma 3.5 下界，`coercivity_local` 的换语言）：

`c_coef Nstar ρ · α · |z|²_{1,h} ≤ a_h(z, z)`，
`c_coef Nstar ρ = ρ²/(2 C₀²)`。

对 `δ = δz` 直接套用 `CMath.Stability.coercivity_local` 下界即得
（`a_h v Λ z z = δᵀ A_K δ`、`discrete_H1_sq z = |δ|²`，均定义等价）。 -/
theorem coercivity_a_h {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (h Nstar ρ α β : ℚ)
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
      ≤ CMath.dot z (CMath.CellMatrix.matvec (CMath.Mesh.M v) z))
    (z : Fin n → ℚ) :
    c_coef Nstar ρ * α * CMath.Stability.discrete_H1_sq z ≤ a_h v Λ z z := by
  have hpair := CMath.Stability.coercivity_local v Λ (CMath.Scheme.delta z)
    h Nstar ρ α β
    hpos hρ hρ1 hN3 hn hnstar harea hS hlensq_pos hlensq_h hnstar_h hsr hK
    hα hβ hΛα hΛβ hlam
  exact hpair.1

/-! ## 6. 主定理：Thm 4.5（H¹ 一阶误差估计） -/

/-- **Thm 4.5**（论文：`|u_h - I_h u|_{1,h} ≤ C h M₁` 的 ℚ 平方形式）：

`|e_h|²_{1,h} ≤ (C_res / (c_coef Nstar ρ · α))²`，
`e_h = error_vector u_h (I_h u)`，`c_coef Nstar ρ = ρ²/(2C₀²)`。

假设：
* `hscheme`：格式方程 `a_h(u_h, w) = l_h(w)`（代数，`F = A_K δ` 的 Galerkin 形式）；
* `hresid`：**公理化残差界**（Lemma 4.3 一致性 + 装配相消的 ℚ 平方形式）
  `|l_h(w) - a_h(I_h u, w)| ≤ C_res |w|_{1,h}` 两边平方；
  连续分析部分（`h M₁` 阶一致性）无法在 ℚ 代数内证明，故作为 binder 假设传入
  （不是 `axiom`，见 `#print axioms CMath.Consistency.thm45`）；
* 其余几何假设与 `coercivity_local` 相同（A1 形状正则族 + `Λ ≥ αI` +
  Rayleigh 下界 `hlam`，由 EigenBound 供给）。

证明链：`error_equation`（误差方程）→ `coercivity_a_h`（强制性）
→ `h1_estimate_core`（代数组合）。 -/
theorem thm45 {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ) (C_res : ℚ)
    (hscheme : ∀ w : Fin n → ℚ, a_h v Λ u_h w = l w)
    (hresid : ∀ w : Fin n → ℚ,
      (l w - a_h v Λ Iu w) ^ 2
        ≤ C_res ^ 2 * CMath.Stability.discrete_H1_sq w)
    (h Nstar ρ α β : ℚ)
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
    CMath.Stability.discrete_H1_sq (error_vector u_h Iu)
      ≤ (C_res / (c_coef Nstar ρ * α)) ^ 2 := by
  -- (a) 强制性常数为正
  have hNpos : 0 < Nstar := lt_of_lt_of_le (by norm_num) hN3
  have hC0pos : 0 < CMath.Stability.C0_sq Nstar ρ := by
    have h1 : 0 < (1 + 8 * Nstar / (3 * ρ^3) : ℚ) := by positivity
    unfold CMath.Stability.C0_sq
    nlinarith [sq_nonneg (1 + 8 * Nstar / (3 * ρ^3)), hNpos]
  have hccapos : 0 < c_coef Nstar ρ * α := by
    unfold c_coef
    have h2 : 0 < 2 * CMath.Stability.C0_sq Nstar ρ := mul_pos (by norm_num) hC0pos
    have h3 : 0 < ρ ^ 2 / (2 * CMath.Stability.C0_sq Nstar ρ) :=
      div_pos (sq_pos_of_pos hρ) h2
    exact mul_pos h3 hα
  -- (b) 半范数平方非负
  have hD : 0 ≤ CMath.Stability.discrete_H1_sq (error_vector u_h Iu) :=
    discrete_H1_sq_nonneg _
  -- (c) 强制性 @ e_h（coercivity_local）
  have hcoer := coercivity_a_h v Λ h Nstar ρ α β
    hpos hρ hρ1 hN3 hn hnstar harea hS hlensq_pos hlensq_h hnstar_h hsr hK
    hα hβ hΛα hΛβ hlam (error_vector u_h Iu)
  -- (d) 误差方程 @ e_h：a_h(e,e) = l(e) - a_h(I_h u, e) =: R
  have heq := error_equation v Λ u_h Iu l hscheme (error_vector u_h Iu)
  have hcoer' : c_coef Nstar ρ * α
        * CMath.Stability.discrete_H1_sq (error_vector u_h Iu)
        ≤ l (error_vector u_h Iu) - a_h v Λ Iu (error_vector u_h Iu) := by
    rw [← heq]
    exact hcoer
  -- (e) 公理化残差界 @ e_h
  have hresid' : (l (error_vector u_h Iu) - a_h v Λ Iu (error_vector u_h Iu)) ^ 2
      ≤ C_res ^ 2 * CMath.Stability.discrete_H1_sq (error_vector u_h Iu) :=
    hresid (error_vector u_h Iu)
  -- (f) 代数组合
  exact h1_estimate_core hccapos hD hcoer' hresid'

end CMath.Consistency

/-! ## 收尾自检：红灯断言（退出码 0 ∧ #print axioms ⊆ {propext, Classical.choice, Quot.sound}） -/

#print axioms CMath.Consistency.a_h_self_eq_B
#print axioms CMath.Consistency.a_h_sub_left
#print axioms CMath.Consistency.error_equation
#print axioms CMath.Consistency.h1_estimate_core
#print axioms CMath.Consistency.coercivity_a_h
#print axioms CMath.Consistency.thm45

-- 数值自检：单位正方形、Λ = diag(2,3)。
-- a_h 第一变量线性：a_h(u₁-u₂,w) = a_h(u₁,w) - a_h(u₂,w)，末位 Bool 应为 true。
#eval
  let v : Fin 4 → CMath.Pt := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
  let Λ : Matrix (Fin 2) (Fin 2) ℚ := ![![2, 0], ![0, 3]]
  let u1 : Fin 4 → ℚ := ![1, 2, 3, 4]
  let u2 : Fin 4 → ℚ := ![0, -1, 2, 2]
  let w : Fin 4 → ℚ := ![3, -1, 1, 0]
  let lhs := CMath.Consistency.a_h v Λ (u1 - u2) w
  let rhs := CMath.Consistency.a_h v Λ u1 w - CMath.Consistency.a_h v Λ u2 w
  (lhs, rhs, lhs == rhs)
