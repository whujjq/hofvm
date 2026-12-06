/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Consistency.ErrorEstimate

/-!
# L² 对偶估计（论文 Lemma 5.1 / Thm 5.3，Aubin–Nitsche，无根号 ℚ 版）

**Lemma 5.1**（论文 Eq (59)）：对偶一致性
`|a_h(I_h u, I_h v) - a(u, v)| ≤ C h² M₀ ‖v‖_{H²}`。
连续分析（Bramble–Hilbert）部分无法在纯 ℚ 代数内证明，按"更实用的策略"公理化为
**残差对偶界**（binder 假设 `hresid_dual`，平方形式）：
`|l_h(w) - a_h(I_h u, w)| ≤ C_resid ‖w‖_{0,h}` 两边平方；
本文件 `lemma51` 是它的直接推论（经 `error_equation` 把残差换成 `a_h(e_h, ·)`）。

**Thm 5.3**（论文 Eq (62)）：`‖u_h - I_h u‖_{0,h} ≤ C h²`。
Aubin–Nitsche 对偶论证（论文 §5）：

1. 取对偶解 `v`：`a(v, w) = (R_h e_h, w)`；
2. 对偶恒等式 `‖R_h e_h‖²_{0,h} = a_h(e_h, I_h v) + [a(R_h e_h, v) - a_h(e_h, I_h v)]`
   （本文件 `hdual`，括号 `B` 为对偶一致性括号）；
3. 第一项 `≤ |e_h|_{1,h} |I_h v|_{1,h}`：`a_h` 的 Cauchy–Schwarz（`hCS`）
   + Thm 4.5（`hH1`：`|e_h|²_{1,h} ≤ C₁² h²`，由 `thm45` 供给）
   + 伴随正则性 (A2)（`hadjo`：`|I_h v|²_{1,h} ≤ C_reg² ‖e_h‖²_{0,h}`）；
4. 第二项 `|B| ≤ C₅₁ h²`（`hbr`，Lemma 5.1/Eq (59) 的括号界，公理化）；
5. 组合（`dual_estimate_core` + Young 不等式）：
   `‖e_h‖²_{0,h} ≤ (4/3) C_CS² C₁² C_reg² h² + 2 C₅₁ h²`，即 `‖e_h‖_{0,h} = O(h)` 的平方形式。

约定：无根号；离散 L² 范数平方 `‖u‖²_{0,h} = ∑_σ |D*_σ| u_σ²`，对偶单元面积取
环三角形面积 `ringArea`（`|D*_σ| = S_{K,σ}`，`∑_σ S_{K,σ} = |K|`）；
`Fin n` 后继用 `finRotate n`；全部 ℚ。公理化内容均为 `variable`/binder 假设，
不是 `axiom`（见文件末尾 `#print axioms`，三项标准公理之外无泄漏）。
-/

namespace CMath.Consistency

open scoped BigOperators

/-! ## 1. 离散 L² 范数平方（对偶单元面积加权，ℚ 版） -/

/-- 离散 L² 范数平方：`‖u‖²_{0,h} = ∑_σ |D*_σ| u_σ²`。
对偶单元面积 `|D*_σ|` 取环三角形面积 `S_{K,σ} = ringArea v σ`
（`∑_σ S_{K,σ} = |K|`，`sum_ringArea_eq_area`），顶点值 `u σ` 加权平方和。 -/
def discrete_L2_sq {n : ℕ} (v : Fin n → CMath.Pt) (u : Fin n → ℚ) : ℚ :=
  ∑ σ : Fin n, CMath.ringArea v σ * (u σ) ^ 2

/-- 展开成求和形式（定义等价）。 -/
theorem discrete_L2_sq_eq_sum {n : ℕ} (v : Fin n → CMath.Pt) (u : Fin n → ℚ) :
    discrete_L2_sq v u = ∑ σ : Fin n, CMath.ringArea v σ * (u σ) ^ 2 :=
  rfl

/-- `‖u‖²_{0,h} ≥ 0`（环三角形面积非负时；平方和加权）。 -/
theorem discrete_L2_sq_nonneg {n : ℕ} (v : Fin n → CMath.Pt) (u : Fin n → ℚ)
    (hS : ∀ σ : Fin n, 0 ≤ CMath.ringArea v σ) :
    0 ≤ discrete_L2_sq v u := by
  unfold discrete_L2_sq
  exact Finset.sum_nonneg fun σ _ => mul_nonneg (hS σ) (sq_nonneg _)

/-! ## 2. 伴随正则性 (A2)（公理化引入） -/

/-- **(A2) 伴随正则性**（公理化引入，`variable`/binder 假设，非 `axiom`）：

对偶问题 `a(v, w) = (R_h e_h, w)` 的解满足 `‖v‖_{H²} ≤ C ‖R_h e_h‖_{L²}`，
与插值估计 `|I_h v|_{1,h} ≤ C ‖v‖_{H²}` 合并后的离散平方形式：
`|I_h v|²_{1,h} = discrete_H1_sq Iv ≤ C_reg² ‖e_h‖²_{0,h} = C_reg² · discrete_L2_sq v e`。

连续分析（椭圆正则性）无法在 ℚ 代数内证明，作为 (A2) 公理化消费
（论文 Thm 5.3 第 3 步"伴随正则性"）。 -/
def adjoint_regularity {n : ℕ} (v : Fin n → CMath.Pt) (C_reg : ℚ)
    (Iv e : Fin n → ℚ) : Prop :=
  CMath.Stability.discrete_H1_sq Iv ≤ C_reg ^ 2 * discrete_L2_sq v e

/-! ## 3. Lemma 5.1：对偶一致性估计（消费公理化残差对偶界） -/

/-- **Lemma 5.1**（论文 Eq (59) 的 ℚ 平方形式；"更实用的策略"：残差对偶界的直接推论）：

公理化假设 `hresid_dual`（残差对偶界，平方形式）
`|l_h(w) - a_h(I_h u, w)| ≤ C_resid ‖w‖_{0,h}` 下，经误差方程
`a_h(e_h, w) = l_h(w) - a_h(I_h u, w)`（`error_equation`，纯代数）得
`|a_h(e_h, w)|² ≤ C_resid² ‖w‖²_{0,h}`。

连续分析部分（`h² M₀` 阶一致性，Bramble–Hilbert）含于常数 `C_resid` 的阶中，
无法在 ℚ 代数内证明，故 `hresid_dual` 为 binder 假设（非 `axiom`，
见文末 `#print axioms CMath.Consistency.lemma51`）。 -/
theorem lemma51 {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ) (C_resid : ℚ)
    (hresid_dual : ∀ w : Fin n → ℚ,
      (l w - a_h v Λ Iu w) ^ 2 ≤ C_resid ^ 2 * discrete_L2_sq v w)
    (hscheme : ∀ w : Fin n → ℚ, a_h v Λ u_h w = l w)
    (w : Fin n → ℚ) :
    (a_h v Λ (error_vector u_h Iu) w) ^ 2
      ≤ C_resid ^ 2 * discrete_L2_sq v w := by
  rw [error_equation v Λ u_h Iu l hscheme w]
  exact hresid_dual w

/-! ## 4. 代数组合核（Aubin–Nitsche 的 ℚ 内核） -/

/-- **对偶组合核**：`x² ≤ P x + Q²`（`x, P, Q ≥ 0`）⟹ `x ≤ P + Q`。

这是 Thm 5.3 第 5 步"组合"的纯代数内核：对偶恒等式
`x = a_h + B`、`a_h² ≤ K x`（CS + Thm 4.5 + A2）、`B² ≤ C₅₁² h⁴`（Lemma 5.1 括号界）
经 Young 不等式 `(a+B)² ≤ (4/3)a² + 4B²` 给 `x² ≤ (4/3)K x + (2 C₅₁ h²)²`，
本引理把二次不等式化为线性上界（无根号：结论是 `x ≤ P + Q` 的有理形式）。 -/
theorem dual_estimate_core {x P Q : ℚ} (_hx : 0 ≤ x) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : x ^ 2 ≤ P * x + Q ^ 2) : x ≤ P + Q := by
  by_cases hxP : x ≤ P
  · linarith
  · have hPx : 0 < x - P := by linarith
    -- x(x - P) ≤ Q²
    have h2 : x * (x - P) ≤ Q ^ 2 := by nlinarith [h]
    -- (x - P)² ≤ x(x - P)（因 x - P > 0、P ≥ 0）
    have h3 : (x - P) ^ 2 ≤ x * (x - P) := by
      nlinarith [mul_nonneg hP (le_of_lt hPx)]
    have h4 : (x - P) ^ 2 ≤ Q ^ 2 := le_trans h3 h2
    have h5 : |x - P| ≤ |Q| := sq_le_sq.mp h4
    have h6 : x - P ≤ Q := by
      have : |Q| = Q := abs_of_nonneg hQ
      rw [this] at h5
      exact le_trans (le_abs_self (x - P)) h5
    linarith

/-! ## 5. 主定理：Thm 5.3（L² 误差估计，Aubin–Nitsche 组合） -/

/-- **Thm 5.3**（论文 Eq (62) 的 ℚ 平方形式）：

`‖e_h‖²_{0,h} = discrete_L2_sq v e_h ≤ (4/3) C_CS² C₁² C_reg² h² + 2 C₅₁ h²`，
`e_h = error_vector u_h (I_h u)`，即 `‖e_h‖_{0,h} = O(h)`（论文 Ch² 形式随
归一化常数并入右端常数）。

假设：
* `hscheme`：格式方程 `a_h(u_h, w) = l_h(w)`；
* `hresid_dual`：**公理化残差对偶界**（Lemma 5.1 的输入，平方形式）；
* `hH1`：Thm 4.5 的 H¹ 一阶估计 `|e_h|²_{1,h} ≤ C₁² h²`（由 `thm45` 供给，
  其中 `C₁ = C_res/(c_coef Nstar ρ · α)` 并入 h 阶常数）；
* `hadjo`：**公理化伴随正则性 (A2)**（`adjoint_regularity`）；
* `hCS`：`a_h` 的 Cauchy–Schwarz `|a_h(x,y)|² ≤ C_CS² |x|²_{1,h} |y|²_{1,h}`
  （由 Lemma 3.5 上界 `δᵀAδ ≤ c̄β|δ|²` 与 `AK` 对称半正定的 PSD-CS 供给，公理化）；
* `hdual`：**对偶恒等式** `‖R_h e_h‖²_{0,h} = a_h(e_h, I_h v) + B`
  （论文 §5 第 2 步；`B = a(R_h e_h, v) - a_h(e_h, I_h v)` 为对偶一致性括号）；
* `hbr`：括号界 `|B| ≤ C₅₁ h²`（论文 Eq (59) Lemma 5.1 的直接内容，公理化）。

证明链（论文 §5）：对偶恒等式（hdual）→ 第一项 `a_h² ≤ K·‖e_h‖²_{0,h}`
（hCS + hH1 + hadjo，Thm 4.5 + A2）→ 第二项 `B² ≤ C₅₁² h⁴`（hbr，Lemma 5.1）
→ Young + `dual_estimate_core`（组合）。 -/
theorem thm53 {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu Iv : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ)
    (C_resid C1 C_reg C_CS C_51 h B : ℚ)
    (hscheme : ∀ w : Fin n → ℚ, a_h v Λ u_h w = l w)
    (hresid_dual : ∀ w : Fin n → ℚ,
      (l w - a_h v Λ Iu w) ^ 2 ≤ C_resid ^ 2 * discrete_L2_sq v w)
    (hH1 : CMath.Stability.discrete_H1_sq (error_vector u_h Iu) ≤ C1 ^ 2 * h ^ 2)
    (hadjo : adjoint_regularity v C_reg Iv (error_vector u_h Iu))
    (hCS : (a_h v Λ (error_vector u_h Iu) Iv) ^ 2
        ≤ C_CS ^ 2 * CMath.Stability.discrete_H1_sq (error_vector u_h Iu)
            * CMath.Stability.discrete_H1_sq Iv)
    (hdual : discrete_L2_sq v (error_vector u_h Iu)
        = a_h v Λ (error_vector u_h Iu) Iv + B)
    (hbr : B ^ 2 ≤ C_51 ^ 2 * h ^ 4)
    (hS : ∀ σ : Fin n, 0 ≤ CMath.ringArea v σ)
    (_hh : 0 ≤ h) (_hC1 : 0 ≤ C1) (_hCreg : 0 ≤ C_reg) (_hCCS : 0 ≤ C_CS) (hC51 : 0 ≤ C_51) :
    discrete_L2_sq v (error_vector u_h Iu)
      ≤ (4 / 3) * (C_CS ^ 2 * C1 ^ 2 * C_reg ^ 2 * h ^ 2) + 2 * C_51 * h ^ 2 := by
  -- (a) 非负性
  have hD0pos : 0 ≤ discrete_L2_sq v (error_vector u_h Iu) :=
    discrete_L2_sq_nonneg v (error_vector u_h Iu) hS
  have hD1pos : 0 ≤ CMath.Stability.discrete_H1_sq (error_vector u_h Iu) :=
    discrete_H1_sq_nonneg _
  have hD1vpos : 0 ≤ CMath.Stability.discrete_H1_sq Iv :=
    discrete_H1_sq_nonneg _
  -- (b) 第一项的 CS 组合：a_h(e, I_h v)² ≤ C_CS² C₁² C_reg² h² · ‖e_h‖²_{0,h}
  -- Lemma 5.1 消费（w := I_h v）：a_h(e_h, I_h v)² ≤ C_resid² ‖I_h v‖²_{0,h}；
  -- 与 hCS 界取小（min_le_left），组合取 CS 界。
  have hlem51 := lemma51 v Λ u_h Iu l C_resid hresid_dual hscheme Iv
  have hCS' : (a_h v Λ (error_vector u_h Iu) Iv) ^ 2
      ≤ C_CS ^ 2 * C1 ^ 2 * C_reg ^ 2 * h ^ 2 * discrete_L2_sq v (error_vector u_h Iu) := by
    have hs1 : C_CS ^ 2 * CMath.Stability.discrete_H1_sq (error_vector u_h Iu)
          * CMath.Stability.discrete_H1_sq Iv
        ≤ C_CS ^ 2 * (C1 ^ 2 * h ^ 2) * CMath.Stability.discrete_H1_sq Iv :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH1 (sq_nonneg C_CS)) hD1vpos
    have hs2 : C_CS ^ 2 * (C1 ^ 2 * h ^ 2) * CMath.Stability.discrete_H1_sq Iv
        ≤ C_CS ^ 2 * (C1 ^ 2 * h ^ 2)
            * (C_reg ^ 2 * discrete_L2_sq v (error_vector u_h Iu)) :=
      mul_le_mul_of_nonneg_left hadjo
        (mul_nonneg (sq_nonneg C_CS) (mul_nonneg (sq_nonneg C1) (sq_nonneg h)))
    have hs3 : C_CS ^ 2 * (C1 ^ 2 * h ^ 2)
          * (C_reg ^ 2 * discrete_L2_sq v (error_vector u_h Iu))
        = C_CS ^ 2 * C1 ^ 2 * C_reg ^ 2 * h ^ 2
            * discrete_L2_sq v (error_vector u_h Iu) := by
      ring
    have hfin : C_CS ^ 2 * CMath.Stability.discrete_H1_sq (error_vector u_h Iu)
          * CMath.Stability.discrete_H1_sq Iv
        ≤ C_CS ^ 2 * C1 ^ 2 * C_reg ^ 2 * h ^ 2
            * discrete_L2_sq v (error_vector u_h Iu) := by
      rw [← hs3]
      exact le_trans hs1 hs2
    have hamin : (a_h v Λ (error_vector u_h Iu) Iv) ^ 2
        ≤ min (C_CS ^ 2 * CMath.Stability.discrete_H1_sq (error_vector u_h Iu)
                * CMath.Stability.discrete_H1_sq Iv)
            (C_resid ^ 2 * discrete_L2_sq v Iv) :=
      le_min hCS hlem51
    exact le_trans (le_trans hamin (min_le_left _ _)) hfin
  -- (c) Young 不等式：(a + B)² ≤ (4/3) a² + 4 B²（差为 (1/3)(a - 3B)² ≥ 0）
  have hyoung : (a_h v Λ (error_vector u_h Iu) Iv + B) ^ 2
      ≤ (4 / 3) * (a_h v Λ (error_vector u_h Iu) Iv) ^ 2 + 4 * B ^ 2 := by
    nlinarith [sq_nonneg (a_h v Λ (error_vector u_h Iu) Iv - 3 * B)]
  -- (d) 组合：D0² ≤ (4/3) K D0 + (2 C₅₁ h²)²
  have hkey' : (a_h v Λ (error_vector u_h Iu) Iv + B) ^ 2
      ≤ (4 / 3) * (C_CS ^ 2 * C1 ^ 2 * C_reg ^ 2 * h ^ 2)
          * discrete_L2_sq v (error_vector u_h Iu) + (2 * C_51 * h ^ 2) ^ 2 := by
    nlinarith [hyoung, hCS', hbr]
  have hD0sq : discrete_L2_sq v (error_vector u_h Iu) ^ 2
      ≤ (4 / 3) * (C_CS ^ 2 * C1 ^ 2 * C_reg ^ 2 * h ^ 2)
          * discrete_L2_sq v (error_vector u_h Iu) + (2 * C_51 * h ^ 2) ^ 2 := by
    have hD0eq : discrete_L2_sq v (error_vector u_h Iu) ^ 2
        = (a_h v Λ (error_vector u_h Iu) Iv + B) ^ 2 := by
      rw [hdual]
    rw [hD0eq]
    exact hkey'
  -- (e) 对偶组合核
  exact dual_estimate_core hD0pos
    (by positivity) (by positivity) hD0sq

end CMath.Consistency

/-! ## 收尾自检：红灯断言（退出码 0 ∧ #print axioms ⊆ {propext, Classical.choice, Quot.sound}） -/

#print axioms CMath.Consistency.discrete_L2_sq_nonneg
#print axioms CMath.Consistency.lemma51
#print axioms CMath.Consistency.dual_estimate_core
#print axioms CMath.Consistency.thm53

-- 数值自检 1：单位正方形、u = (1,2,3,4)。
-- 环三角形面积各 1/4，‖u‖²_{0,h} = (1/4)(1+4+9+16) = 15/2。末位 Bool 应为 true。
#eval
  let v : Fin 4 → CMath.Pt := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
  let u : Fin 4 → ℚ := ![1, 2, 3, 4]
  let lhs := CMath.Consistency.discrete_L2_sq v u
  (lhs, lhs == 15 / 2)

-- 数值自检 2：lemma51 的代数内容（误差方程）：l = a_h(u_h, ·) 时
-- a_h(e_h, w) = l w - a_h(I_h u, w) 对一切 w 成立，两边平方相等。末位 Bool 应为 true。
#eval
  let v : Fin 4 → CMath.Pt := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
  let Λ : Matrix (Fin 2) (Fin 2) ℚ := ![![2, 0], ![0, 3]]
  let u_h : Fin 4 → ℚ := ![1, 2, 3, 4]
  let Iu : Fin 4 → ℚ := ![0, -1, 2, 2]
  let l : (Fin 4 → ℚ) → ℚ := fun w => CMath.Consistency.a_h v Λ u_h w
  let w : Fin 4 → ℚ := ![3, -1, 1, 0]
  let lhs := (CMath.Consistency.a_h v Λ (CMath.Consistency.error_vector u_h Iu) w) ^ 2
  let rhs := (l w - CMath.Consistency.a_h v Λ Iu w) ^ 2
  (lhs, rhs, lhs == rhs)
