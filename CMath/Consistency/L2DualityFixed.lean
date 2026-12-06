/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Consistency.ErrorEstimate
import CMath.Consistency.L2Duality

/-!
# L² 收敛阶修正：残差界强制含 h² 因子，结论升级为 ‖e‖²_{0,h} ≤ O(h⁴)（范数 O(h²)）

**要修什么**：`CMath/Consistency/L2Duality.lean` 的 `thm53` 只证到
`‖e_h‖²_{0,h} ≤ (4/3)·C_CS²·C1²·C_reg²·h² + 2·C_51·h² = O(h²)`（范数 O(h)），
而论文 Eq (62) 声称 `‖u_h - I_h u‖_{0,h} ≤ C h²`（范数 O(h²)）。

**根因**：论文 Lemma 5.1（Eq (59)）的残差界带一致性因子
`|residual| ≤ C h² (⋯)`，但旧 `hresid_dual` 写成
`(l w - a_h(I_h u, w))² ≤ C_resid² ‖w‖²_{0,h}`——`h²` 被丢进无约束常数 `C_resid`，
下游所有含残差常数的括号/第一项都退化成 O(1)。

**修正方案**（本文件）：残差界强制携带 `h²`（`hresid_dual_h2`）：
`(l w - a_h(I_h u, w))² ≤ (C_resid · h²)² · ‖w‖²_{0,h}`。
所有消费该界的量（第一项 `a_h(e_h, I_h v)`、对偶一致性括号 `B`）随之一律携带
`h²` 因子，Aubin–Nitsche 组合后：

`‖e_h‖²_{0,h} ≤ ((4/3)·C_resid²·C_reg² + 4·C_51²) · h⁴ = O(h⁴)`，
即 `‖e_h‖_{0,h} ≤ √(⋯) · h² = O(h²)`（ℚ 无根号，以平方形式陈述）。

**交付物**：
1. `hresid_dual_h2`：修正后的残差界（含 h² 因子）；
2. `thm53_h2`：修正后的 L² 定理（结论 O(h⁴)）；
3. 对比：与原 `thm53` 的差异（见文件末节「对比」）。

**与 `L2Duality.lean` 的关系**：本文件是 `L2Duality.lean` 的修正版替代（drop-in 语义），
但声明名已全部区分（带 `_h2`/`_L2` 后缀，如 `discrete_L2_sq_h2`、`adjoint_regularity_L2`），
故两者**可同时 import**（`CMath.lean` 即如此，无撞名）。
本文末尾 import `L2Duality` 即为挂该弃用标记（历史教训见 FAILURES.md 第一波：
早期版本曾以同名定义重导出，整合时撞名，后改为后缀命名）。

公理化内容（残差对偶界、对偶一致性括号界、伴随正则性）均为 `variable`/binder 假设，
不是 `axiom`（见文末 `#print axioms`，三项标准公理之外无泄漏）。
-/

namespace CMath.Consistency

open scoped BigOperators

/-! ## 1. 离散 L² 范数平方（与 `L2Duality.lean` 同名同义，drop-in） -/

/-- 离散 L² 范数平方：`‖u‖²_{0,h} = ∑_σ |D*_σ| u_σ²`。
对偶单元面积 `|D*_σ|` 取环三角形面积 `S_{K,σ} = ringArea v σ`
（`∑_σ S_{K,σ} = |K|`），顶点值 `u σ` 加权平方和。与 `L2Duality.discrete_L2_sq` 定义等价。 -/
def discrete_L2_sq_h2 {n : ℕ} (v : Fin n → CMath.Pt) (u : Fin n → ℚ) : ℚ :=
  ∑ σ : Fin n, CMath.ringArea v σ * (u σ) ^ 2

/-- 展开成求和形式（定义等价）。 -/
theorem discrete_L2_sq_eq_sum_h2 {n : ℕ} (v : Fin n → CMath.Pt) (u : Fin n → ℚ) :
    discrete_L2_sq_h2 v u = ∑ σ : Fin n, CMath.ringArea v σ * (u σ) ^ 2 :=
  rfl

/-- `‖u‖²_{0,h} ≥ 0`（环三角形面积非负时；平方和加权）。 -/
theorem discrete_L2_sq_nonneg_h2 {n : ℕ} (v : Fin n → CMath.Pt) (u : Fin n → ℚ)
    (hS : ∀ σ : Fin n, 0 ≤ CMath.ringArea v σ) :
    0 ≤ discrete_L2_sq_h2 v u := by
  unfold discrete_L2_sq_h2
  exact Finset.sum_nonneg fun σ _ => mul_nonneg (hS σ) (sq_nonneg _)

/-! ## 2. 修正的残差对偶界（含 h² 因子）—— 任务 1 -/

/-- **`hresid_dual_h2`：修正后的残差对偶界（含 h² 因子）**，
论文 Lemma 5.1 / Eq (59) 的 ℚ 平方形式：

`(l w - a_h(I_h u, w)) ^ 2 ≤ (C_resid · h ^ 2) ^ 2 · discrete_L2_sq_h2 v w`。

与旧 `hresid_dual` 的唯一差别是右端：`C_resid ^ 2` → `(C_resid * h ^ 2) ^ 2`，
即**强制残差界携带一致性因子 `h²`**。论文 Lemma 5.1 给的是
`|a_h(I_h u, I_h v) - a(u, v)| ≤ C h² M₀ ‖v‖_{H²}`——常数乘 `h²`；
旧版把 `h²` 丢进无约束的 `C_resid`，使 `thm53` 只能证到范数 O(h)。

连续分析部分（Bramble–Hilbert）仍无法在纯 ℚ 代数内证明，故为 binder 假设
（非 `axiom`，见文末 `#print axioms`）。 -/
def hresid_dual_h2 {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ) (C_resid h : ℚ) (w : Fin n → ℚ) : Prop :=
  (l w - a_h v Λ Iu w) ^ 2 ≤ (C_resid * h ^ 2) ^ 2 * discrete_L2_sq_h2 v w

/-! ## 3. 伴随正则性 (A2) 的 L² 形式 -/

/-- **(A2) 伴随正则性（L² 形式）**（公理化引入，binder 假设，非 `axiom`）：

`‖I_h v‖²_{0,h} ≤ C_reg² · ‖e_h‖²_{0,h}`。

由对偶正则性 `‖v‖_{H²} ≤ C_reg' ‖e_h‖_{0,h}` 与插值稳定性
`‖I_h v‖_{0,h} ≤ C ‖v‖_{H²}` 合并、常数吸收而得（连续分析，同旧 `adjoint_regularity`
的公理化性质）。与旧版 `adjoint_regularity`（H¹ 形式
`|I_h v|²_{1,h} ≤ C_reg² ‖e_h‖²_{0,h}`）不同：修正后的第一项由残差直接控制，
需要的是对偶解的 **L²** 控制而非 H¹ 控制。 -/
def adjoint_regularity_L2 {n : ℕ} (v : Fin n → CMath.Pt) (C_reg : ℚ)
    (Iv e : Fin n → ℚ) : Prop :=
  discrete_L2_sq_h2 v Iv ≤ C_reg ^ 2 * discrete_L2_sq_h2 v e

/-! ## 4. Lemma 5.1（h² 版）：残差界经误差方程换到 `a_h(e_h, ·)` -/

/-- **Lemma 5.1（h² 版）**：`hresid_dual_h2` + 误差方程的直接推论：

`|a_h(e_h, w)| ≤ C_resid · h² · ‖w‖_{0,h}` 的平方形式
`(a_h(e_h, w))² ≤ (C_resid · h²)² · ‖w‖²_{0,h}`。

证明与旧 `lemma51` 逐字同构（`error_equation` 把残差换成 `a_h(e_h, ·)`），
只是右端常数携带 `h²`。 -/
theorem lemma51_h2 {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ) (C_resid h : ℚ)
    (hresid_h2 : ∀ w : Fin n → ℚ, hresid_dual_h2 v Λ Iu l C_resid h w)
    (hscheme : ∀ w : Fin n → ℚ, a_h v Λ u_h w = l w)
    (w : Fin n → ℚ) :
    (a_h v Λ (error_vector u_h Iu) w) ^ 2
      ≤ (C_resid * h ^ 2) ^ 2 * discrete_L2_sq_h2 v w := by
  rw [error_equation v Λ u_h Iu l hscheme w]
  exact hresid_h2 w

/-! ## 5. 对偶组合核（h² 版）：`x² ≤ C·x` ⟹ `x ≤ C` -/

/-- **对偶组合核（h² 版）**：`x² ≤ C · x`（`x, C ≥ 0`）⟹ `x ≤ C`。

这是 Thm 5.3 修正版"组合"的纯代数内核：对偶恒等式 `x = a_h + B`、
`a_h² ≤ K x`（`K = (C_resid h²)² C_reg²`）、`B² ≤ (C_51 h²)² x` 经 Young 不等式
`(a+B)² ≤ (4/3)a² + 4B²` 给 `x² ≤ ((4/3)K' + 4(C_51 h²)²) · x`，
本引理把二次不等式 `x² ≤ C x` 化为线性上界 `x ≤ C`（无根号）。

与旧 `dual_estimate_core`（`x² ≤ P x + Q² ⟹ x ≤ P + Q`）不同：修正后括号界
`B²` 携带 `x = ‖e_h‖²_{0,h}` 因子（而非绝对界 `Q²`），故右端整体是 `C · x`。 -/
theorem dual_estimate_core_h2 {x C : ℚ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (h : x ^ 2 ≤ C * x) : x ≤ C := by
  by_cases hx0 : x = 0
  · rw [hx0]
    exact hC
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hxx : x * x ≤ C * x := by nlinarith [h]
    exact le_of_mul_le_mul_right hxx hxpos

/-! ## 6. 主定理：Thm 5.3 修正版（L² 二阶，Aubin–Nitsche 组合）—— 任务 2 -/

/-- **Thm 5.3 修正版**（论文 Eq (62) 的 ℚ 平方形式，O(h⁴)）：

`‖e_h‖²_{0,h} = discrete_L2_sq_h2 v e_h ≤ ((4/3)·C_resid²·C_reg² + 4·C_51²) · h⁴`，
`e_h = error_vector u_h (I_h u)`，即 `‖e_h‖_{0,h} = O(h²)`——与论文 Eq (62) 同阶。

假设：
* `hscheme`：格式方程 `a_h(u_h, w) = l_h(w)`（代数）；
* `hresid_dual_h2`：**修正的残差对偶界（含 h² 因子）**（Lemma 5.1 的输入，平方形式）；
* `hadjo_L2`：**公理化伴随正则性 (A2) 的 L² 形式** `adjoint_regularity_L2`；
* `hdual`：对偶恒等式 `‖R_h e_h‖²_{0,h} = a_h(e_h, I_h v) + B`
  （`B = a(R_h e_h, v) - a_h(e_h, I_h v)` 为对偶一致性括号，与旧 `thm53` 相同）；
* `hbr_h2`：括号界 `B² ≤ (C_51 · h²)² · ‖e_h‖²_{0,h}`——论文 Eq (59) 的
  `|B| ≤ C h² M₀ ‖v‖_{H²}` 与 (A2) `‖v‖_{H²} ≤ C_reg' ‖e_h‖_{0,h}` 合并、
  常数并入 `C_51`（**同样携带 h² 因子**：这正是"残差界含 h²"在括号项上的形态）；
* `hS`：环三角形面积非负（`‖·‖²_{0,h}` 非负）。

证明链（论文 §5，h² 因子全程保留）：
1. `lemma51_h2` @ `w := I_h v`：`a_h(e_h, I_h v)² ≤ (C_resid h²)² ‖I_h v‖²_{0,h}`；
2. `hadjo_L2`：`‖I_h v‖²_{0,h} ≤ C_reg² ‖e_h‖²_{0,h}`
   ⇒ 第一项 `a_h(e_h, I_h v)² ≤ (C_resid h²)² C_reg² · ‖e_h‖²_{0,h}`；
3. `hbr_h2`：`B² ≤ (C_51 h²)² · ‖e_h‖²_{0,h}`；
4. Young `(a+B)² ≤ (4/3)a² + 4B²` + `dual_estimate_core_h2`（组合）：
   `‖e_h‖²_{0,h} ≤ (4/3)(C_resid h²)² C_reg² + 4(C_51 h²)² = ((4/3)C_resid²C_reg² + 4C_51²)·h⁴`。

与旧 `thm53` 相比：旧版第一项走 hCS + Thm 4.5(`hH1`) + 伴随正则性 H¹ 形式，
给出 `a_h² ≤ C_CS² C1² C_reg² h² · ‖e_h‖²`（仅 h²），**丢失了 Lemma 5.1 的
一致性因子 h²**；修正版第一项直接由含 h² 的残差界控制（h⁴），括号项同样 h⁴，
故整体 `‖e_h‖²_{0,h} = O(h⁴)`。H¹ 路线（`hH1`/`hCS`）不再需要。 -/
theorem thm53_h2 {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu Iv : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ)
    (C_resid C_reg C_51 h B : ℚ)
    (hscheme : ∀ w : Fin n → ℚ, a_h v Λ u_h w = l w)
    (hresid_dual_h2 : ∀ w : Fin n → ℚ,
      hresid_dual_h2 v Λ Iu l C_resid h w)
    (hadjo_L2 : adjoint_regularity_L2 v C_reg Iv (error_vector u_h Iu))
    (hdual : discrete_L2_sq_h2 v (error_vector u_h Iu)
        = a_h v Λ (error_vector u_h Iu) Iv + B)
    (hbr_h2 : B ^ 2 ≤ (C_51 * h ^ 2) ^ 2
        * discrete_L2_sq_h2 v (error_vector u_h Iu))
    (hS : ∀ σ : Fin n, 0 ≤ CMath.ringArea v σ) :
    discrete_L2_sq_h2 v (error_vector u_h Iu)
      ≤ ((4 / 3) * C_resid ^ 2 * C_reg ^ 2 + 4 * C_51 ^ 2) * h ^ 4 := by
  -- 记号：D0 = ‖e_h‖²_{0,h}，a = a_h(e_h, I_h v)
  have hD0pos : 0 ≤ discrete_L2_sq_h2 v (error_vector u_h Iu) :=
    discrete_L2_sq_nonneg_h2 v (error_vector u_h Iu) hS
  -- (a) Lemma 5.1（h² 版）@ w := I_h v：a² ≤ (C_resid h²)² · ‖I_h v‖²_{0,h}
  have hlem51 := lemma51_h2 v Λ u_h Iu l C_resid h hresid_dual_h2 hscheme Iv
  -- (b) 伴随正则性（L²）代入：a² ≤ (C_resid h²)² · (C_reg² · D0)
  have hamin : (a_h v Λ (error_vector u_h Iu) Iv) ^ 2
      ≤ (C_resid * h ^ 2) ^ 2 * (C_reg ^ 2 * discrete_L2_sq_h2 v (error_vector u_h Iu)) :=
    le_trans hlem51
      (mul_le_mul_of_nonneg_left hadjo_L2 (sq_nonneg (C_resid * h ^ 2)))
  -- (c) Young 不等式：(a + B)² ≤ (4/3) a² + 4 B²（差为 (1/3)(a - 3B)² ≥ 0）
  have hyoung : (a_h v Λ (error_vector u_h Iu) Iv + B) ^ 2
      ≤ (4 / 3) * (a_h v Λ (error_vector u_h Iu) Iv) ^ 2 + 4 * B ^ 2 := by
    nlinarith [sq_nonneg (a_h v Λ (error_vector u_h Iu) Iv - 3 * B)]
  -- (d) 组合：(a+B)² ≤ (4/3)(C_resid h²)²(C_reg² D0) + 4(C_51 h²)² D0
  have hkey' : (a_h v Λ (error_vector u_h Iu) Iv + B) ^ 2
      ≤ (4 / 3) * ((C_resid * h ^ 2) ^ 2 * (C_reg ^ 2 * discrete_L2_sq_h2 v (error_vector u_h Iu)))
          + 4 * ((C_51 * h ^ 2) ^ 2 * discrete_L2_sq_h2 v (error_vector u_h Iu)) := by
    nlinarith [hyoung, hamin, hbr_h2]
  -- (e) 对偶恒等式回代：D0² = (a + B)²
  have hD0sq : discrete_L2_sq_h2 v (error_vector u_h Iu) ^ 2
      ≤ (4 / 3) * ((C_resid * h ^ 2) ^ 2 * (C_reg ^ 2 * discrete_L2_sq_h2 v (error_vector u_h Iu)))
          + 4 * ((C_51 * h ^ 2) ^ 2 * discrete_L2_sq_h2 v (error_vector u_h Iu)) := by
    have hD0eq : discrete_L2_sq_h2 v (error_vector u_h Iu) ^ 2
        = (a_h v Λ (error_vector u_h Iu) Iv + B) ^ 2 := by
      rw [hdual]
    rw [hD0eq]
    exact hkey'
  -- (f) 折叠常数：右端 = ((4/3) C_resid² C_reg² + 4 C_51²) · h⁴ · D0
  have hnorm :
      (4 / 3) * ((C_resid * h ^ 2) ^ 2 * (C_reg ^ 2 * discrete_L2_sq_h2 v (error_vector u_h Iu)))
          + 4 * ((C_51 * h ^ 2) ^ 2 * discrete_L2_sq_h2 v (error_vector u_h Iu))
        = ((4 / 3) * C_resid ^ 2 * C_reg ^ 2 + 4 * C_51 ^ 2) * h ^ 4
            * discrete_L2_sq_h2 v (error_vector u_h Iu) := by
    ring
  have hfinal : discrete_L2_sq_h2 v (error_vector u_h Iu) ^ 2
      ≤ ((4 / 3) * C_resid ^ 2 * C_reg ^ 2 + 4 * C_51 ^ 2) * h ^ 4
          * discrete_L2_sq_h2 v (error_vector u_h Iu) := by
    rw [hnorm] at hD0sq
    exact hD0sq
  -- (g) 常数非负 + 对偶组合核（h² 版）
  have hCtot : 0 ≤ (4 / 3) * C_resid ^ 2 * C_reg ^ 2 + 4 * C_51 ^ 2 := by
    apply add_nonneg
    · apply mul_nonneg _ (sq_nonneg C_reg)
      exact mul_nonneg (by norm_num) (sq_nonneg C_resid)
    · exact mul_nonneg (by norm_num) (sq_nonneg C_51)
  have hC4 : 0 ≤ ((4 / 3) * C_resid ^ 2 * C_reg ^ 2 + 4 * C_51 ^ 2) * h ^ 4 := by
    positivity
  exact dual_estimate_core_h2 hD0pos hC4 hfinal

/-! ## 7. 对比：与原 `thm53`（`L2Duality.lean`）的差异 —— 任务 3 -/

/-!
**结论形状**

| | 原 `thm53` | 本文件 `thm53_h2` |
|---|---|---|
| 结论 | `‖e_h‖²_{0,h} ≤ (4/3)·C_CS²·C1²·C_reg²·h² + 2·C_51·h²` | `‖e_h‖²_{0,h} ≤ ((4/3)·C_resid²·C_reg² + 4·C_51²)·h⁴` |
| 阶 | 平方范数 `O(h²)`，范数 **O(h)** | 平方范数 `O(h⁴)`，范数 **O(h²)** |
| 与论文 Eq (62) | **低一阶** | 同阶 ✓ |

**逐项差异**

| 项 | 原 `thm53` | `thm53_h2` | 为什么 |
|---|---|---|---|
| 残差对偶界 | `hresid_dual`：`(l w - a_h(I_h u,w))² ≤ C_resid² ‖w‖²_{0,h}` | `hresid_dual_h2`：`≤ (C_resid · h²)² ‖w‖²_{0,h}` | 论文 Lemma 5.1 的 `h²` 被旧版丢进无约束常数；修正强制携带 |
| Lemma 5.1 推论 | `lemma51`：`a_h(e_h,w)² ≤ C_resid² ‖w‖²` | `lemma51_h2`：`a_h(e_h,w)² ≤ (C_resid h²)² ‖w‖²` | 同上，h² 随残差界进入 |
| 第一项来源 | `hCS` + `hH1`（Thm 4.5，`|e|²_{1,h} ≤ C1²h²`）+ `hadjo`（A2，H¹ 形式）⇒ `a_h² ≤ C_CS²C1²C_reg²·h²·D0`（仅 h²） | `lemma51_h2` + `hadjo_L2`（A2，L² 形式）⇒ `a_h² ≤ (C_resid h²)²C_reg²·D0`（**h⁴**） | 这是丢失的一阶的所在：组合时走纯 Cauchy–Schwarz 丢了 Lemma 5.1 的一致性因子 `h`；修正后第一项直接由含 `h²` 的残差控制 |
| 对偶括号界 | `hbr`：`B² ≤ C_51²·h⁴`（绝对界，`|B| = O(h²)`） | `hbr_h2`：`B² ≤ (C_51·h²)²·‖e_h‖²_{0,h}` | 同一 Lemma 5.1 的 h² 因子 + (A2) `‖v‖_{H²} ≤ C_reg‖e_h‖_{0,h}`；旧绝对界会让组合后的 Q 项停在 O(h²) |
| 组合核 | `dual_estimate_core`：`x² ≤ P x + Q² ⟹ x ≤ P + Q` | `dual_estimate_core_h2`：`x² ≤ C x ⟹ x ≤ C` | 修正后两项都携带 `x = ‖e_h‖²_{0,h}` 因子，右端整体是 `C·x` |
| 附加非负假设 | `0 ≤ h, C1, C_reg, C_CS, C_51` 五条 | 0 条（常数全部只以平方/偶次幂出现，`sq_nonneg`/`positivity` 自动给非负） | 结论常数折叠成 `((4/3)C_resid²C_reg² + 4C_51²)·h⁴`，无需符号假设 |
| 需要的输入 | `hH1`、`hCS`、`hadjo`（H¹） | `hadjo_L2`（L²）；**不再需要** Thm 4.5 的 H¹ 估计与 `a_h` 的 Cauchy–Schwarz | 第一项改由残差直接控制 |

**一句话**：旧 `thm53` 的 O(h) 不是组合技巧问题，而是**假设里丢了论文 Lemma 5.1 的
`h²`**；把 `hresid_dual` 修正为 `hresid_dual_h2`（含 h²）后，Aubin–Nitsche 两项
分别变成 O(h⁴)（第一项 `(C_resid h²)²C_reg²·D0`、括号 `(C_51 h²)²·D0`），
组合即得 `‖e_h‖²_{0,h} ≤ O(h⁴)`，即 `‖e_h‖_{0,h} ≤ O(h²)`，与 Eq (62) 对齐。

**诚实边界（不变）**：`hresid_dual_h2`、`hadjo_L2`、`hbr_h2` 仍是 binder 假设
（Bramble–Hilbert、椭圆正则性、对偶插值均需连续分析，ℚ 代数内不可证）；
本文件修正的是**阶的传递**：只要残差界如论文 Lemma 5.1 所述带 `h²`，
结论就是 `O(h⁴)`。修正前"假设无 h² ⇒ 结论必然只有 O(h²)"，两者都是精确的。
-/

end CMath.Consistency

/-! ## 收尾自检：红灯断言（退出码 0 ∧ #print axioms ⊆ {propext, Classical.choice, Quot.sound}，无占位证明） -/

#print axioms CMath.Consistency.discrete_L2_sq_nonneg_h2
#print axioms CMath.Consistency.lemma51_h2
#print axioms CMath.Consistency.dual_estimate_core_h2
#print axioms CMath.Consistency.thm53_h2

-- 数值自检：单位正方形、u = (1,2,3,4)。
-- 环三角形面积各 1/4，‖u‖²_{0,h} = (1/4)(1+4+9+16) = 15/2。末位 Bool 应为 true。
#eval
  let v : Fin 4 → CMath.Pt := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
  let u : Fin 4 → ℚ := ![1, 2, 3, 4]
  let lhs := CMath.Consistency.discrete_L2_sq_h2 v u
  (lhs, lhs == 15 / 2)

-- 数值自检：thm53_h2 结论右端的常数折叠（h = 2, C_resid = 1, C_reg = 3, C_51 = 5）：
-- ((4/3)·1·9 + 4·25)·16 = (12 + 100)·16 = 1792。末位 Bool 应为 true。
#eval
  let h : ℚ := 2
  let C_resid : ℚ := 1
  let C_reg : ℚ := 3
  let C_51 : ℚ := 5
  let rhs := ((4 / 3) * C_resid ^ 2 * C_reg ^ 2 + 4 * C_51 ^ 2) * h ^ 4
  (rhs, rhs == 1792)

/-! ## 8. 规范名约定（审查 1 整理）：`thm53_h2` 为准 -/

-- 旧名 `thm53`（弱版 O(h)，对比见第 7 节）标记弃用；规范名 `thm53_h2`（O(h⁴)）。
