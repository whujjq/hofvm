/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Approximation.DiscretePoincare

/-!
# 离散 Sobolev 空间 H¹ / H²（多边形网格顶点函数，纯 ℚ）

目标 C（一般 H² 函数去公理化）的基础设施第一步（S4.1）：在多边形网格顶点函数
`u : Fin n → ℚ` 上定义离散 H¹ / H² 范数平方与相应"空间"。

**设计原则**（与项目纯 ℚ、无根号风格一致）：

* **离散版**：顶点值 + 边差分 `δu σ = u σ − u (finRotate n σ)`，不需要连续 Sobolev 理论；
* 对接 `CMath.Stability.discrete_H1_sq`（单单元 `|u|²_{1,h} = ∑σ (δu σ)²`）；
* Poincaré 桥由 `CMath.Approximation.discrete_poincare`（Dirichlet 版，常数 `n²`）提供；
* 为 Bramble-Hilbert 一般版（一般 H² 函数）做准备。

**核心定义**：

* `H1NormSq u = |u|²_{1,h} + ∑σ (u σ)²`（半范数 + 顶点 L²）；
* `H1 n = {u | 0 ≤ H1NormSq u}`；
* `H2NormSq u = H1NormSq u + ∑σ (δu (finRotate n σ) − δu σ)²`（一阶差分的差分）。

注：ℚ 上离散设置中每个函数的 H¹ 范数都有限（无 `∞` 记法可用），故 `H1 n = Set.univ`
（`H1_eq_univ`）；"空间"接口形状保留，供 Bramble-Hilbert 一般版调用。

**常数警示**：任务书原始形态 `H1NormSq u ≤ 2 · |u|²_{1,h}`（`u 0 = 0`）**为假**，
反例 `n = 4, u = (0,1,1,1)`：`|u|²_{1,h} = 2` 而 `H1NormSq u = 5 > 4`。
正确常数为 `n² + 1`（`H1NormSq_le_discrete_H1_sq`）；反例记录见
`H1NormSq_le_two_counterexample` 与 `docs/FAILURES.md` 第十波。
-/

namespace CMath.Sobolev

open scoped BigOperators

/-! ## 1. 核心定义 -/

/-- 离散 H¹ 范数平方：`|u|²_{1,h} + ∑σ (u σ)²`（论文 Eq 29 的半范数 + 顶点 L² 项）。 -/
def H1NormSq {n : ℕ} (u : Fin n → ℚ) : ℚ :=
  CMath.Stability.discrete_H1_sq u + ∑ σ : Fin n, (u σ)^2

/-- H¹ 范数平方的展开形（定义等式，供不等式链改写用）。 -/
theorem H1NormSq_eq {n : ℕ} (u : Fin n → ℚ) :
    H1NormSq u = CMath.Stability.discrete_H1_sq u + ∑ σ : Fin n, (u σ)^2 :=
  rfl

/-- H¹ 空间（离散版）：所有有限 H¹ 范数的顶点函数。
ℚ 离散设置下有限性恒真（见 `H1_eq_univ`），此处保留"有限范数"的接口形状。 -/
def H1 (n : ℕ) : Set (Fin n → ℚ) := {u | 0 ≤ H1NormSq u}

/-- H² 范数平方（离散版）：H¹ 范数 + 二阶差分 `δu (rot σ) − δu σ` 的平方和。 -/
def H2NormSq {n : ℕ} (u : Fin n → ℚ) : ℚ :=
  H1NormSq u + ∑ σ : Fin n, (CMath.Scheme.delta u (finRotate n σ) - CMath.Scheme.delta u σ)^2

/-! ## 2. 基本引理 -/

/-- H¹ 范数平方非负。 -/
theorem H1NormSq_nonneg {n : ℕ} (u : Fin n → ℚ) : 0 ≤ H1NormSq u :=
  add_nonneg
    (Finset.sum_nonneg fun σ _ => sq_nonneg (CMath.Scheme.delta u σ))
    (Finset.sum_nonneg fun σ _ => sq_nonneg (u σ))

/-- 零函数的 H¹ 范数平方为 0。 -/
theorem H1NormSq_zero {n : ℕ} : H1NormSq (0 : Fin n → ℚ) = 0 := by
  simp [H1NormSq, CMath.Stability.discrete_H1_sq, CMath.Scheme.delta]

/-- **H¹ 范数平方为 0 当且仅当函数为 0**（顶点 L² 项已足够控制）。 -/
theorem H1NormSq_eq_zero {n : ℕ} (u : Fin n → ℚ) : H1NormSq u = 0 ↔ u = 0 := by
  rw [H1NormSq_eq]
  constructor
  · intro h
    have hd : 0 ≤ CMath.Stability.discrete_H1_sq u :=
      Finset.sum_nonneg fun σ _ => sq_nonneg (CMath.Scheme.delta u σ)
    have hl : 0 ≤ ∑ σ : Fin n, (u σ)^2 :=
      Finset.sum_nonneg fun σ _ => sq_nonneg (u σ)
    have h2 : ∑ σ : Fin n, (u σ)^2 = 0 := by linarith
    funext σ
    have hσ : (u σ)^2 ≤ ∑ τ : Fin n, (u τ)^2 :=
      Finset.single_le_sum (fun τ _ => sq_nonneg (u τ)) (Finset.mem_univ σ)
    have hz : (u σ)^2 = 0 := by nlinarith [sq_nonneg (u σ)]
    exact sq_eq_zero_iff.mp hz
  · intro h
    rw [h]
    simp [CMath.Stability.discrete_H1_sq, CMath.Scheme.delta]

/-- H¹ 范数控制半范数：`|u|²_{1,h} ≤ H1NormSq u`。 -/
theorem discrete_H1_sq_le_H1NormSq {n : ℕ} (u : Fin n → ℚ) :
    CMath.Stability.discrete_H1_sq u ≤ H1NormSq u := by
  have h2 : 0 ≤ ∑ σ : Fin n, (u σ)^2 := Finset.sum_nonneg fun σ _ => sq_nonneg (u σ)
  exact le_add_of_nonneg_right h2

/-- **离散 Poincaré 桥**：`u 0 = 0` 时 `H1NormSq u ≤ (n² + 1) · |u|²_{1,h}`。

证明链：`discrete_poincare`（`∑σ (u σ)² ≤ n² · |u|²_{1,h}`）+ 半范数非负。
注：任务书原始常数 `2` 不成立（见 `H1NormSq_le_two_counterexample`），正确常数为 `n² + 1`。 -/
theorem H1NormSq_le_discrete_H1_sq {n : ℕ} [NeZero n] (u : Fin n → ℚ) (h0 : u 0 = 0) :
    H1NormSq u ≤ ((n : ℚ)^2 + 1) * CMath.Stability.discrete_H1_sq u := by
  have hp : (∑ σ : Fin n, (u σ)^2)
      ≤ (n : ℚ)^2 * CMath.Stability.discrete_H1_sq u :=
    CMath.Approximation.discrete_poincare u h0
  rw [H1NormSq_eq]
  have hstep : CMath.Stability.discrete_H1_sq u + ∑ σ : Fin n, (u σ)^2
      ≤ CMath.Stability.discrete_H1_sq u
          + (n : ℚ)^2 * CMath.Stability.discrete_H1_sq u :=
    add_le_add le_rfl hp
  have hsum : CMath.Stability.discrete_H1_sq u
        + (n : ℚ)^2 * CMath.Stability.discrete_H1_sq u
      = ((n : ℚ)^2 + 1) * CMath.Stability.discrete_H1_sq u := by ring
  linarith

/-! ## 3. 常数 2 反例（任务书原始形态为假） -/

/-- 反例函数：`n = 4, u = (0,1,1,1)`（满足 `u 0 = 0`）。 -/
def u4 : Fin 4 → ℚ := ![0, 1, 1, 1]

/-- 反例的半范数：`δu = (−1,0,0,1)` ⟹ `|u|²_{1,h} = 2`。 -/
theorem discrete_H1_sq_u4 : CMath.Stability.discrete_H1_sq u4 = 2 := by
  simp [CMath.Stability.discrete_H1_sq, CMath.Scheme.delta, u4, Fin.sum_univ_four]
  <;> norm_num

/-- 反例的 H¹ 范数平方：`H1NormSq u4 = 2 + 3 = 5 > 4 = 2 · |u|²_{1,h}`。 -/
theorem H1NormSq_u4 : H1NormSq u4 = 5 := by
  rw [H1NormSq_eq, discrete_H1_sq_u4]
  simp [u4, Fin.sum_univ_four]
  norm_num

/-- **任务书原始形态 `H1NormSq u ≤ 2 · |u|²_{1,h}`（`u 0 = 0`）为假**：
n = 4、u = (0,1,1,1) 时 `|u|²_{1,h} = 2` 而 `H1NormSq u = 5 > 4`。
正确的 Poincaré 桥常数为 `n² + 1`（`H1NormSq_le_discrete_H1_sq`）。 -/
theorem H1NormSq_le_two_counterexample :
    ¬ (H1NormSq u4 ≤ 2 * CMath.Stability.discrete_H1_sq u4) := by
  rw [H1NormSq_u4, discrete_H1_sq_u4]
  norm_num

/-! ## 4. H² 引理 -/

/-- H² 范数平方非负。 -/
theorem H2NormSq_nonneg {n : ℕ} (u : Fin n → ℚ) : 0 ≤ H2NormSq u :=
  add_nonneg (H1NormSq_nonneg u)
    (Finset.sum_nonneg fun σ _ =>
      sq_nonneg (CMath.Scheme.delta u (finRotate n σ) - CMath.Scheme.delta u σ))

/-- H² 范数控制 H¹ 范数：`H1NormSq u ≤ H2NormSq u`。 -/
theorem H1NormSq_le_H2NormSq {n : ℕ} (u : Fin n → ℚ) :
    H1NormSq u ≤ H2NormSq u := by
  show H1NormSq u
      ≤ H1NormSq u + ∑ σ : Fin n, (CMath.Scheme.delta u (finRotate n σ) - CMath.Scheme.delta u σ)^2
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun σ _ =>
      sq_nonneg (CMath.Scheme.delta u (finRotate n σ) - CMath.Scheme.delta u σ))

/-! ## 5. H¹ 空间接口 -/

/-- 离散 ℚ 设置下有限性恒真：`H1 n = univ`。 -/
theorem H1_eq_univ (n : ℕ) : H1 n = Set.univ :=
  Set.eq_univ_of_forall fun u => H1NormSq_nonneg u

end CMath.Sobolev

-- 红灯断言：主定理无 sorry，axioms 仅标准三项。
#print axioms CMath.Sobolev.H1NormSq_eq_zero
#print axioms CMath.Sobolev.discrete_H1_sq_le_H1NormSq
#print axioms CMath.Sobolev.H1NormSq_le_discrete_H1_sq
#print axioms CMath.Sobolev.H1NormSq_le_two_counterexample
#print axioms CMath.Sobolev.H1_eq_univ

-- 自检：反例数值 u4 = (0,1,1,1)：|u|²_{1,h} = 2，H1NormSq = 5，H2NormSq = 5 + 6 = 11。
#eval
  let u : Fin 4 → ℚ := ![0, 1, 1, 1]
  (CMath.Stability.discrete_H1_sq u, CMath.Sobolev.H1NormSq u, CMath.Sobolev.H2NormSq u)

-- 自检：Poincaré 桥数值 n = 4, u = (0,1,2,3)：H1NormSq = 12 + 14 = 26 ≤ 17 · 12 = 204。
#eval
  let u : Fin 4 → ℚ := ![0, 1, 2, 3]
  (CMath.Sobolev.H1NormSq u ≤ ((4 : ℚ)^2 + 1) * CMath.Stability.discrete_H1_sq u)
