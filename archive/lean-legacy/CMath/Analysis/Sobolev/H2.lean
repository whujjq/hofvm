/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Analysis.Sobolev.H1

/-!
# 离散二阶差分 δ² 与 H² Sobolev 空间（S4.2）

目标 C（一般 H² 函数去公理化）的基础设施第二步：在多边形网格顶点函数
`u : Fin n → ℚ` 上补全离散 H² 结构——二阶差分 `δ²` 算子、`H2NormSq` 的
`δ²` 形接口，以及 H² 范数的正定性与线性函数判据。

**与 H1.lean 的分工**（S4.1 已超额完成一部分，本文件不重复定义以免撞名）：

* `H2NormSq`、`H2NormSq_nonneg`、`H1NormSq_le_H2NormSq` 已在
  `CMath/Analysis/Sobolev/H1.lean` 中定义/证明（含内联的二阶差分
  `CMath.Scheme.delta u (finRotate n σ) − CMath.Scheme.delta u σ`）；
* 本文件抽出 `delta2` 具名算子（与上述内联项**定义等价**，桥引理 `H2NormSq_eq`
  是 `rfl`），再证 H1 没有的两条：`H2NormSq_eq_zero`（正定性）与
  `delta2_eq_zero_of_linear`（线性函数判据）。

**设计原则**（延续 H1.lean）：

* **离散循环版**：`δu σ = u σ − u (finRotate n σ)`（`CMath.Scheme.delta`），
  二阶差分 `δ²u σ = δu (rot σ) − δu σ`，`rot = finRotate n` 为循环后继；
* 全部纯 `ℚ`，无根号、无公理。

**线性判据警示**：任务书原始形态"线性函数 ⟹ `δ²u = 0`（全顶点）"**为假**——
`finRotate` 是循环后继，线性函数 `u τ = a + b·↑τ` 在绕回顶点处
（`n = 4, u = id` 时 `δ²u 2 = 4`）不为零。正确形态为不绕回顶点
（`↑σ + 2 < n`）处 `δ²u σ = 0`（`delta2_eq_zero_of_linear`）；
反例记录见 `delta2_eq_zero_of_linear_global_counterexample` 与
`docs/FAILURES.md` 第十一波。
-/

namespace CMath.Sobolev

open scoped BigOperators

/-! ## 1. 二阶差分 δ² -/

/-- 二阶差分（循环版）：`δ²u σ = δu (rot σ) − δu σ`，其中 `rot = finRotate n`
为循环后继、`δ = CMath.Scheme.delta` 为一阶边差分。 -/
def delta2 {n : ℕ} (u : Fin n → ℚ) (σ : Fin n) : ℚ :=
  CMath.Scheme.delta u (finRotate n σ) - CMath.Scheme.delta u σ

/-- `delta2` 的展开形（定义等式，与 `H1.lean` 中 `H2NormSq` 的内联项一致）。 -/
theorem delta2_eq {n : ℕ} (u : Fin n → ℚ) (σ : Fin n) :
    delta2 u σ = CMath.Scheme.delta u (finRotate n σ) - CMath.Scheme.delta u σ :=
  rfl

/-- 代数展开：`δ²u σ = 2·u (rot σ) − u σ − u (rot² σ)`。 -/
theorem delta2_eq_two_mul_sub {n : ℕ} (u : Fin n → ℚ) (σ : Fin n) :
    delta2 u σ
      = 2 * u (finRotate n σ) - u σ - u (finRotate n (finRotate n σ)) := by
  simp only [delta2, CMath.Scheme.delta]
  ring

/-! ## 2. H² 范数平方的 δ² 形接口 -/

/-- **桥引理**：`H2NormSq u = H1NormSq u + ∑σ (δ²u σ)²`（与 `H1.lean` 中
`H2NormSq` 的定义等价，故为 `rfl`）。 -/
theorem H2NormSq_eq {n : ℕ} (u : Fin n → ℚ) :
    H2NormSq u = H1NormSq u + ∑ σ : Fin n, (delta2 u σ)^2 :=
  rfl

/-- 零函数的 H² 范数平方为 0。 -/
theorem H2NormSq_zero {n : ℕ} : H2NormSq (0 : Fin n → ℚ) = 0 := by
  simp [H2NormSq, H1NormSq, CMath.Stability.discrete_H1_sq, CMath.Scheme.delta]

/-- H² 范数平方非负（`δ²` 形重述；原版见 `H1.lean` 的 `H2NormSq_nonneg`）。 -/
theorem H2NormSq_nonneg_delta2 {n : ℕ} (u : Fin n → ℚ) : 0 ≤ H2NormSq u := by
  rw [H2NormSq_eq]
  exact add_nonneg (H1NormSq_nonneg u)
    (Finset.sum_nonneg fun σ _ => sq_nonneg (delta2 u σ))

/-! ## 2b. H² 半范数（一次齐次；审查 2 修正） -/

/-- **H² 半范数平方**（纯二阶差分平方和，不含 H1 项）：
`H2SemiSq u = ∑σ (δ²u σ)²`，即 `H2NormSq u = H1NormSq u + H2SemiSq u` 的
δ² 部分。二次齐次（`u ↦ c·u` 时平方增长）。 -/
def H2SemiSq {n : ℕ} (u : Fin n → ℚ) : ℚ :=
  ∑ σ : Fin n, (delta2 u σ)^2

/-- **H² 离散半范数**（一次齐次，不含 H1 项）：`H2Semi u = ∑σ |δ²u σ|`。
`ℚ` 无开方，取二阶差分绝对值和（ℓ¹）作 `√H2SemiSq` 的有理替身；
对振幅 `u ↦ c·u` 严格一次齐次（`H2Semi_smul`），是逐点插值误差界
（`h_u_H2`，SuperFinal.lean）两端同次、小振幅不破的关键。 -/
def H2Semi {n : ℕ} (u : Fin n → ℚ) : ℚ :=
  ∑ σ : Fin n, |delta2 u σ|

/-- `H2Semi` 非负。 -/
theorem H2Semi_nonneg {n : ℕ} (u : Fin n → ℚ) : 0 ≤ H2Semi u :=
  Finset.sum_nonneg fun σ _ => abs_nonneg (delta2 u σ)

/-- `H2SemiSq` 非负。 -/
theorem H2SemiSq_nonneg {n : ℕ} (u : Fin n → ℚ) : 0 ≤ H2SemiSq u :=
  Finset.sum_nonneg fun σ _ => sq_nonneg (delta2 u σ)

/-- 零函数的 H² 半范数为 0。 -/
theorem H2Semi_zero {n : ℕ} : H2Semi (0 : Fin n → ℚ) = 0 := by
  simp [H2Semi, delta2, CMath.Scheme.delta]

/-- 零函数的 H² 半范数平方为 0。 -/
theorem H2SemiSq_zero {n : ℕ} : H2SemiSq (0 : Fin n → ℚ) = 0 := by
  simp [H2SemiSq, delta2, CMath.Scheme.delta]

/-- **一次齐次性**：`H2Semi (c·u) = |c|·H2Semi u`（审查 2 修正的机器验证：
以 `H2Semi` 为右端的逐点界两端对振幅同次，小振幅不破）。 -/
theorem H2Semi_smul {n : ℕ} (c : ℚ) (u : Fin n → ℚ) :
    H2Semi (fun σ => c * u σ) = |c| * H2Semi u := by
  have hlin : ∀ σ : Fin n, delta2 (fun τ => c * u τ) σ = c * delta2 u σ := by
    intro σ
    simp only [delta2, CMath.Scheme.delta]
    ring
  simp only [H2Semi, hlin, abs_mul, Finset.mul_sum]

/-- 两种形式相容：`H2SemiSq u ≤ (H2Semi u)²`（离散 ℓ² ≤ ℓ¹²）。 -/
theorem H2SemiSq_le_H2Semi_sq {n : ℕ} (u : Fin n → ℚ) :
    H2SemiSq u ≤ (H2Semi u) ^ 2 := by
  have h1 : ∀ σ : Fin n, (delta2 u σ) ^ 2 ≤ |delta2 u σ| * H2Semi u := by
    intro σ
    have hle : |delta2 u σ| ≤ H2Semi u :=
      Finset.single_le_sum (fun i _ => abs_nonneg (delta2 u i)) (Finset.mem_univ σ)
    have hnn : 0 ≤ |delta2 u σ| := abs_nonneg _
    nlinarith [sq_abs (delta2 u σ)]
  have h2 : H2SemiSq u ≤ ∑ σ : Fin n, |delta2 u σ| * H2Semi u :=
    Finset.sum_le_sum fun σ _ => h1 σ
  have h3 : (∑ σ : Fin n, |delta2 u σ| * H2Semi u) = (H2Semi u) ^ 2 := by
    rw [← Finset.sum_mul]
    exact (sq (H2Semi u)).symm
  exact h2.trans h3.le

/-! ## 3. H² 正定性 -/

/-- **H² 范数平方为 0 当且仅当函数为 0**（由 H¹ 正定性 + 二阶差分项非负）。 -/
theorem H2NormSq_eq_zero {n : ℕ} (u : Fin n → ℚ) : H2NormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hs : 0 ≤ ∑ σ : Fin n, (delta2 u σ)^2 :=
      Finset.sum_nonneg fun σ _ => sq_nonneg (delta2 u σ)
    have h1 : H1NormSq u = 0 := by nlinarith [H2NormSq_eq u, H1NormSq_nonneg u]
    exact (H1NormSq_eq_zero u).mp h1
  · intro h
    rw [h]
    exact H2NormSq_zero

/-! ## 4. 线性函数判据（含绕回反例） -/

/-- **线性函数的二阶差分在不绕回的顶点为零**：`u τ = a + b·↑τ` 且
`↑σ + 2 < n`（`σ, rot σ, rot² σ` 均不绕回）时 `δ²u σ = 0`。

注：任务书原始形态要求**全顶点** `δ²u = 0`，但 `finRotate` 是循环后继，
线性函数在绕回顶点处 `δ²u ≠ 0`（见 `delta2_eq_zero_of_linear_global_counterexample`）。 -/
theorem delta2_eq_zero_of_linear {n : ℕ} (a b : ℚ) (σ : Fin n) (h : (σ : ℕ) + 2 < n) :
    delta2 (fun τ : Fin n => a + b * (τ : ℕ)) σ = 0 := by
  have h1 : (σ : ℕ) + 1 < n := by omega
  have e1 : (finRotate n σ : ℕ) = (σ : ℕ) + 1 := by
    rw [finRotate_apply]
    exact Fin.val_add_one_of_lt' h1
  have e2 : (finRotate n (finRotate n σ) : ℕ) = (σ : ℕ) + 2 := by
    rw [finRotate_apply]
    have h2' : (finRotate n σ : ℕ) + 1 < n := by omega
    have hstep := Fin.val_add_one_of_lt' h2'
    rw [hstep, e1]
  simp only [delta2, CMath.Scheme.delta]
  rw [e1, e2]
  push_cast
  ring

/-- 反例函数：`n = 4`、`u τ = ↑τ`（即 `a = 0, b = 1` 的线性函数）。 -/
def uLin4 : Fin 4 → ℚ := fun τ => (τ : ℚ)

/-- 反例的二阶差分值：绕回顶点 `σ = 2` 处 `δ²u 2 = 4 ≠ 0`
（`δu = (−1,−1,−1,3)` ⟹ `δ²u = (0,0,4,−4)`）。 -/
theorem delta2_uLin4_two : delta2 uLin4 2 = 4 := by
  simp only [uLin4, delta2, CMath.Scheme.delta, finRotate_apply]
  norm_num

/-- **任务书原始全局形态为假**：`n = 4`、`u τ = ↑τ` 时并非所有顶点
`δ²u σ = 0`（`σ = 2` 处 `δ²u 2 = 4`）。正确形态见 `delta2_eq_zero_of_linear`
（需 `↑σ + 2 < n`，即不绕回）。 -/
theorem delta2_eq_zero_of_linear_global_counterexample :
    ¬ (∀ σ : Fin 4, delta2 uLin4 σ = 0) := by
  intro h
  have := h 2
  rw [delta2_uLin4_two] at this
  norm_num at this

end CMath.Sobolev

-- 红灯断言：全部机器证明无占位符，axioms 仅标准三项。
#print axioms CMath.Sobolev.H2NormSq_eq
#print axioms CMath.Sobolev.H2NormSq_eq_zero
#print axioms CMath.Sobolev.delta2_eq_zero_of_linear
#print axioms CMath.Sobolev.delta2_eq_zero_of_linear_global_counterexample
#print axioms CMath.Sobolev.H2NormSq_nonneg_delta2
#print axioms CMath.Sobolev.H2Semi_smul
#print axioms CMath.Sobolev.H2SemiSq_le_H2Semi_sq
-- 对照：S4.1 已在 H1.lean 证明的两条（同名，不可在本文件重声明）。
#print axioms CMath.Sobolev.H2NormSq_nonneg
#print axioms CMath.Sobolev.H1NormSq_le_H2NormSq

-- 自检：线性函数 u = id on Fin 4 的二阶差分为 (0, 0, 4, −4)（绕回处非零）。
#eval
  let u : Fin 4 → ℚ := fun τ => (τ : ℚ)
  (CMath.Sobolev.delta2 u 0, CMath.Sobolev.delta2 u 1,
    CMath.Sobolev.delta2 u 2, CMath.Sobolev.delta2 u 3)

-- 自检：u4 = (0,1,1,1) 的 H² 范数平方（H1.lean 注：应为 11 = 5 + 6）。
#eval
  let u : Fin 4 → ℚ := ![0, 1, 1, 1]
  (CMath.Sobolev.H1NormSq u, CMath.Sobolev.H2NormSq u)
