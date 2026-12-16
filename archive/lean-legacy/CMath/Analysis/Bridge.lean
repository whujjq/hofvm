/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Analysis.Sobolev.H2

/-!
# 连续↔离散桥（C2）：采样算子、L² 范数与桥引理

目标 C（一般 H² 函数去公理化）的关键基础设施：把"连续"对象 `u : Pt → ℚ`
与"离散"对象（顶点向量 `Fin n → ℚ`）之间的桥显式化——采样算子 `sample`、
离散 L² 范数（顶点值平方和）、连续 L² 范数（积分形式的顶点求积近似），
以及核心**桥引理**（离散范数 ≤ C · 连续范数）。

**求积约定**（与 `CMath.area` 的 shoelace 约定配套）：

* `continuousL2Norm u v = |K| · (∑σ u(vσ)²) / 3`，
  即"环三角形顶点求积"的 L² 范数平方近似（每个环三角形贡献 `|K|/n · u²` 量级，
  此处取任务书规定的显式形状 `area v * ∑ / 3`）；
* 由此离散与连续之比恰为 `3 / |K|`：`bridgeConst v = 3 / CMath.area v`，
  桥引理在 `CMath.area v ≠ 0` 时实际是**等式**（`bridge_lemma_eq`）。

**陈述修正（有意，与任务书的偏差）**：任务书原始形态
`discreteL2Norm (sample u v) ≤ C * continuousL2Norm u v` 中 `C` 未绑定；
若取显式 `C = bridgeConst v` 而不加假设则**为假**——退化单元 `area v = 0`
（如 `v ≡ const`）时右端恒为 0 而左端 `∑ u(vσ)²` 可正（反例：
`n = 3, v ≡ 0, u ≡ 1`：左 = 3，右 = 0）。正确形态二选一：

* 一般常数版 `bridge_lemma`：任意 `C` 满足 `(3:ℚ) ≤ C * CMath.area v` 即可
  （`area v = 0` 时假设不可满足，自动真空）；
* 显式常数版 `bridge_lemma_eq`：`C = bridgeConst v`，加 `CMath.area v ≠ 0`，
  结论是等式。

两条均**全证**（0 占位符）。全文件纯 `ℚ`、无根号、无公理。

**核心定义**：

* `sample u v = fun σ => u (v σ)`（连续 → 离散）；
* `discreteL2Norm w = ∑σ (w σ)²`（顶点值 L² 范数平方）；
* `continuousL2Norm u v = CMath.area v * (∑σ u(vσ)²) / 3`（积分形式，顶点求积）；
* `bridgeConst v = 3 / CMath.area v`（桥常数 C）。
-/

namespace CMath.Bridge

open scoped BigOperators

/-! ## 核心定义 -/

/-- 采样算子：u ↦ (u(vᵢ))ᵢ（连续 → 离散） -/
def sample {n : ℕ} (u : Pt → ℚ) (v : Fin n → Pt) : Fin n → ℚ :=
  fun σ => u (v σ)

/-- 离散 L² 范数平方（顶点值） -/
def discreteL2Norm {n : ℕ} (u : Fin n → ℚ) : ℚ :=
  ∑ σ : Fin n, (u σ)^2

/-- 连续 L² 范数平方（积分形式，用顶点求积近似） -/
def continuousL2Norm {n : ℕ} (u : Pt → ℚ) (v : Fin n → Pt) : ℚ :=
  CMath.area v * (∑ σ : Fin n, (u (v σ))^2) / 3

/-- 桥常数 C = 3 / |K|：离散与连续 L² 范数之比（`area v = 0` 时约定为 0） -/
def bridgeConst {n : ℕ} (v : Fin n → Pt) : ℚ :=
  3 / CMath.area v

/-! ## 关键引理 -/

/-- 采样算子线性：`sample (a·f + b·g) = a·sample f + b·sample g`（逐点） -/
theorem sample_linear {n : ℕ} (a b : ℚ) (f g : Pt → ℚ) (v : Fin n → Pt) :
    sample (fun x => a * f x + b * g x) v
      = fun σ => a * sample f v σ + b * sample g v σ :=
  rfl

/-- 离散范数非负 -/
theorem discreteL2Norm_nonneg {n : ℕ} (u : Fin n → ℚ) :
    0 ≤ discreteL2Norm u :=
  Finset.sum_nonneg fun σ _ => sq_nonneg (u σ)

/-- 采样后的离散范数 = 顶点值平方和（展开形，桥引理的计算内核） -/
theorem discreteL2Norm_sample {n : ℕ} (u : Pt → ℚ) (v : Fin n → Pt) :
    discreteL2Norm (sample u v) = ∑ σ : Fin n, (u (v σ))^2 :=
  rfl

/-- **桥引理（一般常数）**：离散范数 ≤ C · 连续范数，只要 `3 ≤ C · |K|`。

退化单元 `CMath.area v = 0` 时假设不可满足（真空真）；`n = 3` 三角形、
`C = 3 / |K|` 时取等（见 `bridge_lemma_eq`）。 -/
theorem bridge_lemma {n : ℕ} (u : Pt → ℚ) (v : Fin n → Pt) (C : ℚ)
    (hC : (3 : ℚ) ≤ C * CMath.area v) :
    discreteL2Norm (sample u v) ≤ C * continuousL2Norm u v := by
  have hS : 0 ≤ ∑ σ : Fin n, (u (v σ))^2 :=
    Finset.sum_nonneg fun σ _ => sq_nonneg (u (v σ))
  have h3 : (0:ℚ) < 3 := by norm_num
  have hstep : (3:ℚ) * (∑ σ : Fin n, (u (v σ))^2)
      ≤ C * CMath.area v * (∑ σ : Fin n, (u (v σ))^2) :=
    mul_le_mul_of_nonneg_right hC hS
  have hkey : C * (CMath.area v * (∑ σ : Fin n, (u (v σ))^2) / 3)
      = (C * CMath.area v * (∑ σ : Fin n, (u (v σ))^2)) / 3 := by ring
  show (∑ σ : Fin n, (u (v σ))^2)
      ≤ C * (CMath.area v * (∑ σ : Fin n, (u (v σ))^2) / 3)
  rw [hkey, le_div_iff₀ h3]
  linarith [hstep]

/-- **桥引理（显式常数 C = 3/|K|）**：`area v ≠ 0` 时离散 = C · 连续（取等）。

这是求积恒等式 `|K| · ∑ / 3 · (3/|K|) = ∑` 的直接展开。 -/
theorem bridge_lemma_eq {n : ℕ} (u : Pt → ℚ) (v : Fin n → Pt)
    (h : CMath.area v ≠ 0) :
    discreteL2Norm (sample u v) = bridgeConst v * continuousL2Norm u v := by
  simp only [discreteL2Norm, continuousL2Norm, bridgeConst, sample]
  field_simp [h]

/-- 桥引理的显式常数推论（不等式形态） -/
theorem bridge_lemma_concrete {n : ℕ} (u : Pt → ℚ) (v : Fin n → Pt)
    (h : CMath.area v ≠ 0) :
    discreteL2Norm (sample u v) ≤ bridgeConst v * continuousL2Norm u v :=
  (bridge_lemma_eq u v h).le

/-! ## 红灯断言：axioms 仅标准三项 -/

#print axioms CMath.Bridge.sample_linear
#print axioms CMath.Bridge.discreteL2Norm_nonneg
#print axioms CMath.Bridge.bridge_lemma
#print axioms CMath.Bridge.bridge_lemma_eq

end CMath.Bridge
