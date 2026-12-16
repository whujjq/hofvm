/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.PolygonCell

/-!
# 形状正则性：M 矩阵 + trace M = 1 + 对称

本文件为有限体积格式的稳定性层（论文 Lemma 3.4）建立 **M 矩阵** 的地基。

## 无根号约定

沿用 `PolygonCell.lean` 的约定：ℚ 没有 `sqrt`，因此不定义边长 `|σ|`。一切用
边向量 `e_σ = edgeVector v σ` 与 `|σ|² = dot e_σ e_σ` 表达。

论文 Lemma 3.4 的矩阵 `M = (1/|K|) ∑_σ S_σ t_σ t_σᵀ` 的无根号形式为

```
M = (1/|K|) ∑_σ (S_σ / |σ|²) (e_σ ⊗ e_σ)
```

其中 `S_σ = ringArea v σ`。分量形式

```
M i j = (1 / area v) * ∑ σ, (ringArea v σ / lensq v σ) * (edgeVector v σ i * edgeVector v σ j)
```

## 主结果

* `trace_M_eq_one`：`trace (M v) = 1`（论文 Lemma 3.4 的 "tr M = 1"）。
  需要 `area v ≠ 0`（否则 `M = 0`，trace 为 0）与 `∀ σ, lensq v σ ≠ 0`（边长非退化）。
  后者是"形状正则"的实质假设。
* `M_symm`：`M v = (M v)ᵀ`。
-/

namespace CMath.Mesh

open Matrix

/-- 边长平方 `|σ|² = e_σ · e_σ`（无根号约定） -/
def lensq {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : ℚ :=
  dot (edgeVector v σ) (edgeVector v σ)

/-- 外积张量 `e_σ ⊗ e_σ`，分量 `(e_σ ⊗ e_σ) i j = e_i e_j` -/
def outer {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => edgeVector v σ i * edgeVector v σ j

/-- Lemma 3.4 的 M 矩阵：`M = (1/|K|) ∑_σ (S_σ/|σ|²) (e_σ ⊗ e_σ)` -/
def M {n : ℕ} (v : Fin n → Pt) : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => (∑ σ : Fin n, (ringArea v σ / lensq v σ) * (outer v σ i j)) / area v

/-- `lensq` 展开：`|σ|² = e₀² + e₁²` -/
@[simp] lemma lensq_eq {n : ℕ} (v : Fin n → Pt) (σ : Fin n) :
    lensq v σ = edgeVector v σ 0 * edgeVector v σ 0 + edgeVector v σ 1 * edgeVector v σ 1 := by
  simp [lensq, dot]

/-- 除法的消去：`(S_σ / |σ|²) * |σ|² = S_σ`（需 `|σ|² ≠ 0`） -/
lemma lensq_mul {n : ℕ} (v : Fin n → Pt) (σ : Fin n) (h : lensq v σ ≠ 0) :
    (ringArea v σ / lensq v σ) * lensq v σ = ringArea v σ := by
  exact div_mul_cancel₀ (ringArea v σ) h

/-- `trace (M v) = 1`：论文 Lemma 3.4 的 "tr M = 1"。

  需要 `area v ≠ 0`（非退化面积）与 `∀ σ, lensq v σ ≠ 0`（每条边非退化）。 -/
theorem trace_M_eq_one {n : ℕ} (v : Fin n → Pt)
    (harea : area v ≠ 0) (hlensq : ∀ σ, lensq v σ ≠ 0) :
    Matrix.trace (M v) = 1 := by
  rw [Matrix.trace_fin_two]
  simp only [M, outer]
  rw [← add_div, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun σ _ => by
    rw [← mul_add, ← lensq_eq, lensq_mul v σ (hlensq σ)])]
  rw [sum_ringArea_eq_area, div_self harea]

/-- `M` 对称：`M v = (M v)ᵀ`（分量 `e_i e_j = e_j e_i`） -/
theorem M_symm {n : ℕ} (v : Fin n → Pt) : M v = (M v)ᵀ := by
  ext i j
  simp only [M, outer, Matrix.transpose]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro σ _
  ring

-- 自检：单位正方形
#eval Matrix.trace (M ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]])
#eval M ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] 0 0
#eval M ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] 1 1

/-- 二次型的重排：`zᵀ M z = (1/|K|) ∑_σ (S_σ/|σ|²) (z·e_σ)²` -/
lemma quad_form_of_M {n : ℕ} (v : Fin n → Pt) (z : Pt) :
    (∑ i : Fin 2, ∑ j : Fin 2, z i * M v i j * z j)
    = (∑ σ : Fin n, (ringArea v σ / lensq v σ) * dot z (edgeVector v σ) * dot z (edgeVector v σ)) / area v := by
  calc
    (∑ i : Fin 2, ∑ j : Fin 2, z i * M v i j * z j)
        = ∑ i : Fin 2, ∑ j : Fin 2, (z i * (∑ σ : Fin n, (ringArea v σ / lensq v σ) * (edgeVector v σ i * edgeVector v σ j)) * z j) / area v := by
            simp only [M, outer]
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro j _
            ring_nf
    _ = (∑ i : Fin 2, ∑ j : Fin 2, z i * (∑ σ : Fin n, (ringArea v σ / lensq v σ) * (edgeVector v σ i * edgeVector v σ j)) * z j) / area v := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = (∑ σ : Fin n, (ringArea v σ / lensq v σ) * dot z (edgeVector v σ) * dot z (edgeVector v σ)) / area v := by
            congr 1
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro σ _
            simp only [Fin.sum_univ_two, dot, edgeVector]
            ring

/-- `M` 半正定：对任意 `z`，`0 ≤ zᵀ M z`。

  需要：面积为正、每个环三角形面积非负、每条边长平方为正（即 CCW 非退化）。 -/
theorem M_psd {n : ℕ} (v : Fin n → Pt) (z : Pt)
    (harea : 0 < area v) (hS : ∀ σ, 0 ≤ ringArea v σ) (hlensq : ∀ σ, 0 < lensq v σ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, z i * M v i j * z j := by
  rw [quad_form_of_M]
  refine div_nonneg ?_ (le_of_lt harea)
  refine Finset.sum_nonneg ?_
  intro σ _
  have hSL : 0 ≤ ringArea v σ / lensq v σ := div_nonneg (hS σ) (le_of_lt (hlensq σ))
  have hsq : 0 ≤ dot z (edgeVector v σ) * dot z (edgeVector v σ) :=
    by simpa only [pow_two] using sq_nonneg (dot z (edgeVector v σ))
  rw [mul_assoc]
  exact mul_nonneg hSL hsq

end CMath.Mesh
