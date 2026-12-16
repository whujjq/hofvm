/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Mesh.ShapeRegular

/-!
# 强矫顽性：形状正则性 (A1) 的无根号形式 + 两个下界

本文件形式化论文假设 (A1) 的**无根号**版本，并证明 Lemma 3.4 需要消费的两个
主定理级下界（`ringArea_ge` 与 `area_ge`）。

## 无根号约定

ℚ 上没有 `sqrt`，因此不定义边长 `|σ|` 与重心到边距离 `d_{K,σ}`。论文的 (A1)

```
n_K ≤ N*,  |σ| ≥ ρ h_K,  d_{K,σ} = 2 S_{K,σ} / |σ| ≥ ρ h_K
```

用下列等价（平方后）的 ℚ 命题替代（`h_K` 换成显式有理参考尺度参数 `h`）：

* `edge_lb v h ρ`：`|σ|² ≥ ρ² h²`
* `inradius_lb v h ρ`：`d_{K,σ}² = 4 S_{K,σ}² / |σ|² ≥ ρ² h²`，
  即 `ρ² h² · |σ|² ≤ 4 S_{K,σ}²`
* `shapeRegular v h ρ`：两者之合取。

## 主结果

* `ringArea_ge`：`shapeRegular` 下 `S_{K,σ} ≥ ½ ρ² h²`。
* `area_ge`：`3 ≤ n` 时 `|K| ≥ (3/2) ρ² h²`。
-/

namespace CMath.Coercivity

/-- 边长下界（无根号）：`|σ|² ≥ ρ² h²`。论文 (A1) 的 `|σ| ≥ ρ h_K`。 -/
def edge_lb {n : ℕ} (v : Fin n → Pt) (h ρ : ℚ) : Prop :=
  ∀ σ, ρ^2 * h^2 ≤ CMath.Mesh.lensq v σ

/-- 内切圆半径下界（无根号）：`4 S_{K,σ}² ≥ ρ² h² · |σ|²`。

  即 `d_{K,σ}² = 4 S_{K,σ}² / |σ|² ≥ ρ² h²`。 -/
def inradius_lb {n : ℕ} (v : Fin n → Pt) (h ρ : ℚ) : Prop :=
  ∀ σ, ρ^2 * h^2 * CMath.Mesh.lensq v σ ≤ 4 * (CMath.ringArea v σ)^2

/-- 形状正则性（无根号）：论文 (A1)。 -/
def shapeRegular {n : ℕ} (v : Fin n → Pt) (h ρ : ℚ) : Prop :=
  edge_lb v h ρ ∧ inradius_lb v h ρ

/-- 第一个下界：`S_{K,σ} ≥ ½ ρ² h²`。

  由 `inradius_lb` 得 `4 S² ≥ ρ² h² · |σ|²`，`edge_lb` 得 `|σ|² ≥ ρ² h²`，
  相乘（两者皆非负）得 `4 S² ≥ (ρ² h²)² = (2·(½ ρ² h²))²`；
  两边开方（`sq_le_sq₀` + `S ≥ 0`）得 `S ≥ ½ ρ² h²`。 -/
theorem ringArea_ge {n : ℕ} (v : Fin n → Pt) (h ρ : ℚ) (_hρ : 0 ≤ ρ)
    (hS : ∀ σ, 0 ≤ CMath.ringArea v σ) (hsr : shapeRegular v h ρ) :
    ∀ σ, (1/2 : ℚ) * ρ^2 * h^2 ≤ CMath.ringArea v σ := by
  intro σ
  have hSσ : 0 ≤ CMath.ringArea v σ := hS σ
  have hin : ρ^2 * h^2 * CMath.Mesh.lensq v σ ≤ 4 * (CMath.ringArea v σ)^2 := hsr.2 σ
  have hedge : ρ^2 * h^2 ≤ CMath.Mesh.lensq v σ := hsr.1 σ
  have hA : 0 ≤ ρ^2 * h^2 := by
    nlinarith [sq_nonneg ρ, sq_nonneg h]
  have hsq : (ρ^2 * h^2)^2 ≤ 4 * (CMath.ringArea v σ)^2 := by
    have h1 : (ρ^2 * h^2) * (ρ^2 * h^2) ≤ (ρ^2 * h^2) * CMath.Mesh.lensq v σ :=
      mul_le_mul_of_nonneg_left hedge hA
    calc
      (ρ^2 * h^2)^2 = (ρ^2 * h^2) * (ρ^2 * h^2) := by ring
      _ ≤ (ρ^2 * h^2) * CMath.Mesh.lensq v σ := h1
      _ ≤ 4 * (CMath.ringArea v σ)^2 := hin
  have hS2 : 0 ≤ 2 * CMath.ringArea v σ := by
    nlinarith [hSσ]
  have hle : ρ^2 * h^2 ≤ 2 * CMath.ringArea v σ := by
    apply (sq_le_sq₀ hA hS2).mp
    rw [show (2 * CMath.ringArea v σ)^2 = 4 * (CMath.ringArea v σ)^2 by ring]
    exact hsq
  nlinarith [hle]

/-- 第二个下界：`|K| ≥ (3/2) ρ² h²`。

  `area = ∑_σ S_{K,σ}`（`sum_ringArea_eq_area`）逐项用 `ringArea_ge` 下界，
  每项 `≥ ½ ρ² h²`，故 `|K| ≥ n · ½ ρ² h² ≥ 3 · ½ ρ² h² = (3/2) ρ² h²`。 -/
theorem area_ge {n : ℕ} (v : Fin n → Pt) (h ρ : ℚ) (hn : 3 ≤ n) (hρ : 0 ≤ ρ)
    (hS : ∀ σ, 0 ≤ CMath.ringArea v σ) (hsr : shapeRegular v h ρ) :
    (3/2 : ℚ) * ρ^2 * h^2 ≤ CMath.area v := by
  have hc : ∀ σ, (1/2 : ℚ) * ρ^2 * h^2 ≤ CMath.ringArea v σ :=
    ringArea_ge v h ρ hρ hS hsr
  have hc_nonneg : 0 ≤ (1/2 : ℚ) * ρ^2 * h^2 := by
    nlinarith [sq_nonneg ρ, sq_nonneg h]
  have hsum_bound : (n : ℚ) * ((1/2 : ℚ) * ρ^2 * h^2) ≤ CMath.area v := by
    calc
      (n : ℚ) * ((1/2 : ℚ) * ρ^2 * h^2) = (∑ σ : Fin n, ((1/2 : ℚ) * ρ^2 * h^2)) := by
        simp [mul_comm]
      _ ≤ (∑ σ : Fin n, CMath.ringArea v σ) := by
        exact Finset.sum_le_sum (fun σ _ => hc σ)
      _ = CMath.area v := by
        exact sum_ringArea_eq_area v
  have hnq : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  calc
    (3/2 : ℚ) * ρ^2 * h^2 = (3 : ℚ) * ((1/2 : ℚ) * ρ^2 * h^2) := by ring
    _ ≤ (n : ℚ) * ((1/2 : ℚ) * ρ^2 * h^2) := by
      nlinarith [hc_nonneg, hnq]
    _ ≤ CMath.area v := hsum_bound

-- 自检：单位正方形 (0,0),(1,0),(1,1),(0,1)，h=1、ρ=1/2。
--   |σ|² = 1 ≥ ρ² h² = 1/4 ✓
--   4 S² = 4 · (1/4)² = 1/4 ≥ ρ² h² |σ|² = 1/4 · 1 = 1/4 ✓（取等号）
example : shapeRegular (![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]) 1 (1/2 : ℚ) := by
  unfold shapeRegular edge_lb inradius_lb
  native_decide

-- ringArea_ge 下界 = ½ ρ² h² = 1/8；实际 ringArea = 1/4
#eval (1/2 : ℚ) * (1/2)^2 * 1^2
#eval CMath.ringArea ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] 0
-- area_ge 下界 = (3/2) ρ² h² = 3/8；实际 area = 1
#eval (3/2 : ℚ) * (1/2)^2 * 1^2
#eval CMath.area ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]

end CMath.Coercivity

#print axioms CMath.Coercivity.ringArea_ge
#print axioms CMath.Coercivity.area_ge
