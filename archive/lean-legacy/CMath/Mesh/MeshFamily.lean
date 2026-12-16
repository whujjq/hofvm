/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Mesh.Coercivity
import CMath.Approximation.Interpolation

/-!
# 网格族 + 形状正则（S6.1：Bramble-Hilbert 一般版的地基）

把**单个单元**的形状正则性（`CMath.Coercivity.shapeRegular`，论文假设 (A1) 的无根号版）
提升到**三角形网格族**层面，为 Bramble-Hilbert 一般版（对网格求和）做准备。

## 定义

* `Mesh`：三角形网格。`n` 个单元，`cells K : Fin 3 → Pt` 是第 `K` 个三角形的 3 个顶点。
* `meshDiam m`：网格直径（平方形式），`max_K diamSq (cells K)`；空网格取 0。
* `meshShapeRegular m ρ`：每个单元相对于网格尺度 `meshDiam m` 满足 `shapeRegular`。

## 无根号约定（沿用本仓核心约定）

ℚ 没有 `sqrt`，因此 `meshDiam` 用 `CMath.Approximation.diamSq`（直径**平方**的最大值）
而不是 `max_K diam(K)`。`CMath.Coercivity.shapeRegular v h ρ` 中的尺度参数 `h` 只通过
`ρ² h²` 出现，故直接把 `meshDiam m`（平方尺度）作为 `h` 传入是合法的 ℚ 形式化；
下游定理消费的下界中 `h²` 即 `(meshDiam m)²`。

## 主结果

* `diamSq_le_meshDiam`：每个单元的 `diamSq` 不超过 `meshDiam`。
* `meshDiam_pos`：网格非空且单元非退化时 `0 < meshDiam m`。
* `meshShapeRegular_of_all`：每个单元形状正则 ⇒ 网格族形状正则。
* `area_ge_mesh`：形状正则网格族上每个单元面积下界 `|K| ≥ (3/2) ρ² (meshDiam m)²`。
* `ringArea_ge_mesh`：每个环三角形面积下界 `S_{K,σ} ≥ ½ ρ² (meshDiam m)²`。
-/

namespace CMath.Mesh

open CMath.Approximation (diamSq)

-- `Mesh` 在 `CMath.Mesh` 命名空间内，`CMath.Mesh.Mesh` 的重复命名是任务约定，静音该 lint。
set_option linter.dupNamespace false

/-- 三角形网格：`n` 个单元，`cells K : Fin 3 → Pt` 是第 `K` 个三角形的 3 个顶点。 -/
structure Mesh where
  /-- 单元数 -/
  n : ℕ
  /-- 单元顶点：第 `K` 个三角形的 3 个顶点 -/
  cells : Fin n → Fin 3 → Pt

/-- `diamSq` 非负（三个范数平方的最大值）。 -/
lemma diamSq_nonneg (v : Fin 3 → Pt) : 0 ≤ diamSq v := by
  have h0 : 0 ≤ CMath.Approximation.normSq (v 0 - v 1) :=
    CMath.Approximation.normSq_nonneg _
  show 0 ≤ max (max _ _) _
  exact le_trans h0 (le_trans (le_max_left _ _) (le_max_left _ _))

/-- 网格直径（平方形式，无根号约定）：

    `meshDiam m = max_K diamSq (m.cells K)`。

  空网格（`m.n = 0`）按约定取 0。 -/
def meshDiam (m : Mesh) : ℚ :=
  if h : 0 < m.n then
    (Finset.univ : Finset (Fin m.n)).sup'
      ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun K => diamSq (m.cells K))
  else 0

/-- 每个单元的 `diamSq` 不超过网格直径（平方形式）：`diamSq (cells K) ≤ meshDiam m`。 -/
lemma diamSq_le_meshDiam (m : Mesh) (K : Fin m.n) :
    diamSq (m.cells K) ≤ meshDiam m := by
  unfold meshDiam
  split_ifs with h
  · exact Finset.le_sup' (fun L : Fin m.n => diamSq (m.cells L)) (Finset.mem_univ K)
  · exact absurd (Fin.pos K) h

/-- 网格直径非负：`0 ≤ meshDiam m`（空网格取等号）。 -/
lemma meshDiam_nonneg (m : Mesh) : 0 ≤ meshDiam m := by
  by_cases h : 0 < m.n
  · exact le_trans (diamSq_nonneg (m.cells ⟨0, h⟩)) (diamSq_le_meshDiam m ⟨0, h⟩)
  · unfold meshDiam
    rw [dite_eq_right h]

/-- `meshDiam_pos`：网格非空（`0 < m.n`）且每个单元非退化（`0 < diamSq`）时
  `0 < meshDiam m`。

  非退化假设不可省：退化三角形（三点重合）的 `diamSq = 0`。 -/
lemma meshDiam_pos (m : Mesh) (hne : 0 < m.n)
    (hcell : ∀ K : Fin m.n, 0 < diamSq (m.cells K)) : 0 < meshDiam m := by
  have hK : 0 < diamSq (m.cells ⟨0, hne⟩) := hcell ⟨0, hne⟩
  exact lt_of_lt_of_le hK (diamSq_le_meshDiam m ⟨0, hne⟩)

/-- 形状正则的网格族（论文 (A1) 的网格版）：每个单元 `K` 相对于网格尺度
  `meshDiam m` 满足 `CMath.Coercivity.shapeRegular`。 -/
def meshShapeRegular (m : Mesh) (ρ : ℚ) : Prop :=
  ∀ K : Fin m.n, CMath.Coercivity.shapeRegular (m.cells K) (meshDiam m) ρ

/-- `meshShapeRegular_of_all`：若每个单元形状正则（相对于网格尺度），
  则网格族形状正则。 -/
lemma meshShapeRegular_of_all (m : Mesh) (ρ : ℚ)
    (hall : ∀ K : Fin m.n, CMath.Coercivity.shapeRegular (m.cells K) (meshDiam m) ρ) :
    meshShapeRegular m ρ := hall

/-- 逆向（消去式）：网格族形状正则 ⇒ 每个单元形状正则。 -/
lemma meshShapeRegular_cell {m : Mesh} {ρ : ℚ} (hsr : meshShapeRegular m ρ) (K : Fin m.n) :
    CMath.Coercivity.shapeRegular (m.cells K) (meshDiam m) ρ := hsr K

/-- `area_ge_mesh`：形状正则网格族上每个单元的面积下界

    `|K| ≥ (3/2) ρ² (meshDiam m)²`（`CMath.Coercivity.area_ge` 的网格版）。

  三角形 `n = 3` 满足 `area_ge` 的 `3 ≤ n` 前提。 -/
theorem area_ge_mesh (m : Mesh) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hS : ∀ K : Fin m.n, ∀ σ : Fin 3, 0 ≤ CMath.ringArea (m.cells K) σ)
    (hsr : meshShapeRegular m ρ) :
    ∀ K : Fin m.n, (3/2 : ℚ) * ρ^2 * (meshDiam m)^2 ≤ CMath.area (m.cells K) := by
  intro K
  exact CMath.Coercivity.area_ge (m.cells K) (meshDiam m) ρ le_rfl hρ (hS K) (hsr K)

/-- `ringArea_ge_mesh`：形状正则网格族上每个环三角形面积下界

    `S_{K,σ} ≥ ½ ρ² (meshDiam m)²`（`CMath.Coercivity.ringArea_ge` 的网格版）。 -/
theorem ringArea_ge_mesh (m : Mesh) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hS : ∀ K : Fin m.n, ∀ σ : Fin 3, 0 ≤ CMath.ringArea (m.cells K) σ)
    (hsr : meshShapeRegular m ρ) :
    ∀ K : Fin m.n, ∀ σ : Fin 3,
      (1/2 : ℚ) * ρ^2 * (meshDiam m)^2 ≤ CMath.ringArea (m.cells K) σ := by
  intro K σ
  exact CMath.Coercivity.ringArea_ge (m.cells K) (meshDiam m) ρ hρ (hS K) (hsr K) σ

-- 自检：两三角形拼成单位正方形 (0,0),(1,0),(0,1) / (1,0),(1,1),(0,1)。
--   两单元 diamSq 均为 2（最长边 √2 的平方），故 meshDiam = 2。
#eval meshDiam ⟨2, ![![![(0 : ℚ), 0], ![1, 0], ![0, 1]],
                    ![![1, 0], ![1, 1], ![0, 1]]]⟩

end CMath.Mesh

#print axioms CMath.Mesh.meshDiam_pos
#print axioms CMath.Mesh.meshShapeRegular_of_all
#print axioms CMath.Mesh.area_ge_mesh
#print axioms CMath.Mesh.ringArea_ge_mesh
