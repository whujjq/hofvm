/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# 真 reproduction：从物理数据（点值）恢复 DOF（对偶基 / unisolvency）

路线图 `docs/ROADMAP.md` 子目标 1.1（**真难点**）。这与 `PkReconstruction.lean` 的
`reconPk_eq_eval`（平凡恒等式）**本质不同**：那里输入是多项式自身的系数（恒等）；
这里输入是**物理数据**（节点点值），通过**对偶基**（Lagrange / unisolvency）恢复系数，
再合成——这是 FVM/DG 的真 reproduction 难点。

## 结构

* 节点 `nodes : Fin N → X`（物理数据取样点）。
* 基 `ell : Fin N → (X → ℚ)`（P_k 在 N 点上的基，如 Lagrange 基）。
* **对偶性（unisolvency）** `hdual : ell j (nodes i) = if j = i then 1 else 0`——
  基在节点上取值为 Kronecker δ，故"系数 = 节点点值"。这是标准 unisolvency（Lagrange 对偶）。
* 点值数据 `nodal q nodes i = q (nodes i)`。
* 插值 `interp ell d x = ∑ j, d j * ell j x`（从数据合成）。

## 主结果（真 reproduction）

**`reproduction`**：若 `q` 在 `span{ell}` 内（`q = ∑ c_j · ell_j`，即 q ∈ P_k），
则 `interp ell (nodal q nodes) = q`——**从节点点值插值精确恢复 P_k 场**。

证明：对偶性 `ell_j(nodes_i) = δ_ij` ⟹ `q(nodes_i) = c_i`（系数 = 点值），
故 `interp(nodal q) = ∑ q(nodes_j)·ell_j = ∑ c_j·ell_j = q`。

**内容**：这是"从物理数据（点值）经对偶基恢复 DOF 并精确重构 P_k"——真 reproduction，
非恒等式。unisolvency（对偶基存在）是标准假设，不是"结论当假设"。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/Recovery.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

/-! ## 1. 点值数据与插值（从物理数据恢复） -/

variable {X : Type} {N : ℕ}

/-- **节点点值数据**：`nodal q nodes i = q (nodes i)`——物理数据（函数在节点的取值）。 -/
def nodal (q : X → ℚ) (nodes : Fin N → X) : Fin N → ℚ :=
  fun i => q (nodes i)

/-- **插值（从数据合成）**：`interp ell d x = ∑ j, d j · ell j x`。
    `d : Fin N → ℚ` 是点值数据，`ell` 是 P_k 的基（如 Lagrange 基）。 -/
def interp (ell : Fin N → (X → ℚ)) (d : Fin N → ℚ) (x : X) : ℚ :=
  ∑ j : Fin N, d j * ell j x

/-! ## 2. 对偶基（unisolvency） -/

/-- **对偶性（unisolvency）**：基 `ell` 在节点 `nodes` 上取 Kronecker δ：
    `ell j (nodes i) = if j = i then 1 else 0`。即 Lagrange 基的对偶性质——
    "基函数 j 在节点 i 处取值 = δ_ij"，故插值系数 = 节点点值。 -/
def DualBasis (ell : Fin N → (X → ℚ)) (nodes : Fin N → X) : Prop :=
  ∀ i j : Fin N, ell j (nodes i) = if j = i then 1 else 0

/-! ## 3. 真 reproduction（从点值恢复 P_k） -/

/-- **真 reproduction（任意阶）**：若 `q = ∑ j, c j · ell j`（q ∈ P_k = span{ell}），
    对偶基 `ell`（unisolvency）下，`interp ell (nodal q nodes) = q`——
    **从节点点值插值精确恢复 P_k 场**。

    证明：对偶性 ⟹ `q(nodes i) = ∑ c j · ell j (nodes i) = ∑ c j · δ_ij = c i`
    （系数 = 点值）；故 `interp ell (nodal q nodes) = ∑ q(nodes j)·ell j = ∑ c j·ell j = q`。

    **内容**：这是从**物理数据（点值）**经**对偶基**恢复 DOF 并重构，非恒等式。
    unisolvency（`hdual`）是标准 Lagrange 对偶假设，非"结论当假设"。 -/
theorem reproduction {N : ℕ} (nodes : Fin N → X) (ell : Fin N → (X → ℚ))
    (hdual : DualBasis ell nodes) (q : X → ℚ) (c : Fin N → ℚ)
    (hq : ∀ x, q x = ∑ j : Fin N, c j * ell j x) :
    interp ell (nodal q nodes) = q := by
  funext x
  unfold interp nodal
  -- 关键：q(nodes j) = c j（对偶性把系数变点值）
  have hval : ∀ j : Fin N, q (nodes j) = c j := by
    intro j
    rw [hq]
    -- ∑ k, c k * ell k (nodes j) = ∑ k, c k * δ_kj = c j
    have hk : ∀ k : Fin N, c k * ell k (nodes j) = if k = j then c k else 0 := by
      intro k
      rw [hdual]
      by_cases h : k = j
      · rw [h]; simp
      · simp [h]
    calc ∑ k : Fin N, c k * ell k (nodes j)
        = ∑ k : Fin N, (if k = j then c k else 0) := Finset.sum_congr rfl fun k _ => hk k
      _ = c j := by
        rw [Finset.sum_ite_eq']
        simp
  -- 代入：interp ell (nodal q nodes) x = ∑ j, q(nodes j) * ell j x = ∑ j, c j * ell j x = q x
  have : (∑ j : Fin N, q (nodes j) * ell j x) = ∑ j : Fin N, c j * ell j x :=
    Finset.sum_congr rfl fun j _ => by rw [hval]
  rw [this, hq]

/-- **reproduction 的系数-点值对偶推论**：对偶基下，P_k 场的节点点值 = 其系数。 -/
theorem nodal_eq_coeff {N : ℕ} (nodes : Fin N → X) (ell : Fin N → (X → ℚ))
    (hdual : DualBasis ell nodes) (c : Fin N → ℚ) (i : Fin N) :
    (∑ j : Fin N, c j * ell j (nodes i)) = c i := by
  have hk : ∀ k : Fin N, c k * ell k (nodes i) = if k = i then c k else 0 := by
    intro k
    rw [hdual]
    by_cases h : k = i
    · rw [h]; simp
    · simp [h]
  calc (∑ j : Fin N, c j * ell j (nodes i))
      = ∑ j : Fin N, (if j = i then c j else 0) := Finset.sum_congr rfl fun j _ => hk j
    _ = c i := by rw [Finset.sum_ite_eq']; simp

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.reproduction
#print axioms HOFVM.nodal_eq_coeff
