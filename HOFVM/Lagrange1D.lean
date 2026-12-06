/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import HOFVM.Recovery

/-!
# 任意阶 Lagrange 对偶基（一维，乘积公式）—— 真·任意高阶 reproduction 内核

路线图子目标 1.1 的**任意 k** 版本。与 P_1/P_2 具体形状函数不同，这里用**乘积公式**
构造一维任意 k 的 Lagrange 对偶基，对偶性 `L_i(x_j) = δ_ij` 由乘积结构直接证明（对任意 k），
故 reproduction 对**任意阶**成立。张量化到 2D（Q_k 张量积）即得任意阶二维重构。

## 一维 Lagrange 对偶基（任意 k）

节点 `nodes k m = (m:ℚ)`（`m ∈ Fin (k+1)`，k+1 个互异点）。
乘积公式基 `L_i(x) = ∏_{m≠i} (x − x_m)/(x_i − x_m)`。

**对偶性** `L_i(x_j) = δ_ij`（任意 k）：
* `i = j`：`∏_{m≠i} (x_i−x_m)/(x_i−x_m) = ∏_{m≠i} 1 = 1`（分母非零，m≠i）。
* `i ≠ j`：`m = j` 项（∈ erase i）分子 `x_j − x_j = 0`，故积 = 0。

这是**真·任意阶**：k 是变量，非具体次数。由 `Recovery.lean` 的 `reproduction` 立得任意阶 reproduction。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/Lagrange1D.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

/-! ## 1. 一维节点与乘积公式 Lagrange 基（任意 k） -/

/-- 一维节点：`nodes k m = (m:ℚ)`，`m ∈ Fin (k+1)`，k+1 个互异点。 -/
def nodes1d (k : ℕ) (m : Fin (k + 1)) : ℚ := (m.val : ℚ)

/-- 一维 Lagrange 对偶基（乘积公式）：`L_i(x) = ∏_{m≠i} (x − x_m)/(x_i − x_m)`。 -/
def lagrange1d (k : ℕ) (i : Fin (k + 1)) (x : ℚ) : ℚ :=
  ∏ m ∈ (Finset.univ : Finset (Fin (k + 1))).erase i,
    (x - nodes1d k m) / (nodes1d k i - nodes1d k m)

/-! ## 2. 节点互异性 -/

/-- 节点互异：`m ≠ i → nodes1d k m ≠ nodes1d k i`。 -/
theorem nodes1d_ne {k : ℕ} {m i : Fin (k + 1)} (h : m ≠ i) :
    nodes1d k m ≠ nodes1d k i := by
  simp only [nodes1d]
  exact_mod_cast Fin.val_injective.ne h

/-! ## 3. 对偶性（unisolvency，任意 k） -/

/-- **一维 Lagrange 对偶性（任意 k）**：`L_i(x_j) = δ_ij`。

    `i = j`：每项 `(x_i−x_m)/(x_i−x_m) = 1`（m≠i 分母非零），积 = 1。
    `i ≠ j`：`m = j ∈ erase i` 项分子 `x_j − x_j = 0`，积 = 0。 -/
theorem lagrange1d_dual (k : ℕ) (i j : Fin (k + 1)) :
    lagrange1d k i (nodes1d k j) = if i = j then 1 else 0 := by
  unfold lagrange1d
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    -- ∏_{m≠i} (x_i−x_m)/(x_i−x_m) = ∏_{m≠i} 1 = 1
    apply Finset.prod_eq_one
    intro m hm
    have hne : nodes1d k i - nodes1d k m ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      exact nodes1d_ne (Finset.mem_erase.mp hm).1 he.symm
    exact div_self hne
  · rw [if_neg h]
    -- m = j 项在 erase i 内（j≠i），分子 x_j − x_j = 0
    have hj : j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i :=
      Finset.mem_erase.mpr ⟨fun he => h he.symm, Finset.mem_univ j⟩
    apply Finset.prod_eq_zero hj
    rw [sub_self, zero_div]

/-! ## 4. 任意阶 reproduction（真·任意高阶） -/

/-- **一维 Lagrange 对偶性（`DualBasis` 形式，任意 k）**：包装成 `Recovery.DualBasis`。 -/
theorem lagrange1d_dualBasis (k : ℕ) : DualBasis (lagrange1d k) (nodes1d k) := by
  intro i j
  exact lagrange1d_dual k j i

/-- **真·任意阶一维 reproduction**：任意 k，多项式场 `q = ∑_{j≤k} c_j·L_j` 由 k+1 节点点值
    精确恢复。由 `Recovery.reproduction` + `lagrange1d_dualBasis` 直接得出，**k 为变量**。 -/
theorem reproduction1d {k : ℕ} (q : ℚ → ℚ) (c : Fin (k + 1) → ℚ)
    (hq : ∀ x, q x = ∑ j : Fin (k + 1), c j * lagrange1d k j x) :
    interp (lagrange1d k) (nodal q (nodes1d k)) = q :=
  reproduction (nodes1d k) (lagrange1d k) (lagrange1d_dualBasis k) q c hq

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.lagrange1d_dual
#print axioms HOFVM.reproduction1d
