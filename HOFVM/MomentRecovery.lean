/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# 内部矩 reproduction：从矩数据（任意线性矩泛函）恢复 P_k

初始目标第二半：**内部矩作为达成高阶的手段**。本文件把 reproduction 的数据从点值推广到
**任意线性矩泛函** `mu`——Taylor 矩（形心导数 `D^α`）、点值、积分矩都是特例——
证明"**从内部矩数据恢复 P_k**"，即高阶由内部矩促成。这是 fix 2（数据拉回内部矩）。

## 内部矩数据 vs 点值

* 点值（`Recovery.nodal`）：`q ↦ (q(node_i))`——特例之一。
* **内部矩（本文件）**：`q ↦ (mu_i q)`，`mu_i` 是线性矩泛函（导数/积分/点值）。
* Taylor 矩：`mu_α = D^α(形心)`——k-jet（值+各阶导），正是 k=2 `CellMom=(u,∇u,∇²u)` 的任意阶推广。

## 主结果（任意阶）

**`reproductionLF`**：若 `q = ∑ c_j·ell_j`（q ∈ P_k），矩泛函 `mu` **线性**，对偶基 `ell`
（`mu_i(ell_j)=δ_ij`，unisolvency），则 `interpLF ell (MomentData mu q) = q`——
**从内部矩数据精确恢复 P_k**。k 为变量（任意阶）。

证明：线性 + 对偶 ⟹ `mu_i q = ∑ c_j mu_i(ell_j) = ∑ c_j δ_ij = c_i`（矩 = 系数），
故 `interpLF ell (矩数据) = ∑ c_j ell_j = q`。

## 与点值 reproduction 的区别

`Recovery.reproduction` 数据是点值；本文件数据是**内部矩**（任意线性泛函），故"内部矩 → 高阶"
机制成立。Taylor 矩实例化（`mu=D^α`）见下一步（需对偶基 `ell_β=(x−c)^β/β!`，导数对偶）。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/MomentRecovery.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

variable {X : Type} {N : ℕ}

/-! ## 1. 内部矩数据与矩泛函对偶基 -/

/-- **内部矩数据**：`MomentData mu q i = mu_i q`，`mu_i` 是线性矩泛函
    （Taylor 矩 `D^α`、点值、积分矩等）。 -/
def MomentData (mu : Fin N → ((X → ℚ) → ℚ)) (q : X → ℚ) : Fin N → ℚ :=
  fun i => mu i q

/-- **矩泛函对偶基（unisolvency）**：`mu_i (ell_j) = δ_ij`——基在矩泛函下取 Kronecker δ。 -/
def DualBasisLF (ell : Fin N → (X → ℚ)) (mu : Fin N → ((X → ℚ) → ℚ)) : Prop :=
  ∀ i j : Fin N, mu i (ell j) = if j = i then 1 else 0

/-- 插值（从矩数据合成）：`interpLF ell d x = ∑ j, d j · ell j x`。 -/
def interpLF (ell : Fin N → (X → ℚ)) (d : Fin N → ℚ) (x : X) : ℚ :=
  ∑ j : Fin N, d j * ell j x

/-! ## 2. 内部矩 reproduction（任意阶） -/

/-- **真·内部矩 reproduction（任意阶）**：若 `q = ∑ c_j·ell_j`（q ∈ P_k），矩泛函 `mu` 线性
    （`hlin`），对偶基 `ell`（`hdual`，unisolvency），则 `interpLF ell (MomentData mu q) = q`——
    **从内部矩数据精确恢复 P_k**。k 为变量（任意阶）。

    证明：线性 + 对偶 ⟹ `mu_i q = ∑ c_j mu_i(ell_j) = ∑ c_j δ_ij = c_i`（矩 = 系数），
    故 `interpLF ell (矩数据) = ∑ c_j ell_j = q`。这是"内部矩促成高阶"的机器验证。 -/
theorem reproductionLF (ell : Fin N → (X → ℚ)) (mu : Fin N → ((X → ℚ) → ℚ))
    (hdual : DualBasisLF ell mu)
    (hlin : ∀ (i : Fin N) (c : Fin N → ℚ),
      mu i (fun x => ∑ j : Fin N, c j * ell j x) = ∑ j : Fin N, c j * mu i (ell j))
    (q : X → ℚ) (c : Fin N → ℚ)
    (hq : ∀ x, q x = ∑ j : Fin N, c j * ell j x) :
    interpLF ell (MomentData mu q) = q := by
  have hqfun : q = fun x => ∑ j : Fin N, c j * ell j x := funext hq
  -- 矩 = 系数：mu_i q = c i
  have hval : ∀ j : Fin N, mu j q = c j := by
    intro j
    rw [hqfun]
    rw [hlin j c]
    have hk : ∀ k : Fin N, c k * mu j (ell k) = if k = j then c k else 0 := by
      intro k
      rw [hdual]
      by_cases h : k = j
      · rw [h]; simp
      · simp [h]
    calc (∑ k : Fin N, c k * mu j (ell k))
        = ∑ k : Fin N, (if k = j then c k else 0) := Finset.sum_congr rfl fun k _ => hk k
      _ = c j := by rw [Finset.sum_ite_eq']; simp
  -- interpLF ell (MomentData mu q) = ∑ j, (mu j q)·ell j = ∑ j, c j·ell j = q
  funext x
  unfold interpLF MomentData
  have : (∑ j : Fin N, mu j q * ell j x) = ∑ j : Fin N, c j * ell j x :=
    Finset.sum_congr rfl fun j _ => by rw [hval]
  rw [this, hq]

/-- **矩 = 系数（对偶推论）**：线性 + 对偶下，P_k 场的内部矩 = 其系数。 -/
theorem moment_eq_coeff (ell : Fin N → (X → ℚ)) (mu : Fin N → ((X → ℚ) → ℚ))
    (hdual : DualBasisLF ell mu)
    (hlin : ∀ (i : Fin N) (c : Fin N → ℚ),
      mu i (fun x => ∑ j : Fin N, c j * ell j x) = ∑ j : Fin N, c j * mu i (ell j))
    (c : Fin N → ℚ) (i : Fin N) :
    mu i (fun x => ∑ j : Fin N, c j * ell j x) = c i := by
  rw [hlin]
  have hk : ∀ k : Fin N, c k * mu i (ell k) = if k = i then c k else 0 := by
    intro k
    rw [hdual]
    by_cases h : k = i
    · rw [h]; simp
    · simp [h]
  calc (∑ k : Fin N, c k * mu i (ell k))
      = ∑ k : Fin N, (if k = i then c k else 0) := Finset.sum_congr rfl fun k _ => hk k
    _ = c i := by rw [Finset.sum_ite_eq']; simp

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.reproductionLF
#print axioms HOFVM.moment_eq_coeff
