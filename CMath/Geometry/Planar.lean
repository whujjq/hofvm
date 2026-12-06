/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

/-!
# 平面上的叉积与 90° 旋转

这一层是最基础的平面向量代数，目标是按 Mathlib 的风格提供
`cross₂`（二维叉积）与 `rot90`（逆时针 90° 旋转）以及它们的标准恒等式。

之所以单独成一层，是因为往上层（多边形面积、有限体积的离散散度恒等式）
几乎每一步都要用到这里的换序与配对恒等式。

## 记号

* `Pt := Fin 2 → ℚ`：平面上的点（本文件用 ℚ 以保持精确性；换成任意交换环同样成立）
* `rot90 p = (-p₁, p₀)`
* `cross₂ a b = a₀b₁ - a₁b₀`

## 主结果

* `rot90_rot90`：`rot90 ∘ rot90 = -id`
* `dot_rot90_left` / `dot_rot90_right`：叉积与点积的互换
* `cross₂_skew`：反对称
-/

namespace CMath

/-- 平面上的点 -/
abbrev Pt := Fin 2 → ℚ

@[simp] theorem Pt.ext_iff {p q : Pt} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · intro h; simp [h]
  · intro ⟨h0, h1⟩
    funext i
    fin_cases i <;> simp [h0, h1]

/-- 逆时针 90° 旋转：`rot90 (x, y) = (-y, x)` -/
def rot90 (p : Pt) : Pt := ![-p 1, p 0]

/-- 二维叉积（有向面积的两倍之半） -/
def cross₂ (a b : Pt) : ℚ := a 0 * b 1 - a 1 * b 0

/-- 点积 -/
def dot (a b : Pt) : ℚ := a 0 * b 0 + a 1 * b 1

@[simp] theorem rot90_zero : rot90 (0 : Pt) = 0 := by
  funext i; fin_cases i <;> simp [rot90]

@[simp] theorem rot90_add (a b : Pt) : rot90 (a + b) = rot90 a + rot90 b := by
  funext i; fin_cases i <;> simp [rot90] <;> ring

theorem rot90_smul (c : ℚ) (p : Pt) : rot90 (c • p) = c • rot90 p := by
  funext i; fin_cases i <;> simp [rot90] <;> ring

/-- 旋转两次等于取负 -/
theorem rot90_rot90 (p : Pt) : rot90 (rot90 p) = -p := by
  funext i; fin_cases i <;> simp [rot90]

theorem cross₂_skew (a b : Pt) : cross₂ a b = -cross₂ b a := by
  simp only [cross₂]; ring

@[simp] theorem cross₂_self (a : Pt) : cross₂ a a = 0 := by
  simp only [cross₂]; ring

/-- 叉积与点积的互换（左边） -/
theorem dot_rot90_left (a b : Pt) : dot (rot90 a) b = cross₂ a b := by
  simp only [dot, cross₂, rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- 叉积与点积的互换（右边） -/
theorem dot_rot90_right (a b : Pt) : cross₂ a (rot90 b) = dot a b := by
  simp only [dot, cross₂, rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end CMath
