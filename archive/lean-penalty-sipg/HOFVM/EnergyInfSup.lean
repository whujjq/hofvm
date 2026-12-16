/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Theorem 8：broken 能量范数误差估计（inf–sup 路线，Strang 模板）

对应 `paper/main.tex` §3 的 Theorem 8。用**离散 inf–sup 条件**（(A5)）替换经典
SIPG 强制性作为稳定性腿，配合 (A4) 逼近与 (A6) 对偶范数一致性，经 Strang 分解

    `u - p_h = (u - I_h u) + (I_h u - p_h)`

推出能量范数误差界 `‖u - p_h‖_{1,h} ≤ C · h^k · |u|`。

本文件**不**引入任何 SIPG 强制性机制；`a_h` 一般非对称。三项解析假设
(A4)/(A5)/(A6) 与误差方程均为显式 binder，无 `sorry` / `axiom` / `admit`。

红灯断言：`lake env lean HOFVM/EnergyInfSup.lean` 退出 0，且
`#print axioms` 仅列 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace HOFVM

/-! ## 1. 三项命名假设（显式 binder） -/

/-- **(A4) 逼近**：重构误差被 `C_app · h^k · |u|` 控制，`semi u` 即真解半范 `|u|`。 -/
def Approximates {V : Type*} [NormedAddCommGroup V] (I_h : V → V) (semi : V → ℝ) (u : V)
    (C_app h : ℝ) (k : ℕ) : Prop :=
  ‖u - I_h u‖ ≤ C_app * h ^ k * semi u

/-- **(A5) 离散 inf–sup**：对每个非零 `v` 存在非零检验函数 `w`，满足
    `β · ‖v‖ · ‖w‖ ≤ |a_h v w|`（即 `inf_v sup_w |a_h(v,w)|/(‖v‖‖w‖) ≥ β` 的交叉相乘形式）。
    不要求 `a_h` 对称或正规。 -/
def InfSup {V : Type*} [NormedAddCommGroup V] (a_h : V → V → ℝ) (β : ℝ) : Prop :=
  ∀ v : V, v ≠ 0 → ∃ w : V, w ≠ 0 ∧ β * ‖v‖ * ‖w‖ ≤ |a_h v w|

/-- **(A6) 对偶范数一致性**：残差与任意检验函数的配对被 `C_cons · h^k · |u| · ‖w‖` 控制。 -/
def DualConsistent {V : Type*} [NormedAddCommGroup V] (R_h : V → V → ℝ) (semi : V → ℝ)
    (u : V) (C_cons h : ℝ) (k : ℕ) : Prop :=
  ∀ w : V, |R_h u w| ≤ C_cons * h ^ k * semi u * ‖w‖

/-- **误差方程**（离散解满足的 Galerkin 条件在残差语言下的等价形式）：
    `a_h (I_h u - p_h) w = -R_h u w`。 -/
def ErrorEquation {V : Type*} [NormedAddCommGroup V] (a_h : V → V → ℝ) (I_h : V → V)
    (R_h : V → V → ℝ) (u p_h : V) : Prop :=
  ∀ w : V, a_h (I_h u - p_h) w = -R_h u w

/-! ## 2. 离散误差部分（Strang 分解第二块 `I_h u - p_h`） -/

/-- **离散误差界**：inf–sup + 对偶一致性 ⇒ `‖I_h u - p_h‖ ≤ (C_cons / β) · h^k · |u|`。

    这是 Strang 分解的第二块：由 (A5) 取 witness `w`，误差方程把 `a_h(e_h, w)` 换成
    `-R_h u w`，(A6) 控制 `|R_h u w| ≤ C_cons · h^k · |u| · ‖w‖`，消去 `‖w‖`、再除以 `β`。 -/
theorem discrete_error_of_infsup {V : Type*} [NormedAddCommGroup V]
    (a_h : V → V → ℝ) (I_h : V → V) (R_h : V → V → ℝ)
    (semi : V → ℝ) (u p_h : V) (C_cons β h : ℝ) (k : ℕ)
    (hβ : 0 < β) (hCcons : 0 ≤ C_cons) (hh : 0 ≤ h) (hsemi : 0 ≤ semi u)
    (hinf : InfSup a_h β) (hcons : DualConsistent R_h semi u C_cons h k)
    (herr : ErrorEquation a_h I_h R_h u p_h) :
    ‖I_h u - p_h‖ ≤ (C_cons / β) * h ^ k * semi u := by
  by_cases hz : I_h u - p_h = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hCcons (le_of_lt hβ)) (pow_nonneg hh k)) hsemi
  · obtain ⟨w, hwnz, hw⟩ := hinf (I_h u - p_h) hz
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hwnz
    have habs : |a_h (I_h u - p_h) w| = |R_h u w| := by
      rw [herr w, abs_neg]
    have hchain : β * ‖I_h u - p_h‖ * ‖w‖ ≤ C_cons * h ^ k * semi u * ‖w‖ := by
      calc
        β * ‖I_h u - p_h‖ * ‖w‖ ≤ |a_h (I_h u - p_h) w| := hw
        _ = |R_h u w| := habs
        _ ≤ C_cons * h ^ k * semi u * ‖w‖ := hcons w
    have hβe : β * ‖I_h u - p_h‖ ≤ C_cons * h ^ k * semi u :=
      (mul_le_mul_iff_left₀ hwnorm).mp hchain
    have hdiv : ‖I_h u - p_h‖ ≤ (C_cons * h ^ k * semi u) / β := by
      exact (le_div_iff₀ hβ).mpr (by simpa [mul_comm] using hβe)
    calc
      ‖I_h u - p_h‖ ≤ (C_cons * h ^ k * semi u) / β := hdiv
      _ = (C_cons / β) * h ^ k * semi u := by
        field_simp [ne_of_gt hβ]

/-! ## 3. 主定理：broken 能量估计（Strang 模板） -/

/-- **定理 8（broken 能量估计）**：

    (A4) 逼近 + (A5) 离散 inf–sup + (A6) 对偶范数一致性 ⇒
    `‖u - p_h‖ ≤ (C_app + C_cons / β) · h^k · |u|`。

    证明即 Strang 分解：`u - p_h = (u - I_h u) + (I_h u - p_h)`，第一块由 (A4) 控制，
    第二块由 `discrete_error_of_infsup` 控制，三角不等式收口。 -/
theorem energy_error_of_infsup {V : Type*} [NormedAddCommGroup V]
    (a_h : V → V → ℝ) (I_h : V → V) (R_h : V → V → ℝ)
    (semi : V → ℝ) (u p_h : V) (C_app C_cons β h : ℝ) (k : ℕ)
    (hβ : 0 < β) (hCcons : 0 ≤ C_cons) (hh : 0 ≤ h) (hsemi : 0 ≤ semi u)
    (happrox : Approximates I_h semi u C_app h k)
    (hinf : InfSup a_h β)
    (hcons : DualConsistent R_h semi u C_cons h k)
    (herr : ErrorEquation a_h I_h R_h u p_h) :
    ‖u - p_h‖ ≤ (C_app + C_cons / β) * h ^ k * semi u := by
  have hdecomp : u - p_h = (u - I_h u) + (I_h u - p_h) := by abel
  have heh : ‖I_h u - p_h‖ ≤ (C_cons / β) * h ^ k * semi u :=
    discrete_error_of_infsup a_h I_h R_h semi u p_h C_cons β h k hβ hCcons hh hsemi hinf hcons herr
  calc
    ‖u - p_h‖ = ‖(u - I_h u) + (I_h u - p_h)‖ := by rw [hdecomp]
    _ ≤ ‖u - I_h u‖ + ‖I_h u - p_h‖ := norm_add_le _ _
    _ ≤ C_app * h ^ k * semi u + (C_cons / β) * h ^ k * semi u := add_le_add happrox heh
    _ = (C_app + C_cons / β) * h ^ k * semi u := by ring

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.discrete_error_of_infsup
#print axioms HOFVM.energy_error_of_infsup
