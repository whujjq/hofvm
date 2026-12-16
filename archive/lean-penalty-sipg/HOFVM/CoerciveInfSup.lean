/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.EnergyInfSup

/-!
# 强制 ⇒ inf–sup（Lax–Milgram 路线的桥）

对应 `paper/main.tex` §3 与 `docs/stability-diagnostic.md` 的数值判定：P2 小罚
（`η₀ ∈ {1,4}`）情形下，消元算子 `a_h` 在能量范数下是**均匀强制**的
（`α_h` 远离 0），而大罚反而破坏强制。本文件给出从**强制性**到 `EnergyInfSup` 里
**离散 inf–sup 条件 (A5)** 的标准小代数桥，使小罚情形可以走更简单的
Lax–Milgram 路线，而不用一般的 inf–sup 论证。

三条内容（0 `sorry` / `admit` / `axiom`）：

1. `Coercive a_h α`：`0 < α ∧ ∀ v, α·‖v‖² ≤ a_h v v`（真范数 `‖·‖`，ℝ 值）。
2. `infSup_of_coercive`：强制 ⇒ `InfSup a_h α`（检验函数取 `w = v`）。
3. `energy_error_of_coercive`：强制版的定理 8（把 `infSup_of_coercive` 供应的
   `InfSup` 喂给 `energy_error_of_infsup`，`β = α`）。

## Lax–Milgram 备注（未在本文件陈述）

Mathlib 的 `IsCoercive.continuousLinearEquivOfBilin`（Lax–Milgram）可给离散解的
存在唯一性，但它的输入是**连续**双线性算子 `E →L[𝕜] E →L[𝕜] 𝕜`（要求
`NormedSpace 𝕜 E`、双线性、有界/连续），而本文件的 `a_h : V → V → ℝ` 是任意二元
映射，`V` 仅有 `NormedAddCommGroup`（无 `NormedSpace ℝ V`、无连续性、无双线性假设）。
不引入额外假设无法干净接线，故此处仅作备注，不在本文件陈述。

红灯断言：`lake env lean HOFVM/CoerciveInfSup.lean` 退出 0，且 `#print axioms` 仅列
`propext` / `Classical.choice` / `Quot.sound`。
-/

namespace HOFVM

/-! ## 1. 强制性谓词（能量范数口径） -/

/-- **强制性**：存在 `α > 0`，使 `α·‖v‖² ≤ a_h v v` 对一切 `v` 成立。
    `‖·‖` 是 `NormedAddCommGroup V` 的真范数；`a_h` 不必对称、不必双线性。 -/
def Coercive {V : Type*} [NormedAddCommGroup V] (a_h : V → V → ℝ) (α : ℝ) : Prop :=
  (0 < α) ∧ ∀ v : V, α * ‖v‖ ^ 2 ≤ a_h v v

/-! ## 2. 强制 ⇒ 离散 inf–sup -/

/-- **强制 ⇒ inf–sup**：若 `a_h` 关于 `α` 强制，则 `InfSup a_h α` 成立。

    证明：对非零 `v` 取检验函数 `w = v`（非零）。由强制
    `α·‖v‖² ≤ a_h v v`，又 `a_h v v ≤ |a_h v v|`（`le_abs_self`），
    而 `α·‖v‖·‖w‖ = α·‖v‖·‖v‖ = α·‖v‖²`，故交叉相乘形式成立。 -/
theorem infSup_of_coercive {V : Type*} [NormedAddCommGroup V]
    (a_h : V → V → ℝ) (α : ℝ)
    (hco : Coercive a_h α) :
    InfSup a_h α := by
  intro v hv
  refine ⟨v, hv, ?_⟩
  have hbound : α * ‖v‖ ^ 2 ≤ |a_h v v| :=
    le_trans (hco.2 v) (le_abs_self (a_h v v))
  have heq : α * ‖v‖ * ‖v‖ = α * ‖v‖ ^ 2 := by
    rw [pow_two, mul_assoc]
  rwa [heq]

/-! ## 3. 强制版定理 8（能量估计） -/

/-- **强制版定理 8（broken 能量估计）**：

    强制 `Coercive a_h α` + (A4) 逼近 + (A6) 对偶范数一致性 + 误差方程 ⇒
    `‖u - p_h‖ ≤ (C_app + C_cons / α) · h^k · |u|`。

    即 `energy_error_of_infsup` 以 `β = α` 的一次调用：`InfSup` 由
    `infSup_of_coercive` 供应。 -/
theorem energy_error_of_coercive {V : Type*} [NormedAddCommGroup V]
    (a_h : V → V → ℝ) (I_h : V → V) (R_h : V → V → ℝ)
    (semi : V → ℝ) (u p_h : V) (C_app C_cons α h : ℝ) (k : ℕ)
    (hco : Coercive a_h α)
    (hCcons : 0 ≤ C_cons) (hh : 0 ≤ h) (hsemi : 0 ≤ semi u)
    (happrox : Approximates I_h semi u C_app h k)
    (hcons : DualConsistent R_h semi u C_cons h k)
    (herr : ErrorEquation a_h I_h R_h u p_h) :
    ‖u - p_h‖ ≤ (C_app + C_cons / α) * h ^ k * semi u := by
  exact energy_error_of_infsup a_h I_h R_h semi u p_h C_app C_cons α h k
    hco.1 hCcons hh hsemi happrox (infSup_of_coercive a_h α hco) hcons herr

end HOFVM

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.infSup_of_coercive
#print axioms HOFVM.energy_error_of_coercive
