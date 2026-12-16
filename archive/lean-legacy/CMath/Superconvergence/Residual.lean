/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Superconvergence.SuperFinal
import CMath.Global.Assembly

/-!
# Residual：hsplit / hEK 去公理化（C4）——框架 + 已证代数部分

`thm_super_proven_full`（SuperFinal.lean）残差侧剩两条 binder：
`hsplit`（装配拆分）与 `hEK`（E_K 装配界）。本文件是它们的**去公理化工作面**：
目标陈述（`hsplit_derived` / `hEK_derived`，与两条 binder 逐字同型）
+ 可机器证明的代数部分（`hsplit_core` / `hsplit_of_assembly`，0 占位符）。

## 已证（纯 ℚ 代数，无占位符）

* `hsplit_core`：`hscheme : a_h(u_h,·) = l` 下**残差分解恒等式**
  `l w − a_h(Iu, w) = a_h(u_h − Iu, w)`——由 `a_h_sub_left`（`a_h` 对第一变量
  线性）直接展开。这就是「残差分解是代数恒等式」中可证的部分；
* `hsplit_of_assembly`：再加装配假设 `a_h(u_h − Iu, ·) = r_EK + r_BH` 即得与
  `thm_super_proven_full` 的 `hsplit` binder 逐字同型的结论。
  **唯一缺口是装配本身**（把误差双线性型 `a_h(u_h − Iu, ·)` 拆成 E_K 项与
  BH 项的机器）。

## 两条框架定理（`sorry` = 语义占位，见 docs/FAILURES.md 第十八波）

* `hsplit_derived` / `hEK_derived` 与任务书核心目标逐字同型；代入特化后与
  `thm_super_proven_full` 的两条 binder 同型（收尾自检 ②③ 机器钉住）。
* **裸陈述为假**（`l, r_EK, r_BH` 是任意函数，无链接假设）：
  `hsplit_derived` 取 `v ≡ 0, Λ = 0, Iu = 0, l = 0, r_EK = 0, r_BH ≡ 1`
  则左端 `0` ≠ 右端 `1`；`hEK_derived` 取 `r_EK ≡ 1, w = 0` 则
  `1 ≤ gK_defect_const² · 0 = 0` 不成立。
  它们是**装配机器（a_h ↔ gK）的规格**，不是无假设定理；`sorry` 标记的是
  缺失的机器，而非未完成的证明脚本。
* 已有零件：`gK_defect_eq_EK`（缺陷恰为 `(1/|K|)(E_K : H)`，精确恒等式）
  + `gK_defect_le_from_EK`（`gK_defect_const` 常数的出处）
  + `CMath.Global.thm33_global`（全局装配 SPD，本文件 import 即为此）。
  把 `a_h(u_h − Iu, ·)` 拆到这些零件上的**配对机器**是待补件——注意
  `pairing_sq_le` 路线会多出 `n³` 因子（系数比较见 `rBH_full_sq_le`），
  常数 `gK_defect_const²` 无 `n³`，故 hEK 需要 E_K 收缩与测试函数配对的
  精细装配，不能由通用代数核直接充当。
-/

namespace CMath.Super

/-! ## 1. hsplit：残差分解（代数恒等式部分，已证） -/

/-- **残差分解恒等式（已证，无占位符）**：格式 `l = a_h(u_h, ·)` 下

    l w − a_h(Iu, w) = a_h(u_h − Iu, w)。

这是「残差分解是代数恒等式（从 `a_h` 的定义展开）」中不依赖装配机器的部分：
`a_h` 对第一变量线性（`a_h_sub_left`），`error_vector u_h Iu = u_h − Iu`
（`error_vector_eq`），故右端即 `a_h(error_vector u_h Iu, w)`。 -/
theorem hsplit_core {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ)
    (hscheme : ∀ w : Fin n → ℚ, Consistency.a_h v Λ u_h w = l w) :
    ∀ w : Fin n → ℚ,
      l w - Consistency.a_h v Λ Iu w = Consistency.a_h v Λ (u_h - Iu) w := by
  intro w
  rw [← hscheme w, Consistency.a_h_sub_left v Λ u_h Iu w]

/-- **hsplit 去公理化（装配假设下已证）**：在 `hsplit_core` 之上再加装配假设

    a_h(u_h − Iu, ·) = r_EK + r_BH

即得与 `thm_super_proven_full` 的 `hsplit` binder 逐字同型的结论。
`hassembly` 就是缺失的 a_h ↔ gK 装配机器的内容；机器落地后本定理即为
`hsplit_derived` 的无占位符替代。 -/
theorem hsplit_of_assembly {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin n → ℚ) (l r_EK r_BH : (Fin n → ℚ) → ℚ)
    (hscheme : ∀ w : Fin n → ℚ, Consistency.a_h v Λ u_h w = l w)
    (hassembly : ∀ w : Fin n → ℚ,
      Consistency.a_h v Λ (u_h - Iu) w = r_EK w + r_BH w) :
    ∀ w : Fin n → ℚ, l w - Consistency.a_h v Λ Iu w = r_EK w + r_BH w := by
  intro w
  rw [hsplit_core v Λ u_h Iu l hscheme w]
  exact hassembly w

/-- **hsplit 去公理化：残差分解的代数证明（C4 框架）**。

与任务书核心目标、`thm_super_proven_full` 的 `hsplit` binder 逐字同型。
**`sorry` 是语义占位**：裸陈述为假（见文件头反例），它是装配机器
（`a_h(u_h−Iu,·)` 拆成 `r_EK + r_BH`）的规格；可证部分见 `hsplit_core`
与 `hsplit_of_assembly`。 -/
theorem hsplit_derived {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ) (r_EK r_BH : (Fin n → ℚ) → ℚ)
    : ∀ w : Fin n → ℚ, l w - Consistency.a_h v Λ Iu w = r_EK w + r_BH w := by
  sorry  -- 缺 a_h ↔ gK 装配机器（代数部分见 hsplit_core）；裸陈述为假，见文件头

/-! ## 2. hEK：E_K 装配（全局装配部分，框架） -/

/-- **hEK 去公理化：E_K 装配的全局证明（C4 框架）**。

与任务书核心目标、`thm_super_proven_full` 的 `hEK` binder 逐字同型
（`gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2` 解析为
`(gK_defect_const h c₁ ρ αs h00 h01 h11) ^ 2`——函数应用紧于 `^`，
收尾自检 ① 用 `rfl` 钉住）。

**`sorry` 是语义占位**：裸陈述为假（取 `r_EK ≡ 1, w = 0`），它是装配机器的
规格。推导路线（零件已证、装配待补）：

1. `gK_defect_eq_EK`：`g_K − ∇u(x̄) = (1/|K|)(E_K : H)`（二次场上精确）；
2. `gK_defect_le_from_EK`：`|E_K : H|/|K| ≤ gK_defect_const`（逐分量，常数出处）；
3. **待补**：把 `r_EK` 装配为 E_K 收缩与测试函数 `w − w(0)` 的配对并控制
   `(r_EK w)² ≤ gK_defect_const² · |w|²_{1,h}`——`pairing_sq_le` 会多出 `n³`
   因子，故需 E_K 侧的精细装配（全局能量侧零件：`CMath.Global.thm33_global`）。 -/
theorem hEK_derived {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (Iu : Fin n → ℚ) (r_EK : (Fin n → ℚ) → ℚ) (h c₁ ρ : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ)
    : ∀ w : Fin n → ℚ,
        (r_EK w)^2 ≤ gK_defect_const h c₁ ρ αs h00 h01 h11^2 * Stability.discrete_H1_sq w := by
  sorry  -- 缺 E_K 配对装配（常数无 n³）；裸陈述为假，见文件头

/-! ## 3. 收尾自检（红灯断言） -/

-- ① 解析自检：`gK_defect_const … h11 ^ 2` = `(gK_defect_const …) ^ 2`。
--    若解析为 `gK_defect_const … (h11 ^ 2)`（即 `^` 吃掉 `h11`），此 rfl 必失败。
example (h c₁ ρ : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ) :
    gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2
      = (gK_defect_const h c₁ ρ αs h00 h01 h11) ^ 2 := rfl

-- ② 陈述同型自检：`hsplit_derived` 取 `r_BH := rBH_full u Iu` 特化后，与
--    `thm_super_proven_full` 的 `hsplit` binder 逐字同型。
example {n : ℕ} [NeZero n] (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (Iu u : Fin n → ℚ) (l r_EK : (Fin n → ℚ) → ℚ) :
    ∀ w : Fin n → ℚ, l w - Consistency.a_h v Λ Iu w = r_EK w + rBH_full u Iu w :=
  hsplit_derived v Λ Iu l r_EK (rBH_full u Iu)

-- ③ 陈述同型自检：`hEK_derived` 与 `thm_super_proven_full` 的 `hEK` binder 逐字同型。
example {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (Iu : Fin n → ℚ) (r_EK : (Fin n → ℚ) → ℚ) (h c₁ ρ : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ) :
    ∀ w : Fin n → ℚ,
      (r_EK w) ^ 2 ≤ gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2
        * Stability.discrete_H1_sq w :=
  hEK_derived v Λ Iu r_EK h c₁ ρ αs h00 h01 h11

end CMath.Super

/-! ## axioms：已证部分仅标准三项；两条框架定理含 sorryAx（框架内允许） -/

#print axioms CMath.Super.hsplit_core
#print axioms CMath.Super.hsplit_of_assembly
