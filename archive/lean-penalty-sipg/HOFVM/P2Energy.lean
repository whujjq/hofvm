/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.EnergyInfSup
import HOFVM.CoerciveInfSup

/-!
# P2（k=2）能量收敛定理：代数骨架（条件于 A5，0 sorry）

对应 `docs/p2-energy-theorem.md`。把 `HOFVM.EnergyInfSup` / `HOFVM.CoerciveInfSup`
的**抽象 Strang 模板**实例化到 P2 的阶数 `k = 2`，给出两条具体定理：

1. `p2_energy_error_of_infsup`：inf–sup 路线（`InfSup a_h β`，(A5)），
   结论 `‖u - p_h‖ ≤ (C_app + C_cons / β) · h² · semi u`。
2. `p2_energy_error_of_coercive`：强制路线（`Coercive a_h α`，η₀ ∈ {1,4}），
   结论 `‖u - p_h‖ ≤ (C_app + C_cons / α) · h² · semi u`。

两者都是对现有模板的**一次调用**（`energy_error_of_infsup` /
`energy_error_of_coercive` 以 `k = 2`），不引入任何新证明、不 `sorry` / `admit`
/ `axiom`。`semi u` 即真解半范 `|u|_{W^{3,∞}(Ω)}`（对应抽象 binder `semi`）。

## 符号约定（见 `docs/p2-energy-theorem.md` §3）

物理误差方程是 `a_h(I_h u - p_h, w) = +R_h^raw(u; w)`，其中
`R_h^raw(u;w) = Σ_K w̄_K r_K`、`r_K = Σ_σ F̂_{K,σ}(I_h u) - ∫_K f`（**正号**，
残差 = 离散通量和 − 精确源）。抽象模板 `ErrorEquation` 写作
`a_h(e, w) = -R_h u w`，故本文件的 binder `R_h` 是**负残差泛函**
`R_h = -R_h^raw`（与 `HOFVM.EnergyEndToEnd.R_h` 的具体定义一致）。因为
`DualConsistent` 只用 `|R_h u w|`，两种口径等价。

红灯断言：`lake env lean HOFVM/P2Energy.lean` 退出 0，且 `#print axioms` 仅列
`propext` / `Classical.choice` / `Quot.sound`。
-/

namespace HOFVM

/-! ## 1. P2 inf–sup 路线（条件于 A5） -/

/-- **P2 能量收敛（条件于 A5，k=2，inf–sup 路线）**：

    (A) 逼近 `Approximates I_h semi u C_app h 2` + (A5) 离散 inf–sup
    `InfSup a_h β` + (B) 对偶范数一致性 `DualConsistent R_h semi u C_cons h 2`
    + 误差方程 `ErrorEquation a_h I_h R_h u p_h` ⇒

    `‖u - p_h‖ ≤ (C_app + C_cons / β) * h ^ 2 * semi u`。

    证明就是 `energy_error_of_infsup` 以 `k = 2` 的一次调用（无新论证）。
    `semi u` = `|u|_{W^{3,∞}(Ω)}`；`R_h` 是负残差泛函（见文件头）。 -/
theorem p2_energy_error_of_infsup {V : Type*} [NormedAddCommGroup V]
    (a_h : V → V → ℝ) (I_h : V → V) (R_h : V → V → ℝ)
    (semi : V → ℝ) (u p_h : V) (C_app C_cons β h : ℝ)
    (hβ : 0 < β) (hCcons : 0 ≤ C_cons) (hh : 0 ≤ h) (hsemi : 0 ≤ semi u)
    (happrox : Approximates I_h semi u C_app h 2)
    (hinf : InfSup a_h β)
    (hcons : DualConsistent R_h semi u C_cons h 2)
    (herr : ErrorEquation a_h I_h R_h u p_h) :
    ‖u - p_h‖ ≤ (C_app + C_cons / β) * h ^ 2 * semi u := by
  exact energy_error_of_infsup a_h I_h R_h semi u p_h C_app C_cons β h 2
    hβ hCcons hh hsemi happrox hinf hcons herr

/-! ## 2. P2 强制路线（η₀ ∈ {1,4}，无需 inf–sup） -/

/-- **P2 能量收敛（强制路线，η₀ ∈ {1,4}，无需 inf–sup）**：

    `Coercive a_h α`（A5′，数值验证）+ (A) 逼近 + (B) 对偶范数一致性
    + 误差方程 ⇒

    `‖u - p_h‖ ≤ (C_app + C_cons / α) * h ^ 2 * semi u`。

    证明就是 `energy_error_of_coercive` 以 `k = 2` 的一次调用；其内部的
    `InfSup` 由 `infSup_of_coercive`（强制 ⇒ inf–sup）供应。 -/
theorem p2_energy_error_of_coercive {V : Type*} [NormedAddCommGroup V]
    (a_h : V → V → ℝ) (I_h : V → V) (R_h : V → V → ℝ)
    (semi : V → ℝ) (u p_h : V) (C_app C_cons α h : ℝ)
    (hco : Coercive a_h α)
    (hCcons : 0 ≤ C_cons) (hh : 0 ≤ h) (hsemi : 0 ≤ semi u)
    (happrox : Approximates I_h semi u C_app h 2)
    (hcons : DualConsistent R_h semi u C_cons h 2)
    (herr : ErrorEquation a_h I_h R_h u p_h) :
    ‖u - p_h‖ ≤ (C_app + C_cons / α) * h ^ 2 * semi u := by
  exact energy_error_of_coercive a_h I_h R_h semi u p_h C_app C_cons α h 2
    hco hCcons hh hsemi happrox hcons herr

end HOFVM

-- 红灯断言：应仅列标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.p2_energy_error_of_infsup
#print axioms HOFVM.p2_energy_error_of_coercive
