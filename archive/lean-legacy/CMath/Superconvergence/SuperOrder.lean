/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Superconvergence.GKDefect
import CMath.Superconvergence.SimplifiedSuper
import CMath.Superconvergence.PairwiseCancel
import CMath.Consistency.ErrorEstimate

/-!
# 超收敛阶：HP(α) 网格上总残差 O(h^{1+α})（去 hpair）

`CMath.Super.thm_super`（`PairwiseCancel.lean`）的曲率部分依赖**公理化假设 `hpair`**：
`r_curv` 的界 `C_pair · hpow`（`hpow` 是 `h^α` 的 ℚ 代理）连常数带指数整个是假设来的。

本文件把一致性残差按论文路线拆成两块，只对**无法 ℚ 代数化的余项**留 binder：

    l(w) - a_h(I_h u, w) = r_EK w + r_BH w

* **E_K 部分** `r_EK`：双线性型一致性的几何不对称项。其常数
  `gK_defect_const = (2c₁/(3ρ²))·h^{1+α}·(|h₀₀|+2|h₀₁|+|h₁₁|)` 由
  `gK_defect_eq_EK`（二次场缺陷恰为 `(1/|K|)(E_K:H)`，无 `O(h²)` 余项）
  + `HP_alpha`（`|E_K| ≤ c₁ h^{3+α}`）+ `Coercivity.area_ge`（`|K| ≥ (3/2)ρ²h²`）
  **逐单元证出**（`SimplifiedSuper.gK_defect_le_from_EK`）——
  `c₁ h^{3+α}/|K| ≤ c₁ h^{3+α}/((3/2)ρ²h²) = (2c₁/(3ρ²))·h^{1+α}`，不是公理。
* **Bramble-Hilbert 部分** `r_BH`：其余余项（含载荷一致性），公理化为
  `|r_BH w| ≤ C_BH h² |w|_{1,h}`——界是 **O(h²)**，比 thm45 一致性所需的 O(h) 强。

两块经 `add_sq_le` 合成，总残差常数 `resid_super_const = gK_defect_const + C_BH·h²`；
在 `α ≤ 1`、`0 < h ≤ 1` 时 `h² ≤ h^{1+α}`（`pow_le_pow_of_le_one`），故

    总残差 ≤ (resid_order_const · h^{1+α}) · |w|_{1,h}，
    O(h^{min(1+α,2)}) = O(h^{1+α})   （`hresid_super_order_le` / `hresid_super`）

`thm_super_proven` = `hresid_super` + `thm45`，结论直接显示超收敛阶 `h^{1+α}`，
**不需要 `hpair`/`hpow`/`C_pair`**。

## 诚实边界（与 thm45 的 `hresid` 同性质）

单元级缺陷界 → 全局残差界 `r_EK` 的装配步无法在 ℚ 纯代数内证明（仓库里没有
`a_h` ↔ `gK` 的全局装配机器），仍作 binder `hEK`——但其常数已是**证出的**
`gK_defect_const`（HP(α) 几何量的显式函数），不再是自由公理量；
`r_BH` 的 O(h²) 余项同理作 binder `hBH`。二者均不是 `axiom`
（见文末 `#print axioms`：三项标准公理之外无泄漏）。

## 假设对比（任务 3）：thm_super vs thm_super_proven

| | `thm_super`（PairwiseCancel） | `thm_super_proven`（本文件） |
|---|---|---|
| 几何部分假设 | `hpair`：曲率对和 `≤ C_pair·hpow`（常数+指数全公理化） | `hEK`：`r_EK² ≤ gK_defect_const²·|w|²`（常数已由 gK_defect_eq_EK+HP_alpha+area_ge 证出） |
| 其余余项 | 并入 `hresid_base`（O(h) 量级，常数 `C_base` 公理化） | `hBH`：`r_BH² ≤ (C_BH·h²)²·|w|²`（O(h²)，比 O(h) 强） |
| `h^α` 代理 | 需要 `hpow : ℚ`（公理化，与 `h` 无代数关联） | 不需要：指数 `1+αs` 直接是 `h` 的幂 |
| 残差侧 binder | 3 条（`hsplit`/`hresid_base`/`hpair`） | 3 条（`hsplit`/`hEK`/`hBH`），但常数自由度 3→1 |
| 自由常数 | `C_base`、`C_pair`、`hpow` | 仅 `C_BH`（`gK_defect_const` 由 HP(α) 几何量算出） |
| 非负假设 | 3 条（`hC_base`/`hC_pair`/`hhpow`） | 2 条（`hc₁`/`hCBH`，`hc₁` 即 HP(α) 的网格常数非负） |
| 结论 | `|e_h|² ≤ ((C_base + C_pair·hpow)/(cα))²` | `|e_h|² ≤ ((C_ord·h^{1+α})/(cα))²`（**阶显式可见**） |
| 几何/Λ 假设 | 同 `thm45` | 同 `thm45`（逐字相同） |

即：**几何侧假设完全相同；残差侧的"常数与阶"从公理化变成 HP(α) 的产物**，
且结论从"某个常数"强化为显式的 `O(h^{1+α})`。

关键约定（照旧）：无根号；`Fin n` 后继用 `finRotate n`；全部 ℚ。
-/

namespace CMath.Super

set_option maxHeartbeats 400000

/-! ## 1. 总残差常数：E_K 部分 + Bramble-Hilbert O(h²) 部分 -/

/-- **总残差常数（精确）**：`resid_super_const = gK_defect_const + C_BH·h²`。

* `gK_defect_const`（E_K 部分）：`gK_defect_le_from_EK` 证出的缺陷常数
  `(2c₁/(3ρ²))·h^{1+α}·(|h₀₀|+2|h₀₁|+|h₁₁|)`；
* `C_BH·h²`（Bramble-Hilbert 部分）：其余 O(h²) 余项的公理化常数。 -/
def resid_super_const (h c₁ ρ : ℚ) (αs : ℕ) (h00 h01 h11 C_BH : ℚ) : ℚ :=
  gK_defect_const h c₁ ρ αs h00 h01 h11 + C_BH * h^2

/-- **O(h^{1+α}) 阶常数（与 `h` 无关）**：
`resid_order_const = 2c₁/(3ρ²)·(|h₀₀|+2|h₀₁|+|h₁₁|) + C_BH`。

`α ≤ 1`、`0 < h ≤ 1` 时 `resid_super_const ≤ resid_order_const · h^{1+α}`
（`hresid_super_order_le`），即总残差 = `O(h^{1+α})`。 -/
def resid_order_const (c₁ ρ : ℚ) (h00 h01 h11 C_BH : ℚ) : ℚ :=
  2 * c₁ / (3 * ρ^2) * (|h00| + 2 * |h01| + |h11|) + C_BH

/-! ## 2. 常数非负 -/

/-- HP(α) 缺陷常数非负（`c₁ ≥ 0`、`0 < ρ`、`0 ≤ h`）。 -/
theorem gK_defect_const_nonneg (h c₁ ρ : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ)
    (hc₁ : 0 ≤ c₁) (hρ : 0 < ρ) (hh : 0 ≤ h) :
    0 ≤ gK_defect_const h c₁ ρ αs h00 h01 h11 := by
  unfold gK_defect_const
  have h3ρ2 : 0 < 3 * ρ^2 := mul_pos (by norm_num) (sq_pos_of_pos hρ)
  exact mul_nonneg
    (mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hc₁) (le_of_lt h3ρ2))
      (pow_nonneg hh (1 + αs)))
    (add_nonneg
      (add_nonneg (abs_nonneg h00) (mul_nonneg (by norm_num) (abs_nonneg h01)))
      (abs_nonneg h11))

/-- 阶常数非负（`c₁ ≥ 0`、`0 < ρ`、`C_BH ≥ 0`）。 -/
theorem resid_order_const_nonneg (c₁ ρ : ℚ) (h00 h01 h11 C_BH : ℚ)
    (hc₁ : 0 ≤ c₁) (hρ : 0 < ρ) (hCBH : 0 ≤ C_BH) :
    0 ≤ resid_order_const c₁ ρ h00 h01 h11 C_BH := by
  unfold resid_order_const
  have h3ρ2 : 0 < 3 * ρ^2 := mul_pos (by norm_num) (sq_pos_of_pos hρ)
  exact add_nonneg
    (mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hc₁) (le_of_lt h3ρ2))
      (add_nonneg
        (add_nonneg (abs_nonneg h00) (mul_nonneg (by norm_num) (abs_nonneg h01)))
        (abs_nonneg h11)))
    hCBH

/-- 总残差常数非负。 -/
theorem resid_super_const_nonneg (h c₁ ρ : ℚ) (αs : ℕ) (h00 h01 h11 C_BH : ℚ)
    (hc₁ : 0 ≤ c₁) (hρ : 0 < ρ) (hh : 0 ≤ h) (hCBH : 0 ≤ C_BH) :
    0 ≤ resid_super_const h c₁ ρ αs h00 h01 h11 C_BH := by
  unfold resid_super_const
  exact add_nonneg
    (gK_defect_const_nonneg h c₁ ρ αs h00 h01 h11 hc₁ hρ hh)
    (mul_nonneg hCBH (sq_nonneg h))

/-! ## 3. 阶引理：α ≤ 1、0 ≤ h ≤ 1 ⟹ 总残差常数 ≤ 阶常数 · h^{1+α} -/

/-- **阶引理（总残差 = O(h^{1+α})）**：

`αs ≤ 1`、`0 ≤ h ≤ 1` 时 `h² ≤ h^{1+αs}`（`pow_le_pow_of_le_one`），故

    resid_super_const = gK_defect_const + C_BH·h²
      ≤ (2c₁/(3ρ²)·(|h₀₀|+2|h₀₁|+|h₁₁|) + C_BH)·h^{1+αs}
      = resid_order_const · h^{1+αs}

即 HP(α) 网格上总一致性残差的阶是 `O(h^{min(1+α,2)}) = O(h^{1+α})`（α ≤ 1）。 -/
theorem hresid_super_order_le (h c₁ ρ : ℚ) (αs : ℕ) (h00 h01 h11 C_BH : ℚ)
    (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hαs : αs ≤ 1) (hCBH : 0 ≤ C_BH) :
    resid_super_const h c₁ ρ αs h00 h01 h11 C_BH
      ≤ resid_order_const c₁ ρ h00 h01 h11 C_BH * h^(1 + αs) := by
  -- 阶比较：1 + αs ≤ 2 且 0 ≤ h ≤ 1 ⟹ h² ≤ h^{1+αs}
  have hp2 : h^2 ≤ h^(1 + αs) :=
    pow_le_pow_of_le_one hh hh1 (show (1 + αs : ℕ) ≤ 2 by omega)
  have h2 : C_BH * h^2 ≤ C_BH * h^(1 + αs) := mul_le_mul_of_nonneg_left hp2 hCBH
  -- 分配律（纯 ring 形式，除法原子整体作为 A）
  have hdist : ∀ (A X C p : ℚ), (A * X + C) * p = A * p * X + C * p := by
    intros; ring
  -- 两边同形化
  have hL : resid_super_const h c₁ ρ αs h00 h01 h11 C_BH
      = 2 * c₁ / (3 * ρ^2) * h^(1 + αs) * (|h00| + 2 * |h01| + |h11|)
          + C_BH * h^2 := rfl
  have hR : resid_order_const c₁ ρ h00 h01 h11 C_BH * h^(1 + αs)
      = 2 * c₁ / (3 * ρ^2) * h^(1 + αs) * (|h00| + 2 * |h01| + |h11|)
          + C_BH * h^(1 + αs) :=
    hdist (2 * c₁ / (3 * ρ^2)) (|h00| + 2 * |h01| + |h11|) C_BH (h^(1 + αs))
  rw [hL, hR]
  linarith

/-! ## 4. hresid_super：HP(α) 网格上的一致性残差界（O(h^{1+α})） -/

/-- **总残差界（精确常数形式）**：

`|l(w) - a_h(I_h u, w)|² ≤ resid_super_const² · |w|²_{1,h}`。

由残差拆分 `hsplit` + 两部分界 `hEK`/`hBH` 经 `add_sq_le` 合成。
`hEK` 的常数 `gK_defect_const` 即 `gK_defect_eq_EK + HP_alpha + area_ge`
逐单元证出的缺陷常数（`gK_defect_le_from_EK`）；`hBH` 是 Bramble-Hilbert
O(h²) 余项的公理化界。 -/
theorem hresid_super_exact {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ) (r_EK r_BH : (Fin n → ℚ) → ℚ)
    (h c₁ ρ : ℚ) (αs : ℕ) (h00 h01 h11 C_BH : ℚ)
    (hc₁ : 0 ≤ c₁) (hρ : 0 < ρ) (hh : 0 ≤ h) (hCBH : 0 ≤ C_BH)
    (hsplit : ∀ w : Fin n → ℚ,
      l w - Consistency.a_h v Λ Iu w = r_EK w + r_BH w)
    (hEK : ∀ w : Fin n → ℚ,
      (r_EK w) ^ 2 ≤ gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2
        * Stability.discrete_H1_sq w)
    (hBH : ∀ w : Fin n → ℚ,
      (r_BH w) ^ 2 ≤ (C_BH * h^2) ^ 2 * Stability.discrete_H1_sq w) :
    ∀ w : Fin n → ℚ,
      (l w - Consistency.a_h v Λ Iu w) ^ 2
        ≤ resid_super_const h c₁ ρ αs h00 h01 h11 C_BH ^ 2
            * Stability.discrete_H1_sq w := by
  intro w
  have hA : 0 ≤ gK_defect_const h c₁ ρ αs h00 h01 h11 :=
    gK_defect_const_nonneg h c₁ ρ αs h00 h01 h11 hc₁ hρ hh
  have hB : 0 ≤ C_BH * h^2 := mul_nonneg hCBH (sq_nonneg h)
  rw [hsplit w]
  exact add_sq_le hA hB (Consistency.discrete_H1_sq_nonneg w) (hEK w) (hBH w)

/-- **`hresid_super`：HP(α) 网格上的一致性残差界（O(h^{1+α})）**：

`|l(w) - a_h(I_h u, w)|² ≤ (resid_order_const · h^{1+αs})² · |w|²_{1,h}`。

从 `gK_defect_eq_EK + HP_alpha + area_ge`（E_K 部分，常数 `gK_defect_const`
已证）+ Bramble-Hilbert O(h²) 公理化部分（`hBH`）推出，条件 `αs ≤ 1`、`0 < h ≤ 1`
（此时 `h² ≤ h^{1+αs}`，总残差 `O(h^{min(1+α,2)}) = O(h^{1+α})`）。 -/
theorem hresid_super {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ) (r_EK r_BH : (Fin n → ℚ) → ℚ)
    (h c₁ ρ : ℚ) (αs : ℕ) (h00 h01 h11 C_BH : ℚ)
    (hc₁ : 0 ≤ c₁) (hρ : 0 < ρ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hCBH : 0 ≤ C_BH) (hαs : αs ≤ 1)
    (hsplit : ∀ w : Fin n → ℚ,
      l w - Consistency.a_h v Λ Iu w = r_EK w + r_BH w)
    (hEK : ∀ w : Fin n → ℚ,
      (r_EK w) ^ 2 ≤ gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2
        * Stability.discrete_H1_sq w)
    (hBH : ∀ w : Fin n → ℚ,
      (r_BH w) ^ 2 ≤ (C_BH * h^2) ^ 2 * Stability.discrete_H1_sq w) :
    ∀ w : Fin n → ℚ,
      (l w - Consistency.a_h v Λ Iu w) ^ 2
        ≤ (resid_order_const c₁ ρ h00 h01 h11 C_BH * h^(1 + αs)) ^ 2
            * Stability.discrete_H1_sq w := by
  intro w
  have hexact := hresid_super_exact v Λ Iu l r_EK r_BH h c₁ ρ αs h00 h01 h11 C_BH
    hc₁ hρ (le_of_lt hh) hCBH hsplit hEK hBH w
  have hC : 0 ≤ resid_super_const h c₁ ρ αs h00 h01 h11 C_BH :=
    resid_super_const_nonneg h c₁ ρ αs h00 h01 h11 C_BH hc₁ hρ (le_of_lt hh) hCBH
  have hO0 : 0 ≤ resid_order_const c₁ ρ h00 h01 h11 C_BH :=
    resid_order_const_nonneg c₁ ρ h00 h01 h11 C_BH hc₁ hρ hCBH
  have hO : 0 ≤ resid_order_const c₁ ρ h00 h01 h11 C_BH * h^(1 + αs) :=
    mul_nonneg hO0 (pow_nonneg (le_of_lt hh) (1 + αs))
  have hle := hresid_super_order_le h c₁ ρ αs h00 h01 h11 C_BH
    (le_of_lt hh) hh1 hαs hCBH
  have hsq : resid_super_const h c₁ ρ αs h00 h01 h11 C_BH ^ 2
      ≤ (resid_order_const c₁ ρ h00 h01 h11 C_BH * h^(1 + αs)) ^ 2 :=
    (sq_le_sq₀ hC hO).mpr hle
  exact le_trans hexact
    (mul_le_mul_of_nonneg_right hsq (Consistency.discrete_H1_sq_nonneg w))

/-! ## 5. thm_super_proven：完整超收敛定理（不需要 hpair） -/

/-- **超收敛主定理（已证版，无 `hpair`）**：

    |e_h|²_{1,h} ≤ (resid_order_const · h^{1+αs} / (c_coef Nstar ρ · α))²

即 `|e_h|_{1,h} = O(h^{1+α})`（HP(α) 网格、`αs ≤ 1`、`0 < h ≤ 1`）——
比 thm45 的一阶强，与论文超收敛观察同阶。

消费 `hresid_super`（一致性残差界，E_K 部分常数由
`gK_defect_eq_EK + HP_alpha + area_ge` 证出）+ `Consistency.thm45`
（误差方程 + 强制性 + 代数组合）。

与 `thm_super` 相比：**不需要 `hpair`（成对抵消公理）、不需要 `hpow`、
不需要 `C_pair`/`C_base` 与三条非负假设**；残差侧只剩
`hsplit`（拆分）+ `hEK`（E_K 装配，常数已证）+ `hBH`（O(h²) 余项），
自由常数只有 `C_BH` 一个。几何/Λ 假设与 `thm45` 逐字相同。 -/
theorem thm_super_proven {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ)
    (r_EK r_BH : (Fin n → ℚ) → ℚ)
    (h c₁ ρ Nstar α β : ℚ) (αs : ℕ) (h00 h01 h11 C_BH : ℚ)
    (hscheme : ∀ w : Fin n → ℚ, Consistency.a_h v Λ u_h w = l w)
    (hsplit : ∀ w : Fin n → ℚ,
      l w - Consistency.a_h v Λ Iu w = r_EK w + r_BH w)
    (hEK : ∀ w : Fin n → ℚ,
      (r_EK w) ^ 2 ≤ gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2
        * Stability.discrete_H1_sq w)
    (hBH : ∀ w : Fin n → ℚ,
      (r_BH w) ^ 2 ≤ (C_BH * h^2) ^ 2 * Stability.discrete_H1_sq w)
    (hc₁ : 0 ≤ c₁) (hCBH : 0 ≤ C_BH) (hαs : αs ≤ 1) (hh1 : h ≤ 1)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (hn : 3 ≤ n) (hnstar : (n : ℚ) ≤ Nstar)
    (harea : 0 < area v) (hS : ∀ σ, 0 ≤ ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < Mesh.lensq v σ)
    (hlensq_h : ∀ σ, Mesh.lensq v σ ≤ h^2)
    (hnstar_h : ∀ σ, dot (nstar v σ) (nstar v σ) ≤ h^2)
    (hsr : Coercivity.shapeRegular v h ρ)
    (hK : area v ≤ Nstar * h^2 / 2)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hΛα : ∀ z : Pt, α * dot z z ≤ dot z (CellMatrix.matvec Λ z))
    (hΛβ : ∀ z : Pt, dot z (CellMatrix.matvec Λ z) ≤ β * dot z z)
    (hlam : ∀ z : Pt, (3 * ρ^3 / (4 * Nstar)) * dot z z
      ≤ dot z (CellMatrix.matvec (Mesh.M v) z)) :
    Stability.discrete_H1_sq (Consistency.error_vector u_h Iu)
      ≤ (resid_order_const c₁ ρ h00 h01 h11 C_BH * h^(1 + αs)
          / (Consistency.c_coef Nstar ρ * α)) ^ 2 := by
  -- 一致性残差界（HP(α) + BH O(h²)）：hresid_super
  have hresid : ∀ w : Fin n → ℚ,
      (l w - Consistency.a_h v Λ Iu w) ^ 2
        ≤ (resid_order_const c₁ ρ h00 h01 h11 C_BH * h^(1 + αs)) ^ 2
            * Stability.discrete_H1_sq w :=
    hresid_super v Λ Iu l r_EK r_BH h c₁ ρ αs h00 h01 h11 C_BH
      hc₁ hρ hpos hh1 hCBH hαs hsplit hEK hBH
  -- 代入 thm45（误差方程 + 强制性 + 代数组合）
  exact Consistency.thm45 v Λ u_h Iu l
    (resid_order_const c₁ ρ h00 h01 h11 C_BH * h^(1 + αs))
    hscheme hresid
    h Nstar ρ α β
    hpos hρ hρ1 hN3 hn hnstar harea hS hlensq_pos hlensq_h hnstar_h hsr hK
    hα hβ hΛα hΛβ hlam

end CMath.Super

/-! ## 收尾自检：红灯断言（退出码 0 ∧ 无 sorry ∧ #print axioms ⊆ 三项标准公理） -/

-- 阶引理的数值自检：h = 1/2, c₁ = 1, ρ = 1/2, αs = 1, H = diag(2,3,5), C_BH = 7
-- 上 resid_super_const ≤ resid_order_const · h^{1+αs}。
example : CMath.Super.resid_super_const (1 / 2) 1 (1 / 2) 1 2 3 5 7
    ≤ CMath.Super.resid_order_const 1 (1 / 2) 2 3 5 7 * (1 / 2 : ℚ)^(1 + 1) :=
  CMath.Super.hresid_super_order_le (1 / 2) 1 (1 / 2) 1 2 3 5 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms CMath.Super.gK_defect_const_nonneg
#print axioms CMath.Super.hresid_super_order_le
#print axioms CMath.Super.hresid_super_exact
#print axioms CMath.Super.hresid_super
#print axioms CMath.Super.thm_super_proven

/-! ## 规范名约定（审查 1 整理）：`thm_super_proven` 为准 -/

-- 备选路线 `thm_super`（PairwiseCancel，需 hpair 公理）、`thm_super_simple` /
-- `thm_super_simple_HP`（SimplifiedSuper）标记弃用；规范名 `thm_super_proven`（本文件）。
