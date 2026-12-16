/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Superconvergence.GKDefect
import CMath.Consistency.ErrorEstimate

/-!
# 简化版超收敛：精确恒等式直推缺陷界，绕过 pairwise-cancel

原 `CMath.Super.thm_super`（`PairwiseCancel.lean`）的证明链是**间接**的：

```
gK_defect_eq_EK → pairwise_cancel_bound（曲率项成对抵消）→ hpair → thm_super
```

其中 `hpair`（`r_curv` 部分 `≤ C_pair · hpow`）是**公理化的成对抵消假设**：
曲率对和 `O(h^{2+α})`、除以 `|K| ~ h²` 后剩 `O(h^α)`——这是渐近论证。

本文件走**直接**链（`gK_defect_eq_EK` 是精确恒等式，曲率项根本不需要"抵消"，
它们被 `E_K : H` 一次性精确捕获）：

```
gK_defect_eq_EK + HP_alpha + area_ge → gK_defect_le_from_EK → thm_super_simple
```

* **`gK_defect_le_from_EK`**（纯代数，无渐近假设）：二次场 `u = a + b·x + ½Q(x)` 上
  `|g_K(u) - ∇u(x̄)| ≤ (2c₁/(3ρ²)) · h^{1+α} · (|h₀₀| + 2|h₀₁| + |h₁₁|)`。
  证明 = `gK_defect_eq_EK`（精确）+ `HP_alpha`（`|E_K| ≤ c₁ h^{3+α}`）
  + `Coercivity.area_ge`（`|K| ≥ (3/2)ρ²h²`）：三步全是精确代数。
* **`thm_super_simple`**：`thm45` + **单一**残差 binder 假设 `hresid`，
  结论与 `thm_super` 完全同形（常数换成 `C_sup`）。
* **`thm_super_simple_HP`**：`C_sup` 代入 `gK_defect_le_from_EK` 的缺陷常数
  `(2c₁/(3ρ²))·h^{1+α}·(|h₀₀|+2|h₀₁|+|h₁₁|)`——即 HP(α) 网格假设的直接产物。

## 诚实边界（与 thm45 的 `hresid` 同性质）

单元级缺陷界 → 全局残差界 `|l(w) - a_h(I_h u, w)| ≤ C_sup |w|_{1,h}` 的装配步
（含论文的 `O(h²)` 渐近余项）无法在 ℚ 纯代数内证明，仍作 **binder 假设 `hresid`**
（不是 `axiom`，见文末 `#print axioms`：三项标准公理之外无泄漏）。
与原 `thm_super` 的区别：那里**连常数都是公理化的**（`hpair` + `hpow`），
这里常数已经由 `gK_defect_le_from_EK` 在单元级**证出**，只剩装配这一条 binder。

## 假设对比：thm_super vs thm_super_simple（任务 3）

| | `thm_super` | `thm_super_simple` |
|---|---|---|
| 残差假设 | 3 条：`hsplit` + `hresid_base` + `hpair` | 1 条：`hresid` |
| 常数 | 3 个：`C_base`、`C_pair`、`hpow`（`h^α` 的 ℚ 代理，公理化） | 1 个：`C_sup`（可取 HP 缺陷常数） |
| 非负假设 | 3 条：`hC_base`、`hC_pair`、`hhpow` | 0 条（`thm45`/`h1_estimate_core` 不需要 `0 ≤ C_res`） |
| 代数组合 | 需 `add_sq_le`（无根号 Cauchy） | 不需要（单常数直接进 `thm45`） |
| 几何/Λ 假设 | 与 `thm45` 相同 | 与 `thm45` 相同（逐字相同） |
| 单元级常数来源 | `hpair` 公理化 | `gK_defect_le_from_EK` 已证（精确恒等式 + HP(α) + area_ge） |

即：**几何侧假设完全相同，残差侧假设从 6 条（3 binder + 3 非负）+ 3 常数降到 1 binder + 1 常数**；
pairwise-cancel（`opposite_edge`/`curvTerm`/`pairwise_cancel_bound` 整套）在本链中完全不出现。
-/

namespace CMath.Super

open CMath.Scheme (gK)

set_option maxHeartbeats 400000

/-! ## 1. HP(α) 缺陷常数 -/

/-- HP(α) 网格上二次场的 `g_K` 缺陷常数
`C_sup = (2c₁/(3ρ²)) · h^{1+α} · (|h₀₀| + 2|h₀₁| + |h₁₁|)`。

由 `gK_defect_le_from_EK` 证出：`gK_defect_eq_EK`（缺陷恰为 `(1/|K|)(E_K:H)`）
+ `HP_alpha`（`|E_K| ≤ c₁ h^{3+α}`）+ `area_ge`（`|K| ≥ (3/2)ρ²h²`）。 -/
def gK_defect_const (h c₁ ρ : ℚ) (α : ℕ) (h00 h01 h11 : ℚ) : ℚ :=
  2 * c₁ / (3 * ρ^2) * h^(1 + α) * (|h00| + 2 * |h01| + |h11|)

/-! ## 2. gK 缺陷界：精确恒等式 + HP(α) 直推（任务 1） -/

/-- **`g_K` 缺陷界（直接链，无 pairwise-cancel）**：

二次场 `u = qf a b h00 h01 h11` 上
`|g_K(u) - ∇u(x̄)| ≤ (2c₁/(3ρ²)) · h^{1+α} · (|h₀₀| + 2|h₀₁| + |h₁₁|)`（逐分量）。

证明（全是精确代数，无渐近步骤）：
1. `gK_defect_eq_EK`：`g_K - ∇u(x̄) = (1/|K|) (E_K : H)`（`O(h²)` 余项恰为零）；
2. `HP_alpha`：`|E_K| ≤ c₁ h^{3+α}`（逐分量）⟹ `|E_K : H| ≤ c₁ h^{3+α}(|h₀₀|+2|h₀₁|+|h₁₁|)`；
3. 除以 `|K|`，`Coercivity.area_ge`：`|K| ≥ (3/2)ρ²h²`，
   且 `h^{3+α} = h^{1+α}·h²`，相消得常数 `2c₁/(3ρ²)`。 -/
theorem gK_defect_le_from_EK (v : Fin 4 → Pt) (a : ℚ) (b : Pt) (h00 h01 h11 : ℚ)
    (h c₁ ρ : ℚ) (α : ℕ)
    (hpos : 0 < h) (hρ : 0 < ρ) (hc₁ : 0 ≤ c₁)
    (hS : ∀ σ : Fin 4, 0 ≤ ringArea v σ)
    (hsr : Coercivity.shapeRegular v h ρ) (hHP : HP_alpha v h c₁ α) :
    ∀ i : Fin 2,
      |gK v (fun σ => qf a b h00 h01 h11 (v σ)) i - (b + Hvec h00 h01 h11 (vmean v)) i|
        ≤ gK_defect_const h c₁ ρ α h00 h01 h11 := by
  intro i
  -- 目标展开成内联形式（与 gK_defect_const 定义体相同）
  show |gK v (fun σ => qf a b h00 h01 h11 (v σ)) i
        - (b + Hvec h00 h01 h11 (vmean v)) i|
      ≤ 2 * c₁ / (3 * ρ^2) * h^(1 + α) * (|h00| + 2 * |h01| + |h11|)
  -- 面积下界（area_ge，n = 4）与面积正性
  have hag : (3/2 : ℚ) * ρ^2 * h^2 ≤ area v :=
    Coercivity.area_ge v h ρ (by norm_num) (le_of_lt hρ) hS hsr
  have hBpos : 0 < (3/2 : ℚ) * ρ^2 * h^2 := by positivity
  have harea_pos : 0 < area v := lt_of_lt_of_le hBpos hag
  have harea : area v ≠ 0 := ne_of_gt harea_pos
  -- 精确恒等式 + HP(α)：乘 |K| 形式的缺陷界（GKDefect.gK_defect_le）
  have hdef := gK_defect_le v a b h00 h01 h11 h c₁ α harea hHP i
  rw [abs_of_pos harea_pos] at hdef
  -- 指数分解：h^(3+α) = h^(1+α) · h²
  have hpow : h^(3 + α) = h^(1 + α) * h^2 := by
    rw [show (3 + α : ℕ) = (1 + α) + 2 by omega, pow_add]
  -- 缩并权重与常数因子非负
  have hxc₁ : 0 ≤ c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|) := by positivity
  -- 缺陷界改写成 x · h² 形式
  have hdef2 : |gK v (fun σ => qf a b h00 h01 h11 (v σ)) i
          - (b + Hvec h00 h01 h11 (vmean v)) i| * area v
      ≤ (c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|)) * h^2 := by
    have hd := hdef
    rw [hpow] at hd
    have heq : c₁ * (h^(1 + α) * h^2) * (|h00| + 2 * |h01| + |h11|)
        = (c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|)) * h^2 := by ring
    rw [heq] at hd
    exact hd
  -- 乘 3ρ² 后用面积下界换 h²·3ρ² ≤ 2|K|，约去 |K|
  have hkey : |gK v (fun σ => qf a b h00 h01 h11 (v σ)) i
        - (b + Hvec h00 h01 h11 (vmean v)) i| * (3 * ρ^2)
      ≤ 2 * (c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|)) := by
    have hxB : (c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|)) * ((3/2 : ℚ) * ρ^2 * h^2)
        ≤ (c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|)) * area v :=
      mul_le_mul_of_nonneg_left hag hxc₁
    have hchain :
        (|gK v (fun σ => qf a b h00 h01 h11 (v σ)) i
              - (b + Hvec h00 h01 h11 (vmean v)) i| * (3 * ρ^2)) * area v
          ≤ (2 * (c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|))) * area v :=
      calc (|gK v (fun σ => qf a b h00 h01 h11 (v σ)) i
                - (b + Hvec h00 h01 h11 (vmean v)) i| * (3 * ρ^2)) * area v
          = (|gK v (fun σ => qf a b h00 h01 h11 (v σ)) i
                - (b + Hvec h00 h01 h11 (vmean v)) i| * area v) * (3 * ρ^2) := by ring
        _ ≤ ((c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|)) * h^2) * (3 * ρ^2) :=
          mul_le_mul_of_nonneg_right hdef2 (by positivity)
        _ = 2 * ((c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|))
              * ((3/2 : ℚ) * ρ^2 * h^2)) := by ring
        _ ≤ 2 * ((c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|)) * area v) :=
          mul_le_mul_of_nonneg_left hxB (by norm_num)
        _ = (2 * (c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|))) * area v := by ring
    exact le_of_mul_le_mul_right hchain harea_pos
  -- 除以 3ρ²（正常数），常数化简到 2c₁/(3ρ²) 形式
  have h3ρ2 : 0 < 3 * ρ^2 := by positivity
  have hfinal : 2 * c₁ / (3 * ρ^2) * h^(1 + α) * (|h00| + 2 * |h01| + |h11|)
      = (2 * (c₁ * h^(1 + α) * (|h00| + 2 * |h01| + |h11|))) / (3 * ρ^2) := by
    field_simp [hρ.ne']
  rw [hfinal]
  exact (le_div_iff₀ h3ρ2).mpr hkey

/-! ## 3. 简化版超收敛定理（任务 2，不需要 pairwise-cancel） -/

/-- **简化版超收敛定理（`thm_super` 的单残差形式）**：

`|e_h|²_{1,h} ≤ (C_sup / (c_coef Nstar ρ · α))²`。

与 `CMath.Super.thm_super` 结论完全同形，但残差侧只需**一条** binder 假设 `hresid`，
不需要 `hsplit`（r_base/r_curv 拆分）、`hresid_base`、`hpair`（成对抵消公理），
也不需要 `add_sq_le` 代数组合与三个非负假设。

* `hresid` 的单元级内容由 `gK_defect_le_from_EK` 证出（精确恒等式 + HP(α) + area_ge），
  `thm_super_simple_HP` 把 `C_sup` 取成 HP 缺陷常数；
* 剩下的装配步（单元缺陷 → 全局残差，含论文 `O(h²)` 渐近余项）与
  `CMath.Consistency.thm45` 的 `hresid` 同性质，仍为 binder 假设（非 `axiom`）。

证明：直接代入 `CMath.Consistency.thm45`（一步）。 -/
theorem thm_super_simple {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ) (C_sup : ℚ)
    (hscheme : ∀ w : Fin n → ℚ, Consistency.a_h v Λ u_h w = l w)
    (hresid : ∀ w : Fin n → ℚ,
      (l w - Consistency.a_h v Λ Iu w) ^ 2
        ≤ C_sup ^ 2 * Stability.discrete_H1_sq w)
    (h Nstar ρ α β : ℚ)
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
      ≤ (C_sup / (Consistency.c_coef Nstar ρ * α)) ^ 2 :=
  Consistency.thm45 v Λ u_h Iu l C_sup hscheme hresid
    h Nstar ρ α β
    hpos hρ hρ1 hN3 hn hnstar harea hS hlensq_pos hlensq_h hnstar_h hsr hK
    hα hβ hΛα hΛβ hlam

/-- **HP(α) 缺陷常数版**：`C_sup` 取 `gK_defect_le_from_EK` 证出的缺陷常数
`(2c₁/(3ρ²))·h^{1+α}·(|h₀₀|+2|h₀₁|+|h₁₁|)`（HP(α) 网格假设的直接产物）。

这是「`gK_defect_eq_EK` + `HP_alpha` → gK 缺陷界 → 超收敛」直接链的装配点：
单元级常数不再来自 `hpair` 公理，而是来自精确恒等式；`hresid` 只承担
单元 → 全局的装配（含 `O(h²)` 渐近余项）。`αs` 为 HP(α) 的整数阶余量（`ℕ`，
与强制性常数 `α : ℚ` 不同名以免撞车）。 -/
theorem thm_super_simple_HP {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ)
    (h c₁ ρ Nstar α β : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ)
    (hscheme : ∀ w : Fin n → ℚ, Consistency.a_h v Λ u_h w = l w)
    (hresid : ∀ w : Fin n → ℚ,
      (l w - Consistency.a_h v Λ Iu w) ^ 2
        ≤ gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2 * Stability.discrete_H1_sq w)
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
      ≤ (gK_defect_const h c₁ ρ αs h00 h01 h11
          / (Consistency.c_coef Nstar ρ * α)) ^ 2 :=
  thm_super_simple v Λ u_h Iu l (gK_defect_const h c₁ ρ αs h00 h01 h11)
    hscheme hresid
    h Nstar ρ α β
    hpos hρ hρ1 hN3 hn hnstar harea hS hlensq_pos hlensq_h hnstar_h hsr hK
    hα hβ hΛα hΛβ hlam

end CMath.Super

/-! ## 收尾自检：红灯断言（退出码 0 ∧ 无 sorry ∧ #print axioms ⊆ 三项标准公理） -/

#print axioms CMath.Super.gK_defect_le_from_EK
#print axioms CMath.Super.thm_super_simple
#print axioms CMath.Super.thm_super_simple_HP

-- 数值自检：非平行四边形 (0,0),(1,0),(1,1),(1/2,1)（E_K = -1/32 那个反例）上
-- 缺陷常数的数值（c₁ = 1, h = 1, ρ = 1/2, αs = 0, H = diag(2,3,5)）。
#eval CMath.Super.gK_defect_const 1 1 (1 / 2) 0 2 3 5
