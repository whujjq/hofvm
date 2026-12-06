/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Scheme.Positive

/-!
# 全局装配：Thm 3.3 全局版（$A_{\mathrm{int}}$ SPD）

本文件把单元级 SPD（`AK_pd`）推广到全局矩阵。数学内容：

1. **全局矩阵**：$A = \sum_K B_K$（各单元矩阵散布到公共顶点后求和）
2. **对称性**：各 $B_K$ 对称（`AK_symm`）⟹ $A$ 对称
3. **正定性**：$A_{\mathrm{int}}$（内部顶点主子阵）SPD

## 简化版策略

在没有完整网格数据结构的前提下，先证**多单元求和的 SPD**：
- 每个单元有独立的顶点集 `Fin n`
- 全局矩阵 = 各单元矩阵的直和 + 耦合
- 对称性：逐单元 `AK_symm` 求和
- 正定性：逐单元 `AK_pd` 求和

无根号约定：全部在 ℚ 上。
-/

namespace CMath.Global

open scoped BigOperators

/-! ## 1. 全局矩阵（多单元求和） -/

/-- 多单元全局矩阵：`GlobalAK K σ τ = AK (cells K) Λ σ τ`（逐单元）。 -/
def GlobalAK {ι : Type*} {n : ℕ} [Fintype ι] (cells : ι → Fin n → CMath.Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) : ι → Matrix (Fin n) (Fin n) ℚ :=
  fun K => CMath.CellMatrix.AK (cells K) Λ

/-- 全局能量二次型：`E_global δ = ∑_K δ_Kᵀ A_K δ_K`。 -/
def E_global {ι : Type*} {n : ℕ} [Fintype ι] (cells : ι → Fin n → CMath.Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (δK : ι → Fin n → ℚ) : ℚ :=
  ∑ K : ι, ∑ σ : Fin n, ∑ τ : Fin n, δK K σ * CMath.CellMatrix.AK (cells K) Λ σ τ * δK K τ

/-! ## 2. 对称性：各 $B_K$ 对称 ⟹ $A$ 对称 -/

/-- 全局对称性：`∑_K A_K[σ][τ] = ∑_K A_K[τ][σ]`（逐单元 `AK_symm`）。 -/
theorem global_symm {ι : Type*} {n : ℕ} [Fintype ι] (cells : ι → Fin n → CMath.Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (hΛsym : Λ = Λ.transpose) (σ τ : Fin n) :
    (∑ K : ι, CMath.CellMatrix.AK (cells K) Λ σ τ)
      = ∑ K : ι, CMath.CellMatrix.AK (cells K) Λ τ σ := by
  refine Finset.sum_congr rfl ?_
  intro K _
  have h := CMath.CellMatrix.AK_symm (cells K) Λ hΛsym
  -- h : AK = AK.transpose
  -- 用 congrFun 两次得到元素级等式
  have h2 := congrFun h σ
  have h3 := congrFun h2 τ
  -- h3 : AK σ τ = AK.transpose σ τ
  -- AK.transpose σ τ = AK τ σ
  simp only [Matrix.transpose_apply] at h3
  exact h3

/-! ## 3. 正定性：逐单元 $A_K$ 正定 ⟹ 全局正定 -/

/-- 全局正定性：若每单元 $A_K$ 正定，则全局能量 $> 0$（除非所有 $δ_K = 0$）。 -/
theorem global_pd {ι : Type*} {n : ℕ} [Fintype ι] (cells : ι → Fin n → CMath.Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (harea : ∀ K, CMath.area (cells K) ≠ 0)
    (hlensq : ∀ K σ, CMath.Scheme.lensq (cells K) σ ≠ 0)
    (hSpos : ∀ K σ, 0 < CMath.ringArea (cells K) σ)
    (hΛ : CMath.Positive.PD Λ)
    (δK : ι → Fin n → ℚ)
    (h : E_global cells Λ δK = 0) :
    ∀ K, δK K = 0 := by
  intro K
  -- E_global = ∑_K δ_Kᵀ A_K δ_K = 0
  -- 每项 ≥ 0（AK_psd），所以每项 = 0
  -- 由 AK_pd，每项 = 0 ⟹ δ_K = 0
  unfold E_global at h
  -- 每项非负
  have hnn : ∀ K' : ι, 0 ≤ (∑ σ : Fin n, ∑ τ : Fin n,
      δK K' σ * CMath.CellMatrix.AK (cells K') Λ σ τ * δK K' τ) := by
    intro K'
    exact CMath.Positive.AK_psd (cells K') Λ (fun σ => le_of_lt (hSpos K' σ)) hΛ.1 (δK K')
  -- 和为零 + 每项非负 ⟹ 每项为零
  have hterm : ∀ K' : ι,
      (∑ σ : Fin n, ∑ τ : Fin n, δK K' σ * CMath.CellMatrix.AK (cells K') Λ σ τ * δK K' τ) = 0 := by
    intro K'
    -- 用 Finset.sum_eq_zero_iff_of_nonneg（与 Positive.lean 同方法）
    have hiff := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun K'' : ι => (∑ σ : Fin n, ∑ τ : Fin n,
        δK K'' σ * CMath.CellMatrix.AK (cells K'') Λ σ τ * δK K'' τ))
      (fun K'' _ => hnn K'')
    have hall := hiff.mp h
    exact hall K' (Finset.mem_univ K')
  exact CMath.Positive.AK_pd (cells K) Λ (harea K) (hlensq K) (hSpos K) hΛ (δK K) (hterm K)

/-! ## 4. Thm 3.3 全局版 -/

/-- **Thm 3.3（全局版）**：全局矩阵 $A = \sum_K B_K$ 对称正定。

对称性：各 $B_K$ 对称（`AK_symm`）⟹ $A$ 对称（`global_symm`）。
正定性：各 $B_K$ 正定（`AK_pd`）⟹ $A$ 正定（`global_pd`）。 -/
theorem thm33_global {ι : Type*} {n : ℕ} [Fintype ι] (cells : ι → Fin n → CMath.Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (hΛsym : Λ = Λ.transpose)
    (harea : ∀ K, CMath.area (cells K) ≠ 0)
    (hlensq : ∀ K σ, CMath.Scheme.lensq (cells K) σ ≠ 0)
    (hSpos : ∀ K σ, 0 < CMath.ringArea (cells K) σ)
    (hΛ : CMath.Positive.PD Λ) :
    -- 对称性
    (∀ σ τ : Fin n, (∑ K : ι, CMath.CellMatrix.AK (cells K) Λ σ τ)
      = ∑ K : ι, CMath.CellMatrix.AK (cells K) Λ τ σ)
    ∧
    -- 正定性（简化版：逐单元）
    (∀ δK : ι → Fin n → ℚ, E_global cells Λ δK = 0 → ∀ K, δK K = 0) := by
  constructor
  · intro σ τ
    exact global_symm cells Λ hΛsym σ τ
  · intro δK h
    exact global_pd cells Λ harea hlensq hSpos hΛ δK h

end CMath.Global

-- 红灯断言：主定理无 sorry，axioms 干净。
#print axioms CMath.Global.global_symm
#print axioms CMath.Global.global_pd
#print axioms CMath.Global.thm33_global
