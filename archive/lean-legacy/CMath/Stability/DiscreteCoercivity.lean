/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Stability.Lemma34

/-!
# Thm 3.6 离散强制（uniform coercivity）——单元级 + 多单元求和版

论文 Eq (29)：`∑_ν u_ν ∑_{K∋x_ν} ∑_{σ∋x_ν} ϵ_{ν,σ} F_{K,σ} ≥ c α |u|²_{1,h}`，
其中 `|u|²_{1,h} = ∑_K ∑_σ δ_{K,σ}²`。Eq (31) 的证明链：

1. **离散分部求和**：`∑_ν u_ν ϵ_{ν,σ} = δ_σ` ⟹ `∑_σ δ_σ F_σ = δᵀ A_K δ`（`F = A_K δ`）；
2. **能量下界**（Lemma 3.5）：`δᵀ A_K δ ≥ c α |δ|²`。

本文件在尚无全局网格（多单元共享顶点、`ϵ` 相伴矩阵）的前提下形式化**单元级**：

* `discrete_H1_sq`：单单元 `|u|²_{1,h} = ∑_σ (δu σ)²`；
* `fluxAK`：单元通量 `F_σ = (A_K δ)_σ = ∑_τ A_K[σ][τ] δ_τ`；
* `flux_dot_delta`：`∑_σ δ_σ F_σ = δᵀ A_K δ`（离散分部求和的单元级形式）；
* `thm36_cell`：`c α ∑_σ δ_σ² ≤ ∑_σ δ_σ F_σ`（假设 Lemma 3.5 下界 `hlam_lower`）；
* `thm36_cell_u`：顶点值 `u` 版本，经 `δ = delta u` 连接 `discrete_H1_sq`；
* `thm36_global`：多单元求和版 `c α |u|²_{1,h} ≤ E_total = ∑_K δ_Kᵀ A_K δ_K`。

注：全局离散分部求和（Eq 31 中 `∑_ν u_ν ϵ_{ν,σ} = δ_σ` 的跨单元装配）需要共享顶点的
网格装配框架，待 M2 装配层完成后再补；此处按约定以 `F = A_K δ` 为通量定义直接推进，
`δᵀ A_K δ = B(δ,δ)` 的换算见 `CMath.Positive.quad_form_AK`（本文件不依赖它）。

无根号约定：全部在 ℚ 上，与 `CellMatrix`/`Positive`/`Lemma34` 一致。
-/

namespace CMath.Stability

open scoped BigOperators

/-! ## 1. 离散 H¹ 半范数平方（单单元版） -/

/-- 单单元离散 H¹ 半范数平方：`|u|²_{1,h} = ∑_σ (δu σ)²`（论文 Eq 29 右端的单元级形式）。 -/
def discrete_H1_sq {n : ℕ} (u : Fin n → ℚ) : ℚ :=
  ∑ σ : Fin n, (CMath.Scheme.delta u σ) ^ 2

/-- 展开成乘积形式（供二次型不等式链使用）。 -/
theorem discrete_H1_sq_eq {n : ℕ} (u : Fin n → ℚ) :
    discrete_H1_sq u = ∑ σ : Fin n, CMath.Scheme.delta u σ * CMath.Scheme.delta u σ :=
  Finset.sum_congr rfl fun σ _ => sq _

/-! ## 2. 单元通量与离散分部求和（Eq 31 的单元级） -/

/-- 单元通量：`F_σ = (A_K δ)_σ = ∑_τ A_K[σ][τ] δ_τ`（论文 `F_{K,σ}` 的单元级形式）。 -/
def fluxAK {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ) (δ : Fin n → ℚ) :
    Fin n → ℚ :=
  fun σ => ∑ τ : Fin n, CMath.CellMatrix.AK v Λ σ τ * δ τ

/-- **离散分部求和（单元级）**：`∑_σ δ_σ F_σ = δᵀ A_K δ`。
论文 Eq 31 中 `∑_ν u_ν ϵ_{ν,σ} = δ_σ` 代入后正是这一步。 -/
theorem flux_dot_delta {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (δ : Fin n → ℚ) :
    (∑ σ : Fin n, δ σ * fluxAK v Λ δ σ)
      = ∑ σ : Fin n, ∑ τ : Fin n, δ σ * CMath.CellMatrix.AK v Λ σ τ * δ τ := by
  unfold fluxAK
  have hterm : ∀ σ : Fin n,
      δ σ * (∑ τ : Fin n, CMath.CellMatrix.AK v Λ σ τ * δ τ)
        = ∑ τ : Fin n, δ σ * (CMath.CellMatrix.AK v Λ σ τ * δ τ) := by
    intro σ
    exact Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  refine Finset.sum_congr rfl ?_
  intro τ _
  ring

/-! ## 3. Thm 3.6 主定理（单元级） -/

/-- **Thm 3.6（单元级）**：Lemma 3.5 能量下界 `hlam_lower` 与 `flux_dot_delta` 合成
离散强制 `∑_σ δ_σ F_σ ≥ c α ∑_σ δ_σ²`（论文 Eq 29 的单元级形式）。

`hlam_lower` 是 Lemma 3.5 的下界假设 `δᵀ A_K δ ≥ c α |δ|²`
（由 M4·A1 形状正则 + λ_min 下界提供，与 `Lemma34` 的 `hlam` 同风格传入）。 -/
theorem thm36_cell {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (c α : ℚ)
    (hlam_lower : ∀ z : Fin n → ℚ,
      c * α * (∑ σ : Fin n, z σ * z σ)
        ≤ ∑ σ : Fin n, ∑ τ : Fin n, z σ * CMath.CellMatrix.AK v Λ σ τ * z τ)
    (δ : Fin n → ℚ) :
    c * α * (∑ σ : Fin n, δ σ * δ σ)
      ≤ ∑ σ : Fin n, δ σ * fluxAK v Λ δ σ := by
  rw [flux_dot_delta v Λ δ]
  exact hlam_lower δ

/-- Thm 3.6 的顶点值形式：`c α |u|²_{1,h} ≤ ∑_σ (δu σ) F_σ`（`δ = delta u`）。 -/
theorem thm36_cell_u {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (c α : ℚ)
    (hlam_lower : ∀ z : Fin n → ℚ,
      c * α * (∑ σ : Fin n, z σ * z σ)
        ≤ ∑ σ : Fin n, ∑ τ : Fin n, z σ * CMath.CellMatrix.AK v Λ σ τ * z τ)
    (u : Fin n → ℚ) :
    c * α * discrete_H1_sq u
      ≤ ∑ σ : Fin n, CMath.Scheme.delta u σ * fluxAK v Λ (CMath.Scheme.delta u) σ := by
  rw [discrete_H1_sq_eq u]
  exact thm36_cell v Λ c α hlam_lower (CMath.Scheme.delta u)

/-! ## 4. 全局版本（多单元求和） -/

/-- 全局离散 H¹ 半范数平方：`|u|²_{1,h} = ∑_K ∑_σ (δ_K σ)²`。 -/
def discrete_H1_sq_global {ι : Type*} {n : ℕ} [Fintype ι] (δK : ι → Fin n → ℚ) : ℚ :=
  ∑ K : ι, ∑ σ : Fin n, δK K σ * δK K σ

/-- 全局能量：`E_total = ∑_K ∑_σ ∑_τ δ_σ (A_K)_{στ} δ_τ = ∑_K δ_Kᵀ A_K δ_K`。 -/
def E_total {ι : Type*} {n : ℕ} [Fintype ι] (cells : ι → Fin n → CMath.Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (δK : ι → Fin n → ℚ) : ℚ :=
  ∑ K : ι, ∑ σ : Fin n, ∑ τ : Fin n, δK K σ * CMath.CellMatrix.AK (cells K) Λ σ τ * δK K τ

/-- **Thm 3.6（多单元求和版）**：逐单元 Lemma 3.5 下界 ⟹ `c α |u|²_{1,h} ≤ E_total`。

在通量定义 `F = A_K δ` 下逐单元求和即得；论文 Eq (31) 的全局离散分部求和
（`∑_ν u_ν ϵ_{ν,σ} = δ_σ` 的跨单元装配、共享顶点相消）需要网格装配框架，
本签名以每单元 `δ_K` 为自变量，装配版待 M2 完成后推广。 -/
theorem thm36_global {ι : Type*} {n : ℕ} [Fintype ι] (cells : ι → Fin n → CMath.Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (c α : ℚ)
    (hlam_lower : ∀ K : ι, ∀ z : Fin n → ℚ,
      c * α * (∑ σ : Fin n, z σ * z σ)
        ≤ ∑ σ : Fin n, ∑ τ : Fin n, z σ * CMath.CellMatrix.AK (cells K) Λ σ τ * z τ)
    (δK : ι → Fin n → ℚ) :
    c * α * discrete_H1_sq_global δK ≤ E_total cells Λ δK := by
  unfold discrete_H1_sq_global E_total
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun K _ => hlam_lower K (δK K)

end CMath.Stability

-- 红灯断言：主定理无 sorry，axioms 干净。
#print axioms CMath.Stability.discrete_H1_sq_eq
#print axioms CMath.Stability.flux_dot_delta
#print axioms CMath.Stability.thm36_cell
#print axioms CMath.Stability.thm36_cell_u
#print axioms CMath.Stability.thm36_global

-- 自检：单位正方形、Λ = diag(2,3)、δ = (1,-2,3,0)。
-- 验证 ∑_σ δ_σ F_σ = δᵀ A_K δ：两值应相等，末位 Bool 应为 true。
#eval
  let v : Fin 4 → CMath.Pt := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
  let Λ : Matrix (Fin 2) (Fin 2) ℚ := ![![2, 0], ![0, 3]]
  let δ : Fin 4 → ℚ := ![1, -2, 3, 0]
  let lhs := ∑ σ : Fin 4, δ σ * CMath.Stability.fluxAK v Λ δ σ
  let rhs := ∑ σ : Fin 4, ∑ τ : Fin 4, δ σ * CMath.CellMatrix.AK v Λ σ τ * δ τ
  (lhs, rhs, lhs == rhs)
