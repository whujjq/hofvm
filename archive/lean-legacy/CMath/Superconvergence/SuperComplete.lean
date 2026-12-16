/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Superconvergence.HUH2
import CMath.Superconvergence.Residual
import CMath.Superconvergence.SuperFinal

/-!
# C5 最终定理 thm_super_complete：组合框架（含上游 sorry，非完成证明）

> ⚠️ **证据状态（2026-12-06 复核）**：本文件调用的 `hsplit_derived`、
> `hEK_derived` 在 `Residual.lean` 中已被标明裸陈述为假且含 `sorry`；
> `recovery_stability` 亦含占位。故本文件所有“最终定理”均继承 `sorryAx`，
> 不得作为完整超收敛证明或路线 A 证据。

把 `thm_super_proven_full`（SuperFinal.lean）的三条假设 binder 换成
**C3 / C4 的推导定理**，得到陈述中不含 `h_u_H2` / `hsplit` / `hEK` 的最终定理：

| 原 binder | 替换来源 | 推导定理 |
|---|---|---|
| `h_u_H2` | **C3**（HUH2.lean） | `h_u_H2_of_recovery`（固定 `Iu`）/ `h_u_H2_derived`（`∃ Iu`） |
| `hsplit`  | **C4**（Residual.lean） | `hsplit_derived`（取 `r_BH := rBH_full u Iu`） |
| `hEK`     | **C4**（Residual.lean） | `hEK_derived` |

**两个形态**：

1. `thm_super_complete`（固定 `Iu`，与任务书核心目标同型）：给定恢复链接
   `Iu σ = p.eval (v σ)`（`hlink`）与恢复界（`hrec`）——恰是 `recovery_stability`
   的前提形态——C3 内部链（`pointwise_sq_bound` + `recovery_stability`）给出 `h_u_H2`；
2. `thm_super_complete_exists`（`∃ Iu` 形态）：**直接调用 C3 主定理**
   `h_u_H2_derived` 产出恢复插值 `Iu`，结论 `∃ Iu, |e_h|²_{1,h} ≤ …`。

**剩余 binder（"recovery_stability 等少量"）**：格式 `hscheme`；几何/Λ 假设
（与 `thm_super_proven_full` 逐字相同）；C3 输入（`hlink`/`hrec`/`hbc`/`hrep`
或 `hBH`/`hbc`/`hrep`）——即 `recovery_stability`（L3 缺口）与 C1/C2 的前提面。

**本文件零新增 `sorry`**：全部占位符继承自 C3（`recovery_stability`）与
C4（`hsplit_derived`/`hEK_derived` 的装配规格），见 `#print axioms`（预期
`sorryAx` 恰由这三处携带）。C1 是三角形世界（`Fin 3`，HUH2.lean 注记），
故两形态均在三角形上陈述；一般多边形版需多边形版 BH（装配层，待建）。
-/

namespace CMath.Super

open scoped BigOperators
open CMath.Approximation CMath.Sobolev

/-! ## 1. 最终定理（固定插值形态：无 h_u_H2 / hsplit / hEK binder） -/

/-- **最终定理：完全去公理化超收敛（C5，固定 `Iu` 形态）**：

    |e_h|²_{1,h} = discrete_H1_sq (u_h − Iu)
        ≤ (super_full_const c₁ ρ h₀₀ h₀₁ h₁₁ C_u u · h^{1+αs}
             / (c_coef Nstar ρ · α))²。

与 `thm_super_proven_full` 相比**删去三条 binder**，来源改为：

* `h_u_H2 ← **C3** `h_u_H2_of_recovery`（恢复链接 `hlink` + 恢复界 `hrec`，
  即 `recovery_stability` 的前提形态；内部经 `recovery_stability` sorry 携带 L3 缺口）；
* `hsplit ← **C4** `hsplit_derived`（`r_BH := rBH_full u Iu`，Residual.lean 同型自检 ②）；
* `hEK ← **C4** `hEK_derived`（Residual.lean 同型自检 ③）。

几何/Λ 假设与 `thm_super_proven_full` 逐字相同（`n = 3` 时 `hn : 3 ≤ n` 平凡、
`hnstar` 即 `hN3`）。 -/
theorem thm_super_complete (v : Fin 3 → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin 3 → ℚ) (l : (Fin 3 → ℚ) → ℚ) (u : Fin 3 → ℚ) (C_u C_b : ℚ)
    (r_EK : (Fin 3 → ℚ) → ℚ) (h c₁ ρ Nstar α β : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ)
    (hscheme : ∀ w : Fin 3 → ℚ, Consistency.a_h v Λ u_h w = l w)
    -- C3 输入（h_u_H2 的来源，recovery_stability 的前提形态）
    (p : Poly2) (hlink : ∀ σ : Fin 3, Iu σ = p.eval (v σ))
    (hrec : l2ErrDiscSq (fun σ => u σ - Iu σ) v ≤ C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v)
    (hbc : (3 : ℚ) ≤ C_b * CMath.area v)
    (hrep : ∀ w : Fin 3 → ℚ, ∃ e : Pt → ℚ, ∀ σ : Fin 3, e (v σ) = w σ)
    -- 几何/Λ 假设（与 thm_super_proven_full 逐字相同）
    (hCu : 0 ≤ C_u) (hc₁ : 0 ≤ c₁) (hαs : αs ≤ 1) (hh1 : h ≤ 1)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (harea : 0 < area v) (hS : ∀ σ, 0 ≤ ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < Mesh.lensq v σ)
    (hlensq_h : ∀ σ, Mesh.lensq v σ ≤ h ^ 2)
    (hnstar_h : ∀ σ, dot (nstar v σ) (nstar v σ) ≤ h ^ 2)
    (hsr : Coercivity.shapeRegular v h ρ)
    (hK : area v ≤ Nstar * h ^ 2 / 2)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hΛα : ∀ z : Pt, α * dot z z ≤ dot z (CellMatrix.matvec Λ z))
    (hΛβ : ∀ z : Pt, dot z (CellMatrix.matvec Λ z) ≤ β * dot z z)
    (hlam : ∀ z : Pt, (3 * ρ ^ 3 / (4 * Nstar)) * dot z z
      ≤ dot z (CellMatrix.matvec (Mesh.M v) z)) :
    Stability.discrete_H1_sq (Consistency.error_vector u_h Iu)
      ≤ (super_full_const c₁ ρ h00 h01 h11 C_u u * h ^ (1 + αs)
          / (Consistency.c_coef Nstar ρ * α)) ^ 2 := by
  have : NeZero (3 : ℕ) := ⟨by norm_num⟩
  -- ① h_u_H2 ← C3（h_u_H2_of_recovery：hlink + hrec + recovery_stability）
  have hdiam : diamSq v ≤ h ^ 2 := diamSq_le_h_sq v h hlensq_h
  have h_u_H2 : ∀ σ : Fin 3, |u σ - Iu σ| ≤ C_u * h ^ 2 * H2Semi u :=
    h_u_H2_of_recovery u Iu v p h C_u C_b hlink hrec hbc harea.le hdiam
      (hrep (fun τ => u τ - Iu τ)) hCu
  -- ② hsplit ← C4（hsplit_derived，r_BH := rBH_full u Iu）
  -- ③ hEK ← C4（hEK_derived）
  -- ④ 代入 thm_super_proven_full（n = 3：hn 平凡，hnstar ≡ hN3）
  exact thm_super_proven_full v Λ u_h Iu l u C_u r_EK h c₁ ρ Nstar α β αs
    h00 h01 h11 hscheme
    (hsplit_derived v Λ Iu l r_EK (rBH_full u Iu))
    (hEK_derived v Λ Iu r_EK h c₁ ρ αs h00 h01 h11)
    h_u_H2 hCu hc₁ hαs hh1 hpos hρ hρ1 hN3 le_rfl hN3
    harea hS hlensq_pos hlensq_h hnstar_h hsr hK hα hβ hΛα hΛβ hlam

/-! ## 2. 最终定理（∃ Iu 形态：直接调用 C3 主定理 h_u_H2_derived） -/

/-- **最终定理：完全去公理化超收敛（C5，`∃ Iu` 形态）**：

    ∃ Iu, discrete_H1_sq (u_h − Iu)
        ≤ (super_full_const c₁ ρ h₀₀ h₀₁ h₁₁ C_u u · h^{1+αs}
             / (c_coef Nstar ρ · α))²。

`h_u_H2` 由 **C3 主定理 `h_u_H2_derived`**（C1 `bh_general` 恢复插值存在 +
C2 `bridge_lemma` + `recovery_stability`）直接产出 `Iu = I_h u`（恢复插值的
顶点迹），不再以任何形式假设 u–Iu 链接——这是比固定 `Iu` 形态更彻底的
去公理化（任意 (u, Iu) 形态为假，docs/FAILURES.md 第十四波；可导出的 `Iu`
恰是恢复插值）。`hsplit`/`hEK` 同形态 1，来自 C4。C1 输入为
`hBH : BHGeneral C_u`（`bh_general` 给出其存在性）。 -/
theorem thm_super_complete_exists (v : Fin 3 → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h : Fin 3 → ℚ) (l : (Fin 3 → ℚ) → ℚ) (u : Fin 3 → ℚ) (C_u C_b : ℚ)
    (r_EK : (Fin 3 → ℚ) → ℚ) (h c₁ ρ Nstar α β : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ)
    (hscheme : ∀ w : Fin 3 → ℚ, Consistency.a_h v Λ u_h w = l w)
    -- C3 输入（h_u_H2 的来源）
    (hBH : BHGeneral C_u)
    (hbc : (3 : ℚ) ≤ C_b * CMath.area v)
    (hrep : ∀ w : Fin 3 → ℚ, ∃ e : Pt → ℚ, ∀ σ : Fin 3, e (v σ) = w σ)
    -- 几何/Λ 假设（与 thm_super_proven_full 逐字相同）
    (hCu : 0 ≤ C_u) (hc₁ : 0 ≤ c₁) (hαs : αs ≤ 1) (hh1 : h ≤ 1)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (harea : 0 < area v) (hS : ∀ σ, 0 ≤ ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < Mesh.lensq v σ)
    (hlensq_h : ∀ σ, Mesh.lensq v σ ≤ h ^ 2)
    (hnstar_h : ∀ σ, dot (nstar v σ) (nstar v σ) ≤ h ^ 2)
    (hsr : Coercivity.shapeRegular v h ρ)
    (hK : area v ≤ Nstar * h ^ 2 / 2)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hΛα : ∀ z : Pt, α * dot z z ≤ dot z (CellMatrix.matvec Λ z))
    (hΛβ : ∀ z : Pt, dot z (CellMatrix.matvec Λ z) ≤ β * dot z z)
    (hlam : ∀ z : Pt, (3 * ρ ^ 3 / (4 * Nstar)) * dot z z
      ≤ dot z (CellMatrix.matvec (Mesh.M v) z)) :
    ∃ Iu : Fin 3 → ℚ,
      Stability.discrete_H1_sq (Consistency.error_vector u_h Iu)
        ≤ (super_full_const c₁ ρ h00 h01 h11 C_u u * h ^ (1 + αs)
            / (Consistency.c_coef Nstar ρ * α)) ^ 2 := by
  have : NeZero (3 : ℕ) := ⟨by norm_num⟩
  -- ① h_u_H2 ← C3 主定理 h_u_H2_derived（产出恢复插值 Iu）
  have hdiam : diamSq v ≤ h ^ 2 := diamSq_le_h_sq v h hlensq_h
  obtain ⟨Iu, h_u_H2⟩ :=
    h_u_H2_derived u v h C_u C_b hBH hbc harea.le hdiam hrep hCu
  refine ⟨Iu, ?_⟩
  -- ②③ hsplit / hEK ← C4；④ 代入 thm_super_proven_full
  exact thm_super_proven_full v Λ u_h Iu l u C_u r_EK h c₁ ρ Nstar α β αs
    h00 h01 h11 hscheme
    (hsplit_derived v Λ Iu l r_EK (rBH_full u Iu))
    (hEK_derived v Λ Iu r_EK h c₁ ρ αs h00 h01 h11)
    h_u_H2 hCu hc₁ hαs hh1 hpos hρ hρ1 hN3 le_rfl hN3
    harea hS hlensq_pos hlensq_h hnstar_h hsr hK hα hβ hΛα hΛβ hlam

end CMath.Super

/-! ## 收尾自检：红灯断言（`lake env lean CMath/Superconvergence/SuperComplete.lean` 退出 0） -/

-- ① 陈述同型自检：`thm_super_complete` 的结论与 `thm_super_proven_full`
--    逐字同型（仅 n = 3 特化；三条 binder 已由 C3/C4 在证明内替换）。
-- ② 占位符来源自检：axioms 中的 sorryAx 恰由 C3 `recovery_stability`
--    与 C4 `hsplit_derived`/`hEK_derived` 携带；本文件零新增 sorry。
#print axioms CMath.Super.thm_super_complete
#print axioms CMath.Super.thm_super_complete_exists
