/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Approximation.BHGeneral
import CMath.Analysis.Bridge
import CMath.Analysis.Sobolev.H2

/-!
# C3 h_u_H2 推导：组合 C1 + C2（组合框架）

把 SuperFinal.lean 的 `h_u_H2` 假设（逐点插值误差界）从两条已证事实推导出来：

* **C1** `bh_general`（`CMath/Approximation/BHGeneral.lean`）：一般 BH，存在恢复多项式
  `p ∈ P₂` 使 `l2ErrDiscSq (u − p.eval) v ≤ C_u² · diamSq v² · h2SemiSq p v`；
* **C2** `bridge_lemma`（`CMath/Analysis/Bridge.lean`）：离散 L² ≤ C_b · 连续 L²
  （`discreteL2Norm (sample e v) ≤ C_b · continuousL2Norm e v`，前提 `3 ≤ C_b · area v`）。

**目标形态**（`HuH2`，与 SuperFinal.lean 的 `h_u_H2` binder 逐字一致）：

    ∀ σ, |u σ − Iu σ| ≤ C_u · h² · H2Semi u

## 组合链（证明路线）

1. **C1** → `bh_interp_exists`（全证）：取 `Iu σ := p.eval (v σ)`（恢复插值 `I_h u` 的顶点迹），
   得恢复界 `hrec : l2ErrDiscSq (u − Iu) v ≤ C_u² · diamSq v² · h2SemiSq p v`；
2. **C2** → `pointwise_sq_bound`（全证）：平方形逐点界，链为

       (u σ−Iu σ)² ≤ ∑(u−Iu)² = discreteL2Norm (sample e v)
         ≤ C_b · continuousL2Norm e v      （C2 `bridge_lemma`，e 是顶点误差的连续代表）
         = l2ErrDiscSq (u−Iu) v            （顶点求积恒等式，`harea`）
         ≤ C_b · C_u² · diamSq v² · h2SemiSq p v   （C1 的 `hrec`）；

3. `recovery_stability`（**L3 缺口，唯一 `sorry`**）：`C_b · h2SemiSq p v ≤ (H2Semi u)²`，
   把恢复多项式的 Hessian 半范数折算到离散一次齐次半范数 `H2Semi u`（H2.lean）；
4. 网格尺度 `diamSq v ≤ h²` + 平方比较（`abs_le_of_sq_le_sq`）→ `HuH2`。

## 设计修正（vs 任务书 sketch，有意；对照 docs/FAILURES.md 第十四波）

* **任意 (u, Iu) 形态为假**（第十四波反例：u = 0、Iu = M·e₁ 无控）。u 与 Iu 必须有链接；
  C1 只能给出**恢复插值**的存在性，故主定理结论取 `∃ Iu, HuH2 u Iu h C_u`，
  链接形态（`Iu = p.eval (v·)`）的任意 Iu 版见 `h_u_H2_of_recovery`。
* sketch 的 `hH2 : H2Semi u ≤ C_u · h²` 不是 "u ∈ H²" 的可用假设（对 `u ↦ c·u`
  左一次、右零次，不齐次；结论右端已含 `H2Semi u`，无需其上界），略去
  （与 SuperFinal 审查 2 修正同源）。
* C1 是三角形世界（`Fin 3`），故推导在三角形上陈述；`HuH2` 本身取一般 `n`
  （与 SuperFinal binder 同形），网格/多边形版需多边形版 BH（未建，属装配层）。
* `hbridge` 按 C2 的真实接口取其前提形态 `hbc : 3 ≤ C_b · CMath.area v`，
  证明中**直接调用** `bridge_lemma`（组合 C2，非重新证明）。
* `hrep`（顶点误差的连续代表存在）是桥的 L3 链接侧假设：`v` 顶点互异时
  对任意顶点数据 `w` 可构造（`Pt = Fin 2 → ℚ` 可判定相等，逐点 if 链）。
-/

namespace CMath.Super

open scoped BigOperators
open CMath.Approximation CMath.Bridge CMath.Sobolev

/-! ## 0. h_u_H2 形态 -/

/-- **h_u_H2 逐点界形态**（与 SuperFinal.lean 的 `h_u_H2` binder 逐字一致）：

    `|u σ − Iu σ| ≤ C_u · h² · H2Semi u`。

两端对振幅 `u ↦ c·u` 同为一次齐次（`H2Semi` 是一次齐次半范数，`H2Semi_smul`）。 -/
def HuH2 {n : ℕ} (u Iu : Fin n → ℚ) (h C_u : ℚ) : Prop :=
  ∀ σ : Fin n, |u σ - Iu σ| ≤ C_u * h ^ 2 * H2Semi u

/-! ## 1. 逐点提取（全证） -/

/-- 单顶点平方 ≤ 离散 L² 范数平方（`∑ ≥ 单项`）。 -/
theorem sq_le_discreteL2Norm {n : ℕ} (e : Fin n → ℚ) (σ : Fin n) :
    (e σ) ^ 2 ≤ discreteL2Norm e :=
  Finset.single_le_sum (fun i _ => sq_nonneg (e i)) (Finset.mem_univ σ)

/-! ## 2. C1 直接推论：恢复插值存在（全证） -/

/-- **C1 直接推论**：恢复插值存在（真实调用 `BHGeneral`）。

`hBH v u` 给恢复多项式 `p`；取 `Iu σ := p.eval (v σ)`（`Iu = I_h u` 的顶点迹），
则 `l2ErrDiscSq (fun σ => u σ − Iu σ) v ≤ C_u² · diamSq v² · h2SemiSq p v`
（即 `bh_general` 的界，误差采样逐点重合）。这正是 u–Iu 的链接来源：
**可导出的 Iu 是恢复插值**，任意 Iu 无此界（第十四波反例）。 -/
theorem bh_interp_exists (C_u : ℚ) (hBH : BHGeneral C_u) (v : Fin 3 → Pt) (u : Fin 3 → ℚ) :
    ∃ (Iu : Fin 3 → ℚ) (p : Poly2),
      (∀ σ : Fin 3, Iu σ = p.eval (v σ)) ∧
      l2ErrDiscSq (fun σ => u σ - Iu σ) v ≤ C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v := by
  have h : ∃ p : Poly2,
      l2ErrDiscSq (fun σ => u σ - p.eval (v σ)) v
        ≤ C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v := hBH v u
  obtain ⟨p, hp⟩ := h
  refine ⟨fun σ => p.eval (v σ), p, fun σ => rfl, ?_⟩
  exact hp

/-! ## 3. C1+C2 组合内核：平方形逐点界（全证） -/

/-- **C1+C2 组合内核**（全证）：平方形逐点界

    (u σ − Iu σ)² ≤ C_b · C_u² · diamSq v² · h2SemiSq p v。

链：单项 ≤ `discreteL2Norm (u−Iu)` = `discreteL2Norm (sample e v)`（连续代表 `hrep`）
≤ `C_b · continuousL2Norm e v`（**C2** `bridge_lemma`，前提 `hbc`）
= `l2ErrDiscSq (u−Iu) v`（顶点求积恒等式，`harea`）
≤ `C_b · C_u² · diamSq v² · h2SemiSq p v`（**C1** 恢复界 `hrec`）。 -/
theorem pointwise_sq_bound (u Iu : Fin 3 → ℚ) (v : Fin 3 → Pt) (p : Poly2) (C_u C_b : ℚ)
    (hrec : l2ErrDiscSq (fun σ => u σ - Iu σ) v ≤ C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v)
    (hrep : ∃ e : Pt → ℚ, ∀ σ : Fin 3, e (v σ) = u σ - Iu σ)
    (hbc : (3 : ℚ) ≤ C_b * CMath.area v)
    (harea : 0 ≤ CMath.area v) :
    ∀ σ : Fin 3, (u σ - Iu σ) ^ 2 ≤ C_b * C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v := by
  obtain ⟨e, he⟩ := hrep
  -- hbc + harea 强迫 0 < area v 与 0 ≤ C_b（退化单元时 hbc 不可满足）
  have hCbn : 0 ≤ C_b := by
    by_contra hc
    have hlt : C_b < 0 := lt_of_not_ge hc
    have hnon : C_b * CMath.area v ≤ C_b * (0 : ℚ) :=
      mul_le_mul_of_nonpos_left harea (le_of_lt hlt)
    linarith
  have hbridge : discreteL2Norm (sample e v) ≤ C_b * continuousL2Norm e v :=
    bridge_lemma e v C_b hbc
  have hdisc : discreteL2Norm (sample e v) = ∑ σ : Fin 3, (u σ - Iu σ) ^ 2 := by
    show (∑ σ : Fin 3, (e (v σ)) ^ 2) = (∑ σ : Fin 3, (u σ - Iu σ) ^ 2)
    simp only [he]
  have hquad : continuousL2Norm e v = l2ErrDiscSq (fun σ => u σ - Iu σ) v := by
    simp only [continuousL2Norm, l2ErrDiscSq]
    rw [abs_of_nonneg harea]
    simp only [he]
  have hstep : (∑ σ : Fin 3, (u σ - Iu σ) ^ 2)
      ≤ C_b * C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v :=
    calc (∑ σ : Fin 3, (u σ - Iu σ) ^ 2) = discreteL2Norm (sample e v) := hdisc.symm
      _ ≤ C_b * continuousL2Norm e v := hbridge
      _ = C_b * l2ErrDiscSq (fun σ => u σ - Iu σ) v := by rw [hquad]
      _ ≤ C_b * (C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v) :=
        mul_le_mul_of_nonneg_left hrec hCbn
      _ = C_b * C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v := by ring
  intro σ
  exact le_trans (sq_le_discreteL2Norm (fun τ => u τ - Iu τ) σ) hstep

/-! ## 4. L3 缺口：恢复稳定性（唯一 sorry） -/

/-- **恢复稳定性（L3 连续分析缺口，唯一 `sorry`）**：

    C_b · h2SemiSq p v ≤ (H2Semi u)²。

把 C1 恢复多项式 `p` 的 Hessian 半范数 `h2SemiSq p v = |K|·‖H_p‖²_F`
（连续 `|p|²_{H²(K)}`）折算到离散一次齐次半范数 `H2Semi u`（H2.lean）。
它打包两件连续分析事实：(i) 恢复稳定性 `|p|_{H²} ≲ |u|_{H²}`（p 由 u 的顶点数据恢复）；
(ii) 尺度折算（顶点二阶差分 `δ²u` ↔ Hessian，含桥常数 `C_b` 与面积因子）。

这是 h_u_H2 推导的**唯一分析缺口**（docs/FAILURES.md 第十四波"逐点链接"的连续侧，
即 `Iu = I_h u` 装配机器的定量部分），当前以 sorry 占位；其余全链已机器证明。 -/
theorem recovery_stability (u Iu : Fin 3 → ℚ) (v : Fin 3 → Pt) (p : Poly2) (C_u C_b : ℚ)
    (hlink : ∀ σ : Fin 3, Iu σ = p.eval (v σ))
    (hrec : l2ErrDiscSq (fun σ => u σ - Iu σ) v ≤ C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v) :
    C_b * h2SemiSq p v ≤ (H2Semi u) ^ 2 := by
  sorry

/-! ## 5. h_u_H2 推导（组合 C1 + C2 + 稳定性缺口） -/

/-- **C3 组合定理（链接形态）**：若 `Iu` 是恢复多项式 `p` 的顶点迹（`hlink`）且满足
C1 恢复界（`hrec`），则 h_u_H2 形态（`HuH2`）成立。

组合：`pointwise_sq_bound`（内用 **C2** `bridge_lemma`）→ `recovery_stability`（L3 缺口）
→ 网格尺度 `diamSq v ≤ h²` → 平方比较 `abs_le_of_sq_le_sq` 收成绝对值界。 -/
theorem h_u_H2_of_recovery (u Iu : Fin 3 → ℚ) (v : Fin 3 → Pt) (p : Poly2) (h C_u C_b : ℚ)
    (hlink : ∀ σ : Fin 3, Iu σ = p.eval (v σ))
    (hrec : l2ErrDiscSq (fun σ => u σ - Iu σ) v ≤ C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v)
    (hbc : (3 : ℚ) ≤ C_b * CMath.area v)
    (harea : 0 ≤ CMath.area v)
    (hdiam : diamSq v ≤ h ^ 2)
    (hrep : ∃ e : Pt → ℚ, ∀ σ : Fin 3, e (v σ) = u σ - Iu σ)
    (hCu : 0 ≤ C_u) :
    HuH2 u Iu h C_u := by
  intro σ
  have hsq : (u σ - Iu σ) ^ 2 ≤ C_b * C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v :=
    pointwise_sq_bound u Iu v p C_u C_b hrec hrep hbc harea σ
  have hstab : C_b * h2SemiSq p v ≤ (H2Semi u) ^ 2 :=
    recovery_stability u Iu v p C_u C_b hlink hrec
  have hds : diamSq v ^ 2 ≤ (h ^ 2) ^ 2 :=
    (sq_le_sq₀ (diamSq_nonneg v) (sq_nonneg h)).mpr hdiam
  have hcore : C_b * C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v
      ≤ C_u ^ 2 * (h ^ 2) ^ 2 * (H2Semi u) ^ 2 := by
    have h1 : C_b * C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v
        = C_u ^ 2 * diamSq v ^ 2 * (C_b * h2SemiSq p v) := by ring
    have h2 : C_u ^ 2 * diamSq v ^ 2 * (C_b * h2SemiSq p v)
        ≤ C_u ^ 2 * diamSq v ^ 2 * (H2Semi u) ^ 2 :=
      mul_le_mul_of_nonneg_left hstab (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have h3 : C_u ^ 2 * diamSq v ^ 2 * (H2Semi u) ^ 2
        ≤ C_u ^ 2 * (h ^ 2) ^ 2 * (H2Semi u) ^ 2 := by
      have hnn : 0 ≤ C_u ^ 2 * (H2Semi u) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left hds hnn
      have ha : C_u ^ 2 * (H2Semi u) ^ 2 * diamSq v ^ 2
          = C_u ^ 2 * diamSq v ^ 2 * (H2Semi u) ^ 2 := by ring
      have hb : C_u ^ 2 * (H2Semi u) ^ 2 * (h ^ 2) ^ 2
          = C_u ^ 2 * (h ^ 2) ^ 2 * (H2Semi u) ^ 2 := by ring
      rw [← ha, ← hb]
      exact h4
    calc C_b * C_u ^ 2 * diamSq v ^ 2 * h2SemiSq p v
        = C_u ^ 2 * diamSq v ^ 2 * (C_b * h2SemiSq p v) := h1
      _ ≤ C_u ^ 2 * diamSq v ^ 2 * (H2Semi u) ^ 2 := h2
      _ ≤ C_u ^ 2 * (h ^ 2) ^ 2 * (H2Semi u) ^ 2 := h3
  have hall : (u σ - Iu σ) ^ 2 ≤ (C_u * h ^ 2 * H2Semi u) ^ 2 := by
    have hre : (C_u * h ^ 2 * H2Semi u) ^ 2
        = C_u ^ 2 * (h ^ 2) ^ 2 * (H2Semi u) ^ 2 := by ring
    rw [hre]
    exact le_trans hsq hcore
  exact abs_le_of_sq_le_sq hall
    (mul_nonneg (mul_nonneg hCu (sq_nonneg h)) (H2Semi_nonneg u))

/-- **C3 主定理（h_u_H2 推导，组合框架）**：

    ∃ Iu, ∀ σ : Fin 3, |u σ − Iu σ| ≤ C_u · h² · H2Semi u。

**C1**（`bh_general`）经 `bh_interp_exists` 给恢复插值 `Iu = I_h u` 与恢复界，
**C2**（`bridge_lemma`）在 `pointwise_sq_bound` 内做 L² → 逐点离散化，
`recovery_stability`（L3 缺口，sorry）+ 网格尺度收成 `HuH2` 形态。

结论取 `∃ Iu` 而非任意 `Iu`：任意 (u, Iu) 形态为假（docs/FAILURES.md 第十四波），
可导出的 `Iu` 恰是 C1 恢复多项式的顶点迹（链接见 `h_u_H2_of_recovery`）。 -/
theorem h_u_H2_derived (u : Fin 3 → ℚ) (v : Fin 3 → Pt) (h C_u C_b : ℚ)
    (hBH : BHGeneral C_u)                                 -- C1
    (hbc : (3 : ℚ) ≤ C_b * CMath.area v)                  -- C2 桥条件（bridge_lemma 前提）
    (harea : 0 ≤ CMath.area v)                            -- 定向单元（shoelace 符号约定）
    (hdiam : diamSq v ≤ h ^ 2)                            -- 网格尺度
    (hrep : ∀ w : Fin 3 → ℚ, ∃ e : Pt → ℚ, ∀ σ : Fin 3, e (v σ) = w σ)
    (hCu : 0 ≤ C_u) :
    ∃ Iu : Fin 3 → ℚ, HuH2 u Iu h C_u := by
  obtain ⟨Iu, p, hlink, hrec⟩ := bh_interp_exists C_u hBH v u
  refine ⟨Iu, ?_⟩
  exact h_u_H2_of_recovery u Iu v p h C_u C_b hlink hrec hbc harea hdiam
    (hrep (fun τ => u τ - Iu τ)) hCu

end CMath.Super

-- 红灯断言：`lake env lean CMath/Superconvergence/HUH2.lean` 退出 0。
-- 状态：组合框架成形（C1 bh_general + C2 bridge_lemma 均已在证明中调用）；
-- 唯一 sorry 是 recovery_stability（L3 恢复稳定性/尺度折算缺口），
-- h_u_H2_of_recovery / h_u_H2_derived 经它携带 sorryAx（预期）。
-- 全证部分（无 sorryAx）：sq_le_discreteL2Norm / bh_interp_exists / pointwise_sq_bound。
#print axioms CMath.Super.sq_le_discreteL2Norm
#print axioms CMath.Super.bh_interp_exists
#print axioms CMath.Super.pointwise_sq_bound
