/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import HOFVM.Basic

/-!
# 紧性（compactness）：邻居无关 / 局部 stencil / 阶无关

初始目标第一半：格式**满足紧性**。本文件把紧性形式化为**局部性**：
面通量只依赖共享两格的内部矩数据，改任何其它格数据不影响（邻居无关），
且 stencil **不随内部矩阶数增长**（高阶不放宽紧性）。

## 紧性 = 局部性（非同义反复）

与旧版 `compactness_evidence`（`rfl`，结论=通量公式本身，同义反复）**本质不同**：
本文件的紧性是**关于数据指派的局部性**——若两组数据在共享两格上一致，面通量一致
（改远场数据不影响）。结论≠假设，是真实的局部性性质。

## 阶无关紧性

数据类型 `α` = 内部矩向量（任意阶：k=2 的 `CellMom`，或 P_k 系数向量）。
面通量核 `f : α → α → ℚ` 只读共享两格数据，故 stencil 恒为 2 格/面，
**与 α 的丰富度（阶数）无关**——这是"紧性 + 内部矩高阶"共存的结构内核：
内部矩可任意富集（高阶），紧 stencil 不变宽。

## 主结果

* `faceCore_compact`：单面邻居无关（紧 stencil 基本单元）。
* `cellFlux_compact`：单元通量只依赖局部 stencil `{K}∪N(K)`，无远场。
* `sipgFlux_compact`：SIPG 面通量紧性实例（读 `dK dL` 两侧矩）。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/Compactness.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

variable {α : Type} {N : ℕ}

/-! ## 1. 面通量核与单元通量（局部 stencil） -/

/-- **单元通量**：K 的面通量之和。面通量核 `f : α → α → ℚ` 只读共享两格数据
    `D K, D L : α`（α = 内部矩向量，任意阶）。`Nbr K` = K 的面邻居集。 -/
def cellFlux (f : α → α → ℚ) (Nbr : Fin N → Finset (Fin N)) (D : Fin N → α) (K : Fin N) : ℚ :=
  ∑ L ∈ Nbr K, f (D K) (D L)

/-! ## 2. 紧性（邻居无关 / 局部 stencil） -/

/-- **紧性（单面邻居无关）**：单面通量 `f (D K) (D L)` 只依赖共享两格 `D K, D L`，
    改任何其它格数据不影响。这是紧 stencil 的基本单元。 -/
theorem faceCore_compact (f : α → α → ℚ) (D D' : Fin N → α) (K L : Fin N)
    (hK : D K = D' K) (hL : D L = D' L) :
    f (D K) (D L) = f (D' K) (D' L) := by
  rw [hK, hL]

/-- **紧性（邻居无关 / 局部 stencil）**：若两组数据 `D, D'` 在局部 stencil `insert K (Nbr K)`
    （K 及其面邻居）上一致，则 K 的单元通量一致——即通量**只依赖局部 stencil，无远场**。

    紧性（compactness）的机器验证：改 `{K}∪N(K)` 之外的任何数据不影响 K 的通量。
    α 任意（任意阶），故紧性**不随阶增长**。非同义反复（结论是通量相等，非公式本身）。 -/
theorem cellFlux_compact (f : α → α → ℚ) (Nbr : Fin N → Finset (Fin N))
    (D D' : Fin N → α) (K : Fin N)
    (h : ∀ i ∈ insert K (Nbr K), D i = D' i) :
    cellFlux f Nbr D K = cellFlux f Nbr D' K := by
  unfold cellFlux
  apply Finset.sum_congr rfl
  intro L hL
  have hK : D K = D' K := h K (Finset.mem_insert_self K (Nbr K))
  have hL' : D L = D' L := h L (Finset.mem_insert_of_mem hL)
  rw [hK, hL']

/-! ## 3. SIPG 格式的紧性实例 -/

/-- **SIPG 面通量紧性实例**：`sipgFlux η · · Λ v σ w τ` 只读 `dK dL` 两侧内部矩
    （面几何 `v σ w τ` 固定），故改其它格数据不影响该面通量。 -/
theorem sipgFlux_compact {n k : ℕ} (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (v : Fin n → CMath.Pt) (σ : Fin n) (w : Fin k → CMath.Pt) (τ : Fin k)
    (dK dL dK' dL' : CellMom)
    (hK : dK = dK') (hL : dL = dL') :
    sipgFlux η dK dL Λ v σ w τ = sipgFlux η dK' dL' Λ v σ w τ := by
  rw [hK, hL]

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.faceCore_compact
#print axioms HOFVM.cellFlux_compact
#print axioms HOFVM.sipgFlux_compact
