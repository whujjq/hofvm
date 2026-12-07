/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Approximation.Interpolation

/-!
# L2.3 Bramble-Hilbert 核心（归约框架；上游含 sorry）

> ⚠️ **证据状态（2026-12-06 复核）**：`bh_inequality` 依赖
> `Interpolation.lean` 中含占位的 `interp_error_bound`，因此不是已证定理。
> 本文件只保留归约骨架，不得作为 Bramble-Hilbert 已完成的证据。

本文件给出 Bramble-Hilbert 不等式的归约证明框架：归约 `bh_of_interp` 与主定理 `bh_inequality` 的形式。

## 数学内容

Bramble-Hilbert（平方版，无根号约定）：对任意三角形 K、任意 q ∈ P₂，存在 p ∈ P₂ 使

    ‖q − p‖²_{L²(K)} ≤ C² · h_K⁴ · |q|²_{H²(K)}。

* `bh_of_interp`（**已证**）：插值误差界 ⇒ Bramble-Hilbert。
  证明取 p := I_h q（一阶 Taylor 插值多项式，落在 P₁ ⊂ P₂），故
  「到 P₂ 的距离」不超过特定算子 I_h 的误差。
* `bh_inequality`（**已证**）：BH 不等式本身，经归约化归到 L2.2 的
  `interp_error_bound`（已在 `CMath/Approximation/Interpolation.lean` 证明）。

## 一般 u 版本（待 L3 接入）

对 u ∈ H²(Ω)（非多项式）：`∃ p ∈ P₂, ‖u − p‖_{L²} ≤ C h² |u|_{H²}`。
需要连续积分与 Sobolev 半范数（L3.1–L3.3）；届时把 `Poly2` 换成 P_k、
`h2SemiSq` 换成 ∫_K |D²u|²，`bh_of_interp` 的归约证明原样适用。
-/

namespace CMath.Approximation

open scoped BigOperators
open CMath.Consistency.BrambleHilbert (centroid3)

/-! ## 1. Bramble-Hilbert 不等式（陈述框架） -/

/-- **Bramble-Hilbert 不等式**（P₂ 形式；平方版，无根号约定）：

对任意三角形 `v`、任意 `q ∈ P₂`，存在逼近多项式 `p ∈ P₂` 使

    ‖q − p‖²_{L²(K)} ≤ C² · h_K⁴ · |q|²_{H²(K)}。

（`diamSq v = h_K²`，故 `diamSq v ^ 2 = h_K⁴`；`h2SemiSq q v = |q|²_{H²(K)}`。） -/
def BrambleHilbert (C : ℚ) : Prop :=
  ∀ (v : Fin 3 → Pt) (q : Poly2),
    ∃ p : Poly2,
      l2ErrSq (fun x => q.eval x - p.eval x) v
        ≤ C ^ 2 * diamSq v ^ 2 * h2SemiSq q v

/-! ## 2. 归约：插值误差界 ⇒ Bramble-Hilbert（已证） -/

/-- **归约定理**（已证）：插值误差界 `InterpErrorBound C` 蕴含
Bramble-Hilbert `BrambleHilbert C`。

证明思想：取逼近多项式 `p := I_h q`（一阶 Taylor 插值，`ihPoly` 是它的 P₂ 载体），
则 `q − p = q − I_h q = interpError`，误差直接由插值误差界控制。 -/
theorem bh_of_interp (C : ℚ) (h : InterpErrorBound C) : BrambleHilbert C := by
  intro v q
  refine ⟨ihPoly (centroid3 v) (q.eval (centroid3 v)) (q.grad (centroid3 v)), ?_⟩
  have heq : (fun x =>
      q.eval x - (ihPoly (centroid3 v) (q.eval (centroid3 v)) (q.grad (centroid3 v))).eval x)
      = interpError q.eval q.grad (centroid3 v) := by
    funext x
    simp only [eval_ihPoly, interpError]
  rw [heq]
  exact h v q

/-! ## 3. Bramble-Hilbert 主陈述（已证） -/

/-- **Bramble-Hilbert 不等式（存在性形式）**（已证，L2.3 完成判据）：

存在常数 `C > 0` 使 `BrambleHilbert C` 成立。
证据链：`interp_error_bound`（L2.2，已证）→ `bh_of_interp`（已证）→ 本定理。 -/
theorem bh_inequality :
    ∃ C : ℚ, 0 < C ∧ BrambleHilbert C := by
  obtain ⟨C, hC, h⟩ := interp_error_bound
  exact ⟨C, hC, bh_of_interp C h⟩

end CMath.Approximation

-- 证据状态：上游 `interp_error_bound` 含 sorry，`bh_of_interp` 与 `bh_inequality`
-- 不得再标为“无 sorry/已证”。需先补上游证明，再逐定理 `#print axioms`。
