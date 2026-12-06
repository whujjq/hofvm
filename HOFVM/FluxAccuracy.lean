/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.Basic

/-!
# M2：通量精度（二次场 → SIPG 通量精确）

定理树 `docs/theorem-tree.md` 层 2 的节点 M2.1。

从 `reconstruct_exact_quadratic` / `gradP_exact_quadratic`（reproduction）推导**通量级精确性**：

> 若 `u` 是二次多项式场，且两个单元各自携带精确矩（`quadData`），则单值 SIPG 通量
> `sipgFlux` 等于精确面通量 `exactFlux`（`-(Λ∇u(mid)·N*)`）。

这是"高阶一致性"的代数内核：二次场下截断残差 `R_σ = F̂_σ − F̂_σ^*` 恒为 0，
光滑场下 `R_σ = O(h³)`（由 Taylor 展开 + 矩恢复精度，属层 5 连续分析）。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/FluxAccuracy.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

open CMath

/-- 精确面通量：`F^*_σ = -(Λ∇u(mid_σ)·N*_σ)`，真解梯度 `g` 代入同一公式。 -/
def exactFlux (g : Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : ℚ :=
  -(dot (CMath.CellMatrix.matvec Λ g) (nstar v σ))

/-- **通量精确性**（二次场）：二次多项式场 + 两侧精确矩 ⇒ SIPG 通量 = 精确面通量。

    论证：reproduction 使 `∇p_K(mid) = ∇u(mid)`、`∇p_L(mid) = ∇u(mid)`（`hm` 对齐中点）、
    `p_K(mid) = p_L(mid) = u(mid)`；于是平均梯度 `= ∇u(mid)`、跳 `= 0`，
    罚项消失，通量退化为精确面通量。 -/
theorem sipgFlux_exact_quadratic (η : ℚ) (c : ℚ) (g : Pt) (H : HessMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hm : cellMid w τ = cellMid v σ) :
    sipgFlux η (quadData c g H (barycenter v)) (quadData c g H (barycenter w)) Λ v σ w τ
      = exactFlux (quadGrad g H (cellMid v σ)) Λ v σ := by
  unfold sipgFlux exactFlux
  -- reproduction：把两侧的 gradP / reconstruct 换成真解梯度 / 真解值
  rw [gradP_exact_quadratic c g H v (cellMid v σ),
      gradP_exact_quadratic c g H w (cellMid w τ),
      reconstruct_exact_quadratic c g H v (cellMid v σ),
      reconstruct_exact_quadratic c g H w (cellMid w τ)]
  -- 对齐中点：把 L 侧中点换成 K 侧（共享边）
  rw [hm]
  -- 跳项消零：u(mid) - u(mid) = 0
  have hj : η * (quad c g H (cellMid v σ) - quad c g H (cellMid v σ)) = 0 := by
    ring
  rw [hj]
  -- 平均梯度 (A+A)/2 = A（norm_num 归约点wise 常数 2 后闭合）
  simp only [dot, Pi.add_apply, Pi.div_apply, add_zero]
  norm_num

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.sipgFlux_exact_quadratic
