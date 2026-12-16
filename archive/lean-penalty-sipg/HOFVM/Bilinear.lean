/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.Basic

/-!
# M3.1：SIPG 对称双线性型（真对称性）

定理树 `docs/theorem-tree.md` 层 3 节点 M3.1。

SIPG 的面能量贡献是**对称**双线性型：

  `a_σ(d,e) = -{{Λ∇p}}·n_σ * [q]  -  {{Λ∇q}}·n_σ * [p]  +  η * [p] * [q]`

注意关键：梯度项必须**两个交叉项**（`-{{Λ∇p}}·n*[q]` 与 `-{{Λ∇q}}·n*[p]`）都在，
对称性才成立。单个"通量×测试跳"配对不对称——先前草稿只写一项是**错的**（已纠正）。

`sipgA_symm`：交换状态矩 `d` 与测试矩 `e`，值不变（`a_σ(d,e) = a_σ(e,d)`），
由 `+`/`*` 的交换性 + 两个交叉项互换给出。这是 SPD 装配 `A = Aᵀ` 的代数内核。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/Bilinear.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

open CMath

/-! ## 1. 重构差（跳）与平均梯度 -/

/-- 重构值在共享面中点的**跳** `[p] = p_K(mid_σ) - p_L(mid_τ)`。 -/
def jump (dK dL : CellMom) {n k : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin k → Pt) (τ : Fin k) : ℚ :=
  reconstruct dK v (cellMid v σ) - reconstruct dL w (cellMid w τ)

/-- 两单元重构梯度（Λ 加权）的**平均** `{{Λ∇p}} = (Λ∇p_K + Λ∇p_L)/2`。 -/
def avgGrad (dK dL : CellMom) (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) : Pt :=
  (CMath.CellMatrix.matvec Λ (gradP dK v (cellMid v σ))
    + CMath.CellMatrix.matvec Λ (gradP dL w (cellMid w τ))) / 2

/-! ## 2. 对称双线性型（共享面能量贡献） -/

/-- **SIPG 共享面双线性型**（状态矩 `d`、测试矩 `e`，各含 K/L 两侧）：

    `a_σ = -{{Λ∇p}}·n_σ * [q]  -  {{Λ∇q}}·n_σ * [p]  +  η * [p] * [q]`（n_σ = nstar v σ）。

    两个交叉梯度项 + 对称罚项，故对 `d↔e` 对称（`sipgA_symm`）。 -/
def sipgA (η : ℚ) (dK dL eK eL : CellMom) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) : ℚ :=
  -(dot (avgGrad dK dL Λ v σ w τ) (nstar v σ)) * jump eK eL v σ w τ
    + -(dot (avgGrad eK eL Λ v σ w τ) (nstar v σ)) * jump dK dL v σ w τ
    + η * jump dK dL v σ w τ * jump eK eL v σ w τ

/-! ## 3. 对称性（真定理） -/

/-- **对称性**：`a_σ(d,e) = a_σ(e,d)`（交换状态矩与测试矩，值不变）。

    论证：`a_σ(d,e)` 与 `a_σ(e,d)` 都是「两个交叉梯度项之和 + `η[p][q]`」，
    两个交叉项在交换下互换（`+` 交换），罚项 `η[p][q] = η[q][p]`（`*` 交换），
    故整体不变。证明把 `sipgA` 展开为原子 `g_d·n`、`g_e·n`、`[p]`、`[q]` 后 `ring`。 -/
theorem sipgA_symm (η : ℚ) (dK dL eK eL : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) :
    sipgA η dK dL eK eL Λ v σ w τ = sipgA η eK eL dK dL Λ v σ w τ := by
  unfold sipgA
  ring

/-- **罚项对称**：`η * [p] * [q] = η * [q] * [p]`。 -/
theorem sipgA_jump_symm (η : ℚ) (dK dL eK eL : CellMom)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) :
    η * jump dK dL v σ w τ * jump eK eL v σ w τ
      = η * jump eK eL v σ w τ * jump dK dL v σ w τ := by
  ring

/-! ## 4. 二次场下罚项消失（与通量精度衔接） -/

/-- 二次场 + 精确矩 ⇒ 共享面跳为 0（两侧重构在中点都 = `quad` 真值）。 -/
theorem jump_zero_quadratic (c : ℚ) (g : Pt) (H : HessMom) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hm : cellMid w τ = cellMid v σ) :
    jump (quadData c g H (barycenter v)) (quadData c g H (barycenter w)) v σ w τ = 0 := by
  unfold jump
  rw [reconstruct_exact_quadratic c g H v (cellMid v σ),
      reconstruct_exact_quadratic c g H w (cellMid w τ)]
  rw [hm]
  ring

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.sipgA_symm
#print axioms HOFVM.jump_zero_quadratic
