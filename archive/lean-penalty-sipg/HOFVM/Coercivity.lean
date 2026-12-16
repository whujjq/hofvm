/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.Bilinear

/-!
# M3.2：SIPG 面型的强制归约（罚项控制跳 + Young 控制交叉项）

定理树 `docs/theorem-tree.md` 层 3 节点 M3.2。

**诚实边界**：完整的 SIPG 强制性 `c·|v|²_{1,h} ≤ a_h(v,v)` 还需把「面梯度项」吸收到
「体梯度能量」，那一步依赖**范数等价**（重构梯度 L² 范数 ↔ 离散差分半范）与
**离散 Poincaré**（层 5 离散分析）。本文件**不声称**强制性已证。

本文件证的是**代数归约核心**（把 `hcoer` 从"任意 binder"推进到"只差范数等价一个明确输入"）：

1. **二次型分解**：自配对 `a_σ(d,d) = -2·X·J + η·J²`，`X = {{Λ∇p}}·n_σ`、`J = [p]`。
2. **罚项下界（完美平方，Sharp）**：`a_σ(d,d) ≥ (η/2)·J² - (2/η)·X²`（η>0）。
   差恰为 `(η/2)·(J - 2X/η)² ≥ 0`。罚项 `η J²` 控制跳 `J`，代价是残余面梯度项 `(2/η)X²`。
3. **归约定理**：若面梯度项被「体梯度 + η」控制（`hgrad_ctrl`，范数等价的合成），
   则 `a_σ(d,d) ≥ (η/2 - 2C_grad)·J² - (2/η)·C_grad`。η 足够大（`η² > 4·C_grad`）时
   罚项主导，得离散强制。

`sipgA_coercivity_reduction` 把强制性归约到一个**明确命名的输入** `hgrad_ctrl`，
而非藏成任意假设。`hgrad_ctrl` 的证明属层 5，尚未提供——**不掩饰**。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/Coercivity.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

open CMath

/-! ## 1. 自配对二次型分解 -/

/-- **自配对二次型**：`a_σ(d,d) = -2·X·J + η·J²`（`X = {{Λ∇p}}·n_σ`、`J = [p]`）。

    两个交叉梯度项在自配对下相等（`e=d`），故合并为 `-2 X J`。 -/
theorem sipgA_self_eq (η : ℚ) (dK dL : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) :
    sipgA η dK dL dK dL Λ v σ w τ
      = -2 * (dot (avgGrad dK dL Λ v σ w τ) (nstar v σ)) * jump dK dL v σ w τ
          + η * jump dK dL v σ w τ * jump dK dL v σ w τ := by
  unfold sipgA
  ring

/-! ## 2. 罚项下界（完美平方，Sharp） -/

/-- **罚项下界（Young / 完美平方）**：η > 0 时

    `a_σ(d,d) ≥ (η/2)·[p]² - (2/η)·({{Λ∇p}}·n_σ)²`。

    差恰为 `(η/2)·(J - 2X/η)² ≥ 0`（完美平方，Sharp）。罚项控制跳，残余面梯度项待吸收。 -/
theorem sipgA_self_lower (η : ℚ) (dK dL : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hη : 0 < η) :
    (η / 2) * jump dK dL v σ w τ ^ 2
      - (2 / η) * (dot (avgGrad dK dL Λ v σ w τ) (nstar v σ)) ^ 2
      ≤ sipgA η dK dL dK dL Λ v σ w τ := by
  rw [sipgA_self_eq]
  have hsq : 0 ≤ (η * jump dK dL v σ w τ - 2 * dot (avgGrad dK dL Λ v σ w τ) (nstar v σ)) ^ 2 :=
    sq_nonneg _
  field_simp
  nlinarith [hsq, le_of_lt hη,
    sq_nonneg (η * jump dK dL v σ w τ - 2 * dot (avgGrad dK dL Λ v σ w τ) (nstar v σ))]

/-! ## 3. 归约：强制性所需输入 -/

/-- **强制性归约**（诚实标注）：若「面梯度项被体梯度 + η 控制」——
`hgrad_ctrl : ({{Λ∇p}}·n_σ)² ≤ C_grad·(η·[p]² + 1)`（范数等价 + 离散 Poincaré 的合成）——
则自配对二次型满足

    `a_σ(d,d) ≥ (η/2 - 2·C_grad)·[p]² - (2/η)·C_grad`。

    η 足够大（`η/2 > 2·C_grad`）时罚项主导，得离散强制。

    **本引理是归约**：把强制性 `hcoer` 归约到一个明确命名的输入 `hgrad_ctrl`，
    不藏成任意假设。`hgrad_ctrl` 的证明属层 5 离散分析，尚未提供。 -/
theorem sipgA_coercivity_reduction (η C_grad : ℚ) (dK dL : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hη : 0 < η) (hC : 0 ≤ C_grad)
    (hgrad_ctrl : (dot (avgGrad dK dL Λ v σ w τ) (nstar v σ)) ^ 2
      ≤ C_grad * (η * jump dK dL v σ w τ ^ 2 + 1)) :
    (η / 2 - 2 * C_grad) * jump dK dL v σ w τ ^ 2 - (2 / η) * C_grad
      ≤ sipgA η dK dL dK dL Λ v σ w τ := by
  set X := dot (avgGrad dK dL Λ v σ w τ) (nstar v σ) with hX
  set J := jump dK dL v σ w τ with hJ
  have hX2 : X ^ 2 ≤ C_grad * (η * J ^ 2 + 1) := by
    rw [hX, hJ]; exact hgrad_ctrl
  have h1 := sipgA_self_lower η dK dL Λ v σ w τ hη
  -- (2/η)·X² ≤ (2/η)·C_grad·(η J² + 1) = 2 C_grad J² + (2/η) C_grad
  have hmul : (2 / η) * X ^ 2 ≤ (2 / η) * (C_grad * (η * J ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left hX2 (div_nonneg (by norm_num) (le_of_lt hη))
  have hexp : (2 / η) * (C_grad * (η * J ^ 2 + 1)) = 2 * C_grad * J ^ 2 + (2 / η) * C_grad := by
    field_simp [ne_of_gt hη]
  have hchain : (η / 2) * J ^ 2 - (2 * C_grad * J ^ 2 + (2 / η) * C_grad)
      ≤ (η / 2) * J ^ 2 - (2 / η) * X ^ 2 := by
    nlinarith [hmul, hexp, le_of_lt hη]
  have hrearr : (η / 2 - 2 * C_grad) * J ^ 2 - (2 / η) * C_grad
      = (η / 2) * J ^ 2 - (2 * C_grad * J ^ 2 + (2 / η) * C_grad) := by
    ring
  rw [hrearr]
  exact le_trans hchain h1

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.sipgA_self_eq
#print axioms HOFVM.sipgA_self_lower
#print axioms HOFVM.sipgA_coercivity_reduction
