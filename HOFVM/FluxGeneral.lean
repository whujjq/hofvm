/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.Planar
import CMath.Geometry.PolygonCell
import CMath.Scheme.CellMatrix
import HOFVM.Basic

/-!
# 阶无关的核心：任意高阶 SIPG 通量的守恒与对称

定理树 `docs/theorem-tree.md` §三「任意高阶推进路线」。

**核心事实**：SIPG 单值面通量的**守恒**与**对称**是**阶无关**的——它们只依赖
「平均梯度（交换对称）+ 跳（交换反对称）+ 法向反转」这三条结构，
与重构是二次、三次还是任意 P_k **无关**。故本文件把通量**参数化为任意重构函数**，
证明守恒与对称对**任意**重构成立。这直接交付「任意高阶 FVM 格式守恒」的机器证明。

设两个单元 K、L 共享面，`pK pL : ℚ` 是各自重构在面中点的取值，
`gK gL : Pt` 是各自重构梯度，`nσ` 是 K 的外法向（L 侧为 `-nσ`）。

**一般面通量**：
`faceFlux η Λ pK pL gK gL nσ = -{{Λ∇p}}·nσ + η·[p]`，
`{{Λ∇p}} = (ΛgK + ΛgL)/2`（平均）、`[p] = pK - pL`（跳）。

## 主结果

* `faceFlux_conservation`：`F̂(K,L) + F̂(L,K) = 0`，对**任意** `pK pL gK gL`。
* `faceBilin_symm`：一般对称双线性型 `a_σ(d,e) = a_σ(e,d)`。
* `faceFlux_eq_quad`：二次特例 `sipgFlux` 是 `faceFlux` 的实例（衔接 `HOFVM/Basic.lean`）。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/FluxGeneral.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

open CMath

/-! ## 1. 一般面通量（任意重构） -/

/-- **一般 SIPG 面通量**（任意重构）：

    `F̂ = -{{Λ∇p}}·nσ + η·[p]`，`{{Λ∇p}} = (ΛgK + ΛgL)/2`、`[p] = pK - pL`。

    `pK pL` 是两单元重构在面中点的取值，`gK gL` 是重构梯度，`nσ` 是 K 外法向。
    **重构的具体形式（几次多项式）不进入此定义**——故对任意阶一致。 -/
def faceFlux (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ) (pK pL : ℚ) (gK gL nσ : Pt) : ℚ :=
  -(dot ((CMath.CellMatrix.matvec Λ gK + CMath.CellMatrix.matvec Λ gL) / 2) nσ)
    + η * (pK - pL)

/-! ## 2. 阶无关守恒（真定理） -/

/-- **一般守恒**（阶无关）：交换两侧、法向取反，通量取反 ⇒ 两侧抵消。

    `F̂(K,L) + F̂(L,K) = 0`，对**任意** `pK pL gK gL`（任意阶重构）。
    论证：平均梯度交换对称（`(ΛgK+ΛgL)/2 = (ΛgL+ΛgK)/2`）、法向反转（`nσ → -nσ`）
    使梯度项取反；跳交换反对称（`[p] → -[p]`）使罚项取反；两项各自抵消。 -/
theorem faceFlux_conservation (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (pK pL : ℚ) (gK gL nσ : Pt) :
    faceFlux η Λ pK pL gK gL nσ + faceFlux η Λ pL pK gL gK (-nσ) = 0 := by
  unfold faceFlux
  simp only [dot, Pi.add_apply, Pi.div_apply, Pi.neg_apply]
  ring

/-- **反对称**：交换两侧 + 法向取反 ⇒ 通量取反（守恒的等价形式）。 -/
theorem faceFlux_antisymm (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (pK pL : ℚ) (gK gL nσ : Pt) :
    faceFlux η Λ pL pK gL gK (-nσ) = -faceFlux η Λ pK pL gK gL nσ := by
  have h := faceFlux_conservation η Λ pK pL gK gL nσ
  linarith

/-! ## 3. 一般对称双线性型（阶无关） -/

/-- **一般 SIPG 面双线性型**（状态 `d`、测试 `e`，任意重构）：

    `a_σ = -{{Λ∇p}}·nσ·[q] - {{Λ∇q}}·nσ·[p] + η·[p]·[q]`。

    `p` 由状态重构值/梯度 `(pK,pL,gK,gL)`，`q` 由测试 `(qK,qL,hK,hL)`。 -/
def faceBilin (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (pK pL qK qL : ℚ) (gK gL hK hL nσ : Pt) : ℚ :=
  -(dot ((CMath.CellMatrix.matvec Λ gK + CMath.CellMatrix.matvec Λ gL) / 2) nσ) * (qK - qL)
    + -(dot ((CMath.CellMatrix.matvec Λ hK + CMath.CellMatrix.matvec Λ hL) / 2) nσ) * (pK - pL)
    + η * (pK - pL) * (qK - qL)

/-- **一般对称性**（阶无关）：`a_σ(d,e) = a_σ(e,d)`，任意重构。 -/
theorem faceBilin_symm (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (pK pL qK qL : ℚ) (gK gL hK hL nσ : Pt) :
    faceBilin η Λ pK pL qK qL gK gL hK hL nσ
      = faceBilin η Λ qK qL pK pL hK hL gK gL nσ := by
  unfold faceBilin
  ring

/-! ## 4. 二次特例衔接（与 HOFVM/Basic.lean 的 sipgFlux 一致） -/

/-- 二次特例衔接：`HOFVM/Basic.lean` 的 `sipgFlux` 恰是 `faceFlux` 的实例
    （取 `pK = reconstruct dK mid`、`gK = gradP dK mid`）。
    故 `faceFlux_conservation` 立即给出二次格式的守恒（与 `sipgFlux_conservation` 一致）。
    这说明：**守恒是通量结构的性质，与阶无关**。 -/
theorem faceFlux_eq_sipgFlux (η : ℚ) (dK dL : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) :
    faceFlux η Λ
      (reconstruct dK v (cellMid v σ)) (reconstruct dL w (cellMid w τ))
      (gradP dK v (cellMid v σ)) (gradP dL w (cellMid w τ))
      (nstar v σ)
      = sipgFlux η dK dL Λ v σ w τ :=
  rfl

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.faceFlux_conservation
#print axioms HOFVM.faceBilin_symm
