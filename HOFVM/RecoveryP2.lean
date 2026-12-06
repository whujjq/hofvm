/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.Recovery
import CMath.Geometry.Planar
import Mathlib.Data.Fin.VecNotation

/-!
# 对偶基存在性（unisolvency）：P_2 具体实例（任意阶的试金石）

路线图子目标 1.1 推广：对**二次（P_2，6 节点）**构造 Lagrange 对偶基并证 unisolvency。
P_2 是"任意高阶"的试金石——若 P_2 的对偶基构造/证明闭合，一般 P_k 的套路即定。

## P_2 对偶基（参考三角形）

节点 `nodes` = 3 顶点 `{(0,0),(1,0),(0,1)}` + 3 边中点 `{(1/2,0),(1/2,1/2),(0,1/2)}`。
重心坐标 `λ₀=1−x₀−x₁, λ₁=x₀, λ₂=x₁`。标准 P_2 形状函数（Lagrange 对偶基）：
`ℓ = {λ₀(2λ₀−1), λ₁(2λ₁−1), λ₂(2λ₂−1), 4λ₀λ₁, 4λ₁λ₂, 4λ₂λ₀}`，
满足 `ℓ_j(node_i) = δ_ij`（已数值验证）。

## 主结果

* `p2_dual : DualBasis p2ell p2nodes`——对偶性机器验证（36 例计算）。
* `p2_reproduction`——具体 P_2 reproduction：任意二次场由 6 节点点值精确恢复。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/RecoveryP2.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

open CMath

/-! ## 1. P_2 节点与 Lagrange 对偶基 -/

/-- P_2 节点：3 顶点 + 3 边中点（参考三角形，unisolvent for P_2）。 -/
def p2nodes : Fin 6 → Pt :=
  ![![0, 0], ![1, 0], ![0, 1], ![((1:ℚ)/2), 0], ![((1:ℚ)/2), ((1:ℚ)/2)], ![0, ((1:ℚ)/2)]]

/-- P_2 Lagrange 对偶基（标准形状函数）：
    `ℓ = {λ₀(2λ₀−1), λ₁(2λ₁−1), λ₂(2λ₂−1), 4λ₀λ₁, 4λ₁λ₂, 4λ₂λ₀}`，`λ₀=1−x₀−x₁, λ₁=x₀, λ₂=x₁`。 -/
def p2ell : Fin 6 → (Pt → ℚ) :=
  ![fun x => (1 - x 0 - x 1) * (1 - 2 * x 0 - 2 * x 1),
    fun x => x 0 * (2 * x 0 - 1),
    fun x => x 1 * (2 * x 1 - 1),
    fun x => 4 * (1 - x 0 - x 1) * x 0,
    fun x => 4 * x 0 * x 1,
    fun x => 4 * x 1 * (1 - x 0 - x 1)]

/-! ## 2. 对偶性（unisolvency）机器验证 -/

/-- **P_2 对偶性（unisolvency）**：`ℓ_j(node_i) = δ_ij`，36 例直接计算。 -/
theorem p2_dual : DualBasis p2ell p2nodes := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [p2ell, p2nodes] <;> norm_num

/-! ## 3. 具体 P_2 reproduction -/

/-- **P_2 reproduction（具体，非条件性）**：任意二次场 `q = ∑_{j<6} c_j·ℓ_j`
    由 6 节点点值 `interp p2ell (nodal q p2nodes)` 精确恢复 = q。
    由 `reproduction` + `p2_dual` 直接得出。 -/
theorem p2_reproduction (q : Pt → ℚ) (c : Fin 6 → ℚ)
    (hq : ∀ x, q x = ∑ j : Fin 6, c j * p2ell j x) :
    interp p2ell (nodal q p2nodes) = q :=
  reproduction p2nodes p2ell p2_dual q c hq

/-- **P_2 系数-点值对偶**：对偶基下 P_2 场的节点点值 = 系数。 -/
theorem p2_nodal_eq_coeff (c : Fin 6 → ℚ) (i : Fin 6) :
    (∑ j : Fin 6, c j * p2ell j (p2nodes i)) = c i :=
  nodal_eq_coeff p2nodes p2ell p2_dual c i

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.p2_dual
#print axioms HOFVM.p2_reproduction
