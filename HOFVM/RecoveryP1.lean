/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.Recovery
import CMath.Geometry.Planar
import Mathlib.Data.Fin.VecNotation

/-!
# 对偶基存在性（unisolvency）：P_1 具体实例

路线图子目标 1.1 的剩余硬存在步：对**具体节点集**构造 Lagrange 对偶基 `ℓ` 并证
`ℓ_j(node_i) = δ_ij`（unisolvency）。`Recovery.lean` 的 `reproduction` 把 reproduction
归约到这个对偶性；本文件对 P_1（线性，3 节点）**显式构造**对偶基并机器验证对偶性，
使 `reproduction` 落到具体（不再条件性）。

## P_1 对偶基

节点 `nodes = {(0,0), (1,0), (0,1)}`（非共线，unisolvent for P_1）。
Lagrange 基 `ℓ = {1−x₀−x₁, x₀, x₁}`，满足 `ℓ_j(node_i) = δ_ij`：
`ℓ_0(0,0)=1, ℓ_0(1,0)=0, ℓ_0(0,1)=0; ℓ_1 = x₀; ℓ_2 = x₁`。

## 主结果

* `p1_dual : DualBasis p1ell p1nodes`——对偶性机器验证（9 例计算）。
* `p1_reproduction`——具体 P_1 reproduction：任意线性场由 3 点值精确恢复。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/RecoveryP1.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

open CMath

/-! ## 1. P_1 节点与 Lagrange 对偶基 -/

/-- P_1 节点：{(0,0), (1,0), (0,1)}（3 非共线点，P_1 unisolvent）。 -/
def p1nodes : Fin 3 → Pt := ![![0, 0], ![1, 0], ![0, 1]]

/-- P_1 Lagrange 对偶基：`ℓ = {1−x₀−x₁, x₀, x₁}`。 -/
def p1ell : Fin 3 → (Pt → ℚ) :=
  ![fun x => 1 - x 0 - x 1, fun x => x 0, fun x => x 1]

/-! ## 2. 对偶性（unisolvency）机器验证 -/

/-- **P_1 对偶性（unisolvency）**：`ℓ_j(node_i) = δ_ij`，9 例直接计算。 -/
theorem p1_dual : DualBasis p1ell p1nodes := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [p1ell, p1nodes]

/-! ## 3. 具体 P_1 reproduction -/

/-- **P_1 reproduction（具体，非条件性）**：任意线性场 `q = c₀·ℓ₀ + c₁·ℓ₁ + c₂·ℓ₂`
    由 3 节点点值 `interp p1ell (nodal q p1nodes)` 精确恢复 = q。
    由 `reproduction` + `p1_dual` 直接得出。 -/
theorem p1_reproduction (q : Pt → ℚ) (c : Fin 3 → ℚ)
    (hq : ∀ x, q x = ∑ j : Fin 3, c j * p1ell j x) :
    interp p1ell (nodal q p1nodes) = q :=
  reproduction p1nodes p1ell p1_dual q c hq

/-- **P_1 系数-点值对偶**：对偶基下 P_1 场的节点点值 = 系数。 -/
theorem p1_nodal_eq_coeff (c : Fin 3 → ℚ) (i : Fin 3) :
    (∑ j : Fin 3, c j * p1ell j (p1nodes i)) = c i :=
  nodal_eq_coeff p1nodes p1ell p1_dual c i

/-- **P_1 线性场重现**：线性场 `q(x) = a + b₀x₀ + b₁x₁` 由 3 点值精确插值恢复。 -/
theorem p1_reproduction_linear (a b₀ b₁ : ℚ) :
    interp p1ell (nodal (fun x => a + b₀ * x 0 + b₁ * x 1) p1nodes)
      = (fun x => a + b₀ * x 0 + b₁ * x 1) :=
  p1_reproduction (fun x => a + b₀ * x 0 + b₁ * x 1) ![a, a + b₀, a + b₁] (by
    intro x
    have hsum : (∑ j : Fin 3, ![a, a + b₀, a + b₁] j * p1ell j x)
        = a * (1 - x 0 - x 1) + (a + b₀) * x 0 + (a + b₁) * x 1 := by
      simp [Fin.sum_univ_three, p1ell]
    rw [hsum]
    ring)

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.p1_dual
#print axioms HOFVM.p1_reproduction
#print axioms HOFVM.p1_reproduction_linear
