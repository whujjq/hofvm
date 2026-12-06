/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.EliminatedAssembly

/-!
# 恢复消元算子的实际误差方程（L1.5 第一步）

本文件只陈述能由装配定义直接证明的事实：误差方程来自真实 `F ∘ C` 装配，
不是把 `hcoer` / `hconsist` 当作 binder 的条件模板。

* `assembledMatrix`：由局部通量的单位向量响应形成的真实装配矩阵；
* `assembledMatrix_mulVec`：在线性通量假设下，矩阵作用就是逐单元通量和；
* `recovered_error_equation`：`A (u - u_h) = A u - f`，右端是实际截断残差。

稳定性常数和一致性界仍需从该具体算子进一步推导；本文件不声称已经完成。
-/

namespace HOFVM

open CMath Matrix

variable {C N : ℕ}

/-- 局部通量对全局数据的线性性。 -/
def LinearFlux (F : (Fin N → ℚ) → Fin C → Fin C → ℚ) : Prop :=
  (∀ K L, F 0 K L = 0) ∧
  (∀ u v K L, F (u + v) K L = F u K L + F v K L) ∧
  (∀ c u K L, F (c • u) K L = c * F u K L)

/-- 真实恢复消元装配矩阵：`A_Kj = Σ_L F(e_j)_{K,L}`。 -/
def assembledMatrix (F : (Fin N → ℚ) → Fin C → Fin C → ℚ)
    (nbr : Fin C → Finset (Fin C)) : Matrix (Fin C) (Fin N) ℚ :=
  fun K j => assemblyCoefficient F nbr K j

/-- 矩阵作用就是实际的逐单元通量和。 -/
theorem assembledMatrix_mulVec (F : (Fin N → ℚ) → Fin C → Fin C → ℚ)
    (nbr : Fin C → Finset (Fin C)) (hF : LinearFlux F) (u : Fin N → ℚ) (K : Fin C) :
    (assembledMatrix F nbr).mulVec u K = assembledRow F nbr u K := by
  unfold assembledMatrix assemblyCoefficient Matrix.mulVec dotProduct assembledRow
  simp only [mul_comm]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  symm
  let T : (Fin N → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun u => F u K L
      map_add' := fun x y => hF.2.1 x y K L
      map_smul' := fun c x => hF.2.2 c x K L }
  have hu : u = ∑ j : Fin N, u j • Pi.single j 1 := by
    funext i
    simp [Pi.single_apply]
  calc
    F u K L = T u := rfl
    _ = T (∑ j : Fin N, u j • Pi.single j 1) := congrArg T hu
    _ = ∑ j : Fin N, T (u j • Pi.single j 1) := by rw [map_sum]
    _ = ∑ j : Fin N, u j * F (Pi.single j 1) K L := by
      apply Finset.sum_congr rfl
      intro j _
      simp [T]

/-- 实际截断残差：精确数据经同一消元算子作用后与源项之差。 -/
def truncationResidual {R : Type*} [Ring R] {C N : ℕ} (A : Matrix (Fin C) (Fin N) R)
    (uExact : Fin N → R) (rhs : Fin C → R) : Fin C → R := A *ᵥ uExact - rhs

/-- **实际误差方程**：误差满足 `A e = truncationResidual`，没有额外强制性/一致性假设。 -/
theorem recovered_error_equation {R : Type*} [Ring R] {C N : ℕ} (A : Matrix (Fin C) (Fin N) R)
    (uExact u_h : Fin N → R) (rhs : Fin C → R) (hh : A *ᵥ u_h = rhs) :
    A *ᵥ (uExact - u_h) = truncationResidual A uExact rhs := by
  unfold truncationResidual
  rw [Matrix.mulVec_sub, hh]

/-- 可逆时的误差表示：稳定性就是估计真实装配矩阵逆，而不是另设抽象强制性。 -/
theorem error_eq_inv_residual {R : Type*} [Field R] {C : ℕ} (A : Matrix (Fin C) (Fin C) R)
    (uExact u_h rhs : Fin C → R) (hh : A *ᵥ u_h = rhs) (hU : IsUnit A.det) :
    uExact - u_h = A⁻¹ *ᵥ truncationResidual A uExact rhs := by
  have he := recovered_error_equation A uExact u_h rhs hh
  have hleft : A⁻¹ *ᵥ (A *ᵥ (uExact - u_h)) = uExact - u_h := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hU, Matrix.one_mulVec]
  calc
    uExact - u_h = A⁻¹ *ᵥ (A *ᵥ (uExact - u_h)) := hleft.symm
    _ = A⁻¹ *ᵥ truncationResidual A uExact rhs := by rw [he]

end HOFVM

#print axioms HOFVM.recovered_error_equation
#print axioms HOFVM.assembledMatrix_mulVec
#print axioms HOFVM.error_eq_inv_residual
