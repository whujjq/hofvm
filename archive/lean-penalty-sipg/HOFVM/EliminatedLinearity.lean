/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.RecoveredErrorEquation

/-!
# 消元通量的线性性（Gemini §8.2 主链对接）

证明 `elimIntegratedFlux` 的零、加法与数乘线性，从而得到具体
`LinearFlux`。这使 `assembledMatrix_mulVec` 可以直接用于路线 A 的真实通量，
不再需要把线性性留在抽象接口假设中。
-/

namespace HOFVM

open CMath Matrix

variable {C N : ℕ}

/-- 零数据给出零消元通量。 -/
theorem elimIntegratedFlux_zero (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (K L : Fin C) :
    elimIntegratedFlux η Λ v σ w τ R 0 K L = 0 := by
  simp only [elimIntegratedFlux, integratedSipgFlux, elimMom, Matrix.mulVec_zero,
    gradAvg, reconstructAvg, CMath.CellMatrix.matvec, dot,
    Pi.zero_apply, Pi.add_apply, Pi.div_apply, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero,
    Finset.sum_const_zero, Fin.sum_univ_two, Pi.ofNat_apply, add_zero, sub_zero, neg_zero]
  ring

/-- 消元通量对全局数据满足加法线性。 -/
theorem elimIntegratedFlux_add (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u u' : Fin N → ℚ) (K L : Fin C) :
    elimIntegratedFlux η Λ v σ w τ R (u + u') K L =
      elimIntegratedFlux η Λ v σ w τ R u K L + elimIntegratedFlux η Λ v σ w τ R u' K L := by
  simp only [elimIntegratedFlux, integratedSipgFlux, elimMom, Matrix.mulVec_add,
    gradAvg, reconstructAvg, CMath.CellMatrix.matvec, dot,
    Pi.add_apply, Pi.div_apply, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, add_mul,
    Finset.sum_add_distrib, Fin.sum_univ_two, Pi.ofNat_apply]
  ring

/-- 消元通量对全局数据满足数乘线性。 -/
theorem elimIntegratedFlux_smul (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (c : ℚ) (u : Fin N → ℚ) (K L : Fin C) :
    elimIntegratedFlux η Λ v σ w τ R (c • u) K L =
      c * elimIntegratedFlux η Λ v σ w τ R u K L := by
  simp only [elimIntegratedFlux, integratedSipgFlux, elimMom, Matrix.mulVec_smul,
    gradAvg, reconstructAvg, CMath.CellMatrix.matvec, dot,
    Pi.smul_apply, Pi.add_apply, Pi.div_apply, Pi.neg_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, add_mul,
    Finset.mul_sum, Fin.sum_univ_two, Pi.ofNat_apply, mul_assoc]
  ring

/-- 具体路线 A 通量满足 `LinearFlux`，可直接交给真实装配矩阵与误差方程。 -/
theorem elimIntegratedFlux_linear (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) :
    LinearFlux (elimIntegratedFlux η Λ v σ w τ R) := by
  refine ⟨?_, ?_, ?_⟩
  · exact elimIntegratedFlux_zero η Λ v σ w τ R
  · exact elimIntegratedFlux_add η Λ v σ w τ R
  · exact elimIntegratedFlux_smul η Λ v σ w τ R

end HOFVM

#print axioms HOFVM.elimIntegratedFlux_zero
#print axioms HOFVM.elimIntegratedFlux_add
#print axioms HOFVM.elimIntegratedFlux_smul
#print axioms HOFVM.elimIntegratedFlux_linear
