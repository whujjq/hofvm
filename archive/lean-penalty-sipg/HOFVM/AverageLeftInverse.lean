/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.AvgReconstruction
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# 超定单元平均采样的最小二乘左逆（L1.3）

采样数 `M` 可大于系数数 `N`：设计矩阵 `A : Matrix (Fin M) (Fin N) ℚ`。
本文件不把"存在左逆"当作假设，而是建立：

1. 平均采样在多项式张成空间单射 ⇔ `A.mulVec` 核平凡（满列秩）；
2. 在 ℚ 上，`ker (AᵀA) = ker A`，故满列秩 ⇔ `IsUnit (AᵀA).det`；
3. 最小二乘矩阵 `(AᵀA)⁻¹Aᵀ` 确为左逆；
4. 因而从超定平均采样精确恢复系数，以及 P2 的梯度和 Hessian 矩。
-/

namespace HOFVM

open CMath Matrix

variable {X : Type} {M N : ℕ}

/-- 有限基展开。 -/
def pcomb (ell : Fin N → (X → ℚ)) (c : Fin N → ℚ) : X → ℚ :=
  fun x => ∑ j : Fin N, c j * ell j x

/-- 平均采样：第 `i` 个采样胞上的真实单元平均。 -/
def averageSample {n : ℕ} (cells : Fin M → (Fin n → Pt)) (q : Pt → ℚ) : Fin M → ℚ :=
  fun i => cellAverage (cells i) q

/-- 平均采样设计矩阵 `A_ij = average_i(ell_j)`。 -/
def averageDesignMatrix {n : ℕ} (cells : Fin M → (Fin n → Pt))
    (ell : Fin N → (Pt → ℚ)) : Matrix (Fin M) (Fin N) ℚ :=
  fun i j => cellAverage (cells i) (ell j)

/-- 满列秩的核判据。 -/
def FullColumnRank (A : Matrix (Fin M) (Fin N) ℚ) : Prop :=
  ∀ c : Fin N → ℚ, A.mulVec c = 0 → c = 0

/-- 最小二乘左逆 `(AᵀA)⁻¹Aᵀ`。 -/
noncomputable def lsLeftInverse (A : Matrix (Fin M) (Fin N) ℚ) :
    Matrix (Fin N) (Fin M) ℚ :=
  (Aᵀ * A)⁻¹ * Aᵀ

/-- 最小二乘恢复：从平均采样恢复基系数。 -/
noncomputable def lsRecover {n : ℕ} (cells : Fin M → (Fin n → Pt))
    (ell : Fin N → (Pt → ℚ)) (data : Fin M → ℚ) : Fin N → ℚ :=
  lsLeftInverse (averageDesignMatrix cells ell) *ᵥ data

/-! ## 求积对有限基展开的线性性 -/

theorem triAvg_comb (a b c : Pt) (ell : Fin N → (Pt → ℚ)) (coef : Fin N → ℚ) :
    triAvg a b c (pcomb ell coef) = ∑ j : Fin N, coef j * triAvg a b c (ell j) := by
  unfold triAvg pcomb
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  apply congrArg (fun t : ℚ => t / 3)
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cellAverage_comb {n : ℕ} (v : Fin n → Pt)
    (ell : Fin N → (Pt → ℚ)) (coef : Fin N → ℚ) :
    cellAverage v (pcomb ell coef) = ∑ j : Fin N, coef j * cellAverage v (ell j) := by
  unfold cellAverage
  simp_rw [triAvg_comb, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  apply congrArg (fun t : ℚ => t / area v)
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- 采样值就是设计矩阵乘系数向量。 -/
theorem averageSample_comb {n : ℕ} (cells : Fin M → (Fin n → Pt))
    (ell : Fin N → (Pt → ℚ)) (coef : Fin N → ℚ) :
    averageSample cells (pcomb ell coef) = (averageDesignMatrix cells ell).mulVec coef := by
  funext i
  unfold averageSample averageDesignMatrix Matrix.mulVec dotProduct
  rw [cellAverage_comb]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- 系数空间中的采样单射与满列秩是同一事实。 -/
theorem averageSampling_injective_iff {n : ℕ} (cells : Fin M → (Fin n → Pt))
    (ell : Fin N → (Pt → ℚ)) :
    (∀ coef : Fin N → ℚ, averageSample cells (pcomb ell coef) = 0 → coef = 0)
      ↔ FullColumnRank (averageDesignMatrix cells ell) := by
  constructor
  · intro h coef hc
    apply h coef
    rw [averageSample_comb, hc]
  · intro h coef hs
    apply h coef
    rw [← averageSample_comb, hs]

/-! ## 满列秩与正规矩阵可逆 -/

theorem normal_mulVec_zero_iff (A : Matrix (Fin M) (Fin N) ℚ) (c : Fin N → ℚ) :
    (Aᵀ * A).mulVec c = 0 ↔ A.mulVec c = 0 := by
  have hk := Matrix.ker_mulVecLin_transpose_mul_self A
  have hm : c ∈ LinearMap.ker (Aᵀ * A).mulVecLin ↔ c ∈ LinearMap.ker A.mulVecLin := by
    rw [hk]
  simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] using hm

/-- 在 ℚ 上，满列秩恰好等价于 `AᵀA` 行列式可逆。 -/
theorem normal_det_unit_iff_fullColumnRank (A : Matrix (Fin M) (Fin N) ℚ) :
    IsUnit (Aᵀ * A).det ↔ FullColumnRank A := by
  constructor
  · intro hU c hc
    have hN : (Aᵀ * A).mulVec c = 0 := by rw [normal_mulVec_zero_iff, hc]
    have hinj : Function.Injective (Aᵀ * A).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hU)
    have hz : (Aᵀ * A).mulVec c = (Aᵀ * A).mulVec 0 := by simp [hN]
    exact hinj hz
  · intro hR
    apply (Matrix.isUnit_iff_isUnit_det _).1
    apply Matrix.mulVec_injective_iff_isUnit.1
    intro x y hxy
    have hz : (Aᵀ * A).mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hz' : A.mulVec (x - y) = 0 := (normal_mulVec_zero_iff A _).1 hz
    have hz0 := hR (x - y) hz'
    exact sub_eq_zero.1 hz0

/-- 最小二乘矩阵确实是左逆。 -/
theorem lsLeftInverse_mul (A : Matrix (Fin M) (Fin N) ℚ)
    (hU : IsUnit (Aᵀ * A).det) : lsLeftInverse A * A = 1 := by
  unfold lsLeftInverse
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU]

/-- 最小二乘恢复对基展开精确：恢复采样恰好返回原系数。 -/
theorem lsRecover_comb {n : ℕ} (cells : Fin M → (Fin n → Pt))
    (ell : Fin N → (Pt → ℚ)) (coef : Fin N → ℚ)
    (hU : IsUnit ((averageDesignMatrix cells ell)ᵀ * averageDesignMatrix cells ell).det) :
    lsRecover cells ell (averageSample cells (pcomb ell coef)) = coef := by
  unfold lsRecover
  rw [averageSample_comb, Matrix.mulVec_mulVec, lsLeftInverse_mul _ hU,
    Matrix.one_mulVec]

/-- P2 Taylor 基：`[1, x, y, x²/2, xy, y²/2]`，系数直接是 `(u,m,H)`。 -/
def p2TaylorBasis : Fin 6 → (Pt → ℚ) :=
  ![fun _ => 1,
    fun x => x 0,
    fun x => x 1,
    fun x => x 0 * x 0 / 2,
    fun x => x 0 * x 1,
    fun x => x 1 * x 1 / 2]

/-- Taylor 系数到内部矩。 -/
def p2CellMom (c : Fin 6 → ℚ) : CellMom :=
  ⟨c 0, ![c 1, c 2], ⟨c 3, c 4, c 5⟩⟩

/-- Taylor 系数对应的梯度。 -/
def p2GradCoeff (c : Fin 6 → ℚ) (x : Pt) : Pt :=
  ![c 1 + c 3 * x 0 + c 4 * x 1,
    c 2 + c 4 * x 0 + c 5 * x 1]

/-- 平均采样最小二乘恢复对 P2 函数逐点精确。 -/
theorem lsRecover_p2_reproduction {n : ℕ} (cells : Fin M → (Fin n → Pt))
    (coef : Fin 6 → ℚ)
    (hU : IsUnit ((averageDesignMatrix cells p2TaylorBasis)ᵀ *
      averageDesignMatrix cells p2TaylorBasis).det) (x : Pt) :
    pcomb p2TaylorBasis
      (lsRecover cells p2TaylorBasis (averageSample cells (pcomb p2TaylorBasis coef))) x
      = pcomb p2TaylorBasis coef x := by
  rw [lsRecover_comb cells p2TaylorBasis coef hU]

/-- 恢复后的 P2 内部矩精确。 -/
theorem lsRecover_p2_cellMom {n : ℕ} (cells : Fin M → (Fin n → Pt))
    (coef : Fin 6 → ℚ)
    (hU : IsUnit ((averageDesignMatrix cells p2TaylorBasis)ᵀ *
      averageDesignMatrix cells p2TaylorBasis).det) :
    p2CellMom (lsRecover cells p2TaylorBasis
      (averageSample cells (pcomb p2TaylorBasis coef))) = p2CellMom coef := by
  rw [lsRecover_comb cells p2TaylorBasis coef hU]

/-- 恢复后的 P2 梯度精确。 -/
theorem lsRecover_p2_gradient {n : ℕ} (cells : Fin M → (Fin n → Pt))
    (coef : Fin 6 → ℚ)
    (hU : IsUnit ((averageDesignMatrix cells p2TaylorBasis)ᵀ *
      averageDesignMatrix cells p2TaylorBasis).det) (x : Pt) :
    p2GradCoeff (lsRecover cells p2TaylorBasis
      (averageSample cells (pcomb p2TaylorBasis coef))) x = p2GradCoeff coef x := by
  rw [lsRecover_comb cells p2TaylorBasis coef hU]

/-- 恢复后的 Hessian 精确。 -/
theorem lsRecover_p2_hessian {n : ℕ} (cells : Fin M → (Fin n → Pt))
    (coef : Fin 6 → ℚ)
    (hU : IsUnit ((averageDesignMatrix cells p2TaylorBasis)ᵀ *
      averageDesignMatrix cells p2TaylorBasis).det) :
    (p2CellMom (lsRecover cells p2TaylorBasis
      (averageSample cells (pcomb p2TaylorBasis coef)))).H = (p2CellMom coef).H := by
  rw [lsRecover_comb cells p2TaylorBasis coef hU]

end HOFVM

#print axioms HOFVM.averageSampling_injective_iff
#print axioms HOFVM.normal_det_unit_iff_fullColumnRank
#print axioms HOFVM.lsLeftInverse_mul
#print axioms HOFVM.lsRecover_comb
#print axioms HOFVM.lsRecover_p2_reproduction
#print axioms HOFVM.lsRecover_p2_gradient
#print axioms HOFVM.lsRecover_p2_hessian
