/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# `pf-rt-tri` 的混合 KKT 代数核心（P0）

本文件只做 `pf-rt-tri` 的**线性代数骨架**，不是最终收敛定理，也不含几何/积分/RT 定义。
设通量质量矩阵 `W : Matrix (Fin nq) (Fin nq) ℝ` 对称正定，约束矩阵
`B : Matrix (Fin nq) (Fin nu) ℝ` 列满秩（`B.mulVec` 单射）。则：

* `schur W B = Bᵀ * W⁻¹ * B` 对称正定；
* KKT 映射 `(c,u) ↦ (W c - B u, -Bᵀ c)` 的核为零（有限维方阵可逆）。

**未 discharge 的格式义务（后续几何/RT 层必须证明）**：
1. 实际局部质量矩阵 `W_K = ∫_K Λ⁻¹ φᵢ·φⱼ` 的对称正定性；
2. 实际约束矩阵 `B`（或带边界条件后的 `B_f`）的列满秩；
3. Dirichlet/mixed 与 pure-Neumann gauge 下的不同核/约束处理。

本文件不把上述义务当“已证”。
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- 对称正定二次型矩阵谓词（有限维实矩阵）。 -/
def QuadPosDef {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Wᵀ = W ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (W.mulVec x)

/-- 对称正定 ⇒ `W.mulVec` 单射。 -/
theorem QuadPosDef.mulVec_eq_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : QuadPosDef W) {x : Fin n → ℝ} (hx : W.mulVec x = 0) : x = 0 := by
  by_contra hne
  have hpos : 0 < dotProduct x (W.mulVec x) := hW.2 x hne
  rw [hx, dotProduct_zero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- 对称正定有限维矩阵可逆（`IsUnit W`）。 -/
theorem QuadPosDef.isUnit {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : QuadPosDef W) : IsUnit W := by
  apply Matrix.mulVec_injective_iff_isUnit.1
  intro x y hxy
  have hz : W.mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.1 (QuadPosDef.mulVec_eq_zero hW hz)

/-- 压力侧 Schur 互补矩阵 `A = Bᵀ W⁻¹ B`。 -/
noncomputable def schur {nq nu : ℕ} (W : Matrix (Fin nq) (Fin nq) ℝ)
    (B : Matrix (Fin nq) (Fin nu) ℝ) : Matrix (Fin nu) (Fin nu) ℝ :=
  Bᵀ * W⁻¹ * B

/-- Schur 互补矩阵的乘法展开：`A x = Bᵀ (W⁻¹ (B x))`。 -/
theorem schur_mulVec {nq nu : ℕ} (W : Matrix (Fin nq) (Fin nq) ℝ)
    (B : Matrix (Fin nq) (Fin nu) ℝ) (x : Fin nu → ℝ) :
    (schur W B).mulVec x = Bᵀ.mulVec ((W⁻¹).mulVec (B.mulVec x)) := by
  unfold schur
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- 对称正定 `W` 时，`schur W B` 对称。 -/
theorem schur_symm {nq nu : ℕ} {W : Matrix (Fin nq) (Fin nq) ℝ}
    {B : Matrix (Fin nq) (Fin nu) ℝ} (hW : QuadPosDef W) :
    (schur W B)ᵀ = schur W B := by
  unfold schur
  have hWinv : (W⁻¹)ᵀ = W⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hW.1]
  calc
    (Bᵀ * W⁻¹ * B)ᵀ = Bᵀ * (W⁻¹)ᵀ * B := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Bᵀ * W⁻¹ * B := by rw [hWinv]

/-- Schur 互补矩阵正定：对称正定 `W` + `B` 列满秩 ⇒ `Bᵀ W⁻¹ B` 对称正定。 -/
theorem schur_quadPosDef {nq nu : ℕ} {W : Matrix (Fin nq) (Fin nq) ℝ}
    {B : Matrix (Fin nq) (Fin nu) ℝ}
    (hW : QuadPosDef W) (hB : Function.Injective (B.mulVec)) :
    QuadPosDef (schur W B) := by
  have hWunit : IsUnit W := hW.isUnit
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hWunit
  have hWWinv : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hdet
  refine ⟨schur_symm hW, ?_⟩
  intro x hx
  have hBx_ne : B.mulVec x ≠ 0 := by
    intro hBx0
    apply hx
    exact hB (by simpa using hBx0)
  set y : Fin nq → ℝ := (W⁻¹).mulVec (B.mulVec x)
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hb : W.mulVec y = B.mulVec x := by
      change W.mulVec ((W⁻¹).mulVec (B.mulVec x)) = B.mulVec x
      rw [Matrix.mulVec_mulVec, hWWinv, Matrix.one_mulVec]
    have hzero : W.mulVec y = 0 := by rw [hy0, Matrix.mulVec_zero]
    exact hBx_ne (hb.symm.trans hzero)
  have hquad_y : 0 < dotProduct y (W.mulVec y) := hW.2 y hy_ne
  have hb_eq : W.mulVec y = B.mulVec x := by
    change W.mulVec ((W⁻¹).mulVec (B.mulVec x)) = B.mulVec x
    rw [Matrix.mulVec_mulVec, hWWinv, Matrix.one_mulVec]
  have hdot : dotProduct x ((schur W B).mulVec x)
      = dotProduct (B.mulVec x) y := by
    rw [schur_mulVec]
    change dotProduct x (Bᵀ.mulVec y) = dotProduct (B.mulVec x) y
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hdot' : dotProduct (B.mulVec x) y = dotProduct y (W.mulVec y) := by
    have hb := hb_eq
    calc
      dotProduct (B.mulVec x) y = dotProduct (W.mulVec y) y := by rw [hb]
      _ = dotProduct y (W.mulVec y) := by rw [dotProduct_comm]
  rw [hdot, hdot']
  exact hquad_y

/-- Schur 互补矩阵的二次型在非零向量上严格正。 -/
theorem schur_dotProduct_pos {nq nu : ℕ} {W : Matrix (Fin nq) (Fin nq) ℝ}
    {B : Matrix (Fin nq) (Fin nu) ℝ}
    (hW : QuadPosDef W) (hB : Function.Injective (B.mulVec))
    {x : Fin nu → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x ((schur W B).mulVec x) :=
  (schur_quadPosDef hW hB).2 x hx

/-- 混合鞍点 KKT 映射：`(c,u) ↦ (W c - B u, -Bᵀ c)`。 -/
def kktMap {nq nu : ℕ} (W : Matrix (Fin nq) (Fin nq) ℝ)
    (B : Matrix (Fin nq) (Fin nu) ℝ)
    (z : (Fin nq → ℝ) × (Fin nu → ℝ)) : (Fin nq → ℝ) × (Fin nu → ℝ) :=
  (W.mulVec z.1 - B.mulVec z.2, -(Bᵀ.mulVec z.1))

/-- KKT 核为零：`W` 对称正定 + `B` 列满秩 ⇒ 齐次 KKT 系统的唯一解是零。 -/
theorem kktMap_eq_zero_iff {nq nu : ℕ} {W : Matrix (Fin nq) (Fin nq) ℝ}
    {B : Matrix (Fin nq) (Fin nu) ℝ}
    (hW : QuadPosDef W) (hB : Function.Injective (B.mulVec))
    (z : (Fin nq → ℝ) × (Fin nu → ℝ)) :
    kktMap W B z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have hWunit : IsUnit W := hW.isUnit
    have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hWunit
    have hWinvW : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hdet
    have h1 : W.mulVec z.1 = B.mulVec z.2 := by
      have hfst : W.mulVec z.1 - B.mulVec z.2 = 0 := (Prod.ext_iff.1 hz).1
      exact sub_eq_zero.1 hfst
    have h2 : Bᵀ.mulVec z.1 = 0 := by
      have hsnd : -(Bᵀ.mulVec z.1) = 0 := (Prod.ext_iff.1 hz).2
      exact neg_eq_zero.1 hsnd
    have hc : z.1 = (W⁻¹).mulVec (B.mulVec z.2) := by
      calc
        z.1 = (W⁻¹ * W).mulVec z.1 := by
          rw [hWinvW, Matrix.one_mulVec]
        _ = (W⁻¹).mulVec (W.mulVec z.1) := by
          rw [Matrix.mulVec_mulVec]
        _ = (W⁻¹).mulVec (B.mulVec z.2) := by rw [h1]
    have hAu : (schur W B).mulVec z.2 = 0 := by
      rw [schur_mulVec, ← hc]
      exact h2
    have hz2 : z.2 = 0 := QuadPosDef.mulVec_eq_zero (schur_quadPosDef hW hB) hAu
    have hz1 : z.1 = 0 := by
      rw [hc, hz2]
      simp
    exact Prod.ext hz1 hz2
  · intro hz
    rw [hz]
    simp [kktMap]

/-- KKT 映射单射。 -/
theorem kktMap_injective {nq nu : ℕ} {W : Matrix (Fin nq) (Fin nq) ℝ}
    {B : Matrix (Fin nq) (Fin nu) ℝ}
    (hW : QuadPosDef W) (hB : Function.Injective (B.mulVec)) :
    Function.Injective (kktMap W B) := by
  intro z z' hzz'
  have hsub : kktMap W B (z - z') = 0 := by
    have hlin : kktMap W B (z - z') = kktMap W B z - kktMap W B z' := by
      ext <;> simp [kktMap, Matrix.mulVec_sub]
      all_goals abel
    rw [hlin, hzz', sub_self]
  exact sub_eq_zero.1 ((kktMap_eq_zero_iff hW hB (z - z')).1 hsub)

end HOFVM.PFRTTri

-- 红灯断言：应仅列标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.QuadPosDef.isUnit
#print axioms HOFVM.PFRTTri.schur_quadPosDef
#print axioms HOFVM.PFRTTri.kktMap_eq_zero_iff
