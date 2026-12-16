/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import HOFVM.PFRTTri.KktAlgebra

/-!
# Reference scalar degree-≤2 monomial mass matrix

The six scalar monomials `1, ξ₀, ξ₁, ξ₀², ξ₀ξ₁, ξ₁²` on the reference
triangle have the exact mass matrix below.  It is recorded with an explicit
rational `L D Lᵀ` certificate and proved symmetric positive definite.  This is
the scalar Gram ingredient needed for later general constant-tensor/affine
Piola energy arguments; it is not yet connected to a completed physical
`W_K` theorem.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Exact reference mass matrix of `{1, x, y, x², xy, y²}`. -/
noncomputable def monomialMassMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  !![
    1 / 2, 1 / 6, 1 / 6, 1 / 12, 1 / 24, 1 / 12;
    1 / 6, 1 / 12, 1 / 24, 1 / 20, 1 / 60, 1 / 60;
    1 / 6, 1 / 24, 1 / 12, 1 / 60, 1 / 60, 1 / 20;
    1 / 12, 1 / 20, 1 / 60, 1 / 30, 1 / 120, 1 / 180;
    1 / 24, 1 / 60, 1 / 60, 1 / 120, 1 / 180, 1 / 120;
    1 / 12, 1 / 60, 1 / 20, 1 / 180, 1 / 120, 1 / 30
  ]

noncomputable def monoScalarL : Matrix (Fin 6) (Fin 6) ℝ :=
  !![
    1, 0, 0, 0, 0, 0;
    1 / 3, 1, 0, 0, 0, 0;
    1 / 3, -(1 / 2), 1, 0, 0, 0;
    1 / 6, 4 / 5, 0, 1, 0, 0;
    1 / 12, 1 / 10, 1 / 5, -(1 / 2), 1, 0;
    1 / 6, -(2 / 5), 4 / 5, 1 / 3, -1, 1
  ]

noncomputable def monoScalarLinv : Matrix (Fin 6) (Fin 6) ℝ :=
  !![
    1, 0, 0, 0, 0, 0;
    -(1 / 3), 1, 0, 0, 0, 0;
    -(1 / 2), 1 / 2, 1, 0, 0, 0;
    1 / 10, -(4 / 5), 0, 1, 0, 0;
    1 / 10, -(3 / 5), -(1 / 5), 1 / 2, 1, 0;
    1 / 6, -(1 / 3), -1, 1 / 6, 1, 1
  ]

noncomputable def monoScalarD : Fin 6 → ℝ :=
  ![1 / 2, 1 / 36, 1 / 48, 1 / 600, 1 / 1800, 1 / 1080]

theorem monoScalarL_mul_linv : monoScalarL * monoScalarLinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [monoScalarL, monoScalarLinv, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    norm_num

theorem monoScalar_decomp :
    monomialMassMatrix = monoScalarL * Matrix.diagonal monoScalarD * monoScalarLᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [monomialMassMatrix, monoScalarL, monoScalarD, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.vecMul_diagonal] <;>
    norm_num

theorem monoScalar_symm : monomialMassMatrixᵀ = monomialMassMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [monomialMassMatrix, Matrix.transpose_apply]

theorem monoScalarD_pos (i : Fin 6) : 0 < monoScalarD i := by
  fin_cases i <;> norm_num [monoScalarD]

theorem monoScalarL_transpose_mulVec_injective :
    Function.Injective monoScalarLᵀ.mulVec := by
  have hleft : monoScalarLinvᵀ * monoScalarLᵀ = 1 := by
    rw [← Matrix.transpose_mul, monoScalarL_mul_linv]
    simp
  intro x y hxy
  have h := congrArg monoScalarLinvᵀ.mulVec hxy
  simpa [Matrix.mulVec_mulVec, hleft] using h

/-- The scalar reference monomial mass matrix is symmetric positive definite. -/
theorem monomialMassMatrix_quadPosDef : QuadPosDef monomialMassMatrix := by
  refine ⟨monoScalar_symm, ?_⟩
  intro x hx
  set y : Fin 6 → ℝ := monoScalarLᵀ.mulVec x
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    have hleft : monoScalarLinvᵀ * monoScalarLᵀ = 1 := by
      rw [← Matrix.transpose_mul, monoScalarL_mul_linv]
      simp
    calc
      x = (monoScalarLinvᵀ * monoScalarLᵀ).mulVec x := by
        rw [hleft, Matrix.one_mulVec]
      _ = monoScalarLinvᵀ.mulVec (monoScalarLᵀ.mulVec x) := by
        rw [← Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [show monoScalarLᵀ.mulVec x = y from rfl, hy0]
        simp
  have hW : monomialMassMatrix.mulVec x =
      monoScalarL.mulVec ((Matrix.diagonal monoScalarD).mulVec y) := by
    rw [monoScalar_decomp]
    change ((monoScalarL * Matrix.diagonal monoScalarD) * monoScalarLᵀ).mulVec x =
      monoScalarL.mulVec ((Matrix.diagonal monoScalarD).mulVec (monoScalarLᵀ.mulVec x))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hvec : x ᵥ* monoScalarL = y := by
    simpa [y] using (Matrix.vecMul_transpose monoScalarLᵀ x)
  have hquad : dotProduct x (monomialMassMatrix.mulVec x)
      = ∑ i : Fin 6, monoScalarD i * (y i) ^ 2 := by
    rw [hW, Matrix.dotProduct_mulVec, hvec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hex : ∃ i : Fin 6, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  obtain ⟨i, hi⟩ := hex
  have hterm : 0 < monoScalarD i * (y i) ^ 2 :=
    mul_pos (monoScalarD_pos i) (sq_pos_of_ne_zero hi)
  have hsum : 0 < ∑ j : Fin 6, monoScalarD j * (y j) ^ 2 :=
    Finset.sum_pos'
      (fun j _ => mul_nonneg (le_of_lt (monoScalarD_pos j)) (sq_nonneg (y j)))
      ⟨i, Finset.mem_univ i, hterm⟩
  rw [hquad]
  exact hsum

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.monoScalar_decomp
#print axioms HOFVM.PFRTTri.monomialMassMatrix_quadPosDef
