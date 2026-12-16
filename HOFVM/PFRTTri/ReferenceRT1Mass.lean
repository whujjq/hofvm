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
# Reference `RT_1` mass matrix (P1b, Λ = I)

The explicit reference mass matrix for the scaled monomial `RT_1` basis of
`ReferenceRT1.lean` at `Λ = I`.  Its entries are the exact integrals
`∫_T φ_i · φ_j dξ dη`.  The file records an explicit rational `L D Lᵀ`
factorization and proves that the matrix is symmetric positive definite.

The link from a symbolic integral functional to these entries is tracked as the
remaining P1b obligation; this file proves the algebraic SPD certificate for the
explicit rational mass matrix itself.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Exact reference `RT_1` mass matrix for `Λ = I` in the scaled basis. -/
noncomputable def massMatrixRT1 : Matrix (Fin 8) (Fin 8) ℝ :=
  !![
    1 / 2, 1 / 6, 1 / 6, 0, 0, 0, 1 / 72, 1 / 36;
    1 / 6, 1 / 12, 1 / 24, 0, 0, 0, 1 / 180, 1 / 60;
    1 / 6, 1 / 24, 1 / 12, 0, 0, 0, 1 / 180, 1 / 180;
    0, 0, 0, 1 / 2, 1 / 6, 1 / 6, 1 / 36, 1 / 72;
    0, 0, 0, 1 / 6, 1 / 12, 1 / 24, 1 / 180, 1 / 180;
    0, 0, 0, 1 / 6, 1 / 24, 1 / 12, 1 / 60, 1 / 180;
    1 / 72, 1 / 180, 1 / 180, 1 / 36, 1 / 180, 1 / 60,
      7 / 1620, 1 / 540;
    1 / 36, 1 / 60, 1 / 180, 1 / 72, 1 / 180, 1 / 180,
      1 / 540, 7 / 1620
  ]

/-- Lower unit-triangular factor of the exact `L D Lᵀ` certificate. -/
noncomputable def massL : Matrix (Fin 8) (Fin 8) ℝ :=
  !![
    1, 0, 0, 0, 0, 0, 0, 0;
    1 / 3, 1, 0, 0, 0, 0, 0, 0;
    1 / 3, -(1 / 2), 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1 / 3, 1, 0, 0, 0;
    0, 0, 0, 1 / 3, -(1 / 2), 1, 0, 0;
    1 / 36, 1 / 30, 1 / 15, 1 / 18, -(2 / 15), 4 / 15, 1, 0;
    1 / 18, 4 / 15, 0, 1 / 36, 1 / 30, 1 / 15, -(12 / 19), 1
  ]

/-- Explicit inverse of `massL`. -/
noncomputable def massLinv : Matrix (Fin 8) (Fin 8) ℝ :=
  !![
    1, 0, 0, 0, 0, 0, 0, 0;
    -(1 / 3), 1, 0, 0, 0, 0, 0, 0;
    -(1 / 2), 1 / 2, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, -(1 / 3), 1, 0, 0, 0;
    0, 0, 0, -(1 / 2), 1 / 2, 1, 0, 0;
    1 / 60, -(1 / 15), -(1 / 15), 1 / 30, 0, -(4 / 15), 1, 0;
    5 / 114, -(88 / 285), -(4 / 95), 43 / 1140, -(1 / 15),
      -(67 / 285), 12 / 19, 1
  ]

/-- Positive diagonal of the `L D Lᵀ` certificate. -/
noncomputable def massD : Fin 8 → ℝ :=
  ![1 / 2, 1 / 36, 1 / 48, 1 / 2, 1 / 36, 1 / 48,
    19 / 64800, 217 / 1231200]

theorem massL_mul_linv : massL * massLinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [massL, massLinv, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    norm_num

theorem mass_decomp :
    massMatrixRT1 = massL * Matrix.diagonal massD * massLᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [massMatrixRT1, massL, massD, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
      Matrix.vecMul_diagonal, Matrix.mulVec_diagonal] <;>
    norm_num

theorem mass_symm : massMatrixRT1ᵀ = massMatrixRT1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [massMatrixRT1, Matrix.transpose_apply]

theorem massD_pos (i : Fin 8) : 0 < massD i := by
  fin_cases i <;> norm_num [massD]

theorem massL_transpose_mulVec_injective :
    Function.Injective massLᵀ.mulVec := by
  have hleft : massLinvᵀ * massLᵀ = 1 := by
    rw [← Matrix.transpose_mul, massL_mul_linv]
    simp
  intro x y hxy
  have h := congrArg massLinvᵀ.mulVec hxy
  simpa [Matrix.mulVec_mulVec, hleft] using h

/-- The reference `RT_1` mass matrix for `Λ=I` is symmetric positive definite. -/
theorem massMatrixRT1_quadPosDef : QuadPosDef massMatrixRT1 := by
  refine ⟨mass_symm, ?_⟩
  intro x hx
  set y : Fin 8 → ℝ := massLᵀ.mulVec x
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    have hleft : massLinvᵀ * massLᵀ = 1 := by
      rw [← Matrix.transpose_mul, massL_mul_linv]
      simp
    calc
      x = (massLinvᵀ * massLᵀ).mulVec x := by
        rw [hleft, Matrix.one_mulVec]
      _ = massLinvᵀ.mulVec (massLᵀ.mulVec x) := by
        rw [← Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [show massLᵀ.mulVec x = y from rfl, hy0]
        simp
  have hW : massMatrixRT1.mulVec x =
      massL.mulVec ((Matrix.diagonal massD).mulVec y) := by
    rw [mass_decomp]
    change ((massL * Matrix.diagonal massD) * massLᵀ).mulVec x =
      massL.mulVec ((Matrix.diagonal massD).mulVec (massLᵀ.mulVec x))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hvec : x ᵥ* massL = y := by
    simpa [y] using (Matrix.vecMul_transpose massLᵀ x)
  have hquad : dotProduct x (massMatrixRT1.mulVec x)
      = ∑ i : Fin 8, massD i * (y i) ^ 2 := by
    rw [hW, Matrix.dotProduct_mulVec, hvec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hex : ∃ i : Fin 8, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  obtain ⟨i, hi⟩ := hex
  have hterm : 0 < massD i * (y i) ^ 2 :=
    mul_pos (massD_pos i) (sq_pos_of_ne_zero hi)
  have hsum : 0 < ∑ j : Fin 8, massD j * (y j) ^ 2 :=
    Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (massD_pos j)) (sq_nonneg (y j)))
      ⟨i, Finset.mem_univ i, hterm⟩
  rw [hquad]
  exact hsum

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.mass_decomp
#print axioms HOFVM.PFRTTri.massMatrixRT1_quadPosDef
