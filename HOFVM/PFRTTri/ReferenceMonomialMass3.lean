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
# Reference scalar degree-≤3 monomial mass matrix

The ten scalar monomials
`1, x, y, x², xy, y², x³, x²y, xy², y³`
on the reference triangle have the exact size-10 mass matrix below.  An
explicit rational `L D Lᵀ` certificate proves positive definiteness.  This is a
scalar Gram ingredient for the `r=2` reference-cell energy; it is not yet
connected to an explicit `RT_2` mass-matrix SPD theorem.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def monomialMassMatrix3 : Matrix (Fin 10) (Fin 10) ℝ :=
  !![
    1 / 2, 1 / 6, 1 / 6, 1 / 12, 1 / 24, 1 / 12, 1 / 20, 1 / 60, 1 / 60, 1 / 20;
    1 / 6, 1 / 12, 1 / 24, 1 / 20, 1 / 60, 1 / 60, 1 / 30, 1 / 120, 1 / 180, 1 / 120;
    1 / 6, 1 / 24, 1 / 12, 1 / 60, 1 / 60, 1 / 20, 1 / 120, 1 / 180, 1 / 120, 1 / 30;
    1 / 12, 1 / 20, 1 / 60, 1 / 30, 1 / 120, 1 / 180, 1 / 42, 1 / 210, 1 / 420, 1 / 420;
    1 / 24, 1 / 60, 1 / 60, 1 / 120, 1 / 180, 1 / 120, 1 / 210, 1 / 420, 1 / 420, 1 / 210;
    1 / 12, 1 / 60, 1 / 20, 1 / 180, 1 / 120, 1 / 30, 1 / 420, 1 / 420, 1 / 210, 1 / 42;
    1 / 20, 1 / 30, 1 / 120, 1 / 42, 1 / 210, 1 / 420, 1 / 56, 1 / 336, 1 / 840, 1 / 1120;
    1 / 60, 1 / 120, 1 / 180, 1 / 210, 1 / 420, 1 / 420, 1 / 336, 1 / 840, 1 / 1120, 1 / 840;
    1 / 60, 1 / 180, 1 / 120, 1 / 420, 1 / 420, 1 / 210, 1 / 840, 1 / 1120, 1 / 840, 1 / 336;
    1 / 20, 1 / 120, 1 / 30, 1 / 420, 1 / 210, 1 / 42, 1 / 1120, 1 / 840, 1 / 336, 1 / 56
  ]

noncomputable def monoScalar3L : Matrix (Fin 10) (Fin 10) ℝ :=
  !![
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1 / 3, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1 / 3, -(1 / 2), 1, 0, 0, 0, 0, 0, 0, 0;
    1 / 6, 4 / 5, 0, 1, 0, 0, 0, 0, 0, 0;
    1 / 12, 1 / 10, 1 / 5, -(1 / 2), 1, 0, 0, 0, 0, 0;
    1 / 6, -(2 / 5), 4 / 5, 1 / 3, -1, 1, 0, 0, 0, 0;
    1 / 10, 3 / 5, 0, 9 / 7, 0, 0, 1, 0, 0, 0;
    1 / 30, 1 / 10, 1 / 15, -(1 / 7), 4 / 7, 0, -(1 / 2), 1, 0, 0;
    1 / 30, 0, 2 / 15, -(5 / 21), 3 / 7, 1 / 7, 1 / 3, -1, 1, 0;
    1 / 10, -(3 / 10), 3 / 5, 3 / 7, -(9 / 7), 9 / 7, -(1 / 4), 9 / 10, -(3 / 2), 1
  ]

noncomputable def monoScalar3Linv : Matrix (Fin 10) (Fin 10) ℝ :=
  !![
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -(1 / 3), 1, 0, 0, 0, 0, 0, 0, 0, 0;
    -(1 / 2), 1 / 2, 1, 0, 0, 0, 0, 0, 0, 0;
    1 / 10, -(4 / 5), 0, 1, 0, 0, 0, 0, 0, 0;
    1 / 10, -(3 / 5), -(1 / 5), 1 / 2, 1, 0, 0, 0, 0, 0;
    1 / 6, -(1 / 3), -1, 1 / 6, 1, 1, 0, 0, 0, 0;
    -(1 / 35), 3 / 7, 0, -(9 / 7), 0, 0, 1, 0, 0, 0;
    -(1 / 42), 13 / 42, 1 / 21, -(11 / 14), -(4 / 7), 0, 1 / 2, 1, 0, 0;
    -(1 / 42), 3 / 14, 1 / 7, -(5 / 14), -(8 / 7), -(1 / 7), 1 / 6, 1, 1, 0;
    -(1 / 20), 3 / 20, 3 / 5, -(3 / 20), -(6 / 5), -(3 / 2), 1 / 20, 3 / 5, 3 / 2, 1
  ]

noncomputable def monoScalar3D : Fin 10 → ℝ :=
  ![
    1 / 2, 1 / 36, 1 / 48, 1 / 600, 1 / 1800, 1 / 1080, 1 / 9800, 1 / 42336, 1 / 70560, 1 / 22400
  ]

theorem monoScalar3L_mul_linv : monoScalar3L * monoScalar3Linv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [monoScalar3L, monoScalar3Linv, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    norm_num

set_option maxHeartbeats 800000 in
theorem monoScalar3_decomp :
    monomialMassMatrix3 =
      monoScalar3L * Matrix.diagonal monoScalar3D * monoScalar3Lᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [monomialMassMatrix3, monoScalar3L, monoScalar3D, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.vecMul_diagonal] <;>
    norm_num

theorem monoScalar3_symm : monomialMassMatrix3ᵀ = monomialMassMatrix3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [monomialMassMatrix3, Matrix.transpose_apply]

theorem monoScalar3D_pos (i : Fin 10) : 0 < monoScalar3D i := by
  fin_cases i <;> norm_num [monoScalar3D]

/-- The scalar reference degree-≤3 monomial mass matrix is SPD. -/
theorem monomialMassMatrix3_quadPosDef : QuadPosDef monomialMassMatrix3 := by
  refine ⟨monoScalar3_symm, ?_⟩
  intro x hx
  set y : Fin 10 → ℝ := monoScalar3Lᵀ.mulVec x
  have hleft : monoScalar3Linvᵀ * monoScalar3Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, monoScalar3L_mul_linv]
    simp
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    calc
      x = (monoScalar3Linvᵀ * monoScalar3Lᵀ).mulVec x := by
        rw [hleft, Matrix.one_mulVec]
      _ = monoScalar3Linvᵀ.mulVec (monoScalar3Lᵀ.mulVec x) := by
        rw [← Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [show monoScalar3Lᵀ.mulVec x = y from rfl, hy0]
        simp
  have hW : monomialMassMatrix3.mulVec x =
      monoScalar3L.mulVec ((Matrix.diagonal monoScalar3D).mulVec y) := by
    rw [monoScalar3_decomp]
    change ((monoScalar3L * Matrix.diagonal monoScalar3D) * monoScalar3Lᵀ).mulVec x =
      monoScalar3L.mulVec ((Matrix.diagonal monoScalar3D).mulVec (monoScalar3Lᵀ.mulVec x))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hvec : x ᵥ* monoScalar3L = y := by
    simpa [y] using (Matrix.vecMul_transpose monoScalar3Lᵀ x)
  have hquad : dotProduct x (monomialMassMatrix3.mulVec x)
      = ∑ i : Fin 10, monoScalar3D i * (y i) ^ 2 := by
    rw [hW, Matrix.dotProduct_mulVec, hvec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hex : ∃ i : Fin 10, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  obtain ⟨i, hi⟩ := hex
  have hterm : 0 < monoScalar3D i * (y i) ^ 2 :=
    mul_pos (monoScalar3D_pos i) (sq_pos_of_ne_zero hi)
  have hsum : 0 < ∑ j : Fin 10, monoScalar3D j * (y j) ^ 2 :=
    Finset.sum_pos'
      (fun j _ => mul_nonneg (le_of_lt (monoScalar3D_pos j)) (sq_nonneg (y j)))
      ⟨i, Finset.mem_univ i, hterm⟩
  rw [hquad]
  exact hsum

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.monomialMassMatrix3_quadPosDef
