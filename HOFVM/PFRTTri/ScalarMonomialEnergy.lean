/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic
import HOFVM.PFRTTri.ReferenceMonomialMass

/-!
# Real symbolic moment matrix for scalar degree-≤2 monomials

This file defines the reference triangle's six scalar monomials over `ℝ`,
their exact symbolic moment functional, and proves that the actual moment
matrix of their products is the explicit `monomialMassMatrix` whose SPD
certificate is in `ReferenceMonomialMass.lean`.

The scalar square expansion `triIntegralR (p * p) = dᵀ G d` and the general
constant-tensor/affine `W_K` assembly are the next layers.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

abbrev R2PolyR := MvPolynomial (Fin 2) ℝ

/-- The six scalar monomials `{1, x, y, x², xy, y²}`. -/
noncomputable def scalarMonomials : Fin 6 → R2PolyR :=
  ![1, X 0, X 1, X 0 ^ 2, X 0 * X 1, X 1 ^ 2]

/-- Reference-triangle monomial integral over `ℝ`. -/
noncomputable def monomialIntegralR (s : Fin 2 →₀ ℕ) : ℝ :=
  ((Nat.factorial (s 0) * Nat.factorial (s 1) : ℕ) : ℝ) /
    (Nat.factorial (s 0 + s 1 + 2) : ℝ)

/-- Symbolic reference moment functional over `ℝ`. -/
noncomputable def polyMomentR (w : (Fin 2 →₀ ℕ) → ℝ) (p : R2PolyR) : ℝ :=
  p.coeff.sum (fun s a => a * w s)

noncomputable def triIntegralR (p : R2PolyR) : ℝ :=
  polyMomentR monomialIntegralR p

theorem polyMomentR_monomial (w : (Fin 2 →₀ ℕ) → ℝ)
    (s : Fin 2 →₀ ℕ) (c : ℝ) :
    polyMomentR w (monomial s c) = c * w s := by
  simp [polyMomentR]

theorem polyMomentR_one (w : (Fin 2 →₀ ℕ) → ℝ) :
    polyMomentR w (1 : R2PolyR) = w 0 := by
  have h1 : (monomial (0 : Fin 2 →₀ ℕ) (1 : ℝ) : R2PolyR) = 1 := by
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1]
  rw [← h1, polyMomentR_monomial]
  simp

theorem polyMomentR_zero (w : (Fin 2 →₀ ℕ) → ℝ) :
    polyMomentR w (0 : R2PolyR) = 0 := by
  simp [polyMomentR]

theorem triIntegralR_monomial (s : Fin 2 →₀ ℕ) (c : ℝ) :
    triIntegralR (monomial s c) = c * monomialIntegralR s := by
  exact polyMomentR_monomial monomialIntegralR s c

/-- The actual scalar monomial moment matrix over `ℝ`. -/
noncomputable def scalarMomentMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => triIntegralR (scalarMonomials i * scalarMonomials j)

/-- The actual scalar moment matrix equals the explicit SPD-certified matrix. -/
theorem scalarMomentMatrix_eq_monomialMassMatrix :
    scalarMomentMatrix = monomialMassMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarMomentMatrix, scalarMonomials, triIntegralR, polyMomentR_monomial,
      polyMomentR_one, polyMomentR_zero, monomialIntegralR, monomialMassMatrix,
      MvPolynomial.X, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial,
      pow_two] <;>
    norm_num

theorem scalarMomentMatrix_quadPosDef : QuadPosDef scalarMomentMatrix := by
  rw [scalarMomentMatrix_eq_monomialMassMatrix]
  exact monomialMassMatrix_quadPosDef

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.scalarMomentMatrix_eq_monomialMassMatrix
#print axioms HOFVM.PFRTTri.scalarMomentMatrix_quadPosDef
