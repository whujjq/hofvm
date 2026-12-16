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

theorem polyMomentR_add (w : (Fin 2 →₀ ℕ) → ℝ) (p q : R2PolyR) :
    polyMomentR w (p + q) = polyMomentR w p + polyMomentR w q := by
  simp [polyMomentR, Finsupp.sum_add_index, add_mul]

theorem polyMomentR_smul (w : (Fin 2 →₀ ℕ) → ℝ) (a : ℝ) (p : R2PolyR) :
    polyMomentR w (a • p) = a * polyMomentR w p := by
  by_cases ha : a = 0
  · simp [polyMomentR, ha]
  · simp [polyMomentR, Finsupp.sum, Finset.mul_sum, mul_assoc,
      Finsupp.support_smul_eq ha]

noncomputable def polyMomentRLinear (w : (Fin 2 →₀ ℕ) → ℝ) :
    R2PolyR →ₗ[ℝ] ℝ where
  toFun := polyMomentR w
  map_add' := polyMomentR_add w
  map_smul' := polyMomentR_smul w

noncomputable def triIntegralRLinear : R2PolyR →ₗ[ℝ] ℝ :=
  polyMomentRLinear monomialIntegralR

/-- A scalar polynomial in the six degree-≤2 monomials. -/
noncomputable def scalarPoly (d : Fin 6 → ℝ) : R2PolyR :=
  ∑ i : Fin 6, d i • scalarMonomials i

theorem scalarPoly_mul (d e : Fin 6 → ℝ) :
    scalarPoly d * scalarPoly e =
      ∑ i : Fin 6, ∑ j : Fin 6,
        (d i * e j) • (scalarMonomials i * scalarMonomials j) := by
  simp only [scalarPoly, smul_eq_C_mul]
  simp [Finset.sum_mul_sum, map_mul, mul_assoc, mul_left_comm, mul_comm]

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

theorem triIntegralR_scalarPoly_mul (d e : Fin 6 → ℝ) :
    triIntegralR (scalarPoly d * scalarPoly e) =
      ∑ i : Fin 6, ∑ j : Fin 6,
        d i * e j * scalarMomentMatrix i j := by
  rw [scalarPoly_mul]
  change triIntegralRLinear
    (∑ i : Fin 6, ∑ j : Fin 6,
      (d i * e j) • (scalarMonomials i * scalarMonomials j)) = _
  simp [triIntegralRLinear, polyMomentRLinear, triIntegralR, map_sum, map_smul,
    scalarMomentMatrix, smul_eq_mul, mul_assoc, mul_left_comm]

theorem triIntegralR_scalarPoly_sq (d : Fin 6 → ℝ) :
    triIntegralR (scalarPoly d * scalarPoly d) =
      d ⬝ᵥ (scalarMomentMatrix.mulVec d) := by
  rw [triIntegralR_scalarPoly_mul]
  simp [Matrix.mulVec_apply_eq_sum, dotProduct, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

/-- Every nonzero degree-≤2 scalar polynomial has strictly positive reference
square integral. -/
theorem triIntegralR_scalarPoly_sq_pos {d : Fin 6 → ℝ} (hd : d ≠ 0) :
    0 < triIntegralR (scalarPoly d * scalarPoly d) := by
  rw [triIntegralR_scalarPoly_sq]
  exact scalarMomentMatrix_quadPosDef.2 d hd

theorem triIntegralR_add (p q : R2PolyR) :
    triIntegralR (p + q) = triIntegralR p + triIntegralR q := by
  change triIntegralRLinear (p + q) = triIntegralRLinear p + triIntegralRLinear q
  simp [map_add]

theorem triIntegralR_smul (a : ℝ) (p : R2PolyR) :
    triIntegralR (a • p) = a * triIntegralR p := by
  change triIntegralRLinear (a • p) = a * triIntegralRLinear p
  simp [map_smul]

theorem triIntegralR_zero : triIntegralR (0 : R2PolyR) = 0 := by
  simp [triIntegralR, polyMomentR]

theorem scalarPoly_add (d e : Fin 6 → ℝ) :
    scalarPoly (d + e) = scalarPoly d + scalarPoly e := by
  simp [scalarPoly, add_smul, Finset.sum_add_distrib]

theorem scalarPoly_smul (a : ℝ) (d : Fin 6 → ℝ) :
    scalarPoly (a • d) = a • scalarPoly d := by
  simp [scalarPoly, smul_smul, Finset.smul_sum]

theorem triIntegralR_scalarPoly_sq_nonneg (d : Fin 6 → ℝ) :
    0 ≤ triIntegralR (scalarPoly d * scalarPoly d) := by
  by_cases hd : d = 0
  · subst hd
    have h0 : scalarPoly (0 : Fin 6 → ℝ) = 0 := by
      simp [scalarPoly]
    rw [h0]
    simp [triIntegralR, polyMomentR]
  · exact le_of_lt (triIntegralR_scalarPoly_sq_pos hd)

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.scalarMomentMatrix_eq_monomialMassMatrix
#print axioms HOFVM.PFRTTri.scalarMomentMatrix_quadPosDef
#print axioms HOFVM.PFRTTri.triIntegralR_scalarPoly_sq_pos
