/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceMonomialMass3
import HOFVM.PFRTTri.ScalarMonomialEnergy

/-!
# Degree-≤3 scalar monomials with symbolic Gram matrix

The explicit degree-3 Gram matrix is identified with the matrix of the
symbolic reference integral on the ten scalar monomials of degree at most 3.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

noncomputable def scalarMonomials3 : Fin 10 → R2PolyR :=
  ![1, X 0, X 1, X 0 ^ 2, X 0 * X 1, X 1 ^ 2,
    X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3]

noncomputable def scalarPoly3 (d : Fin 10 → ℝ) : R2PolyR :=
  ∑ i : Fin 10, d i • scalarMonomials3 i

noncomputable def scalarMomentMatrix3 : Matrix (Fin 10) (Fin 10) ℝ :=
  fun i j => triIntegralR (scalarMonomials3 i * scalarMonomials3 j)

lemma triIntegralR_one : triIntegralR (1 : R2PolyR) = 1 / 2 := by
  change polyMomentR monomialIntegralR (1 : R2PolyR) = 1 / 2
  rw [polyMomentR_one]
  norm_num [monomialIntegralR]

set_option maxHeartbeats 2000000 in
theorem scalarMomentMatrix3_eq_monomialMassMatrix3 :
    scalarMomentMatrix3 = monomialMassMatrix3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarMomentMatrix3, scalarMonomials3, monomialMassMatrix3,
      triIntegralR, triIntegralR_one, one_mul, polyMomentR_monomial,
      polyMomentR_one, polyMomentR_zero, MvPolynomial.X,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.C_mul_monomial, pow_two] <;>
    norm_num [monomialIntegralR]

theorem scalarPoly3_mul (d e : Fin 10 → ℝ) :
    scalarPoly3 d * scalarPoly3 e =
      ∑ i : Fin 10, ∑ j : Fin 10,
        (d i * e j) • (scalarMonomials3 i * scalarMonomials3 j) := by
  simp only [scalarPoly3, smul_eq_C_mul]
  simp [Finset.sum_mul_sum, map_mul, mul_assoc, mul_left_comm, mul_comm]

theorem triIntegralR_scalarPoly3_mul (d e : Fin 10 → ℝ) :
    triIntegralR (scalarPoly3 d * scalarPoly3 e) =
      ∑ i : Fin 10, ∑ j : Fin 10,
        d i * e j * scalarMomentMatrix3 i j := by
  rw [scalarPoly3_mul]
  change triIntegralRLinear
    (∑ i : Fin 10, ∑ j : Fin 10,
      (d i * e j) • (scalarMonomials3 i * scalarMonomials3 j)) = _
  simp [triIntegralRLinear, polyMomentRLinear, triIntegralR, map_sum, map_smul,
    scalarMomentMatrix3, smul_eq_mul, mul_assoc, mul_left_comm]

theorem triIntegralR_scalarPoly3_sq (d : Fin 10 → ℝ) :
    triIntegralR (scalarPoly3 d * scalarPoly3 d) =
      d ⬝ᵥ (scalarMomentMatrix3.mulVec d) := by
  rw [triIntegralR_scalarPoly3_mul]
  simp [Matrix.mulVec_apply_eq_sum, dotProduct, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

theorem triIntegralR_scalarPoly3_sq_pos {d : Fin 10 → ℝ} (hd : d ≠ 0) :
    0 < triIntegralR (scalarPoly3 d * scalarPoly3 d) := by
  rw [triIntegralR_scalarPoly3_sq]
  rw [scalarMomentMatrix3_eq_monomialMassMatrix3]
  exact monomialMassMatrix3_quadPosDef.2 d hd

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.scalarMomentMatrix3_eq_monomialMassMatrix3
#print axioms HOFVM.PFRTTri.triIntegralR_scalarPoly3_sq_pos
