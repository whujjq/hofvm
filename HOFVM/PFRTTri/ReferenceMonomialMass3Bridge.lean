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

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.scalarMomentMatrix3_eq_monomialMassMatrix3
