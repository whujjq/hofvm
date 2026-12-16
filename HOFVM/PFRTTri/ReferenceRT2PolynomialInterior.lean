/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2PolynomialEdge
import HOFVM.PFRTTri.ReferenceIntegralCast

/-!
# Polynomial-level analytic interior moments for `r=2`

The interior moment functionals for `r=2` are the scalar polynomial moments
against `1,x,y`.  This file lifts the monomial identity to all reference
polynomials by expressing the test functions as `1, X 0, X 1`.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open Finsupp
open scoped BigOperators

noncomputable def interiorTestPoly (i : Fin 3) : R2PolyR :=
  if i = 0 then 1 else if i = 1 then X 0 else X 1

lemma eval_interiorTestPoly (i : Fin 3) (x y : ℝ) :
    MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y)
      (interiorTestPoly i) = interiorTest i x y := by
  fin_cases i <;> simp [interiorTestPoly, interiorTest]

lemma triIntegralR_mul_X0 (p : R2PolyR) :
    triIntegralR (p * X 0) =
      ∑ s ∈ p.support,
        p.coeff s *
          ((((Nat.factorial (s 0 + 1) * Nat.factorial (s 1) : ℕ) : ℝ) /
            ((Nat.factorial (s 0 + s 1 + 3) : ℕ) : ℝ))) := by
  unfold triIntegralR polyMomentR
  simp only [Finsupp.sum]
  have hsupp : (p * X 0).coeff.support =
      p.coeff.support.map (addRightEmbedding (Finsupp.single 0 1)) := by
    simpa [MvPolynomial.support] using MvPolynomial.support_mul_X 0 p
  rw [hsupp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [addRightEmbedding_apply]
  rw [MvPolynomial.coeff_mul_X]
  simp only [monomialIntegralR, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero]
  have hindex : s 0 + 1 + s 1 + 2 = s 0 + s 1 + 3 := by omega
  rw [hindex]

lemma triIntegralR_mul_X1 (p : R2PolyR) :
    triIntegralR (p * X 1) =
      ∑ s ∈ p.support,
        p.coeff s *
          ((((Nat.factorial (s 0) * Nat.factorial (s 1 + 1) : ℕ) : ℝ) /
            ((Nat.factorial (s 0 + s 1 + 3) : ℕ) : ℝ))) := by
  unfold triIntegralR polyMomentR
  simp only [Finsupp.sum]
  have hsupp : (p * X 1).coeff.support =
      p.coeff.support.map (addRightEmbedding (Finsupp.single 1 1)) := by
    simpa [MvPolynomial.support] using MvPolynomial.support_mul_X 1 p
  rw [hsupp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [addRightEmbedding_apply]
  rw [MvPolynomial.coeff_mul_X]
  simp only [monomialIntegralR, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero]
  have hindex : s 0 + (s 1 + 1) + 2 = s 0 + s 1 + 3 := by omega
  rw [hindex]

lemma interior_weightRT2_polyMoment_eq_eval (i : Fin 3) (p : R2PolyR) :
    polyMomentR (fun s => ((interiorWeightRT2 i s : ℚ) : ℝ)) p =
      ∫ x in (0 : ℝ)..1,
        ∫ y in (0 : ℝ)..(1 - x),
          (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y) p) *
            interiorTest i x y := by
  have hRHS : (∫ x in (0 : ℝ)..1,
      ∫ y in (0 : ℝ)..(1 - x),
        (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y) p) *
          interiorTest i x y) = triIntegralR (p * interiorTestPoly i) := by
    rw [← iteratedEvalIntegral_eq (p * interiorTestPoly i)]
    unfold iteratedEvalIntegral
    congr 1
    funext x
    congr 1
    funext y
    rw [MvPolynomial.eval_mul, eval_interiorTestPoly]
  rw [hRHS]
  fin_cases i
  · simp [interiorTestPoly, triIntegralR, polyMomentR, interiorWeightRT2,
      monomialIntegralR_eq_cast]
  · simp [interiorTestPoly, interiorWeightRT2, triIntegralR_mul_X0,
      polyMomentR, Finsupp.sum, MvPolynomial.support]
  · simp [interiorTestPoly, interiorWeightRT2, triIntegralR_mul_X1,
      polyMomentR, Finsupp.sum, MvPolynomial.support]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.interior_weightRT2_polyMoment_eq_eval
