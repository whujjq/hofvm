/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceActualNorms
import HOFVM.PFRTTri.ReferenceRT2Reproduction
import HOFVM.PFRTTri.ReferenceReproduction
import HOFVM.PFRTTri.ReferenceIntegralCast

/-!
# Actual L2 exactness of reference polynomial reproduction

The real coefficient-to-field maps reproduce every linear (`r=1`) and
quadratic (`r=2`) vector field on the reference triangle, so the corresponding
actual two-dimensional L2 reproduction errors vanish.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

noncomputable def referenceP1VectorR
    (a b c d e f : ℝ) : R2PolyR × R2PolyR :=
  (C a + C b * X 0 + C c * X 1,
    C d + C e * X 0 + C f * X 1)

noncomputable def referenceP1CoeffR
    (a b c d e f : ℝ) : Fin 8 → ℝ :=
  ![a, b, c, d, e, f, 0, 0]

theorem rt1Field_referenceP1VectorR (a b c d e f : ℝ) :
    rt1Field (referenceP1CoeffR a b c d e f) =
      referenceP1VectorR a b c d e f := by
  simp [rt1Field, referenceP1CoeffR, referenceP1VectorR,
    rt1D0, rt1D1, scalarPoly, scalarMonomials, Fin.sum_univ_succ,
    smul_eq_C_mul, add_assoc]

theorem referenceP1_l2_error_zero (a b c d e f : ℝ) :
    referenceL2Sq
      (referenceP1VectorR a b c d e f
        - rt1Field (referenceP1CoeffR a b c d e f)) = 0 := by
  rw [rt1Field_referenceP1VectorR]
  simp [referenceL2Sq]

noncomputable def referenceP2VectorR
    (a b c d e f g h i j k l : ℝ) : R2PolyR × R2PolyR :=
  (C a + C b * X 0 + C c * X 1 + C d * X 0 ^ 2
      + C e * (X 0 * X 1) + C f * X 1 ^ 2,
    C g + C h * X 0 + C i * X 1 + C j * X 0 ^ 2
      + C k * (X 0 * X 1) + C l * X 1 ^ 2)

noncomputable def referenceP2CoeffR
    (a b c d e f g h i j k l : ℝ) : Fin 15 → ℝ :=
  ![a, b, c, d, e, f, g, h, i, j, k, l, 0, 0, 0]

theorem rt2Field_referenceP2VectorR
    (a b c d e f g h i j k l : ℝ) :
    rt2Field (referenceP2CoeffR a b c d e f g h i j k l) =
      referenceP2VectorR a b c d e f g h i j k l := by
  simp [rt2Field, referenceP2CoeffR, referenceP2VectorR,
    rt2XVec, rt2YVec, scalarPoly3, scalarMonomials3, Fin.sum_univ_succ,
    smul_eq_C_mul, add_assoc]

theorem referenceP2_l2_error_zero
    (a b c d e f g h i j k l : ℝ) :
    referenceL2Sq
      (referenceP2VectorR a b c d e f g h i j k l
        - rt2Field (referenceP2CoeffR a b c d e f g h i j k l)) = 0 := by
  rw [rt2Field_referenceP2VectorR]
  simp [referenceL2Sq]

theorem referenceP1Pressure_l2_error_zero (a b c : ℚ) :
    ∃ coeff : Fin 8 → ℚ,
      referenceScalarL2Sq
        (mapRatToReal
          (divRT1 (basisLin coeff) -
            (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0
              + MvPolynomial.C c * MvPolynomial.X 1))) = 0 := by
  obtain ⟨coeff, h⟩ := referenceP1Pressure_reproduced a b c
  refine ⟨coeff, ?_⟩
  simp [referenceScalarL2Sq, h]

theorem referenceP2Pressure_l2_error_zero
    (a b c d e f : ℚ) :
    ∃ coeff : Fin 15 → ℚ,
      referenceScalarL2Sq
        (mapRatToReal
          (divRT2 (basisLinRT2 coeff) -
            (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0
              + MvPolynomial.C c * MvPolynomial.X 1
              + MvPolynomial.C d * MvPolynomial.X 0 ^ 2
              + MvPolynomial.C e * (MvPolynomial.X 0 * MvPolynomial.X 1)
              + MvPolynomial.C f * MvPolynomial.X 1 ^ 2))) = 0 := by
  obtain ⟨coeff, h⟩ := div_surjective_on_P2 a b c d e f
  refine ⟨coeff, ?_⟩
  simp [referenceScalarL2Sq, h]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referenceP1_l2_error_zero
#print axioms HOFVM.PFRTTri.referenceP2_l2_error_zero
#print axioms HOFVM.PFRTTri.referenceP1Pressure_l2_error_zero
#print axioms HOFVM.PFRTTri.referenceP2Pressure_l2_error_zero
