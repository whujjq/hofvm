/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT1

/-!
# Reference `RT_2` basis and divergence surjectivity

The scaled reference `RT_2` space has dimension 15.  This file records an
explicit 15-element basis of `(P_2)^2 + x H_2` and proves that its divergence
map is surjective onto the six-dimensional pressure space `P_2`.

This is an algebraic `r=2` reference-cell first step.  Its DOF/mass matrices,
local energy SPD, constraint matrix and global verification are not yet
formalized.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

/-- Divergence of a reference vector polynomial (degree-independent). -/
noncomputable def divRT2 (q : VecPoly) : R2Poly :=
  pderiv 0 q.1 + pderiv 1 q.2

/-- Scaled reference `RT_2` basis, `15` elements of `(P_2)^2 + x H_2`. -/
noncomputable def basisRT2 : Fin 15 → VecPoly :=
  ![
    (1, 0),
    (X 0, 0),
    (X 1, 0),
    (X 0 ^ 2, 0),
    (X 0 * X 1, 0),
    (X 1 ^ 2, 0),
    (0, 1),
    (0, X 0),
    (0, X 1),
    (0, X 0 ^ 2),
    (0, X 0 * X 1),
    (0, X 1 ^ 2),
    (X 0 ^ 3, X 0 ^ 2 * X 1),
    (X 0 ^ 2 * X 1, X 0 * X 1 ^ 2),
    (X 0 * X 1 ^ 2, X 1 ^ 3)
  ]

noncomputable def basisLinRT2 : (Fin 15 → ℚ) →ₗ[ℚ] VecPoly where
  toFun c := ∑ i : Fin 15, c i • basisRT2 i
  map_add' c d := by
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' a c := by
    simp [Finset.smul_sum, smul_smul]

/-- Explicit coefficient vector realizing a general `P_2` pressure. -/
noncomputable def coeffP2 (a b c d e f : ℚ) : Fin 15 → ℚ :=
  ![0, a, 0, 0, c, 0, 0, 0, 0, 0, b, 0, d / 4, e / 4, f / 4]

lemma C_div_four_mul_four (d : ℚ) (q : R2Poly) :
    C (d / 4) * (4 * q) = C d * q := by
  have h4 : (C (d / 4) * (4 : R2Poly)) = C d := by
    rw [show (4 : R2Poly) = C ((4 : ℚ)) by
      rw [← map_ofNat (MvPolynomial.C : ℚ →+* R2Poly) 4]]
    rw [← MvPolynomial.C_mul]
    congr 1
    norm_num
  calc
    C (d / 4) * (4 * q) = (C (d / 4) * (4 : R2Poly)) * q := by ring
    _ = C d * q := by rw [h4]

lemma C_inv_four_mul_four :
    (C ((4 : ℚ)⁻¹) * (4 : R2Poly)) = 1 := by
  rw [show (4 : R2Poly) = C ((4 : ℚ)) by
    rw [← map_ofNat (MvPolynomial.C : ℚ →+* R2Poly) 4]]
  rw [← MvPolynomial.C_mul]
  norm_num

lemma C_inv_four_mul_right (q : R2Poly) :
    C ((4 : ℚ)⁻¹) * (q * 4) = q := by
  calc
    C ((4 : ℚ)⁻¹) * (q * 4) =
        (C ((4 : ℚ)⁻¹) * (4 : R2Poly)) * q := by ring
    _ = q := by rw [C_inv_four_mul_four, one_mul]

theorem div_surjective_on_P2 (a b c d e f : ℚ) :
    ∃ coeff : Fin 15 → ℚ,
      divRT2 (basisLinRT2 coeff) =
        C a + C b * X 0 + C c * X 1
          + C d * X 0 ^ 2 + C e * (X 0 * X 1) + C f * X 1 ^ 2 := by
  refine ⟨coeffP2 a b c d e f, ?_⟩
  simp [basisLinRT2, coeffP2, divRT2, basisRT2, Fin.sum_univ_succ,
    pderiv_X, pderiv_mul, pderiv_pow, pderiv_C, smul_eq_C_mul]
  ring_nf
  simp [C_inv_four_mul_four, C_inv_four_mul_right, mul_assoc]
  ring

/-- Explicit vector field with quadratic components. -/
noncomputable def referenceP2Vector
    (a b c d e f g h i j k l : ℚ) : VecPoly :=
  (C a + C b * X 0 + C c * X 1 + C d * X 0 ^ 2 + C e * (X 0 * X 1)
      + C f * X 1 ^ 2,
    C g + C h * X 0 + C i * X 1 + C j * X 0 ^ 2 + C k * (X 0 * X 1)
      + C l * X 1 ^ 2)

/-- Coefficient vector in the `RT_2` basis for a quadratic vector field. -/
noncomputable def referenceP2Coeff
    (a b c d e f g h i j k l : ℚ) : Fin 15 → ℚ :=
  ![a, b, c, d, e, f, g, h, i, j, k, l, 0, 0, 0]

theorem referenceP2Vector_reproduced
    (a b c d e f g h i j k l : ℚ) :
    basisLinRT2 (referenceP2Coeff a b c d e f g h i j k l) =
      referenceP2Vector a b c d e f g h i j k l := by
  simp [basisLinRT2, referenceP2Coeff, referenceP2Vector, basisRT2,
    Fin.sum_univ_succ, smul_eq_C_mul, add_assoc]

/-- Every vector field with `P_2` components lies in the reference `RT_2`
span. -/
theorem referenceP2_mem_RT2
    (a b c d e f g h i j k l : ℚ) :
    ∃ coeff : Fin 15 → ℚ,
      basisLinRT2 coeff = referenceP2Vector a b c d e f g h i j k l :=
  ⟨referenceP2Coeff a b c d e f g h i j k l,
    referenceP2Vector_reproduced a b c d e f g h i j k l⟩

theorem referenceP2Vector_div
    (a b c d e f g h i j k l : ℚ) :
    divRT2 (basisLinRT2 (referenceP2Coeff a b c d e f g h i j k l)) =
      C (b + i) + C (2 * d + k) * X 0 + C (e + 2 * l) * X 1 := by
  rw [referenceP2Vector_reproduced]
  simp [referenceP2Vector, divRT2, pderiv_X, pderiv_mul, pderiv_pow,
    pderiv_C, map_ofNat]
  ring

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.div_surjective_on_P2
#print axioms HOFVM.PFRTTri.referenceP2Vector_reproduced
#print axioms HOFVM.PFRTTri.referenceP2_mem_RT2
#print axioms HOFVM.PFRTTri.referenceP2Vector_div
