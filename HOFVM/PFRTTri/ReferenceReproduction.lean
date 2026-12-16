/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT1Integrals

/-!
# Reference `RT_1` polynomial reproduction

The scaled reference `RT_1` basis contains all vector fields with linear
components (i.e. `(P_1)^2`).  This is the first local polynomial-reproduction
building block for the P3 approximation analysis; it is not a global error
estimate.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

/-- Explicit vector field with linear components over the reference triangle. -/
noncomputable def referenceP1Vector (a b c d e f : ℚ) : VecPoly :=
  (C a + C b * X 0 + C c * X 1,
    C d + C e * X 0 + C f * X 1)

/-- Coefficients in the scaled `RT_1` basis representing `referenceP1Vector`. -/
noncomputable def referenceP1Coeff (a b c d e f : ℚ) : Fin 8 → ℚ :=
  ![a, b, c, d, e, f, 0, 0]

theorem referenceP1Vector_reproduced (a b c d e f : ℚ) :
    basisLin (referenceP1Coeff a b c d e f) =
      referenceP1Vector a b c d e f := by
  simp [basisLin, referenceP1Coeff, referenceP1Vector, basisRT1,
    Fin.sum_univ_succ, smul_eq_C_mul, add_assoc]

/-- Every vector field with `P_1` components lies in the reference `RT_1`
span (degree-1 vector polynomial reproduction). -/
theorem referenceP1_mem_RT1 (a b c d e f : ℚ) :
    ∃ coeff : Fin 8 → ℚ,
      basisLin coeff = referenceP1Vector a b c d e f :=
  ⟨referenceP1Coeff a b c d e f, referenceP1Vector_reproduced a b c d e f⟩

/-- Unique `RT_1` coefficient vector for every vector field with `P_1`
components. -/
theorem referenceP1_flux_unique (a b c d e f : ℚ) :
    ∃! coeff : Fin 8 → ℚ,
      basisLin coeff = referenceP1Vector a b c d e f := by
  refine ⟨referenceP1Coeff a b c d e f,
    referenceP1Vector_reproduced a b c d e f, ?_⟩
  intro coeff hcoeff
  exact basisLin_injective
    (hcoeff.trans (referenceP1Vector_reproduced a b c d e f).symm)

/-- Divergence compatibility of the reproduced linear vector field. -/
theorem referenceP1Vector_div (a b c d e f : ℚ) :
    divRT1 (basisLin (referenceP1Coeff a b c d e f)) = C (b + f) := by
  rw [referenceP1Vector_reproduced]
  simp [referenceP1Vector, divRT1, pderiv_X, pderiv_one]

/-- Every `P_1` scalar pressure is the divergence of some reference `RT_1`
flux (explicit pressure reproduction statement). -/
theorem referenceP1Pressure_reproduced (a b c : ℚ) :
    ∃ coeff : Fin 8 → ℚ,
      divRT1 (basisLin coeff) = C a + C b * X 0 + C c * X 1 :=
  div_surjective_on_P1 a b c

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referenceP1Vector_reproduced
#print axioms HOFVM.PFRTTri.referenceP1_mem_RT1
#print axioms HOFVM.PFRTTri.referenceP1_flux_unique
#print axioms HOFVM.PFRTTri.referenceP1Vector_div
#print axioms HOFVM.PFRTTri.referenceP1Pressure_reproduced
