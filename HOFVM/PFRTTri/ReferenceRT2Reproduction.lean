/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2Moments

/-!
# `r=2` exact reproduction statements

Every quadratic vector field has a unique `RT_2` coefficient vector, and every
quadratic scalar pressure is the divergence of some reference `RT_2` flux.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

theorem referenceP2_flux_unique
    (a b c d e f g h i j k l : ℚ) :
    ∃! coeff : Fin 15 → ℚ,
      basisLinRT2 coeff = referenceP2Vector a b c d e f g h i j k l := by
  refine ⟨referenceP2Coeff a b c d e f g h i j k l,
    referenceP2Vector_reproduced a b c d e f g h i j k l, ?_⟩
  intro coeff hcoeff
  exact basisLinRT2_injective
    (hcoeff.trans
      (referenceP2Vector_reproduced a b c d e f g h i j k l).symm)

theorem referenceP2Pressure_reproduced
    (a b c d e f : ℚ) :
    ∃ coeff : Fin 15 → ℚ,
      divRT2 (basisLinRT2 coeff) =
        C a + C b * X 0 + C c * X 1
          + C d * X 0 ^ 2 + C e * (X 0 * X 1) + C f * X 1 ^ 2 :=
  div_surjective_on_P2 a b c d e f

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referenceP2_flux_unique
#print axioms HOFVM.PFRTTri.referenceP2Pressure_reproduced
