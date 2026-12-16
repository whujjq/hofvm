/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.LocalConstraintRT1
import HOFVM.PFRTTri.ReferenceRT1

/-!
# Reference `RT_1` divergence-matrix compatibility

The explicit `3 × 8` matrix `divergenceMatrixRT1` is shown to be exactly the
matrix of `divRT1` on the scaled reference `RT_1` basis, with pressure basis
`(1, x, y)`.  This closes the reference differential-compatibility step
between `ReferenceRT1.lean` and `LocalConstraintRT1.lean`.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

theorem divergenceMatrixRT1_apply (j : Fin 8) :
    MvPolynomial.map (algebraMap ℚ ℝ) (divRT1 (basisRT1 j)) =
      C (divergenceMatrixRT1 0 j)
        + C (divergenceMatrixRT1 1 j) * X (0 : Fin 2)
        + C (divergenceMatrixRT1 2 j) * X (1 : Fin 2) := by
  have h := div_basisRT1
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  fin_cases j <;>
    simp [divergenceMatrixRT1, h0, h1, h2, h3, h4, h5, h6, h7,
      MvPolynomial.map_C, MvPolynomial.map_X]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.divergenceMatrixRT1_apply
