/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePhysicalFaceMoment
import HOFVM.PFRTTri.ReferenceDyadicIncidence

/-!
# First-level dyadic physical patch conservation

Combines the explicit first-level dyadic face incidence with the finite-patch
physical conservation theorem.  The interior-face moment anti-symmetry remains
the conforming-flux gluing hypothesis.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

lemma dyadicChildJ_det_pos (i : Fin 4) : 0 < (dyadicChildJ i).det := by
  fin_cases i <;> norm_num [dyadicChildJ, triMMatrix, Matrix.det_fin_two]

theorem first_level_dyadic_physical_balanceRT1
    (coeff : Fin 4 → Fin 8 → ℚ)
    (hanti : ∀ x : Fin 4 × Fin 3, x ∉ dyadicBoundary →
      actualFaceMoment (faceMate x).2 0 (basisLin (coeff (faceMate x).1))
        = - actualFaceMoment x.2 0 (basisLin (coeff x.1))) :
    (∑ c : Fin 4,
      ∫ y in affineMapFin (dyadicChildJ c) (dyadicChildV c) ''
          referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (dyadicChildJ c) (dyadicChildV c)
            (ne_of_gt (dyadicChildJ_det_pos c))
            (realVec (basisLin (coeff c))))) ∂volume)
      = ∑ x ∈ dyadicBoundary,
        physicalFaceMoment (dyadicChildJ x.1) (dyadicChildV x.1)
          (ne_of_gt (dyadicChildJ_det_pos x.1)) (basisLin (coeff x.1)) x.2
          (legendre2 0) := by
  apply finite_patch_physical_measure_balance_physicalFaceRT1
    (Cell := Fin 4)
    (J := dyadicChildJ) (v := dyadicChildV)
    (hpos := dyadicChildJ_det_pos)
    (coeff := coeff)
    (boundary := dyadicBoundary) (mate := faceMate)
  · intro x
    exact mem_dyadicBoundary_iff x
  · intro x
    exact faceMate_mate x
  · intro x
    exact hanti x

theorem first_level_dyadic_physical_balanceRT2
    (coeff : Fin 4 → Fin 15 → ℚ)
    (hanti : ∀ x : Fin 4 × Fin 3, x ∉ dyadicBoundary →
      actualFaceMomentRT2 (faceMate x).2 0 (basisLinRT2 (coeff (faceMate x).1))
        = - actualFaceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1))) :
    (∑ c : Fin 4,
      ∫ y in affineMapFin (dyadicChildJ c) (dyadicChildV c) ''
          referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (dyadicChildJ c) (dyadicChildV c)
            (ne_of_gt (dyadicChildJ_det_pos c))
            (realVec (basisLinRT2 (coeff c))))) ∂volume)
      = ∑ x ∈ dyadicBoundary,
        physicalFaceMoment (dyadicChildJ x.1) (dyadicChildV x.1)
          (ne_of_gt (dyadicChildJ_det_pos x.1)) (basisLinRT2 (coeff x.1)) x.2
          (legendre2 0) := by
  apply finite_patch_physical_measure_balance_physicalFaceRT2
    (Cell := Fin 4)
    (J := dyadicChildJ) (v := dyadicChildV)
    (hpos := dyadicChildJ_det_pos)
    (coeff := coeff)
    (boundary := dyadicBoundary) (mate := faceMate)
  · intro x
    exact mem_dyadicBoundary_iff x
  · intro x
    exact faceMate_mate x
  · intro x
    exact hanti x

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.first_level_dyadic_physical_balanceRT1
#print axioms HOFVM.PFRTTri.first_level_dyadic_physical_balanceRT2
