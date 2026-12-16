/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceLebesgueTriangle
import HOFVM.PFRTTri.ReferenceRT2PolynomialMoments
import HOFVM.PFRTTri.ReferenceRT2Conservation
import HOFVM.PFRTTri.ReferenceConservation
import HOFVM.PFRTTri.ReferenceRT1PolynomialAnalytic

/-!
# Measure-level local conservation

The symbolic `r=2` local conservation is transported to the actual
two-dimensional Lebesgue integral of the reference divergence and the actual
one-dimensional reference face integrals.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

theorem actual_local_flux_balanceRT2_volume (c : Fin 15 → ℚ) :
    (∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (mapRatToReal (divRT2 (basisLinRT2 c))) ∂volume)
      = ∑ edge : Fin 3, actualFaceMomentRT2 edge 0 (basisLinRT2 c) := by
  have hcast : ((totalFaceFluxRT2 (basisLinRT2 c) : ℚ) : ℝ)
      = ((divergenceIntegralRT2 (basisLinRT2 c) : ℚ) : ℝ) := by
    rw [local_flux_balanceRT2 c]
  have hdiv : ((divergenceIntegralRT2 (basisLinRT2 c) : ℚ) : ℝ)
      = (∫ z in referenceTriangleSet,
          MvPolynomial.eval
            (fun j : Fin 2 => if j = 0 then z.1 else z.2)
            (mapRatToReal (divRT2 (basisLinRT2 c))) ∂volume) := by
    unfold divergenceIntegralRT2
    rw [← triIntegralR_mapRatToReal (divRT2 (basisLinRT2 c))]
    exact (eval_integral_referenceTriangleSet_volume
      (mapRatToReal (divRT2 (basisLinRT2 c)))).symm
  have hfaces : ((totalFaceFluxRT2 (basisLinRT2 c) : ℚ) : ℝ)
      = ∑ edge : Fin 3, actualFaceMomentRT2 edge 0 (basisLinRT2 c) := by
    simp only [totalFaceFluxRT2, Rat.cast_add, faceMomentRT2_cast_eq_actual]
    norm_num [Fin.sum_univ_three]
  rw [← hdiv, ← hfaces]
  exact hcast.symm

theorem actual_local_flux_balanceRT1_volume (c : Fin 8 → ℚ) :
    (∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (mapRatToReal (divRT1 (basisLin c))) ∂volume)
      = ∑ edge : Fin 3, actualFaceMoment edge 0 (basisLin c) := by
  have hcast : ((totalFaceFlux (basisLin c) : ℚ) : ℝ)
      = ((divergenceIntegral (basisLin c) : ℚ) : ℝ) := by
    rw [local_flux_balance c]
  have hdiv : ((divergenceIntegral (basisLin c) : ℚ) : ℝ)
      = (∫ z in referenceTriangleSet,
          MvPolynomial.eval
            (fun j : Fin 2 => if j = 0 then z.1 else z.2)
            (mapRatToReal (divRT1 (basisLin c))) ∂volume) := by
    unfold divergenceIntegral
    rw [← triIntegralR_mapRatToReal (divRT1 (basisLin c))]
    exact (eval_integral_referenceTriangleSet_volume
      (mapRatToReal (divRT1 (basisLin c)))).symm
  have hfaces : ((totalFaceFlux (basisLin c) : ℚ) : ℝ)
      = ∑ edge : Fin 3, actualFaceMoment edge 0 (basisLin c) := by
    simp only [totalFaceFlux, Rat.cast_add, faceMoment_cast_eq_actual]
    norm_num [Fin.sum_univ_three]
  rw [← hdiv, ← hfaces]
  exact hcast.symm

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.actual_local_flux_balanceRT2_volume
#print axioms HOFVM.PFRTTri.actual_local_flux_balanceRT1_volume
