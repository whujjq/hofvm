/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePiolaWeakDivergence
import HOFVM.PFRTTri.ReferenceMeasureConservation

/-!
# Physical local conservation under the affine Piola map

For reference `RT_1`/`RT_2` fields with rational coefficients, the integral of
the physical divergence of the Piola-transported flux equals the sum of the
actual reference face moments.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def realVec (q : VecPoly) : Fin 2 → R2PolyR :=
  fun l => mapRatToReal (if l = 0 then q.1 else q.2)

lemma mapRatToReal_pderiv (q : R2Poly) (i : Fin 2) :
    MvPolynomial.pderiv i (mapRatToReal q) =
      mapRatToReal (MvPolynomial.pderiv i q) := by
  simpa [mapRatToReal] using
    (MvPolynomial.pderiv_map (φ := algebraMap ℚ ℝ) (f := q) (i := i))

lemma divVec_realVec (q : VecPoly) :
    divVec (realVec q) = mapRatToReal (divRT1 q) := by
  simp [divVec, realVec, divRT1, mapRatToReal_pderiv, Fin.sum_univ_two]

lemma divVec_realVecRT2 (q : VecPoly) :
    divVec (realVec q) = mapRatToReal (divRT2 q) := by
  simp [divVec, realVec, divRT2, mapRatToReal_pderiv, Fin.sum_univ_two]

lemma piolaPressure_one
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0) :
    piolaPressure J v hdet (1 : R2PolyR) = 1 := by
  apply affinePullback_injective J v hdet
  rw [affinePullback_piolaPressure]
  simp [affinePullback]

theorem physical_local_flux_balanceRT1
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det) (c : Fin 8 → ℚ) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => y j)
        (divVec (piolaFlux J v (ne_of_gt hpos)
          (realVec (basisLin c))))) =
      ∑ edge : Fin 3, actualFaceMoment edge 0 (basisLin c) := by
  let qref : Fin 2 → R2PolyR := realVec (basisLin c)
  have hp1 : piolaPressure J v (ne_of_gt hpos) (1 : R2PolyR) = 1 :=
    piolaPressure_one J v (ne_of_gt hpos)
  have hweak := piola_weak_divergence_transport_eq J v hpos qref (1 : R2PolyR)
  have hweak' : (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux J v (ne_of_gt hpos) qref)))
      = ∫ x in referenceTriangleSetFin,
          MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) := by
    rw [hp1] at hweak
    simpa using hweak
  have hdiv : divVec qref = mapRatToReal (divRT1 (basisLin c)) :=
    divVec_realVec (basisLin c)
  calc
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux J v (ne_of_gt hpos) (realVec (basisLin c)))))
        = ∫ x in referenceTriangleSetFin,
            MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) := hweak'
    _ = triIntegralR (mapRatToReal (divRT1 (basisLin c))) := by
          rw [hdiv, eval_integral_referenceTriangleSetFin]
    _ = (triIntegral (divRT1 (basisLin c)) : ℝ) :=
          triIntegralR_mapRatToReal (divRT1 (basisLin c))
    _ = ∑ edge : Fin 3, actualFaceMoment edge 0 (basisLin c) := by
          rw [← triIntegralR_mapRatToReal (divRT1 (basisLin c))]
          have hbal := actual_local_flux_balanceRT1_volume c
          rw [eval_integral_referenceTriangleSet_volume] at hbal
          exact hbal

theorem physical_local_flux_balanceRT2
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det) (c : Fin 15 → ℚ) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => y j)
        (divVec (piolaFlux J v (ne_of_gt hpos)
          (realVec (basisLinRT2 c))))) =
      ∑ edge : Fin 3, actualFaceMomentRT2 edge 0 (basisLinRT2 c) := by
  let qref : Fin 2 → R2PolyR := realVec (basisLinRT2 c)
  have hp1 : piolaPressure J v (ne_of_gt hpos) (1 : R2PolyR) = 1 :=
    piolaPressure_one J v (ne_of_gt hpos)
  have hweak := piola_weak_divergence_transport_eq J v hpos qref (1 : R2PolyR)
  have hweak' : (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux J v (ne_of_gt hpos) qref)))
      = ∫ x in referenceTriangleSetFin,
          MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) := by
    rw [hp1] at hweak
    simpa using hweak
  have hdiv : divVec qref = mapRatToReal (divRT2 (basisLinRT2 c)) :=
    divVec_realVecRT2 (basisLinRT2 c)
  calc
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux J v (ne_of_gt hpos) (realVec (basisLinRT2 c)))))
        = ∫ x in referenceTriangleSetFin,
            MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) := hweak'
    _ = triIntegralR (mapRatToReal (divRT2 (basisLinRT2 c))) := by
          rw [hdiv, eval_integral_referenceTriangleSetFin]
    _ = (triIntegral (divRT2 (basisLinRT2 c)) : ℝ) :=
          triIntegralR_mapRatToReal (divRT2 (basisLinRT2 c))
    _ = ∑ edge : Fin 3, actualFaceMomentRT2 edge 0 (basisLinRT2 c) := by
          rw [← triIntegralR_mapRatToReal (divRT2 (basisLinRT2 c))]
          have hbal := actual_local_flux_balanceRT2_volume c
          rw [eval_integral_referenceTriangleSet_volume] at hbal
          exact hbal

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.physical_local_flux_balanceRT1
#print axioms HOFVM.PFRTTri.physical_local_flux_balanceRT2
