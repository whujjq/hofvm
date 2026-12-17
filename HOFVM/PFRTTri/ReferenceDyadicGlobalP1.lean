/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicTaylor
import HOFVM.PFRTTri.ReferenceSquareP1Error
import HOFVM.PFRTTri.ReferenceFinitePartition

/-!
# Global P1 pressure error on a dyadic mesh

Defines the piecewise global P1 pressure Taylor error as a sum of cell
indicators and identifies its integral over the reference triangle with the
sum of cell-wise errors.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

lemma dyadicCellSet_measurable (n : ℕ) (c : Fin n → Fin 4) :
    MeasurableSet (dyadicMap n c '' referenceTriangleSetFin) := by
  unfold dyadicMap
  exact measurableSet_affineImage_referenceTriangleSetFin (dyadicJ n c) (dyadicV n c)

lemma dyadicCellSet_compact (n : ℕ) (c : Fin n → Fin 4) :
    IsCompact (dyadicMap n c '' referenceTriangleSetFin) := by
  unfold dyadicMap
  exact referenceTriangleSetFin_isCompact.image
    (affineMapFin_continuous (dyadicJ n c) (dyadicV n c))

lemma integrableOn_indicator_dyadicCellSet
    (n : ℕ) (c : Fin n → Fin 4) {e : (Fin 2 → ℝ) → ℝ} (he : Continuous e) :
    IntegrableOn ((dyadicMap n c '' referenceTriangleSetFin).indicator e)
      referenceTriangleSetFin volume := by
  have hsub := dyadicCellSet_subset n c
  have hcompact := dyadicCellSet_compact n c
  have hInt : IntegrableOn e (dyadicMap n c '' referenceTriangleSetFin) volume :=
    he.continuousOn.integrableOn_compact hcompact
  rw [IntegrableOn]
  rw [integrable_indicator_iff (μ := volume.restrict referenceTriangleSetFin)
    (dyadicCellSet_measurable n c)]
  have hrest : (volume.restrict referenceTriangleSetFin).restrict
      (dyadicMap n c '' referenceTriangleSetFin)
      = volume.restrict (dyadicMap n c '' referenceTriangleSetFin) := by
    rw [Measure.restrict_restrict (dyadicCellSet_measurable n c)]
    congr 1
    exact Set.inter_eq_left.mpr hsub
  simpa [IntegrableOn, hrest] using hInt

noncomputable def dyadicP1GlobalError
    (u : (Fin 2 → ℝ) → ℝ) (d : ℕ) : (Fin 2 → ℝ) → ℝ :=
  fun y => ∑ c : Fin d → Fin 4,
    (dyadicMap d c '' referenceTriangleSetFin).indicator
      (p1TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
        (dyadicJ_det_ne_zero d c) u) y

theorem dyadicP1GlobalError_integral_eq_sum
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicP1GlobalError u d y ∂volume)
      = ∑ c : Fin d → Fin 4,
          ∫ y in dyadicMap d c '' referenceTriangleSetFin,
            (p1TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
              (dyadicJ_det_ne_zero d c) u) y ∂volume := by
  unfold dyadicP1GlobalError
  apply setIntegral_piecewise_sum_eq_sum
    (hsub := fun c => dyadicCellSet_subset d c)
    (hmeas := fun c => dyadicCellSet_measurable d c)
    (hint := fun c => integrableOn_indicator_dyadicCellSet d c
      ((continuous_p1TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
        (dyadicJ_det_ne_zero d c) u hu.continuous)))

theorem dyadicP1GlobalError_integral_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    {M : ℝ} (hM : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M)
    (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicP1GlobalError u d y ∂volume)
      ≤ ∑ c : Fin d → Fin 4,
          |(dyadicJ d c).det| *
            ((((1 / 2) ^ d) ^ 2 * M) * 1 ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2) := by
  rw [dyadicP1GlobalError_integral_eq_sum u hu d]
  simpa [p1TaylorErrorFunction, dyadicMap] using
    dyadic_P1_pressure_sum_le u hu hM d

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dyadicP1GlobalError_integral_le
#print axioms HOFVM.PFRTTri.dyadicP1GlobalError_integral_eq_sum
