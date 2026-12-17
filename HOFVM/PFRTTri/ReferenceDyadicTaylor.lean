/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicScaling
import HOFVM.PFRTTri.ReferenceFinitePatchTaylor

/-!
# Dyadic pressure Taylor sum bounds

Combines the local affine P1 Taylor bound with the scalar dyadic Jacobian
scaling to bound the sum of cell-wise pressure squared L2 errors.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

theorem dyadic_P1_pressure_sum_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    {M : ℝ} (hM : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M)
    (d : ℕ) :
    (∑ c : Fin d → Fin 4,
      ∫ y in dyadicMap d c '' referenceTriangleSetFin,
        (u y - MvPolynomial.eval (fun j : Fin 2 => y j)
          (piolaPressure (dyadicJ d c) (dyadicV d c)
            (dyadicJ_det_ne_zero d c)
            (referenceP1ScalarPoly
              (fun x : Fin 2 → ℝ => u (dyadicMap d c x))))) ^ 2 ∂volume)
    ≤ ∑ c : Fin d → Fin 4,
        |(dyadicJ d c).det| *
          ((((1 / 2) ^ d) ^ 2 * M) * 1 ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2) := by
  have hU : ∀ c : Fin d → Fin 4,
      ContDiff ℝ 2 (fun x : Fin 2 → ℝ =>
        u (affineMapFin (dyadicJ d c) (dyadicV d c) x)) := by
    intro c
    simpa [dyadicMap, Function.comp_def] using hu.comp (contDiff_dyadicMap d c)
  have hhpos : ∀ c : Fin d → Fin 4, (0 : ℝ) ≤ 1 := fun _ => by norm_num
  have hbound := finite_patch_P1_pressure_taylor_L2_le
    (Cell := Fin d → Fin 4) (u := fun _ => u)
    (J := fun c => dyadicJ d c) (v := fun c => dyadicV d c)
    (hdet := fun c => dyadicJ_det_ne_zero d c)
    (hU := hU) (hh := hhpos)
    (hM := fun c x hx => by
      simpa [dyadicMap] using
        norm_iteratedFDeriv_dyadicMap_pullback_le_on u 2 hu hM d c hx)
    (hdiam := fun _ x hx => by simpa using referenceTriangleSetFin_norm_le_one x hx)
  simpa [dyadicMap] using hbound

theorem dyadic_P2_pressure_sum_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    {M : ℝ} (hM : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 3 u y‖ ≤ M)
    (d : ℕ) :
    (∑ c : Fin d → Fin 4,
      ∫ y in dyadicMap d c '' referenceTriangleSetFin,
        (u y - MvPolynomial.eval (fun j : Fin 2 => y j)
          (piolaPressure (dyadicJ d c) (dyadicV d c)
            (dyadicJ_det_ne_zero d c)
            (referenceP2ScalarPoly
              (fun x : Fin 2 → ℝ => u (dyadicMap d c x))))) ^ 2 ∂volume)
    ≤ ∑ c : Fin d → Fin 4,
        |(dyadicJ d c).det| *
          ((((1 / 2) ^ d) ^ 3 * M) * 1 ^ 3 / (6 : ℝ)) ^ 2 * (1 / 2) := by
  have hU : ∀ c : Fin d → Fin 4,
      ContDiff ℝ 3 (fun x : Fin 2 → ℝ =>
        u (affineMapFin (dyadicJ d c) (dyadicV d c) x)) := by
    intro c
    simpa [dyadicMap, Function.comp_def] using
      hu.comp (contDiff_affineMapFin (dyadicJ d c) (dyadicV d c))
  have hhpos : ∀ c : Fin d → Fin 4, (0 : ℝ) ≤ 1 := fun _ => by norm_num
  have hbound := finite_patch_P2_pressure_taylor_L2_le
    (Cell := Fin d → Fin 4) (u := fun _ => u)
    (J := fun c => dyadicJ d c) (v := fun c => dyadicV d c)
    (hdet := fun c => dyadicJ_det_ne_zero d c)
    (hU := hU) (hh := hhpos)
    (hM := fun c x hx => by
      simpa [dyadicMap] using
        norm_iteratedFDeriv_dyadicMap_pullback_le_on u 3 hu hM d c hx)
    (hdiam := fun _ x hx => by
      simpa using referenceTriangleSetFin_norm_le_one x hx)
  simpa [dyadicMap] using hbound

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dyadic_P2_pressure_sum_le
#print axioms HOFVM.PFRTTri.dyadic_P1_pressure_sum_le
