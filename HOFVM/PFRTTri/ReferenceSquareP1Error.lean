/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceSquareRT1Error

/-!
# Two-cell P1 pressure Taylor error over the unit square

Combines the two local affine P1 Taylor bounds over the two-triangle unit
square mesh.  The local error integrands are proved continuous and hence
integrable on the compact cells.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def p1TaylorErrorFunction
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (u : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun y => (u y - MvPolynomial.eval (fun i : Fin 2 => y i)
    (piolaPressure J v hdet
      (referenceP1ScalarPoly (fun x : Fin 2 → ℝ => u (affineMapFin J v x))))) ^ 2

lemma continuous_p1TaylorErrorFunction
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (u : (Fin 2 → ℝ) → ℝ) (hu : Continuous u) :
    Continuous (p1TaylorErrorFunction J v hdet u) := by
  unfold p1TaylorErrorFunction
  apply Continuous.pow
  apply Continuous.sub hu
  simpa using MvPolynomial.continuous_eval
    (p := piolaPressure J v hdet
      (referenceP1ScalarPoly (fun x : Fin 2 → ℝ => u (affineMapFin J v x))))

lemma integrableOn_up_p1TaylorErrorFunction
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) :
    IntegrableOn
      (p1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (by norm_num) u) upImage volume := by
  apply ContinuousOn.integrableOn_compact
  · simpa [upImage] using referenceTriangleSetFin_isCompact.image
      (affineMapFin_continuous (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)
  · exact (continuous_p1TaylorErrorFunction
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (by norm_num) u hu.continuous).continuousOn

lemma integrableOn_down_p1TaylorErrorFunction
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) :
    IntegrableOn
      (p1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
        Jdown_det_ne_zero u) downImage volume := by
  apply ContinuousOn.integrableOn_compact
  · simpa [downImage] using referenceTriangleSetFin_isCompact.image
      (affineMapFin_continuous Jdown (fun _ : Fin 2 => (1 : ℝ)))
  · exact (continuous_p1TaylorErrorFunction
      Jdown (fun _ : Fin 2 => (1 : ℝ)) Jdown_det_ne_zero u hu.continuous).continuousOn

theorem two_cell_unitSquare_P1_taylor_L2_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    {Mup Mdown : ℝ}
    (hMup : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 u x‖ ≤ Mup)
    (hMdown : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (fun z : Fin 2 → ℝ =>
        u (affineMapFin Jdown (fun _ : Fin 2 => (1 : ℝ)) z)) x‖ ≤ Mdown) :
    (∫ y in unitSquare,
      upDownPiecewise
        (p1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (by norm_num) u)
        (p1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
          Jdown_det_ne_zero u) y ∂volume)
      ≤ Mup ^ 2 / 8 + Mdown ^ 2 / 8 := by
  have hMup' : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 (fun z : Fin 2 → ℝ =>
        u (affineMapFin (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 z)) x‖ ≤ Mup := by
    simpa [affineMapFin_one_zero] using hMup
  have hup_raw := affineImage_P1_taylor_L2_le u
    (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (by norm_num)
    (by simpa [affineMapFin_one_zero] using hu)
    (by norm_num : (0 : ℝ) ≤ 1) hMup' referenceTriangleSetFin_norm_le_one
  have hudown : ContDiff ℝ 2 (fun z : Fin 2 → ℝ =>
      u (affineMapFin Jdown (fun _ : Fin 2 => (1 : ℝ)) z)) := by
    simpa [affineMapFin, Function.comp_def] using
      (hu.comp (contDiff_const.add
        ((Matrix.toLin' Jdown).toContinuousLinearMap.contDiff)))
  have hdown_raw := affineImage_P1_taylor_L2_le u
    Jdown (fun _ : Fin 2 => (1 : ℝ)) Jdown_det_ne_zero hudown
    (by norm_num : (0 : ℝ) ≤ 1) hMdown referenceTriangleSetFin_norm_le_one
  have hup : (∫ y in upImage,
      p1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (by norm_num) u y ∂volume)
      ≤ Mup ^ 2 / 8 := by
    have h := hup_raw
    have hR : |(1 : Matrix (Fin 2) (Fin 2) ℝ).det| *
        (Mup * 1 ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2) = Mup ^ 2 / 8 := by
      norm_num [Matrix.det_fin_two]
      ring
    rw [hR] at h
    simpa [upImage, p1TaylorErrorFunction] using h
  have hdown : (∫ y in downImage,
      p1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
        Jdown_det_ne_zero u y ∂volume)
      ≤ Mdown ^ 2 / 8 := by
    have h := hdown_raw
    have hR : |Jdown.det| *
        (Mdown * 1 ^ 2 / (2 : ℝ)) ^ 2 * (1 / 2) = Mdown ^ 2 / 8 := by
      norm_num [Jdown, Matrix.det_fin_two]
      ring
    rw [hR] at h
    simpa [downImage, p1TaylorErrorFunction] using h
  have hintUp := integrableOn_up_p1TaylorErrorFunction u hu
  have hintDown := integrableOn_down_p1TaylorErrorFunction u hu
  have hsplit := setIntegral_unitSquare_piecewise_eq_sum
    (p1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (by norm_num) u)
    (p1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
      Jdown_det_ne_zero u) hintUp hintDown
  rw [hsplit]
  exact add_le_add hup hdown

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_P1_taylor_L2_le
