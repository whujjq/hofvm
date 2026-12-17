/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceSquareRT1Error
import HOFVM.PFRTTri.ReferenceAffineRT2Taylor

/-!
# Two-cell RT2 Taylor error over the unit square

Combines the two local affine RT2 Taylor bounds over the two-triangle unit
square mesh.  Local error integrands are proved continuous and hence
integrable on the compact cells.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def rt2TaylorErrorFunction
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (U0 U1 : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun y => ∑ j : Fin 2,
    (piolaSmoothFlux J v U0 U1 y j -
      MvPolynomial.eval (fun i : Fin 2 => y i)
        (piolaFlux J v hdet
          (rt2FieldComponent (referenceP2TaylorCoeffR U0 U1)) j)) ^ 2

lemma continuous_rt2TaylorErrorFunction
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (U0 U1 : (Fin 2 → ℝ) → ℝ)
    (hflux : ∀ j : Fin 2, Continuous (fun y : Fin 2 → ℝ =>
      piolaSmoothFlux J v U0 U1 y j)) :
    Continuous (rt2TaylorErrorFunction J v hdet U0 U1) := by
  unfold rt2TaylorErrorFunction
  apply continuous_finsetSum
  intro j _
  apply Continuous.pow
  apply Continuous.sub
  · exact hflux j
  · simpa using MvPolynomial.continuous_eval
      (p := piolaFlux J v hdet
        (rt2FieldComponent (referenceP2TaylorCoeffR U0 U1)) j)

lemma integrableOn_up_rt2TaylorErrorFunction
    (U0 U1 : (Fin 2 → ℝ) → ℝ)
    (hU0 : ContDiff ℝ 3 U0) (hU1 : ContDiff ℝ 3 U1) :
    IntegrableOn
      (rt2TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (by norm_num) U0 U1) upImage volume := by
  apply ContinuousOn.integrableOn_compact
  · simpa [upImage] using referenceTriangleSetFin_isCompact.image
      (affineMapFin_continuous (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)
  · exact (continuous_rt2TaylorErrorFunction
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (by norm_num) U0 U1
      (fun j => continuous_piolaSmoothFlux_one_zero U0 U1
        hU0.continuous hU1.continuous j)).continuousOn

lemma integrableOn_down_rt2TaylorErrorFunction
    (U0 U1 : (Fin 2 → ℝ) → ℝ)
    (hU0 : ContDiff ℝ 3 U0) (hU1 : ContDiff ℝ 3 U1) :
    IntegrableOn
      (rt2TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
        Jdown_det_ne_zero U0 U1) downImage volume := by
  apply ContinuousOn.integrableOn_compact
  · simpa [downImage] using referenceTriangleSetFin_isCompact.image
      (affineMapFin_continuous Jdown (fun _ : Fin 2 => (1 : ℝ)))
  · exact (continuous_rt2TaylorErrorFunction
      Jdown (fun _ : Fin 2 => (1 : ℝ)) Jdown_det_ne_zero U0 U1
      (fun j => continuous_piolaSmoothFlux_down U0 U1
        hU0.continuous hU1.continuous j)).continuousOn

theorem two_cell_unitSquare_RT2_taylor_L2_le
    (Uu0 Uu1 Ud0 Ud1 : (Fin 2 → ℝ) → ℝ)
    (huu0 : ContDiff ℝ 3 Uu0) (huu1 : ContDiff ℝ 3 Uu1)
    (hud0 : ContDiff ℝ 3 Ud0) (hud1 : ContDiff ℝ 3 Ud1)
    {Muu0 Muu1 Mud0 Mud1 : ℝ}
    (hMuu0 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 Uu0 x‖ ≤ Muu0)
    (hMuu1 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 Uu1 x‖ ≤ Muu1)
    (hMud0 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 Ud0 x‖ ≤ Mud0)
    (hMud1 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 Ud1 x‖ ≤ Mud1) :
    (∫ y in unitSquare,
      upDownPiecewise
        (rt2TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (by norm_num) Uu0 Uu1)
        (rt2TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
          Jdown_det_ne_zero Ud0 Ud1) y ∂volume)
      ≤ (Muu0 ^ 2 + Muu1 ^ 2) / 36 + (Mud0 ^ 2 + Mud1 ^ 2) / 36 := by
  have hup_raw := affineImage_RT2_taylor_L2_le_simplified Uu0 Uu1
    (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (by norm_num) huu0 huu1
    (by norm_num : (0 : ℝ) ≤ 1) hMuu0 hMuu1 referenceTriangleSetFin_norm_le_one
  have hdown_raw := affineImage_RT2_taylor_L2_le_simplified Ud0 Ud1
    Jdown (fun _ : Fin 2 => (1 : ℝ)) Jdown_det_ne_zero hud0 hud1
    (by norm_num : (0 : ℝ) ≤ 1) hMud0 hMud1 referenceTriangleSetFin_norm_le_one
  have hup : (∫ y in upImage,
      rt2TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (by norm_num) Uu0 Uu1 y ∂volume)
      ≤ (Muu0 ^ 2 + Muu1 ^ 2) / 36 := by
    have h := hup_raw
    have hfactor : matrixNormSq2 (1 : Matrix (Fin 2) (Fin 2) ℝ) /
        |(1 : Matrix (Fin 2) (Fin 2) ℝ).det| = 2 := by
      norm_num [matrixNormSq2, Matrix.det_fin_two]
    rw [hfactor] at h
    have hR : 2 * ((Muu0 * 1 ^ 3 / 6) ^ 2 + (Muu1 * 1 ^ 3 / 6) ^ 2) * (1 / 2)
        = (Muu0 ^ 2 + Muu1 ^ 2) / 36 := by
      ring
    rw [hR] at h
    simpa [upImage, rt2TaylorErrorFunction] using h
  have hdown : (∫ y in downImage,
      rt2TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
        Jdown_det_ne_zero Ud0 Ud1 y ∂volume)
      ≤ (Mud0 ^ 2 + Mud1 ^ 2) / 36 := by
    have h := hdown_raw
    have hfactor : matrixNormSq2 Jdown / |Jdown.det| = 2 := by
      norm_num [matrixNormSq2, Jdown, Matrix.det_fin_two]
    rw [hfactor] at h
    have hR : 2 * ((Mud0 * 1 ^ 3 / 6) ^ 2 + (Mud1 * 1 ^ 3 / 6) ^ 2) * (1 / 2)
        = (Mud0 ^ 2 + Mud1 ^ 2) / 36 := by
      ring
    rw [hR] at h
    simpa [downImage, rt2TaylorErrorFunction] using h
  have hintUp := integrableOn_up_rt2TaylorErrorFunction Uu0 Uu1 huu0 huu1
  have hintDown := integrableOn_down_rt2TaylorErrorFunction Ud0 Ud1 hud0 hud1
  have hsplit := setIntegral_unitSquare_piecewise_eq_sum
    (rt2TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (by norm_num) Uu0 Uu1)
    (rt2TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
      Jdown_det_ne_zero Ud0 Ud1) hintUp hintDown
  rw [hsplit]
  exact add_le_add hup hdown

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_RT2_taylor_L2_le
