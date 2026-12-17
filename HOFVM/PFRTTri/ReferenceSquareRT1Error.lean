/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineRT1Taylor
import HOFVM.PFRTTri.ReferenceSquareMesh

/-!
# Two-cell RT1 Taylor error over the unit square

Combines the two local affine RT1 Taylor bounds with the two-triangle square
mesh decomposition.  Integrability of the two local error integrands is kept
as an explicit technical hypothesis.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def rt1TaylorErrorFunction
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (U0 U1 : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun y => ∑ j : Fin 2,
    (piolaSmoothFlux J v U0 U1 y j -
      MvPolynomial.eval (fun i : Fin 2 => y i)
        (piolaFlux J v hdet
          (rt1FieldComponent (referenceP1TaylorCoeffR U0 U1)) j)) ^ 2

lemma Jdown_det_ne_zero : Jdown.det ≠ 0 := by
  norm_num [Jdown, Matrix.det_fin_two]

theorem two_cell_unitSquare_RT1_taylor_L2_le
    (Uu0 Uu1 Ud0 Ud1 : (Fin 2 → ℝ) → ℝ)
    (huu0 : ContDiff ℝ 2 Uu0) (huu1 : ContDiff ℝ 2 Uu1)
    (hud0 : ContDiff ℝ 2 Ud0) (hud1 : ContDiff ℝ 2 Ud1)
    {Muu0 Muu1 Mud0 Mud1 : ℝ}
    (hMuu0 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 Uu0 x‖ ≤ Muu0)
    (hMuu1 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 Uu1 x‖ ≤ Muu1)
    (hMud0 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 Ud0 x‖ ≤ Mud0)
    (hMud1 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 Ud1 x‖ ≤ Mud1)
    (hintUp : IntegrableOn
      (rt1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (by norm_num) Uu0 Uu1) upImage volume)
    (hintDown : IntegrableOn
      (rt1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
        Jdown_det_ne_zero Ud0 Ud1) downImage volume) :
    (∫ y in unitSquare,
      upDownPiecewise
        (rt1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (by norm_num) Uu0 Uu1)
        (rt1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
          Jdown_det_ne_zero Ud0 Ud1) y ∂volume)
      ≤ (Muu0 ^ 2 + Muu1 ^ 2) / 4 + (Mud0 ^ 2 + Mud1 ^ 2) / 4 := by
  have hup_raw := affineImage_RT1_taylor_L2_le_simplified Uu0 Uu1
    (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (by norm_num) huu0 huu1
    (by norm_num : (0 : ℝ) ≤ 1) hMuu0 hMuu1 referenceTriangleSetFin_norm_le_one
  have hdown_raw := affineImage_RT1_taylor_L2_le_simplified Ud0 Ud1
    Jdown (fun _ : Fin 2 => (1 : ℝ)) Jdown_det_ne_zero hud0 hud1
    (by norm_num : (0 : ℝ) ≤ 1) hMud0 hMud1 referenceTriangleSetFin_norm_le_one
  have hup : (∫ y in upImage,
      rt1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (by norm_num) Uu0 Uu1 y ∂volume)
      ≤ (Muu0 ^ 2 + Muu1 ^ 2) / 4 := by
    have h := hup_raw
    have hfactor : matrixNormSq2 (1 : Matrix (Fin 2) (Fin 2) ℝ) /
        |(1 : Matrix (Fin 2) (Fin 2) ℝ).det| = 2 := by
      norm_num [matrixNormSq2, Matrix.det_fin_two]
    rw [hfactor] at h
    have hR : 2 * ((Muu0 * 1 ^ 2 / 2) ^ 2
          + (Muu1 * 1 ^ 2 / 2) ^ 2) * (1 / 2) = (Muu0 ^ 2 + Muu1 ^ 2) / 4 := by
      ring
    rw [hR] at h
    simpa [upImage, rt1TaylorErrorFunction] using h
  have hdown : (∫ y in downImage,
      rt1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
        Jdown_det_ne_zero Ud0 Ud1 y ∂volume)
      ≤ (Mud0 ^ 2 + Mud1 ^ 2) / 4 := by
    have h := hdown_raw
    have hfactor : matrixNormSq2 Jdown / |Jdown.det| = 2 := by
      norm_num [matrixNormSq2, Jdown, Matrix.det_fin_two]
    rw [hfactor] at h
    have hR : 2 * ((Mud0 * 1 ^ 2 / 2) ^ 2
          + (Mud1 * 1 ^ 2 / 2) ^ 2) * (1 / 2) = (Mud0 ^ 2 + Mud1 ^ 2) / 4 := by
      ring
    rw [hR] at h
    simpa [downImage, rt1TaylorErrorFunction] using h
  have hsplit := setIntegral_unitSquare_piecewise_eq_sum
    (rt1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (by norm_num) Uu0 Uu1)
    (rt1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
      Jdown_det_ne_zero Ud0 Ud1) hintUp hintDown
  rw [hsplit]
  exact add_le_add hup hdown

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_RT1_taylor_L2_le
