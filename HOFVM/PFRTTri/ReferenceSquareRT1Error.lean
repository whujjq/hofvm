/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineRT1Taylor
import HOFVM.PFRTTri.ReferenceSquareMesh

/-!
# Two-cell RT1 Taylor error over the unit square

Combines the two local affine RT1 Taylor bounds with the two-triangle square
mesh decomposition.  The two local error integrands are proved continuous and
hence integrable on the compact cells.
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

lemma affineMapFin_down_invFun (y : Fin 2 → ℝ) :
    Function.invFun (affineMapFin Jdown (fun _ : Fin 2 => (1 : ℝ))) y
      = fun j => 1 - y j := by
  have hinj := affineMapFin_injective Jdown (fun _ : Fin 2 => (1 : ℝ))
    Jdown_det_ne_zero
  have hleft := Function.leftInverse_invFun hinj (fun j => 1 - y j)
  have hF : affineMapFin Jdown (fun _ : Fin 2 => (1 : ℝ))
      (fun j => 1 - y j) = y := by
    rw [affineMapFin_down_apply]
    funext j
    ring
  rw [hF] at hleft
  exact hleft

lemma piolaSmoothFlux_one_zero_apply
    (U0 U1 : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) (j : Fin 2) :
    piolaSmoothFlux (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 U0 U1 y j
      = if j = 0 then U0 y else U1 y := by
  unfold piolaSmoothFlux
  have hinv : Function.invFun
      (affineMapFin (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) y = y := by
    have h := Function.leftInverse_invFun
      (affineMapFin_injective (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (by norm_num)) y
    simpa [affineMapFin_one_zero] using h
  simp [hinv, affineMapFin_one_zero, Matrix.det_one]

lemma piolaSmoothFlux_down_apply
    (U0 U1 : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) (j : Fin 2) :
    piolaSmoothFlux Jdown (fun _ : Fin 2 => (1 : ℝ)) U0 U1 y j
      = -(if j = 0 then U0 (fun k => 1 - y k) else U1 (fun k => 1 - y k)) := by
  unfold piolaSmoothFlux
  rw [affineMapFin_down_invFun y]
  fin_cases j <;> simp [Jdown, Matrix.det_fin_two, Matrix.mulVec, Fin.sum_univ_two]


lemma continuous_piolaSmoothFlux_one_zero
    (U0 U1 : (Fin 2 → ℝ) → ℝ) (hU0 : Continuous U0) (hU1 : Continuous U1)
    (j : Fin 2) :
    Continuous (fun y : Fin 2 → ℝ =>
      piolaSmoothFlux (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 U0 U1 y j) := by
  have hfun : (fun y : Fin 2 → ℝ =>
      piolaSmoothFlux (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 U0 U1 y j)
      = fun y => if j = 0 then U0 y else U1 y := by
    funext y
    exact piolaSmoothFlux_one_zero_apply U0 U1 y j
  rw [hfun]
  by_cases hj : j = 0
  · simp [hj, hU0]
  · simp [hj, hU1]

lemma continuous_piolaSmoothFlux_down
    (U0 U1 : (Fin 2 → ℝ) → ℝ) (hU0 : Continuous U0) (hU1 : Continuous U1)
    (j : Fin 2) :
    Continuous (fun y : Fin 2 → ℝ =>
      piolaSmoothFlux Jdown (fun _ : Fin 2 => (1 : ℝ)) U0 U1 y j) := by
  have hfun : (fun y : Fin 2 → ℝ =>
      piolaSmoothFlux Jdown (fun _ : Fin 2 => (1 : ℝ)) U0 U1 y j)
      = fun y => -(if j = 0 then U0 (fun k => 1 - y k)
        else U1 (fun k => 1 - y k)) := by
    funext y
    exact piolaSmoothFlux_down_apply U0 U1 y j
  rw [hfun]
  have haff : Continuous (fun y : Fin 2 → ℝ => fun k : Fin 2 => 1 - y k) := by
    apply continuous_pi
    intro k
    exact continuous_const.sub (continuous_apply k)
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]
    exact (hU0.comp haff).neg
  · simp only [hj, ↓reduceIte]
    exact (hU1.comp haff).neg

lemma continuous_rt1TaylorErrorFunction
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (U0 U1 : (Fin 2 → ℝ) → ℝ)
    (hflux : ∀ j : Fin 2, Continuous (fun y : Fin 2 → ℝ =>
      piolaSmoothFlux J v U0 U1 y j)) :
    Continuous (rt1TaylorErrorFunction J v hdet U0 U1) := by
  unfold rt1TaylorErrorFunction
  apply continuous_finsetSum
  intro j _
  apply Continuous.pow
  apply Continuous.sub
  · exact hflux j
  · simpa using MvPolynomial.continuous_eval
      (p := piolaFlux J v hdet
        (rt1FieldComponent (referenceP1TaylorCoeffR U0 U1)) j)


lemma integrableOn_up_rt1TaylorErrorFunction
    (U0 U1 : (Fin 2 → ℝ) → ℝ)
    (hU0 : ContDiff ℝ 2 U0) (hU1 : ContDiff ℝ 2 U1) :
    IntegrableOn
      (rt1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (by norm_num) U0 U1) upImage volume := by
  apply ContinuousOn.integrableOn_compact
  · simpa [upImage] using referenceTriangleSetFin_isCompact.image
      (affineMapFin_continuous (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)
  · exact (continuous_rt1TaylorErrorFunction
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (by norm_num) U0 U1
      (fun j => continuous_piolaSmoothFlux_one_zero U0 U1
        hU0.continuous hU1.continuous j)).continuousOn

lemma integrableOn_down_rt1TaylorErrorFunction
    (U0 U1 : (Fin 2 → ℝ) → ℝ)
    (hU0 : ContDiff ℝ 2 U0) (hU1 : ContDiff ℝ 2 U1) :
    IntegrableOn
      (rt1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
        Jdown_det_ne_zero U0 U1) downImage volume := by
  apply ContinuousOn.integrableOn_compact
  · simpa [downImage] using referenceTriangleSetFin_isCompact.image
      (affineMapFin_continuous Jdown (fun _ : Fin 2 => (1 : ℝ)))
  · exact (continuous_rt1TaylorErrorFunction
      Jdown (fun _ : Fin 2 => (1 : ℝ)) Jdown_det_ne_zero U0 U1
      (fun j => continuous_piolaSmoothFlux_down U0 U1
        hU0.continuous hU1.continuous j)).continuousOn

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
      ‖iteratedFDeriv ℝ 2 Ud1 x‖ ≤ Mud1) :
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
  have hintUp := integrableOn_up_rt1TaylorErrorFunction Uu0 Uu1 huu0 huu1
  have hintDown := integrableOn_down_rt1TaylorErrorFunction Ud0 Ud1 hud0 hud1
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
