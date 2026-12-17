/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceSquareP1Error
import HOFVM.PFRTTri.ReferenceSquareP2Error
import HOFVM.PFRTTri.ReferenceSquareRTPhysicalError

/-!
# Coupled physical-field P1/P2 bounds on the unit square

A single global derivative bound on the physical pressure controls both the
upper and the pulled-back lower reference field on the two-triangle mesh.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

lemma norm_iteratedFDeriv_down_pullback_le
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M : ℝ} (hM : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ n
      (fun z : Fin 2 → ℝ => u (affineMapFin Jdown (fun _ : Fin 2 => (1 : ℝ)) z)) x‖
      ≤ M := by
  have hfun : (fun z : Fin 2 → ℝ =>
      u (affineMapFin Jdown (fun _ : Fin 2 => (1 : ℝ)) z))
      = fun z : Fin 2 → ℝ => u (fun j => 1 - z j) := by
    funext z
    rw [affineMapFin_down_apply]
  rw [hfun]
  have hneg : (fun z : Fin 2 → ℝ => u (fun j => 1 - z j))
      = -translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u := by
    funext z
    simp only [Pi.neg_apply, translatedReferenceField, Pi.smul_apply,
      smul_eq_mul, one_mul, neg_mul, neg_neg]
    congr 1
    funext j
    simp [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  rw [hneg, iteratedFDeriv_neg]
  simpa using norm_iteratedFDeriv_translatedReferenceField_neg_one
    u n hu hM (fun _ : Fin 2 => (1 : ℝ)) x

theorem two_cell_unitSquare_P1_physical_taylor_L2_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    {M : ℝ} (hM : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M) :
    (∫ y in unitSquare,
      upDownPiecewise
        (p1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (by norm_num) u)
        (p1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
          Jdown_det_ne_zero u) y ∂volume)
      ≤ M ^ 2 / 4 := by
  have hbound := two_cell_unitSquare_P1_taylor_L2_le u hu
    (fun x _ => hM x)
    (fun x _ => norm_iteratedFDeriv_down_pullback_le u 2 hu hM x)
  have hEq : M ^ 2 / 8 + M ^ 2 / 8 = M ^ 2 / 4 := by ring
  simpa [hEq] using hbound

theorem two_cell_unitSquare_P2_physical_taylor_L2_le
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    {M : ℝ} (hM : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u y‖ ≤ M) :
    (∫ y in unitSquare,
      upDownPiecewise
        (p2TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (by norm_num) u)
        (p2TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
          Jdown_det_ne_zero u) y ∂volume)
      ≤ M ^ 2 / 36 := by
  have hbound := two_cell_unitSquare_P2_taylor_L2_le u hu
    (fun x _ => hM x)
    (fun x _ => norm_iteratedFDeriv_down_pullback_le u 3 hu hM x)
  have hEq : M ^ 2 / 72 + M ^ 2 / 72 = M ^ 2 / 36 := by ring
  simpa [hEq] using hbound

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_P1_physical_taylor_L2_le
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_P2_physical_taylor_L2_le
