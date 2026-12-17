/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceSquareRT1Error
import HOFVM.PFRTTri.ReferenceSquareRT2Error
import HOFVM.PFRTTri.ReferenceTranslatedScaling

/-!
# Coupled physical-field RT Taylor bounds on the unit square

The upper reference field is the physical field itself; the lower reference
field is the pulled-back field `translatedReferenceField (1,1) (-1) u`, i.e.
`-u(1-x)`.  A single global derivative bound on the physical field controls
both cells.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

lemma norm_iteratedFDeriv_translatedReferenceField_neg_one
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M : ℝ} (hM : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (v x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ n (translatedReferenceField v (-1) u) x‖ ≤ M := by
  rw [iteratedFDeriv_translatedReferenceField u n hu v (-1) x]
  have hcoef : ‖(((-1 : ℝ) * (-1) ^ n))‖ = 1 := by
    simp
  rw [norm_smul, hcoef, one_mul]
  exact hM (v + (-1) • x)

theorem two_cell_unitSquare_RT1_physical_taylor_L2_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u0 y‖ ≤ M0)
    (hM1 : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 2 u1 y‖ ≤ M1) :
    (∫ y in unitSquare,
      upDownPiecewise
        (rt1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (by norm_num) u0 u1)
        (rt1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ)) Jdown_det_ne_zero
          (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u0)
          (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u1)) y ∂volume)
      ≤ (M0 ^ 2 + M1 ^ 2) / 2 := by
  have hdown0 : ContDiff ℝ 2 (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u0) :=
    contDiff_translatedReferenceField hu0 (fun _ : Fin 2 => (1 : ℝ)) (-1)
  have hdown1 : ContDiff ℝ 2 (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u1) :=
    contDiff_translatedReferenceField hu1 (fun _ : Fin 2 => (1 : ℝ)) (-1)
  have hbound := two_cell_unitSquare_RT1_taylor_L2_le
    u0 u1 (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u0)
      (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u1)
    hu0 hu1 hdown0 hdown1
    (fun x _ => hM0 x) (fun x _ => hM1 x)
    (fun x _ => norm_iteratedFDeriv_translatedReferenceField_neg_one
      u0 2 hu0 hM0 (fun _ : Fin 2 => (1 : ℝ)) x)
    (fun x _ => norm_iteratedFDeriv_translatedReferenceField_neg_one
      u1 2 hu1 hM1 (fun _ : Fin 2 => (1 : ℝ)) x)
  calc
    (∫ y in unitSquare,
      upDownPiecewise
        (rt1TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (by norm_num) u0 u1)
        (rt1TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ))
          Jdown_det_ne_zero
          (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u0)
          (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u1)) y ∂volume)
        ≤ (M0 ^ 2 + M1 ^ 2) / 4 + (M0 ^ 2 + M1 ^ 2) / 4 := by
          simpa using hbound
    _ = (M0 ^ 2 + M1 ^ 2) / 2 := by ring

theorem two_cell_unitSquare_RT2_physical_taylor_L2_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u0 y‖ ≤ M0)
    (hM1 : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u1 y‖ ≤ M1) :
    (∫ y in unitSquare,
      upDownPiecewise
        (rt2TaylorErrorFunction (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (by norm_num) u0 u1)
        (rt2TaylorErrorFunction Jdown (fun _ : Fin 2 => (1 : ℝ)) Jdown_det_ne_zero
          (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u0)
          (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u1)) y ∂volume)
      ≤ (M0 ^ 2 + M1 ^ 2) / 18 := by
  have hdown0 : ContDiff ℝ 3 (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u0) :=
    contDiff_translatedReferenceField hu0 (fun _ : Fin 2 => (1 : ℝ)) (-1)
  have hdown1 : ContDiff ℝ 3 (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u1) :=
    contDiff_translatedReferenceField hu1 (fun _ : Fin 2 => (1 : ℝ)) (-1)
  have hbound := two_cell_unitSquare_RT2_taylor_L2_le
    u0 u1 (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u0)
      (translatedReferenceField (fun _ : Fin 2 => (1 : ℝ)) (-1) u1)
    hu0 hu1 hdown0 hdown1
    (fun x _ => hM0 x) (fun x _ => hM1 x)
    (fun x _ => norm_iteratedFDeriv_translatedReferenceField_neg_one
      u0 3 hu0 hM0 (fun _ : Fin 2 => (1 : ℝ)) x)
    (fun x _ => norm_iteratedFDeriv_translatedReferenceField_neg_one
      u1 3 hu1 hM1 (fun _ : Fin 2 => (1 : ℝ)) x)
  have hEq : (M0 ^ 2 + M1 ^ 2) / 36 + (M0 ^ 2 + M1 ^ 2) / 36
      = (M0 ^ 2 + M1 ^ 2) / 18 := by ring
  simpa [hEq] using hbound

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_RT1_physical_taylor_L2_le
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_RT2_physical_taylor_L2_le
