/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicFirstPatchConservation
import HOFVM.PFRTTri.ReferenceRT1DOF
import HOFVM.PFRTTri.ReferenceRT1Integrals
import HOFVM.PFRTTri.ReferenceRT1PolynomialAnalytic

/-!
# Explicit nonzero first-level dyadic physical balance

A concrete rational coefficient assignment on the four first-level children
satisfies the shared-face anti-symmetry condition, and its physical balance
has a nonzero boundary value.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

lemma dofMatrix_mul_left_inverse : dofMatrix * dofLeftInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofMatrix, dofLeftInverse, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_succ] <;> norm_num

noncomputable def faceRow (e : Fin 3) (i : Fin 2) : Fin 8 :=
  if e = 0 then (if i = 0 then 0 else 1)
  else if e = 1 then (if i = 0 then 2 else 3)
  else (if i = 0 then 4 else 5)

lemma actualFaceMoment_basisLin_eq (e : Fin 3) (i : Fin 2) (c : Fin 8 → ℚ) :
    actualFaceMoment e i (basisLin c) =
      ((dofMatrix.mulVec c) (faceRow e i) : ℝ) := by
  rw [← faceMoment_cast_eq_actual]
  have hrow : faceMoment e i (basisLin c) =
      referenceMomentRow (faceRow e i) (basisLin c) := by
    fin_cases e <;> fin_cases i <;> simp [faceRow, referenceMomentRow, faceMoment]
  rw [hrow, referenceMomentRow_basisLin, dofMatrixMoments_eq_dofMatrix]

noncomputable def firstPatchCoeffA : Fin 8 → ℚ :=
  dofLeftInverse.mulVec (fun i : Fin 8 => if i = 0 then (1 : ℚ) else 0)

noncomputable def firstPatchCoeffM : Fin 8 → ℚ :=
  dofLeftInverse.mulVec (fun i : Fin 8 => if i = 6 then (1 : ℚ) else 0)

noncomputable def firstPatchCoeff : Fin 4 → Fin 8 → ℚ
  | 0 => firstPatchCoeffA
  | 1 => 0
  | 2 => 0
  | 3 => firstPatchCoeffM

lemma dofMatrix_mulVec_firstPatchCoeffA :
    dofMatrix.mulVec firstPatchCoeffA = (fun i : Fin 8 => if i = 0 then (1 : ℚ) else 0) := by
  unfold firstPatchCoeffA
  rw [Matrix.mulVec_mulVec, dofMatrix_mul_left_inverse, Matrix.one_mulVec]

lemma dofMatrix_mulVec_firstPatchCoeffM :
    dofMatrix.mulVec firstPatchCoeffM = (fun i : Fin 8 => if i = 6 then (1 : ℚ) else 0) := by
  unfold firstPatchCoeffM
  rw [Matrix.mulVec_mulVec, dofMatrix_mul_left_inverse, Matrix.one_mulVec]

lemma actualFaceMoment_firstPatchCoeffA (e : Fin 3) (i : Fin 2) :
    actualFaceMoment e i (basisLin firstPatchCoeffA) =
      if faceRow e i = 0 then 1 else 0 := by
  rw [actualFaceMoment_basisLin_eq, dofMatrix_mulVec_firstPatchCoeffA]
  fin_cases e <;> fin_cases i <;> simp [faceRow]

lemma actualFaceMoment_firstPatchCoeffM (e : Fin 3) (i : Fin 2) :
    actualFaceMoment e i (basisLin firstPatchCoeffM) = 0 := by
  rw [actualFaceMoment_basisLin_eq, dofMatrix_mulVec_firstPatchCoeffM]
  fin_cases e <;> fin_cases i <;> simp [faceRow]

lemma actualFaceMoment_zero (e : Fin 3) (i : Fin 2) :
    actualFaceMoment e i 0 = 0 := by
  have hzero : basisLin (0 : Fin 8 → ℚ) = 0 := by simp [basisLin]
  rw [← hzero, actualFaceMoment_basisLin_eq]
  simp

lemma firstPatchCoeff_hanti :
    ∀ x : Fin 4 × Fin 3, x ∉ dyadicBoundary →
      actualFaceMoment (faceMate x).2 0
          (basisLin (firstPatchCoeff (faceMate x).1))
        = - actualFaceMoment x.2 0 (basisLin (firstPatchCoeff x.1)) := by
  intro x hx
  rw [dyadicBoundary_eq] at hx
  rcases x with ⟨a, e⟩
  fin_cases a <;> fin_cases e <;>
    simp_all [dyadicBoundary, faceMate, firstPatchCoeff, faceRow,
      actualFaceMoment_firstPatchCoeffA, actualFaceMoment_firstPatchCoeffM,
      actualFaceMoment_zero] <;> norm_num

theorem first_level_dyadic_physical_balanceRT1_witness :
    (∑ c : Fin 4,
      ∫ y in affineMapFin (dyadicChildJ c) (dyadicChildV c) ''
          referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (dyadicChildJ c) (dyadicChildV c)
            (ne_of_gt (dyadicChildJ_det_pos c))
            (realVec (basisLin (firstPatchCoeff c))))) ∂volume) = 1 := by
  rw [first_level_dyadic_physical_balanceRT1 firstPatchCoeff firstPatchCoeff_hanti]
  rw [dyadicBoundary_eq]
  have hleg : legendre2 (0 : Fin 3) = legendre2 (fin2ToFin3 (0 : Fin 2)) := by
    simp [fin2ToFin3]
  have hphys : ∀ (c : Fin 4) (q : VecPoly) (edge : Fin 3),
      physicalFaceMoment (dyadicChildJ c) (dyadicChildV c)
        (ne_of_gt (dyadicChildJ_det_pos c)) q edge
        (legendre2 (fin2ToFin3 (0 : Fin 2))) = actualFaceMoment edge 0 q := by
    intro c q edge
    exact physicalFaceMomentRT1_eq_actual (dyadicChildJ c) (dyadicChildV c)
      (dyadicChildJ_det_pos c) q edge 0
  simp [hleg, firstPatchCoeff, hphys, actualFaceMoment_firstPatchCoeffA,
    actualFaceMoment_firstPatchCoeffM, actualFaceMoment_zero, faceRow]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.first_level_dyadic_physical_balanceRT1_witness
