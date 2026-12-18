/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicFirstPatchWitness

/-!
# Nonzero internal-face gluing witness

A first-level RT1 coefficient assignment whose shared-face moments are nonzero
on the A/M diagonal pair, with opposite signs, and whose physical balance is
still the nonzero boundary value `1`.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

noncomputable def firstPatchCoeffA2 : Fin 8 → ℚ :=
  dofLeftInverse.mulVec
    (fun i : Fin 8 => if i = 0 ∨ i = 2 then (1 : ℚ) else 0)

noncomputable def firstPatchCoeffM2 : Fin 8 → ℚ :=
  dofLeftInverse.mulVec
    (fun i : Fin 8 => if i = 2 then (-1 : ℚ) else 0)

noncomputable def firstPatchCoeff2 : Fin 4 → Fin 8 → ℚ
  | 0 => firstPatchCoeffA2
  | 1 => 0
  | 2 => 0
  | 3 => firstPatchCoeffM2

lemma dofMatrix_mulVec_firstPatchCoeffA2 :
    dofMatrix.mulVec firstPatchCoeffA2 =
      (fun i : Fin 8 => if i = 0 ∨ i = 2 then (1 : ℚ) else 0) := by
  unfold firstPatchCoeffA2
  rw [Matrix.mulVec_mulVec, dofMatrix_mul_left_inverse, Matrix.one_mulVec]

lemma dofMatrix_mulVec_firstPatchCoeffM2 :
    dofMatrix.mulVec firstPatchCoeffM2 =
      (fun i : Fin 8 => if i = 2 then (-1 : ℚ) else 0) := by
  unfold firstPatchCoeffM2
  rw [Matrix.mulVec_mulVec, dofMatrix_mul_left_inverse, Matrix.one_mulVec]

lemma actualFaceMoment_firstPatchCoeffA2 (e : Fin 3) (i : Fin 2) :
    actualFaceMoment e i (basisLin firstPatchCoeffA2) =
      if faceRow e i = 0 ∨ faceRow e i = 2 then 1 else 0 := by
  rw [actualFaceMoment_basisLin_eq, dofMatrix_mulVec_firstPatchCoeffA2]
  fin_cases e <;> fin_cases i <;> simp [faceRow]

lemma actualFaceMoment_firstPatchCoeffM2 (e : Fin 3) (i : Fin 2) :
    actualFaceMoment e i (basisLin firstPatchCoeffM2) =
      if faceRow e i = 2 then -1 else 0 := by
  rw [actualFaceMoment_basisLin_eq, dofMatrix_mulVec_firstPatchCoeffM2]
  fin_cases e <;> fin_cases i <;> simp [faceRow]

lemma firstPatchCoeff2_hanti :
    ∀ x : Fin 4 × Fin 3, x ∉ dyadicBoundary →
      actualFaceMoment (faceMate x).2 0
          (basisLin (firstPatchCoeff2 (faceMate x).1))
        = - actualFaceMoment x.2 0 (basisLin (firstPatchCoeff2 x.1)) := by
  intro x hx
  rw [dyadicBoundary_eq] at hx
  rcases x with ⟨a, e⟩
  fin_cases a <;> fin_cases e <;>
    simp_all [faceMate, firstPatchCoeff2, faceRow,
      actualFaceMoment_firstPatchCoeffA2, actualFaceMoment_firstPatchCoeffM2,
      actualFaceMoment_zero] <;> norm_num

lemma actualFaceMoment_firstPatchCoeffA2_edge1 :
    actualFaceMoment 1 0 (basisLin firstPatchCoeffA2) = 1 := by
  rw [actualFaceMoment_firstPatchCoeffA2]
  simp [faceRow]

lemma actualFaceMoment_firstPatchCoeffM2_edge1 :
    actualFaceMoment 1 0 (basisLin firstPatchCoeffM2) = -1 := by
  rw [actualFaceMoment_firstPatchCoeffM2]
  simp [faceRow]

theorem first_level_dyadic_physical_balanceRT1_nonzero_internal_gluing :
    (∑ c : Fin 4,
      ∫ y in affineMapFin (dyadicChildJ c) (dyadicChildV c) ''
          referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (dyadicChildJ c) (dyadicChildV c)
            (ne_of_gt (dyadicChildJ_det_pos c))
            (realVec (basisLin (firstPatchCoeff2 c))))) ∂volume) = 1 := by
  rw [first_level_dyadic_physical_balanceRT1 firstPatchCoeff2 firstPatchCoeff2_hanti]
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
  simp [hleg, firstPatchCoeff2, hphys,
    actualFaceMoment_firstPatchCoeffA2, actualFaceMoment_firstPatchCoeffM2,
    actualFaceMoment_zero, faceRow]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.first_level_dyadic_physical_balanceRT1_nonzero_internal_gluing
