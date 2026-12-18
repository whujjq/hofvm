/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicFirstPatchConservation
import HOFVM.PFRTTri.ReferenceRT2DOF
import HOFVM.PFRTTri.ReferenceRT2Moments
import HOFVM.PFRTTri.ReferenceRT2PolynomialMoments
import HOFVM.PFRTTri.ReferencePhysicalFaceMoment

/-!
# Explicit nonzero first-level dyadic physical balance for RT2

A concrete rational coefficient assignment on the four first-level children
satisfies the shared-face anti-symmetry condition, and its physical balance
has the nonzero boundary value `1`.

The assignment uses the `RT_2` reference face rows `0`–`8` (three edges, three
moments each) and interior rows `9`–`14`.  The `A` child carries a unit bottom
edge moment in row `0`, the `M` child carries a unit first interior moment in
row `9`, and children `B`, `C` vanish.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

/-- Right inverse of the rational `RT_2` DOF matrix. -/
lemma dofMatrixRT2_mul_right_inverse :
    dofMatrixRT2 * dofLeftInverseRT2 = 1 :=
  mul_eq_one_comm.1 dofLeftInverseRT2_mul

/-- Row of the rational `RT_2` DOF matrix corresponding to face moment `(e, i)`:
rows `0`–`8` are the nine face moments (three edges, three moments each). -/
noncomputable def faceRowRT2 (e : Fin 3) (i : Fin 3) : Fin 15 :=
  if e = 0 then
    if i = 0 then 0 else if i = 1 then 1 else 2
  else if e = 1 then
    if i = 0 then 3 else if i = 1 then 4 else 5
  else
    if i = 0 then 6 else if i = 1 then 7 else 8

lemma actualFaceMomentRT2_basisLin_eq (e : Fin 3) (i : Fin 3)
    (c : Fin 15 → ℚ) :
    actualFaceMomentRT2 e i (basisLinRT2 c) =
      ((dofMatrixRT2.mulVec c) (faceRowRT2 e i) : ℝ) := by
  rw [← faceMomentRT2_cast_eq_actual]
  have hrow : faceMomentRT2 e i (basisLinRT2 c) =
      referenceMomentRowRT2 (faceRowRT2 e i) (basisLinRT2 c) := by
    fin_cases e <;> fin_cases i <;>
      simp [faceRowRT2, referenceMomentRowRT2, faceMomentRT2, fin3OfNat]
  rw [hrow, referenceMomentRowRT2_basisLin, dofMatrixMomentsRT2_eq_dofMatrixRT2]

noncomputable def firstPatchCoeffART2 : Fin 15 → ℚ :=
  dofLeftInverseRT2.mulVec (fun i : Fin 15 => if i = 0 then (1 : ℚ) else 0)

noncomputable def firstPatchCoeffMRT2 : Fin 15 → ℚ :=
  dofLeftInverseRT2.mulVec (fun i : Fin 15 => if i = 9 then (1 : ℚ) else 0)

noncomputable def firstPatchCoeffRT2 : Fin 4 → Fin 15 → ℚ
  | 0 => firstPatchCoeffART2
  | 1 => 0
  | 2 => 0
  | 3 => firstPatchCoeffMRT2

lemma dofMatrixRT2_mulVec_firstPatchCoeffART2 :
    dofMatrixRT2.mulVec firstPatchCoeffART2 =
      (fun i : Fin 15 => if i = 0 then (1 : ℚ) else 0) := by
  unfold firstPatchCoeffART2
  rw [Matrix.mulVec_mulVec, dofMatrixRT2_mul_right_inverse, Matrix.one_mulVec]

lemma dofMatrixRT2_mulVec_firstPatchCoeffMRT2 :
    dofMatrixRT2.mulVec firstPatchCoeffMRT2 =
      (fun i : Fin 15 => if i = 9 then (1 : ℚ) else 0) := by
  unfold firstPatchCoeffMRT2
  rw [Matrix.mulVec_mulVec, dofMatrixRT2_mul_right_inverse, Matrix.one_mulVec]

lemma actualFaceMomentRT2_firstPatchCoeffART2 (e : Fin 3) (i : Fin 3) :
    actualFaceMomentRT2 e i (basisLinRT2 firstPatchCoeffART2) =
      if faceRowRT2 e i = 0 then 1 else 0 := by
  rw [actualFaceMomentRT2_basisLin_eq, dofMatrixRT2_mulVec_firstPatchCoeffART2]
  fin_cases e <;> fin_cases i <;> simp [faceRowRT2]

lemma actualFaceMomentRT2_firstPatchCoeffMRT2 (e : Fin 3) (i : Fin 3) :
    actualFaceMomentRT2 e i (basisLinRT2 firstPatchCoeffMRT2) = 0 := by
  rw [actualFaceMomentRT2_basisLin_eq, dofMatrixRT2_mulVec_firstPatchCoeffMRT2]
  fin_cases e <;> fin_cases i <;> simp [faceRowRT2]

lemma actualFaceMomentRT2_zero (e : Fin 3) (i : Fin 3) :
    actualFaceMomentRT2 e i 0 = 0 := by
  have hzero : basisLinRT2 (0 : Fin 15 → ℚ) = 0 := by simp [basisLinRT2]
  rw [← hzero, actualFaceMomentRT2_basisLin_eq]
  simp

lemma firstPatchCoeffRT2_hanti :
    ∀ x : Fin 4 × Fin 3, x ∉ dyadicBoundary →
      actualFaceMomentRT2 (faceMate x).2 0
          (basisLinRT2 (firstPatchCoeffRT2 (faceMate x).1))
        = - actualFaceMomentRT2 x.2 0 (basisLinRT2 (firstPatchCoeffRT2 x.1)) := by
  intro x hx
  rw [dyadicBoundary_eq] at hx
  rcases x with ⟨a, e⟩
  fin_cases a <;> fin_cases e <;>
    simp_all [faceMate, firstPatchCoeffRT2, faceRowRT2,
      actualFaceMomentRT2_firstPatchCoeffART2, actualFaceMomentRT2_firstPatchCoeffMRT2,
      actualFaceMomentRT2_zero]

theorem first_level_dyadic_physical_balanceRT2_witness :
    (∑ c : Fin 4,
      ∫ y in affineMapFin (dyadicChildJ c) (dyadicChildV c) ''
          referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (dyadicChildJ c) (dyadicChildV c)
            (ne_of_gt (dyadicChildJ_det_pos c))
            (realVec (basisLinRT2 (firstPatchCoeffRT2 c))))) ∂volume) = 1 := by
  rw [first_level_dyadic_physical_balanceRT2 firstPatchCoeffRT2 firstPatchCoeffRT2_hanti]
  rw [dyadicBoundary_eq]
  have hphys : ∀ (c : Fin 4) (q : VecPoly) (edge : Fin 3),
      physicalFaceMoment (dyadicChildJ c) (dyadicChildV c)
        (ne_of_gt (dyadicChildJ_det_pos c)) q edge (legendre2 0)
        = actualFaceMomentRT2 edge 0 q := by
    intro c q edge
    exact physicalFaceMomentRT2_eq_actual (dyadicChildJ c) (dyadicChildV c)
      (dyadicChildJ_det_pos c) q edge 0
  simp [firstPatchCoeffRT2, hphys, actualFaceMomentRT2_firstPatchCoeffART2,
    actualFaceMomentRT2_zero, faceRowRT2]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.first_level_dyadic_physical_balanceRT2_witness
