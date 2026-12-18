/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicFirstPatchWitnessRT2

/-!
# Nonzero internal-face gluing witness for RT2

A first-level `RT_2` coefficient assignment whose shared-face moments are
nonzero on the `A`/`M` diagonal pair, with opposite signs, and whose physical
balance is still the nonzero boundary value `1`.

In the `RT_2` reference DOF ordering, face moments occupy rows `0`–`8`:
edge `0` uses rows `0,1,2`, edge `1` uses rows `3,4,5`, and edge `2` uses
rows `6,7,8`.  The `A` child carries unit moment-0 values on edge `0` and
edge `1` (rows `0` and `3`), the `M` child carries value `-1` on edge `1`
moment `0` (row `3`), and children `B`, `C` vanish.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

noncomputable def firstPatchCoeffA2RT2 : Fin 15 → ℚ :=
  dofLeftInverseRT2.mulVec
    (fun i : Fin 15 => if i = 0 ∨ i = 3 then (1 : ℚ) else 0)

noncomputable def firstPatchCoeffM2RT2 : Fin 15 → ℚ :=
  dofLeftInverseRT2.mulVec
    (fun i : Fin 15 => if i = 3 then (-1 : ℚ) else 0)

noncomputable def firstPatchCoeff2RT2 : Fin 4 → Fin 15 → ℚ
  | 0 => firstPatchCoeffA2RT2
  | 1 => 0
  | 2 => 0
  | 3 => firstPatchCoeffM2RT2

lemma dofMatrixRT2_mulVec_firstPatchCoeffA2RT2 :
    dofMatrixRT2.mulVec firstPatchCoeffA2RT2 =
      (fun i : Fin 15 => if i = 0 ∨ i = 3 then (1 : ℚ) else 0) := by
  unfold firstPatchCoeffA2RT2
  rw [Matrix.mulVec_mulVec, dofMatrixRT2_mul_right_inverse, Matrix.one_mulVec]

lemma dofMatrixRT2_mulVec_firstPatchCoeffM2RT2 :
    dofMatrixRT2.mulVec firstPatchCoeffM2RT2 =
      (fun i : Fin 15 => if i = 3 then (-1 : ℚ) else 0) := by
  unfold firstPatchCoeffM2RT2
  rw [Matrix.mulVec_mulVec, dofMatrixRT2_mul_right_inverse, Matrix.one_mulVec]

lemma actualFaceMomentRT2_firstPatchCoeffA2RT2 (e : Fin 3) (i : Fin 3) :
    actualFaceMomentRT2 e i (basisLinRT2 firstPatchCoeffA2RT2) =
      if faceRowRT2 e i = 0 ∨ faceRowRT2 e i = 3 then 1 else 0 := by
  rw [actualFaceMomentRT2_basisLin_eq, dofMatrixRT2_mulVec_firstPatchCoeffA2RT2]
  fin_cases e <;> fin_cases i <;> simp [faceRowRT2]

lemma actualFaceMomentRT2_firstPatchCoeffM2RT2 (e : Fin 3) (i : Fin 3) :
    actualFaceMomentRT2 e i (basisLinRT2 firstPatchCoeffM2RT2) =
      if faceRowRT2 e i = 3 then -1 else 0 := by
  rw [actualFaceMomentRT2_basisLin_eq, dofMatrixRT2_mulVec_firstPatchCoeffM2RT2]
  fin_cases e <;> fin_cases i <;> simp [faceRowRT2]

lemma actualFaceMomentRT2_firstPatchCoeffA2RT2_edge0 :
    actualFaceMomentRT2 0 0 (basisLinRT2 firstPatchCoeffA2RT2) = 1 := by
  rw [actualFaceMomentRT2_firstPatchCoeffA2RT2]
  simp [faceRowRT2]

lemma actualFaceMomentRT2_firstPatchCoeffA2RT2_edge1 :
    actualFaceMomentRT2 1 0 (basisLinRT2 firstPatchCoeffA2RT2) = 1 := by
  rw [actualFaceMomentRT2_firstPatchCoeffA2RT2]
  simp [faceRowRT2]

lemma actualFaceMomentRT2_firstPatchCoeffM2RT2_edge1 :
    actualFaceMomentRT2 1 0 (basisLinRT2 firstPatchCoeffM2RT2) = -1 := by
  rw [actualFaceMomentRT2_firstPatchCoeffM2RT2]
  simp [faceRowRT2]

lemma firstPatchCoeff2RT2_hanti :
    ∀ x : Fin 4 × Fin 3, x ∉ dyadicBoundary →
      actualFaceMomentRT2 (faceMate x).2 0
          (basisLinRT2 (firstPatchCoeff2RT2 (faceMate x).1))
        = - actualFaceMomentRT2 x.2 0
            (basisLinRT2 (firstPatchCoeff2RT2 x.1)) := by
  intro x hx
  rw [dyadicBoundary_eq] at hx
  rcases x with ⟨a, e⟩
  fin_cases a <;> fin_cases e <;>
    simp_all [faceMate, firstPatchCoeff2RT2, faceRowRT2,
      actualFaceMomentRT2_firstPatchCoeffA2RT2,
      actualFaceMomentRT2_firstPatchCoeffM2RT2,
      actualFaceMomentRT2_zero]

theorem first_level_dyadic_physical_balanceRT2_nonzero_internal_gluing :
    (∑ c : Fin 4,
      ∫ y in affineMapFin (dyadicChildJ c) (dyadicChildV c) ''
          referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (dyadicChildJ c) (dyadicChildV c)
            (ne_of_gt (dyadicChildJ_det_pos c))
            (realVec (basisLinRT2 (firstPatchCoeff2RT2 c))))) ∂volume) = 1 := by
  rw [first_level_dyadic_physical_balanceRT2 firstPatchCoeff2RT2
    firstPatchCoeff2RT2_hanti]
  rw [dyadicBoundary_eq]
  have hphys : ∀ (c : Fin 4) (q : VecPoly) (edge : Fin 3),
      physicalFaceMoment (dyadicChildJ c) (dyadicChildV c)
        (ne_of_gt (dyadicChildJ_det_pos c)) q edge (legendre2 0)
        = actualFaceMomentRT2 edge 0 q := by
    intro c q edge
    exact physicalFaceMomentRT2_eq_actual (dyadicChildJ c) (dyadicChildV c)
      (dyadicChildJ_det_pos c) q edge 0
  simp [firstPatchCoeff2RT2, hphys,
    actualFaceMomentRT2_firstPatchCoeffA2RT2,
    actualFaceMomentRT2_zero, faceRowRT2]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.first_level_dyadic_physical_balanceRT2_nonzero_internal_gluing
