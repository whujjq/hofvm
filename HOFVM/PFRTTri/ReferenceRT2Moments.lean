/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2DOF
import HOFVM.PFRTTri.ReferenceRT1Integrals
import HOFVM.PFRTTri.ReferenceRT2

/-!
# Reference `r=2` symbolic moment functionals

This file defines the rational face and interior moment functionals for the
`r=2` reference basis.  The face functionals use `L_0,L_1,L_2` weights with the
reference orientation conventions; the interior functionals use the reference
triangle moment against `1,x,y`.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

noncomputable def edgeBottomWeightRT2 (i : Fin 3) (s : Fin 2 →₀ ℕ) : ℚ :=
  if s 1 = 0 then
    if i = 0 then -(1 / ((s 0 : ℚ) + 1))
    else if i = 1 then
      -((s 0 : ℚ) / (((s 0 : ℚ) + 1) * ((s 0 : ℚ) + 2)))
    else
      -(((s 0 : ℚ) * ((s 0 : ℚ) - 1)) /
        (((s 0 : ℚ) + 1) * ((s 0 : ℚ) + 2) * ((s 0 : ℚ) + 3)))
  else 0

noncomputable def edgeDiagWeightRT2 (i : Fin 3) (s : Fin 2 →₀ ℕ) : ℚ :=
  if i = 0 then
    ((Nat.factorial (s 0) * Nat.factorial (s 1) : ℕ) : ℚ) /
      (Nat.factorial (s 0 + s 1 + 1) : ℚ)
  else if i = 1 then
    (((Nat.factorial (s 0) * Nat.factorial (s 1) : ℕ) : ℚ) *
        ((s 1 : ℚ) - (s 0 : ℚ))) /
      (Nat.factorial (s 0 + s 1 + 2) : ℚ)
  else
    (((Nat.factorial (s 0) * Nat.factorial (s 1) : ℕ) : ℚ) *
        ((s 0 : ℚ) ^ 2 - 4 * (s 0 : ℚ) * (s 1 : ℚ) + (s 1 : ℚ) ^ 2
          - (s 0 : ℚ) - (s 1 : ℚ))) /
      (Nat.factorial (s 0 + s 1 + 3) : ℚ)

noncomputable def edgeLeftWeightRT2 (i : Fin 3) (s : Fin 2 →₀ ℕ) : ℚ :=
  if s 0 = 0 then
    if i = 0 then -(1 / ((s 1 : ℚ) + 1))
    else if i = 1 then
      ((s 1 : ℚ) / (((s 1 : ℚ) + 1) * ((s 1 : ℚ) + 2)))
    else
      -(((s 1 : ℚ) * ((s 1 : ℚ) - 1)) /
        (((s 1 : ℚ) + 1) * ((s 1 : ℚ) + 2) * ((s 1 : ℚ) + 3)))
  else 0

noncomputable def interiorWeightRT2 (i : Fin 3) (s : Fin 2 →₀ ℕ) : ℚ :=
  if i = 0 then monomialIntegral s
  else if i = 1 then
    (((Nat.factorial (s 0 + 1) * Nat.factorial (s 1) : ℕ) : ℚ) /
      (Nat.factorial (s 0 + s 1 + 3) : ℚ))
  else
    (((Nat.factorial (s 0) * Nat.factorial (s 1 + 1) : ℕ) : ℚ) /
      (Nat.factorial (s 0 + s 1 + 3) : ℚ))

noncomputable def faceMomentRT2 (edge : Fin 3) (i : Fin 3) (q : VecPoly) : ℚ :=
  if edge = 0 then polyMoment (edgeBottomWeightRT2 i) q.2
  else if edge = 1 then polyMoment (edgeDiagWeightRT2 i) (q.1 + q.2)
  else polyMoment (edgeLeftWeightRT2 i) q.1

noncomputable def interiorMomentRT2 (comp : Fin 2) (i : Fin 3) (q : VecPoly) : ℚ :=
  if comp = 0 then polyMoment (interiorWeightRT2 i) q.1
  else polyMoment (interiorWeightRT2 i) q.2

noncomputable def fin3OfNat (n : ℕ) : Fin 3 :=
  ⟨n % 3, Nat.mod_lt _ (by decide)⟩

noncomputable def referenceMomentRowRT2 (r : Fin 15) (q : VecPoly) : ℚ :=
  if r.val < 3 then faceMomentRT2 0 (fin3OfNat r.val) q
  else if r.val < 6 then faceMomentRT2 1 (fin3OfNat (r.val - 3)) q
  else if r.val < 9 then faceMomentRT2 2 (fin3OfNat (r.val - 6)) q
  else if r.val < 12 then interiorMomentRT2 0 (fin3OfNat (r.val - 9)) q
  else interiorMomentRT2 1 (fin3OfNat (r.val - 12)) q

noncomputable def dofMatrixMomentsRT2 : Matrix (Fin 15) (Fin 15) ℚ :=
  fun i j => referenceMomentRowRT2 i (basisRT2 j)

set_option maxHeartbeats 2000000 in
theorem dofMatrixMomentsRT2_eq_dofMatrixRT2 :
    dofMatrixMomentsRT2 = dofMatrixRT2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofMatrixMomentsRT2, referenceMomentRowRT2, fin3OfNat,
      faceMomentRT2, interiorMomentRT2, edgeBottomWeightRT2,
      edgeDiagWeightRT2, edgeLeftWeightRT2, interiorWeightRT2,
      polyMoment_monomial, polyMoment_add, polyMoment_one, polyMoment_zero,
      monomialIntegral, basisRT2, dofMatrixRT2,
      MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul_monomial, pow_two, pow_succ,
      Fin.sum_univ_succ] <;>
    norm_num

lemma referenceMomentRowRT2_add (i : Fin 15) (q r : VecPoly) :
    referenceMomentRowRT2 i (q + r) =
      referenceMomentRowRT2 i q + referenceMomentRowRT2 i r := by
  fin_cases i <;>
    simp [referenceMomentRowRT2, fin3OfNat, faceMomentRT2,
      interiorMomentRT2, polyMoment_add] <;>
    ring

lemma referenceMomentRowRT2_smul (i : Fin 15) (a : ℚ) (q : VecPoly) :
    referenceMomentRowRT2 i (a • q) =
      a * referenceMomentRowRT2 i q := by
  fin_cases i <;>
    simp [referenceMomentRowRT2, fin3OfNat, faceMomentRT2,
      interiorMomentRT2, polyMoment_add, polyMoment_smul] <;>
    ring

noncomputable def referenceMomentRowRT2Linear (i : Fin 15) :
    VecPoly →ₗ[ℚ] ℚ where
  toFun := referenceMomentRowRT2 i
  map_add' := referenceMomentRowRT2_add i
  map_smul' := referenceMomentRowRT2_smul i

lemma referenceMomentRowRT2_basisLin (i : Fin 15) (c : Fin 15 → ℚ) :
    referenceMomentRowRT2 i (basisLinRT2 c) =
      (dofMatrixMomentsRT2.mulVec c) i := by
  let f := referenceMomentRowRT2Linear i
  change f (basisLinRT2 c) = _
  simp [basisLinRT2, map_sum, map_smul, f, referenceMomentRowRT2Linear,
    dofMatrixMomentsRT2, Matrix.mulVec_apply_eq_sum, smul_eq_mul, mul_comm]

/-- The reference `r=2` face/interior moment map is injective on coefficient
vectors; this is the explicit unisolvence theorem. -/
theorem referenceRT2_unisolvence :
    Function.Injective (fun c : Fin 15 → ℚ => fun i : Fin 15 =>
      referenceMomentRowRT2 i (basisLinRT2 c)) := by
  intro c d h
  have h' : dofMatrixMomentsRT2.mulVec c = dofMatrixMomentsRT2.mulVec d := by
    funext i
    rw [← referenceMomentRowRT2_basisLin i c,
      ← referenceMomentRowRT2_basisLin i d]
    exact congrFun h i
  have h'' : dofMatrixRT2.mulVec c = dofMatrixRT2.mulVec d := by
    simpa [dofMatrixMomentsRT2_eq_dofMatrixRT2] using h'
  exact dofMatrixRT2_mulVec_injective h''

/-- The scaled reference `RT_2` basis is linearly independent. -/
theorem basisLinRT2_injective : Function.Injective basisLinRT2 := by
  intro c d h
  apply referenceRT2_unisolvence
  have hmom : (fun i : Fin 15 =>
      referenceMomentRowRT2 i (basisLinRT2 c)) =
      (fun i : Fin 15 => referenceMomentRowRT2 i (basisLinRT2 d)) := by
    rw [h]
  exact hmom

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dofMatrixMomentsRT2_eq_dofMatrixRT2
#print axioms HOFVM.PFRTTri.referenceRT2_unisolvence
#print axioms HOFVM.PFRTTri.basisLinRT2_injective
