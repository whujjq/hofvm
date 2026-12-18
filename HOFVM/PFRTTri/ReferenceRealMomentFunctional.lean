/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRTDofReal
import HOFVM.PFRTTri.ReferenceRT1PolynomialAnalytic
import HOFVM.PFRTTri.ReferenceRT2PolynomialMoments

/-!
# Real-coefficient analytic moment functionals for `RT_1`

The rational reference theory has a symbolic basis `basisRT1`, coefficient map
`basisLin`, moment functionals `faceMoment`/`interiorMoment`, and a DOF matrix
`dofMatrix`.  `ReferenceRTDofReal` casts the DOF matrix to `ℝ` and proves
bijectivity, but that alone does not realize arbitrary real face-moment data as
moments of a real-coefficient polynomial.

This file builds that bridge:

* `VecPolyR = R2PolyR × R2PolyR` models real-coefficient reference vector
  polynomials;
* `basisRT1R` and `basisLinRT1R` are the real basis and its coefficient linear
  combination, and they extend the rational `basisRT1`/`basisLin`;
* `faceMomentRT1R`, `interiorMomentRT1R`, `referenceMomentRowRT1R` are the real
  moment functionals with proved additivity and `ℝ`-homogeneity;
* `actualFaceMomentRT1R`/`actualInteriorMomentRT1R` are the analytic integral
  forms, and are proved equal to the polynomial-weight forms on all real
  polynomials;
* `referenceMomentRowRT1R_basisLinRT1R` is the bridge:
  evaluating the real row functionals on the real basis extension equals the
  entries of `dofMatrixRT1R.mulVec`;
* `realMomentMapRT1R_bijective` states that the resulting real moment map on
  `Fin 8 → ℝ` is a bijection.

No hidden assumptions are introduced: the bridge is an identity between
explicitly defined functionals and the cast DOF matrix.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

/-- Two-component real-coefficient vector polynomials. -/
abbrev VecPolyR := R2PolyR × R2PolyR

/-- Componentwise coefficient cast of a rational vector polynomial. -/
noncomputable def mapRatToRealVec (q : VecPoly) : VecPolyR :=
  (mapRatToReal q.1, mapRatToReal q.2)

/-! ## Real `RT_1` basis and coefficient combination -/

/-- Componentwise real extension of the rational `RT_1` basis. -/
noncomputable def basisRT1R : Fin 8 → VecPolyR :=
  fun i => mapRatToRealVec (basisRT1 i)

/-- Real coefficient linear combination of the real `RT_1` basis. -/
noncomputable def basisLinRT1R : (Fin 8 → ℝ) →ₗ[ℝ] VecPolyR where
  toFun c := ∑ i : Fin 8, c i • basisRT1R i
  map_add' c d := by
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' a c := by
    simp [Finset.smul_sum, smul_smul]

/-! ## Real `RT_1` moment functionals in polynomial-weight form -/

/-- Real bottom-edge normal-moment weight (cast of the rational weight). -/
noncomputable def edgeBottomWeightR (i : Fin 2) (s : Fin 2 →₀ ℕ) : ℝ :=
  ((edgeBottomWeight i s : ℚ) : ℝ)

/-- Real diagonal-edge moment weight (cast of the rational weight). -/
noncomputable def edgeDiagWeightR (i : Fin 2) (s : Fin 2 →₀ ℕ) : ℝ :=
  ((edgeDiagWeight i s : ℚ) : ℝ)

/-- Real left-edge normal-moment weight (cast of the rational weight). -/
noncomputable def edgeLeftWeightR (i : Fin 2) (s : Fin 2 →₀ ℕ) : ℝ :=
  ((edgeLeftWeight i s : ℚ) : ℝ)

/-- Real reference face moment functional for `RT_1`. -/
noncomputable def faceMomentRT1R (edge : Fin 3) (i : Fin 2) (q : VecPolyR) : ℝ :=
  if edge = 0 then
    -polyMomentR (edgeBottomWeightR i) q.2
  else if edge = 1 then
    polyMomentR (edgeDiagWeightR i) (q.1 + q.2)
  else
    -polyMomentR (edgeLeftWeightR i) q.1

/-- Real reference interior moment functional for `RT_1`. -/
noncomputable def interiorMomentRT1R (comp : Fin 2) (q : VecPolyR) : ℝ :=
  if comp = 0 then polyMomentR monomialIntegralR q.1
  else polyMomentR monomialIntegralR q.2

/-- Row-wise real reference moments for `RT_1`, indexed as `dofMatrix`. -/
noncomputable def referenceMomentRowRT1R (i : Fin 8) (q : VecPolyR) : ℝ :=
  if i = 0 then faceMomentRT1R 0 0 q
  else if i = 1 then faceMomentRT1R 0 1 q
  else if i = 2 then faceMomentRT1R 1 0 q
  else if i = 3 then faceMomentRT1R 1 1 q
  else if i = 4 then faceMomentRT1R 2 0 q
  else if i = 5 then faceMomentRT1R 2 1 q
  else if i = 6 then interiorMomentRT1R 0 q
  else interiorMomentRT1R 1 q

lemma faceMomentRT1R_add (edge : Fin 3) (i : Fin 2) (q r : VecPolyR) :
    faceMomentRT1R edge i (q + r) =
      faceMomentRT1R edge i q + faceMomentRT1R edge i r := by
  fin_cases edge <;> simp [faceMomentRT1R, polyMomentR_add] <;> ring

lemma faceMomentRT1R_smul (edge : Fin 3) (i : Fin 2) (a : ℝ) (q : VecPolyR) :
    faceMomentRT1R edge i (a • q) = a * faceMomentRT1R edge i q := by
  fin_cases edge
  · simp [faceMomentRT1R, polyMomentR_smul]
  · simp [faceMomentRT1R, polyMomentR_smul, ← smul_add]
  · simp [faceMomentRT1R, polyMomentR_smul]

lemma interiorMomentRT1R_add (comp : Fin 2) (q r : VecPolyR) :
    interiorMomentRT1R comp (q + r) =
      interiorMomentRT1R comp q + interiorMomentRT1R comp r := by
  fin_cases comp <;> simp [interiorMomentRT1R, polyMomentR_add]

lemma interiorMomentRT1R_smul (comp : Fin 2) (a : ℝ) (q : VecPolyR) :
    interiorMomentRT1R comp (a • q) = a * interiorMomentRT1R comp q := by
  fin_cases comp <;> simp [interiorMomentRT1R, polyMomentR_smul]

lemma referenceMomentRowRT1R_add (i : Fin 8) (q r : VecPolyR) :
    referenceMomentRowRT1R i (q + r) =
      referenceMomentRowRT1R i q + referenceMomentRowRT1R i r := by
  fin_cases i <;>
    simp [referenceMomentRowRT1R, faceMomentRT1R_add, interiorMomentRT1R_add]

lemma referenceMomentRowRT1R_smul (i : Fin 8) (a : ℝ) (q : VecPolyR) :
    referenceMomentRowRT1R i (a • q) = a * referenceMomentRowRT1R i q := by
  fin_cases i <;>
    simp [referenceMomentRowRT1R, faceMomentRT1R_smul, interiorMomentRT1R_smul]

/-- The real row functional as a linear map on real vector polynomials. -/
noncomputable def referenceMomentRowRT1RLinear (i : Fin 8) :
    VecPolyR →ₗ[ℝ] ℝ where
  toFun := referenceMomentRowRT1R i
  map_add' := referenceMomentRowRT1R_add i
  map_smul' := referenceMomentRowRT1R_smul i

/-! ## Analytic integral forms over `ℝ` -/

/-- Real-coefficient analytic face moments as explicit interval integrals. -/
noncomputable def actualFaceMomentRT1R (edge : Fin 3) (i : Fin 2) (q : VecPolyR) : ℝ :=
  if edge = 0 then
    -(∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then t else 0) q.2) *
        legendre2 (fin2ToFin3 i) t)
  else if edge = 1 then
    ∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 1 - t else t) (q.1 + q.2)) *
        legendre2 (fin2ToFin3 i) t
  else
    -(∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 0 else 1 - t) q.1) *
        legendre2 (fin2ToFin3 i) t)

/-- Real-coefficient analytic interior flux moments as iterated integrals. -/
noncomputable def actualInteriorMomentRT1R (comp : Fin 2) (q : VecPolyR) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ y in (0 : ℝ)..(1 - x),
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y)
        (if comp = 0 then q.1 else q.2)) * interiorTest 0 x y

/-- The polynomial-weight face functional is the analytic interval integral. -/
theorem faceMomentRT1R_eq_actualFaceMomentRT1R (edge : Fin 3) (i : Fin 2)
    (q : VecPolyR) :
    faceMomentRT1R edge i q = actualFaceMomentRT1R edge i q := by
  by_cases h0 : edge = 0
  · subst h0
    simp only [faceMomentRT1R, actualFaceMomentRT1R]
    have hw : edgeBottomWeightR i =
        fun s => -((edgeBottomWeightRT2 (fin2ToFin3 i) s : ℚ) : ℝ) := by
      funext s
      unfold edgeBottomWeightR
      rw [edgeBottomWeight_eq_neg_RT2]
      push_cast
      ring
    rw [hw, polyMomentR_neg, bottom_weightRT2_polyMoment_eq_eval]
    simp [bottomEdgeEvalMoment]
  · by_cases h1 : edge = 1
    · subst h1
      simp only [faceMomentRT1R, actualFaceMomentRT1R, ite_eq_right h0]
      have hw : edgeDiagWeightR i =
          fun s => ((edgeDiagWeightRT2 (fin2ToFin3 i) s : ℚ) : ℝ) := by
        funext s
        unfold edgeDiagWeightR
        rw [edgeDiagWeight_eq_RT2]
      rw [hw, diagonal_weightRT2_polyMoment_eq_eval]
      simp [diagEdgeEvalMoment]
    · have h2 : edge = 2 := by
        fin_cases edge <;> simp_all
      subst h2
      simp only [faceMomentRT1R, actualFaceMomentRT1R, ite_eq_right h0,
        ite_eq_right h1]
      have hw : edgeLeftWeightR i =
          fun s => -((edgeLeftWeightRT2 (fin2ToFin3 i) s : ℚ) : ℝ) := by
        funext s
        unfold edgeLeftWeightR
        rw [edgeLeftWeight_eq_neg_RT2]
        push_cast
        ring
      rw [hw, polyMomentR_neg, left_weightRT2_polyMoment_eq_eval]
      simp [leftEdgeEvalMoment]

/-- The polynomial-weight interior functional is the analytic iterated integral. -/
theorem interiorMomentRT1R_eq_actualInteriorMomentRT1R (comp : Fin 2)
    (q : VecPolyR) :
    interiorMomentRT1R comp q = actualInteriorMomentRT1R comp q := by
  have hw : monomialIntegralR =
      fun s => ((interiorWeightRT2 0 s : ℚ) : ℝ) := by
    funext s
    rw [monomialIntegralR_eq_cast]
    simp [interiorWeightRT2]
  fin_cases comp
  · simp [interiorMomentRT1R, actualInteriorMomentRT1R, hw,
      interior_weightRT2_polyMoment_eq_eval]
  · simp [interiorMomentRT1R, actualInteriorMomentRT1R, hw,
      interior_weightRT2_polyMoment_eq_eval]

/-! ## Compatibility with the rational functionals -/

lemma faceMomentRT1R_mapRatToRealVec (edge : Fin 3) (i : Fin 2) (q : VecPoly) :
    faceMomentRT1R edge i (mapRatToRealVec q) = ((faceMoment edge i q : ℚ) : ℝ) := by
  by_cases h0 : edge = 0
  · subst h0
    simp [faceMomentRT1R, faceMoment, mapRatToRealVec]
    unfold edgeBottomWeightR
    rw [← polyMoment_cast_map (edgeBottomWeight i) q.2]
  · by_cases h1 : edge = 1
    · subst h1
      simp [faceMomentRT1R, faceMoment, mapRatToRealVec]
      unfold edgeDiagWeightR
      rw [show mapRatToReal q.1 + mapRatToReal q.2 =
          mapRatToReal (q.1 + q.2) by
        exact (map_add mapRatToReal q.1 q.2).symm]
      rw [← polyMoment_cast_map (edgeDiagWeight i) (q.1 + q.2)]
    · have h2 : edge = 2 := by
        fin_cases edge <;> simp_all
      subst h2
      simp [faceMomentRT1R, faceMoment, mapRatToRealVec]
      unfold edgeLeftWeightR
      rw [← polyMoment_cast_map (edgeLeftWeight i) q.1]

lemma interiorMomentRT1R_mapRatToRealVec (comp : Fin 2) (q : VecPoly) :
    interiorMomentRT1R comp (mapRatToRealVec q) =
      ((interiorMoment comp q : ℚ) : ℝ) := by
  have hw : monomialIntegralR =
      fun s => ((monomialIntegral s : ℚ) : ℝ) := by
    funext s
    exact monomialIntegralR_eq_cast s
  fin_cases comp
  · simp [interiorMomentRT1R, interiorMoment, mapRatToRealVec]
    rw [hw, ← polyMoment_cast_map monomialIntegral q.1]
  · simp [interiorMomentRT1R, interiorMoment, mapRatToRealVec]
    rw [hw, ← polyMoment_cast_map monomialIntegral q.2]

lemma actualFaceMomentRT1R_mapRatToRealVec (edge : Fin 3) (i : Fin 2)
    (q : VecPoly) :
    actualFaceMomentRT1R edge i (mapRatToRealVec q) =
      actualFaceMoment edge i q := by
  by_cases h0 : edge = 0
  · subst h0
    simp [actualFaceMomentRT1R, actualFaceMoment, mapRatToRealVec]
  · by_cases h1 : edge = 1
    · subst h1
      simp [actualFaceMomentRT1R, actualFaceMoment, mapRatToRealVec, map_add]
    · have h2 : edge = 2 := by
        fin_cases edge <;> simp_all
      subst h2
      simp [actualFaceMomentRT1R, actualFaceMoment, mapRatToRealVec]

lemma actualInteriorMomentRT1R_mapRatToRealVec (comp : Fin 2) (q : VecPoly) :
    actualInteriorMomentRT1R comp (mapRatToRealVec q) =
      actualInteriorMoment comp q := by
  fin_cases comp <;>
    simp [actualInteriorMomentRT1R, actualInteriorMoment, mapRatToRealVec]

lemma referenceMomentRowRT1R_mapRatToRealVec (i : Fin 8) (q : VecPoly) :
    referenceMomentRowRT1R i (mapRatToRealVec q) =
      ((referenceMomentRow i q : ℚ) : ℝ) := by
  fin_cases i <;>
    simp [referenceMomentRowRT1R, referenceMomentRow,
      faceMomentRT1R_mapRatToRealVec, interiorMomentRT1R_mapRatToRealVec]

/-! ## Bridge to the real-cast DOF matrix -/

lemma referenceMomentRowRT1R_basisRT1R (i j : Fin 8) :
    referenceMomentRowRT1R i (basisRT1R j) = ((dofMatrix i j : ℚ) : ℝ) := by
  change referenceMomentRowRT1R i (mapRatToRealVec (basisRT1 j)) = _
  rw [referenceMomentRowRT1R_mapRatToRealVec i (basisRT1 j)]
  have h2 : referenceMomentRow i (basisRT1 j) = dofMatrix i j := by
    have h := congrFun (congrFun dofMatrixMoments_eq_dofMatrix i) j
    simpa [dofMatrixMoments] using h
  rw [h2]

/-- The real row moments of the real basis extension are the cast DOF matrix
entries. -/
theorem referenceMomentRowRT1R_basisLinRT1R (i : Fin 8) (c : Fin 8 → ℝ) :
    referenceMomentRowRT1R i (basisLinRT1R c) = (dofMatrixRT1R.mulVec c) i := by
  let f := referenceMomentRowRT1RLinear i
  have hsum : referenceMomentRowRT1R i (basisLinRT1R c) =
      ∑ j : Fin 8, c j * referenceMomentRowRT1R i (basisRT1R j) := by
    change f (∑ j : Fin 8, c j • basisRT1R j) = _
    simp [f, referenceMomentRowRT1RLinear, map_sum, map_smul, smul_eq_mul]
  rw [hsum]
  simp only [referenceMomentRowRT1R_basisRT1R]
  simp [dofMatrixRT1R, Matrix.mulVec_apply_eq_sum, mul_comm]

/-- Vector form of the real moment bridge. -/
theorem referenceMomentVectorRT1R_basisLinRT1R (c : Fin 8 → ℝ) :
    (fun i : Fin 8 => referenceMomentRowRT1R i (basisLinRT1R c)) =
      dofMatrixRT1R.mulVec c := by
  funext i
  exact referenceMomentRowRT1R_basisLinRT1R i c

/-- The real moment map on real `RT_1` coefficient vectors is a bijection. -/
theorem realMomentMapRT1R_bijective :
    Function.Bijective (fun c : Fin 8 → ℝ => fun i : Fin 8 =>
      referenceMomentRowRT1R i (basisLinRT1R c)) := by
  have h : (fun c : Fin 8 → ℝ => fun i : Fin 8 =>
      referenceMomentRowRT1R i (basisLinRT1R c)) = dofMatrixRT1R.mulVec := by
    funext c
    exact referenceMomentVectorRT1R_basisLinRT1R c
  rw [h]
  exact dofMatrixRT1R_mulVec_bijective

/-- On rational coefficient data the real moment map agrees with the cast of
the rational symbolic moment map. -/
theorem referenceMomentRowRT1R_basisLinRT1R_of_rat (i : Fin 8) (c : Fin 8 → ℚ) :
    referenceMomentRowRT1R i (basisLinRT1R (fun j => (c j : ℝ))) =
      ((referenceMomentRow i (basisLin c) : ℚ) : ℝ) := by
  rw [referenceMomentRowRT1R_basisLinRT1R, referenceMomentRow_basisLin,
    dofMatrixMoments_eq_dofMatrix]
  simp [dofMatrixRT1R, Matrix.mulVec_apply_eq_sum, Rat.cast_sum, Rat.cast_mul,
    mul_comm]

/-! ## Real `RT_2` analogue

The same construction applies to the `r = 2` basis.  The rational weights are
those of `ReferenceRT2Moments` and are already oriented; the real functionals
are obtained by casting those weights and using `polyMomentR`. -/

/-- Componentwise real extension of the rational `RT_2` basis. -/
noncomputable def basisRT2R : Fin 15 → VecPolyR :=
  fun i => mapRatToRealVec (basisRT2 i)

/-- Real coefficient linear combination of the real `RT_2` basis. -/
noncomputable def basisLinRT2R : (Fin 15 → ℝ) →ₗ[ℝ] VecPolyR where
  toFun c := ∑ i : Fin 15, c i • basisRT2R i
  map_add' c d := by
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' a c := by
    simp [Finset.smul_sum, smul_smul]

/-- Real bottom-edge normal-moment weight for `RT_2`. -/
noncomputable def edgeBottomWeightRT2R (i : Fin 3) (s : Fin 2 →₀ ℕ) : ℝ :=
  ((edgeBottomWeightRT2 i s : ℚ) : ℝ)

/-- Real diagonal-edge moment weight for `RT_2`. -/
noncomputable def edgeDiagWeightRT2R (i : Fin 3) (s : Fin 2 →₀ ℕ) : ℝ :=
  ((edgeDiagWeightRT2 i s : ℚ) : ℝ)

/-- Real left-edge normal-moment weight for `RT_2`. -/
noncomputable def edgeLeftWeightRT2R (i : Fin 3) (s : Fin 2 →₀ ℕ) : ℝ :=
  ((edgeLeftWeightRT2 i s : ℚ) : ℝ)

/-- Real interior moment weight for `RT_2`. -/
noncomputable def interiorWeightRT2R (i : Fin 3) (s : Fin 2 →₀ ℕ) : ℝ :=
  ((interiorWeightRT2 i s : ℚ) : ℝ)

/-- Real reference face moment functional for `RT_2`. -/
noncomputable def faceMomentRT2R (edge : Fin 3) (i : Fin 3) (q : VecPolyR) : ℝ :=
  if edge = 0 then
    polyMomentR (edgeBottomWeightRT2R i) q.2
  else if edge = 1 then
    polyMomentR (edgeDiagWeightRT2R i) (q.1 + q.2)
  else
    polyMomentR (edgeLeftWeightRT2R i) q.1

/-- Real reference interior moment functional for `RT_2`. -/
noncomputable def interiorMomentRT2R (comp : Fin 2) (i : Fin 3) (q : VecPolyR) : ℝ :=
  if comp = 0 then polyMomentR (interiorWeightRT2R i) q.1
  else polyMomentR (interiorWeightRT2R i) q.2

/-- Row-wise real reference moments for `RT_2`, indexed as `dofMatrixRT2`. -/
noncomputable def referenceMomentRowRT2R (r : Fin 15) (q : VecPolyR) : ℝ :=
  if r.val < 3 then faceMomentRT2R 0 (fin3OfNat r.val) q
  else if r.val < 6 then faceMomentRT2R 1 (fin3OfNat (r.val - 3)) q
  else if r.val < 9 then faceMomentRT2R 2 (fin3OfNat (r.val - 6)) q
  else if r.val < 12 then interiorMomentRT2R 0 (fin3OfNat (r.val - 9)) q
  else interiorMomentRT2R 1 (fin3OfNat (r.val - 12)) q

lemma faceMomentRT2R_add (edge : Fin 3) (i : Fin 3) (q r : VecPolyR) :
    faceMomentRT2R edge i (q + r) =
      faceMomentRT2R edge i q + faceMomentRT2R edge i r := by
  fin_cases edge
  · simp [faceMomentRT2R, polyMomentR_add]
  · simp [faceMomentRT2R, polyMomentR_add]
    ring
  · simp [faceMomentRT2R, polyMomentR_add]

lemma faceMomentRT2R_smul (edge : Fin 3) (i : Fin 3) (a : ℝ) (q : VecPolyR) :
    faceMomentRT2R edge i (a • q) = a * faceMomentRT2R edge i q := by
  fin_cases edge
  · simp [faceMomentRT2R, polyMomentR_smul]
  · simp [faceMomentRT2R, polyMomentR_smul, ← smul_add]
  · simp [faceMomentRT2R, polyMomentR_smul]

lemma interiorMomentRT2R_add (comp : Fin 2) (i : Fin 3) (q r : VecPolyR) :
    interiorMomentRT2R comp i (q + r) =
      interiorMomentRT2R comp i q + interiorMomentRT2R comp i r := by
  fin_cases comp <;> simp [interiorMomentRT2R, polyMomentR_add]

lemma interiorMomentRT2R_smul (comp : Fin 2) (i : Fin 3) (a : ℝ) (q : VecPolyR) :
    interiorMomentRT2R comp i (a • q) = a * interiorMomentRT2R comp i q := by
  fin_cases comp <;> simp [interiorMomentRT2R, polyMomentR_smul]

lemma referenceMomentRowRT2R_add (r : Fin 15) (q s : VecPolyR) :
    referenceMomentRowRT2R r (q + s) =
      referenceMomentRowRT2R r q + referenceMomentRowRT2R r s := by
  unfold referenceMomentRowRT2R
  split_ifs <;> simp [faceMomentRT2R_add, interiorMomentRT2R_add]

lemma referenceMomentRowRT2R_smul (r : Fin 15) (a : ℝ) (q : VecPolyR) :
    referenceMomentRowRT2R r (a • q) = a * referenceMomentRowRT2R r q := by
  unfold referenceMomentRowRT2R
  split_ifs <;> simp [faceMomentRT2R_smul, interiorMomentRT2R_smul]

/-- The real `RT_2` row functional as a linear map. -/
noncomputable def referenceMomentRowRT2RLinear (i : Fin 15) :
    VecPolyR →ₗ[ℝ] ℝ where
  toFun := referenceMomentRowRT2R i
  map_add' := referenceMomentRowRT2R_add i
  map_smul' := referenceMomentRowRT2R_smul i

/-- Real-coefficient analytic face moments for `RT_2`. -/
noncomputable def actualFaceMomentRT2R (edge : Fin 3) (i : Fin 3) (q : VecPolyR) : ℝ :=
  if edge = 0 then
    -(∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then t else 0) q.2) *
        legendre2 i t)
  else if edge = 1 then
    ∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 1 - t else t) (q.1 + q.2)) *
        legendre2 i t
  else
    -(∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 0 else 1 - t) q.1) *
        legendre2 i t)

/-- Real-coefficient analytic interior moments for `RT_2`. -/
noncomputable def actualInteriorMomentRT2R (comp : Fin 2) (i : Fin 3)
    (q : VecPolyR) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ y in (0 : ℝ)..(1 - x),
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y)
        (if comp = 0 then q.1 else q.2)) * interiorTest i x y

/-- The `RT_2` polynomial-weight face functional is the analytic integral. -/
theorem faceMomentRT2R_eq_actualFaceMomentRT2R (edge : Fin 3) (i : Fin 3)
    (q : VecPolyR) :
    faceMomentRT2R edge i q = actualFaceMomentRT2R edge i q := by
  by_cases h0 : edge = 0
  · subst h0
    simp only [faceMomentRT2R, actualFaceMomentRT2R]
    have hw : edgeBottomWeightRT2R i =
        fun s => ((edgeBottomWeightRT2 i s : ℚ) : ℝ) := by
      funext s
      unfold edgeBottomWeightRT2R
      rfl
    rw [hw, bottom_weightRT2_polyMoment_eq_eval]
    simp [bottomEdgeEvalMoment]
  · by_cases h1 : edge = 1
    · subst h1
      simp only [faceMomentRT2R, actualFaceMomentRT2R, ite_eq_right h0]
      have hw : edgeDiagWeightRT2R i =
          fun s => ((edgeDiagWeightRT2 i s : ℚ) : ℝ) := by
        funext s
        unfold edgeDiagWeightRT2R
        rfl
      rw [hw, diagonal_weightRT2_polyMoment_eq_eval]
      simp [diagEdgeEvalMoment]
    · have h2 : edge = 2 := by
        fin_cases edge <;> simp_all
      subst h2
      simp only [faceMomentRT2R, actualFaceMomentRT2R, ite_eq_right h0,
        ite_eq_right h1]
      have hw : edgeLeftWeightRT2R i =
          fun s => ((edgeLeftWeightRT2 i s : ℚ) : ℝ) := by
        funext s
        unfold edgeLeftWeightRT2R
        rfl
      rw [hw, left_weightRT2_polyMoment_eq_eval]
      simp [leftEdgeEvalMoment]

/-- The `RT_2` polynomial-weight interior functional is the analytic integral. -/
theorem interiorMomentRT2R_eq_actualInteriorMomentRT2R (comp : Fin 2)
    (i : Fin 3) (q : VecPolyR) :
    interiorMomentRT2R comp i q = actualInteriorMomentRT2R comp i q := by
  have hw : interiorWeightRT2R i =
      fun s => ((interiorWeightRT2 i s : ℚ) : ℝ) := by
    funext s
    unfold interiorWeightRT2R
    rfl
  fin_cases comp <;>
    simp [interiorMomentRT2R, actualInteriorMomentRT2R, hw,
      interior_weightRT2_polyMoment_eq_eval]

lemma faceMomentRT2R_mapRatToRealVec (edge : Fin 3) (i : Fin 3) (q : VecPoly) :
    faceMomentRT2R edge i (mapRatToRealVec q) =
      ((faceMomentRT2 edge i q : ℚ) : ℝ) := by
  by_cases h0 : edge = 0
  · subst h0
    simp [faceMomentRT2R, faceMomentRT2, mapRatToRealVec]
    unfold edgeBottomWeightRT2R
    rw [← polyMoment_cast_map (edgeBottomWeightRT2 i) q.2]
  · by_cases h1 : edge = 1
    · subst h1
      simp [faceMomentRT2R, faceMomentRT2, mapRatToRealVec]
      unfold edgeDiagWeightRT2R
      rw [show mapRatToReal q.1 + mapRatToReal q.2 =
          mapRatToReal (q.1 + q.2) by
        exact (map_add mapRatToReal q.1 q.2).symm]
      rw [← polyMoment_cast_map (edgeDiagWeightRT2 i) (q.1 + q.2)]
    · have h2 : edge = 2 := by
        fin_cases edge <;> simp_all
      subst h2
      simp [faceMomentRT2R, faceMomentRT2, mapRatToRealVec]
      unfold edgeLeftWeightRT2R
      rw [← polyMoment_cast_map (edgeLeftWeightRT2 i) q.1]

lemma interiorMomentRT2R_mapRatToRealVec (comp : Fin 2) (i : Fin 3)
    (q : VecPoly) :
    interiorMomentRT2R comp i (mapRatToRealVec q) =
      ((interiorMomentRT2 comp i q : ℚ) : ℝ) := by
  fin_cases comp
  · simp [interiorMomentRT2R, interiorMomentRT2, mapRatToRealVec]
    unfold interiorWeightRT2R
    rw [← polyMoment_cast_map (interiorWeightRT2 i) q.1]
  · simp [interiorMomentRT2R, interiorMomentRT2, mapRatToRealVec]
    unfold interiorWeightRT2R
    rw [← polyMoment_cast_map (interiorWeightRT2 i) q.2]

lemma actualFaceMomentRT2R_mapRatToRealVec (edge : Fin 3) (i : Fin 3)
    (q : VecPoly) :
    actualFaceMomentRT2R edge i (mapRatToRealVec q) =
      actualFaceMomentRT2 edge i q := by
  by_cases h0 : edge = 0
  · subst h0
    simp [actualFaceMomentRT2R, actualFaceMomentRT2, mapRatToRealVec]
  · by_cases h1 : edge = 1
    · subst h1
      simp [actualFaceMomentRT2R, actualFaceMomentRT2, mapRatToRealVec, map_add]
    · have h2 : edge = 2 := by
        fin_cases edge <;> simp_all
      subst h2
      simp [actualFaceMomentRT2R, actualFaceMomentRT2, mapRatToRealVec]

lemma actualInteriorMomentRT2R_mapRatToRealVec (comp : Fin 2) (i : Fin 3)
    (q : VecPoly) :
    actualInteriorMomentRT2R comp i (mapRatToRealVec q) =
      actualInteriorMomentRT2 comp i q := by
  fin_cases comp <;>
    simp [actualInteriorMomentRT2R, actualInteriorMomentRT2, mapRatToRealVec]

lemma referenceMomentRowRT2R_mapRatToRealVec (r : Fin 15) (q : VecPoly) :
    referenceMomentRowRT2R r (mapRatToRealVec q) =
      ((referenceMomentRowRT2 r q : ℚ) : ℝ) := by
  unfold referenceMomentRowRT2R referenceMomentRowRT2
  split_ifs <;>
    simp [faceMomentRT2R_mapRatToRealVec, interiorMomentRT2R_mapRatToRealVec]

lemma referenceMomentRowRT2R_basisRT2R (i j : Fin 15) :
    referenceMomentRowRT2R i (basisRT2R j) =
      ((dofMatrixRT2 i j : ℚ) : ℝ) := by
  change referenceMomentRowRT2R i (mapRatToRealVec (basisRT2 j)) = _
  rw [referenceMomentRowRT2R_mapRatToRealVec i (basisRT2 j)]
  have h2 : referenceMomentRowRT2 i (basisRT2 j) = dofMatrixRT2 i j := by
    have h := congrFun (congrFun dofMatrixMomentsRT2_eq_dofMatrixRT2 i) j
    simpa [dofMatrixMomentsRT2] using h
  rw [h2]

/-- Real `RT_2` row moments of the real basis extension are the cast DOF
matrix entries. -/
theorem referenceMomentRowRT2R_basisLinRT2R (i : Fin 15) (c : Fin 15 → ℝ) :
    referenceMomentRowRT2R i (basisLinRT2R c) = (dofMatrixRT2R.mulVec c) i := by
  let f := referenceMomentRowRT2RLinear i
  have hsum : referenceMomentRowRT2R i (basisLinRT2R c) =
      ∑ j : Fin 15, c j * referenceMomentRowRT2R i (basisRT2R j) := by
    change f (∑ j : Fin 15, c j • basisRT2R j) = _
    simp [f, referenceMomentRowRT2RLinear, map_sum, map_smul, smul_eq_mul]
  rw [hsum]
  simp only [referenceMomentRowRT2R_basisRT2R]
  simp [dofMatrixRT2R, Matrix.mulVec_apply_eq_sum, mul_comm]

/-- Vector form of the real `RT_2` moment bridge. -/
theorem referenceMomentVectorRT2R_basisLinRT2R (c : Fin 15 → ℝ) :
    (fun i : Fin 15 => referenceMomentRowRT2R i (basisLinRT2R c)) =
      dofMatrixRT2R.mulVec c := by
  funext i
  exact referenceMomentRowRT2R_basisLinRT2R i c

/-- The real `RT_2` moment map on real coefficient vectors is a bijection. -/
theorem realMomentMapRT2R_bijective :
    Function.Bijective (fun c : Fin 15 → ℝ => fun i : Fin 15 =>
      referenceMomentRowRT2R i (basisLinRT2R c)) := by
  have h : (fun c : Fin 15 → ℝ => fun i : Fin 15 =>
      referenceMomentRowRT2R i (basisLinRT2R c)) = dofMatrixRT2R.mulVec := by
    funext c
    exact referenceMomentVectorRT2R_basisLinRT2R c
  rw [h]
  exact dofMatrixRT2R_mulVec_bijective

/-- On rational data the real `RT_2` moment map agrees with the cast of the
rational symbolic moment map. -/
theorem referenceMomentRowRT2R_basisLinRT2R_of_rat (i : Fin 15)
    (c : Fin 15 → ℚ) :
    referenceMomentRowRT2R i (basisLinRT2R (fun j => (c j : ℝ))) =
      ((referenceMomentRowRT2 i (basisLinRT2 c) : ℚ) : ℝ) := by
  rw [referenceMomentRowRT2R_basisLinRT2R, referenceMomentRowRT2_basisLin,
    dofMatrixMomentsRT2_eq_dofMatrixRT2]
  simp [dofMatrixRT2R, Matrix.mulVec_apply_eq_sum, Rat.cast_sum, Rat.cast_mul,
    mul_comm]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.faceMomentRT1R_eq_actualFaceMomentRT1R
#print axioms HOFVM.PFRTTri.interiorMomentRT1R_eq_actualInteriorMomentRT1R
#print axioms HOFVM.PFRTTri.actualFaceMomentRT1R_mapRatToRealVec
#print axioms HOFVM.PFRTTri.actualInteriorMomentRT1R_mapRatToRealVec
#print axioms HOFVM.PFRTTri.referenceMomentRowRT1R_basisRT1R
#print axioms HOFVM.PFRTTri.referenceMomentRowRT1R_basisLinRT1R
#print axioms HOFVM.PFRTTri.referenceMomentRowRT1R_basisLinRT1R_of_rat
#print axioms HOFVM.PFRTTri.realMomentMapRT1R_bijective
#print axioms HOFVM.PFRTTri.faceMomentRT2R_eq_actualFaceMomentRT2R
#print axioms HOFVM.PFRTTri.interiorMomentRT2R_eq_actualInteriorMomentRT2R
#print axioms HOFVM.PFRTTri.referenceMomentRowRT2R_basisLinRT2R
#print axioms HOFVM.PFRTTri.referenceMomentRowRT2R_basisLinRT2R_of_rat
#print axioms HOFVM.PFRTTri.realMomentMapRT2R_bijective
