/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT1Integrals
import HOFVM.PFRTTri.ReferenceRT2PolynomialEdge
import HOFVM.PFRTTri.ReferenceRT2PolynomialInterior
import HOFVM.PFRTTri.ReferenceIntegralCast

/-!
# Polynomial-level analytic realization of `r=1` moments

This file transports the polynomial-level `r=2` edge/interior analytic
identities to the `r=1` symbolic face and interior moment functionals.
The `r=1` weights equal the corresponding `r=2` weights up to the explicit
orientation sign.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

noncomputable def fin2ToFin3 (i : Fin 2) : Fin 3 :=
  if i = 0 then 0 else 1

lemma edgeBottomWeight_eq_neg_RT2 (i : Fin 2) (s : Fin 2 →₀ ℕ) :
    edgeBottomWeight i s = - edgeBottomWeightRT2 (fin2ToFin3 i) s := by
  fin_cases i <;> by_cases hs : s 1 = 0 <;>
    simp [edgeBottomWeight, edgeBottomWeightRT2, fin2ToFin3, hs]

lemma edgeDiagWeight_eq_RT2 (i : Fin 2) (s : Fin 2 →₀ ℕ) :
    edgeDiagWeight i s = edgeDiagWeightRT2 (fin2ToFin3 i) s := by
  fin_cases i <;> simp [edgeDiagWeight, edgeDiagWeightRT2, fin2ToFin3]

lemma edgeLeftWeight_eq_neg_RT2 (i : Fin 2) (s : Fin 2 →₀ ℕ) :
    edgeLeftWeight i s = - edgeLeftWeightRT2 (fin2ToFin3 i) s := by
  fin_cases i <;> by_cases hs : s 0 = 0 <;>
    simp [edgeLeftWeight, edgeLeftWeightRT2, fin2ToFin3, hs]

lemma polyMomentR_neg (w : (Fin 2 →₀ ℕ) → ℝ) (p : R2PolyR) :
    polyMomentR (fun s => -w s) p = - polyMomentR w p := by
  simp [polyMomentR, Finsupp.sum, mul_neg, Finset.sum_neg_distrib]

lemma polyMoment_cast_map (w : (Fin 2 →₀ ℕ) → ℚ) (p : R2Poly) :
    ((polyMoment w p : ℚ) : ℝ) =
      polyMomentR (fun s => ((w s : ℚ) : ℝ)) (mapRatToReal p) := by
  have hcoeff : ∀ s,
      (mapRatToReal p).coeff s = algebraMap ℚ ℝ (p.coeff s) := by
    intro s
    exact MvPolynomial.coeff_map (f := algebraMap ℚ ℝ) p s
  have hinj : Function.Injective (algebraMap ℚ ℝ) := by
    intro a b h
    exact_mod_cast h
  have hsupp : (mapRatToReal p).coeff.support = p.coeff.support := by
    have hsupp' : (MvPolynomial.map (algebraMap ℚ ℝ) p).support = p.support :=
      MvPolynomial.support_map_of_injective p hinj
    simpa [mapRatToReal, MvPolynomial.support] using hsupp'
  unfold polyMoment polyMomentR
  simp [Finsupp.sum, MvPolynomial.support, hcoeff, hsupp]

lemma bottom_polyMoment_cast (i : Fin 2) (p : R2Poly) :
    ((polyMoment (edgeBottomWeight i) p : ℚ) : ℝ) =
      ∫ t in (0 : ℝ)..1,
        (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then t else 0)
          (mapRatToReal p)) * legendre2 (fin2ToFin3 i) t := by
  rw [polyMoment_cast_map]
  have hw : (fun s => ((edgeBottomWeight i s : ℚ) : ℝ)) =
      fun s => -((edgeBottomWeightRT2 (fin2ToFin3 i) s : ℚ) : ℝ) := by
    funext s
    rw [edgeBottomWeight_eq_neg_RT2]
    push_cast
    ring
  rw [hw, polyMomentR_neg, bottom_weightRT2_polyMoment_eq_eval]
  unfold bottomEdgeEvalMoment
  simp

lemma diagonal_polyMoment_cast (i : Fin 2) (p : R2Poly) :
    ((polyMoment (edgeDiagWeight i) p : ℚ) : ℝ) =
      ∫ t in (0 : ℝ)..1,
        (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 1 - t else t)
          (mapRatToReal p)) * legendre2 (fin2ToFin3 i) t := by
  rw [polyMoment_cast_map]
  have hw : (fun s => ((edgeDiagWeight i s : ℚ) : ℝ)) =
      fun s => ((edgeDiagWeightRT2 (fin2ToFin3 i) s : ℚ) : ℝ) := by
    funext s
    rw [edgeDiagWeight_eq_RT2]
  rw [hw, diagonal_weightRT2_polyMoment_eq_eval]
  rfl

lemma left_polyMoment_cast (i : Fin 2) (p : R2Poly) :
    ((polyMoment (edgeLeftWeight i) p : ℚ) : ℝ) =
      ∫ t in (0 : ℝ)..1,
        (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 0 else 1 - t)
          (mapRatToReal p)) * legendre2 (fin2ToFin3 i) t := by
  rw [polyMoment_cast_map]
  have hw : (fun s => ((edgeLeftWeight i s : ℚ) : ℝ)) =
      fun s => -((edgeLeftWeightRT2 (fin2ToFin3 i) s : ℚ) : ℝ) := by
    funext s
    rw [edgeLeftWeight_eq_neg_RT2]
    push_cast
    ring
  rw [hw, polyMomentR_neg, left_weightRT2_polyMoment_eq_eval]
  unfold leftEdgeEvalMoment
  simp

lemma interior_polyMoment_cast (p : R2Poly) :
    ((polyMoment monomialIntegral p : ℚ) : ℝ) =
      ∫ x in (0 : ℝ)..1,
        ∫ y in (0 : ℝ)..(1 - x),
          (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y)
            (mapRatToReal p)) * interiorTest 0 x y := by
  rw [polyMoment_cast_map]
  have hw : (fun s => ((monomialIntegral s : ℚ) : ℝ)) =
      fun s => ((interiorWeightRT2 0 s : ℚ) : ℝ) := by
    funext s
    simp [interiorWeightRT2]
  rw [hw, interior_weightRT2_polyMoment_eq_eval]

noncomputable def actualFaceMoment (edge : Fin 3) (i : Fin 2) (q : VecPoly) : ℝ :=
  if edge = 0 then
    -(∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then t else 0)
        (mapRatToReal q.2)) * legendre2 (fin2ToFin3 i) t)
  else if edge = 1 then
    ∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 1 - t else t)
        (mapRatToReal (q.1 + q.2))) * legendre2 (fin2ToFin3 i) t
  else
    -(∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 0 else 1 - t)
        (mapRatToReal q.1)) * legendre2 (fin2ToFin3 i) t)

theorem faceMoment_cast_eq_actual (edge : Fin 3) (i : Fin 2) (q : VecPoly) :
    ((faceMoment edge i q : ℚ) : ℝ) = actualFaceMoment edge i q := by
  fin_cases edge
  · simp [faceMoment, actualFaceMoment]
    rw [bottom_polyMoment_cast i q.2]
  · simp [faceMoment, actualFaceMoment]
    rw [diagonal_polyMoment_cast i (q.1 + q.2)]
    simp [mapRatToReal, map_add]
  · simp [faceMoment, actualFaceMoment]
    rw [left_polyMoment_cast i q.1]

noncomputable def actualInteriorMoment (comp : Fin 2) (q : VecPoly) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ y in (0 : ℝ)..(1 - x),
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y)
        (mapRatToReal (if comp = 0 then q.1 else q.2))) * interiorTest 0 x y

theorem interiorMoment_cast_eq_actual (comp : Fin 2) (q : VecPoly) :
    ((interiorMoment comp q : ℚ) : ℝ) = actualInteriorMoment comp q := by
  fin_cases comp <;>
    simp [interiorMoment, actualInteriorMoment, interior_polyMoment_cast]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.bottom_polyMoment_cast
#print axioms HOFVM.PFRTTri.diagonal_polyMoment_cast
#print axioms HOFVM.PFRTTri.left_polyMoment_cast
#print axioms HOFVM.PFRTTri.interior_polyMoment_cast
#print axioms HOFVM.PFRTTri.faceMoment_cast_eq_actual
#print axioms HOFVM.PFRTTri.interiorMoment_cast_eq_actual
