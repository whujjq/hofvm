/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2PolynomialInterior
import HOFVM.PFRTTri.ReferenceRT1PolynomialAnalytic

/-!
# Polynomial-level `r=2` face/interior moment package

This file packages the polynomial-level diagonal/bottom/left edge and
interior `1,x,y` identities into the actual `faceMomentRT2` and
`interiorMomentRT2` functionals on vector polynomials.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

noncomputable def actualFaceMomentRT2 (edge : Fin 3) (i : Fin 3) (q : VecPoly) : ℝ :=
  if edge = 0 then
    -(∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then t else 0)
        (mapRatToReal q.2)) * legendre2 i t)
  else if edge = 1 then
    ∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 1 - t else t)
        (mapRatToReal (q.1 + q.2))) * legendre2 i t
  else
    -(∫ t in (0 : ℝ)..1,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then 0 else 1 - t)
        (mapRatToReal q.1)) * legendre2 i t)

theorem faceMomentRT2_cast_eq_actual (edge : Fin 3) (i : Fin 3) (q : VecPoly) :
    ((faceMomentRT2 edge i q : ℚ) : ℝ) = actualFaceMomentRT2 edge i q := by
  fin_cases edge
  · simp [faceMomentRT2, actualFaceMomentRT2]
    rw [polyMoment_cast_map (edgeBottomWeightRT2 i) q.2]
    rw [bottom_weightRT2_polyMoment_eq_eval i (mapRatToReal q.2)]
    rfl
  · simp [faceMomentRT2, actualFaceMomentRT2]
    rw [polyMoment_cast_map (edgeDiagWeightRT2 i) (q.1 + q.2)]
    rw [diagonal_weightRT2_polyMoment_eq_eval i (mapRatToReal (q.1 + q.2))]
    simp [diagEdgeEvalMoment, mapRatToReal, map_add]
  · simp [faceMomentRT2, actualFaceMomentRT2]
    rw [polyMoment_cast_map (edgeLeftWeightRT2 i) q.1]
    rw [left_weightRT2_polyMoment_eq_eval i (mapRatToReal q.1)]
    rfl

noncomputable def actualInteriorMomentRT2 (comp : Fin 2) (i : Fin 3) (q : VecPoly) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ y in (0 : ℝ)..(1 - x),
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then x else y)
        (mapRatToReal (if comp = 0 then q.1 else q.2))) * interiorTest i x y

theorem interiorMomentRT2_cast_eq_actual (comp : Fin 2) (i : Fin 3) (q : VecPoly) :
    ((interiorMomentRT2 comp i q : ℚ) : ℝ) = actualInteriorMomentRT2 comp i q := by
  fin_cases comp
  · simp [interiorMomentRT2, actualInteriorMomentRT2]
    rw [polyMoment_cast_map (interiorWeightRT2 i) q.1]
    rw [interior_weightRT2_polyMoment_eq_eval i (mapRatToReal q.1)]
  · simp [interiorMomentRT2, actualInteriorMomentRT2]
    rw [polyMoment_cast_map (interiorWeightRT2 i) q.2]
    rw [interior_weightRT2_polyMoment_eq_eval i (mapRatToReal q.2)]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.faceMomentRT2_cast_eq_actual
#print axioms HOFVM.PFRTTri.interiorMomentRT2_cast_eq_actual
