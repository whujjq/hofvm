/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePhysicalConservation
import HOFVM.PFRTTri.ReferencePiolaAlgebra

/-!
# Piola transformation of physical face moments

The physical normal flux on each reference edge, measured with the Piola
cofactor, equals the corresponding reference face moment.  The three edge
cases are proved first as separate interval-integral identities.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open Matrix
open scoped BigOperators

noncomputable def cofactor2 (J : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.adjugate J).transpose

noncomputable def edgeParam (e : Fin 3) (t : ℝ) : Fin 2 → ℝ :=
  if e = 0 then fun j => if j = 0 then t else 0
  else if e = 1 then fun j => if j = 0 then 1 - t else t
  else fun j => if j = 0 then 0 else 1 - t

noncomputable def edgeMeasure (e : Fin 3) : Fin 2 → ℝ :=
  if e = 0 then fun j => if j = 0 then 0 else -1
  else if e = 1 then fun _ => 1
  else fun j => if j = 0 then -1 else 0

lemma piola_dot_cofactor
    (J : Matrix (Fin 2) (Fin 2) ℝ) (hdet : J.det ≠ 0) (z m : Fin 2 → ℝ) :
    dotProduct (fun j : Fin 2 => (J.det)⁻¹ * (J.mulVec z) j)
      ((cofactor2 J).mulVec m) = dotProduct z m := by
  have hdet' : J 0 0 * J 1 1 - J 0 1 * J 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, cofactor2,
    Matrix.adjugate_fin_two, Matrix.det_fin_two]
  field_simp [hdet']
  ring

lemma eval_piolaFlux_dot_cofactor
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v x : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qref : Fin 2 → R2PolyR) (m : Fin 2 → ℝ) :
    (∑ j : Fin 2,
      MvPolynomial.eval (affineMapFin J v x)
          (piolaFlux J v hdet qref j) * ((cofactor2 J).mulVec m) j)
      = ∑ l : Fin 2,
          MvPolynomial.eval (fun i : Fin 2 => x i) (qref l) * m l := by
  let z : Fin 2 → ℝ := fun l => MvPolynomial.eval (fun i : Fin 2 => x i) (qref l)
  have hterm : ∀ j : Fin 2,
      MvPolynomial.eval (affineMapFin J v x) (piolaFlux J v hdet qref j)
        = (J.det)⁻¹ * (J.mulVec z) j := by
    intro j
    simpa [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      eval_piolaFlux J v x hdet qref j
  calc
    (∑ j : Fin 2,
      MvPolynomial.eval (affineMapFin J v x)
          (piolaFlux J v hdet qref j) * ((cofactor2 J).mulVec m) j)
        = ∑ j : Fin 2,
            ((J.det)⁻¹ * (J.mulVec z) j) * ((cofactor2 J).mulVec m) j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hterm j]
    _ = dotProduct (fun j : Fin 2 => (J.det)⁻¹ * (J.mulVec z) j)
          ((cofactor2 J).mulVec m) := by
          simp [dotProduct]
    _ = dotProduct z m := piola_dot_cofactor J hdet z m
    _ = ∑ l : Fin 2,
          MvPolynomial.eval (fun i : Fin 2 => x i) (qref l) * m l := by
          simp [dotProduct, z]

noncomputable def physicalFaceMoment
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (q : VecPoly) (edge : Fin 3) (w : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (∑ j : Fin 2,
      MvPolynomial.eval (affineMapFin J v (edgeParam edge t))
          (piolaFlux J v hdet (realVec q) j) *
        ((cofactor2 J).mulVec (edgeMeasure edge)) j) * w t

theorem physicalFaceMoment_edge0
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hpos : 0 < J.det)
    (q : VecPoly) (w : ℝ → ℝ) :
    physicalFaceMoment J v (ne_of_gt hpos) q 0 w
      = -(∫ t in (0 : ℝ)..1,
          MvPolynomial.eval (edgeParam 0 t) (mapRatToReal q.2) * w t) := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [eval_piolaFlux_dot_cofactor J v (edgeParam 0 t) (ne_of_gt hpos)
    (realVec q) (edgeMeasure 0)]
  simp [edgeParam, edgeMeasure, realVec]

theorem physicalFaceMoment_edge1
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hpos : 0 < J.det)
    (q : VecPoly) (w : ℝ → ℝ) :
    physicalFaceMoment J v (ne_of_gt hpos) q 1 w
      = ∫ t in (0 : ℝ)..1,
          MvPolynomial.eval (edgeParam 1 t) (mapRatToReal (q.1 + q.2)) * w t := by
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [eval_piolaFlux_dot_cofactor J v (edgeParam 1 t) (ne_of_gt hpos)
    (realVec q) (edgeMeasure 1)]
  simp [edgeParam, edgeMeasure, realVec, map_add]

theorem physicalFaceMoment_edge2
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hpos : 0 < J.det)
    (q : VecPoly) (w : ℝ → ℝ) :
    physicalFaceMoment J v (ne_of_gt hpos) q 2 w
      = -(∫ t in (0 : ℝ)..1,
          MvPolynomial.eval (edgeParam 2 t) (mapRatToReal q.1) * w t) := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [eval_piolaFlux_dot_cofactor J v (edgeParam 2 t) (ne_of_gt hpos)
    (realVec q) (edgeMeasure 2)]
  simp [edgeParam, edgeMeasure, realVec]

theorem physicalFaceMomentRT1_eq_actual
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hpos : 0 < J.det)
    (q : VecPoly) (edge : Fin 3) (i : Fin 2) :
    physicalFaceMoment J v (ne_of_gt hpos) q edge (legendre2 (fin2ToFin3 i))
      = actualFaceMoment edge i q := by
  fin_cases edge
  · simpa [actualFaceMoment, edgeParam] using
      physicalFaceMoment_edge0 J v hpos q (legendre2 (fin2ToFin3 i))
  · simpa [actualFaceMoment, edgeParam] using
      physicalFaceMoment_edge1 J v hpos q (legendre2 (fin2ToFin3 i))
  · simpa [actualFaceMoment, edgeParam] using
      physicalFaceMoment_edge2 J v hpos q (legendre2 (fin2ToFin3 i))

theorem physicalFaceMomentRT2_eq_actual
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hpos : 0 < J.det)
    (q : VecPoly) (edge : Fin 3) (i : Fin 3) :
    physicalFaceMoment J v (ne_of_gt hpos) q edge (legendre2 i)
      = actualFaceMomentRT2 edge i q := by
  fin_cases edge
  · simpa [actualFaceMomentRT2, edgeParam] using
      physicalFaceMoment_edge0 J v hpos q (legendre2 i)
  · simpa [actualFaceMomentRT2, edgeParam] using
      physicalFaceMoment_edge1 J v hpos q (legendre2 i)
  · simpa [actualFaceMomentRT2, edgeParam] using
      physicalFaceMoment_edge2 J v hpos q (legendre2 i)

lemma physicalFaceMoment_zero
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (edge : Fin 3) (w : ℝ → ℝ) :
    physicalFaceMoment J v hdet (0 : VecPoly) edge w = 0 := by
  unfold physicalFaceMoment
  have hzero : realVec (0 : VecPoly) = fun _ : Fin 2 => (0 : R2PolyR) := by
    funext l
    simp [realVec]
  rw [hzero]
  simp [piolaFlux_zero]

theorem physical_local_flux_balance_physicalFaceRT1
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hpos : 0 < J.det)
    (c : Fin 8 → ℚ) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => y j)
        (divVec (piolaFlux J v (ne_of_gt hpos)
          (realVec (basisLin c))))) =
      ∑ edge : Fin 3,
        physicalFaceMoment J v (ne_of_gt hpos) (basisLin c) edge
          (legendre2 (fin2ToFin3 0)) := by
  rw [physical_local_flux_balanceRT1 J v hpos c]
  apply Finset.sum_congr rfl
  intro edge hedge
  exact (physicalFaceMomentRT1_eq_actual J v hpos (basisLin c) edge 0).symm

theorem physical_local_flux_balance_physicalFaceRT2
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hpos : 0 < J.det)
    (c : Fin 15 → ℚ) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => y j)
        (divVec (piolaFlux J v (ne_of_gt hpos)
          (realVec (basisLinRT2 c))))) =
      ∑ edge : Fin 3,
        physicalFaceMoment J v (ne_of_gt hpos) (basisLinRT2 c) edge
          (legendre2 0) := by
  rw [physical_local_flux_balanceRT2 J v hpos c]
  apply Finset.sum_congr rfl
  intro edge hedge
  exact (physicalFaceMomentRT2_eq_actual J v hpos (basisLinRT2 c) edge 0).symm

theorem finite_patch_physical_measure_balance_physicalFaceRT1
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det) (coeff : Cell → Fin 8 → ℚ)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      actualFaceMoment (mate x).2 0 (basisLin (coeff (mate x).1))
        = - actualFaceMoment x.2 0 (basisLin (coeff x.1))) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLin (coeff c)))))) =
      ∑ x ∈ boundary,
        physicalFaceMoment (J x.1) (v x.1) (ne_of_gt (hpos x.1))
          (basisLin (coeff x.1)) x.2 (legendre2 (fin2ToFin3 0)) := by
  have h := finite_patch_physical_measure_balanceRT1 J v hpos coeff
    boundary mate hboundary hmate hanti
  rw [h]
  apply Finset.sum_congr rfl
  intro x hx
  exact (physicalFaceMomentRT1_eq_actual (J x.1) (v x.1) (hpos x.1)
    (basisLin (coeff x.1)) x.2 0).symm

theorem finite_patch_physical_measure_balance_physicalFaceRT2
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det) (coeff : Cell → Fin 15 → ℚ)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      actualFaceMomentRT2 (mate x).2 0 (basisLinRT2 (coeff (mate x).1))
        = - actualFaceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1))) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLinRT2 (coeff c)))))) =
      ∑ x ∈ boundary,
        physicalFaceMoment (J x.1) (v x.1) (ne_of_gt (hpos x.1))
          (basisLinRT2 (coeff x.1)) x.2 (legendre2 0) := by
  have h := finite_patch_physical_measure_balanceRT2 J v hpos coeff
    boundary mate hboundary hmate hanti
  rw [h]
  apply Finset.sum_congr rfl
  intro x hx
  exact (physicalFaceMomentRT2_eq_actual (J x.1) (v x.1) (hpos x.1)
    (basisLinRT2 (coeff x.1)) x.2 0).symm

theorem two_cell_physical_flux_balance_physicalFaceRT1
    (J : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det) (c0 c1 : Fin 8 → ℚ)
    (hshare : actualFaceMoment 1 0 (basisLin c0)
      + actualFaceMoment 1 0 (basisLin c1) = 0) :
    (∑ c : Fin 2,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLin (if c = 0 then c0 else c1)))))) =
      ∑ x ∈ (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1),
        physicalFaceMoment (J x.1) (v x.1) (ne_of_gt (hpos x.1))
          (basisLin (if x.1 = 0 then c0 else c1)) x.2 (legendre2 (fin2ToFin3 0)) := by
  have h := two_cell_physical_flux_balanceRT1 J v hpos c0 c1 hshare
  rw [h]
  apply Finset.sum_congr rfl
  intro x hx
  exact (physicalFaceMomentRT1_eq_actual (J x.1) (v x.1) (hpos x.1)
    (basisLin (if x.1 = 0 then c0 else c1)) x.2 0).symm

theorem two_cell_physical_flux_balance_physicalFaceRT2
    (J : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det) (c0 c1 : Fin 15 → ℚ)
    (hshare : actualFaceMomentRT2 1 0 (basisLinRT2 c0)
      + actualFaceMomentRT2 1 0 (basisLinRT2 c1) = 0) :
    (∑ c : Fin 2,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLinRT2 (if c = 0 then c0 else c1)))))) =
      ∑ x ∈ (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1),
        physicalFaceMoment (J x.1) (v x.1) (ne_of_gt (hpos x.1))
          (basisLinRT2 (if x.1 = 0 then c0 else c1)) x.2 (legendre2 0) := by
  have h := two_cell_physical_flux_balanceRT2 J v hpos c0 c1 hshare
  rw [h]
  apply Finset.sum_congr rfl
  intro x hx
  exact (physicalFaceMomentRT2_eq_actual (J x.1) (v x.1) (hpos x.1)
    (basisLinRT2 (if x.1 = 0 then c0 else c1)) x.2 0).symm

theorem closed_patch_physical_measure_balance_physicalFaceRT1
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det) (coeff : Cell → Fin 8 → ℚ)
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hmate : ∀ x, mate (mate x) = x)
    (hfixed : ∀ x, mate x ≠ x)
    (hanti : ∀ x,
      actualFaceMoment (mate x).2 0 (basisLin (coeff (mate x).1))
        = - actualFaceMoment x.2 0 (basisLin (coeff x.1))) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLin (coeff c)))))) = 0 := by
  have h := finite_patch_physical_measure_balance_physicalFaceRT1
    J v hpos coeff (∅ : Finset (Cell × Fin 3)) mate
    (by
      intro x
      simp [hfixed x])
    hmate
    (by
      intro x hx
      exact hanti x)
  simp at h
  exact h

theorem closed_patch_physical_measure_balance_physicalFaceRT2
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det) (coeff : Cell → Fin 15 → ℚ)
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hmate : ∀ x, mate (mate x) = x)
    (hfixed : ∀ x, mate x ≠ x)
    (hanti : ∀ x,
      actualFaceMomentRT2 (mate x).2 0 (basisLinRT2 (coeff (mate x).1))
        = - actualFaceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1))) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLinRT2 (coeff c)))))) = 0 := by
  have h := finite_patch_physical_measure_balance_physicalFaceRT2
    J v hpos coeff (∅ : Finset (Cell × Fin 3)) mate
    (by
      intro x
      simp [hfixed x])
    hmate
    (by
      intro x hx
      exact hanti x)
  simp at h
  exact h

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.physicalFaceMomentRT1_eq_actual
#print axioms HOFVM.PFRTTri.physicalFaceMomentRT2_eq_actual
#print axioms HOFVM.PFRTTri.physicalFaceMoment_zero
#print axioms HOFVM.PFRTTri.physical_local_flux_balance_physicalFaceRT1
#print axioms HOFVM.PFRTTri.physical_local_flux_balance_physicalFaceRT2
#print axioms HOFVM.PFRTTri.finite_patch_physical_measure_balance_physicalFaceRT1
#print axioms HOFVM.PFRTTri.finite_patch_physical_measure_balance_physicalFaceRT2
#print axioms HOFVM.PFRTTri.two_cell_physical_flux_balance_physicalFaceRT1
#print axioms HOFVM.PFRTTri.two_cell_physical_flux_balance_physicalFaceRT2
#print axioms HOFVM.PFRTTri.closed_patch_physical_measure_balance_physicalFaceRT1
#print axioms HOFVM.PFRTTri.closed_patch_physical_measure_balance_physicalFaceRT2
