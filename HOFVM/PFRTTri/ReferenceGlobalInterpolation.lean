/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePhysicalInterpolationRT1
import HOFVM.PFRTTri.ReferencePhysicalInterpolationRT2
import HOFVM.PFRTTri.ReferenceInterpolationRT1
import HOFVM.PFRTTri.ReferenceInterpolationRT2
import HOFVM.PFRTTri.ReferencePiolaWeakDivergence
import HOFVM.PFRTTri.FinitePatchConservation
import HOFVM.PFRTTri.ReferenceDivergenceConsistency

/-!
# Global piecewise physical `RT_1` / `RT_2` interpolation over a finite cell family

Let `Cell` be a finite type and let each cell `c` carry an invertible affine map
`y = J c x + v c` with `(J c).det ≠ 0`.  This file defines the **piecewise**
(cellwise) physical `RT_1` and `RT_2` flux interpolants of a family of physical
real polynomial vector fields `Cell → VecPolyR`, by applying the existing
physical affine-cell interpolants on each cell.

The main results are:

* definitions `piecewisePhysicalRT1Interpolant`,
  `physicalRT2InterpolantVec`, `piecewisePhysicalRT2Interpolant`, and
  `piecewisePhysicalRT2FluxInterpolant`;
* cellwise moment reproduction: the physical face moments, the reference
  pullback moments, and the reference interior moments of the physical
  interpolant equal those of the input on every cell;
* cellwise local Piola divergence identities, in both pullback and pointwise
  evaluation form;
* cellwise weak-divergence transport (`physicalRT1Interpolant_weak_divergence`,
  `physicalRT2InterpolantVec_weak_divergence`) and the cellwise local
  divergence / boundary-face flux balance;
* a global summed weak-divergence identity and a global summed
  divergence / all-face-flux balance over a finite cell family;
* a **conditional** boundary-only balance.  It requires an explicit hypothesis
  `hanti` stating that the physical flux moments on paired internal face slots
  are opposite; this is the discrete gluing/cancellation hypothesis.

## Scope warning

The piecewise interpolant is only a family of cellwise fields.  This file does
**not** prove trace continuity on shared internal faces, does **not** construct
face-moment data compatible across cells, and consequently does **not** claim
that the piecewise field is a globally `H(div)`-conforming interpolant.  The
boundary reduction below is conditional on `hanti`, which remains the gluing
obligation.

The global integral identities assume orientation-preserving cells
(`0 < (J c).det`).  This matches the existing physical weak-divergence
transport theorems.  For `det J < 0` the cofactor-weighted physical face
moments carry the reference orientation, so the incoming integral statements
would acquire a sign change.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open Matrix
open MeasureTheory
open scoped BigOperators

/-! ## Piecewise definitions -/

/-- Piecewise physical `RT_1` interpolant: apply the physical affine-cell
`RT_1` interpolant on each cell of a finite affine cell family. -/
noncomputable def piecewisePhysicalRT1Interpolant {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0) (q : Cell → VecPolyR) : Cell → VecPolyR :=
  fun c => physicalRT1Interpolant (J c) (v c) (hdet c) (q c)

/-- Single-cell physical `RT_2` interpolant expressed on the tuple
representation `VecPolyR`. -/
noncomputable def physicalRT2InterpolantVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) : VecPolyR :=
  componentsToVecPoly
    (physicalRT2FluxInterpolant J v hdet (vecPolyToComponents q))

@[simp] lemma vecPolyToComponents_physicalRT2InterpolantVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) :
    vecPolyToComponents (physicalRT2InterpolantVec J v hdet q) =
      physicalRT2FluxInterpolant J v hdet (vecPolyToComponents q) := by
  simp [physicalRT2InterpolantVec]

/-- Piecewise physical `RT_2` interpolant in the tuple representation
`VecPolyR`. -/
noncomputable def piecewisePhysicalRT2Interpolant {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0) (q : Cell → VecPolyR) : Cell → VecPolyR :=
  fun c => physicalRT2InterpolantVec (J c) (v c) (hdet c) (q c)

/-- Piecewise physical `RT_2` flux interpolant in the component
representation `Fin 2 → R2PolyR`. -/
noncomputable def piecewisePhysicalRT2FluxInterpolant {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → Fin 2 → R2PolyR) : Cell → Fin 2 → R2PolyR :=
  fun c => physicalRT2FluxInterpolant (J c) (v c) (hdet c) (q c)

@[simp] lemma vecPolyToComponents_piecewisePhysicalRT2Interpolant_apply
    {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) :
    vecPolyToComponents (piecewisePhysicalRT2Interpolant J v hdet q c) =
      physicalRT2FluxInterpolant (J c) (v c) (hdet c)
        (vecPolyToComponents (q c)) := by
  simp [piecewisePhysicalRT2Interpolant]

@[simp] lemma vecPolyToComponents_piecewisePhysicalRT2Interpolant
    {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) :
    vecPolyToComponents (piecewisePhysicalRT2Interpolant J v hdet q c) =
      piecewisePhysicalRT2FluxInterpolant J v hdet
        (fun d => vecPolyToComponents (q d)) c := by
  simp [piecewisePhysicalRT2Interpolant, piecewisePhysicalRT2FluxInterpolant]

/-! ## Divergence bridges -/

lemma vecComp_eq_vecPolyToComponents (q : VecPolyR) :
    vecComp q = vecPolyToComponents q := by
  funext l
  fin_cases l <;> rfl

lemma divVec_vecComp_eq_referenceDivergenceRT1R (q : VecPolyR) :
    divVec (vecComp q) = referenceDivergenceRT1R q := by
  simp [divVec, vecComp, referenceDivergenceRT1R, Fin.sum_univ_two]

lemma divVec_vecPolyToComponents_eq_referenceDivergenceRT2R (q : VecPolyR) :
    divVec (vecPolyToComponents q) = referenceDivergenceRT2R q := by
  simp [divVec, vecPolyToComponents, referenceDivergenceRT2R, Fin.sum_univ_two]

/-! ## Cellwise moment reproduction -/

theorem piecewisePhysicalRT1Interpolant_face {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) (edge : Fin 3) (i : Fin 2) :
    physicalFluxFaceMoment (J c) (v c)
        (piecewisePhysicalRT1Interpolant J v hdet q c) edge
        (legendre2 (fin2ToFin3 i)) =
      physicalFluxFaceMoment (J c) (v c) (q c) edge
        (legendre2 (fin2ToFin3 i)) :=
  physicalRT1Interpolant_face (J c) (v c) (hdet c) (q c) edge i

theorem piecewisePhysicalRT1Interpolant_reference_moments {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) :
    (fun i : Fin 8 =>
        referenceMomentRowRT1R i
          (referenceRT1InterpolantR
            (piolaPullback (J c) (v c) (hdet c) (q c)))) =
      (fun i : Fin 8 =>
        referenceMomentRowRT1R i
          (piolaPullback (J c) (v c) (hdet c) (q c))) :=
  physicalRT1Interpolant_reference_moments (J c) (v c) (hdet c) (q c)

theorem piecewisePhysicalRT1Interpolant_reference_face {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) (edge : Fin 3) (i : Fin 2) :
    actualFaceMomentRT1R edge i
        (referenceRT1InterpolantR
          (piolaPullback (J c) (v c) (hdet c) (q c))) =
      actualFaceMomentRT1R edge i
        (piolaPullback (J c) (v c) (hdet c) (q c)) :=
  physicalRT1Interpolant_reference_face (J c) (v c) (hdet c) (q c) edge i

theorem piecewisePhysicalRT1Interpolant_reference_interior {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) (comp : Fin 2) :
    interiorMomentRT1R comp
        (referenceRT1InterpolantR
          (piolaPullback (J c) (v c) (hdet c) (q c))) =
      interiorMomentRT1R comp (piolaPullback (J c) (v c) (hdet c) (q c)) :=
  physicalRT1Interpolant_reference_interior (J c) (v c) (hdet c) (q c) comp

theorem piecewisePhysicalRT2Interpolant_pullback_moment {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) (i : Fin 15) :
    referenceMomentRowRT2R i
        (piolaReferencePullback (J c) (v c)
          (vecPolyToComponents (piecewisePhysicalRT2Interpolant J v hdet q c))) =
      referenceMomentRowRT2R i
        (piolaReferencePullback (J c) (v c) (vecPolyToComponents (q c))) := by
  rw [vecPolyToComponents_piecewisePhysicalRT2Interpolant_apply]
  exact physicalRT2FluxInterpolant_pullback_moment (J c) (v c) (hdet c)
    (vecPolyToComponents (q c)) i

theorem piecewisePhysicalRT2Interpolant_pullback_face {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) (edge : Fin 3) (i : Fin 3) :
    faceMomentRT2R edge i
        (piolaReferencePullback (J c) (v c)
          (vecPolyToComponents (piecewisePhysicalRT2Interpolant J v hdet q c))) =
      faceMomentRT2R edge i
        (piolaReferencePullback (J c) (v c) (vecPolyToComponents (q c))) := by
  rw [vecPolyToComponents_piecewisePhysicalRT2Interpolant_apply]
  exact physicalRT2FluxInterpolant_pullback_face (J c) (v c) (hdet c)
    (vecPolyToComponents (q c)) edge i

theorem piecewisePhysicalRT2Interpolant_pullback_interior {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) (comp : Fin 2) (i : Fin 3) :
    interiorMomentRT2R comp i
        (piolaReferencePullback (J c) (v c)
          (vecPolyToComponents (piecewisePhysicalRT2Interpolant J v hdet q c))) =
      interiorMomentRT2R comp i
        (piolaReferencePullback (J c) (v c) (vecPolyToComponents (q c))) := by
  rw [vecPolyToComponents_piecewisePhysicalRT2Interpolant_apply]
  exact physicalRT2FluxInterpolant_pullback_interior (J c) (v c) (hdet c)
    (vecPolyToComponents (q c)) comp i

theorem piecewisePhysicalRT2Interpolant_momentData {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) :
    physicalRT2MomentData (J c) (v c)
        (vecPolyToComponents (piecewisePhysicalRT2Interpolant J v hdet q c)) =
      physicalRT2MomentData (J c) (v c) (vecPolyToComponents (q c)) := by
  rw [vecPolyToComponents_piecewisePhysicalRT2Interpolant_apply]
  exact physicalRT2MomentData_physicalRT2FluxInterpolant (J c) (v c) (hdet c)
    (vecPolyToComponents (q c))

/-! ## Cellwise local Piola divergence identities -/

theorem piecewisePhysicalRT1Interpolant_eq_piolaVec
    {Cell : Type*} {J : Cell → Matrix (Fin 2) (Fin 2) ℝ}
    {v : Cell → Fin 2 → ℝ} {hdet : ∀ c, (J c).det ≠ 0}
    {q : Cell → VecPolyR} (c : Cell) :
    piecewisePhysicalRT1Interpolant J v hdet q c =
      piolaVec (J c) (v c) (hdet c)
        (referenceRT1InterpolantR
          (piolaPullback (J c) (v c) (hdet c) (q c))) := rfl

theorem piecewisePhysicalRT1Interpolant_div {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) :
    affinePullback (J c) (v c)
        (divVec (vecComp (piecewisePhysicalRT1Interpolant J v hdet q c))) =
      MvPolynomial.C ((J c).det)⁻¹ *
        divVec (vecComp (referenceRT1InterpolantR
          (piolaPullback (J c) (v c) (hdet c) (q c)))) := by
  rw [piecewisePhysicalRT1Interpolant_eq_piolaVec c]
  exact affinePullback_divVec_piolaVec (J c) (v c) (hdet c)
    (referenceRT1InterpolantR
      (piolaPullback (J c) (v c) (hdet c) (q c)))

theorem eval_divVec_piecewisePhysicalRT1Interpolant {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (affineMapFin (J c) (v c) x)
        (divVec (vecComp (piecewisePhysicalRT1Interpolant J v hdet q c))) =
      ((J c).det)⁻¹ *
        MvPolynomial.eval (fun j : Fin 2 => x j)
          (divVec (vecComp (referenceRT1InterpolantR
            (piolaPullback (J c) (v c) (hdet c) (q c))))) := by
  rw [eval_affineMapFin_eq_eval_affinePullback (J c) (v c) x]
  rw [piecewisePhysicalRT1Interpolant_div J v hdet q c]
  simp [MvPolynomial.eval_C, MvPolynomial.eval_mul]

lemma physicalRT2InterpolantVec_eq_piolaVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) :
    physicalRT2InterpolantVec J v hdet q =
      piolaVec J v hdet
        (referenceRT2InterpolantR
          (piolaReferencePullback J v (vecPolyToComponents q))) := by
  simp [physicalRT2InterpolantVec, physicalRT2FluxInterpolant, piolaFluxVec,
    componentsToVecPoly, piolaVec, vecComp_eq_vecPolyToComponents]

lemma physicalRT2InterpolantVec_affinePullback_div
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) :
    affinePullback J v
        (divVec (vecPolyToComponents (physicalRT2InterpolantVec J v hdet q))) =
      MvPolynomial.C (J.det)⁻¹ *
        divVec (vecPolyToComponents (referenceRT2InterpolantR
          (piolaReferencePullback J v (vecPolyToComponents q)))) := by
  rw [vecPolyToComponents_physicalRT2InterpolantVec]
  exact affinePullback_divVec_physicalRT2FluxInterpolant J v hdet
    (vecPolyToComponents q)

theorem piecewisePhysicalRT2Interpolant_div {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) :
    affinePullback (J c) (v c)
        (divVec (vecPolyToComponents
          (piecewisePhysicalRT2Interpolant J v hdet q c))) =
      MvPolynomial.C ((J c).det)⁻¹ *
        divVec (vecPolyToComponents (referenceRT2InterpolantR
          (piolaReferencePullback (J c) (v c)
            (vecPolyToComponents (q c))))) := by
  simp only [piecewisePhysicalRT2Interpolant]
  exact physicalRT2InterpolantVec_affinePullback_div (J c) (v c) (hdet c) (q c)

theorem eval_divVec_piecewisePhysicalRT2Interpolant {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c, (J c).det ≠ 0)
    (q : Cell → VecPolyR) (c : Cell) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (affineMapFin (J c) (v c) x)
        (divVec (vecPolyToComponents
          (piecewisePhysicalRT2Interpolant J v hdet q c))) =
      ((J c).det)⁻¹ *
        MvPolynomial.eval (fun j : Fin 2 => x j)
          (divVec (vecPolyToComponents (referenceRT2InterpolantR
            (piolaReferencePullback (J c) (v c)
              (vecPolyToComponents (q c)))))) := by
  rw [eval_affineMapFin_eq_eval_affinePullback (J c) (v c) x]
  rw [piecewisePhysicalRT2Interpolant_div J v hdet q c]
  simp [MvPolynomial.eval_C, MvPolynomial.eval_mul]

/-! ## Constant face-flux helpers -/

lemma physicalFluxFaceMoment_one_eq_faceMomentRT1R
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qref : VecPolyR) (edge : Fin 3) :
    physicalFluxFaceMoment J v (piolaVec J v hdet qref) edge (fun _ => 1) =
      faceMomentRT1R edge 0 qref := by
  have hw : (fun _ : ℝ => (1 : ℝ)) =
      legendre2 (fin2ToFin3 (0 : Fin 2)) := by
    funext t
    simp [legendre2, fin2ToFin3]
  rw [hw]
  change physicalFaceMomentR J v hdet qref edge
    (legendre2 (fin2ToFin3 (0 : Fin 2))) = _
  rw [physicalFaceMomentRT1R_eq_actual J v hdet qref edge 0]
  exact (faceMomentRT1R_eq_actualFaceMomentRT1R edge 0 qref).symm

lemma physicalFluxFaceMoment_one_eq_faceMomentRT2R
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qref : VecPolyR) (edge : Fin 3) :
    physicalFluxFaceMoment J v (piolaVec J v hdet qref) edge (fun _ => 1) =
      faceMomentRT2R edge 0 qref := by
  have hw : (fun _ : ℝ => (1 : ℝ)) =
      legendre2 (fin2ToFin3 (0 : Fin 2)) := by
    funext t
    simp [legendre2, fin2ToFin3]
  rw [hw]
  change physicalFaceMomentR J v hdet qref edge
    (legendre2 (fin2ToFin3 (0 : Fin 2))) = _
  rw [physicalFaceMomentRT1R_eq_actual J v hdet qref edge 0]
  have h12 : actualFaceMomentRT1R edge 0 qref =
      actualFaceMomentRT2R edge 0 qref := by
    fin_cases edge <;>
      simp [actualFaceMomentRT1R, actualFaceMomentRT2R, fin2ToFin3, legendre2]
  rw [h12]
  exact (faceMomentRT2R_eq_actualFaceMomentRT2R edge 0 qref).symm

/-! ## Cellwise weak-divergence transport and local flux balance -/

theorem physicalRT1Interpolant_weak_divergence
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det) (qphys : VecPolyR) (pref : R2PolyR) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
            (divVec (vecComp
              (physicalRT1Interpolant J v (ne_of_gt hpos) qphys))) *
          MvPolynomial.eval (fun j : Fin 2 => y j)
            (piolaPressure J v (ne_of_gt hpos) pref) ∂volume)
      = ∫ x in referenceTriangleSetFin,
          MvPolynomial.eval (fun j : Fin 2 => x j)
              (divVec (vecComp (referenceRT1InterpolantR
                (piolaPullback J v (ne_of_gt hpos) qphys)))) *
            MvPolynomial.eval (fun j : Fin 2 => x j) pref ∂volume := by
  let qref : VecPolyR :=
    referenceRT1InterpolantR (piolaPullback J v (ne_of_gt hpos) qphys)
  have h := piola_weak_divergence_transport_eq J v hpos (vecComp qref) pref
  have hL : vecComp (physicalRT1Interpolant J v (ne_of_gt hpos) qphys) =
      piolaFlux J v (ne_of_gt hpos) (vecComp qref) := by
    unfold physicalRT1Interpolant
    exact vecComp_piolaVec J v (ne_of_gt hpos) qref
  rw [hL]
  exact h

theorem physicalRT1Interpolant_local_flux_balance
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det) (qphys : VecPolyR) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecComp
            (physicalRT1Interpolant J v (ne_of_gt hpos) qphys)))) =
      ∑ edge : Fin 3,
        physicalFluxFaceMoment J v
          (physicalRT1Interpolant J v (ne_of_gt hpos) qphys)
          edge (fun _ => 1) := by
  let hdet : J.det ≠ 0 := ne_of_gt hpos
  let qref : VecPolyR :=
    referenceRT1InterpolantR (piolaPullback J v hdet qphys)
  have hweak := physicalRT1Interpolant_weak_divergence J v hpos qphys (1 : R2PolyR)
  have hweak' : (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecComp (physicalRT1Interpolant J v hdet qphys)))) =
      ∫ x in referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => x j)
          (divVec (vecComp qref)) := by
    rw [piolaPressure_one J v hdet] at hweak
    simpa [hdet, qref] using hweak
  calc
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecComp
            (physicalRT1Interpolant J v (ne_of_gt hpos) qphys))))
        = ∫ x in referenceTriangleSetFin,
            MvPolynomial.eval (fun j : Fin 2 => x j)
              (divVec (vecComp qref)) := by
          simpa [hdet] using hweak'
    _ = referenceDivergenceIntegralRT1R qref := by
          rw [divVec_vecComp_eq_referenceDivergenceRT1R]
          exact eval_integral_referenceTriangleSetFin
            (referenceDivergenceRT1R qref)
    _ = faceMomentRT1R 0 0 (piolaPullback J v hdet qphys) +
          faceMomentRT1R 1 0 (piolaPullback J v hdet qphys) +
          faceMomentRT1R 2 0 (piolaPullback J v hdet qphys) := by
          unfold qref
          exact referenceDivergenceIntegral_referenceRT1InterpolantR
            (piolaPullback J v hdet qphys)
    _ = ∑ edge : Fin 3,
          faceMomentRT1R edge 0 (piolaPullback J v hdet qphys) := by
          simp [Fin.sum_univ_three]
    _ = ∑ edge : Fin 3,
          physicalFluxFaceMoment J v
            (physicalRT1Interpolant J v hdet qphys) edge (fun _ => 1) := by
          apply Finset.sum_congr rfl
          intro edge _
          rw [show physicalRT1Interpolant J v hdet qphys =
            piolaVec J v hdet qref from rfl]
          rw [physicalFluxFaceMoment_one_eq_faceMomentRT1R J v hdet qref edge]
          exact (referenceRT1InterpolantR_face
            (piolaPullback J v hdet qphys) edge 0).symm

theorem physicalRT2InterpolantVec_weak_divergence
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det) (qphys : VecPolyR) (pref : R2PolyR) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
            (divVec (vecPolyToComponents
              (physicalRT2InterpolantVec J v (ne_of_gt hpos) qphys))) *
          MvPolynomial.eval (fun j : Fin 2 => y j)
            (piolaPressure J v (ne_of_gt hpos) pref) ∂volume)
      = ∫ x in referenceTriangleSetFin,
          MvPolynomial.eval (fun j : Fin 2 => x j)
              (divVec (vecPolyToComponents (referenceRT2InterpolantR
                (piolaReferencePullback J v (vecPolyToComponents qphys))))) *
            MvPolynomial.eval (fun j : Fin 2 => x j) pref ∂volume := by
  let hdet : J.det ≠ 0 := ne_of_gt hpos
  let qref : VecPolyR := referenceRT2InterpolantR
    (piolaReferencePullback J v (vecPolyToComponents qphys))
  have h := piola_weak_divergence_transport_eq J v hpos
    (vecPolyToComponents qref) pref
  have hL : vecPolyToComponents
        (physicalRT2InterpolantVec J v hdet qphys) =
      piolaFlux J v hdet (vecPolyToComponents qref) := by
    rw [vecPolyToComponents_physicalRT2InterpolantVec]
    rfl
  rw [show physicalRT2InterpolantVec J v (ne_of_gt hpos) qphys =
    physicalRT2InterpolantVec J v hdet qphys from rfl]
  rw [hL]
  exact h

theorem physicalRT2InterpolantVec_local_flux_balance
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det) (qphys : VecPolyR) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecPolyToComponents
            (physicalRT2InterpolantVec J v (ne_of_gt hpos) qphys)))) =
      ∑ edge : Fin 3,
        physicalFluxFaceMoment J v
          (physicalRT2InterpolantVec J v (ne_of_gt hpos) qphys)
          edge (fun _ => 1) := by
  let hdet : J.det ≠ 0 := ne_of_gt hpos
  let qref : VecPolyR := referenceRT2InterpolantR
    (piolaReferencePullback J v (vecPolyToComponents qphys))
  have hweak := physicalRT2InterpolantVec_weak_divergence J v hpos qphys
    (1 : R2PolyR)
  have hweak' : (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecPolyToComponents
            (physicalRT2InterpolantVec J v hdet qphys)))) =
      ∫ x in referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => x j)
          (divVec (vecPolyToComponents qref)) := by
    rw [piolaPressure_one J v hdet] at hweak
    simpa [hdet, qref] using hweak
  calc
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecPolyToComponents
            (physicalRT2InterpolantVec J v (ne_of_gt hpos) qphys))))
        = ∫ x in referenceTriangleSetFin,
            MvPolynomial.eval (fun j : Fin 2 => x j)
              (divVec (vecPolyToComponents qref)) := by
          simpa [hdet] using hweak'
    _ = referenceDivergenceIntegralRT2R qref := by
          rw [divVec_vecPolyToComponents_eq_referenceDivergenceRT2R]
          exact eval_integral_referenceTriangleSetFin
            (referenceDivergenceRT2R qref)
    _ = faceMomentRT2R 0 0
          (piolaReferencePullback J v (vecPolyToComponents qphys)) +
          faceMomentRT2R 1 0
            (piolaReferencePullback J v (vecPolyToComponents qphys)) +
          faceMomentRT2R 2 0
            (piolaReferencePullback J v (vecPolyToComponents qphys)) := by
          unfold qref
          exact referenceDivergenceIntegral_referenceRT2InterpolantR
            (piolaReferencePullback J v (vecPolyToComponents qphys))
    _ = ∑ edge : Fin 3,
          faceMomentRT2R edge 0
            (piolaReferencePullback J v (vecPolyToComponents qphys)) := by
          simp [Fin.sum_univ_three]
    _ = ∑ edge : Fin 3,
          physicalFluxFaceMoment J v
            (physicalRT2InterpolantVec J v hdet qphys)
            edge (fun _ => 1) := by
          apply Finset.sum_congr rfl
          intro edge _
          rw [physicalRT2InterpolantVec_eq_piolaVec J v hdet qphys]
          rw [physicalFluxFaceMoment_one_eq_faceMomentRT2R J v hdet qref edge]
          exact (referenceRT2InterpolantR_face
            (piolaReferencePullback J v (vecPolyToComponents qphys))
            edge 0).symm

theorem piecewisePhysicalRT1Interpolant_local_flux_balance {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det)
    (q : Cell → VecPolyR) (c : Cell) :
    (∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecComp (piecewisePhysicalRT1Interpolant J v
            (fun c => ne_of_gt (hpos c)) q c)))) =
      ∑ edge : Fin 3,
        physicalFluxFaceMoment (J c) (v c)
          (piecewisePhysicalRT1Interpolant J v
            (fun c => ne_of_gt (hpos c)) q c) edge (fun _ => 1) :=
  physicalRT1Interpolant_local_flux_balance (J c) (v c) (hpos c) (q c)

theorem piecewisePhysicalRT2Interpolant_local_flux_balance {Cell : Type*}
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det)
    (q : Cell → VecPolyR) (c : Cell) :
    (∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecPolyToComponents
            (piecewisePhysicalRT2Interpolant J v
              (fun c => ne_of_gt (hpos c)) q c)))) =
      ∑ edge : Fin 3,
        physicalFluxFaceMoment (J c) (v c)
          (piecewisePhysicalRT2Interpolant J v
            (fun c => ne_of_gt (hpos c)) q c) edge (fun _ => 1) :=
  physicalRT2InterpolantVec_local_flux_balance (J c) (v c) (hpos c) (q c)

/-! ## Global summed weak divergence and flux balance -/

theorem finite_patch_physicalRT1Interpolant_weak_divergence
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det)
    (q : Cell → VecPolyR) (pref : Cell → R2PolyR) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
            (divVec (vecComp (piecewisePhysicalRT1Interpolant J v
              (fun c => ne_of_gt (hpos c)) q c))) *
          MvPolynomial.eval (fun j : Fin 2 => y j)
            (piolaPressure (J c) (v c) (ne_of_gt (hpos c)) (pref c))
          ∂volume)
      = ∑ c : Cell,
          ∫ x in referenceTriangleSetFin,
            MvPolynomial.eval (fun j : Fin 2 => x j)
                (divVec (vecComp (referenceRT1InterpolantR
                  (piolaPullback (J c) (v c) (ne_of_gt (hpos c))
                    (q c))))) *
              MvPolynomial.eval (fun j : Fin 2 => x j) (pref c) ∂volume := by
  apply Finset.sum_congr rfl
  intro c _
  exact physicalRT1Interpolant_weak_divergence (J c) (v c) (hpos c)
    (q c) (pref c)

theorem finite_patch_physicalRT2Interpolant_weak_divergence
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det)
    (q : Cell → VecPolyR) (pref : Cell → R2PolyR) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
            (divVec (vecPolyToComponents (piecewisePhysicalRT2Interpolant
              J v (fun c => ne_of_gt (hpos c)) q c))) *
          MvPolynomial.eval (fun j : Fin 2 => y j)
            (piolaPressure (J c) (v c) (ne_of_gt (hpos c)) (pref c))
          ∂volume)
      = ∑ c : Cell,
          ∫ x in referenceTriangleSetFin,
            MvPolynomial.eval (fun j : Fin 2 => x j)
                (divVec (vecPolyToComponents (referenceRT2InterpolantR
                  (piolaReferencePullback (J c) (v c)
                    (vecPolyToComponents (q c)))))) *
              MvPolynomial.eval (fun j : Fin 2 => x j) (pref c) ∂volume := by
  apply Finset.sum_congr rfl
  intro c _
  exact physicalRT2InterpolantVec_weak_divergence (J c) (v c) (hpos c)
    (q c) (pref c)

theorem finite_patch_physicalRT1Interpolant_flux_balance
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det)
    (q : Cell → VecPolyR) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecComp (piecewisePhysicalRT1Interpolant J v
            (fun c => ne_of_gt (hpos c)) q c)))) =
      ∑ c : Cell, ∑ edge : Fin 3,
        physicalFluxFaceMoment (J c) (v c)
          (piecewisePhysicalRT1Interpolant J v
            (fun c => ne_of_gt (hpos c)) q c) edge (fun _ => 1) := by
  apply Finset.sum_congr rfl
  intro c _
  exact physicalRT1Interpolant_local_flux_balance (J c) (v c) (hpos c) (q c)

theorem finite_patch_physicalRT2Interpolant_flux_balance
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det)
    (q : Cell → VecPolyR) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecPolyToComponents (piecewisePhysicalRT2Interpolant
            J v (fun c => ne_of_gt (hpos c)) q c)))) =
      ∑ c : Cell, ∑ edge : Fin 3,
        physicalFluxFaceMoment (J c) (v c)
          (piecewisePhysicalRT2Interpolant J v
            (fun c => ne_of_gt (hpos c)) q c) edge (fun _ => 1) := by
  apply Finset.sum_congr rfl
  intro c _
  exact physicalRT2InterpolantVec_local_flux_balance (J c) (v c) (hpos c) (q c)

/-! ## Conditional boundary-only balance: internal-face gluing obligation -/

theorem finite_patch_physicalRT1Interpolant_boundary_balance
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det)
    (q : Cell → VecPolyR)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      physicalFluxFaceMoment (J (mate x).1) (v (mate x).1)
        (piecewisePhysicalRT1Interpolant J v (fun c => ne_of_gt (hpos c))
          q (mate x).1) (mate x).2 (fun _ => 1)
        = - physicalFluxFaceMoment (J x.1) (v x.1)
            (piecewisePhysicalRT1Interpolant J v (fun c => ne_of_gt (hpos c))
              q x.1) x.2 (fun _ => 1)) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecComp (piecewisePhysicalRT1Interpolant J v
            (fun c => ne_of_gt (hpos c)) q c)))) =
      ∑ x ∈ boundary,
        physicalFluxFaceMoment (J x.1) (v x.1)
          (piecewisePhysicalRT1Interpolant J v (fun c => ne_of_gt (hpos c))
            q x.1) x.2 (fun _ => 1) := by
  refine finite_patch_flux_balance_real
    (fun c f => physicalFluxFaceMoment (J c) (v c)
      (piecewisePhysicalRT1Interpolant J v (fun c => ne_of_gt (hpos c)) q c)
      f (fun _ => 1))
    (fun c => ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => y j)
        (divVec (vecComp (piecewisePhysicalRT1Interpolant J v
          (fun c => ne_of_gt (hpos c)) q c))))
    ?_ boundary mate hboundary hmate hanti
  intro c
  exact (physicalRT1Interpolant_local_flux_balance (J c) (v c) (hpos c)
    (q c)).symm

theorem finite_patch_physicalRT2Interpolant_boundary_balance
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det)
    (q : Cell → VecPolyR)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      physicalFluxFaceMoment (J (mate x).1) (v (mate x).1)
        (piecewisePhysicalRT2Interpolant J v (fun c => ne_of_gt (hpos c))
          q (mate x).1) (mate x).2 (fun _ => 1)
        = - physicalFluxFaceMoment (J x.1) (v x.1)
            (piecewisePhysicalRT2Interpolant J v (fun c => ne_of_gt (hpos c))
              q x.1) x.2 (fun _ => 1)) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (vecPolyToComponents (piecewisePhysicalRT2Interpolant
            J v (fun c => ne_of_gt (hpos c)) q c)))) =
      ∑ x ∈ boundary,
        physicalFluxFaceMoment (J x.1) (v x.1)
          (piecewisePhysicalRT2Interpolant J v (fun c => ne_of_gt (hpos c))
            q x.1) x.2 (fun _ => 1) := by
  refine finite_patch_flux_balance_real
    (fun c f => physicalFluxFaceMoment (J c) (v c)
      (piecewisePhysicalRT2Interpolant J v (fun c => ne_of_gt (hpos c)) q c)
      f (fun _ => 1))
    (fun c => ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => y j)
        (divVec (vecPolyToComponents (piecewisePhysicalRT2Interpolant J v
          (fun c => ne_of_gt (hpos c)) q c))))
    ?_ boundary mate hboundary hmate hanti
  intro c
  exact (physicalRT2InterpolantVec_local_flux_balance (J c) (v c) (hpos c)
    (q c)).symm

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT1Interpolant_face
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT1Interpolant_reference_moments
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT1Interpolant_reference_face
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT1Interpolant_reference_interior
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT2Interpolant_pullback_moment
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT2Interpolant_pullback_face
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT2Interpolant_pullback_interior
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT2Interpolant_momentData
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT1Interpolant_div
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT2Interpolant_div
#print axioms HOFVM.PFRTTri.eval_divVec_piecewisePhysicalRT1Interpolant
#print axioms HOFVM.PFRTTri.eval_divVec_piecewisePhysicalRT2Interpolant
#print axioms HOFVM.PFRTTri.physicalRT1Interpolant_weak_divergence
#print axioms HOFVM.PFRTTri.physicalRT2InterpolantVec_weak_divergence
#print axioms HOFVM.PFRTTri.physicalRT1Interpolant_local_flux_balance
#print axioms HOFVM.PFRTTri.physicalRT2InterpolantVec_local_flux_balance
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT1Interpolant_local_flux_balance
#print axioms HOFVM.PFRTTri.piecewisePhysicalRT2Interpolant_local_flux_balance
#print axioms HOFVM.PFRTTri.finite_patch_physicalRT1Interpolant_weak_divergence
#print axioms HOFVM.PFRTTri.finite_patch_physicalRT2Interpolant_weak_divergence
#print axioms HOFVM.PFRTTri.finite_patch_physicalRT1Interpolant_flux_balance
#print axioms HOFVM.PFRTTri.finite_patch_physicalRT2Interpolant_flux_balance
#print axioms HOFVM.PFRTTri.finite_patch_physicalRT1Interpolant_boundary_balance
#print axioms HOFVM.PFRTTri.finite_patch_physicalRT2Interpolant_boundary_balance
