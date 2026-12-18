/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceInterpolationRT1
import HOFVM.PFRTTri.ReferenceRealMomentFunctional
import HOFVM.PFRTTri.ReferencePiolaAlgebra
import HOFVM.PFRTTri.AffinePiolaMeasure
import HOFVM.PFRTTri.ReferencePiolaDivergence
import HOFVM.PFRTTri.ReferencePhysicalFaceMoment

/-!
# Physical affine-cell `RT_1` interpolation

Let `F(x) = v + J x` be an affine map with `det J ≠ 0`.  This file defines the
physical affine-cell `RT_1` interpolation of a real polynomial vector field.

The transport convention is the contravariant Piola convention:

* the physical vector field `qphys` is pulled back to the reference cell by
  `piolaPullback J v hdet qphys`, whose reference component `l` is
  `∑ j, (adjugate J) l j * affinePullback J v (qphys_j)`;
* `referenceRT1InterpolantR` interpolates the reference field using the eight
  reference `RT_1` face/interior moment functionals;
* the reference interpolant is transported back to the physical cell by the
  Piola flux `piolaVec J v hdet`, whose physical component `j` is the affine
  Piola flux `piolaFlux J v hdet` of the reference field.

For the physical face moments we use the cofactor-weighted edge integral
`physicalFluxFaceMoment`.  When `0 < det J` this is the ordinary outward-normal
physical flux integral over the affine image of the reference edge; for
`det J < 0` the cofactor weighting carries the orientation inherited from the
reference edge (the sign of the physical outward normal is reversed).

The main theorem `physicalRT1Interpolant_face` proves that this physical
`RT_1` interpolant reproduces the physical cofactor face moments of the input
field exactly.  Under Piola this is equivalent to reproduction of the
reference `RT_1` face moments, proved in `physicalFaceMomentRT1R_eq_actual`
and `referenceRT1InterpolantR_face`.  Boundary/global assembly and
convergence estimates are out of scope.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open Matrix
open scoped BigOperators

/-! ## Basic vector-polynomial helpers -/

/-- The two components of a real vector polynomial as a `Fin 2`-indexed family. -/
noncomputable def vecComp (q : VecPolyR) : Fin 2 → R2PolyR :=
  fun l => if l = 0 then q.1 else q.2

/-- Componentwise affine pullback of a physical real vector polynomial. -/
noncomputable def affinePullbackVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (q : VecPolyR) : VecPolyR :=
  (affinePullback J v q.1, affinePullback J v q.2)

lemma vecComp_affinePullbackVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (q : VecPolyR)
    (l : Fin 2) :
    vecComp (affinePullbackVec J v q) l =
      affinePullback J v (vecComp q l) := by
  fin_cases l <;> rfl

lemma vecComp_add (q r : VecPolyR) :
    vecComp (q + r) = fun l => vecComp q l + vecComp r l := by
  funext l
  fin_cases l <;> simp [vecComp]

lemma vecComp_smul (a : ℝ) (q : VecPolyR) :
    vecComp (a • q) = fun l => a • vecComp q l := by
  funext l
  fin_cases l <;> simp [vecComp]

/-! ## The affine Piola transform and its contravariant pullback -/

/-- The affine Piola transport of a reference vector polynomial, as a physical
vector polynomial in the reference-to-physical convention
`piolaFlux J v hdet (vecComp q)`. -/
noncomputable def piolaVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) : VecPolyR :=
  (piolaFlux J v hdet (vecComp q) 0,
    piolaFlux J v hdet (vecComp q) 1)

lemma vecComp_piolaVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) :
    vecComp (piolaVec J v hdet q) = piolaFlux J v hdet (vecComp q) := by
  funext j
  fin_cases j <;> simp [vecComp, piolaVec]

lemma piolaVec_add
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q r : VecPolyR) :
    piolaVec J v hdet (q + r) =
      piolaVec J v hdet q + piolaVec J v hdet r := by
  apply Prod.ext <;>
    simp [piolaVec, vecComp_add, piolaFlux_add]

lemma piolaVec_smul
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (a : ℝ) (q : VecPolyR) :
    piolaVec J v hdet (a • q) = a • piolaVec J v hdet q := by
  apply Prod.ext <;>
    simp [piolaVec, vecComp_smul, piolaFlux_smul]

/-- `piolaVec` as a real linear map on vector polynomials. -/
noncomputable def piolaVecLinear
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) : VecPolyR →ₗ[ℝ] VecPolyR where
  toFun := piolaVec J v hdet
  map_add' := piolaVec_add J v hdet
  map_smul' := piolaVec_smul J v hdet

/-- The contravariant Piola pullback of a physical vector polynomial to the
reference cell.  The `adjugate` formula is `det J * J⁻¹`; using it avoids
division in polynomial coefficients. -/
noncomputable def piolaPullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (_hdet : J.det ≠ 0) (q : VecPolyR) : VecPolyR :=
  ( ∑ j : Fin 2, MvPolynomial.C ((Matrix.adjugate J) 0 j) *
      affinePullback J v (vecComp q j),
    ∑ j : Fin 2, MvPolynomial.C ((Matrix.adjugate J) 1 j) *
      affinePullback J v (vecComp q j) )

lemma eval_vecComp_piolaPullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) (x : Fin 2 → ℝ) (l : Fin 2) :
    MvPolynomial.eval (fun i : Fin 2 => x i)
        (vecComp (piolaPullback J v hdet q) l) =
      ∑ k : Fin 2, (Matrix.adjugate J) l k *
        MvPolynomial.eval (fun i : Fin 2 => x i)
          (affinePullback J v (vecComp q k)) := by
  fin_cases l <;>
    simp [vecComp, piolaPullback, MvPolynomial.eval_mul]

lemma affinePullback_piolaReferenceFluxComponent_pullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) (j : Fin 2) :
    piolaReferenceFluxComponent J (vecComp (piolaPullback J v hdet q)) j =
      affinePullback J v (vecComp q j) := by
  apply MvPolynomial.funext
  intro x
  let z : Fin 2 → ℝ := fun k =>
    MvPolynomial.eval (fun i : Fin 2 => x i)
      (affinePullback J v (vecComp q k))
  have hz : (J.det)⁻¹ *
      ∑ m : Fin 2,
        J j m * (∑ k : Fin 2, (Matrix.adjugate J) m k * z k) = z j := by
    have hmul : J * Matrix.adjugate J =
        J.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.mul_adjugate J
    have hsum : ∑ m : Fin 2,
        J j m * (∑ k : Fin 2, (Matrix.adjugate J) m k * z k) =
        J.det * z j := by
      calc
        ∑ m : Fin 2,
            J j m * (∑ k : Fin 2, (Matrix.adjugate J) m k * z k)
            = ∑ m : Fin 2, ∑ k : Fin 2,
                J j m * ((Matrix.adjugate J) m k * z k) := by
              apply Finset.sum_congr rfl
              intro m hm
              rw [Finset.mul_sum]
        _ = ∑ k : Fin 2,
              (∑ m : Fin 2, J j m * (Matrix.adjugate J) m k) * z k := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro k hk
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro m hm
              ring
        _ = ∑ k : Fin 2, (J * Matrix.adjugate J) j k * z k := by
              simp [Matrix.mul_apply]
        _ = ∑ k : Fin 2, (J.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) j k * z k := by
              rw [hmul]
        _ = J.det * z j := by
              simp [Matrix.smul_apply, Matrix.one_apply]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
  simp only [piolaReferenceFluxComponent, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_sum]
  simp only [eval_vecComp_piolaPullback J v hdet q x]
  exact hz

lemma piolaVec_piolaPullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) :
    piolaVec J v hdet (piolaPullback J v hdet q) = q := by
  apply Prod.ext
  · apply affinePullback_injective J v hdet
    change affinePullback J v
        (piolaFlux J v hdet (vecComp (piolaPullback J v hdet q)) 0) =
      affinePullback J v q.1
    rw [affinePullback_piolaFlux]
    simpa [vecComp] using
      affinePullback_piolaReferenceFluxComponent_pullback J v hdet q 0
  · apply affinePullback_injective J v hdet
    change affinePullback J v
        (piolaFlux J v hdet (vecComp (piolaPullback J v hdet q)) 1) =
      affinePullback J v q.2
    rw [affinePullback_piolaFlux]
    simpa [vecComp] using
      affinePullback_piolaReferenceFluxComponent_pullback J v hdet q 1

/-! ## Physical face moments and Piola transport -/

/-- The cofactor-weighted physical face moment of a physical vector
polynomial on the affine image of the reference edge.  For `0 < det J` this is
the outward-normal physical flux integral with the reference orientation
transported to the physical edge. -/
noncomputable def physicalFluxFaceMoment
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (qphys : VecPolyR) (edge : Fin 3) (w : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (∑ j : Fin 2,
      MvPolynomial.eval (affineMapFin J v (edgeParam edge t))
          (vecComp qphys j) *
        ((cofactor2 J).mulVec (edgeMeasure edge)) j) * w t

/-- The physical face moment of the Piola transport of a reference field. -/
noncomputable def physicalFaceMomentR
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qref : VecPolyR) (edge : Fin 3)
    (w : ℝ → ℝ) : ℝ :=
  physicalFluxFaceMoment J v (piolaVec J v hdet qref) edge w

theorem physicalFaceMomentR_edge0
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) (w : ℝ → ℝ) :
    physicalFaceMomentR J v hdet q 0 w =
      -(∫ t in (0 : ℝ)..1,
        MvPolynomial.eval (edgeParam 0 t) q.2 * w t) := by
  unfold physicalFaceMomentR physicalFluxFaceMoment
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [vecComp_piolaVec]
  rw [eval_piolaFlux_dot_cofactor J v (edgeParam 0 t) hdet
    (vecComp q) (edgeMeasure 0)]
  simp [edgeParam, edgeMeasure, vecComp]

theorem physicalFaceMomentR_edge1
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) (w : ℝ → ℝ) :
    physicalFaceMomentR J v hdet q 1 w =
      ∫ t in (0 : ℝ)..1,
        MvPolynomial.eval (edgeParam 1 t) (q.1 + q.2) * w t := by
  unfold physicalFaceMomentR physicalFluxFaceMoment
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [vecComp_piolaVec]
  rw [eval_piolaFlux_dot_cofactor J v (edgeParam 1 t) hdet
    (vecComp q) (edgeMeasure 1)]
  simp [edgeParam, edgeMeasure, vecComp, MvPolynomial.eval_add]

theorem physicalFaceMomentR_edge2
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) (w : ℝ → ℝ) :
    physicalFaceMomentR J v hdet q 2 w =
      -(∫ t in (0 : ℝ)..1,
        MvPolynomial.eval (edgeParam 2 t) q.1 * w t) := by
  unfold physicalFaceMomentR physicalFluxFaceMoment
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [vecComp_piolaVec]
  rw [eval_piolaFlux_dot_cofactor J v (edgeParam 2 t) hdet
    (vecComp q) (edgeMeasure 2)]
  simp [edgeParam, edgeMeasure, vecComp]

/-- Under the affine Piola transport, the cofactor-weighted physical face
moment of the transported field is exactly the reference `RT_1` face moment of
its reference field. -/
theorem physicalFaceMomentRT1R_eq_actual
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPolyR) (edge : Fin 3) (i : Fin 2) :
    physicalFaceMomentR J v hdet q edge (legendre2 (fin2ToFin3 i)) =
      actualFaceMomentRT1R edge i q := by
  fin_cases edge
  · simpa [actualFaceMomentRT1R, edgeParam] using
      physicalFaceMomentR_edge0 J v hdet q (legendre2 (fin2ToFin3 i))
  · simpa [actualFaceMomentRT1R, edgeParam] using
      physicalFaceMomentR_edge1 J v hdet q (legendre2 (fin2ToFin3 i))
  · simpa [actualFaceMomentRT1R, edgeParam] using
      physicalFaceMomentR_edge2 J v hdet q (legendre2 (fin2ToFin3 i))

lemma vecComp_mapRatToRealVec (q : VecPoly) :
    vecComp (mapRatToRealVec q) = realVec q := by
  funext l
  fin_cases l <;> simp [vecComp, mapRatToRealVec, realVec]

/-- Compatibility with `physicalFaceMoment` from
`ReferencePhysicalFaceMoment`: on rational reference fields the new
`physicalFaceMomentR` is the existing physical face moment. -/
theorem physicalFaceMomentR_mapRatToRealVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (q : VecPoly) (edge : Fin 3) (w : ℝ → ℝ) :
    physicalFaceMomentR J v hdet (mapRatToRealVec q) edge w =
      physicalFaceMoment J v hdet q edge w := by
  unfold physicalFaceMomentR physicalFluxFaceMoment physicalFaceMoment
  apply intervalIntegral.integral_congr
  intro t ht
  have hcomp : vecComp (piolaVec J v hdet (mapRatToRealVec q)) =
      piolaFlux J v hdet (realVec q) := by
    rw [vecComp_piolaVec, vecComp_mapRatToRealVec]
  rw [hcomp]

/-! ## The physical `RT_1` interpolant -/

/-- Physical affine-cell `RT_1` interpolant of a real physical vector
polynomial: pull back to the reference cell by the contravariant Piola
pullback, interpolate in the reference `RT_1` moments, and transport the
reference interpolant back by the affine Piola flux. -/
noncomputable def physicalRT1Interpolant
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qphys : VecPolyR) : VecPolyR :=
  piolaVec J v hdet
    (referenceRT1InterpolantR (piolaPullback J v hdet qphys))

/-- The Piola-transported reference `RT_1` basis, i.e. the physical `RT_1`
basis attached to the affine cell. -/
noncomputable def physicalBasisRT1
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) : Fin 8 → VecPolyR :=
  fun j => piolaVec J v hdet (basisRT1R j)

/-- Coefficient-level transport convention: the physical interpolant is the
same real coefficient vector as the reference interpolant, acting on the
Piola-transported physical basis. -/
theorem physicalRT1Interpolant_eq_physicalBasisLin
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qphys : VecPolyR) :
    physicalRT1Interpolant J v hdet qphys =
      ∑ j : Fin 8,
        referenceInterpolationCoeffsRT1R
            (fun i : Fin 8 =>
              referenceMomentRowRT1R i (piolaPullback J v hdet qphys)) j •
          physicalBasisRT1 J v hdet j := by
  unfold physicalRT1Interpolant physicalBasisRT1 referenceRT1InterpolantR
    referenceInterpolantRT1R
  change piolaVecLinear J v hdet
      (∑ j : Fin 8,
        referenceInterpolationCoeffsRT1R
          (fun i : Fin 8 =>
            referenceMomentRowRT1R i (piolaPullback J v hdet qphys)) j •
        basisRT1R j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul]
  rfl

/-- The pullback part of physical `RT_1` interpolation reproduces the eight
reference `RT_1` moments of the Piola-pulled-back physical field. -/
theorem physicalRT1Interpolant_reference_moments
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qphys : VecPolyR) :
    (fun i : Fin 8 =>
        referenceMomentRowRT1R i
          (referenceRT1InterpolantR (piolaPullback J v hdet qphys))) =
      (fun i : Fin 8 =>
        referenceMomentRowRT1R i (piolaPullback J v hdet qphys)) := by
  funext i
  exact referenceRT1InterpolantR_moment (piolaPullback J v hdet qphys) i

/-- Main reproduction theorem: the physical affine-cell `RT_1` interpolant has
exactly the same cofactor-weighted physical face moments as the input physical
polynomial vector field.  Under Piola these physical face moments are the
reference `RT_1` face moments of the Piola pullback. -/
theorem physicalRT1Interpolant_face
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qphys : VecPolyR) (edge : Fin 3) (i : Fin 2) :
    physicalFluxFaceMoment J v
        (physicalRT1Interpolant J v hdet qphys) edge
        (legendre2 (fin2ToFin3 i)) =
      physicalFluxFaceMoment J v qphys edge (legendre2 (fin2ToFin3 i)) := by
  let qref := piolaPullback J v hdet qphys
  have hleft : physicalFluxFaceMoment J v
      (physicalRT1Interpolant J v hdet qphys) edge
      (legendre2 (fin2ToFin3 i)) =
      physicalFaceMomentR J v hdet (referenceRT1InterpolantR qref) edge
        (legendre2 (fin2ToFin3 i)) := rfl
  rw [hleft, physicalFaceMomentRT1R_eq_actual J v hdet _ edge i]
  have hface : actualFaceMomentRT1R edge i (referenceRT1InterpolantR qref) =
      actualFaceMomentRT1R edge i qref := by
    rw [← faceMomentRT1R_eq_actualFaceMomentRT1R edge i,
      ← faceMomentRT1R_eq_actualFaceMomentRT1R edge i]
    exact referenceRT1InterpolantR_face qref edge i
  rw [hface, ← piolaVec_piolaPullback J v hdet qphys]
  change actualFaceMomentRT1R edge i qref =
    physicalFaceMomentR J v hdet qref edge (legendre2 (fin2ToFin3 i))
  rw [physicalFaceMomentRT1R_eq_actual J v hdet qref edge i]

/-- Reference-analogue formulation: the reference interpolant of the Piola
pullback reproduces all actual reference `RT_1` face moments. -/
theorem physicalRT1Interpolant_reference_face
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qphys : VecPolyR) (edge : Fin 3) (i : Fin 2) :
    actualFaceMomentRT1R edge i
        (referenceRT1InterpolantR (piolaPullback J v hdet qphys)) =
      actualFaceMomentRT1R edge i (piolaPullback J v hdet qphys) := by
  rw [← faceMomentRT1R_eq_actualFaceMomentRT1R edge i,
    ← faceMomentRT1R_eq_actualFaceMomentRT1R edge i]
  exact referenceRT1InterpolantR_face (piolaPullback J v hdet qphys) edge i

/-- The reference interpolant also reproduces both reference interior moments
of the Piola pullback. -/
theorem physicalRT1Interpolant_reference_interior
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qphys : VecPolyR) (comp : Fin 2) :
    interiorMomentRT1R comp
        (referenceRT1InterpolantR (piolaPullback J v hdet qphys)) =
      interiorMomentRT1R comp (piolaPullback J v hdet qphys) :=
  referenceRT1InterpolantR_interior (piolaPullback J v hdet qphys) comp

/-! ## Local Piola identities -/

/-- The affine pullback of the divergence of a Piola-transported field is
`(det J)⁻¹` times the reference divergence. -/
theorem affinePullback_divVec_piolaVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qref : VecPolyR) :
    affinePullback J v (divVec (vecComp (piolaVec J v hdet qref))) =
      MvPolynomial.C ((J.det)⁻¹) * divVec (vecComp qref) := by
  apply affinePullback_divVec J v hdet
    (vecComp (piolaVec J v hdet qref)) (vecComp qref)
  intro j
  rw [vecComp_piolaVec]
  exact affinePullback_piolaFlux J v hdet (vecComp qref) j

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.vecComp_piolaVec
#print axioms HOFVM.PFRTTri.piolaVec_add
#print axioms HOFVM.PFRTTri.piolaVec_smul
#print axioms HOFVM.PFRTTri.piolaVec_piolaPullback
#print axioms HOFVM.PFRTTri.physicalFaceMomentRT1R_eq_actual
#print axioms HOFVM.PFRTTri.physicalFaceMomentR_mapRatToRealVec
#print axioms HOFVM.PFRTTri.physicalRT1Interpolant_eq_physicalBasisLin
#print axioms HOFVM.PFRTTri.physicalRT1Interpolant_reference_moments
#print axioms HOFVM.PFRTTri.physicalRT1Interpolant_face
#print axioms HOFVM.PFRTTri.physicalRT1Interpolant_reference_face
#print axioms HOFVM.PFRTTri.physicalRT1Interpolant_reference_interior
#print axioms HOFVM.PFRTTri.affinePullback_divVec_piolaVec
