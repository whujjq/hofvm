/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceInterpolationRT2
import HOFVM.PFRTTri.ReferencePiolaAlgebra
import HOFVM.PFRTTri.ReferencePiolaDivergence
import HOFVM.PFRTTri.AffinePiolaMeasure
import HOFVM.PFRTTri.AffinePiolaRT2

/-!
# Physical affine-cell `RT_2` flux interpolation

Let `K` be the affine image `K = J • \hat K + v` of the reference triangle,
with `J.det ≠ 0`.  The existing reference theory defines the reference `RT_2`
interpolation operator `referenceRT2InterpolantR` from all fifteen reference
moments.

This file defines the physical affine-cell `RT_2` flux interpolation by
conjugation with the Piola transform:

1. pull the physical flux `qphys` back to the reference cell by the *inverse
   Piola* map,
   `qhat l = det J * ∑_j (J⁻¹)_{l j} * affinePullback J v (qphys j)`;
2. apply the reference `RT_2` interpolant to the two components of `qhat`;
3. transport the result back to the physical cell by `piolaFlux`.

Our convention for the forward Piola transport is exactly the one already used
by `piolaFlux` / `affinePullback_piolaFlux`:
`affinePullback J v (qphys j) = (det J)⁻¹ * ∑_l J_{j l} * qhat_l`,
equivalently `qphys(J x + v) = (det J)⁻¹ * J * qhat(x)`.

The main results are:

* `piolaReferencePullbackMatrix_mul_piolaFluxMatrix` and its transpose show
  that the inverse Piola pullback is a two-sided inverse of the forward Piola
  transport on polynomial fluxes (`piolaReferencePullback_piolaFlux`,
  `piolaFlux_piolaReferencePullback`);
* `physicalRT2FluxInterpolant` is the resulting affine-cell physical
  `RT_2` projection;
* `piolaReferencePullback_physicalRT2FluxInterpolant` records the commuting
  Piola-pullback diagram, and `physicalRT2FluxInterpolant_pullback_moment`,
  `_face`, `_interior` show that all fifteen reference moments of the pulled
  back field are preserved;
* `physicalRT2FluxInterpolant_reproduce` (and its basis form) shows that the
  physical interpolant reproduces every Piola-transported reference `RT_2`
  field, and `physicalRT2FluxInterpolant_idempotent` records that it is a
  projection;
* `affinePullback_divVec_piolaFlux` and
  `affinePullback_divVec_physicalRT2FluxInterpolant` are the local Piola
  divergence identities.

This is an affine-cell/local statement; no global assembly or approximation
estimate is included here.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open Matrix
open MeasureTheory
open scoped BigOperators

/-! ## Components of a real vector polynomial -/

/-- The two scalar components of a real vector polynomial, indexed by `Fin 2`. -/
noncomputable def vecPolyToComponents (q : VecPolyR) : Fin 2 → R2PolyR :=
  fun j => if j = 0 then q.1 else q.2

/-- Assemble two scalar components into a real vector polynomial. -/
noncomputable def componentsToVecPoly (q : Fin 2 → R2PolyR) : VecPolyR :=
  (q 0, q 1)

@[simp] lemma vecPolyToComponents_componentsToVecPoly
    (q : Fin 2 → R2PolyR) :
    vecPolyToComponents (componentsToVecPoly q) = q := by
  funext j
  fin_cases j <;> simp [vecPolyToComponents, componentsToVecPoly]

@[simp] lemma componentsToVecPoly_vecPolyToComponents (q : VecPolyR) :
    componentsToVecPoly (vecPolyToComponents q) = q := by
  rcases q with ⟨q0, q1⟩
  simp [vecPolyToComponents, componentsToVecPoly]

/-! ## The inverse Piola pullback of polynomial fluxes -/

/-- Matrix multiplying a physical flux by the inverse Piola pullback:
`det J • J⁻¹`. -/
noncomputable def piolaReferencePullbackMatrix
    (J : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  J.det • J⁻¹

/-- Forward Piola matrix for the convention of `piolaFlux`: `(det J)⁻¹ • J`. -/
noncomputable def piolaFluxMatrix
    (J : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  J.det⁻¹ • J

lemma piolaReferencePullbackMatrix_mul_piolaFluxMatrix
    (J : Matrix (Fin 2) (Fin 2) ℝ) (hdet : J.det ≠ 0) :
    piolaReferencePullbackMatrix J * piolaFluxMatrix J = 1 := by
  funext l m
  simp only [piolaReferencePullbackMatrix, piolaFluxMatrix, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hterm : ∀ j : Fin 2,
      (J.det * (J⁻¹) l j) * (J.det⁻¹ * J j m) =
        (J⁻¹) l j * J j m := by
    intro j
    have hcancel : J.det * J.det⁻¹ = (1 : ℝ) := mul_inv_cancel₀ hdet
    calc
      (J.det * (J⁻¹) l j) * (J.det⁻¹ * J j m)
          = (J.det * J.det⁻¹) * ((J⁻¹) l j * J j m) := by ring
      _ = (J⁻¹) l j * J j m := by rw [hcancel, one_mul]
  simp_rw [hterm]
  have hmul : J⁻¹ * J = 1 :=
    Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet)
  have hsum : (∑ j : Fin 2, (J⁻¹) l j * J j m) = if l = m then 1 else 0 := by
    rw [← Matrix.mul_apply, hmul]
    simp [Matrix.one_apply]
  rw [hsum]

lemma piolaFluxMatrix_mul_piolaReferencePullbackMatrix
    (J : Matrix (Fin 2) (Fin 2) ℝ) (hdet : J.det ≠ 0) :
    piolaFluxMatrix J * piolaReferencePullbackMatrix J = 1 := by
  funext l m
  simp only [piolaReferencePullbackMatrix, piolaFluxMatrix, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hterm : ∀ j : Fin 2,
      (J.det⁻¹ * J l j) * (J.det * (J⁻¹) j m) =
        J l j * (J⁻¹) j m := by
    intro j
    have hcancel : J.det⁻¹ * J.det = (1 : ℝ) := inv_mul_cancel₀ hdet
    calc
      (J.det⁻¹ * J l j) * (J.det * (J⁻¹) j m)
          = (J.det⁻¹ * J.det) * (J l j * (J⁻¹) j m) := by ring
      _ = J l j * (J⁻¹) j m := by rw [hcancel, one_mul]
  simp_rw [hterm]
  have hmul : J * J⁻¹ = 1 :=
    Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdet)
  have hsum : (∑ j : Fin 2, J l j * (J⁻¹) j m) = if l = m then 1 else 0 := by
    rw [← Matrix.mul_apply, hmul]
    simp [Matrix.one_apply]
  rw [hsum]

/-- One component of the inverse Piola pullback of a physical flux. -/
noncomputable def piolaReferencePullbackComponent
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (qphys : Fin 2 → R2PolyR) (l : Fin 2) : R2PolyR :=
  ∑ j : Fin 2,
    MvPolynomial.C (piolaReferencePullbackMatrix J l j) *
      affinePullback J v (qphys j)

/-- Inverse Piola pullback of a physical flux, as a real vector polynomial. -/
noncomputable def piolaReferencePullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (qphys : Fin 2 → R2PolyR) : VecPolyR :=
  (piolaReferencePullbackComponent J v qphys 0,
    piolaReferencePullbackComponent J v qphys 1)

@[simp] lemma vecPolyToComponents_piolaReferencePullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (qphys : Fin 2 → R2PolyR) :
    vecPolyToComponents (piolaReferencePullback J v qphys) =
      fun l : Fin 2 => piolaReferencePullbackComponent J v qphys l := by
  funext l
  fin_cases l <;> simp [piolaReferencePullback, vecPolyToComponents]

/-- Re-express the reference Piola flux formula as a matrix row sum. -/
lemma piolaReferenceFluxComponent_eq_sum
    (J : Matrix (Fin 2) (Fin 2) ℝ) (qref : Fin 2 → R2PolyR) (j : Fin 2) :
    piolaReferenceFluxComponent J qref j =
      ∑ m : Fin 2,
        MvPolynomial.C (piolaFluxMatrix J j m) * qref m := by
  unfold piolaReferenceFluxComponent piolaFluxMatrix
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← mul_assoc, ← MvPolynomial.C_mul]

/-- Matrix multiplication identity for constant-coefficient combinations of
component vector polynomials. -/
lemma sum_matrix_C_mul
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → R2PolyR) (l : Fin 2) :
    (∑ j : Fin 2, MvPolynomial.C (A l j) *
      ∑ m : Fin 2, MvPolynomial.C (B j m) * r m)
      = ∑ m : Fin 2, MvPolynomial.C ((A * B) l m) * r m := by
  calc
    (∑ j : Fin 2, MvPolynomial.C (A l j) *
      ∑ m : Fin 2, MvPolynomial.C (B j m) * r m)
        = ∑ j : Fin 2, ∑ m : Fin 2,
            MvPolynomial.C (A l j * B j m) * r m := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          rw [← mul_assoc, ← MvPolynomial.C_mul]
    _ = ∑ m : Fin 2, (∑ j : Fin 2,
            MvPolynomial.C (A l j * B j m)) * r m := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.sum_mul]
    _ = ∑ m : Fin 2, MvPolynomial.C ((A * B) l m) * r m := by
          apply Finset.sum_congr rfl
          intro m _
          rw [Matrix.mul_apply, ← map_sum]

lemma piolaReferencePullbackComponent_piolaFlux
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qref : Fin 2 → R2PolyR) (l : Fin 2) :
    piolaReferencePullbackComponent J v
        (fun j => piolaFlux J v hdet qref j) l = qref l := by
  unfold piolaReferencePullbackComponent
  simp_rw [affinePullback_piolaFlux, piolaReferenceFluxComponent_eq_sum]
  rw [sum_matrix_C_mul (piolaReferencePullbackMatrix J) (piolaFluxMatrix J) qref l]
  rw [piolaReferencePullbackMatrix_mul_piolaFluxMatrix J hdet]
  simp [Matrix.one_apply]

/-- The inverse Piola pullback is a left inverse of the forward Piola transport
on reference fluxes. -/
theorem piolaReferencePullback_piolaFlux
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qref : Fin 2 → R2PolyR) :
    piolaReferencePullback J v (fun j => piolaFlux J v hdet qref j) =
      componentsToVecPoly qref := by
  change (piolaReferencePullbackComponent J v
      (fun j => piolaFlux J v hdet qref j) 0,
    piolaReferencePullbackComponent J v
      (fun j => piolaFlux J v hdet qref j) 1) =
    (qref 0, qref 1)
  rw [piolaReferencePullbackComponent_piolaFlux J v hdet qref 0,
    piolaReferencePullbackComponent_piolaFlux J v hdet qref 1]

lemma piolaReferenceFluxComponent_pullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) (j : Fin 2) :
    piolaReferenceFluxComponent J
        (fun l => piolaReferencePullbackComponent J v qphys l) j =
      affinePullback J v (qphys j) := by
  rw [piolaReferenceFluxComponent_eq_sum]
  unfold piolaReferencePullbackComponent
  rw [sum_matrix_C_mul (piolaFluxMatrix J) (piolaReferencePullbackMatrix J)
    (fun m => affinePullback J v (qphys m)) j]
  rw [piolaFluxMatrix_mul_piolaReferencePullbackMatrix J hdet]
  simp [Matrix.one_apply]

/-- The forward Piola transport is a left inverse of the inverse Piola pullback
on physical fluxes. -/
theorem piolaFlux_piolaReferencePullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) :
    (fun j => piolaFlux J v hdet
      (fun l => piolaReferencePullbackComponent J v qphys l) j) = qphys := by
  funext j
  apply affinePullback_injective J v hdet
  rw [affinePullback_piolaFlux]
  exact piolaReferenceFluxComponent_pullback J v hdet qphys j

/-! ## Piola transport and inverse pullback on real vector polynomials -/

/-- Forward Piola transport on a two-component real vector polynomial. -/
noncomputable def piolaFluxVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qref : VecPolyR) : Fin 2 → R2PolyR :=
  fun j => piolaFlux J v hdet (vecPolyToComponents qref) j

/-- Inverse Piola pullback composed with forward Piola transport is the
identity on real vector polynomials. -/
theorem piolaReferencePullback_piolaFluxVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qref : VecPolyR) :
    piolaReferencePullback J v (piolaFluxVec J v hdet qref) = qref := by
  unfold piolaFluxVec
  rw [piolaReferencePullback_piolaFlux J v hdet (vecPolyToComponents qref)]
  exact componentsToVecPoly_vecPolyToComponents qref

/-- Forward Piola transport composed with the inverse Piola pullback is the
identity on physical polynomial fluxes. -/
theorem piolaFluxVec_piolaReferencePullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) :
    piolaFluxVec J v hdet (piolaReferencePullback J v qphys) = qphys := by
  unfold piolaFluxVec
  simp_rw [vecPolyToComponents_piolaReferencePullback]
  exact piolaFlux_piolaReferencePullback J v hdet qphys

/-! ## Physical affine-cell `RT_2` interpolation -/

/-- Physical affine-cell `RT_2` flux interpolation for the affine map
`y = J x + v` with `J.det ≠ 0`.

The convention is: pull the physical flux back by the inverse Piola map
`qhat = det J • J⁻¹ * qphys(J x + v)`, apply the reference `RT_2` interpolant
to the two components of `qhat`, and transport back by `piolaFlux`. -/
noncomputable def physicalRT2FluxInterpolant
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) : Fin 2 → R2PolyR :=
  piolaFluxVec J v hdet
    (referenceRT2InterpolantR (piolaReferencePullback J v qphys))

/-- Physical `RT_2` basis: the Piola transport of the real reference `RT_2`
basis. -/
noncomputable def physicalRT2Basis
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (i : Fin 15) : Fin 2 → R2PolyR :=
  piolaFluxVec J v hdet (basisRT2R i)

/-- Physical flux associated with an arbitrary reference `RT_2` coefficient
vector. -/
noncomputable def physicalRT2Field
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (c : Fin 15 → ℝ) : Fin 2 → R2PolyR :=
  piolaFluxVec J v hdet (basisLinRT2R c)

/-- The physical `RT_2` moment data are the fifteen reference moments of the
inverse Piola pullback. -/
noncomputable def physicalRT2MomentData
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (qphys : Fin 2 → R2PolyR) : RT2MomentDataR :=
  fun i => referenceMomentRowRT2R i (piolaReferencePullback J v qphys)

/-- The commuting Piola-pullback diagram for the physical interpolant: pulling
the physical interpolant back gives the reference interpolant of the pulled
back physical flux. -/
theorem piolaReferencePullback_physicalRT2FluxInterpolant
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) :
    piolaReferencePullback J v (physicalRT2FluxInterpolant J v hdet qphys) =
      referenceRT2InterpolantR (piolaReferencePullback J v qphys) := by
  unfold physicalRT2FluxInterpolant
  exact piolaReferencePullback_piolaFluxVec J v hdet _

/-- The physical interpolant preserves all fifteen reference moments of the
inverse Piola pullback. -/
theorem physicalRT2FluxInterpolant_pullback_moment
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) (i : Fin 15) :
    referenceMomentRowRT2R i
        (piolaReferencePullback J v (physicalRT2FluxInterpolant J v hdet qphys)) =
      referenceMomentRowRT2R i (piolaReferencePullback J v qphys) := by
  rw [piolaReferencePullback_physicalRT2FluxInterpolant]
  exact referenceRT2InterpolantR_moment _ i

/-- Equivalently, the physical moment data are preserved by the physical
interpolant. -/
theorem physicalRT2MomentData_physicalRT2FluxInterpolant
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) :
    physicalRT2MomentData J v (physicalRT2FluxInterpolant J v hdet qphys) =
      physicalRT2MomentData J v qphys := by
  funext i
  exact physicalRT2FluxInterpolant_pullback_moment J v hdet qphys i

/-- On each reference face, the pulled-back physical interpolant reproduces the
face moment data. -/
theorem physicalRT2FluxInterpolant_pullback_face
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) (edge : Fin 3) (i : Fin 3) :
    faceMomentRT2R edge i
        (piolaReferencePullback J v (physicalRT2FluxInterpolant J v hdet qphys)) =
      faceMomentRT2R edge i (piolaReferencePullback J v qphys) := by
  rw [piolaReferencePullback_physicalRT2FluxInterpolant]
  exact referenceRT2InterpolantR_face _ edge i

/-- On the interior, the pulled-back physical interpolant reproduces the
interior moment data. -/
theorem physicalRT2FluxInterpolant_pullback_interior
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) (comp : Fin 2) (i : Fin 3) :
    interiorMomentRT2R comp i
        (piolaReferencePullback J v (physicalRT2FluxInterpolant J v hdet qphys)) =
      interiorMomentRT2R comp i (piolaReferencePullback J v qphys) := by
  rw [piolaReferencePullback_physicalRT2FluxInterpolant]
  exact referenceRT2InterpolantR_interior _ comp i

/-- The physical interpolant reproduces every Piola-transported reference
`RT_2` field. -/
theorem physicalRT2FluxInterpolant_reproduce
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (c : Fin 15 → ℝ) :
    physicalRT2FluxInterpolant J v hdet (physicalRT2Field J v hdet c) =
      physicalRT2Field J v hdet c := by
  unfold physicalRT2FluxInterpolant physicalRT2Field
  rw [piolaReferencePullback_piolaFluxVec J v hdet (basisLinRT2R c)]
  rw [referenceRT2InterpolantR_reproduce]

lemma referenceRT2InterpolantR_idempotent (q : VecPolyR) :
    referenceRT2InterpolantR (referenceRT2InterpolantR q) =
      referenceRT2InterpolantR q := by
  unfold referenceRT2InterpolantR
  set m : RT2MomentDataR := fun i => referenceMomentRowRT2R i q
  have hq : referenceInterpolantRT2R m =
      basisLinRT2R (referenceInterpolationCoeffsRT2R m) := rfl
  change referenceInterpolantRT2R (fun i => referenceMomentRowRT2R i
      (referenceInterpolantRT2R m)) = referenceInterpolantRT2R m
  rw [hq]
  exact referenceInterpolantRT2R_reproduce (referenceInterpolationCoeffsRT2R m)

/-- The physical `RT_2` interpolation is a projection (idempotent). -/
theorem physicalRT2FluxInterpolant_idempotent
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) :
    physicalRT2FluxInterpolant J v hdet
        (physicalRT2FluxInterpolant J v hdet qphys) =
      physicalRT2FluxInterpolant J v hdet qphys := by
  unfold physicalRT2FluxInterpolant
  rw [piolaReferencePullback_piolaFluxVec J v hdet
    (referenceRT2InterpolantR (piolaReferencePullback J v qphys))]
  rw [referenceRT2InterpolantR_idempotent]

/-- The physical interpolant fixes each physical `RT_2` basis field. -/
theorem physicalRT2FluxInterpolant_physicalRT2Basis
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (i : Fin 15) :
    physicalRT2FluxInterpolant J v hdet (physicalRT2Basis J v hdet i) =
      physicalRT2Basis J v hdet i := by
  unfold physicalRT2Basis
  have hbasis : basisLinRT2R (fun j : Fin 15 => if j = i then (1 : ℝ) else 0) =
      basisRT2R i := by
    unfold basisLinRT2R
    change (∑ j : Fin 15,
      (if j = i then (1 : ℝ) else 0) • basisRT2R j) = basisRT2R i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [← hbasis]
  exact physicalRT2FluxInterpolant_reproduce J v hdet _

/-! ## Local Piola divergence identities -/

/-- The piola pullback of the divergence of a Piola-transported flux is
`(det J)⁻¹` times the reference divergence. -/
theorem affinePullback_divVec_piolaFlux
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qref : Fin 2 → R2PolyR) :
    affinePullback J v (divVec (fun j => piolaFlux J v hdet qref j)) =
      MvPolynomial.C (J.det)⁻¹ * divVec qref := by
  apply affinePullback_divVec J v hdet
  intro j
  simpa [piolaReferenceFluxComponent] using affinePullback_piolaFlux J v hdet qref j

/-- Divergence transform for the physical `RT_2` interpolant. -/
theorem affinePullback_divVec_physicalRT2FluxInterpolant
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) :
    affinePullback J v (divVec (physicalRT2FluxInterpolant J v hdet qphys)) =
      MvPolynomial.C (J.det)⁻¹ *
        divVec (vecPolyToComponents
          (referenceRT2InterpolantR (piolaReferencePullback J v qphys))) := by
  unfold physicalRT2FluxInterpolant
  unfold piolaFluxVec
  exact affinePullback_divVec_piolaFlux J v hdet
    (vecPolyToComponents (referenceRT2InterpolantR (piolaReferencePullback J v qphys)))

/-- Pointwise form of the physical-interpolant divergence transform. -/
theorem eval_divVec_physicalRT2FluxInterpolant
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qphys : Fin 2 → R2PolyR) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (affineMapFin J v x)
        (divVec (physicalRT2FluxInterpolant J v hdet qphys)) =
      (J.det)⁻¹ *
        MvPolynomial.eval (fun j : Fin 2 => x j)
          (divVec (vecPolyToComponents
            (referenceRT2InterpolantR (piolaReferencePullback J v qphys)))) := by
  rw [eval_affineMapFin_eq_eval_affinePullback J v x]
  rw [affinePullback_divVec_physicalRT2FluxInterpolant]
  simp [MvPolynomial.eval_C, MvPolynomial.eval_mul]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.piolaReferencePullbackMatrix_mul_piolaFluxMatrix
#print axioms HOFVM.PFRTTri.piolaFluxMatrix_mul_piolaReferencePullbackMatrix
#print axioms HOFVM.PFRTTri.piolaReferencePullbackComponent_piolaFlux
#print axioms HOFVM.PFRTTri.piolaReferencePullback_piolaFlux
#print axioms HOFVM.PFRTTri.piolaFlux_piolaReferencePullback
#print axioms HOFVM.PFRTTri.piolaReferencePullback_piolaFluxVec
#print axioms HOFVM.PFRTTri.piolaFluxVec_piolaReferencePullback
#print axioms HOFVM.PFRTTri.piolaReferencePullback_physicalRT2FluxInterpolant
#print axioms HOFVM.PFRTTri.physicalRT2FluxInterpolant_pullback_moment
#print axioms HOFVM.PFRTTri.physicalRT2MomentData_physicalRT2FluxInterpolant
#print axioms HOFVM.PFRTTri.physicalRT2FluxInterpolant_pullback_face
#print axioms HOFVM.PFRTTri.physicalRT2FluxInterpolant_pullback_interior
#print axioms HOFVM.PFRTTri.physicalRT2FluxInterpolant_reproduce
#print axioms HOFVM.PFRTTri.referenceRT2InterpolantR_idempotent
#print axioms HOFVM.PFRTTri.physicalRT2FluxInterpolant_idempotent
#print axioms HOFVM.PFRTTri.physicalRT2FluxInterpolant_physicalRT2Basis
#print axioms HOFVM.PFRTTri.affinePullback_divVec_piolaFlux
#print axioms HOFVM.PFRTTri.affinePullback_divVec_physicalRT2FluxInterpolant
#print axioms HOFVM.PFRTTri.eval_divVec_physicalRT2FluxInterpolant
