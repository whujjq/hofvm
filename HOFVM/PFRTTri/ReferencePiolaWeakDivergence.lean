/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePiolaDivergence

/-!
# Weak divergence under the affine Piola transformation

Under the Piola pullback relation and with orientation-preserving Jacobian,
the affine image of the physical weak divergence pairing equals the reference
weak divergence pairing.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

theorem eval_affineMapFin_eq_eval_affinePullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v x : Fin 2 → ℝ) (p : R2PolyR) :
    MvPolynomial.eval (affineMapFin J v x) p =
      MvPolynomial.eval (fun j : Fin 2 => x j) (affinePullback J v p) := by
  rw [show affineMapFin J v x = v + J.mulVec x by
    simp [affineMapFin, Matrix.toLin'_apply]]
  rw [show v + J.mulVec x =
      (fun i : Fin 2 => v i + ∑ j : Fin 2, J i j * x j) by
    funext i
    simp [Matrix.mulVec, Fin.sum_univ_two]]
  rw [← eval_affinePullback]

theorem piola_weak_divergence_eq
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det)
    (qphys qref : Fin 2 → R2PolyR) (pphys pref : R2PolyR)
    (hq : ∀ j : Fin 2,
      affinePullback J v (qphys j) =
        MvPolynomial.C ((J.det)⁻¹) *
          ∑ l : Fin 2, MvPolynomial.C (J j l) * qref l)
    (hp : affinePullback J v pphys = pref) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => y j) (divVec qphys) *
        MvPolynomial.eval (fun j : Fin 2 => y j) pphys ∂volume)
      = ∫ x in referenceTriangleSetFin,
          MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) *
            MvPolynomial.eval (fun j : Fin 2 => x j) pref ∂volume := by
  have hdet : J.det ≠ 0 := ne_of_gt hpos
  have hch := affine_change_of_variables J v hdet
    (fun y : Fin 2 → ℝ =>
      MvPolynomial.eval (fun j : Fin 2 => y j) (divVec qphys) *
        MvPolynomial.eval (fun j : Fin 2 => y j) pphys)
  rw [hch]
  have hdiv := affinePullback_divVec J v hdet qphys qref hq
  have hcong : ∀ x ∈ referenceTriangleSetFin,
      |J.det| •
        (MvPolynomial.eval (fun j : Fin 2 => affineMapFin J v x j) (divVec qphys) *
          MvPolynomial.eval (fun j : Fin 2 => affineMapFin J v x j) pphys)
        = MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) *
          MvPolynomial.eval (fun j : Fin 2 => x j) pref := by
    intro x hx
    rw [show (fun j : Fin 2 => affineMapFin J v x j) = affineMapFin J v x from rfl]
    rw [eval_affineMapFin_eq_eval_affinePullback,
      eval_affineMapFin_eq_eval_affinePullback]
    rw [hdiv, hp]
    have habs : |J.det| = J.det := abs_of_pos hpos
    rw [habs]
    simp [MvPolynomial.eval_C, MvPolynomial.eval_mul]
    field_simp [hdet]
  exact setIntegral_congr_fun referenceTriangleSetFin_measurable hcong

noncomputable def piolaReferenceFluxComponent
    (J : Matrix (Fin 2) (Fin 2) ℝ) (qref : Fin 2 → R2PolyR) (j : Fin 2) : R2PolyR :=
  MvPolynomial.C ((J.det)⁻¹) *
    ∑ l : Fin 2, MvPolynomial.C (J j l) * qref l

noncomputable def piolaFlux
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qref : Fin 2 → R2PolyR) (j : Fin 2) : R2PolyR :=
  Classical.choose (affinePullback_surjective J v hdet
    (piolaReferenceFluxComponent J qref j))

theorem affinePullback_piolaFlux
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qref : Fin 2 → R2PolyR) (j : Fin 2) :
    affinePullback J v (piolaFlux J v hdet qref j) =
      piolaReferenceFluxComponent J qref j :=
  Classical.choose_spec (affinePullback_surjective J v hdet
    (piolaReferenceFluxComponent J qref j))

noncomputable def piolaPressure
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (pref : R2PolyR) : R2PolyR :=
  Classical.choose (affinePullback_surjective J v hdet pref)

theorem affinePullback_piolaPressure
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (pref : R2PolyR) :
    affinePullback J v (piolaPressure J v hdet pref) = pref :=
  Classical.choose_spec (affinePullback_surjective J v hdet pref)

theorem eval_piolaFlux
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v x : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (qref : Fin 2 → R2PolyR) (j : Fin 2) :
    MvPolynomial.eval (affineMapFin J v x) (piolaFlux J v hdet qref j) =
      (J.det)⁻¹ * ∑ l : Fin 2,
        J j l * MvPolynomial.eval (fun i : Fin 2 => x i) (qref l) := by
  rw [eval_affineMapFin_eq_eval_affinePullback,
    affinePullback_piolaFlux]
  simp [piolaReferenceFluxComponent, MvPolynomial.eval_C,
    MvPolynomial.eval_mul, MvPolynomial.eval_sum, mul_assoc]

theorem eval_piolaPressure
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v x : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (pref : R2PolyR) :
    MvPolynomial.eval (affineMapFin J v x) (piolaPressure J v hdet pref) =
      MvPolynomial.eval (fun i : Fin 2 => x i) pref := by
  rw [eval_affineMapFin_eq_eval_affinePullback,
    affinePullback_piolaPressure]

theorem piola_weak_divergence_transport_eq
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det) (qref : Fin 2 → R2PolyR) (pref : R2PolyR) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux J v (ne_of_gt hpos) qref)) *
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (piolaPressure J v (ne_of_gt hpos) pref) ∂volume)
      = ∫ x in referenceTriangleSetFin,
          MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) *
            MvPolynomial.eval (fun j : Fin 2 => x j) pref ∂volume := by
  apply piola_weak_divergence_eq J v hpos
    (piolaFlux J v (ne_of_gt hpos) qref) qref
    (piolaPressure J v (ne_of_gt hpos) pref) pref
  · intro j
    simpa [piolaFlux, piolaReferenceFluxComponent] using
      affinePullback_piolaFlux J v (ne_of_gt hpos) qref j
  · exact affinePullback_piolaPressure J v (ne_of_gt hpos) pref

theorem finite_patch_piola_weak_divergence_eq
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det)
    (qref : Cell → Fin 2 → R2PolyR) (pref : Cell → R2PolyR) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
            (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c)) (qref c))) *
          MvPolynomial.eval (fun j : Fin 2 => y j)
            (piolaPressure (J c) (v c) (ne_of_gt (hpos c)) (pref c)) ∂volume)
      = ∑ c : Cell,
          ∫ x in referenceTriangleSetFin,
            MvPolynomial.eval (fun j : Fin 2 => x j) (divVec (qref c)) *
              MvPolynomial.eval (fun j : Fin 2 => x j) (pref c) ∂volume := by
  apply Finset.sum_congr rfl
  intro c hc
  exact piola_weak_divergence_transport_eq (J c) (v c) (hpos c) (qref c) (pref c)

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.piola_weak_divergence_eq
#print axioms HOFVM.PFRTTri.piola_weak_divergence_transport_eq
#print axioms HOFVM.PFRTTri.finite_patch_piola_weak_divergence_eq
#print axioms HOFVM.PFRTTri.eval_piolaFlux
#print axioms HOFVM.PFRTTri.eval_piolaPressure
