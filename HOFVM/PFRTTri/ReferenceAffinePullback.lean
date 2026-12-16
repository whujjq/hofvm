/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineChange
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Affine pullback of scalar polynomials

The affine change of variables on scalar polynomials is the substitution
`y ↦ v + J x`.  Its evaluation is the expected affine-composed evaluation.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

noncomputable def affinePullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (p : R2PolyR) : R2PolyR :=
  MvPolynomial.aeval
    (fun i : Fin 2 =>
      MvPolynomial.C (v i) +
        ∑ j : Fin 2, MvPolynomial.C (J i j) * MvPolynomial.X j) p

theorem eval_affinePullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v x : Fin 2 → ℝ) (p : R2PolyR) :
    MvPolynomial.eval (fun j : Fin 2 => x j) (affinePullback J v p) =
      MvPolynomial.eval
        (fun i : Fin 2 => v i + ∑ j : Fin 2, J i j * x j) p := by
  unfold affinePullback
  let φ : R2PolyR →+* ℝ :=
    (MvPolynomial.eval (fun j : Fin 2 => x j)).comp
      (MvPolynomial.aeval
        (fun i : Fin 2 =>
          MvPolynomial.C (v i) +
            ∑ j : Fin 2, MvPolynomial.C (J i j) * MvPolynomial.X j)).toRingHom
  let ψ : R2PolyR →+* ℝ :=
    MvPolynomial.eval
      (fun i : Fin 2 => v i + ∑ j : Fin 2, J i j * x j)
  change φ p = ψ p
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [φ, ψ, MvPolynomial.eval_C]
  · intro i
    simp [φ, ψ, MvPolynomial.aeval_X, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      MvPolynomial.eval_sum]

theorem affineMapFin_surjective
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0) :
    Function.Surjective (affineMapFin J v) := by
  intro y
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' J
  have hLinj : Function.Injective L := by
    intro x z h
    have h' : J.mulVec x = J.mulVec z := by
      simpa [L, Matrix.toLin'_apply] using h
    exact Matrix.mulVec_injective_of_det_ne_zero hdet h'
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L)).mp hLinj
  obtain ⟨x, hx⟩ := hLsurj (y - v)
  refine ⟨x, ?_⟩
  simp [affineMapFin, L, hx]

theorem affinePullback_injective
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0) :
    Function.Injective (affinePullback J v) := by
  intro p q hpq
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := affineMapFin_surjective J v hdet y
  have hx := congrArg
    (MvPolynomial.eval (fun j : Fin 2 => x j)) hpq
  simp only [eval_affinePullback] at hx
  have hcoord : (v + J.mulVec x) =
      (fun i : Fin 2 => v i + ∑ j : Fin 2, J i j * x j) := by
    funext i
    simp [Matrix.mulVec, Fin.sum_univ_two]
  rw [show affineMapFin J v x = v + J.mulVec x by
    simp [affineMapFin, Matrix.toLin'_apply]]
  rw [hcoord]
  exact hx

theorem affinePullback_comp
    (J1 : Matrix (Fin 2) (Fin 2) ℝ) (v1 : Fin 2 → ℝ)
    (J2 : Matrix (Fin 2) (Fin 2) ℝ) (v2 : Fin 2 → ℝ) (p : R2PolyR) :
    affinePullback J1 v1 (affinePullback J2 v2 p) =
      affinePullback (J2 * J1) (v2 + J2.mulVec v1) p := by
  apply MvPolynomial.funext
  intro x
  rw [eval_affinePullback, eval_affinePullback, eval_affinePullback]
  have hfun :
      (fun i : Fin 2 =>
        v2 i + ∑ j : Fin 2, J2 i j * (v1 j + ∑ j₁ : Fin 2, J1 j j₁ * x j₁)) =
      (fun i : Fin 2 =>
        (v2 + J2.mulVec v1) i + ∑ j : Fin 2, (J2 * J1) i j * x j) := by
    funext i
    simp [Matrix.mulVec_add, Matrix.mulVec, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  rw [hfun]

theorem affinePullback_id (p : R2PolyR) :
    affinePullback (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 p = p := by
  apply MvPolynomial.funext
  intro x
  rw [eval_affinePullback]
  have hx : (fun i : Fin 2 => (0 : Fin 2 → ℝ) i + ∑ j : Fin 2,
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * x j) = x := by
    funext i
    simp [Matrix.one_apply, Fin.sum_univ_two]
  rw [hx]

theorem affinePullback_surjective
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0) :
    Function.Surjective (affinePullback J v) := by
  intro p
  refine ⟨affinePullback (J⁻¹) (-((J⁻¹).mulVec v)) p, ?_⟩
  rw [affinePullback_comp]
  have hdetu : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet
  have hmul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hdetu
  have htrans : -((J⁻¹).mulVec v) + (J⁻¹).mulVec v = 0 := by
    simp
  rw [hmul, htrans, affinePullback_id]

theorem affinePullback_bijective
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0) :
    Function.Bijective (affinePullback J v) :=
  ⟨affinePullback_injective J v hdet, affinePullback_surjective J v hdet⟩

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.eval_affinePullback
#print axioms HOFVM.PFRTTri.affinePullback_injective
#print axioms HOFVM.PFRTTri.affinePullback_comp
#print axioms HOFVM.PFRTTri.affinePullback_surjective
#print axioms HOFVM.PFRTTri.affinePullback_bijective
