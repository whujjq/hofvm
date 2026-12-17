/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicMesh
import HOFVM.PFRTTri.ReferenceAffineTaylorApprox
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Scaling estimates for recursive dyadic cells

The Jacobian of a depth-`n` cell is a scalar matrix `sign * (1/2)^n I`.
This file records the induced derivative bound for scalar affine pullbacks.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

lemma affineMapFin_scalar_apply (h : ℝ) (v x : Fin 2 → ℝ) :
    affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v x = v + h • x := by
  simp [affineMapFin]

lemma iteratedFDeriv_affineMapFin_scalar
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    (v x : Fin 2 → ℝ) (h : ℝ) :
    iteratedFDeriv ℝ n
      (fun z : Fin 2 → ℝ => u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v z)) x
      = h ^ n • iteratedFDeriv ℝ n u (v + h • x) := by
  have hmap : (fun z : Fin 2 → ℝ =>
      u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v z))
      = fun z : Fin 2 → ℝ => u (v + h • z) := by
    funext z
    rw [affineMapFin_scalar_apply]
  rw [hmap]
  let g : (Fin 2 → ℝ) → ℝ := fun w => u (v + w)
  have hg : ContDiff ℝ n g := by
    unfold g
    exact hu.comp (by fun_prop : ContDiff ℝ n (fun w : Fin 2 → ℝ => v + w))
  have h1 : iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => g (h • z)) x =
      h ^ n • iteratedFDeriv ℝ n g (h • x) := by
    have hcomp := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (f := g) (a := h) (i := n) hg
    simpa using congrFun hcomp x
  have h1' : iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => u (v + h • z)) x =
      h ^ n • iteratedFDeriv ℝ n u (v + h • x) := by
    have htrans : iteratedFDeriv ℝ n g (h • x) =
        iteratedFDeriv ℝ n u (v + h • x) := by
      simpa [g] using
        (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := u) (n := n)
          (a := v) (x := h • x))
    simpa [g] using h1.trans (by rw [htrans])
  exact h1'

lemma norm_iteratedFDeriv_affineMapFin_scalar_le
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M : ℝ} (hM : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (v x : Fin 2 → ℝ) (h : ℝ) :
    ‖iteratedFDeriv ℝ n
      (fun z : Fin 2 → ℝ => u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v z)) x‖
      ≤ |h| ^ n * M := by
  rw [iteratedFDeriv_affineMapFin_scalar u n hu v x h, norm_smul,
    Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_left (hM (v + h • x)) (pow_nonneg (abs_nonneg h) n)

lemma abs_dyadicSign : ∀ (n : ℕ) (c : Fin n → Fin 4),
    |dyadicSign n c| = 1
  | 0, _ => by simp [dyadicSign]
  | n + 1, c => by
      rw [dyadicSign, abs_mul, abs_dyadicSign n (Fin.tail c)]
      by_cases h : c 0 = 3 <;> simp [h]

lemma dyadicMap_eq_scalar (n : ℕ) (c : Fin n → Fin 4) :
    dyadicMap n c =
      affineMapFin ((dyadicSign n c * (1 / 2) ^ n) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) (dyadicV n c) := by
  unfold dyadicMap
  rw [dyadicJ_eq]

lemma norm_iteratedFDeriv_dyadicMap_pullback_le
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M : ℝ} (hM : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (d : ℕ) (c : Fin d → Fin 4) (x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => u (dyadicMap d c z)) x‖
      ≤ ((1 / 2) ^ d) ^ n * M := by
  rw [dyadicMap_eq_scalar]
  have h := norm_iteratedFDeriv_affineMapFin_scalar_le u n hu hM
    (dyadicV d c) x (dyadicSign d c * (1 / 2) ^ d)
  have habs : |dyadicSign d c * (1 / 2) ^ d| = (1 / 2) ^ d := by
    rw [abs_mul, abs_dyadicSign, one_mul]
    exact abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d)
  rw [habs] at h
  simpa [inv_pow, pow_mul, div_eq_mul_inv] using h

lemma contDiff_affineMapFin (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    {n : ℕ} : ContDiff ℝ n (affineMapFin J v) := by
  unfold affineMapFin
  exact contDiff_const.add
    ((Matrix.toLin' J).toContinuousLinearMap.contDiff)

lemma contDiff_dyadicMap (n : ℕ) (c : Fin n → Fin 4) :
    ContDiff ℝ 2 (dyadicMap n c) := by
  have h : dyadicMap n c =
      affineMapFin (dyadicJ n c) (dyadicV n c) := rfl
  rw [h]
  exact contDiff_affineMapFin _ _

lemma norm_iteratedFDeriv_affineMapFin_scalar_le_on
    {S : Set (Fin 2 → ℝ)}
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M : ℝ} (hM : ∀ y ∈ S, ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (v x : Fin 2 → ℝ) (h : ℝ) (hxS : v + h • x ∈ S) :
    ‖iteratedFDeriv ℝ n
      (fun z : Fin 2 → ℝ => u (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v z)) x‖
      ≤ |h| ^ n * M := by
  rw [iteratedFDeriv_affineMapFin_scalar u n hu v x h, norm_smul,
    Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_left (hM (v + h • x) hxS)
    (pow_nonneg (abs_nonneg h) n)

lemma norm_iteratedFDeriv_dyadicMap_pullback_le_on
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M : ℝ} (hM : ∀ y ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (d : ℕ) (c : Fin d → Fin 4) {x : Fin 2 → ℝ}
    (hx : x ∈ referenceTriangleSetFin) :
    ‖iteratedFDeriv ℝ n (fun z : Fin 2 → ℝ => u (dyadicMap d c z)) x‖
      ≤ ((1 / 2) ^ d) ^ n * M := by
  rw [dyadicMap_eq_scalar]
  have hmem : dyadicV d c + (dyadicSign d c * (1 / 2) ^ d) • x ∈
      referenceTriangleSetFin := by
    have hF : dyadicMap d c x =
        dyadicV d c + (dyadicSign d c * (1 / 2) ^ d) • x := by
      rw [dyadicMap_eq_scalar, affineMapFin_scalar_apply]
    rw [← hF]
    exact dyadicCellSet_subset d c ⟨x, hx, rfl⟩
  have h := norm_iteratedFDeriv_affineMapFin_scalar_le_on u n hu hM
    (dyadicV d c) x (dyadicSign d c * (1 / 2) ^ d) hmem
  rw [abs_mul, abs_dyadicSign, one_mul] at h
  simpa [inv_pow] using h

lemma exists_norm_iteratedFDeriv_bound_on_referenceTriangle
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u) :
    ∃ M : ℝ, ∀ y ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ n u y‖ ≤ M := by
  exact referenceTriangleSetFin_isCompact.exists_bound_of_continuousOn
    hu.continuous_iteratedFDeriv'.continuousOn

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.norm_iteratedFDeriv_dyadicMap_pullback_le
