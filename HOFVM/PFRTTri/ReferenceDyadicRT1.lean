/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDyadicGlobalP1
import HOFVM.PFRTTri.ReferenceTranslatedScaling
import HOFVM.PFRTTri.ReferenceSquareRT1Error

/-!
# Scalar-flux helpers for dyadic RT1 convergence
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

lemma norm_iteratedFDeriv_translatedReferenceField_abs_le
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M : ℝ} (hM : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (v x : Fin 2 → ℝ) (h : ℝ) :
    ‖iteratedFDeriv ℝ n (translatedReferenceField v h u) x‖
      ≤ |h| ^ (n + 1) * M := by
  rw [iteratedFDeriv_translatedReferenceField u n hu v h x]
  rw [norm_smul, Real.norm_eq_abs]
  have habs : |h * h ^ n| = |h| ^ (n + 1) := by
    rw [abs_mul, abs_pow, pow_succ']
  rw [habs]
  exact mul_le_mul_of_nonneg_left (hM (v + h • x))
    (pow_nonneg (abs_nonneg h) _)

lemma norm_iteratedFDeriv_translatedReferenceField_abs_le_on
    (u : (Fin 2 → ℝ) → ℝ) (n : ℕ) (hu : ContDiff ℝ n u)
    {M : ℝ} (hM : ∀ y ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ n u y‖ ≤ M)
    (v x : Fin 2 → ℝ) (h : ℝ)
    (hx : v + h • x ∈ referenceTriangleSetFin) :
    ‖iteratedFDeriv ℝ n (translatedReferenceField v h u) x‖
      ≤ |h| ^ (n + 1) * M := by
  rw [iteratedFDeriv_translatedReferenceField u n hu v h x]
  rw [norm_smul, Real.norm_eq_abs]
  have habs : |h * h ^ n| = |h| ^ (n + 1) := by
    rw [abs_mul, abs_pow, pow_succ']
  rw [habs]
  exact mul_le_mul_of_nonneg_left (hM (v + h • x) hx)
    (pow_nonneg (abs_nonneg h) _)


lemma scalarMatrix_det_ne_zero (h : ℝ) (hh : h ≠ 0) :
    (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  simpa [Fintype.card_fin] using pow_ne_zero 2 hh

lemma piolaSmoothFlux_scalar_translatedReferenceField
    (h : ℝ) (hh : h ≠ 0) (v x : Fin 2 → ℝ)
    (u0 u1 : (Fin 2 → ℝ) → ℝ) (j : Fin 2) :
    piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
      (translatedReferenceField v h u0) (translatedReferenceField v h u1)
      (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v x) j
      = if j = 0 then u0 (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v x)
        else u1 (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v x) := by
  have hinj := affineMapFin_injective (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
    (scalarMatrix_det_ne_zero h hh)
  have hinv : Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v)
      (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v x) = x := by
    simpa using Function.leftInverse_invFun hinj x
  unfold piolaSmoothFlux
  rw [hinv, affineMapFin_scalar_apply]
  have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    simp [Fintype.card_fin]
  rw [hdet]
  fin_cases j <;> simp [translatedReferenceField, Matrix.mulVec, Matrix.one_apply]
  · field_simp [hh]
  · field_simp [hh]
lemma affineMapFin_scalar_invFun (h : ℝ) (hh : h ≠ 0)
    (v y : Fin 2 → ℝ) :
    Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y
      = h⁻¹ • (y - v) := by
  have hinj := affineMapFin_injective (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v (scalarMatrix_det_ne_zero h hh)
  have hleft := Function.leftInverse_invFun hinj (h⁻¹ • (y - v))
  have hF : affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
      (h⁻¹ • (y - v)) = y := by
    rw [affineMapFin_scalar_apply]
    simp [smul_sub, smul_smul, hh]
  rw [hF] at hleft
  exact hleft

lemma continuous_piolaSmoothFlux_scalar
    (h : ℝ) (hh : h ≠ 0) (v : Fin 2 → ℝ)
    (U0 U1 : (Fin 2 → ℝ) → ℝ) (hU0 : Continuous U0) (hU1 : Continuous U1)
    (j : Fin 2) :
    Continuous (fun y : Fin 2 → ℝ =>
      piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v U0 U1 y j) := by
  have hinv : (fun y : Fin 2 → ℝ =>
      Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y)
      = fun y : Fin 2 → ℝ => h⁻¹ • (y - v) := by
    funext y
    exact affineMapFin_scalar_invFun h hh v y
  have hinv_cont : Continuous (fun y : Fin 2 → ℝ =>
      Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y) := by
    rw [hinv]
    fun_prop
  have h0 : Continuous (fun y : Fin 2 → ℝ =>
      U0 (Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y)) :=
    hU0.comp hinv_cont
  have h1 : Continuous (fun y : Fin 2 → ℝ =>
      U1 (Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y)) :=
    hU1.comp hinv_cont
  have hformula : ∀ y : Fin 2 → ℝ,
      piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v U0 U1 y j
        = h⁻¹ * (if j = 0 then
            U0 (Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y)
          else
            U1 (Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y)) := by
    intro y
    unfold piolaSmoothFlux
    have hdet : (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = h ^ 2 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      simp [Fintype.card_fin]
    rw [hdet]
    fin_cases j <;> simp [Matrix.mulVec, Matrix.one_apply] <;> field_simp [hh]
  have hcont : Continuous (fun y : Fin 2 → ℝ =>
      h⁻¹ * (if j = 0 then
        U0 (Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y)
      else
        U1 (Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y))) := by
    by_cases hj : j = 0
    · simpa [hj] using h0.const_mul h⁻¹
    · simpa [hj] using h1.const_mul h⁻¹
  have hfun : (fun y : Fin 2 → ℝ =>
      piolaSmoothFlux (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v U0 U1 y j) =
      fun y => h⁻¹ * (if j = 0 then
        U0 (Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y)
      else
        U1 (Function.invFun (affineMapFin (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v) y)) := by
    funext y
    exact hformula y
  rw [hfun]
  exact hcont

lemma continuous_rt1TaylorErrorFunction_scalar
    (h : ℝ) (hh : h ≠ 0) (v : Fin 2 → ℝ)
    (U0 U1 : (Fin 2 → ℝ) → ℝ) (hU0 : Continuous U0) (hU1 : Continuous U1) :
    Continuous (rt1TaylorErrorFunction
      (h • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
      (scalarMatrix_det_ne_zero h hh) U0 U1) := by
  apply continuous_rt1TaylorErrorFunction
  intro j
  exact continuous_piolaSmoothFlux_scalar h hh v U0 U1 hU0 hU1 j

lemma dyadicSign_ne_zero (n : ℕ) (c : Fin n → Fin 4) :
    dyadicSign n c ≠ 0 := by
  intro h
  have := abs_dyadicSign n c
  rw [h, abs_zero] at this
  norm_num at this

lemma dyadicCellScale_ne_zero (d : ℕ) (c : Fin d → Fin 4) :
    dyadicSign d c * (1 / 2) ^ d ≠ 0 := by
  exact mul_ne_zero (dyadicSign_ne_zero d c)
    (pow_ne_zero _ (by norm_num : (1 / 2 : ℝ) ≠ 0))

lemma abs_dyadicCellScale (d : ℕ) (c : Fin d → Fin 4) :
    |dyadicSign d c * (1 / 2) ^ d| = (1 / 2) ^ d := by
  rw [abs_mul, abs_dyadicSign, one_mul]
  exact abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d)

theorem dyadic_RT1_flux_sum_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u0 y‖ ≤ M0)
    (hM1 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u1 y‖ ≤ M1)
    (d : ℕ) :
    (∑ c : Fin d → Fin 4,
      ∫ y in dyadicMap d c '' referenceTriangleSetFin,
        rt1TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
          (dyadicJ_det_ne_zero d c)
          (translatedReferenceField (dyadicV d c)
            (dyadicSign d c * (1 / 2) ^ d) u0)
          (translatedReferenceField (dyadicV d c)
            (dyadicSign d c * (1 / 2) ^ d) u1) y ∂volume)
    ≤ ∑ c : Fin d → Fin 4,
        (matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det|) *
          (((((1 / 2) ^ d) ^ 3 * M0) * 1 ^ 2 / (2 : ℝ)) ^ 2
            + ((((1 / 2) ^ d) ^ 3 * M1) * 1 ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2) := by
  apply Finset.sum_le_sum
  intro c hc
  have hscale := dyadicCellScale_ne_zero d c
  have hU0 : ContDiff ℝ 2 (translatedReferenceField (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d) u0) :=
    contDiff_translatedReferenceField hu0 (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d)
  have hU1 : ContDiff ℝ 2 (translatedReferenceField (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d) u1) :=
    contDiff_translatedReferenceField hu1 (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d)
  have hh0 : (0 : ℝ) ≤ 1 := by norm_num
  have hbound := affineImage_RT1_taylor_L2_le_simplified
    (translatedReferenceField (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d) u0)
    (translatedReferenceField (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d) u1)
    (dyadicJ d c) (dyadicV d c) (dyadicJ_det_ne_zero d c)
    hU0 hU1 (hh := hh0)
    (hM0 := fun x hx => by
      have hmem : dyadicV d c + (dyadicSign d c * (1 / 2) ^ d) • x ∈
          referenceTriangleSetFin := by
        have hF : dyadicMap d c x =
            dyadicV d c + (dyadicSign d c * (1 / 2) ^ d) • x := by
          rw [dyadicMap_eq_scalar, affineMapFin_scalar_apply]
        rw [← hF]
        exact dyadicCellSet_subset d c ⟨x, hx, rfl⟩
      have h := norm_iteratedFDeriv_translatedReferenceField_abs_le_on
        u0 2 hu0 hM0 (dyadicV d c) x
        (dyadicSign d c * (1 / 2) ^ d) hmem
      rw [abs_dyadicCellScale] at h
      simpa using h)
    (hM1 := fun x hx => by
      have hmem : dyadicV d c + (dyadicSign d c * (1 / 2) ^ d) • x ∈
          referenceTriangleSetFin := by
        have hF : dyadicMap d c x =
            dyadicV d c + (dyadicSign d c * (1 / 2) ^ d) • x := by
          rw [dyadicMap_eq_scalar, affineMapFin_scalar_apply]
        rw [← hF]
        exact dyadicCellSet_subset d c ⟨x, hx, rfl⟩
      have h := norm_iteratedFDeriv_translatedReferenceField_abs_le_on
        u1 2 hu1 hM1 (dyadicV d c) x
        (dyadicSign d c * (1 / 2) ^ d) hmem
      rw [abs_dyadicCellScale] at h
      simpa using h)
    (hdiam := fun x hx => by
      simpa using referenceTriangleSetFin_norm_le_one x hx)
  simpa [rt1TaylorErrorFunction, dyadicMap] using hbound

lemma continuous_rt1TaylorErrorFunction_dyadic
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    (d : ℕ) (c : Fin d → Fin 4) :
    Continuous (rt1TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
      (dyadicJ_det_ne_zero d c)
      (translatedReferenceField (dyadicV d c)
        (dyadicSign d c * (1 / 2) ^ d) u0)
      (translatedReferenceField (dyadicV d c)
        (dyadicSign d c * (1 / 2) ^ d) u1)) := by
  apply continuous_rt1TaylorErrorFunction
  intro j
  have hscale := dyadicCellScale_ne_zero d c
  have hJ := dyadicJ_eq d c
  have hc0 : Continuous (translatedReferenceField (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d) u0) :=
    (contDiff_translatedReferenceField hu0 (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d)).continuous
  have hc1 : Continuous (translatedReferenceField (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d) u1) :=
    (contDiff_translatedReferenceField hu1 (dyadicV d c)
      (dyadicSign d c * (1 / 2) ^ d)).continuous
  rw [hJ]
  exact continuous_piolaSmoothFlux_scalar
    (dyadicSign d c * (1 / 2) ^ d) hscale (dyadicV d c)
    _ _ hc0 hc1 j

noncomputable def dyadicRT1RefField
    (u : (Fin 2 → ℝ) → ℝ) (d : ℕ) (c : Fin d → Fin 4) :
    (Fin 2 → ℝ) → ℝ :=
  translatedReferenceField (dyadicV d c) (dyadicSign d c * (1 / 2) ^ d) u

noncomputable def dyadicRT1GlobalError
    (u0 u1 : (Fin 2 → ℝ) → ℝ) (d : ℕ) : (Fin 2 → ℝ) → ℝ :=
  fun y => ∑ c : Fin d → Fin 4,
    (dyadicMap d c '' referenceTriangleSetFin).indicator
      (rt1TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
        (dyadicJ_det_ne_zero d c)
        (dyadicRT1RefField u0 d c) (dyadicRT1RefField u1 d c)) y

theorem dyadicRT1GlobalError_integral_eq_sum
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1) (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicRT1GlobalError u0 u1 d y ∂volume)
      = ∑ c : Fin d → Fin 4,
          ∫ y in dyadicMap d c '' referenceTriangleSetFin,
            (rt1TaylorErrorFunction (dyadicJ d c) (dyadicV d c)
              (dyadicJ_det_ne_zero d c)
              (dyadicRT1RefField u0 d c) (dyadicRT1RefField u1 d c)) y ∂volume := by
  unfold dyadicRT1GlobalError
  apply setIntegral_piecewise_sum_eq_sum
    (hsub := fun c => dyadicCellSet_subset d c)
    (hmeas := fun c => dyadicCellSet_measurable d c)
    (hint := fun c => integrableOn_indicator_dyadicCellSet d c
      (continuous_rt1TaylorErrorFunction_dyadic u0 u1 hu0 hu1 d c))

theorem dyadicRT1GlobalError_integral_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u0 y‖ ≤ M0)
    (hM1 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u1 y‖ ≤ M1)
    (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicRT1GlobalError u0 u1 d y ∂volume)
      ≤ ∑ c : Fin d → Fin 4,
          (matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det|) *
            (((((1 / 2) ^ d) ^ 3 * M0) * 1 ^ 2 / (2 : ℝ)) ^ 2
              + ((((1 / 2) ^ d) ^ 3 * M1) * 1 ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2) := by
  rw [dyadicRT1GlobalError_integral_eq_sum u0 u1 hu0 hu1 d]
  exact dyadic_RT1_flux_sum_le u0 u1 hu0 hu1 hM0 hM1 d

lemma matrixNormSq2_dyadicJ_div_abs_det (d : ℕ) (c : Fin d → Fin 4) :
    matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det| = 2 := by
  have hscale := dyadicCellScale_ne_zero d c
  have hJ := dyadicJ_eq d c
  rw [hJ]
  have hdet_abs :
      |((dyadicSign d c * (1 / 2) ^ d) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det|
        = (dyadicSign d c * (1 / 2) ^ d) ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    have hcard : Fintype.card (Fin 2) = 2 := by simp
    rw [hcard, pow_two]
    exact abs_of_nonneg (mul_self_nonneg _)
  rw [hdet_abs]
  simp [matrixNormSq2]
  have hs := dyadicSign_ne_zero d c
  field_simp [hscale, hs]
  norm_num

theorem dyadicRT1GlobalError_integral_le_closed
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u0 y‖ ≤ M0)
    (hM1 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u1 y‖ ≤ M1)
    (d : ℕ) :
    (∫ y in referenceTriangleSetFin, dyadicRT1GlobalError u0 u1 d y ∂volume)
      ≤ (M0 ^ 2 + M1 ^ 2) / 4 * ((1 / 2) ^ d) ^ 4 := by
  have hbound := dyadicRT1GlobalError_integral_le u0 u1 hu0 hu1 hM0 hM1 d
  have hterm : ∀ c : Fin d → Fin 4,
      (matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det|) *
        (((((1 / 2) ^ d) ^ 3 * M0) * 1 ^ 2 / (2 : ℝ)) ^ 2
          + ((((1 / 2) ^ d) ^ 3 * M1) * 1 ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2)
        = (M0 ^ 2 + M1 ^ 2) / 4 * ((1 / 2) ^ d) ^ 6 := by
    intro c
    rw [matrixNormSq2_dyadicJ_div_abs_det]
    ring
  have hsum : (∑ c : Fin d → Fin 4,
      (matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det|) *
        (((((1 / 2) ^ d) ^ 3 * M0) * 1 ^ 2 / (2 : ℝ)) ^ 2
          + ((((1 / 2) ^ d) ^ 3 * M1) * 1 ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2))
      = (Fintype.card (Fin d → Fin 4) : ℝ) *
          ((M0 ^ 2 + M1 ^ 2) / 4 * ((1 / 2) ^ d) ^ 6) := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin d → Fin 4) : ℝ) = 4 ^ d := by
    simp [Fintype.card_fun]
  calc
    (∫ y in referenceTriangleSetFin, dyadicRT1GlobalError u0 u1 d y ∂volume)
        ≤ ∑ c : Fin d → Fin 4,
          (matrixNormSq2 (dyadicJ d c) / |(dyadicJ d c).det|) *
            (((((1 / 2) ^ d) ^ 3 * M0) * 1 ^ 2 / (2 : ℝ)) ^ 2
              + ((((1 / 2) ^ d) ^ 3 * M1) * 1 ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2) := hbound
    _ = (Fintype.card (Fin d → Fin 4) : ℝ) *
          ((M0 ^ 2 + M1 ^ 2) / 4 * ((1 / 2) ^ d) ^ 6) := hsum
    _ = (M0 ^ 2 + M1 ^ 2) / 4 * ((1 / 2) ^ d) ^ 4 := by
      rw [hcard]
      have hpow : (4 : ℝ) ^ d * ((1 / 2) ^ d) ^ 6 = ((1 / 2) ^ d) ^ 4 := by
        have hd : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2 : ((1 / 2 : ℝ) ^ d) = ((2 : ℝ) ^ d)⁻¹ := by
          rw [div_pow, one_pow, one_div]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, h2]
        field_simp [hd]
        ring
      calc
        (4 : ℝ) ^ d * ((M0 ^ 2 + M1 ^ 2) / 4 * ((1 / 2) ^ d) ^ 6)
            = (M0 ^ 2 + M1 ^ 2) / 4 *
              ((4 : ℝ) ^ d * ((1 / 2) ^ d) ^ 6) := by ring
        _ = (M0 ^ 2 + M1 ^ 2) / 4 * ((1 / 2) ^ d) ^ 4 := by rw [hpow]

theorem dyadicRT1GlobalError_integral_tendsto_zero
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 : ℝ}
    (hM0 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u0 y‖ ≤ M0)
    (hM1 : ∀ y ∈ referenceTriangleSetFin, ‖iteratedFDeriv ℝ 2 u1 y‖ ≤ M1) :
    Filter.Tendsto (fun d => ∫ y in referenceTriangleSetFin,
      dyadicRT1GlobalError u0 u1 d y ∂volume) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun d : ℕ =>
      (M0 ^ 2 + M1 ^ 2) / 4 * ((1 / 2) ^ d) ^ 4) Filter.atTop (nhds 0) := by
    have hbase : |((1 / 2 : ℝ) ^ 4)| < 1 := by norm_num
    have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hbase).const_mul
      ((M0 ^ 2 + M1 ^ 2) / 4)
    have hEq : (fun d : ℕ => (M0 ^ 2 + M1 ^ 2) / 4 * ((1 / 2) ^ d) ^ 4)
        = fun d : ℕ => (M0 ^ 2 + M1 ^ 2) / 4 * ((1 / 2) ^ 4) ^ d := by
      funext d
      congr 1
      rw [← pow_mul, ← pow_mul]
      ring_nf
    rw [hEq]
    simpa using h
  refine squeeze_zero (fun d => ?_)
    (fun d => dyadicRT1GlobalError_integral_le_closed u0 u1 hu0 hu1 hM0 hM1 d) hlim
  exact setIntegral_nonneg referenceTriangleSetFin_measurable
    (fun y hy => by
      unfold dyadicRT1GlobalError
      apply Finset.sum_nonneg
      intro c hc
      by_cases hmem : y ∈ dyadicMap d c '' referenceTriangleSetFin
      · simp [Set.indicator, hmem]
        unfold rt1TaylorErrorFunction
        positivity
      · simp [Set.indicator, hmem])

theorem dyadicRT1GlobalError_integral_tendsto_zero_of_contDiff
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1) :
    Filter.Tendsto (fun d => ∫ y in referenceTriangleSetFin,
      dyadicRT1GlobalError u0 u1 d y ∂volume) Filter.atTop (nhds 0) := by
  obtain ⟨M0, hM0⟩ := exists_norm_iteratedFDeriv_bound_on_referenceTriangle u0 2 hu0
  obtain ⟨M1, hM1⟩ := exists_norm_iteratedFDeriv_bound_on_referenceTriangle u1 2 hu1
  exact dyadicRT1GlobalError_integral_tendsto_zero u0 u1 hu0 hu1 hM0 hM1

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.piolaSmoothFlux_scalar_translatedReferenceField
#print axioms HOFVM.PFRTTri.dyadicRT1GlobalError_integral_tendsto_zero
#print axioms HOFVM.PFRTTri.continuous_rt1TaylorErrorFunction_dyadic
#print axioms HOFVM.PFRTTri.dyadic_RT1_flux_sum_le
#print axioms HOFVM.PFRTTri.continuous_rt1TaylorErrorFunction_scalar
