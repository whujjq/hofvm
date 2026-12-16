/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineTaylorApprox
import HOFVM.PFRTTri.ReferenceMatrixNorm

/-!
# First-order Taylor approximation of a Piola-transformed RT1 flux

The physical L2 error of the Piola-transformed reference `RT_1` Taylor field is
controlled by the reference Taylor error and the Frobenius norm of the affine
Jacobian.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def piolaSmoothFlux
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (u0 u1 : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  (J.det)⁻¹ *
    (J.mulVec (fun l : Fin 2 =>
      if l = 0 then u0 (Function.invFun (affineMapFin J v) y)
      else u1 (Function.invFun (affineMapFin J v) y))) j

noncomputable def rt1FieldComponent (v : Fin 8 → ℝ) (j : Fin 2) : R2PolyR :=
  if j = 0 then (rt1Field v).1 else (rt1Field v).2

theorem affineImage_RT1_taylor_L2_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 h : ℝ} (hh : 0 ≤ h)
    (hM0 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 u0 x‖ ≤ M0)
    (hM1 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 u1 x‖ ≤ M1)
    (hdiam : ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      ∑ j : Fin 2,
        (piolaSmoothFlux J v u0 u1 y j -
          MvPolynomial.eval (fun i : Fin 2 => y i)
            (piolaFlux J v hdet
              (rt1FieldComponent (referenceP1TaylorCoeffR u0 u1)) j)) ^ 2
        ∂volume)
      ≤ |J.det| * (1 / J.det ^ 2) * matrixNormSq2 J *
        ((M0 * h ^ 2 / (2 : ℝ)) ^ 2
          + (M1 * h ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2) := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := affineMapFin J v
  let c := referenceP1TaylorCoeffR u0 u1
  let qref := rt1FieldComponent c
  let qphys := piolaFlux J v hdet qref
  let d0 : (Fin 2 → ℝ) → ℝ := fun x =>
    u0 x - MvPolynomial.eval (fun i : Fin 2 => x i) (rt1Field c).1
  let d1 : (Fin 2 → ℝ) → ℝ := fun x =>
    u1 x - MvPolynomial.eval (fun i : Fin 2 => x i) (rt1Field c).2
  let E : (Fin 2 → ℝ) → ℝ := fun x =>
    ∑ j : Fin 2, (J j 0 * d0 x + J j 1 * d1 x) ^ 2
  have hleft : ∀ x : Fin 2 → ℝ, Function.invFun F (F x) = x := by
    intro x
    exact Function.leftInverse_invFun (affineMapFin_injective J v hdet) x
  have hcov := affine_change_of_variables J v hdet
    (fun y : Fin 2 → ℝ => ∑ j : Fin 2,
      (piolaSmoothFlux J v u0 u1 y j -
        MvPolynomial.eval (fun i : Fin 2 => y i) (qphys j)) ^ 2)
  rw [hcov]
  have hpoint : ∀ x : Fin 2 → ℝ,
      (∑ j : Fin 2,
        (piolaSmoothFlux J v u0 u1 (F x) j -
          MvPolynomial.eval (fun i : Fin 2 => F x i) (qphys j)) ^ 2)
      = (J.det)⁻¹ ^ 2 * E x := by
    intro x
    have hq : ∀ j : Fin 2,
        MvPolynomial.eval (fun i : Fin 2 => F x i) (qphys j) =
          (J.det)⁻¹ * ∑ l : Fin 2,
            J j l * MvPolynomial.eval (fun i : Fin 2 => x i) (qref l) := by
      intro j
      simpa [qphys, qref, F] using eval_piolaFlux J v x hdet qref j
    have hqeval : ∀ l : Fin 2,
        MvPolynomial.eval (fun i : Fin 2 => x i) (qref l) =
          if l = 0 then MvPolynomial.eval (fun i : Fin 2 => x i) (rt1Field c).1
          else MvPolynomial.eval (fun i : Fin 2 => x i) (rt1Field c).2 := by
      intro l
      fin_cases l <;> simp [qref, rt1FieldComponent]
    have hs : ∀ j : Fin 2,
        piolaSmoothFlux J v u0 u1 (F x) j =
          (J.det)⁻¹ * ∑ l : Fin 2,
            J j l * (if l = 0 then u0 x else u1 x) := by
      intro j
      simp [piolaSmoothFlux, F, hleft x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hterm : ∀ j : Fin 2,
        piolaSmoothFlux J v u0 u1 (F x) j -
          MvPolynomial.eval (fun i : Fin 2 => F x i) (qphys j)
        = (J.det)⁻¹ * (J j 0 * d0 x + J j 1 * d1 x) := by
      intro j
      rw [hs j, hq j]
      simp only [Fin.sum_univ_two]
      rw [hqeval 0, hqeval 1]
      simp [d0, d1]
      ring
    calc
      (∑ j : Fin 2,
        (piolaSmoothFlux J v u0 u1 (F x) j -
          MvPolynomial.eval (fun i : Fin 2 => F x i) (qphys j)) ^ 2)
          = ∑ j : Fin 2,
              ((J.det)⁻¹ * (J j 0 * d0 x + J j 1 * d1 x)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hterm j]
      _ = (J.det)⁻¹ ^ 2 * E x := by
        dsimp [E]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hmat : ∀ d0v d1v : ℝ,
      (J 0 0 * d0v + J 0 1 * d1v) ^ 2 +
        (J 1 0 * d0v + J 1 1 * d1v) ^ 2
      ≤ matrixNormSq2 J * (d0v ^ 2 + d1v ^ 2) := by
    intro d0v d1v
    let dv : Fin 2 → ℝ := fun i => if i = 0 then d0v else d1v
    have h := matrixNormSq2_mulVec_sq_le J dv
    simpa [dv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hcong : ∀ x ∈ referenceTriangleSetFin,
      |J.det| •
        (∑ j : Fin 2,
          (piolaSmoothFlux J v u0 u1 (F x) j -
            MvPolynomial.eval (fun i : Fin 2 => F x i) (qphys j)) ^ 2)
        = |J.det| * ((J.det)⁻¹ ^ 2 * E x) := by
    intro x hx
    rw [hpoint x]
    simp [smul_eq_mul]
  have hInt : (∫ x in referenceTriangleSetFin,
      |J.det| •
        (∑ j : Fin 2,
          (piolaSmoothFlux J v u0 u1 (F x) j -
            MvPolynomial.eval (fun i : Fin 2 => F x i) (qphys j)) ^ 2) ∂volume)
      = ∫ x in referenceTriangleSetFin,
          |J.det| * ((J.det)⁻¹ ^ 2 * E x) ∂volume := by
    exact setIntegral_congr_fun referenceTriangleSetFin_measurable hcong
  rw [hInt]
  have hcont_eval0 : Continuous (fun x : Fin 2 → ℝ =>
      MvPolynomial.eval (fun i : Fin 2 => x i) (rt1Field c).1) := by
    simpa using MvPolynomial.continuous_eval (p := (rt1Field c).1)
  have hcont_eval1 : Continuous (fun x : Fin 2 → ℝ =>
      MvPolynomial.eval (fun i : Fin 2 => x i) (rt1Field c).2) := by
    simpa using MvPolynomial.continuous_eval (p := (rt1Field c).2)
  have hcont_d0 : Continuous d0 := hu0.continuous.sub hcont_eval0
  have hcont_d1 : Continuous d1 := hu1.continuous.sub hcont_eval1
  have hcontE : Continuous E := by
    dsimp [E]
    fun_prop
  have hcontRHS : Continuous (fun x : Fin 2 → ℝ =>
      matrixNormSq2 J * (d0 x ^ 2 + d1 x ^ 2)) := by
    fun_prop
  have hintE : IntegrableOn E referenceTriangleSetFin volume :=
    hcontE.continuousOn.integrableOn_compact referenceTriangleSetFin_isCompact
  have hintRHS : IntegrableOn
      (fun x : Fin 2 → ℝ => matrixNormSq2 J * (d0 x ^ 2 + d1 x ^ 2))
      referenceTriangleSetFin volume :=
    hcontRHS.continuousOn.integrableOn_compact referenceTriangleSetFin_isCompact
  have hmono : ∀ x ∈ referenceTriangleSetFin,
      E x ≤ matrixNormSq2 J * (d0 x ^ 2 + d1 x ^ 2) := by
    intro x hx
    have h := hmat (d0 x) (d1 x)
    simpa [E] using h
  have hset : (∫ x in referenceTriangleSetFin, E x ∂volume)
      ≤ ∫ x in referenceTriangleSetFin,
          matrixNormSq2 J * (d0 x ^ 2 + d1 x ^ 2) ∂volume :=
    setIntegral_mono_on (s := referenceTriangleSetFin) (f := E)
      (g := fun x : Fin 2 → ℝ => matrixNormSq2 J * (d0 x ^ 2 + d1 x ^ 2))
      (hf := hintE) (hg := hintRHS) referenceTriangleSetFin_measurable hmono
  have hcoef : 0 ≤ |J.det| * (1 / J.det ^ 2) := by
    positivity
  have hMN : 0 ≤ matrixNormSq2 J := by
    dsimp [matrixNormSq2]
    positivity
  have hconst : (∫ x in referenceTriangleSetFin,
      |J.det| * ((J.det)⁻¹ ^ 2 * E x) ∂volume)
      = |J.det| * (1 / J.det ^ 2) *
          (∫ x in referenceTriangleSetFin, E x ∂volume) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun referenceTriangleSetFin_measurable
    intro x hx
    field_simp [hdet]
  rw [hconst]
  have hboundRef := referenceP1_taylor_L2_le u0 u1 hu0 hu1 hh hM0 hM1 hdiam
  have hdint : (∫ x in referenceTriangleSetFin, d0 x ^ 2 + d1 x ^ 2 ∂volume)
      ≤ ((M0 * h ^ 2 / (2 : ℝ)) ^ 2
        + (M1 * h ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2) := by
    simpa [d0, d1, c] using hboundRef
  calc
    |J.det| * (1 / J.det ^ 2) * (∫ x in referenceTriangleSetFin, E x ∂volume)
        ≤ |J.det| * (1 / J.det ^ 2) *
          (∫ x in referenceTriangleSetFin,
            matrixNormSq2 J * (d0 x ^ 2 + d1 x ^ 2) ∂volume) := by
          exact mul_le_mul_of_nonneg_left hset hcoef
    _ = |J.det| * (1 / J.det ^ 2) * matrixNormSq2 J *
          (∫ x in referenceTriangleSetFin, d0 x ^ 2 + d1 x ^ 2 ∂volume) := by
          rw [integral_const_mul]
          ring
    _ ≤ |J.det| * (1 / J.det ^ 2) * matrixNormSq2 J *
          (((M0 * h ^ 2 / (2 : ℝ)) ^ 2
            + (M1 * h ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2)) := by
          exact mul_le_mul_of_nonneg_left hdint (mul_nonneg hcoef hMN)
    _ = |J.det| * (1 / J.det ^ 2) * matrixNormSq2 J *
          ((M0 * h ^ 2 / (2 : ℝ)) ^ 2
            + (M1 * h ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2) := by ring

theorem affineImage_RT1_taylor_L2_le_simplified
    (u0 u1 : (Fin 2 → ℝ) → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0)
    (hu0 : ContDiff ℝ 2 u0) (hu1 : ContDiff ℝ 2 u1)
    {M0 M1 h : ℝ} (hh : 0 ≤ h)
    (hM0 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 u0 x‖ ≤ M0)
    (hM1 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 2 u1 x‖ ≤ M1)
    (hdiam : ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      ∑ j : Fin 2,
        (piolaSmoothFlux J v u0 u1 y j -
          MvPolynomial.eval (fun i : Fin 2 => y i)
            (piolaFlux J v hdet
              (rt1FieldComponent (referenceP1TaylorCoeffR u0 u1)) j)) ^ 2
        ∂volume)
      ≤ (matrixNormSq2 J / |J.det|) *
        ((M0 * h ^ 2 / (2 : ℝ)) ^ 2
          + (M1 * h ^ 2 / (2 : ℝ)) ^ 2) * (1 / 2) := by
  refine le_trans (affineImage_RT1_taylor_L2_le u0 u1 J v hdet hu0 hu1 hh hM0 hM1 hdiam) ?_
  rw [abs_mul_one_div_sq_eq_one_div_abs J.det hdet]
  exact le_of_eq (by ring)


end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.affineImage_RT1_taylor_L2_le
#print axioms HOFVM.PFRTTri.affineImage_RT1_taylor_L2_le_simplified
