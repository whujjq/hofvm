/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceTaylorTriangle
import HOFVM.PFRTTri.ReferenceReproductionNorms
import HOFVM.PFRTTri.ReferenceRT1Taylor

/-!
# Second-order Taylor expansion and reference RT2
-/

namespace HOFVM.PFRTTri

open Set
open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def d2at (u : (Fin 2 → ℝ) → ℝ) (x y : Fin 2 → ℝ) : ℝ :=
  iteratedFDeriv ℝ 2 u 0 (fun i : Fin 2 => if i = 0 then x else y)

theorem taylorPolyAt_two_eq_quadratic
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (x : Fin 2 → ℝ) :
    HOFVM.taylorPolyAt u 2 0 x =
      u 0 + fderiv ℝ u 0 x
        + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 u 0
          (fun _ : Fin 2 => x) := by
  unfold HOFVM.taylorPolyAt
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]
  norm_num
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hlin1 : ContDiff ℝ 1 (fun s : ℝ => s • x) := by fun_prop
  have hlin2 : ContDiff ℝ 2 (fun s : ℝ => s • x) := by fun_prop
  have hf1 : ContDiff ℝ 1 (fun s : ℝ => u (s • x)) := hu1.comp hlin1
  have hf2 : ContDiff ℝ 2 (fun s : ℝ => u (s • x)) := hu.comp hlin2
  have hd1 : derivWithin (fun s : ℝ => u (s • x)) (Icc (0 : ℝ) 1) 0 =
      fderiv ℝ u 0 x := by
    rw [← iteratedDerivWithin_one, iteratedDerivWithin_eq_iteratedDeriv (n := 1)
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hf1.contDiffAt (by simp)]
    simpa [iteratedFDeriv_one_apply] using
      HOFVM.iteratedDeriv_line_eq u 0 x 1 0 hu1
  have hd2 : iteratedDerivWithin 2 (fun s : ℝ => u (s • x)) (Icc (0 : ℝ) 1) 0 =
      iteratedFDeriv ℝ 2 u 0 (fun _ : Fin 2 => x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 2)
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hf2.contDiffAt (by simp)]
    simpa using HOFVM.iteratedDeriv_line_eq u 0 x 2 0 hu
  rw [hd1, hd2]

theorem hessian_expand_basis
    (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    iteratedFDeriv ℝ 2 u 0 (fun _ : Fin 2 => x) =
      x 0 * x 0 * d2at u basisVec0 basisVec0
      + x 0 * x 1 * (d2at u basisVec0 basisVec1 + d2at u basisVec1 basisVec0)
      + x 1 * x 1 * d2at u basisVec1 basisVec1 := by
  let F := iteratedFDeriv ℝ 2 u 0
  let m0 : Fin 2 → (Fin 2 → ℝ) := fun _ => x 0 • basisVec0
  let m1 : Fin 2 → (Fin 2 → ℝ) := fun _ => x 1 • basisVec1
  have hz : (fun _ : Fin 2 => x) = m0 + m1 := by
    funext i j
    have h := congrFun (basis_e0_add_e1 x) j
    simp [m0, m1, h]
  rw [hz, ContinuousMultilinearMap.map_add_univ]
  have hsets : (Finset.univ : Finset (Finset (Fin 2))) =
      {∅, {0}, {1}, {0, 1}} := by decide
  rw [hsets, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have he : (∅ : Finset (Fin 2)).piecewise m0 m1 = fun _ : Fin 2 => x 1 • basisVec1 := by
    funext i; simp [m1]
  have h0 : ({0} : Finset (Fin 2)).piecewise m0 m1 =
      fun i : Fin 2 => if i = 0 then x 0 • basisVec0 else x 1 • basisVec1 := by
    funext i; fin_cases i <;> simp [m0, m1]
  have h1 : ({1} : Finset (Fin 2)).piecewise m0 m1 =
      fun i : Fin 2 => if i = 0 then x 1 • basisVec1 else x 0 • basisVec0 := by
    funext i; fin_cases i <;> simp [m0, m1]
  have h01 : ({0, 1} : Finset (Fin 2)).piecewise m0 m1 =
      fun _ : Fin 2 => x 0 • basisVec0 := by
    funext i; fin_cases i <;> simp [m0, m1]
  rw [he, h0, h1, h01]
  have he1 : F (fun _ : Fin 2 => (x 1 • basisVec1 : Fin 2 → ℝ)) =
      x 1 ^ 2 * F (fun _ : Fin 2 => basisVec1) := by
    have h := ContinuousMultilinearMap.map_smul_univ F (fun _ : Fin 2 => x 1)
      (fun _ : Fin 2 => basisVec1)
    simpa [Fin.prod_univ_two, smul_eq_mul, pow_two, mul_left_comm, mul_assoc] using h
  have h01' : F (fun i : Fin 2 => if i = 0 then x 0 • basisVec0 else x 1 • basisVec1) =
      x 0 * x 1 * F (fun i : Fin 2 => if i = 0 then basisVec0 else basisVec1) := by
    have h := ContinuousMultilinearMap.map_smul_univ F
      (fun i : Fin 2 => if i = 0 then x 0 else x 1)
      (fun i : Fin 2 => if i = 0 then basisVec0 else basisVec1)
    have hfun : (fun i : Fin 2 =>
        (if i = 0 then x 0 else x 1) •
          (if i = 0 then basisVec0 else basisVec1)) =
        (fun i : Fin 2 => if i = 0 then x 0 • basisVec0 else x 1 • basisVec1) := by
      funext i; fin_cases i <;> simp
    rw [hfun] at h
    simpa [Fin.prod_univ_two, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h
  have h10' : F (fun i : Fin 2 => if i = 0 then x 1 • basisVec1 else x 0 • basisVec0) =
      x 0 * x 1 * F (fun i : Fin 2 => if i = 0 then basisVec1 else basisVec0) := by
    have h := ContinuousMultilinearMap.map_smul_univ F
      (fun i : Fin 2 => if i = 0 then x 1 else x 0)
      (fun i : Fin 2 => if i = 0 then basisVec1 else basisVec0)
    have hfun : (fun i : Fin 2 =>
        (if i = 0 then x 1 else x 0) •
          (if i = 0 then basisVec1 else basisVec0)) =
        (fun i : Fin 2 => if i = 0 then x 1 • basisVec1 else x 0 • basisVec0) := by
      funext i; fin_cases i <;> simp
    rw [hfun] at h
    simpa [Fin.prod_univ_two, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h
  have he0 : F (fun _ : Fin 2 => (x 0 • basisVec0 : Fin 2 → ℝ)) =
      x 0 ^ 2 * F (fun _ : Fin 2 => basisVec0) := by
    have h := ContinuousMultilinearMap.map_smul_univ F (fun _ : Fin 2 => x 0)
      (fun _ : Fin 2 => basisVec0)
    simpa [Fin.prod_univ_two, smul_eq_mul, pow_two, mul_left_comm, mul_assoc] using h
  rw [he1, h01', h10', he0]
  dsimp [F, d2at]
  have hb0 : (fun i : Fin 2 => if i = 0 then basisVec0 else basisVec0) =
      fun _ : Fin 2 => basisVec0 := by
    funext i; fin_cases i <;> simp
  have hb1 : (fun i : Fin 2 => if i = 0 then basisVec1 else basisVec1) =
      fun _ : Fin 2 => basisVec1 := by
    funext i; fin_cases i <;> simp
  rw [hb0, hb1]
  ring

noncomputable def referenceP2TaylorCoeffR
    (u0 u1 : (Fin 2 → ℝ) → ℝ) : Fin 15 → ℝ :=
  referenceP2CoeffR (u0 0)
    (fderiv ℝ u0 0 basisVec0) (fderiv ℝ u0 0 basisVec1)
    ((1 / 2 : ℝ) * d2at u0 basisVec0 basisVec0)
    ((1 / 2 : ℝ) * (d2at u0 basisVec0 basisVec1 + d2at u0 basisVec1 basisVec0))
    ((1 / 2 : ℝ) * d2at u0 basisVec1 basisVec1)
    (u1 0) (fderiv ℝ u1 0 basisVec0) (fderiv ℝ u1 0 basisVec1)
    ((1 / 2 : ℝ) * d2at u1 basisVec0 basisVec0)
    ((1 / 2 : ℝ) * (d2at u1 basisVec0 basisVec1 + d2at u1 basisVec1 basisVec0))
    ((1 / 2 : ℝ) * d2at u1 basisVec1 basisVec1)

theorem eval_rt2Field_referenceP2TaylorCoeffR
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu0 : ContDiff ℝ 2 u0) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (fun j : Fin 2 => x j)
      (rt2Field (referenceP2TaylorCoeffR u0 u1)).1 =
      HOFVM.taylorPolyAt u0 2 0 x := by
  unfold referenceP2TaylorCoeffR
  rw [rt2Field_referenceP2VectorR]
  simp [referenceP2VectorR]
  rw [taylorPolyAt_two_eq_quadratic u0 hu0 x,
    fderiv_eq_basis_combination u0 x, hessian_expand_basis u0 x]
  ring

theorem eval_rt2Field_referenceP2TaylorCoeffR_snd
    (u0 u1 : (Fin 2 → ℝ) → ℝ)
    (hu1 : ContDiff ℝ 2 u1) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (fun j : Fin 2 => x j)
      (rt2Field (referenceP2TaylorCoeffR u0 u1)).2 =
      HOFVM.taylorPolyAt u1 2 0 x := by
  unfold referenceP2TaylorCoeffR
  rw [rt2Field_referenceP2VectorR]
  simp [referenceP2VectorR]
  rw [taylorPolyAt_two_eq_quadratic u1 hu1 x,
    fderiv_eq_basis_combination u1 x, hessian_expand_basis u1 x]
  ring

theorem referenceP2_taylor_L2_le
    (u0 u1 : (Fin 2 → ℝ) → ℝ) {M0 M1 h : ℝ}
    (hu0 : ContDiff ℝ 3 u0) (hu1 : ContDiff ℝ 3 u1) (hh : 0 ≤ h)
    (hM0 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 u0 x‖ ≤ M0)
    (hM1 : ∀ x ∈ referenceTriangleSetFin,
      ‖iteratedFDeriv ℝ 3 u1 x‖ ≤ M1)
    (hdiam : ∀ x ∈ referenceTriangleSetFin, ‖x‖ ≤ h) :
    (∫ x in referenceTriangleSetFin,
      (u0 x - MvPolynomial.eval (fun j : Fin 2 => x j)
        (rt2Field (referenceP2TaylorCoeffR u0 u1)).1) ^ 2
        + (u1 x - MvPolynomial.eval (fun j : Fin 2 => x j)
          (rt2Field (referenceP2TaylorCoeffR u0 u1)).2) ^ 2 ∂volume)
      ≤ ((M0 * h ^ 3 / (6 : ℝ)) ^ 2
        + (M1 * h ^ 3 / (6 : ℝ)) ^ 2) * (1 / 2) := by
  have hu0₂ : ContDiff ℝ 2 u0 := hu0.of_le (by norm_num)
  have hu1₂ : ContDiff ℝ 2 u1 := hu1.of_le (by norm_num)
  have h := referenceTriangle_vecTaylor_remainder_L2_le u0 u1 2
    hu0 hu1 hh hM0 hM1 hdiam
  have hEq : ∀ x ∈ referenceTriangleSetFin,
      (u0 x - HOFVM.taylorPolyAt u0 2 0 x) ^ 2
        + (u1 x - HOFVM.taylorPolyAt u1 2 0 x) ^ 2 =
      (u0 x - MvPolynomial.eval (fun j : Fin 2 => x j)
        (rt2Field (referenceP2TaylorCoeffR u0 u1)).1) ^ 2
        + (u1 x - MvPolynomial.eval (fun j : Fin 2 => x j)
          (rt2Field (referenceP2TaylorCoeffR u0 u1)).2) ^ 2 := by
    intro x hx
    rw [eval_rt2Field_referenceP2TaylorCoeffR u0 u1 hu0₂ x,
      eval_rt2Field_referenceP2TaylorCoeffR_snd u0 u1 hu1₂ x]
  have hInt : (∫ x in referenceTriangleSetFin,
      (u0 x - HOFVM.taylorPolyAt u0 2 0 x) ^ 2
        + (u1 x - HOFVM.taylorPolyAt u1 2 0 x) ^ 2 ∂volume) =
      (∫ x in referenceTriangleSetFin,
        (u0 x - MvPolynomial.eval (fun j : Fin 2 => x j)
          (rt2Field (referenceP2TaylorCoeffR u0 u1)).1) ^ 2
          + (u1 x - MvPolynomial.eval (fun j : Fin 2 => x j)
            (rt2Field (referenceP2TaylorCoeffR u0 u1)).2) ^ 2 ∂volume) := by
    exact setIntegral_congr_fun referenceTriangleSetFin_measurable hEq
  rw [← hInt]
  simpa [Nat.factorial] using h

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.taylorPolyAt_two_eq_quadratic
#print axioms HOFVM.PFRTTri.hessian_expand_basis
#print axioms HOFVM.PFRTTri.eval_rt2Field_referenceP2TaylorCoeffR
#print axioms HOFVM.PFRTTri.referenceP2_taylor_L2_le
