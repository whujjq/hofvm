/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import HOFVM.PFRTTri.ReferenceEdgeIntegral

/-!
# Reference beta integral for edge moments

This file proves the exact integer beta-integral formula

`∫_0^1 t^b (1-t)^a dt = a! b! / (a+b+1)!`

using integration by parts and `intervalIntegral.integral_pow`.  It supplies the
analytic weight formula needed by the reference diagonal edge moments; the
remaining step is to use it inside the full 2D measure-theoretic triangle
integral and the physical Piola face-moment bridge.
-/

namespace HOFVM.PFRTTri

open intervalIntegral
open MeasureTheory
open scoped Interval
open scoped BigOperators

noncomputable def betaInt (a b : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b

lemma beta_succ (a b : ℕ) :
    betaInt a (b + 1) =
      ((b + 1 : ℕ) : ℝ) / (((a + 1 : ℕ) : ℝ)) * betaInt (a + 1) b := by
  let u : ℝ → ℝ := fun x => (1 - x) ^ (b + 1)
  let v : ℝ → ℝ := fun x => x ^ (a + 1) / (((a + 1 : ℕ) : ℝ))
  let u' : ℝ → ℝ := fun x => -(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b)
  let v' : ℝ → ℝ := fun x => x ^ a
  have hu : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt u (u' x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 := h1.fun_pow (b + 1)
    simpa [u, u', Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm]
      using h2
  have hv : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt v (v' x) x := by
    intro x _
    have h1 := (hasDerivAt_id x).fun_pow (a + 1)
    have h2 := h1.div_const (((a + 1 : ℕ) : ℝ))
    have hpow : a + 1 - 1 = a := by omega
    rw [hpow] at h2
    have hne : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hderiv : (((a : ℝ) + 1) * x ^ a / ((a : ℝ) + 1)) = x ^ a := by
      field_simp [hne]
    simpa [v, v', id_eq, Nat.cast_add, Nat.cast_one, mul_one, hderiv] using h2
  have hu' : IntervalIntegrable u' volume 0 1 := by
    exact (continuous_const.mul ((continuous_const.sub continuous_id).pow b)).neg.intervalIntegrable 0 1
  have hv' : IntervalIntegrable v' volume 0 1 := by
    exact (continuous_id.pow a).intervalIntegrable 0 1
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    hu hv hu' hv'
  have hL : (∫ x in (0 : ℝ)..1, u x * v' x) = betaInt a (b + 1) := by
    rw [betaInt]
    congr 1
    ext x
    simp [u, v']
    ring
  have hR0 : u 1 * v 1 - u 0 * v 0 = 0 := by
    simp [u, v]
  have hR : (∫ x in (0 : ℝ)..1, u' x * v x) =
      -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
        betaInt (a + 1) b := by
    rw [betaInt]
    have hcongr : (∫ x in (0 : ℝ)..1, u' x * v x) =
        ∫ x in (0 : ℝ)..1,
          (-(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) *
            (x ^ (a + 1) * (1 - x) ^ b) := by
      congr 1
      ext x
      simp [u', v]
      field_simp
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [← hL, h, hR0, hR]
  ring

lemma betaInt_formula (a b : ℕ) :
    betaInt a b =
      (((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) /
        ((Nat.factorial (a + b + 1) : ℕ) : ℝ)) := by
  induction b generalizing a with
  | zero =>
      rw [betaInt]
      simp only [pow_zero, mul_one]
      rw [integral_t_pow]
      simp only [Nat.factorial_zero, mul_one, Nat.add_zero]
      rw [Nat.factorial_succ]
      push_cast
      have ha : ((a : ℝ) + 1) ≠ 0 := by positivity
      have hfac : ((Nat.factorial a : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [ha, hfac]
  | succ b ih =>
      rw [beta_succ, ih (a + 1)]
      have hb1 : Nat.factorial (b + 1) = (b + 1) * Nat.factorial b :=
        Nat.factorial_succ b
      have ha1 : Nat.factorial (a + 1) = (a + 1) * Nat.factorial a :=
        Nat.factorial_succ a
      have hsum : a + 1 + b + 1 = a + b + 2 := by omega
      rw [hsum, hb1, ha1]
      push_cast
      have ha : ((a : ℝ) + 1) ≠ 0 := by positivity
      have hb : ((b : ℝ) + 1) ≠ 0 := by positivity
      have hfac : ((Nat.factorial (a + b + 2) : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac2 : ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [ha, hb, hfac, hfac2]
      ring

lemma diagonal_edge_L0_integral (a b : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ b) =
      (((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) /
        ((Nat.factorial (a + b + 1) : ℕ) : ℝ)) := by
  have h : (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ b) = betaInt b a := by
    rw [betaInt]
    congr 1
    ext t
    ring
  rw [h]
  simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    using betaInt_formula b a

lemma diagonal_edge_L1_integral (a b : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ b * (2 * t - 1)) =
      ((((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) *
          ((b : ℝ) - (a : ℝ))) /
        ((Nat.factorial (a + b + 2) : ℕ) : ℝ)) := by
  have hsplit : (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ b * (2 * t - 1)) =
      2 * (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ (b + 1)) -
        (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ b) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · congr 1
      ext t
      ring
    · have hc : Continuous (fun t : ℝ => 2 * ((1 - t) ^ a * t ^ (b + 1))) := by
        continuity
      exact hc.intervalIntegrable (μ := volume) (0 : ℝ) 1
    · have hc : Continuous (fun t : ℝ => (1 - t) ^ a * t ^ b) := by
        continuity
      exact hc.intervalIntegrable (μ := volume) (0 : ℝ) 1
  rw [hsplit, diagonal_edge_L0_integral a (b + 1),
    diagonal_edge_L0_integral a b]
  have hfac1 : Nat.factorial (b + 1) = (b + 1) * Nat.factorial b :=
    Nat.factorial_succ b
  have hsum : a + (b + 1) + 1 = a + b + 2 := by omega
  have hfac2 : Nat.factorial (a + b + 2) = (a + b + 2) * Nat.factorial (a + b + 1) :=
    Nat.factorial_succ (a + b + 1)
  rw [hfac1, hsum, hfac2]
  push_cast
  have hfac : ((Nat.factorial (a + b + 2) : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac2 : ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac3 : ((Nat.factorial (a + b + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac, hfac2, hfac3, hb1]
  ring

lemma diagonal_edge_L2_integral (a b : ℕ) :
    (∫ t in (0 : ℝ)..1,
      (1 - t) ^ a * t ^ b * (6 * t ^ 2 - 6 * t + 1)) =
      ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) *
          ((a : ℝ) ^ 2 - 4 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2
            - (a : ℝ) - (b : ℝ)) /
        ((Nat.factorial (a + b + 3) : ℕ) : ℝ) := by
  have h1 : (fun t : ℝ => (1 - t) ^ a * t ^ b * (6 * t ^ 2 - 6 * t + 1)) =
      (fun t : ℝ => 6 * ((1 - t) ^ a * t ^ (b + 2))
        - 6 * ((1 - t) ^ a * t ^ (b + 1))
        + ((1 - t) ^ a * t ^ b)) := by
    funext t
    ring
  let f1 : ℝ → ℝ := fun t => 6 * ((1 - t) ^ a * t ^ (b + 2))
  let f2 : ℝ → ℝ := fun t => 6 * ((1 - t) ^ a * t ^ (b + 1))
  let f3 : ℝ → ℝ := fun t => (1 - t) ^ a * t ^ b
  have hf1 : IntervalIntegrable f1 volume 0 1 := by
    exact (by continuity : Continuous f1).intervalIntegrable (μ := volume) 0 1
  have hf2 : IntervalIntegrable f2 volume 0 1 := by
    exact (by continuity : Continuous f2).intervalIntegrable (μ := volume) 0 1
  have hf3 : IntervalIntegrable f3 volume 0 1 := by
    exact (by continuity : Continuous f3).intervalIntegrable (μ := volume) 0 1
  have hsplit : (∫ t in (0 : ℝ)..1,
      (1 - t) ^ a * t ^ b * (6 * t ^ 2 - 6 * t + 1)) =
      6 * (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ (b + 2)) -
      6 * (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ (b + 1)) +
      (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ b) := by
    rw [h1]
    change (∫ t in (0 : ℝ)..1, f1 t - f2 t + f3 t) = _
    rw [intervalIntegral.integral_add (hf1.sub hf2) hf3]
    rw [intervalIntegral.integral_sub hf1 hf2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit, diagonal_edge_L0_integral a (b + 2),
    diagonal_edge_L0_integral a (b + 1), diagonal_edge_L0_integral a b]
  have hfacb2 : Nat.factorial (b + 2) = (b + 2) * (b + 1) * Nat.factorial b := by
    rw [show b + 2 = (b + 1) + 1 by omega, Nat.factorial_succ,
      show b + 1 = b + 1 by rfl, Nat.factorial_succ]
    ring
  have hfacb1 : Nat.factorial (b + 1) = (b + 1) * Nat.factorial b :=
    Nat.factorial_succ b
  have hsum1 : a + (b + 2) + 1 = a + b + 3 := by omega
  have hsum2 : a + (b + 1) + 1 = a + b + 2 := by omega
  rw [hfacb2, hfacb1, hsum1, hsum2]
  have hfac3 : Nat.factorial (a + b + 3) =
      (a + b + 3) * (a + b + 2) * Nat.factorial (a + b + 1) := by
    rw [show a + b + 3 = (a + b + 2) + 1 by omega, Nat.factorial_succ,
      show a + b + 2 = (a + b + 1) + 1 by omega, Nat.factorial_succ]
    ring
  rw [hfac3]
  have hfac2 : Nat.factorial (a + b + 2) =
      (a + b + 2) * Nat.factorial (a + b + 1) :=
    Nat.factorial_succ (a + b + 1)
  rw [hfac2]
  push_cast
  have hfac : ((Nat.factorial (a + b + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hfacab : ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hfac, hfacab]
  ring

lemma bottom_edge_L2_integral (b : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ b * (6 * t ^ 2 - 6 * t + 1)) =
      (b : ℝ) * ((b : ℝ) - 1) /
        (((b : ℝ) + 1) * ((b : ℝ) + 2) * ((b : ℝ) + 3)) := by
  have h := diagonal_edge_L2_integral 0 b
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
    zero_mul, zero_add, add_zero, Nat.cast_add, Nat.cast_mul] at h
  rw [h]
  have hfacb : ((Nat.factorial b : ℕ) : ℝ) ≠ 0 := by positivity
  have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
  have hb2 : ((b : ℝ) + 2) ≠ 0 := by positivity
  have hb3 : ((b : ℝ) + 3) ≠ 0 := by positivity
  have hfac3 : Nat.factorial (b + 3) = (b + 3) * (b + 2) * (b + 1) * Nat.factorial b := by
    rw [show b + 3 = (b + 2) + 1 by omega, Nat.factorial_succ,
      show b + 2 = (b + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hfac3]
  push_cast
  field_simp [hfacb, hb1, hb2, hb3]
  ring

lemma diagonal_left_L2_integral (b : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ b * (6 * t ^ 2 - 6 * t + 1)) =
      (b : ℝ) * ((b : ℝ) - 1) /
        (((b : ℝ) + 1) * ((b : ℝ) + 2) * ((b : ℝ) + 3)) := by
  have h := diagonal_edge_L2_integral b 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
    zero_mul, zero_add, add_zero, Nat.cast_add, Nat.cast_mul] at h
  rw [h]
  have hfacb : ((Nat.factorial b : ℕ) : ℝ) ≠ 0 := by positivity
  have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
  have hb2 : ((b : ℝ) + 2) ≠ 0 := by positivity
  have hb3 : ((b : ℝ) + 3) ≠ 0 := by positivity
  have hfac3 : Nat.factorial (b + 3) = (b + 3) * (b + 2) * (b + 1) * Nat.factorial b := by
    rw [show b + 3 = (b + 2) + 1 by omega, Nat.factorial_succ,
      show b + 2 = (b + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hfac3]
  push_cast
  field_simp [hfacb, hb1, hb2, hb3]
  ring

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.betaInt_formula
#print axioms HOFVM.PFRTTri.diagonal_edge_L0_integral
#print axioms HOFVM.PFRTTri.diagonal_edge_L1_integral
