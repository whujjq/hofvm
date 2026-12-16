/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2KKT
import HOFVM.PFRTTri.ReferenceRT2DOF

/-!
# Two-cell `r=2` mixed KKT kernel with three shared diagonal moments

Two identical reference `RT_2` cells share the diagonal-face normal moments
`L_0,L_1,L_2` (rows 3,4,5 of the explicit `dofMatrixRT2`).  With the actual
`rt2MassMatrix` and real constraint matrix, the homogeneous two-cell KKT system
has only the zero solution.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def sharedMomentRowsRT2 : Fin 3 → Fin 15 → ℝ :=
  fun m j =>
    if m = 0 then (dofMatrixRT2 3 j : ℝ)
    else if m = 1 then (dofMatrixRT2 4 j : ℝ)
    else (dofMatrixRT2 5 j : ℝ)

structure TwoCellRT2State where
  c0 : Fin 15 → ℝ
  u0 : Fin 6 → ℝ
  c1 : Fin 15 → ℝ
  u1 : Fin 6 → ℝ
  mu0 : ℝ
  mu1 : ℝ
  mu2 : ℝ

@[ext]
theorem TwoCellRT2State.ext {z w : TwoCellRT2State}
    (hc0 : z.c0 = w.c0) (hu0 : z.u0 = w.u0)
    (hc1 : z.c1 = w.c1) (hu1 : z.u1 = w.u1)
    (hm0 : z.mu0 = w.mu0) (hm1 : z.mu1 = w.mu1) (hm2 : z.mu2 = w.mu2) :
    z = w := by
  cases z
  cases w
  simp_all

noncomputable def twoCellRT2KKT (a b c : ℝ) (z : TwoCellRT2State) :
    TwoCellRT2State :=
  let W := rt2MassMatrix a b c
  let B := constraintMatrixRT2R
  let s0 := sharedMomentRowsRT2 0
  let s1 := sharedMomentRowsRT2 1
  let s2 := sharedMomentRowsRT2 2
  {
    c0 := W.mulVec z.c0 - B.mulVec z.u0
      + z.mu0 • s0 + z.mu1 • s1 + z.mu2 • s2
    u0 := -(Bᵀ).mulVec z.c0
    c1 := W.mulVec z.c1 - B.mulVec z.u1
      + z.mu0 • s0 + z.mu1 • s1 + z.mu2 • s2
    u1 := -(Bᵀ).mulVec z.c1
    mu0 := dotProduct s0 z.c0 + dotProduct s0 z.c1
    mu1 := dotProduct s1 z.c0 + dotProduct s1 z.c1
    mu2 := dotProduct s2 z.c0 + dotProduct s2 z.c1
  }

set_option maxHeartbeats 400000 in
theorem twoCellRT2KKT_eq_zero {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) (z : TwoCellRT2State)
    (hz : twoCellRT2KKT a b c z =
      { c0 := 0, u0 := 0, c1 := 0, u1 := 0, mu0 := 0, mu1 := 0, mu2 := 0 }) :
    z = { c0 := 0, u0 := 0, c1 := 0, u1 := 0, mu0 := 0, mu1 := 0, mu2 := 0 } := by
  let W := rt2MassMatrix a b c
  let B := constraintMatrixRT2R
  let s0 := sharedMomentRowsRT2 0
  let s1 := sharedMomentRowsRT2 1
  let s2 := sharedMomentRowsRT2 2
  have hW : QuadPosDef W := rt2MassMatrix_quadPosDef ha hdet
  have hB : Function.Injective B.mulVec := constraintMatrixRT2R_mulVec_injective
  have hR0 : W.mulVec z.c0 - B.mulVec z.u0
      + z.mu0 • s0 + z.mu1 • s1 + z.mu2 • s2 = 0 := by
    simpa [twoCellRT2KKT, W, B, s0, s1, s2]
      using congrArg TwoCellRT2State.c0 hz
  have hP0 : -(Bᵀ).mulVec z.c0 = 0 := by
    simpa [twoCellRT2KKT, W, B, s0, s1, s2]
      using congrArg TwoCellRT2State.u0 hz
  have hR1 : W.mulVec z.c1 - B.mulVec z.u1
      + z.mu0 • s0 + z.mu1 • s1 + z.mu2 • s2 = 0 := by
    simpa [twoCellRT2KKT, W, B, s0, s1, s2]
      using congrArg TwoCellRT2State.c1 hz
  have hP1 : -(Bᵀ).mulVec z.c1 = 0 := by
    simpa [twoCellRT2KKT, W, B, s0, s1, s2]
      using congrArg TwoCellRT2State.u1 hz
  have hG0 : dotProduct s0 z.c0 + dotProduct s0 z.c1 = 0 := by
    simpa [twoCellRT2KKT, W, B, s0, s1, s2]
      using congrArg TwoCellRT2State.mu0 hz
  have hG1 : dotProduct s1 z.c0 + dotProduct s1 z.c1 = 0 := by
    simpa [twoCellRT2KKT, W, B, s0, s1, s2]
      using congrArg TwoCellRT2State.mu1 hz
  have hG2 : dotProduct s2 z.c0 + dotProduct s2 z.c1 = 0 := by
    simpa [twoCellRT2KKT, W, B, s0, s1, s2]
      using congrArg TwoCellRT2State.mu2 hz
  have hB0 : (Bᵀ).mulVec z.c0 = 0 := neg_eq_zero.1 hP0
  have hB1 : (Bᵀ).mulVec z.c1 = 0 := neg_eq_zero.1 hP1
  have hdotB0 : dotProduct z.c0 (B.mulVec z.u0) = 0 := by
    have h' : dotProduct z.c0 (B.mulVec z.u0) =
        dotProduct ((Bᵀ).mulVec z.c0) z.u0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h', hB0]
    simp
  have hdotB1 : dotProduct z.c1 (B.mulVec z.u1) = 0 := by
    have h' : dotProduct z.c1 (B.mulVec z.u1) =
        dotProduct ((Bᵀ).mulVec z.c1) z.u1 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h', hB1]
    simp
  have hE0 : dotProduct z.c0 (W.mulVec z.c0)
      + z.mu0 * dotProduct s0 z.c0
      + z.mu1 * dotProduct s1 z.c0
      + z.mu2 * dotProduct s2 z.c0 = 0 := by
    have h := congrArg (fun v : Fin 15 → ℝ => dotProduct z.c0 v) hR0
    simp [dotProduct_sub, dotProduct_add, dotProduct_smul, hdotB0,
      smul_eq_mul, mul_add, add_assoc] at h
    rw [dotProduct_comm z.c0 s0, dotProduct_comm z.c0 s1,
      dotProduct_comm z.c0 s2] at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  have hE1 : dotProduct z.c1 (W.mulVec z.c1)
      + z.mu0 * dotProduct s0 z.c1
      + z.mu1 * dotProduct s1 z.c1
      + z.mu2 * dotProduct s2 z.c1 = 0 := by
    have h := congrArg (fun v : Fin 15 → ℝ => dotProduct z.c1 v) hR1
    simp [dotProduct_sub, dotProduct_add, dotProduct_smul, hdotB1,
      smul_eq_mul, mul_add, add_assoc] at h
    rw [dotProduct_comm z.c1 s0, dotProduct_comm z.c1 s1,
      dotProduct_comm z.c1 s2] at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  have hE_sum : dotProduct z.c0 (W.mulVec z.c0)
      + dotProduct z.c1 (W.mulVec z.c1) = 0 := by
    have hsum := congrArg₂ (· + ·) hE0 hE1
    have hmu :
        z.mu0 * dotProduct s0 z.c0 + z.mu0 * dotProduct s0 z.c1
        + z.mu1 * dotProduct s1 z.c0 + z.mu1 * dotProduct s1 z.c1
        + z.mu2 * dotProduct s2 z.c0 + z.mu2 * dotProduct s2 z.c1 = 0 := by
      calc
        _ = z.mu0 * (dotProduct s0 z.c0 + dotProduct s0 z.c1)
            + z.mu1 * (dotProduct s1 z.c0 + dotProduct s1 z.c1)
            + z.mu2 * (dotProduct s2 z.c0 + dotProduct s2 z.c1) := by ring
        _ = 0 := by rw [hG0, hG1, hG2, mul_zero, mul_zero, mul_zero, add_zero,
          add_zero]
    linarith [hsum, hmu]
  have hne0 : 0 ≤ dotProduct z.c0 (W.mulVec z.c0) := by
    by_cases hc0 : z.c0 = 0
    · simp [hc0]
    · exact le_of_lt (hW.2 z.c0 hc0)
  have hne1 : 0 ≤ dotProduct z.c1 (W.mulVec z.c1) := by
    by_cases hc1 : z.c1 = 0
    · simp [hc1]
    · exact le_of_lt (hW.2 z.c1 hc1)
  have hc0 : z.c0 = 0 := by
    by_contra hc0
    have hpos : 0 < dotProduct z.c0 (W.mulVec z.c0) := hW.2 z.c0 hc0
    linarith [hE_sum, hne1]
  have hc1 : z.c1 = 0 := by
    by_contra hc1
    have hpos : 0 < dotProduct z.c1 (W.mulVec z.c1) := hW.2 z.c1 hc1
    linarith [hE_sum, hne0]
  have hR0' : B.mulVec z.u0 = z.mu0 • s0 + z.mu1 • s1 + z.mu2 • s2 := by
    have h := hR0
    rw [hc0, Matrix.mulVec_zero, zero_sub] at h
    calc
      B.mulVec z.u0 = B.mulVec z.u0 + 0 := by simp
      _ = B.mulVec z.u0 + (-(B.mulVec z.u0)
            + z.mu0 • s0 + z.mu1 • s1 + z.mu2 • s2) := by rw [h]
      _ = z.mu0 • s0 + z.mu1 • s1 + z.mu2 • s2 := by abel
  have hcoord0 : (B.mulVec z.u0) 0 = 0 := by
    simp [B, constraintMatrixRT2R, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_succ]
  have hcoord2 : (B.mulVec z.u0) 2 = 0 := by
    simp [B, constraintMatrixRT2R, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_succ]
  have hcoord5 : (B.mulVec z.u0) 5 = 0 := by
    simp [B, constraintMatrixRT2R, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_succ]
  have hm0 : z.mu0 = 0 := by
    have h0 := congrFun hR0' 0
    simp [s0, s1, s2, sharedMomentRowsRT2, dofMatrixRT2, hcoord0] at h0
    exact h0.symm
  have hm1 : z.mu1 = 0 := by
    have h2 := congrFun hR0' 2
    simp [hm0, s0, s1, s2, sharedMomentRowsRT2, dofMatrixRT2, hcoord2] at h2
    exact h2
  have hm2 : z.mu2 = 0 := by
    have h5 := congrFun hR0' 5
    simp [hm0, hm1, s0, s1, s2, sharedMomentRowsRT2, dofMatrixRT2, hcoord5] at h5
    exact h5
  have hBu0 : B.mulVec z.u0 = 0 := by
    simpa [hm0, hm1, hm2] using hR0'
  have hBu1 : B.mulVec z.u1 = 0 := by
    have h := hR1
    rw [hc1, hm0, hm1, hm2, Matrix.mulVec_zero, zero_sub, zero_smul,
      zero_smul, zero_smul, add_zero, add_zero, add_zero] at h
    exact neg_eq_zero.1 h
  have hu0 : z.u0 = 0 := by
    apply hB
    simpa using hBu0
  have hu1 : z.u1 = 0 := by
    apply hB
    simpa using hBu1
  exact TwoCellRT2State.ext hc0 hu0 hc1 hu1 hm0 hm1 hm2

instance : Add TwoCellRT2State where
  add z w :=
    { c0 := z.c0 + w.c0, u0 := z.u0 + w.u0,
      c1 := z.c1 + w.c1, u1 := z.u1 + w.u1,
      mu0 := z.mu0 + w.mu0, mu1 := z.mu1 + w.mu1, mu2 := z.mu2 + w.mu2 }

instance : Zero TwoCellRT2State where
  zero := { c0 := 0, u0 := 0, c1 := 0, u1 := 0, mu0 := 0, mu1 := 0, mu2 := 0 }

instance : SMul ℝ TwoCellRT2State where
  smul s z :=
    { c0 := s • z.c0, u0 := s • z.u0,
      c1 := s • z.c1, u1 := s • z.u1,
      mu0 := s * z.mu0, mu1 := s * z.mu1, mu2 := s * z.mu2 }

@[simp] theorem TwoCellRT2State.add_c0 (z w : TwoCellRT2State) :
    (z + w).c0 = z.c0 + w.c0 := rfl
@[simp] theorem TwoCellRT2State.add_u0 (z w : TwoCellRT2State) :
    (z + w).u0 = z.u0 + w.u0 := rfl
@[simp] theorem TwoCellRT2State.add_c1 (z w : TwoCellRT2State) :
    (z + w).c1 = z.c1 + w.c1 := rfl
@[simp] theorem TwoCellRT2State.add_u1 (z w : TwoCellRT2State) :
    (z + w).u1 = z.u1 + w.u1 := rfl
@[simp] theorem TwoCellRT2State.add_mu0 (z w : TwoCellRT2State) :
    (z + w).mu0 = z.mu0 + w.mu0 := rfl
@[simp] theorem TwoCellRT2State.add_mu1 (z w : TwoCellRT2State) :
    (z + w).mu1 = z.mu1 + w.mu1 := rfl
@[simp] theorem TwoCellRT2State.add_mu2 (z w : TwoCellRT2State) :
    (z + w).mu2 = z.mu2 + w.mu2 := rfl
@[simp] theorem TwoCellRT2State.smul_c0 (s : ℝ) (z : TwoCellRT2State) :
    (s • z).c0 = s • z.c0 := rfl
@[simp] theorem TwoCellRT2State.smul_u0 (s : ℝ) (z : TwoCellRT2State) :
    (s • z).u0 = s • z.u0 := rfl
@[simp] theorem TwoCellRT2State.smul_c1 (s : ℝ) (z : TwoCellRT2State) :
    (s • z).c1 = s • z.c1 := rfl
@[simp] theorem TwoCellRT2State.smul_u1 (s : ℝ) (z : TwoCellRT2State) :
    (s • z).u1 = s • z.u1 := rfl
@[simp] theorem TwoCellRT2State.smul_mu0 (s : ℝ) (z : TwoCellRT2State) :
    (s • z).mu0 = s * z.mu0 := rfl
@[simp] theorem TwoCellRT2State.smul_mu1 (s : ℝ) (z : TwoCellRT2State) :
    (s • z).mu1 = s * z.mu1 := rfl
@[simp] theorem TwoCellRT2State.smul_mu2 (s : ℝ) (z : TwoCellRT2State) :
    (s • z).mu2 = s * z.mu2 := rfl

@[simp] theorem TwoCellRT2State.zero_c0 :
    (0 : TwoCellRT2State).c0 = 0 := rfl
@[simp] theorem TwoCellRT2State.zero_u0 :
    (0 : TwoCellRT2State).u0 = 0 := rfl
@[simp] theorem TwoCellRT2State.zero_c1 :
    (0 : TwoCellRT2State).c1 = 0 := rfl
@[simp] theorem TwoCellRT2State.zero_u1 :
    (0 : TwoCellRT2State).u1 = 0 := rfl
@[simp] theorem TwoCellRT2State.zero_mu0 :
    (0 : TwoCellRT2State).mu0 = 0 := rfl
@[simp] theorem TwoCellRT2State.zero_mu1 :
    (0 : TwoCellRT2State).mu1 = 0 := rfl
@[simp] theorem TwoCellRT2State.zero_mu2 :
    (0 : TwoCellRT2State).mu2 = 0 := rfl

instance : AddCommMonoid TwoCellRT2State where
  add := (· + ·)
  zero := 0
  add_assoc := by
    intro x y z
    apply TwoCellRT2State.ext <;> simp [add_assoc]
  zero_add := by
    intro x
    apply TwoCellRT2State.ext <;> simp
  add_zero := by
    intro x
    apply TwoCellRT2State.ext <;> simp
  add_comm := by
    intro x y
    apply TwoCellRT2State.ext <;> simp [add_comm]
  nsmul := nsmulRec

instance : Module ℝ TwoCellRT2State where
  smul := (· • ·)
  one_smul := by
    intro x
    apply TwoCellRT2State.ext <;> simp
  mul_smul := by
    intro x y z
    apply TwoCellRT2State.ext <;> simp [smul_smul, mul_assoc]
  smul_zero := by
    intro x
    apply TwoCellRT2State.ext <;> simp
  smul_add := by
    intro x y z
    apply TwoCellRT2State.ext <;> simp [smul_add, mul_add]
  add_smul := by
    intro x y z
    apply TwoCellRT2State.ext <;> simp [add_smul, add_mul]
  zero_smul := by
    intro x
    apply TwoCellRT2State.ext <;> simp

instance : Neg TwoCellRT2State where
  neg z :=
    { c0 := -z.c0, u0 := -z.u0,
      c1 := -z.c1, u1 := -z.u1,
      mu0 := -z.mu0, mu1 := -z.mu1, mu2 := -z.mu2 }

instance : Sub TwoCellRT2State where
  sub z w := z + -w

@[simp] theorem TwoCellRT2State.neg_c0 (z : TwoCellRT2State) :
    (-z).c0 = -z.c0 := rfl
@[simp] theorem TwoCellRT2State.neg_u0 (z : TwoCellRT2State) :
    (-z).u0 = -z.u0 := rfl
@[simp] theorem TwoCellRT2State.neg_c1 (z : TwoCellRT2State) :
    (-z).c1 = -z.c1 := rfl
@[simp] theorem TwoCellRT2State.neg_u1 (z : TwoCellRT2State) :
    (-z).u1 = -z.u1 := rfl
@[simp] theorem TwoCellRT2State.neg_mu0 (z : TwoCellRT2State) :
    (-z).mu0 = -z.mu0 := rfl
@[simp] theorem TwoCellRT2State.neg_mu1 (z : TwoCellRT2State) :
    (-z).mu1 = -z.mu1 := rfl
@[simp] theorem TwoCellRT2State.neg_mu2 (z : TwoCellRT2State) :
    (-z).mu2 = -z.mu2 := rfl

instance : AddCommGroup TwoCellRT2State where
  add := (· + ·)
  zero := 0
  neg := fun z => -z
  sub := fun z w => z - w
  add_assoc := by
    intro x y z
    apply TwoCellRT2State.ext <;> simp [add_assoc]
  zero_add := by
    intro x
    apply TwoCellRT2State.ext <;> simp
  add_zero := by
    intro x
    apply TwoCellRT2State.ext <;> simp
  add_comm := by
    intro x y
    apply TwoCellRT2State.ext <;> simp [add_comm]
  nsmul := nsmulRec
  neg_add_cancel := by
    intro x
    apply TwoCellRT2State.ext <;> simp
  sub_eq_add_neg := by
    intro x y
    rfl
  zsmul := zsmulRec


set_option maxHeartbeats 1000000 in
theorem twoCellRT2KKT_add (a b c : ℝ) (z w : TwoCellRT2State) :
    twoCellRT2KKT a b c (z + w) =
      twoCellRT2KKT a b c z + twoCellRT2KKT a b c w := by
  apply TwoCellRT2State.ext <;>
    simp [twoCellRT2KKT, Matrix.mulVec_add, add_smul, sub_eq_add_neg,
      add_assoc, add_left_comm, add_comm] <;>
    abel

set_option maxHeartbeats 1000000 in
theorem twoCellRT2KKT_smul (a b c : ℝ) (s : ℝ) (z : TwoCellRT2State) :
    twoCellRT2KKT a b c (s • z) = s • twoCellRT2KKT a b c z := by
  apply TwoCellRT2State.ext <;>
    simp [twoCellRT2KKT, Matrix.mulVec_smul, smul_sub, smul_add, mul_smul,
      mul_add] <;>
    abel

noncomputable def twoCellRT2StateSub (z w : TwoCellRT2State) : TwoCellRT2State :=
  z + (-1 : ℝ) • w

theorem twoCellRT2KKT_sub (a b c : ℝ) (z w : TwoCellRT2State) :
    twoCellRT2KKT a b c (twoCellRT2StateSub z w) =
      twoCellRT2StateSub (twoCellRT2KKT a b c z) (twoCellRT2KKT a b c w) := by
  unfold twoCellRT2StateSub
  rw [twoCellRT2KKT_add, twoCellRT2KKT_smul]

theorem twoCellRT2KKT_injective {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Injective (twoCellRT2KKT a b c) := by
  intro z w h
  have hsub : twoCellRT2KKT a b c (twoCellRT2StateSub z w) =
      { c0 := 0, u0 := 0, c1 := 0, u1 := 0, mu0 := 0, mu1 := 0, mu2 := 0 } := by
    rw [twoCellRT2KKT_sub, h]
    apply TwoCellRT2State.ext <;>
      simp [twoCellRT2StateSub]
  have hd := twoCellRT2KKT_eq_zero ha hdet (twoCellRT2StateSub z w) hsub
  have hc0 : z.c0 = w.c0 := by
    have h' := congrArg TwoCellRT2State.c0 hd
    have : z.c0 + (-1 : ℝ) • w.c0 = 0 := by simpa [twoCellRT2StateSub] using h'
    have htmp : z.c0 - w.c0 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hu0 : z.u0 = w.u0 := by
    have h' := congrArg TwoCellRT2State.u0 hd
    have : z.u0 + (-1 : ℝ) • w.u0 = 0 := by simpa [twoCellRT2StateSub] using h'
    have htmp : z.u0 - w.u0 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hc1 : z.c1 = w.c1 := by
    have h' := congrArg TwoCellRT2State.c1 hd
    have : z.c1 + (-1 : ℝ) • w.c1 = 0 := by simpa [twoCellRT2StateSub] using h'
    have htmp : z.c1 - w.c1 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hu1 : z.u1 = w.u1 := by
    have h' := congrArg TwoCellRT2State.u1 hd
    have : z.u1 + (-1 : ℝ) • w.u1 = 0 := by simpa [twoCellRT2StateSub] using h'
    have htmp : z.u1 - w.u1 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hm0 : z.mu0 = w.mu0 := by
    have h' := congrArg TwoCellRT2State.mu0 hd
    have : z.mu0 + (-1 : ℝ) * w.mu0 = 0 := by simpa [twoCellRT2StateSub] using h'
    have htmp : z.mu0 - w.mu0 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hm1 : z.mu1 = w.mu1 := by
    have h' := congrArg TwoCellRT2State.mu1 hd
    have : z.mu1 + (-1 : ℝ) * w.mu1 = 0 := by simpa [twoCellRT2StateSub] using h'
    have htmp : z.mu1 - w.mu1 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hm2 : z.mu2 = w.mu2 := by
    have h' := congrArg TwoCellRT2State.mu2 hd
    have : z.mu2 + (-1 : ℝ) * w.mu2 = 0 := by simpa [twoCellRT2StateSub] using h'
    have htmp : z.mu2 - w.mu2 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  exact TwoCellRT2State.ext hc0 hu0 hc1 hu1 hm0 hm1 hm2

noncomputable def twoCellRT2ToProd :
    TwoCellRT2State →ₗ[ℝ]
      ((Fin 15 → ℝ) × (Fin 6 → ℝ) × (Fin 15 → ℝ) × (Fin 6 → ℝ) ×
        (Fin 3 → ℝ)) where
  toFun z := (z.c0, z.u0, z.c1, z.u1, ![z.mu0, z.mu1, z.mu2])
  map_add' := by
    intro z w
    apply Prod.ext
    · exact TwoCellRT2State.add_c0 z w
    apply Prod.ext
    · exact TwoCellRT2State.add_u0 z w
    apply Prod.ext
    · exact TwoCellRT2State.add_c1 z w
    apply Prod.ext
    · exact TwoCellRT2State.add_u1 z w
    · funext i
      fin_cases i <;> simp [TwoCellRT2State.add_mu0,
        TwoCellRT2State.add_mu1, TwoCellRT2State.add_mu2]
  map_smul' := by
    intro s z
    apply Prod.ext
    · exact TwoCellRT2State.smul_c0 s z
    apply Prod.ext
    · exact TwoCellRT2State.smul_u0 s z
    apply Prod.ext
    · exact TwoCellRT2State.smul_c1 s z
    apply Prod.ext
    · exact TwoCellRT2State.smul_u1 s z
    · funext i
      fin_cases i <;> simp [TwoCellRT2State.smul_mu0,
        TwoCellRT2State.smul_mu1, TwoCellRT2State.smul_mu2]

theorem twoCellRT2ToProd_injective : Function.Injective twoCellRT2ToProd := by
  intro z w h
  have h0 := congrArg (fun t =>
    (t : (Fin 15 → ℝ) × (Fin 6 → ℝ) × (Fin 15 → ℝ) × (Fin 6 → ℝ) ×
      (Fin 3 → ℝ)).1) h
  have h1 := congrArg (fun t =>
    (t : (Fin 15 → ℝ) × (Fin 6 → ℝ) × (Fin 15 → ℝ) × (Fin 6 → ℝ) ×
      (Fin 3 → ℝ)).2.1) h
  have h2 := congrArg (fun t =>
    (t : (Fin 15 → ℝ) × (Fin 6 → ℝ) × (Fin 15 → ℝ) × (Fin 6 → ℝ) ×
      (Fin 3 → ℝ)).2.2.1) h
  have h3 := congrArg (fun t =>
    (t : (Fin 15 → ℝ) × (Fin 6 → ℝ) × (Fin 15 → ℝ) × (Fin 6 → ℝ) ×
      (Fin 3 → ℝ)).2.2.2.1) h
  have hm := congrArg (fun t =>
    (t : (Fin 15 → ℝ) × (Fin 6 → ℝ) × (Fin 15 → ℝ) × (Fin 6 → ℝ) ×
      (Fin 3 → ℝ)).2.2.2.2) h
  have hm0 := congrFun hm 0
  have hm1 := congrFun hm 1
  have hm2 := congrFun hm 2
  simp [twoCellRT2ToProd] at h0 h1 h2 h3 hm0 hm1 hm2
  exact TwoCellRT2State.ext h0 h1 h2 h3 hm0 hm1 hm2

instance : FiniteDimensional ℝ TwoCellRT2State :=
  FiniteDimensional.of_injective twoCellRT2ToProd twoCellRT2ToProd_injective

noncomputable def twoCellRT2KKTLinear (a b c : ℝ) :
    TwoCellRT2State →ₗ[ℝ] TwoCellRT2State where
  toFun := twoCellRT2KKT a b c
  map_add' := twoCellRT2KKT_add a b c
  map_smul' := twoCellRT2KKT_smul a b c

theorem twoCellRT2KKT_bijective {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective (twoCellRT2KKT a b c) := by
  refine ⟨twoCellRT2KKT_injective ha hdet, ?_⟩
  have hinj : Function.Injective (twoCellRT2KKTLinear a b c) :=
    twoCellRT2KKT_injective ha hdet
  exact (LinearMap.injective_iff_surjective (f := twoCellRT2KKTLinear a b c)).mp hinj

theorem twoCellRT2KKT_exists_unique {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    ∀ rhs, ∃! z, twoCellRT2KKT a b c z = rhs := by
  intro rhs
  have hb := twoCellRT2KKT_bijective ha hdet
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.twoCellRT2KKT_eq_zero
#print axioms HOFVM.PFRTTri.twoCellRT2KKT_injective
#print axioms HOFVM.PFRTTri.twoCellRT2KKT_bijective
#print axioms HOFVM.PFRTTri.twoCellRT2KKT_exists_unique
