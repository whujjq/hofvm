/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.LocalConstraintRT1
import HOFVM.PFRTTri.ReferenceRT1DOF

/-!
# Two-cell mixed KKT algebra with one shared face moment

Two identical reference `RT_1` cells share one scalar face moment.  The local
flux mass matrices are `W = rt1MassMatrix a b c`, the local divergence
constraint matrix is `B = constraintMatrixRT1`, and the shared moment row is
the reference diagonal `L_0` moment (row 2 of `dofMatrix`).  This file proves
that the resulting two-cell KKT map has trivial kernel for `a>0`, `ac-b²>0`.

This is an algebraic two-cell assembly test, not the full multi-face mesh
assembly or a boundary-condition theorem.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- The reference diagonal `L_0` face-moment row as a real vector. -/
noncomputable def sharedMomentRow : Fin 8 → ℝ :=
  fun j => (dofMatrix 2 j : ℝ)

/-- State of the two-cell KKT system: two local (flux, pressure) pairs plus
one shared-face multiplier. -/
structure TwoCellState where
  c0 : Fin 8 → ℝ
  u0 : Fin 3 → ℝ
  c1 : Fin 8 → ℝ
  u1 : Fin 3 → ℝ
  mu : ℝ

@[ext]
theorem TwoCellState.ext {z w : TwoCellState}
    (hc0 : z.c0 = w.c0) (hu0 : z.u0 = w.u0)
    (hc1 : z.c1 = w.c1) (hu1 : z.u1 = w.u1) (hmu : z.mu = w.mu) :
    z = w := by
  cases z
  cases w
  simp_all

/-- The two-cell KKT residual with one shared scalar face moment. -/
noncomputable def twoCellKKT (a b c : ℝ) (z : TwoCellState) : TwoCellState :=
  let W := rt1MassMatrix a b c
  let B := constraintMatrixRT1
  {
    c0 := W.mulVec z.c0 - B.mulVec z.u0 + z.mu • sharedMomentRow
    u0 := -(Bᵀ).mulVec z.c0
    c1 := W.mulVec z.c1 - B.mulVec z.u1 + z.mu • sharedMomentRow
    u1 := -(Bᵀ).mulVec z.c1
    mu := dotProduct sharedMomentRow z.c0 + dotProduct sharedMomentRow z.c1
  }

theorem twoCellKKT_eq_zero {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) (z : TwoCellState)
    (hz : twoCellKKT a b c z = { c0 := 0, u0 := 0, c1 := 0, u1 := 0, mu := 0 }) :
    z = { c0 := 0, u0 := 0, c1 := 0, u1 := 0, mu := 0 } := by
  let W := rt1MassMatrix a b c
  let B := constraintMatrixRT1
  have hW : QuadPosDef W := rt1MassMatrix_quadPosDef ha hdet
  have hB : Function.Injective B.mulVec := constraintMatrixRT1_mulVec_injective
  have hR0 : W.mulVec z.c0 - B.mulVec z.u0 + z.mu • sharedMomentRow = 0 := by
    simpa [twoCellKKT, W, B] using congrArg TwoCellState.c0 hz
  have hP0 : -(Bᵀ).mulVec z.c0 = 0 := by
    simpa [twoCellKKT, W, B] using congrArg TwoCellState.u0 hz
  have hR1 : W.mulVec z.c1 - B.mulVec z.u1 + z.mu • sharedMomentRow = 0 := by
    simpa [twoCellKKT, W, B] using congrArg TwoCellState.c1 hz
  have hP1 : -(Bᵀ).mulVec z.c1 = 0 := by
    simpa [twoCellKKT, W, B] using congrArg TwoCellState.u1 hz
  have hG : dotProduct sharedMomentRow z.c0 + dotProduct sharedMomentRow z.c1 = 0 := by
    simpa [twoCellKKT, W, B] using congrArg TwoCellState.mu hz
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
  have hE0 : dotProduct z.c0 (W.mulVec z.c0) +
      z.mu * dotProduct sharedMomentRow z.c0 = 0 := by
    have h := congrArg (fun v : Fin 8 → ℝ => dotProduct z.c0 v) hR0
    simp [dotProduct_sub, dotProduct_add, dotProduct_smul, hdotB0, smul_eq_mul] at h
    rw [dotProduct_comm z.c0 sharedMomentRow] at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  have hE1 : dotProduct z.c1 (W.mulVec z.c1) +
      z.mu * dotProduct sharedMomentRow z.c1 = 0 := by
    have h := congrArg (fun v : Fin 8 → ℝ => dotProduct z.c1 v) hR1
    simp [dotProduct_sub, dotProduct_add, dotProduct_smul, hdotB1, smul_eq_mul] at h
    rw [dotProduct_comm z.c1 sharedMomentRow] at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  have hSsym0 : dotProduct z.c0 sharedMomentRow = dotProduct sharedMomentRow z.c0 := by
    simpa using dotProduct_comm z.c0 sharedMomentRow
  have hSsym1 : dotProduct z.c1 sharedMomentRow = dotProduct sharedMomentRow z.c1 := by
    simpa using dotProduct_comm z.c1 sharedMomentRow
  have hE_sum : dotProduct z.c0 (W.mulVec z.c0) +
      dotProduct z.c1 (W.mulVec z.c1) = 0 := by
    have hsum := congrArg₂ (· + ·) hE0 hE1
    simp only [add_assoc] at hsum
    have : z.mu * dotProduct sharedMomentRow z.c0 +
        z.mu * dotProduct sharedMomentRow z.c1 = 0 := by
      calc
        z.mu * dotProduct sharedMomentRow z.c0 +
            z.mu * dotProduct sharedMomentRow z.c1
          = z.mu * (dotProduct sharedMomentRow z.c0 +
              dotProduct sharedMomentRow z.c1) := by ring
        _ = 0 := by rw [hG, mul_zero]
    linarith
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
  have hR0' : B.mulVec z.u0 = z.mu • sharedMomentRow := by
    have h := hR0
    rw [hc0, Matrix.mulVec_zero, zero_sub] at h
    calc
      B.mulVec z.u0 = B.mulVec z.u0 + 0 := by simp
      _ = B.mulVec z.u0 + (-(B.mulVec z.u0) + z.mu • sharedMomentRow) := by rw [h]
      _ = z.mu • sharedMomentRow := by abel
  have hcoord0 : (B.mulVec z.u0) 0 = 0 := by
    simp [B, constraintMatrixRT1, divergenceMatrixRT1, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_three]
  have hmu : z.mu = 0 := by
    have h0 := congrFun hR0' 0
    simp [sharedMomentRow, dofMatrix, hcoord0] at h0
    exact h0.symm
  have hBu0 : B.mulVec z.u0 = 0 := by
    simpa [hmu] using hR0'
  have hBu1 : B.mulVec z.u1 = 0 := by
    have h := hR1
    rw [hc1, hmu, Matrix.mulVec_zero, zero_sub, zero_smul, add_zero] at h
    exact neg_eq_zero.1 h
  have hu0 : z.u0 = 0 := by
    apply hB
    simpa using hBu0
  have hu1 : z.u1 = 0 := by
    apply hB
    simpa using hBu1
  exact TwoCellState.ext hc0 hu0 hc1 hu1 hmu

/-- Both scalar face-moment rows (`L_0`, `L_1`) of the reference diagonal. -/
noncomputable def sharedMomentRows : Fin 2 → Fin 8 → ℝ :=
  fun m j => if m = 0 then (dofMatrix 2 j : ℝ) else (dofMatrix 3 j : ℝ)

/-- State for the two-cell KKT system with the full `r = 1` shared-face
normal-moment pair. -/
structure TwoCellStateFull where
  c0 : Fin 8 → ℝ
  u0 : Fin 3 → ℝ
  c1 : Fin 8 → ℝ
  u1 : Fin 3 → ℝ
  mu0 : ℝ
  mu1 : ℝ

instance : Add TwoCellStateFull where
  add z w :=
    { c0 := z.c0 + w.c0, u0 := z.u0 + w.u0,
      c1 := z.c1 + w.c1, u1 := z.u1 + w.u1,
      mu0 := z.mu0 + w.mu0, mu1 := z.mu1 + w.mu1 }

instance : Zero TwoCellStateFull where
  zero := { c0 := 0, u0 := 0, c1 := 0, u1 := 0, mu0 := 0, mu1 := 0 }

instance : SMul ℝ TwoCellStateFull where
  smul s z :=
    { c0 := s • z.c0, u0 := s • z.u0,
      c1 := s • z.c1, u1 := s • z.u1,
      mu0 := s * z.mu0, mu1 := s * z.mu1 }

@[simp] theorem TwoCellStateFull.add_c0 (z w : TwoCellStateFull) :
    (z + w).c0 = z.c0 + w.c0 := rfl
@[simp] theorem TwoCellStateFull.add_u0 (z w : TwoCellStateFull) :
    (z + w).u0 = z.u0 + w.u0 := rfl
@[simp] theorem TwoCellStateFull.add_c1 (z w : TwoCellStateFull) :
    (z + w).c1 = z.c1 + w.c1 := rfl
@[simp] theorem TwoCellStateFull.add_u1 (z w : TwoCellStateFull) :
    (z + w).u1 = z.u1 + w.u1 := rfl
@[simp] theorem TwoCellStateFull.add_mu0 (z w : TwoCellStateFull) :
    (z + w).mu0 = z.mu0 + w.mu0 := rfl
@[simp] theorem TwoCellStateFull.add_mu1 (z w : TwoCellStateFull) :
    (z + w).mu1 = z.mu1 + w.mu1 := rfl
@[simp] theorem TwoCellStateFull.smul_c0 (s : ℝ) (z : TwoCellStateFull) :
    (s • z).c0 = s • z.c0 := rfl
@[simp] theorem TwoCellStateFull.smul_u0 (s : ℝ) (z : TwoCellStateFull) :
    (s • z).u0 = s • z.u0 := rfl
@[simp] theorem TwoCellStateFull.smul_c1 (s : ℝ) (z : TwoCellStateFull) :
    (s • z).c1 = s • z.c1 := rfl
@[simp] theorem TwoCellStateFull.smul_u1 (s : ℝ) (z : TwoCellStateFull) :
    (s • z).u1 = s • z.u1 := rfl
@[simp] theorem TwoCellStateFull.smul_mu0 (s : ℝ) (z : TwoCellStateFull) :
    (s • z).mu0 = s * z.mu0 := rfl
@[simp] theorem TwoCellStateFull.smul_mu1 (s : ℝ) (z : TwoCellStateFull) :
    (s • z).mu1 = s * z.mu1 := rfl

@[ext]
theorem TwoCellStateFull.ext {z w : TwoCellStateFull}
    (hc0 : z.c0 = w.c0) (hu0 : z.u0 = w.u0)
    (hc1 : z.c1 = w.c1) (hu1 : z.u1 = w.u1)
    (hm0 : z.mu0 = w.mu0) (hm1 : z.mu1 = w.mu1) :
    z = w := by
  cases z
  cases w
  simp_all

@[simp] theorem TwoCellStateFull.zero_c0 :
    (0 : TwoCellStateFull).c0 = 0 := rfl
@[simp] theorem TwoCellStateFull.zero_u0 :
    (0 : TwoCellStateFull).u0 = 0 := rfl
@[simp] theorem TwoCellStateFull.zero_c1 :
    (0 : TwoCellStateFull).c1 = 0 := rfl
@[simp] theorem TwoCellStateFull.zero_u1 :
    (0 : TwoCellStateFull).u1 = 0 := rfl
@[simp] theorem TwoCellStateFull.zero_mu0 :
    (0 : TwoCellStateFull).mu0 = 0 := rfl
@[simp] theorem TwoCellStateFull.zero_mu1 :
    (0 : TwoCellStateFull).mu1 = 0 := rfl

instance : AddCommMonoid TwoCellStateFull where
  add := (· + ·)
  zero := 0
  add_assoc := by
    intro x y z
    apply TwoCellStateFull.ext <;> simp [add_assoc]
  zero_add := by
    intro x
    apply TwoCellStateFull.ext <;> simp
  add_zero := by
    intro x
    apply TwoCellStateFull.ext <;> simp
  add_comm := by
    intro x y
    apply TwoCellStateFull.ext <;> simp [add_comm]
  nsmul := nsmulRec

instance : Module ℝ TwoCellStateFull where
  smul := (· • ·)
  one_smul := by
    intro x
    apply TwoCellStateFull.ext <;> simp
  mul_smul := by
    intro x y z
    apply TwoCellStateFull.ext <;> simp [smul_smul, mul_assoc]
  smul_zero := by
    intro x
    apply TwoCellStateFull.ext <;> simp
  smul_add := by
    intro x y z
    apply TwoCellStateFull.ext <;> simp [smul_add, mul_add]
  add_smul := by
    intro x y z
    apply TwoCellStateFull.ext <;> simp [add_smul, add_mul]
  zero_smul := by
    intro x
    apply TwoCellStateFull.ext <;> simp

instance : Neg TwoCellStateFull where
  neg z :=
    { c0 := -z.c0, u0 := -z.u0,
      c1 := -z.c1, u1 := -z.u1,
      mu0 := -z.mu0, mu1 := -z.mu1 }

instance : Sub TwoCellStateFull where
  sub z w := z + -w

@[simp] theorem TwoCellStateFull.neg_c0 (z : TwoCellStateFull) :
    (-z).c0 = -z.c0 := rfl
@[simp] theorem TwoCellStateFull.neg_u0 (z : TwoCellStateFull) :
    (-z).u0 = -z.u0 := rfl
@[simp] theorem TwoCellStateFull.neg_c1 (z : TwoCellStateFull) :
    (-z).c1 = -z.c1 := rfl
@[simp] theorem TwoCellStateFull.neg_u1 (z : TwoCellStateFull) :
    (-z).u1 = -z.u1 := rfl
@[simp] theorem TwoCellStateFull.neg_mu0 (z : TwoCellStateFull) :
    (-z).mu0 = -z.mu0 := rfl
@[simp] theorem TwoCellStateFull.neg_mu1 (z : TwoCellStateFull) :
    (-z).mu1 = -z.mu1 := rfl

instance : AddCommGroup TwoCellStateFull where
  add := (· + ·)
  zero := 0
  neg := fun z => -z
  sub := fun z w => z - w
  add_assoc := by
    intro x y z
    apply TwoCellStateFull.ext <;> simp [add_assoc]
  zero_add := by
    intro x
    apply TwoCellStateFull.ext <;> simp
  add_zero := by
    intro x
    apply TwoCellStateFull.ext <;> simp
  add_comm := by
    intro x y
    apply TwoCellStateFull.ext <;> simp [add_comm]
  nsmul := nsmulRec
  neg_add_cancel := by
    intro x
    apply TwoCellStateFull.ext <;> simp
  sub_eq_add_neg := by
    intro x y
    rfl
  zsmul := zsmulRec


/-- Two-cell KKT with both shared-face moments. -/
noncomputable def twoCellKKTFull (a b c : ℝ) (z : TwoCellStateFull) :
    TwoCellStateFull :=
  let W := rt1MassMatrix a b c
  let B := constraintMatrixRT1
  let s0 := sharedMomentRows 0
  let s1 := sharedMomentRows 1
  {
    c0 := W.mulVec z.c0 - B.mulVec z.u0 + z.mu0 • s0 + z.mu1 • s1
    u0 := -(Bᵀ).mulVec z.c0
    c1 := W.mulVec z.c1 - B.mulVec z.u1 + z.mu0 • s0 + z.mu1 • s1
    u1 := -(Bᵀ).mulVec z.c1
    mu0 := dotProduct s0 z.c0 + dotProduct s0 z.c1
    mu1 := dotProduct s1 z.c0 + dotProduct s1 z.c1
  }

theorem twoCellKKTFull_eq_zero {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) (z : TwoCellStateFull)
    (hz : twoCellKKTFull a b c z =
      { c0 := 0, u0 := 0, c1 := 0, u1 := 0, mu0 := 0, mu1 := 0 }) :
    z = { c0 := 0, u0 := 0, c1 := 0, u1 := 0, mu0 := 0, mu1 := 0 } := by
  let W := rt1MassMatrix a b c
  let B := constraintMatrixRT1
  let s0 := sharedMomentRows 0
  let s1 := sharedMomentRows 1
  have hW : QuadPosDef W := rt1MassMatrix_quadPosDef ha hdet
  have hB : Function.Injective B.mulVec := constraintMatrixRT1_mulVec_injective
  have hR0 : W.mulVec z.c0 - B.mulVec z.u0 + z.mu0 • s0 + z.mu1 • s1 = 0 := by
    simpa [twoCellKKTFull, W, B, s0, s1] using congrArg TwoCellStateFull.c0 hz
  have hP0 : -(Bᵀ).mulVec z.c0 = 0 := by
    simpa [twoCellKKTFull, W, B, s0, s1] using congrArg TwoCellStateFull.u0 hz
  have hR1 : W.mulVec z.c1 - B.mulVec z.u1 + z.mu0 • s0 + z.mu1 • s1 = 0 := by
    simpa [twoCellKKTFull, W, B, s0, s1] using congrArg TwoCellStateFull.c1 hz
  have hP1 : -(Bᵀ).mulVec z.c1 = 0 := by
    simpa [twoCellKKTFull, W, B, s0, s1] using congrArg TwoCellStateFull.u1 hz
  have hG0 : dotProduct s0 z.c0 + dotProduct s0 z.c1 = 0 := by
    simpa [twoCellKKTFull, W, B, s0, s1] using congrArg TwoCellStateFull.mu0 hz
  have hG1 : dotProduct s1 z.c0 + dotProduct s1 z.c1 = 0 := by
    simpa [twoCellKKTFull, W, B, s0, s1] using congrArg TwoCellStateFull.mu1 hz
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
  have hE0 : dotProduct z.c0 (W.mulVec z.c0) +
      z.mu0 * dotProduct s0 z.c0 + z.mu1 * dotProduct s1 z.c0 = 0 := by
    have h := congrArg (fun v : Fin 8 → ℝ => dotProduct z.c0 v) hR0
    simp [dotProduct_sub, dotProduct_add, dotProduct_smul, hdotB0,
      smul_eq_mul, mul_add] at h
    rw [dotProduct_comm z.c0 s0, dotProduct_comm z.c0 s1] at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  have hE1 : dotProduct z.c1 (W.mulVec z.c1) +
      z.mu0 * dotProduct s0 z.c1 + z.mu1 * dotProduct s1 z.c1 = 0 := by
    have h := congrArg (fun v : Fin 8 → ℝ => dotProduct z.c1 v) hR1
    simp [dotProduct_sub, dotProduct_add, dotProduct_smul, hdotB1,
      smul_eq_mul, mul_add] at h
    rw [dotProduct_comm z.c1 s0, dotProduct_comm z.c1 s1] at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  have hE_sum : dotProduct z.c0 (W.mulVec z.c0) +
      dotProduct z.c1 (W.mulVec z.c1) = 0 := by
    have hsum := congrArg₂ (· + ·) hE0 hE1
    have hmu : z.mu0 * dotProduct s0 z.c0 + z.mu0 * dotProduct s0 z.c1 +
        z.mu1 * dotProduct s1 z.c0 + z.mu1 * dotProduct s1 z.c1 = 0 := by
      calc
        z.mu0 * dotProduct s0 z.c0 + z.mu0 * dotProduct s0 z.c1 +
            z.mu1 * dotProduct s1 z.c0 + z.mu1 * dotProduct s1 z.c1
          = z.mu0 * (dotProduct s0 z.c0 + dotProduct s0 z.c1) +
              z.mu1 * (dotProduct s1 z.c0 + dotProduct s1 z.c1) := by ring
        _ = 0 := by rw [hG0, hG1, mul_zero, mul_zero, add_zero]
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
  have hR0' : B.mulVec z.u0 = z.mu0 • s0 + z.mu1 • s1 := by
    have h := hR0
    rw [hc0, Matrix.mulVec_zero, zero_sub] at h
    calc
      B.mulVec z.u0 = B.mulVec z.u0 + 0 := by simp
      _ = B.mulVec z.u0 + (-(B.mulVec z.u0) + z.mu0 • s0 + z.mu1 • s1) := by
        rw [h]
      _ = z.mu0 • s0 + z.mu1 • s1 := by abel
  have hcoord0 : (B.mulVec z.u0) 0 = 0 := by
    simp [B, constraintMatrixRT1, divergenceMatrixRT1, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_three]
  have hcoord2 : (B.mulVec z.u0) 2 = 0 := by
    simp [B, constraintMatrixRT1, divergenceMatrixRT1, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_three]
  have hm0 : z.mu0 = 0 := by
    have h0 := congrFun hR0' 0
    simp [s0, s1, sharedMomentRows, dofMatrix, hcoord0] at h0
    exact h0.symm
  have hm1 : z.mu1 = 0 := by
    have h2 := congrFun hR0' 2
    simp [hm0, s0, s1, sharedMomentRows, dofMatrix, hcoord2] at h2
    exact h2
  have hBu0 : B.mulVec z.u0 = 0 := by
    simpa [hm0, hm1] using hR0'
  have hBu1 : B.mulVec z.u1 = 0 := by
    have h := hR1
    rw [hc1, hm0, hm1, Matrix.mulVec_zero, zero_sub, zero_smul, zero_smul,
      add_zero, add_zero] at h
    exact neg_eq_zero.1 h
  have hu0 : z.u0 = 0 := by
    apply hB
    simpa using hBu0
  have hu1 : z.u1 = 0 := by
    apply hB
    simpa using hBu1
  exact TwoCellStateFull.ext hc0 hu0 hc1 hu1 hm0 hm1

set_option maxHeartbeats 1000000 in
theorem twoCellKKTFull_add (a b c : ℝ) (z w : TwoCellStateFull) :
    twoCellKKTFull a b c (z + w) =
      twoCellKKTFull a b c z + twoCellKKTFull a b c w := by
  apply TwoCellStateFull.ext <;>
    simp [twoCellKKTFull, Matrix.mulVec_add, add_smul, sub_eq_add_neg, add_assoc,
      add_left_comm, add_comm] <;>
    abel

set_option maxHeartbeats 1000000 in
theorem twoCellKKTFull_smul (a b c : ℝ) (s : ℝ) (z : TwoCellStateFull) :
    twoCellKKTFull a b c (s • z) = s • twoCellKKTFull a b c z := by
  apply TwoCellStateFull.ext <;>
    simp [twoCellKKTFull, Matrix.mulVec_smul, smul_sub, smul_add, mul_smul,
      mul_add] <;>
    abel

noncomputable def twoCellStateSub (z w : TwoCellStateFull) : TwoCellStateFull :=
  z + (-1 : ℝ) • w

theorem twoCellKKTFull_sub (a b c : ℝ) (z w : TwoCellStateFull) :
    twoCellKKTFull a b c (twoCellStateSub z w) =
      twoCellStateSub (twoCellKKTFull a b c z) (twoCellKKTFull a b c w) := by
  unfold twoCellStateSub
  rw [twoCellKKTFull_add, twoCellKKTFull_smul]

theorem twoCellKKTFull_injective {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Injective (twoCellKKTFull a b c) := by
  intro z w h
  have hsub : twoCellKKTFull a b c (twoCellStateSub z w) =
      { c0 := 0, u0 := 0, c1 := 0, u1 := 0, mu0 := 0, mu1 := 0 } := by
    rw [twoCellKKTFull_sub, h]
    apply TwoCellStateFull.ext <;>
      simp [twoCellStateSub]
  have hd := twoCellKKTFull_eq_zero ha hdet (twoCellStateSub z w) hsub
  have hc0 : z.c0 = w.c0 := by
    have h' := congrArg TwoCellStateFull.c0 hd
    have : z.c0 + (-1 : ℝ) • w.c0 = 0 := by
      simpa [twoCellStateSub] using h'
    have htmp : z.c0 - w.c0 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hu0 : z.u0 = w.u0 := by
    have h' := congrArg TwoCellStateFull.u0 hd
    have : z.u0 + (-1 : ℝ) • w.u0 = 0 := by
      simpa [twoCellStateSub] using h'
    have htmp : z.u0 - w.u0 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hc1 : z.c1 = w.c1 := by
    have h' := congrArg TwoCellStateFull.c1 hd
    have : z.c1 + (-1 : ℝ) • w.c1 = 0 := by
      simpa [twoCellStateSub] using h'
    have htmp : z.c1 - w.c1 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hu1 : z.u1 = w.u1 := by
    have h' := congrArg TwoCellStateFull.u1 hd
    have : z.u1 + (-1 : ℝ) • w.u1 = 0 := by
      simpa [twoCellStateSub] using h'
    have htmp : z.u1 - w.u1 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hm0 : z.mu0 = w.mu0 := by
    have h' := congrArg TwoCellStateFull.mu0 hd
    have : z.mu0 + (-1 : ℝ) * w.mu0 = 0 := by
      simpa [twoCellStateSub] using h'
    have htmp : z.mu0 - w.mu0 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  have hm1 : z.mu1 = w.mu1 := by
    have h' := congrArg TwoCellStateFull.mu1 hd
    have : z.mu1 + (-1 : ℝ) * w.mu1 = 0 := by
      simpa [twoCellStateSub] using h'
    have htmp : z.mu1 - w.mu1 = 0 := by simpa [sub_eq_add_neg] using this
    exact sub_eq_zero.mp htmp
  exact TwoCellStateFull.ext hc0 hu0 hc1 hu1 hm0 hm1

noncomputable def twoCellStateFullToProd :
    TwoCellStateFull →ₗ[ℝ]
      ((Fin 8 → ℝ) × (Fin 3 → ℝ) × (Fin 8 → ℝ) × (Fin 3 → ℝ) ×
        (Fin 2 → ℝ)) where
  toFun z := (z.c0, z.u0, z.c1, z.u1, ![z.mu0, z.mu1])
  map_add' := by
    intro z w
    apply Prod.ext
    · exact TwoCellStateFull.add_c0 z w
    apply Prod.ext
    · exact TwoCellStateFull.add_u0 z w
    apply Prod.ext
    · exact TwoCellStateFull.add_c1 z w
    apply Prod.ext
    · exact TwoCellStateFull.add_u1 z w
    · funext i
      fin_cases i <;> simp [TwoCellStateFull.add_mu0,
        TwoCellStateFull.add_mu1]
  map_smul' := by
    intro s z
    apply Prod.ext
    · exact TwoCellStateFull.smul_c0 s z
    apply Prod.ext
    · exact TwoCellStateFull.smul_u0 s z
    apply Prod.ext
    · exact TwoCellStateFull.smul_c1 s z
    apply Prod.ext
    · exact TwoCellStateFull.smul_u1 s z
    · funext i
      fin_cases i <;> simp [TwoCellStateFull.smul_mu0,
        TwoCellStateFull.smul_mu1]

theorem twoCellStateFullToProd_injective :
    Function.Injective twoCellStateFullToProd := by
  intro z w h
  have h0 := congrArg (fun t =>
    (t : (Fin 8 → ℝ) × (Fin 3 → ℝ) × (Fin 8 → ℝ) × (Fin 3 → ℝ) ×
      (Fin 2 → ℝ)).1) h
  have h1 := congrArg (fun t =>
    (t : (Fin 8 → ℝ) × (Fin 3 → ℝ) × (Fin 8 → ℝ) × (Fin 3 → ℝ) ×
      (Fin 2 → ℝ)).2.1) h
  have h2 := congrArg (fun t =>
    (t : (Fin 8 → ℝ) × (Fin 3 → ℝ) × (Fin 8 → ℝ) × (Fin 3 → ℝ) ×
      (Fin 2 → ℝ)).2.2.1) h
  have h3 := congrArg (fun t =>
    (t : (Fin 8 → ℝ) × (Fin 3 → ℝ) × (Fin 8 → ℝ) × (Fin 3 → ℝ) ×
      (Fin 2 → ℝ)).2.2.2.1) h
  have hm := congrArg (fun t =>
    (t : (Fin 8 → ℝ) × (Fin 3 → ℝ) × (Fin 8 → ℝ) × (Fin 3 → ℝ) ×
      (Fin 2 → ℝ)).2.2.2.2) h
  have hm0 := congrFun hm 0
  have hm1 := congrFun hm 1
  simp [twoCellStateFullToProd] at h0 h1 h2 h3 hm0 hm1
  exact TwoCellStateFull.ext h0 h1 h2 h3 hm0 hm1

instance : FiniteDimensional ℝ TwoCellStateFull :=
  FiniteDimensional.of_injective twoCellStateFullToProd
    twoCellStateFullToProd_injective

noncomputable def twoCellKKTFullLinear (a b c : ℝ) :
    TwoCellStateFull →ₗ[ℝ] TwoCellStateFull where
  toFun := twoCellKKTFull a b c
  map_add' := twoCellKKTFull_add a b c
  map_smul' := twoCellKKTFull_smul a b c

theorem twoCellKKTFull_bijective {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective (twoCellKKTFull a b c) := by
  refine ⟨twoCellKKTFull_injective ha hdet, ?_⟩
  have hinj : Function.Injective (twoCellKKTFullLinear a b c) :=
    twoCellKKTFull_injective ha hdet
  exact (LinearMap.injective_iff_surjective
    (f := twoCellKKTFullLinear a b c)).mp hinj

theorem twoCellKKTFull_exists_unique {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    ∀ rhs, ∃! z, twoCellKKTFull a b c z = rhs := by
  intro rhs
  have hb := twoCellKKTFull_bijective ha hdet
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

/-- Positive definiteness of the product-cell flux energy for two reference
cells with the actual constant-tensor mass matrix. -/
theorem twoCellEnergy_pos {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) (v0 v1 : Fin 8 → ℝ)
    (hv : v0 ≠ 0 ∨ v1 ≠ 0) :
    0 < dotProduct v0 ((rt1MassMatrix a b c).mulVec v0)
      + dotProduct v1 ((rt1MassMatrix a b c).mulVec v1) := by
  have hW : QuadPosDef (rt1MassMatrix a b c) :=
    rt1MassMatrix_quadPosDef ha hdet
  have hnonneg : 0 ≤ dotProduct v0 ((rt1MassMatrix a b c).mulVec v0) ∧
      0 ≤ dotProduct v1 ((rt1MassMatrix a b c).mulVec v1) := by
    constructor
    · by_cases h0 : v0 = 0
      · simp [h0]
      · exact le_of_lt (hW.2 v0 h0)
    · by_cases h1 : v1 = 0
      · simp [h1]
      · exact le_of_lt (hW.2 v1 h1)
  rcases hv with h0 | h1
  · have hpos := hW.2 v0 h0
    linarith
  · have hpos := hW.2 v1 h1
    linarith

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.twoCellKKT_eq_zero
#print axioms HOFVM.PFRTTri.twoCellKKTFull_eq_zero
#print axioms HOFVM.PFRTTri.twoCellKKTFull_injective
#print axioms HOFVM.PFRTTri.twoCellKKTFull_bijective
#print axioms HOFVM.PFRTTri.twoCellKKTFull_exists_unique
