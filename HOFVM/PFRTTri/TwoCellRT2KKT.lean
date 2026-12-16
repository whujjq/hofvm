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

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.twoCellRT2KKT_eq_zero
