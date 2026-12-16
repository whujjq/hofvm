/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineDerivative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Pullback of the divergence under the affine Piola transformation

If `affinePullback J v (qphys j) = (1 / det J) ∑ₗ J j l * qref l`, then the
pullback of `div qphys` equals `(1 / det J) div qref`.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

noncomputable def divVec (q : Fin 2 → R2PolyR) : R2PolyR :=
  ∑ i : Fin 2, MvPolynomial.pderiv i (q i)

theorem affinePullback_divVec
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (qphys qref : Fin 2 → R2PolyR)
    (hq : ∀ j : Fin 2,
      affinePullback J v (qphys j) =
        MvPolynomial.C ((J.det)⁻¹) *
          ∑ l : Fin 2, MvPolynomial.C (J j l) * qref l) :
    affinePullback J v (divVec qphys) =
      MvPolynomial.C ((J.det)⁻¹) * divVec qref := by
  let Jc : Matrix (Fin 2) (Fin 2) R2PolyR := J.map MvPolynomial.C
  let A : Matrix (Fin 2) (Fin 2) R2PolyR := fun j i =>
    affinePullback J v (MvPolynomial.pderiv i (qphys j))
  let B : Matrix (Fin 2) (Fin 2) R2PolyR := fun l k =>
    MvPolynomial.pderiv k (qref l)
  let c : R2PolyR := MvPolynomial.C ((J.det)⁻¹)
  have hchain : A * Jc = c • (Jc * B) := by
    funext j k
    calc
      (A * Jc) j k =
          ∑ i : Fin 2, affinePullback J v (MvPolynomial.pderiv i (qphys j)) *
            MvPolynomial.C (J i k) := by
        rw [Matrix.mul_apply]
        simp [A, Jc]
      _ = ∑ i : Fin 2, MvPolynomial.C (J i k) *
            affinePullback J v (MvPolynomial.pderiv i (qphys j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact mul_comm _ _
      _ = MvPolynomial.pderiv k (affinePullback J v (qphys j)) := by
        rw [pderiv_affinePullback]
      _ = c * ∑ l : Fin 2,
            MvPolynomial.C (J j l) * MvPolynomial.pderiv k (qref l) := by
        rw [hq j]
        simp [c, MvPolynomial.pderiv_C_mul]
      _ = (c • (Jc * B)) j k := by
        rw [Matrix.smul_apply, Matrix.mul_apply]
        simp [Jc, B, c, mul_comm, mul_left_comm, mul_assoc]
  have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) R2PolyR =>
    M * Matrix.adjugate Jc) hchain
  have hleft : (A * Jc) * Matrix.adjugate Jc = Jc.det • A := by
    rw [Matrix.mul_assoc, Matrix.mul_adjugate]
    simp [Matrix.smul_mul]
  have hright : (c • (Jc * B)) * Matrix.adjugate Jc = c • (Jc * B * Matrix.adjugate Jc) := by
    simp [Matrix.smul_mul]
  have hEq : Jc.det • A = c • (Jc * B * Matrix.adjugate Jc) := by
    rw [← hleft, hmul, hright]
  have htrace := congrArg Matrix.trace hEq
  simp only [Matrix.trace_smul] at htrace
  have htraceJ : Matrix.trace (Jc * B * Matrix.adjugate Jc) =
      Jc.det * Matrix.trace B := by
    calc
      Matrix.trace (Jc * B * Matrix.adjugate Jc)
          = Matrix.trace (Matrix.adjugate Jc * (Jc * B)) := by
        rw [Matrix.trace_mul_comm (Jc * B) (Matrix.adjugate Jc)]
      _ = Matrix.trace ((Matrix.adjugate Jc * Jc) * B) := by
        rw [Matrix.mul_assoc]
      _ = Matrix.trace ((Jc.det • (1 : Matrix (Fin 2) (Fin 2) R2PolyR)) * B) := by
        rw [Matrix.adjugate_mul]
      _ = Matrix.trace (Jc.det • B) := by simp
      _ = Jc.det * Matrix.trace B := by
        simp [Matrix.trace_smul]
  rw [htraceJ] at htrace
  have hdetJc : Jc.det = MvPolynomial.C J.det := by
    simp [Jc, Matrix.det_fin_two]
  have hc : c * Jc.det = 1 := by
    rw [hdetJc]
    dsimp [c]
    rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hdet]
    simp
  have htraceA : Matrix.trace A =
      affinePullback J v (divVec qphys) := by
    rw [Matrix.trace_fin_two]
    simp [A, divVec, Fin.sum_univ_two, affinePullback]
  have htraceB : Matrix.trace B = divVec qref := by
    rw [Matrix.trace_fin_two]
    simp [B, divVec, Fin.sum_univ_two]
  rw [htraceA] at htrace
  calc
    affinePullback J v (divVec qphys) =
        (c * Jc.det) * affinePullback J v (divVec qphys) := by
      rw [hc, one_mul]
    _ = c * (Jc.det * affinePullback J v (divVec qphys)) := by ring
    _ = c * (c * (Jc.det * Matrix.trace B)) := by
      rw [show Jc.det * affinePullback J v (divVec qphys) =
          c * (Jc.det * Matrix.trace B) by simpa [mul_assoc] using htrace]
    _ = c * (Matrix.trace B) := by
      have : c * (c * (Jc.det * Matrix.trace B)) =
          (c * Jc.det) * (c * Matrix.trace B) := by ring
      rw [this, hc, one_mul]
    _ = c * divVec qref := by rw [htraceB]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.affinePullback_divVec
