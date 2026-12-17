/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePiolaWeakDivergence

/-!
# Elementary additivity of the affine Piola pullback

The Piola-transported pressure and flux are additive on their reference
arguments; the pressure action on constants and the zero flux are recorded.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

lemma affinePullback_add
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (p q : R2PolyR) :
    affinePullback J v (p + q) =
      affinePullback J v p + affinePullback J v q := by
  simp [affinePullback, map_add]

lemma affinePullback_smul
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (a : ℝ) (p : R2PolyR) :
    affinePullback J v (a • p) = a • affinePullback J v p := by
  simp [affinePullback, map_smul]

lemma piolaPressure_add
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (p q : R2PolyR) :
    piolaPressure J v hdet (p + q) =
      piolaPressure J v hdet p + piolaPressure J v hdet q := by
  apply affinePullback_injective J v hdet
  simp [affinePullback_piolaPressure, affinePullback_add]

lemma piolaPressure_smul
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (a : ℝ) (p : R2PolyR) :
    piolaPressure J v hdet (a • p) = a • piolaPressure J v hdet p := by
  apply affinePullback_injective J v hdet
  rw [affinePullback_piolaPressure, affinePullback_smul, affinePullback_piolaPressure]

lemma piolaFlux_add
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (q1 q2 : Fin 2 → R2PolyR) (j : Fin 2) :
    piolaFlux J v hdet (fun l => q1 l + q2 l) j =
      piolaFlux J v hdet q1 j + piolaFlux J v hdet q2 j := by
  apply affinePullback_injective J v hdet
  rw [affinePullback_piolaFlux, affinePullback_add,
    affinePullback_piolaFlux, affinePullback_piolaFlux]
  simp [piolaReferenceFluxComponent, Finset.sum_add_distrib, mul_add]

lemma piolaFlux_smul
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (a : ℝ) (q : Fin 2 → R2PolyR) (j : Fin 2) :
    piolaFlux J v hdet (fun l => a • q l) j =
      a • piolaFlux J v hdet q j := by
  apply affinePullback_injective J v hdet
  rw [affinePullback_piolaFlux, affinePullback_smul, affinePullback_piolaFlux]
  simp [piolaReferenceFluxComponent, smul_eq_C_mul, mul_add,
    mul_assoc, mul_comm, mul_left_comm]

lemma piolaPressure_const
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (c : ℝ) :
    piolaPressure J v hdet (MvPolynomial.C c) = MvPolynomial.C c := by
  apply affinePullback_injective J v hdet
  rw [affinePullback_piolaPressure]
  simp [affinePullback]

lemma piolaFlux_zero
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (j : Fin 2) :
    piolaFlux J v hdet (fun _ : Fin 2 => (0 : R2PolyR)) j = 0 := by
  apply affinePullback_injective J v hdet
  rw [affinePullback_piolaFlux]
  simp [piolaReferenceFluxComponent, affinePullback]

lemma divVec_add (q1 q2 : Fin 2 → R2PolyR) :
    divVec (fun j => q1 j + q2 j) = divVec q1 + divVec q2 := by
  simp [divVec, Finset.sum_add_distrib]

lemma divVec_smul (a : ℝ) (q : Fin 2 → R2PolyR) :
    divVec (fun j => a • q j) = a • divVec q := by
  simp [divVec]

lemma divVec_zero : divVec (fun _ : Fin 2 => (0 : R2PolyR)) = 0 := by
  simp [divVec]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.affinePullback_add
#print axioms HOFVM.PFRTTri.affinePullback_smul
#print axioms HOFVM.PFRTTri.piolaPressure_add
#print axioms HOFVM.PFRTTri.piolaPressure_smul
#print axioms HOFVM.PFRTTri.piolaFlux_add
#print axioms HOFVM.PFRTTri.piolaFlux_smul
#print axioms HOFVM.PFRTTri.piolaPressure_const
#print axioms HOFVM.PFRTTri.piolaFlux_zero
#print axioms HOFVM.PFRTTri.divVec_add
#print axioms HOFVM.PFRTTri.divVec_smul
#print axioms HOFVM.PFRTTri.divVec_zero
