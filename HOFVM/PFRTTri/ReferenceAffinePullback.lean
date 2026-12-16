/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineChange
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Affine pullback of scalar polynomials

The affine change of variables on scalar polynomials is the substitution
`y ↦ v + J x`.  Its evaluation is the expected affine-composed evaluation.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

noncomputable def affinePullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (p : R2PolyR) : R2PolyR :=
  MvPolynomial.aeval
    (fun i : Fin 2 =>
      MvPolynomial.C (v i) +
        ∑ j : Fin 2, MvPolynomial.C (J i j) * MvPolynomial.X j) p

theorem eval_affinePullback
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v x : Fin 2 → ℝ) (p : R2PolyR) :
    MvPolynomial.eval (fun j : Fin 2 => x j) (affinePullback J v p) =
      MvPolynomial.eval
        (fun i : Fin 2 => v i + ∑ j : Fin 2, J i j * x j) p := by
  unfold affinePullback
  let φ : R2PolyR →+* ℝ :=
    (MvPolynomial.eval (fun j : Fin 2 => x j)).comp
      (MvPolynomial.aeval
        (fun i : Fin 2 =>
          MvPolynomial.C (v i) +
            ∑ j : Fin 2, MvPolynomial.C (J i j) * MvPolynomial.X j)).toRingHom
  let ψ : R2PolyR →+* ℝ :=
    MvPolynomial.eval
      (fun i : Fin 2 => v i + ∑ j : Fin 2, J i j * x j)
  change φ p = ψ p
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [φ, ψ, MvPolynomial.eval_C]
  · intro i
    simp [φ, ψ, MvPolynomial.aeval_X, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      MvPolynomial.eval_sum]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.eval_affinePullback
