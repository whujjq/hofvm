/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic
import HOFVM.PFRTTri.ReferenceRT1

/-!
# Symbolic reference integrals for `RT_1` (P1b, first functional layer)

On the reference triangle this file defines the exact monomial integral
functional

`monomialIntegral s = a! b! / (a+b+2)!`

and extends it linearly to `MvPolynomial (Fin 2) ℚ` as `triIntegral`, using the
finite support of a polynomial.  The first proved fact is the monomial formula
`triIntegral (monomial s c) = c * monomialIntegral s`.

The face/edge integrals and the eventual identification with the explicit
`dofMatrix`/`massMatrixRT1` entries are the next P1b layers.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

/-- Exact integral of `ξ₀^a ξ₁^b` over the reference triangle. -/
noncomputable def monomialIntegral (s : Fin 2 →₀ ℕ) : ℚ :=
  ((Nat.factorial (s 0) * Nat.factorial (s 1) : ℕ) : ℚ) /
    (Nat.factorial (s 0 + s 1 + 2) : ℚ)

/-- Linear extension of the reference-triangle monomial integral to polynomials. -/
noncomputable def triIntegral (p : R2Poly) : ℚ :=
  ∑ s ∈ p.support, p.coeff s * monomialIntegral s

/-- Exact monomial formula for the symbolic reference integral. -/
theorem triIntegral_monomial (s : Fin 2 →₀ ℕ) (c : ℚ) :
    triIntegral (monomial s c) = c * monomialIntegral s := by
  by_cases hc : c = 0
  · simp [triIntegral, monomialIntegral, hc]
  · simp [triIntegral, monomialIntegral, MvPolynomial.support_monomial, hc]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.triIntegral_monomial
