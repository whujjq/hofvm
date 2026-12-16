/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT1Integrals
import HOFVM.PFRTTri.ScalarMonomialEnergy

/-!
# Casting rational symbolic moments to real symbolic moments

This file defines the coefficient map `R2Poly →+* R2PolyR` from rational to
real reference polynomials and proves that the rational symbolic integral
`triIntegral` casts to the real symbolic integral `triIntegralR`.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

noncomputable def mapRatToReal : R2Poly →+* R2PolyR :=
  MvPolynomial.map (algebraMap ℚ ℝ)

lemma monomialIntegralR_eq_cast (s : Fin 2 →₀ ℕ) :
    monomialIntegralR s = (monomialIntegral s : ℝ) := by
  simp [monomialIntegralR, monomialIntegral]

theorem triIntegralR_mapRatToReal (p : R2Poly) :
    triIntegralR (mapRatToReal p) = (triIntegral p : ℝ) := by
  have hcoeff : ∀ s,
      (MvPolynomial.map (algebraMap ℚ ℝ) p).coeff s =
        algebraMap ℚ ℝ (p.coeff s) := by
    intro s
    exact MvPolynomial.coeff_map (f := algebraMap ℚ ℝ) p s
  have hinj : Function.Injective (algebraMap ℚ ℝ) := by
    intro a b h
    exact_mod_cast h
  have hsupp : (MvPolynomial.map (algebraMap ℚ ℝ) p).support = p.support :=
    MvPolynomial.support_map_of_injective p hinj
  have hsupp' : (MvPolynomial.map (algebraMap ℚ ℝ) p).coeff.support =
      p.coeff.support := by
    simpa [MvPolynomial.support] using hsupp
  simp [triIntegralR, triIntegral, polyMomentR, polyMoment, mapRatToReal,
    hcoeff, hsupp', monomialIntegralR_eq_cast, Finsupp.sum]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.triIntegralR_mapRatToReal
