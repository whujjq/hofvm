/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT1Integrals

/-!
# Reference-cell local flux balance for `RT_1`

For every scaled reference `RT_1` basis vector, the sum of its three constant
outward normal face moments equals the reference integral of its divergence.
This is the exact local (single-cell) flux-balance identity in the symbolic
integral layer.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

/-- Sum of the three constant outward face-normal moments. -/
noncomputable def totalFaceFlux (q : VecPoly) : ℚ :=
  faceMoment 0 0 q + faceMoment 1 0 q + faceMoment 2 0 q

/-- Reference integral of the divergence of a vector polynomial. -/
noncomputable def divergenceIntegral (q : VecPoly) : ℚ :=
  triIntegral (divRT1 q)

lemma faceMoment_add (edge : Fin 3) (i : Fin 2) (q r : VecPoly) :
    faceMoment edge i (q + r) = faceMoment edge i q + faceMoment edge i r := by
  fin_cases edge <;> simp [faceMoment, polyMoment_add] <;> ring

lemma faceMoment_smul (edge : Fin 3) (i : Fin 2) (a : ℚ) (q : VecPoly) :
    faceMoment edge i (a • q) = a * faceMoment edge i q := by
  fin_cases edge <;> simp [faceMoment, polyMoment_add, polyMoment_smul] <;> ring

theorem totalFaceFlux_add (q r : VecPoly) :
    totalFaceFlux (q + r) = totalFaceFlux q + totalFaceFlux r := by
  simp [totalFaceFlux, faceMoment_add]
  ring

theorem totalFaceFlux_smul (a : ℚ) (q : VecPoly) :
    totalFaceFlux (a • q) = a * totalFaceFlux q := by
  simp [totalFaceFlux, faceMoment_smul]
  ring

theorem divergenceIntegral_add (q r : VecPoly) :
    divergenceIntegral (q + r) = divergenceIntegral q + divergenceIntegral r := by
  simp [divergenceIntegral, divRT1, map_add, triIntegral_add]
  ring

theorem divergenceIntegral_smul (a : ℚ) (q : VecPoly) :
    divergenceIntegral (a • q) = a * divergenceIntegral q := by
  simp [divergenceIntegral, divRT1, map_smul, triIntegral_add, triIntegral_smul]
  ring

noncomputable def totalFaceFluxLinear : VecPoly →ₗ[ℚ] ℚ where
  toFun := totalFaceFlux
  map_add' := totalFaceFlux_add
  map_smul' := totalFaceFlux_smul

noncomputable def divergenceIntegralLinear : VecPoly →ₗ[ℚ] ℚ where
  toFun := divergenceIntegral
  map_add' := divergenceIntegral_add
  map_smul' := divergenceIntegral_smul

theorem basis_local_flux_balance (j : Fin 8) :
    totalFaceFlux (basisRT1 j) = divergenceIntegral (basisRT1 j) := by
  fin_cases j <;>
    simp [totalFaceFlux, divergenceIntegral, faceMoment,
      edgeBottomWeight, edgeDiagWeight, edgeLeftWeight,
      polyMoment_monomial, polyMoment_add, polyMoment_one, polyMoment_zero,
      monomialIntegral, divRT1, triIntegral_one, triIntegral_X,
      triIntegral_add, triIntegral_smul, triIntegral_zero, triIntegral_monomial,
      basisRT1_fst_0, basisRT1_snd_0, basisRT1_fst_1, basisRT1_snd_1,
      basisRT1_fst_2, basisRT1_snd_2, basisRT1_fst_3, basisRT1_snd_3,
      basisRT1_fst_4, basisRT1_snd_4, basisRT1_fst_5, basisRT1_snd_5,
      basisRT1_fst_6, basisRT1_snd_6, basisRT1_fst_7, basisRT1_snd_7,
      MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul_monomial, pow_two] <;>
    norm_num

/-- Local flux balance for every coefficient vector in the reference `RT_1`
span. -/
theorem local_flux_balance (c : Fin 8 → ℚ) :
    totalFaceFlux (basisLin c) = divergenceIntegral (basisLin c) := by
  have h1 : totalFaceFlux (basisLin c) =
      ∑ j : Fin 8, c j * totalFaceFlux (basisRT1 j) := by
    change totalFaceFluxLinear (basisLin c) = _
    simp [basisLin, totalFaceFluxLinear, map_sum, map_smul, smul_eq_mul]
  have h2 : divergenceIntegral (basisLin c) =
      ∑ j : Fin 8, c j * divergenceIntegral (basisRT1 j) := by
    change divergenceIntegralLinear (basisLin c) = _
    simp [basisLin, divergenceIntegralLinear, map_sum, map_smul, smul_eq_mul]
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro j _
  rw [basis_local_flux_balance j]

/-- Two-cell patch conservation: shared-face moment cancellation gives the
global divergence balance.  The shared face is edge `1` of both reference
cells; the shared flux moments have opposite orientation. -/
theorem two_cell_global_flux_balance (c0 c1 : Fin 8 → ℚ)
    (hshare : faceMoment 1 0 (basisLin c0) + faceMoment 1 0 (basisLin c1) = 0) :
    (totalFaceFlux (basisLin c0) - faceMoment 1 0 (basisLin c0))
      + (totalFaceFlux (basisLin c1) - faceMoment 1 0 (basisLin c1))
      = divergenceIntegral (basisLin c0) + divergenceIntegral (basisLin c1) := by
  rw [local_flux_balance c0, local_flux_balance c1]
  linarith

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.basis_local_flux_balance
#print axioms HOFVM.PFRTTri.local_flux_balance
#print axioms HOFVM.PFRTTri.two_cell_global_flux_balance
