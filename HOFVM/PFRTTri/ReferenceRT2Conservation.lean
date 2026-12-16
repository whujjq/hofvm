/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2Moments

/-!
# Reference `r=2` local conservation

For each reference `RT_2` basis vector, the sum of the three constant outward
face moments equals the reference integral of its divergence.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

noncomputable def totalFaceFluxRT2 (q : VecPoly) : ℚ :=
  faceMomentRT2 0 0 q + faceMomentRT2 1 0 q + faceMomentRT2 2 0 q

noncomputable def divergenceIntegralRT2 (q : VecPoly) : ℚ :=
  triIntegral (divRT2 q)

set_option maxHeartbeats 1500000 in
theorem basis_local_flux_balanceRT2 (j : Fin 15) :
    totalFaceFluxRT2 (basisRT2 j) = divergenceIntegralRT2 (basisRT2 j) := by
  fin_cases j <;>
    simp [totalFaceFluxRT2, divergenceIntegralRT2, faceMomentRT2,
      edgeBottomWeightRT2, edgeDiagWeightRT2, edgeLeftWeightRT2,
      polyMoment_monomial, polyMoment_add, polyMoment_one, polyMoment_zero,
      monomialIntegral, divRT2, basisRT2,
      MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul_monomial, pow_two, pow_succ,
      triIntegral_monomial, triIntegral_add, triIntegral_smul,
      triIntegral_one, triIntegral_X, triIntegral_zero,
      Fin.sum_univ_succ] <;>
    norm_num

lemma faceMomentRT2_add (edge : Fin 3) (i : Fin 3) (q r : VecPoly) :
    faceMomentRT2 edge i (q + r) =
      faceMomentRT2 edge i q + faceMomentRT2 edge i r := by
  fin_cases edge <;> simp [faceMomentRT2, polyMoment_add] <;> ring

lemma faceMomentRT2_smul (edge : Fin 3) (i : Fin 3) (a : ℚ) (q : VecPoly) :
    faceMomentRT2 edge i (a • q) = a * faceMomentRT2 edge i q := by
  fin_cases edge <;> simp [faceMomentRT2, polyMoment_add, polyMoment_smul] <;> ring

theorem totalFaceFluxRT2_add (q r : VecPoly) :
    totalFaceFluxRT2 (q + r) =
      totalFaceFluxRT2 q + totalFaceFluxRT2 r := by
  simp [totalFaceFluxRT2, faceMomentRT2_add]
  ring

theorem totalFaceFluxRT2_smul (a : ℚ) (q : VecPoly) :
    totalFaceFluxRT2 (a • q) = a * totalFaceFluxRT2 q := by
  simp [totalFaceFluxRT2, faceMomentRT2_smul]
  ring

theorem divergenceIntegralRT2_add (q r : VecPoly) :
    divergenceIntegralRT2 (q + r) =
      divergenceIntegralRT2 q + divergenceIntegralRT2 r := by
  simp [divergenceIntegralRT2, divRT2, map_add, triIntegral_add]
  ring

theorem divergenceIntegralRT2_smul (a : ℚ) (q : VecPoly) :
    divergenceIntegralRT2 (a • q) = a * divergenceIntegralRT2 q := by
  simp [divergenceIntegralRT2, divRT2, map_smul, triIntegral_add, triIntegral_smul]
  ring

noncomputable def totalFaceFluxRT2Linear : VecPoly →ₗ[ℚ] ℚ where
  toFun := totalFaceFluxRT2
  map_add' := totalFaceFluxRT2_add
  map_smul' := totalFaceFluxRT2_smul

noncomputable def divergenceIntegralRT2Linear : VecPoly →ₗ[ℚ] ℚ where
  toFun := divergenceIntegralRT2
  map_add' := divergenceIntegralRT2_add
  map_smul' := divergenceIntegralRT2_smul

theorem local_flux_balanceRT2 (c : Fin 15 → ℚ) :
    totalFaceFluxRT2 (basisLinRT2 c) =
      divergenceIntegralRT2 (basisLinRT2 c) := by
  have h1 : totalFaceFluxRT2 (basisLinRT2 c) =
      ∑ j : Fin 15, c j * totalFaceFluxRT2 (basisRT2 j) := by
    change totalFaceFluxRT2Linear (basisLinRT2 c) = _
    simp [basisLinRT2, totalFaceFluxRT2Linear, map_sum, map_smul, smul_eq_mul]
  have h2 : divergenceIntegralRT2 (basisLinRT2 c) =
      ∑ j : Fin 15, c j * divergenceIntegralRT2 (basisRT2 j) := by
    change divergenceIntegralRT2Linear (basisLinRT2 c) = _
    simp [basisLinRT2, divergenceIntegralRT2Linear, map_sum, map_smul, smul_eq_mul]
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro j _
  rw [basis_local_flux_balanceRT2 j]

/-- Two-cell global balance once the shared diagonal-face constant moments cancel. -/
theorem two_cell_global_flux_balanceRT2 (c0 c1 : Fin 15 → ℚ)
    (hshare : faceMomentRT2 1 0 (basisLinRT2 c0)
      + faceMomentRT2 1 0 (basisLinRT2 c1) = 0) :
    (totalFaceFluxRT2 (basisLinRT2 c0)
        - faceMomentRT2 1 0 (basisLinRT2 c0))
      + (totalFaceFluxRT2 (basisLinRT2 c1)
        - faceMomentRT2 1 0 (basisLinRT2 c1))
      = divergenceIntegralRT2 (basisLinRT2 c0)
        + divergenceIntegralRT2 (basisLinRT2 c1) := by
  rw [local_flux_balanceRT2 c0, local_flux_balanceRT2 c1]
  linarith

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.basis_local_flux_balanceRT2
#print axioms HOFVM.PFRTTri.local_flux_balanceRT2
#print axioms HOFVM.PFRTTri.two_cell_global_flux_balanceRT2
