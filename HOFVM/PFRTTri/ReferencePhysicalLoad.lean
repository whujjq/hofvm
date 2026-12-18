/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRealMomentFunctional
import HOFVM.PFRTTri.ReferenceWeakConstraintBridge

/-!
# Reference-cell physical load moments for the mixed RT scheme

This file defines the real reference-cell pressure test spaces `P_1` and `P_2`
and their load moment functionals against sufficiently smooth real polynomial
data `f`.  For the reference triangle `T` and test basis `{χᵢ}` the load vector
is

`loadVector f = (fun i => ∫_T f χᵢ)`.

The integral is the existing real symbolic moment functional `triIntegralR`
from `ScalarMonomialEnergy.lean`, which in turn is the real cast of the rational
monomial integral machinery.  We prove:

* linearity of the load vector in `f` (both pointwise and as a linear map);
* expansion of the load pairing in a pressure coefficient vector and equality
  with the `L²` pairing against the corresponding pressure polynomial;
* compatibility with rational `triIntegral` data through `mapRatToReal`;
* the load moment matrix of the pressure basis `{χᵢ}` is exactly the pressure
  mass matrix `pressureMassMatrixP1` / `pressureMassMatrixP2`;
* consequently the weak constraint matrices factor as
  `weakConstraintMatrixRT1 = constraintMatrixRT1 * loadMomentMatrixP1` and
  `weakConstraintMatrixRT2 = constraintMatrixRT2R * loadMomentMatrixP2`;
* the reference-cell source right-hand side `(fFlux, loadVector f)` is a linear
  functional of `f` and is solvable in the reference-cell KKT systems (both the
  unweighted and weak mass-weighted constraints).

This is the reference-cell load-moment layer only; the global solution
operator, global error equation and physical Piola pullback remain separate
obligations.
-/

namespace HOFVM.PFRTTri

open MvPolynomial Matrix
open scoped BigOperators

/-! ## Real pressure test spaces `P_1` and `P_2` -/

/-- Reference-cell `P_1` pressure test basis `{1, x, y}`. -/
noncomputable def pressureBasisP1 : Fin 3 → R2PolyR :=
  ![1, X 0, X 1]

/-- Reference-cell `P_2` pressure test basis `{1, x, y, x², xy, y²}`. -/
noncomputable def pressureBasisP2 : Fin 6 → R2PolyR :=
  ![1, X 0, X 1, X 0 ^ 2, X 0 * X 1, X 1 ^ 2]

/-- The rational `P_1` pressure basis `{1, x, y}`. -/
noncomputable def pressureBasisP1Rat : Fin 3 → R2Poly :=
  ![1, X 0, X 1]

/-- The rational `P_2` pressure basis `{1, x, y, x², xy, y²}`. -/
noncomputable def pressureBasisP2Rat : Fin 6 → R2Poly :=
  ![1, X 0, X 1, X 0 ^ 2, X 0 * X 1, X 1 ^ 2]

lemma pressureBasisP2_eq_scalarMonomials :
    pressureBasisP2 = scalarMonomials := rfl

/-- A general reference `P_1` pressure polynomial in coefficient form. -/
noncomputable def pressurePolyP1 (c : Fin 3 → ℝ) : R2PolyR :=
  ∑ i : Fin 3, c i • pressureBasisP1 i

/-- A general reference `P_2` pressure polynomial in coefficient form. -/
noncomputable def pressurePolyP2 (c : Fin 6 → ℝ) : R2PolyR :=
  ∑ i : Fin 6, c i • pressureBasisP2 i

lemma pressureBasisP1_mapRatToReal (i : Fin 3) :
    mapRatToReal (pressureBasisP1Rat i) = pressureBasisP1 i := by
  fin_cases i <;>
    simp [pressureBasisP1Rat, pressureBasisP1, mapRatToReal]

lemma pressureBasisP2_mapRatToReal (i : Fin 6) :
    mapRatToReal (pressureBasisP2Rat i) = pressureBasisP2 i := by
  fin_cases i <;>
    simp [pressureBasisP2Rat, pressureBasisP2, mapRatToReal]

/-! ## Load moment functionals -/

/-- Real reference-cell `P_1` load moment `(f, χᵢ)_T = ∫_T f χᵢ`. -/
noncomputable def loadMomentP1 (f : R2PolyR) (i : Fin 3) : ℝ :=
  triIntegralR (f * pressureBasisP1 i)

/-- Real reference-cell `P_2` load moment `(f, χᵢ)_T = ∫_T f χᵢ`. -/
noncomputable def loadMomentP2 (f : R2PolyR) (i : Fin 6) : ℝ :=
  triIntegralR (f * pressureBasisP2 i)

/-- Reference-cell `P_1` load vector `f ↦ ((f, χ₀), (f, χ₁), (f, χ₂))`. -/
noncomputable def loadVectorP1 (f : R2PolyR) : Fin 3 → ℝ :=
  fun i => loadMomentP1 f i

/-- Reference-cell `P_2` load vector `f ↦ ((f, χ_i))_{i=0}^5`. -/
noncomputable def loadVectorP2 (f : R2PolyR) : Fin 6 → ℝ :=
  fun i => loadMomentP2 f i

/-! ## Linearity of the load vector functionals -/

lemma loadMomentP1_add (f g : R2PolyR) (i : Fin 3) :
    loadMomentP1 (f + g) i = loadMomentP1 f i + loadMomentP1 g i := by
  simp [loadMomentP1, add_mul, triIntegralR, polyMomentR_add]

lemma loadMomentP1_smul (a : ℝ) (f : R2PolyR) (i : Fin 3) :
    loadMomentP1 (a • f) i = a * loadMomentP1 f i := by
  unfold loadMomentP1
  have h : (a • f) * pressureBasisP1 i = a • (f * pressureBasisP1 i) := by
    simp [smul_eq_C_mul, mul_assoc]
  rw [h]
  simp [triIntegralR, polyMomentR_smul]

lemma loadMomentP2_add (f g : R2PolyR) (i : Fin 6) :
    loadMomentP2 (f + g) i = loadMomentP2 f i + loadMomentP2 g i := by
  simp [loadMomentP2, add_mul, triIntegralR, polyMomentR_add]

lemma loadMomentP2_smul (a : ℝ) (f : R2PolyR) (i : Fin 6) :
    loadMomentP2 (a • f) i = a * loadMomentP2 f i := by
  unfold loadMomentP2
  have h : (a • f) * pressureBasisP2 i = a • (f * pressureBasisP2 i) := by
    simp [smul_eq_C_mul, mul_assoc]
  rw [h]
  simp [triIntegralR, polyMomentR_smul]

lemma loadVectorP1_add (f g : R2PolyR) :
    loadVectorP1 (f + g) = loadVectorP1 f + loadVectorP1 g := by
  funext i
  simp [loadVectorP1, loadMomentP1_add]

lemma loadVectorP1_smul (a : ℝ) (f : R2PolyR) :
    loadVectorP1 (a • f) = a • loadVectorP1 f := by
  funext i
  simp [loadVectorP1, loadMomentP1_smul, smul_eq_mul]

lemma loadVectorP2_add (f g : R2PolyR) :
    loadVectorP2 (f + g) = loadVectorP2 f + loadVectorP2 g := by
  funext i
  simp [loadVectorP2, loadMomentP2_add]

lemma loadVectorP2_smul (a : ℝ) (f : R2PolyR) :
    loadVectorP2 (a • f) = a • loadVectorP2 f := by
  funext i
  simp [loadVectorP2, loadMomentP2_smul, smul_eq_mul]

/-- The reference-cell `P_1` load functional as a linear map. -/
noncomputable def loadFunctionalP1 : R2PolyR →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := loadVectorP1
  map_add' := loadVectorP1_add
  map_smul' := loadVectorP1_smul

/-- The reference-cell `P_2` load functional as a linear map. -/
noncomputable def loadFunctionalP2 : R2PolyR →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := loadVectorP2
  map_add' := loadVectorP2_add
  map_smul' := loadVectorP2_smul

/-! ## Pairing with pressure polynomials -/

theorem loadVectorP1_dot_pressurePoly (f : R2PolyR) (c : Fin 3 → ℝ) :
    (∑ i : Fin 3, c i * loadVectorP1 f i) =
      triIntegralR (f * pressurePolyP1 c) := by
  have h : f * pressurePolyP1 c =
      ∑ i : Fin 3, c i • (f * pressureBasisP1 i) := by
    simp [pressurePolyP1, Finset.mul_sum, smul_eq_C_mul, mul_assoc,
      mul_comm]
  have h2 : (∑ i : Fin 3, c i * loadVectorP1 f i) =
      ∑ i : Fin 3, c i * triIntegralR (f * pressureBasisP1 i) := by
    simp [loadVectorP1, loadMomentP1]
  rw [h2, h]
  rw [show triIntegralR (∑ i : Fin 3, c i • (f * pressureBasisP1 i)) =
      ∑ i : Fin 3, c i * triIntegralR (f * pressureBasisP1 i) by
    change triIntegralRLinear (∑ i : Fin 3, c i • (f * pressureBasisP1 i)) = _
    simp [triIntegralRLinear, polyMomentRLinear, triIntegralR, map_sum,
      map_smul, smul_eq_mul]]

theorem loadVectorP2_dot_pressurePoly (f : R2PolyR) (c : Fin 6 → ℝ) :
    (∑ i : Fin 6, c i * loadVectorP2 f i) =
      triIntegralR (f * pressurePolyP2 c) := by
  have h : f * pressurePolyP2 c =
      ∑ i : Fin 6, c i • (f * pressureBasisP2 i) := by
    simp [pressurePolyP2, Finset.mul_sum, smul_eq_C_mul, mul_assoc,
      mul_comm]
  have h2 : (∑ i : Fin 6, c i * loadVectorP2 f i) =
      ∑ i : Fin 6, c i * triIntegralR (f * pressureBasisP2 i) := by
    simp [loadVectorP2, loadMomentP2]
  rw [h2, h]
  rw [show triIntegralR (∑ i : Fin 6, c i • (f * pressureBasisP2 i)) =
      ∑ i : Fin 6, c i * triIntegralR (f * pressureBasisP2 i) by
    change triIntegralRLinear (∑ i : Fin 6, c i • (f * pressureBasisP2 i)) = _
    simp [triIntegralRLinear, polyMomentRLinear, triIntegralR, map_sum,
      map_smul, smul_eq_mul]]

/-! ## Compatibility with rational monomial integrals -/

theorem loadMomentP1_mapRatToReal (f : R2Poly) (i : Fin 3) :
    loadMomentP1 (mapRatToReal f) i =
      ((triIntegral (f * pressureBasisP1Rat i) : ℚ) : ℝ) := by
  unfold loadMomentP1
  rw [← pressureBasisP1_mapRatToReal i, ← map_mul, triIntegralR_mapRatToReal]

theorem loadMomentP2_mapRatToReal (f : R2Poly) (i : Fin 6) :
    loadMomentP2 (mapRatToReal f) i =
      ((triIntegral (f * pressureBasisP2Rat i) : ℚ) : ℝ) := by
  unfold loadMomentP2
  rw [← pressureBasisP2_mapRatToReal i, ← map_mul, triIntegralR_mapRatToReal]

theorem loadVectorP1_mapRatToReal (f : R2Poly) :
    loadVectorP1 (mapRatToReal f) =
      fun i : Fin 3 => ((triIntegral (f * pressureBasisP1Rat i) : ℚ) : ℝ) := by
  funext i
  exact loadMomentP1_mapRatToReal f i

theorem loadVectorP2_mapRatToReal (f : R2Poly) :
    loadVectorP2 (mapRatToReal f) =
      fun i : Fin 6 => ((triIntegral (f * pressureBasisP2Rat i) : ℚ) : ℝ) := by
  funext i
  exact loadMomentP2_mapRatToReal f i

/-! ## Load moment matrices equal the pressure mass matrices -/

/-- Matrix of `P_1` load moments of the pressure basis functions. -/
noncomputable def loadMomentMatrixP1 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => loadMomentP1 (pressureBasisP1 i) j

/-- Matrix of `P_2` load moments of the pressure basis functions. -/
noncomputable def loadMomentMatrixP2 : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => loadMomentP2 (pressureBasisP2 i) j

theorem loadMomentMatrixP1_eq_pressureMassMatrixP1 :
    loadMomentMatrixP1 = pressureMassMatrixP1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [loadMomentMatrixP1, loadMomentP1, pressureBasisP1,
      pressureMassMatrixP1, triIntegralR, polyMomentR_monomial,
      polyMomentR_one, monomialIntegralR, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial] <;>
    norm_num

theorem loadMomentMatrixP2_eq_scalarMomentMatrix :
    loadMomentMatrixP2 = scalarMomentMatrix := by
  ext i j
  simp [loadMomentMatrixP2, loadMomentP2, scalarMomentMatrix,
    pressureBasisP2_eq_scalarMonomials]

theorem loadMomentMatrixP2_eq_pressureMassMatrixP2 :
    loadMomentMatrixP2 = pressureMassMatrixP2 := by
  rw [loadMomentMatrixP2_eq_scalarMomentMatrix,
    scalarMomentMatrix_eq_monomialMassMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [monomialMassMatrix, pressureMassMatrixP2]

/-- Weak `RT_1` constraint equals the unweighted constraint times the load
moment matrix of the `P_1` pressure basis. -/
theorem weakConstraintMatrixRT1_eq_constraintMatrixRT1_mul_loadMomentMatrix :
    weakConstraintMatrixRT1 = constraintMatrixRT1 * loadMomentMatrixP1 := by
  rw [weakConstraintMatrixRT1, loadMomentMatrixP1_eq_pressureMassMatrixP1]

/-- Weak `RT_2` constraint equals the unweighted real constraint times the load
moment matrix of the `P_2` pressure basis. -/
theorem weakConstraintMatrixRT2_eq_constraintMatrixRT2R_mul_loadMomentMatrix :
    weakConstraintMatrixRT2 = constraintMatrixRT2R * loadMomentMatrixP2 := by
  rw [weakConstraintMatrixRT2, loadMomentMatrixP2_eq_pressureMassMatrixP2,
    constraintMatrixRT2Real_eq_constraintMatrixRT2R]

/-! ## Reference-cell source right-hand sides and KKT compatibility -/

/-- Reference-cell `RT_1` source right-hand side: prescribed flux load plus the
`P_1` pressure load moments. -/
noncomputable def referenceSourceRHSRT1 (fFlux : Fin 8 → ℝ) (f : R2PolyR) :
    (Fin 8 → ℝ) × (Fin 3 → ℝ) :=
  (fFlux, loadVectorP1 f)

/-- Reference-cell `RT_2` source right-hand side: prescribed flux load plus the
`P_2` pressure load moments. -/
noncomputable def referenceSourceRHSRT2 (fFlux : Fin 15 → ℝ) (f : R2PolyR) :
    (Fin 15 → ℝ) × (Fin 6 → ℝ) :=
  (fFlux, loadVectorP2 f)

/-- The `RT_1` load functional `f ↦ (0, loadVectorP1 f)` as a linear map into
the reference-cell KKT right-hand side space. -/
noncomputable def referenceLoadFunctionalRT1 :
    R2PolyR →ₗ[ℝ] ((Fin 8 → ℝ) × (Fin 3 → ℝ)) where
  toFun f := (0, loadVectorP1 f)
  map_add' f g := by
    apply Prod.ext
    · simp
    · simp [loadVectorP1_add]
  map_smul' a f := by
    apply Prod.ext
    · simp
    · simp [loadVectorP1_smul]

/-- The `RT_2` load functional `f ↦ (0, loadVectorP2 f)` as a linear map into
the reference-cell KKT right-hand side space. -/
noncomputable def referenceLoadFunctionalRT2 :
    R2PolyR →ₗ[ℝ] ((Fin 15 → ℝ) × (Fin 6 → ℝ)) where
  toFun f := (0, loadVectorP2 f)
  map_add' f g := by
    apply Prod.ext
    · simp
    · simp [loadVectorP2_add]
  map_smul' a f := by
    apply Prod.ext
    · simp
    · simp [loadVectorP2_smul]

lemma referenceSourceRHSRT1_eq_add (fFlux : Fin 8 → ℝ) (f : R2PolyR) :
    referenceSourceRHSRT1 fFlux f =
      (fFlux, 0) + referenceLoadFunctionalRT1 f := by
  apply Prod.ext
  · simp [referenceSourceRHSRT1, referenceLoadFunctionalRT1]
  · funext i
    simp [referenceSourceRHSRT1, referenceLoadFunctionalRT1]

lemma referenceSourceRHSRT2_eq_add (fFlux : Fin 15 → ℝ) (f : R2PolyR) :
    referenceSourceRHSRT2 fFlux f =
      (fFlux, 0) + referenceLoadFunctionalRT2 f := by
  apply Prod.ext
  · simp [referenceSourceRHSRT2, referenceLoadFunctionalRT2]
  · funext i
    simp [referenceSourceRHSRT2, referenceLoadFunctionalRT2]

lemma weakConstraintMatrixRT1_mulVec_injective :
    Function.Injective weakConstraintMatrixRT1.mulVec := by
  rw [weakConstraintMatrixRT1_eq_constraintMatrixRT1_mul_loadMomentMatrix,
    loadMomentMatrixP1_eq_pressureMassMatrixP1]
  exact mulVec_mul_injective constraintMatrixRT1_mulVec_injective
    pressureMassMatrixP1_mulVec_injective

lemma weakConstraintMatrixRT2_mulVec_injective :
    Function.Injective weakConstraintMatrixRT2.mulVec := by
  rw [weakConstraintMatrixRT2_eq_constraintMatrixRT2R_mul_loadMomentMatrix,
    loadMomentMatrixP2_eq_pressureMassMatrixP2]
  have hC : Function.Injective constraintMatrixRT2R.mulVec :=
    constraintMatrixRT2R_mulVec_injective
  exact mulVec_mul_injective hC pressureMassMatrixP2_mulVec_injective

/-- The reference-cell `RT_1` KKT system with unweighted constraint is
uniquely solvable for the physical source right-hand side. -/
theorem referenceRT1_load_kkt_exists_unique {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (fFlux : Fin 8 → ℝ) (f : R2PolyR) :
    ∃! z : (Fin 8 → ℝ) × (Fin 3 → ℝ),
      kktMap (rt1MassMatrix a b c) constraintMatrixRT1 z =
        referenceSourceRHSRT1 fFlux f :=
  referenceRT1_kktMap_exists_unique ha hdet (referenceSourceRHSRT1 fFlux f)

/-- The reference-cell `RT_1` weak-constraint KKT system is uniquely solvable
for the physical source right-hand side. -/
theorem referenceRT1_weak_load_kkt_exists_unique {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (fFlux : Fin 8 → ℝ) (f : R2PolyR) :
    ∃! z : (Fin 8 → ℝ) × (Fin 3 → ℝ),
      kktMap (rt1MassMatrix a b c) weakConstraintMatrixRT1 z =
        referenceSourceRHSRT1 fFlux f := by
  have hb := kktMap_bijective (rt1MassMatrix_quadPosDef ha hdet)
    weakConstraintMatrixRT1_mulVec_injective
  obtain ⟨z, hz⟩ := hb.2 (referenceSourceRHSRT1 fFlux f)
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

/-- The reference-cell `RT_2` KKT system with unweighted constraint is
uniquely solvable for the physical source right-hand side. -/
theorem referenceRT2_load_kkt_exists_unique {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (fFlux : Fin 15 → ℝ) (f : R2PolyR) :
    ∃! z : (Fin 15 → ℝ) × (Fin 6 → ℝ),
      kktMap (rt2MassMatrix a b c) constraintMatrixRT2R z =
        referenceSourceRHSRT2 fFlux f :=
  referenceRT2_kktMap_exists_unique ha hdet (referenceSourceRHSRT2 fFlux f)

/-- The reference-cell `RT_2` weak-constraint KKT system is uniquely solvable
for the physical source right-hand side. -/
theorem referenceRT2_weak_load_kkt_exists_unique {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (fFlux : Fin 15 → ℝ) (f : R2PolyR) :
    ∃! z : (Fin 15 → ℝ) × (Fin 6 → ℝ),
      kktMap (rt2MassMatrix a b c) weakConstraintMatrixRT2 z =
        referenceSourceRHSRT2 fFlux f := by
  have hb := kktMap_bijective (rt2MassMatrix_quadPosDef ha hdet)
    weakConstraintMatrixRT2_mulVec_injective
  obtain ⟨z, hz⟩ := hb.2 (referenceSourceRHSRT2 fFlux f)
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.loadVectorP1_add
#print axioms HOFVM.PFRTTri.loadVectorP1_smul
#print axioms HOFVM.PFRTTri.loadFunctionalP1
#print axioms HOFVM.PFRTTri.loadVectorP2_add
#print axioms HOFVM.PFRTTri.loadVectorP2_smul
#print axioms HOFVM.PFRTTri.loadFunctionalP2
#print axioms HOFVM.PFRTTri.loadVectorP1_dot_pressurePoly
#print axioms HOFVM.PFRTTri.loadVectorP2_dot_pressurePoly
#print axioms HOFVM.PFRTTri.loadVectorP1_mapRatToReal
#print axioms HOFVM.PFRTTri.loadVectorP2_mapRatToReal
#print axioms HOFVM.PFRTTri.loadMomentMatrixP1_eq_pressureMassMatrixP1
#print axioms HOFVM.PFRTTri.loadMomentMatrixP2_eq_pressureMassMatrixP2
#print axioms HOFVM.PFRTTri.weakConstraintMatrixRT1_eq_constraintMatrixRT1_mul_loadMomentMatrix
#print axioms HOFVM.PFRTTri.weakConstraintMatrixRT2_eq_constraintMatrixRT2R_mul_loadMomentMatrix
#print axioms HOFVM.PFRTTri.referenceLoadFunctionalRT1
#print axioms HOFVM.PFRTTri.referenceLoadFunctionalRT2
#print axioms HOFVM.PFRTTri.referenceSourceRHSRT1
#print axioms HOFVM.PFRTTri.referenceSourceRHSRT2
#print axioms HOFVM.PFRTTri.referenceRT1_load_kkt_exists_unique
#print axioms HOFVM.PFRTTri.referenceRT1_weak_load_kkt_exists_unique
#print axioms HOFVM.PFRTTri.referenceRT2_load_kkt_exists_unique
#print axioms HOFVM.PFRTTri.referenceRT2_weak_load_kkt_exists_unique
