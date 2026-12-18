/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePhysicalLoad
import HOFVM.PFRTTri.ReferenceWeakConstraintBridge

/-!
# Reference-cell pressure `L²` projection onto `P₁` and `P₂`

This file constructs the reference-cell pressure projection associated with the
existing pressure mass matrices `pressureMassMatrixP1` / `pressureMassMatrixP2`
and load vectors `loadVectorP1` / `loadVectorP2`.

For a load vector `b`, the projection coefficients solve the normal equations

`pressureMassMatrixPk *ᵥ c = b`

and the projected pressure polynomial is

`c ↦ ∑ i, c i • χᵢ`.

Because the pressure mass matrices have injective `mulVec` (proved in
`ReferenceWeakConstraintBridge.lean`), the normal equations have a unique
solution for every load vector, which yields linear coefficient and polynomial
projection operators.  We prove:

* injectivity-based bijective inverse maps for the two pressure mass matrices;
* the normal equations `M *ᵥ c = b` and uniqueness of the coefficients;
* the Galerkin equations `∫_T (Π f) χ_j = ∫_T f χ_j` for every pressure test
  basis function `χ_j`;
* linearity (and idempotence/uniqueness) of the projection operators;
* orthogonality `∫_T (Π f - f) q = 0` for every `q` in the corresponding
  pressure polynomial space.

## Relationship to the actual `L²` projection

All pairings here are expressed with the existing symbolic reference-cell moment
functional `triIntegralR`.  For real polynomials this is the reference-cell
integral functional used throughout the development, and the Galerkin equations
proved below are exactly the weak normal equations for orthogonal projection in
that inner product.  If `triIntegralR` is identified with the Lebesgue integral
on the reference triangle `T`, then `pressureProjectionP1` and
`pressureProjectionP2` are the actual `L²(T)` orthogonal projections onto the
spaces spanned by `pressureBasisP1` and `pressureBasisP2`.  No separate
measure-theoretic identity is assumed or asserted in this file; the statements
below are proved directly for `triIntegralR`.
-/

namespace HOFVM.PFRTTri

open Matrix MvPolynomial
open scoped BigOperators

/-! ## Pressure mass matrices as linear equivalences -/

lemma pressureMassMatrixP1_mulVecLin_injective :
    Function.Injective pressureMassMatrixP1.mulVecLin := by
  intro x y hxy
  simp only [Matrix.mulVecLin_apply] at hxy
  exact pressureMassMatrixP1_mulVec_injective hxy

lemma pressureMassMatrixP2_mulVecLin_injective :
    Function.Injective pressureMassMatrixP2.mulVecLin := by
  intro x y hxy
  simp only [Matrix.mulVecLin_apply] at hxy
  exact pressureMassMatrixP2_mulVec_injective hxy

/-- The `P₁` pressure mass matrix as a linear equivalence on coefficient
space. -/
noncomputable def pressureMassEquivP1 :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.linearEquivOfInjective pressureMassMatrixP1.mulVecLin
    pressureMassMatrixP1_mulVecLin_injective (by simp)

/-- The `P₂` pressure mass matrix as a linear equivalence on coefficient
space. -/
noncomputable def pressureMassEquivP2 :
    (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  LinearMap.linearEquivOfInjective pressureMassMatrixP2.mulVecLin
    pressureMassMatrixP2_mulVecLin_injective (by simp)

@[simp]
theorem pressureMassEquivP1_apply (c : Fin 3 → ℝ) :
    pressureMassEquivP1 c = pressureMassMatrixP1.mulVec c := by
  simp [pressureMassEquivP1]

@[simp]
theorem pressureMassEquivP2_apply (c : Fin 6 → ℝ) :
    pressureMassEquivP2 c = pressureMassMatrixP2.mulVec c := by
  simp [pressureMassEquivP2]

/-! ## Pressure projection coefficients from load vectors -/

/-- Coefficients of the `P₁` pressure projection of a load vector, obtained by
inverting the pressure mass matrix. -/
noncomputable def pressureProjectionCoeffP1 :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  pressureMassEquivP1.symm.toLinearMap

/-- Coefficients of the `P₂` pressure projection of a load vector, obtained by
inverting the pressure mass matrix. -/
noncomputable def pressureProjectionCoeffP2 :
    (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
  pressureMassEquivP2.symm.toLinearMap

@[simp]
theorem pressureProjectionCoeffP1_apply (b : Fin 3 → ℝ) :
    pressureProjectionCoeffP1 b = pressureMassEquivP1.symm b := rfl

@[simp]
theorem pressureProjectionCoeffP2_apply (b : Fin 6 → ℝ) :
    pressureProjectionCoeffP2 b = pressureMassEquivP2.symm b := rfl

/-- Normal equations for the `P₁` projection coefficients. -/
theorem pressureMassMatrixP1_mulVec_pressureProjectionCoeffP1
    (b : Fin 3 → ℝ) :
    pressureMassMatrixP1.mulVec (pressureProjectionCoeffP1 b) = b := by
  have h := pressureMassEquivP1.apply_symm_apply b
  simpa only [pressureMassEquivP1_apply, pressureProjectionCoeffP1_apply] using h

/-- Normal equations for the `P₂` projection coefficients. -/
theorem pressureMassMatrixP2_mulVec_pressureProjectionCoeffP2
    (b : Fin 6 → ℝ) :
    pressureMassMatrixP2.mulVec (pressureProjectionCoeffP2 b) = b := by
  have h := pressureMassEquivP2.apply_symm_apply b
  simpa only [pressureMassEquivP2_apply, pressureProjectionCoeffP2_apply] using h

/-- Uniqueness of the `P₁` projection coefficients solving the normal
equations. -/
theorem pressureProjectionCoeffP1_eq_of_mulVec_eq {b c : Fin 3 → ℝ}
    (hc : pressureMassMatrixP1.mulVec c = b) :
    pressureProjectionCoeffP1 b = c := by
  apply pressureMassEquivP1.injective
  rw [pressureMassEquivP1_apply,
    pressureMassMatrixP1_mulVec_pressureProjectionCoeffP1,
    pressureMassEquivP1_apply, hc]

/-- Uniqueness of the `P₂` projection coefficients solving the normal
equations. -/
theorem pressureProjectionCoeffP2_eq_of_mulVec_eq {b c : Fin 6 → ℝ}
    (hc : pressureMassMatrixP2.mulVec c = b) :
    pressureProjectionCoeffP2 b = c := by
  apply pressureMassEquivP2.injective
  rw [pressureMassEquivP2_apply,
    pressureMassMatrixP2_mulVec_pressureProjectionCoeffP2,
    pressureMassEquivP2_apply, hc]

/-! ## Symmetry of the pressure mass matrices -/

lemma pressureMassMatrixP1_apply_comm (i j : Fin 3) :
    pressureMassMatrixP1 i j = pressureMassMatrixP1 j i := by
  have hij := congrFun (congrFun loadMomentMatrixP1_eq_pressureMassMatrixP1 i) j
  have hji := congrFun (congrFun loadMomentMatrixP1_eq_pressureMassMatrixP1 j) i
  simp only [loadMomentMatrixP1, loadMomentP1] at hij hji
  rw [← hij, ← hji, mul_comm]

lemma pressureMassMatrixP2_apply_comm (i j : Fin 6) :
    pressureMassMatrixP2 i j = pressureMassMatrixP2 j i := by
  have hij := congrFun (congrFun loadMomentMatrixP2_eq_pressureMassMatrixP2 i) j
  have hji := congrFun (congrFun loadMomentMatrixP2_eq_pressureMassMatrixP2 j) i
  simp only [loadMomentMatrixP2, loadMomentP2] at hij hji
  rw [← hij, ← hji, mul_comm]

/-! ## Pressure polynomial spaces as linear images of coefficient space -/

/-- `P₁` coefficients to a pressure polynomial, as a linear map. -/
noncomputable def pressurePolyLinearP1 :
    (Fin 3 → ℝ) →ₗ[ℝ] R2PolyR where
  toFun := pressurePolyP1
  map_add' c d := by
    simp [pressurePolyP1, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp [pressurePolyP1, Finset.smul_sum, smul_smul]

/-- `P₂` coefficients to a pressure polynomial, as a linear map. -/
noncomputable def pressurePolyLinearP2 :
    (Fin 6 → ℝ) →ₗ[ℝ] R2PolyR where
  toFun := pressurePolyP2
  map_add' c d := by
    simp [pressurePolyP2, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp [pressurePolyP2, Finset.smul_sum, smul_smul]

@[simp]
theorem pressurePolyLinearP1_apply (c : Fin 3 → ℝ) :
    pressurePolyLinearP1 c = pressurePolyP1 c := rfl

@[simp]
theorem pressurePolyLinearP2_apply (c : Fin 6 → ℝ) :
    pressurePolyLinearP2 c = pressurePolyP2 c := rfl

/-! ## Expansion of the load pairing in the pressure mass matrix -/

lemma triIntegralR_pressureBasisP1_mul (i j : Fin 3) :
    triIntegralR (pressureBasisP1 i * pressureBasisP1 j) =
      pressureMassMatrixP1 i j := by
  have h := congrFun (congrFun loadMomentMatrixP1_eq_pressureMassMatrixP1 i) j
  simpa only [loadMomentMatrixP1, loadMomentP1] using h

lemma triIntegralR_pressureBasisP2_mul (i j : Fin 6) :
    triIntegralR (pressureBasisP2 i * pressureBasisP2 j) =
      pressureMassMatrixP2 i j := by
  have h := congrFun (congrFun loadMomentMatrixP2_eq_pressureMassMatrixP2 i) j
  simpa only [loadMomentMatrixP2, loadMomentP2] using h

theorem loadVectorP1_pressurePolyP1_entry (c : Fin 3 → ℝ) (j : Fin 3) :
    loadVectorP1 (pressurePolyP1 c) j =
      ∑ i : Fin 3, c i * pressureMassMatrixP1 i j := by
  unfold loadVectorP1 loadMomentP1 pressurePolyP1
  have hmul : (∑ i : Fin 3, c i • pressureBasisP1 i) * pressureBasisP1 j =
      ∑ i : Fin 3, c i • (pressureBasisP1 i * pressureBasisP1 j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp [smul_eq_C_mul, mul_assoc]
  rw [hmul]
  change triIntegralRLinear
    (∑ i : Fin 3, c i • (pressureBasisP1 i * pressureBasisP1 j)) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change ∑ i : Fin 3,
      c i * triIntegralR (pressureBasisP1 i * pressureBasisP1 j) =
    ∑ i : Fin 3, c i * pressureMassMatrixP1 i j
  apply Finset.sum_congr rfl
  intro i _
  rw [triIntegralR_pressureBasisP1_mul i j]

theorem loadVectorP2_pressurePolyP2_entry (c : Fin 6 → ℝ) (j : Fin 6) :
    loadVectorP2 (pressurePolyP2 c) j =
      ∑ i : Fin 6, c i * pressureMassMatrixP2 i j := by
  unfold loadVectorP2 loadMomentP2 pressurePolyP2
  have hmul : (∑ i : Fin 6, c i • pressureBasisP2 i) * pressureBasisP2 j =
      ∑ i : Fin 6, c i • (pressureBasisP2 i * pressureBasisP2 j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp [smul_eq_C_mul, mul_assoc]
  rw [hmul]
  change triIntegralRLinear
    (∑ i : Fin 6, c i • (pressureBasisP2 i * pressureBasisP2 j)) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change ∑ i : Fin 6,
      c i * triIntegralR (pressureBasisP2 i * pressureBasisP2 j) =
    ∑ i : Fin 6, c i * pressureMassMatrixP2 i j
  apply Finset.sum_congr rfl
  intro i _
  rw [triIntegralR_pressureBasisP2_mul i j]

theorem loadVectorP1_pressurePolyP1 (c : Fin 3 → ℝ) :
    loadVectorP1 (pressurePolyP1 c) = pressureMassMatrixP1.mulVec c := by
  funext j
  rw [loadVectorP1_pressurePolyP1_entry c j]
  calc
    ∑ i : Fin 3, c i * pressureMassMatrixP1 i j
        = ∑ i : Fin 3, pressureMassMatrixP1 j i * c i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_comm (c i) (pressureMassMatrixP1 i j),
            pressureMassMatrixP1_apply_comm i j]
    _ = (pressureMassMatrixP1.mulVec c) j := by
          simp [Matrix.mulVec, dotProduct]

theorem loadVectorP2_pressurePolyP2 (c : Fin 6 → ℝ) :
    loadVectorP2 (pressurePolyP2 c) = pressureMassMatrixP2.mulVec c := by
  funext j
  rw [loadVectorP2_pressurePolyP2_entry c j]
  calc
    ∑ i : Fin 6, c i * pressureMassMatrixP2 i j
        = ∑ i : Fin 6, pressureMassMatrixP2 j i * c i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_comm (c i) (pressureMassMatrixP2 i j),
            pressureMassMatrixP2_apply_comm i j]
    _ = (pressureMassMatrixP2.mulVec c) j := by
          simp [Matrix.mulVec, dotProduct]

/-! ## Pressure projection operators -/

/-- `P₁` pressure projection of an arbitrary load vector, as a linear map into
the pressure polynomial space. -/
noncomputable def pressureProjectionOfLoadP1 :
    (Fin 3 → ℝ) →ₗ[ℝ] R2PolyR :=
  pressurePolyLinearP1.comp pressureProjectionCoeffP1

/-- `P₂` pressure projection of an arbitrary load vector, as a linear map into
the pressure polynomial space. -/
noncomputable def pressureProjectionOfLoadP2 :
    (Fin 6 → ℝ) →ₗ[ℝ] R2PolyR :=
  pressurePolyLinearP2.comp pressureProjectionCoeffP2

@[simp]
theorem pressureProjectionOfLoadP1_apply (b : Fin 3 → ℝ) :
    pressureProjectionOfLoadP1 b =
      pressurePolyP1 (pressureProjectionCoeffP1 b) := rfl

@[simp]
theorem pressureProjectionOfLoadP2_apply (b : Fin 6 → ℝ) :
    pressureProjectionOfLoadP2 b =
      pressurePolyP2 (pressureProjectionCoeffP2 b) := rfl

/-- The reference-cell `P₁` pressure projection operator. -/
noncomputable def pressureProjectionP1 : R2PolyR →ₗ[ℝ] R2PolyR :=
  pressureProjectionOfLoadP1.comp loadFunctionalP1

/-- The reference-cell `P₂` pressure projection operator. -/
noncomputable def pressureProjectionP2 : R2PolyR →ₗ[ℝ] R2PolyR :=
  pressureProjectionOfLoadP2.comp loadFunctionalP2

@[simp]
theorem pressureProjectionP1_apply (f : R2PolyR) :
    pressureProjectionP1 f =
      pressurePolyP1 (pressureProjectionCoeffP1 (loadVectorP1 f)) := rfl

@[simp]
theorem pressureProjectionP2_apply (f : R2PolyR) :
    pressureProjectionP2 f =
      pressurePolyP2 (pressureProjectionCoeffP2 (loadVectorP2 f)) := rfl

/-! ## Normal equations and Galerkin equations -/

theorem pressureMassMatrixP1_mulVec_pressureProjectionP1_coeff
    (f : R2PolyR) :
    pressureMassMatrixP1.mulVec
        (pressureProjectionCoeffP1 (loadVectorP1 f)) =
      loadVectorP1 f :=
  pressureMassMatrixP1_mulVec_pressureProjectionCoeffP1 (loadVectorP1 f)

theorem pressureMassMatrixP2_mulVec_pressureProjectionP2_coeff
    (f : R2PolyR) :
    pressureMassMatrixP2.mulVec
        (pressureProjectionCoeffP2 (loadVectorP2 f)) =
      loadVectorP2 f :=
  pressureMassMatrixP2_mulVec_pressureProjectionCoeffP2 (loadVectorP2 f)

/-- The projected `P₁` pressure has the same load moments as the data `f`. -/
theorem loadVectorP1_pressureProjectionP1 (f : R2PolyR) :
    loadVectorP1 (pressureProjectionP1 f) = loadVectorP1 f := by
  rw [pressureProjectionP1_apply, loadVectorP1_pressurePolyP1,
    pressureMassMatrixP1_mulVec_pressureProjectionCoeffP1]

/-- The projected `P₂` pressure has the same load moments as the data `f`. -/
theorem loadVectorP2_pressureProjectionP2 (f : R2PolyR) :
    loadVectorP2 (pressureProjectionP2 f) = loadVectorP2 f := by
  rw [pressureProjectionP2_apply, loadVectorP2_pressurePolyP2,
    pressureMassMatrixP2_mulVec_pressureProjectionCoeffP2]

/-- Pointwise `P₁` Galerkin equation: the projected pressure pairs with every
`P₁` test basis function exactly as the load does. -/
theorem triIntegralR_pressureProjectionP1_mul_pressureBasisP1
    (f : R2PolyR) (j : Fin 3) :
    triIntegralR (pressureProjectionP1 f * pressureBasisP1 j) =
      triIntegralR (f * pressureBasisP1 j) := by
  simpa [loadVectorP1, loadMomentP1] using
    congrFun (loadVectorP1_pressureProjectionP1 f) j

/-- Pointwise `P₂` Galerkin equation: the projected pressure pairs with every
`P₂` test basis function exactly as the load does. -/
theorem triIntegralR_pressureProjectionP2_mul_pressureBasisP2
    (f : R2PolyR) (j : Fin 6) :
    triIntegralR (pressureProjectionP2 f * pressureBasisP2 j) =
      triIntegralR (f * pressureBasisP2 j) := by
  simpa [loadVectorP2, loadMomentP2] using
    congrFun (loadVectorP2_pressureProjectionP2 f) j

/-! ## Orthogonality and uniqueness of the Galerkin solution -/

/-- `P₁` Galerkin orthogonality against every pressure polynomial in `P₁`. -/
theorem pressureProjectionP1_orthogonal (f : R2PolyR) (d : Fin 3 → ℝ) :
    triIntegralR
        ((pressureProjectionP1 f - f) * pressurePolyP1 d) = 0 := by
  have hzero : loadVectorP1 (pressureProjectionP1 f - f) = 0 := by
    change loadFunctionalP1 (pressureProjectionP1 f - f) = 0
    rw [map_sub]
    change loadVectorP1 (pressureProjectionP1 f) - loadVectorP1 f = 0
    rw [loadVectorP1_pressureProjectionP1, sub_self]
  rw [← loadVectorP1_dot_pressurePoly (pressureProjectionP1 f - f) d]
  rw [hzero]
  simp

/-- `P₂` Galerkin orthogonality against every pressure polynomial in `P₂`. -/
theorem pressureProjectionP2_orthogonal (f : R2PolyR) (d : Fin 6 → ℝ) :
    triIntegralR
        ((pressureProjectionP2 f - f) * pressurePolyP2 d) = 0 := by
  have hzero : loadVectorP2 (pressureProjectionP2 f - f) = 0 := by
    change loadFunctionalP2 (pressureProjectionP2 f - f) = 0
    rw [map_sub]
    change loadVectorP2 (pressureProjectionP2 f) - loadVectorP2 f = 0
    rw [loadVectorP2_pressureProjectionP2, sub_self]
  rw [← loadVectorP2_dot_pressurePoly (pressureProjectionP2 f - f) d]
  rw [hzero]
  simp

/-- The `P₁` Galerkin solution is unique. -/
theorem pressureProjectionP1_eq_of_load_eq (f : R2PolyR) (c : Fin 3 → ℝ)
    (hc : loadVectorP1 (pressurePolyP1 c) = loadVectorP1 f) :
    pressureProjectionP1 f = pressurePolyP1 c := by
  rw [pressureProjectionP1_apply]
  have hsol : pressureProjectionCoeffP1 (loadVectorP1 f) = c := by
    apply pressureProjectionCoeffP1_eq_of_mulVec_eq
    rw [← loadVectorP1_pressurePolyP1]
    exact hc
  rw [hsol]

/-- The `P₂` Galerkin solution is unique. -/
theorem pressureProjectionP2_eq_of_load_eq (f : R2PolyR) (c : Fin 6 → ℝ)
    (hc : loadVectorP2 (pressurePolyP2 c) = loadVectorP2 f) :
    pressureProjectionP2 f = pressurePolyP2 c := by
  rw [pressureProjectionP2_apply]
  have hsol : pressureProjectionCoeffP2 (loadVectorP2 f) = c := by
    apply pressureProjectionCoeffP2_eq_of_mulVec_eq
    rw [← loadVectorP2_pressurePolyP2]
    exact hc
  rw [hsol]

/-- The `P₁` projection is idempotent on the pressure space. -/
theorem pressureProjectionP1_idem (c : Fin 3 → ℝ) :
    pressureProjectionP1 (pressurePolyP1 c) = pressurePolyP1 c :=
  pressureProjectionP1_eq_of_load_eq (pressurePolyP1 c) c rfl

/-- The `P₂` projection is idempotent on the pressure space. -/
theorem pressureProjectionP2_idem (c : Fin 6 → ℝ) :
    pressureProjectionP2 (pressurePolyP2 c) = pressurePolyP2 c :=
  pressureProjectionP2_eq_of_load_eq (pressurePolyP2 c) c rfl

/-! ## Linearity -/

theorem pressureProjectionCoeffP1_add (b d : Fin 3 → ℝ) :
    pressureProjectionCoeffP1 (b + d) =
      pressureProjectionCoeffP1 b + pressureProjectionCoeffP1 d :=
  map_add pressureProjectionCoeffP1 b d

theorem pressureProjectionCoeffP1_smul (a : ℝ) (b : Fin 3 → ℝ) :
    pressureProjectionCoeffP1 (a • b) =
      a • pressureProjectionCoeffP1 b :=
  map_smul pressureProjectionCoeffP1 a b

theorem pressureProjectionCoeffP2_add (b d : Fin 6 → ℝ) :
    pressureProjectionCoeffP2 (b + d) =
      pressureProjectionCoeffP2 b + pressureProjectionCoeffP2 d :=
  map_add pressureProjectionCoeffP2 b d

theorem pressureProjectionCoeffP2_smul (a : ℝ) (b : Fin 6 → ℝ) :
    pressureProjectionCoeffP2 (a • b) =
      a • pressureProjectionCoeffP2 b :=
  map_smul pressureProjectionCoeffP2 a b

theorem pressureProjectionP1_add (f g : R2PolyR) :
    pressureProjectionP1 (f + g) =
      pressureProjectionP1 f + pressureProjectionP1 g :=
  map_add pressureProjectionP1 f g

theorem pressureProjectionP1_smul (a : ℝ) (f : R2PolyR) :
    pressureProjectionP1 (a • f) = a • pressureProjectionP1 f :=
  map_smul pressureProjectionP1 a f

theorem pressureProjectionP1_zero :
    pressureProjectionP1 0 = 0 :=
  map_zero pressureProjectionP1

theorem pressureProjectionP2_add (f g : R2PolyR) :
    pressureProjectionP2 (f + g) =
      pressureProjectionP2 f + pressureProjectionP2 g :=
  map_add pressureProjectionP2 f g

theorem pressureProjectionP2_smul (a : ℝ) (f : R2PolyR) :
    pressureProjectionP2 (a • f) = a • pressureProjectionP2 f :=
  map_smul pressureProjectionP2 a f

theorem pressureProjectionP2_zero :
    pressureProjectionP2 0 = 0 :=
  map_zero pressureProjectionP2

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.pressureMassEquivP1
#print axioms HOFVM.PFRTTri.pressureMassEquivP2
#print axioms HOFVM.PFRTTri.pressureProjectionCoeffP1
#print axioms HOFVM.PFRTTri.pressureProjectionCoeffP2
#print axioms HOFVM.PFRTTri.pressureMassMatrixP1_mulVec_pressureProjectionCoeffP1
#print axioms HOFVM.PFRTTri.pressureMassMatrixP2_mulVec_pressureProjectionCoeffP2
#print axioms HOFVM.PFRTTri.pressureProjectionP1
#print axioms HOFVM.PFRTTri.pressureProjectionP2
#print axioms HOFVM.PFRTTri.loadVectorP1_pressureProjectionP1
#print axioms HOFVM.PFRTTri.loadVectorP2_pressureProjectionP2
#print axioms HOFVM.PFRTTri.triIntegralR_pressureProjectionP1_mul_pressureBasisP1
#print axioms HOFVM.PFRTTri.triIntegralR_pressureProjectionP2_mul_pressureBasisP2
#print axioms HOFVM.PFRTTri.pressureProjectionP1_orthogonal
#print axioms HOFVM.PFRTTri.pressureProjectionP2_orthogonal
#print axioms HOFVM.PFRTTri.pressureProjectionP1_eq_of_load_eq
#print axioms HOFVM.PFRTTri.pressureProjectionP2_eq_of_load_eq
#print axioms HOFVM.PFRTTri.pressureProjectionP1_idem
#print axioms HOFVM.PFRTTri.pressureProjectionP2_idem
#print axioms HOFVM.PFRTTri.pressureProjectionP1_add
#print axioms HOFVM.PFRTTri.pressureProjectionP1_smul
#print axioms HOFVM.PFRTTri.pressureProjectionP2_add
#print axioms HOFVM.PFRTTri.pressureProjectionP2_smul
