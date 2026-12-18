/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePressureProjection
import HOFVM.PFRTTri.ReferenceLebesgueTriangle
import HOFVM.PFRTTri.ReferenceTriangleVolume

/-!
# Lebesgue `L²` bridge for the reference-cell pressure projection

`ReferencePressureProjection.lean` defines the reference-cell `P₁` and `P₂`
pressure projections using the symbolic reference moment functional
`triIntegralR`.  This file identifies that symbolic pairing with the actual
measure-theoretic `L²` pairing on the reference triangle

`referenceTriangleSet = {(x, y) : 0 ≤ x ≤ 1, 0 ≤ y ≤ 1 - x} ⊂ ℝ × ℝ`

with respect to two-dimensional Lebesgue measure `volume`.

For polynomial data `p, q : R2PolyR` we define

`referenceL2Pairing p q = ∫ z in referenceTriangleSet,
    eval_z p * eval_z q ∂volume`

and prove `referenceL2Pairing p q = triIntegralR (p * q)` by rewriting the
product polynomial and applying the existing theorem
`eval_integral_referenceTriangleSet_volume`.

## Regularity / integrability

The bridge is stated for polynomial data and polynomial tests (`R2PolyR`).
Every such function is continuous (`MvPolynomial.continuous_eval` composed with
the coordinate map) and `referenceTriangleSet` is compact and measurable, so
the product integrand is `IntegrableOn referenceTriangleSet volume`.  This
integrability lemma is proved explicitly below.  No measurability, Sobolev
regularity or extra integrability assumptions on the data are needed beyond
`p, q` being polynomials.  In particular, the actual-`L²` statements here are
the restricted polynomial bridge: they do not assert an extension of
`pressureProjectionPk` to arbitrary `L²(referenceTriangleSet)` data, because
`loadVectorPk` is only defined on `R2PolyR`.

## Transferred results

* basis pairings equal the pressure mass matrices;
* the load vector agrees with the actual-`L²` load vector;
* the normal equations hold for the actual-`L²` pairing;
* the Galerkin equations hold for every pressure basis function (and every
  pressure polynomial);
* Galerkin orthogonality holds in the actual `L²` pairing;
* a coefficient vector satisfying the actual-`L²` Galerkin equations is unique
  and equals the symbolic projection coefficients.
-/

namespace HOFVM.PFRTTri

open MvPolynomial MeasureTheory
open scoped BigOperators

/-! ## Evaluation and the actual `L²` pairing on the reference triangle -/

/-- Evaluation of a real reference polynomial at a point of `ℝ × ℝ`. -/
noncomputable def referencePolyEval (z : ℝ × ℝ) (p : R2PolyR) : ℝ :=
  MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2) p

/-- The actual `L²` pairing of two reference polynomials over the reference
triangle with respect to two-dimensional Lebesgue measure. -/
noncomputable def referenceL2Pairing (p q : R2PolyR) : ℝ :=
  ∫ z in referenceTriangleSet,
    referencePolyEval z p * referencePolyEval z q ∂volume

/-- The actual `L²` `P₁` load vector `f ↦ (∫_T f χᵢ)ᵢ`. -/
noncomputable def referenceL2LoadVectorP1 (f : R2PolyR) : Fin 3 → ℝ :=
  fun i => referenceL2Pairing f (pressureBasisP1 i)

/-- The actual `L²` `P₂` load vector `f ↦ (∫_T f χᵢ)ᵢ`. -/
noncomputable def referenceL2LoadVectorP2 (f : R2PolyR) : Fin 6 → ℝ :=
  fun i => referenceL2Pairing f (pressureBasisP2 i)

lemma continuous_referencePolyEval (p : R2PolyR) :
    Continuous (fun z : ℝ × ℝ => referencePolyEval z p) := by
  simpa [referencePolyEval] using eval_continuous_in_pair p

lemma integrableOn_referencePolyEval_mul (p q : R2PolyR) :
    IntegrableOn
      (fun z : ℝ × ℝ =>
        referencePolyEval z p * referencePolyEval z q)
      referenceTriangleSet volume := by
  have hcont : Continuous (fun z : ℝ × ℝ =>
      referencePolyEval z p * referencePolyEval z q) :=
    (continuous_referencePolyEval p).mul (continuous_referencePolyEval q)
  exact hcont.continuousOn.integrableOn_compact
    referenceTriangleSet_isCompact

/-- The symbolic moment pairing `triIntegralR` agrees with the actual
two-dimensional Lebesgue integral over the reference triangle for all real
polynomials. -/
theorem referenceL2Pairing_eq_triIntegralR (p q : R2PolyR) :
    referenceL2Pairing p q = triIntegralR (p * q) := by
  unfold referenceL2Pairing
  rw [← eval_integral_referenceTriangleSet_volume (p * q)]
  apply setIntegral_congr_fun referenceTriangleSet_isClosed.measurableSet
  intro z _
  simp [referencePolyEval, MvPolynomial.eval_mul]

lemma referenceL2Pairing_comm (p q : R2PolyR) :
    referenceL2Pairing p q = referenceL2Pairing q p := by
  rw [referenceL2Pairing_eq_triIntegralR, referenceL2Pairing_eq_triIntegralR,
    mul_comm]

/-! ## Basis pairings are the pressure mass matrices -/

theorem referenceL2Pairing_pressureBasisP1 (i j : Fin 3) :
    referenceL2Pairing (pressureBasisP1 i) (pressureBasisP1 j) =
      pressureMassMatrixP1 i j := by
  rw [referenceL2Pairing_eq_triIntegralR,
    triIntegralR_pressureBasisP1_mul]

theorem referenceL2Pairing_pressureBasisP2 (i j : Fin 6) :
    referenceL2Pairing (pressureBasisP2 i) (pressureBasisP2 j) =
      pressureMassMatrixP2 i j := by
  rw [referenceL2Pairing_eq_triIntegralR,
    triIntegralR_pressureBasisP2_mul]

/-! ## Load vector transfer -/

theorem loadVectorP1_eq_referenceL2LoadVectorP1 (f : R2PolyR) :
    loadVectorP1 f = referenceL2LoadVectorP1 f := by
  funext i
  simp [loadVectorP1, loadMomentP1, referenceL2LoadVectorP1,
    referenceL2Pairing_eq_triIntegralR]

theorem loadVectorP2_eq_referenceL2LoadVectorP2 (f : R2PolyR) :
    loadVectorP2 f = referenceL2LoadVectorP2 f := by
  funext i
  simp [loadVectorP2, loadMomentP2, referenceL2LoadVectorP2,
    referenceL2Pairing_eq_triIntegralR]

/-! ## Normal equations in the actual `L²` pairing -/

/-- The normal equations for the `P₁` projection, written with the actual
`L²` load vector. -/
theorem pressureProjectionP1_normalEquations_L2 (f : R2PolyR) :
    pressureMassMatrixP1.mulVec
        (pressureProjectionCoeffP1 (loadVectorP1 f)) =
      referenceL2LoadVectorP1 f := by
  rw [pressureMassMatrixP1_mulVec_pressureProjectionP1_coeff,
    loadVectorP1_eq_referenceL2LoadVectorP1]

/-- The normal equations for the `P₂` projection, written with the actual
`L²` load vector. -/
theorem pressureProjectionP2_normalEquations_L2 (f : R2PolyR) :
    pressureMassMatrixP2.mulVec
        (pressureProjectionCoeffP2 (loadVectorP2 f)) =
      referenceL2LoadVectorP2 f := by
  rw [pressureMassMatrixP2_mulVec_pressureProjectionP2_coeff,
    loadVectorP2_eq_referenceL2LoadVectorP2]

/-- Entrywise `P₁` normal equations in the actual `L²` pairing. -/
theorem pressureProjectionP1_L2_normalEquations (f : R2PolyR) (j : Fin 3) :
    (∑ i : Fin 3,
        pressureProjectionCoeffP1 (loadVectorP1 f) i *
          referenceL2Pairing (pressureBasisP1 i) (pressureBasisP1 j)) =
      referenceL2Pairing f (pressureBasisP1 j) := by
  have hmat : (∑ i : Fin 3,
        pressureProjectionCoeffP1 (loadVectorP1 f) i *
          referenceL2Pairing (pressureBasisP1 i) (pressureBasisP1 j)) =
      ∑ i : Fin 3,
        pressureMassMatrixP1 j i *
          pressureProjectionCoeffP1 (loadVectorP1 f) i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [referenceL2Pairing_pressureBasisP1 i j,
      mul_comm,
      pressureMassMatrixP1_apply_comm i j]
  rw [hmat]
  have h := congrFun (pressureProjectionP1_normalEquations_L2 f) j
  simpa [Matrix.mulVec, dotProduct, referenceL2LoadVectorP1] using h

/-- Entrywise `P₂` normal equations in the actual `L²` pairing. -/
theorem pressureProjectionP2_L2_normalEquations (f : R2PolyR) (j : Fin 6) :
    (∑ i : Fin 6,
        pressureProjectionCoeffP2 (loadVectorP2 f) i *
          referenceL2Pairing (pressureBasisP2 i) (pressureBasisP2 j)) =
      referenceL2Pairing f (pressureBasisP2 j) := by
  have hmat : (∑ i : Fin 6,
        pressureProjectionCoeffP2 (loadVectorP2 f) i *
          referenceL2Pairing (pressureBasisP2 i) (pressureBasisP2 j)) =
      ∑ i : Fin 6,
        pressureMassMatrixP2 j i *
          pressureProjectionCoeffP2 (loadVectorP2 f) i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [referenceL2Pairing_pressureBasisP2 i j,
      mul_comm,
      pressureMassMatrixP2_apply_comm i j]
  rw [hmat]
  have h := congrFun (pressureProjectionP2_normalEquations_L2 f) j
  simpa [Matrix.mulVec, dotProduct, referenceL2LoadVectorP2] using h

/-! ## Galerkin equations in the actual `L²` pairing -/

theorem referenceL2Pairing_pressureProjectionP1_mul_pressureBasisP1
    (f : R2PolyR) (j : Fin 3) :
    referenceL2Pairing (pressureProjectionP1 f) (pressureBasisP1 j) =
      referenceL2Pairing f (pressureBasisP1 j) := by
  rw [referenceL2Pairing_eq_triIntegralR,
    referenceL2Pairing_eq_triIntegralR]
  exact triIntegralR_pressureProjectionP1_mul_pressureBasisP1 f j

theorem referenceL2Pairing_pressureProjectionP2_mul_pressureBasisP2
    (f : R2PolyR) (j : Fin 6) :
    referenceL2Pairing (pressureProjectionP2 f) (pressureBasisP2 j) =
      referenceL2Pairing f (pressureBasisP2 j) := by
  rw [referenceL2Pairing_eq_triIntegralR,
    referenceL2Pairing_eq_triIntegralR]
  exact triIntegralR_pressureProjectionP2_mul_pressureBasisP2 f j

theorem referenceL2Pairing_pressureProjectionP1_pressurePolyP1
    (f : R2PolyR) (d : Fin 3 → ℝ) :
    referenceL2Pairing (pressureProjectionP1 f) (pressurePolyP1 d) =
      referenceL2Pairing f (pressurePolyP1 d) := by
  rw [referenceL2Pairing_eq_triIntegralR,
    referenceL2Pairing_eq_triIntegralR]
  calc
    triIntegralR (pressureProjectionP1 f * pressurePolyP1 d)
        = ∑ i : Fin 3, d i * loadVectorP1 (pressureProjectionP1 f) i :=
          (loadVectorP1_dot_pressurePoly (pressureProjectionP1 f) d).symm
    _ = ∑ i : Fin 3, d i * loadVectorP1 f i := by
          rw [loadVectorP1_pressureProjectionP1]
    _ = triIntegralR (f * pressurePolyP1 d) :=
          loadVectorP1_dot_pressurePoly f d

theorem referenceL2Pairing_pressureProjectionP2_pressurePolyP2
    (f : R2PolyR) (d : Fin 6 → ℝ) :
    referenceL2Pairing (pressureProjectionP2 f) (pressurePolyP2 d) =
      referenceL2Pairing f (pressurePolyP2 d) := by
  rw [referenceL2Pairing_eq_triIntegralR,
    referenceL2Pairing_eq_triIntegralR]
  calc
    triIntegralR (pressureProjectionP2 f * pressurePolyP2 d)
        = ∑ i : Fin 6, d i * loadVectorP2 (pressureProjectionP2 f) i :=
          (loadVectorP2_dot_pressurePoly (pressureProjectionP2 f) d).symm
    _ = ∑ i : Fin 6, d i * loadVectorP2 f i := by
          rw [loadVectorP2_pressureProjectionP2]
    _ = triIntegralR (f * pressurePolyP2 d) :=
          loadVectorP2_dot_pressurePoly f d

/-! ## Orthogonality in the actual `L²` pairing -/

theorem referenceL2Pairing_pressureProjectionP1_orthogonal
    (f : R2PolyR) (d : Fin 3 → ℝ) :
    referenceL2Pairing (pressureProjectionP1 f - f) (pressurePolyP1 d) = 0 := by
  rw [referenceL2Pairing_eq_triIntegralR]
  exact pressureProjectionP1_orthogonal f d

theorem referenceL2Pairing_pressureProjectionP2_orthogonal
    (f : R2PolyR) (d : Fin 6 → ℝ) :
    referenceL2Pairing (pressureProjectionP2 f - f) (pressurePolyP2 d) = 0 := by
  rw [referenceL2Pairing_eq_triIntegralR]
  exact pressureProjectionP2_orthogonal f d

/-! ## Uniqueness of the actual-`L²` Galerkin solution -/

/-- A coefficient vector satisfying the actual-`L²` Galerkin equations is the
unique `P₁` projection coefficient vector. -/
theorem pressureProjectionP1_eq_of_referenceL2Pairing_eq
    (f : R2PolyR) (c : Fin 3 → ℝ)
    (hc : ∀ j : Fin 3,
      (∑ i : Fin 3,
        c i * referenceL2Pairing (pressureBasisP1 i) (pressureBasisP1 j)) =
        referenceL2Pairing f (pressureBasisP1 j)) :
    pressureProjectionP1 f = pressurePolyP1 c := by
  apply pressureProjectionP1_eq_of_load_eq f c
  funext j
  have hj := hc j
  rw [Finset.sum_congr rfl (fun i _ =>
      by rw [referenceL2Pairing_pressureBasisP1 i j])] at hj
  rw [referenceL2Pairing_eq_triIntegralR] at hj
  change loadVectorP1 (pressurePolyP1 c) j = loadVectorP1 f j
  rw [loadVectorP1_pressurePolyP1_entry c j]
  exact hj

/-- A coefficient vector satisfying the actual-`L²` Galerkin equations is the
unique `P₂` projection coefficient vector. -/
theorem pressureProjectionP2_eq_of_referenceL2Pairing_eq
    (f : R2PolyR) (c : Fin 6 → ℝ)
    (hc : ∀ j : Fin 6,
      (∑ i : Fin 6,
        c i * referenceL2Pairing (pressureBasisP2 i) (pressureBasisP2 j)) =
        referenceL2Pairing f (pressureBasisP2 j)) :
    pressureProjectionP2 f = pressurePolyP2 c := by
  apply pressureProjectionP2_eq_of_load_eq f c
  funext j
  have hj := hc j
  rw [Finset.sum_congr rfl (fun i _ =>
      by rw [referenceL2Pairing_pressureBasisP2 i j])] at hj
  rw [referenceL2Pairing_eq_triIntegralR] at hj
  change loadVectorP2 (pressurePolyP2 c) j = loadVectorP2 f j
  rw [loadVectorP2_pressurePolyP2_entry c j]
  exact hj

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referencePolyEval
#print axioms HOFVM.PFRTTri.referenceL2Pairing
#print axioms HOFVM.PFRTTri.referenceL2LoadVectorP1
#print axioms HOFVM.PFRTTri.referenceL2LoadVectorP2
#print axioms HOFVM.PFRTTri.continuous_referencePolyEval
#print axioms HOFVM.PFRTTri.integrableOn_referencePolyEval_mul
#print axioms HOFVM.PFRTTri.referenceL2Pairing_eq_triIntegralR
#print axioms HOFVM.PFRTTri.referenceL2Pairing_comm
#print axioms HOFVM.PFRTTri.referenceL2Pairing_pressureBasisP1
#print axioms HOFVM.PFRTTri.referenceL2Pairing_pressureBasisP2
#print axioms HOFVM.PFRTTri.loadVectorP1_eq_referenceL2LoadVectorP1
#print axioms HOFVM.PFRTTri.loadVectorP2_eq_referenceL2LoadVectorP2
#print axioms HOFVM.PFRTTri.pressureProjectionP1_normalEquations_L2
#print axioms HOFVM.PFRTTri.pressureProjectionP2_normalEquations_L2
#print axioms HOFVM.PFRTTri.pressureProjectionP1_L2_normalEquations
#print axioms HOFVM.PFRTTri.pressureProjectionP2_L2_normalEquations
#print axioms HOFVM.PFRTTri.referenceL2Pairing_pressureProjectionP1_mul_pressureBasisP1
#print axioms HOFVM.PFRTTri.referenceL2Pairing_pressureProjectionP2_mul_pressureBasisP2
#print axioms HOFVM.PFRTTri.referenceL2Pairing_pressureProjectionP1_pressurePolyP1
#print axioms HOFVM.PFRTTri.referenceL2Pairing_pressureProjectionP2_pressurePolyP2
#print axioms HOFVM.PFRTTri.referenceL2Pairing_pressureProjectionP1_orthogonal
#print axioms HOFVM.PFRTTri.referenceL2Pairing_pressureProjectionP2_orthogonal
#print axioms HOFVM.PFRTTri.pressureProjectionP1_eq_of_referenceL2Pairing_eq
#print axioms HOFVM.PFRTTri.pressureProjectionP2_eq_of_referenceL2Pairing_eq
