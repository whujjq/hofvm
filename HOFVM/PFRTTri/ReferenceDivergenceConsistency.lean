/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceInterpolationRT1
import HOFVM.PFRTTri.ReferenceInterpolationRT2
import HOFVM.PFRTTri.ReferenceInterpolationResidual
import HOFVM.PFRTTri.ReferencePressureProjection
import HOFVM.PFRTTri.ReferencePhysicalLoad
import HOFVM.PFRTTri.ReferencePiolaWeakDivergence
import HOFVM.PFRTTri.ReferenceDivergenceCompatibility

/-!
# Local weak-divergence consistency residual for the reference-cell RT1/RT2
interpolants against `P_1`/`P_2` pressure tests

This file isolates the reference-cell weak-divergence consistency structure of
the mixed `RT_r`/`P_r` scheme (`r = 1, 2`).  It does **not** assert a full
`P_1`/`P_2` commuting diagram, a global physical residual estimate, or a mesh
uniform stability theorem.  Instead it proves the exact algebraic/local
identities that are available at the reference-cell level and records the
remaining analytic bound/stability as explicit predicates at the end of the
file.

The exact identities proved below are:

* divergence reproduction on the `RT_1`/`RT_2` spans in the pressure basis:
  the divergence of a field with flux coefficients `c` is the pressure
  polynomial whose coefficients are `constraintMatrixRT1ᵀ *ᵥ c` (resp.
  `constraintMatrixRT2Rᵀ *ᵥ c`);
* the resulting interpolant divergence formula
  `div(I_h q) = pressurePoly (Bᵀ *ᵥ rtFluxInterpCoeff q)`;
* the weak divergence test vector against the pressure basis,
  `M *ᵥ (Bᵀ *ᵥ c)`, equivalently `weakConstraintMatrixRTᵀ *ᵥ c`;
* the **interpolation weak-divergence residual**
  `R_div(q)_j = ∫_T div(I_h q) χ_j - ∫_T div(q) χ_j`, which vanishes exactly
  on the `RT` span (weak divergence reproduction), together with its explicit
  matrix formula;
* the **weak-divergence/load residual** for the mixed pressure equation
  `-div q = f`, `R_load(q,f)_j = ∫_T div(I_h q) χ_j + ∫_T f χ_j`, its weak
  formulation against an arbitrary pressure test polynomial, its invariance
  under replacing `f` by its `L²`-Galerkin projection `Π_h f`, and its matrix
  formula using the pressure projection coefficients;
* the local weak-divergence integral identity (constant pressure test),
  `∫_T div(I_h q) = ∑_edges faceMoment edge 0 q`, for both `RT_1` and `RT_2`,
  in the symbolic moment formulation and in the Lebesgue volume-integral
  formulation.

## Remaining analytic obligations

The last section defines, without assuming or proving them, the precise
quantitative hypotheses still needed for convergence:

1. `RT1WeakDivergenceConsistencyBound` / `RT2WeakDivergenceConsistencyBound`:
   the local weak-divergence/load residual is `O(h^k)` in the `ℓ¹` norm with a
   constant independent of the mesh size `h`;
2. `MeshUniformMixedStability`: the global mixed KKT error is controlled by the
   residual with an `h`-independent constant on the actual assembled global
   space (including the boundary/continuity rows).

Neither local algebra nor the reference-cell KKT bijectivity yields these
mesh-uniform analytic bounds; they must be proved for the concrete global
scheme before the `E_interp_error` convergence step can be closed.

A full weak-commuting identity `∫_T div(I_h q) χ = ∫_T div(q) χ` for arbitrary
polynomial `q` and all `P_1`/`P_2` tests `χ` is **not** proved here: it would
require the analytic Green/divergence theorem together with the trace
compatibility of the face-moment functionals.  The file proves the exact
algebraic consequences and the identity on the `RT` spans; for arbitrary `q`
the residual is recorded as the explicit defect vector above.
-/

namespace HOFVM.PFRTTri

open Matrix MvPolynomial MeasureTheory
open scoped BigOperators

/-! ## Expansion of the pressure polynomial bases -/

lemma pressurePolyP1_eq_linear (d : Fin 3 → ℝ) :
    pressurePolyP1 d =
      C (d 0) + C (d 1) * X (0 : Fin 2) + C (d 2) * X (1 : Fin 2) := by
  simp [pressurePolyP1, pressureBasisP1, Fin.sum_univ_succ, smul_eq_C_mul]
  ring

lemma pressurePolyP2_eq_quadratic (d : Fin 6 → ℝ) :
    pressurePolyP2 d =
      C (d 0) + C (d 1) * X (0 : Fin 2) + C (d 2) * X (1 : Fin 2) +
        C (d 3) * X (0 : Fin 2) ^ 2 +
        C (d 4) * (X (0 : Fin 2) * X (1 : Fin 2)) +
        C (d 5) * X (1 : Fin 2) ^ 2 := by
  simp [pressurePolyP2, pressureBasisP2, Fin.sum_univ_succ, smul_eq_C_mul]
  ring

/-! ## RT1 divergence reproduction and weak-divergence moments -/

/-- Divergence of a reference `RT_1` basis field in the pressure basis
`(1, x, y)` has the explicit coefficients of `divergenceMatrixRT1`. -/
lemma referenceDivergence_basisRT1R (j : Fin 8) :
    referenceDivergenceRT1R (basisRT1R j) =
      pressurePolyP1 (fun r : Fin 3 => divergenceMatrixRT1 r j) := by
  change referenceDivergenceRT1R (mapRatToRealVec (basisRT1 j)) = _
  rw [divVecR_mapRatToRealVec]
  change MvPolynomial.map (algebraMap ℚ ℝ) (divRT1 (basisRT1 j)) = _
  rw [divergenceMatrixRT1_apply j]
  rw [pressurePolyP1_eq_linear]

/-- Divergence reproduction on the whole `RT_1` span in pressure-basis
coefficients. -/
theorem referenceDivergence_basisLinRT1R (c : Fin 8 → ℝ) :
    referenceDivergenceRT1R (basisLinRT1R c) =
      pressurePolyP1 (divergenceMatrixRT1.mulVec c) := by
  let D : VecPolyR →ₗ[ℝ] R2PolyR :=
    { toFun := referenceDivergenceRT1R
      map_add' := referenceDivergenceRT1R_add
      map_smul' := referenceDivergenceRT1R_smul }
  have hsum :
      referenceDivergenceRT1R (basisLinRT1R c) =
        ∑ j : Fin 8, c j • referenceDivergenceRT1R (basisRT1R j) := by
    change D (basisLinRT1R c) = _
    change D (∑ j : Fin 8, c j • basisRT1R j) = _
    simp [D, map_sum, map_smul]
  rw [hsum]
  simp only [referenceDivergence_basisRT1R]
  have hlin :
      pressurePolyLinearP1
          (∑ j : Fin 8, c j • (fun r : Fin 3 => divergenceMatrixRT1 r j)) =
        ∑ j : Fin 8,
          c j • pressurePolyLinearP1
            (fun r : Fin 3 => divergenceMatrixRT1 r j) := by
    simp [map_sum, map_smul]
  change (∑ j : Fin 8,
      c j • pressurePolyLinearP1 (fun r : Fin 3 => divergenceMatrixRT1 r j)) =
    pressurePolyLinearP1 (divergenceMatrixRT1.mulVec c)
  rw [← hlin]
  congr 1
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Coefficients of `div(I_h q)` in the `P_1` pressure basis. -/
noncomputable def rt1InterpolantDivergenceCoeff (q : VecPolyR) : Fin 3 → ℝ :=
  constraintMatrixRT1ᵀ.mulVec (rt1FluxInterpCoeff q)

/-- Divergence of the `RT_1` interpolant is represented exactly by the
pressure-basis coefficients `constraintMatrixRT1ᵀ *ᵥ rt1FluxInterpCoeff q`. -/
theorem referenceDivergence_referenceRT1InterpolantR (q : VecPolyR) :
    referenceDivergenceRT1R (referenceRT1InterpolantR q) =
      pressurePolyP1 (rt1InterpolantDivergenceCoeff q) := by
  rw [← rt1FluxInterpCoeff_basisLin q]
  rw [referenceDivergence_basisLinRT1R]
  simp [rt1InterpolantDivergenceCoeff, constraintMatrixRT1]

/-- Weak divergence test vector of the `RT_1` interpolant against the `P_1`
pressure basis `{1, x, y}`. -/
noncomputable def rt1WeakDivergenceMomentVector (q : VecPolyR) : Fin 3 → ℝ :=
  loadVectorP1 (referenceDivergenceRT1R (referenceRT1InterpolantR q))

/-- Componentwise integral form of the weak divergence test vector. -/
theorem rt1WeakDivergenceMomentVector_apply (q : VecPolyR) (j : Fin 3) :
    rt1WeakDivergenceMomentVector q j =
      triIntegralR
        (referenceDivergenceRT1R (referenceRT1InterpolantR q) *
          pressureBasisP1 j) := rfl

/-- The weak divergence test vector is the pressure mass matrix applied to the
divergence coefficients. -/
theorem rt1WeakDivergenceMomentVector_eq_mulVec (q : VecPolyR) :
    rt1WeakDivergenceMomentVector q =
      pressureMassMatrixP1.mulVec (rt1InterpolantDivergenceCoeff q) := by
  unfold rt1WeakDivergenceMomentVector
  rw [referenceDivergence_referenceRT1InterpolantR q]
  rw [loadVectorP1_pressurePolyP1]

lemma pressureMassMatrixP1_transpose :
    pressureMassMatrixP1ᵀ = pressureMassMatrixP1 := by
  ext i j
  rw [Matrix.transpose_apply]
  exact pressureMassMatrixP1_apply_comm j i

lemma pressureMassMatrixP2_transpose :
    pressureMassMatrixP2ᵀ = pressureMassMatrixP2 := by
  ext i j
  rw [Matrix.transpose_apply]
  exact pressureMassMatrixP2_apply_comm j i

lemma weakConstraintMatrixRT1_transpose :
    weakConstraintMatrixRT1ᵀ = pressureMassMatrixP1 * constraintMatrixRT1ᵀ := by
  rw [weakConstraintMatrixRT1, Matrix.transpose_mul,
    pressureMassMatrixP1_transpose]

lemma weakConstraintMatrixRT2_transpose :
    weakConstraintMatrixRT2ᵀ = pressureMassMatrixP2 * constraintMatrixRT2Rᵀ := by
  rw [weakConstraintMatrixRT2, constraintMatrixRT2Real_eq_constraintMatrixRT2R,
    Matrix.transpose_mul, pressureMassMatrixP2_transpose]

/-- The weak divergence test vector is equivalently the weak constraint matrix
transpose acting on the flux coefficients. -/
theorem rt1WeakDivergenceMomentVector_eq_weakConstraint (q : VecPolyR) :
    rt1WeakDivergenceMomentVector q =
      weakConstraintMatrixRT1ᵀ.mulVec (rt1FluxInterpCoeff q) := by
  rw [rt1WeakDivergenceMomentVector_eq_mulVec]
  rw [weakConstraintMatrixRT1_transpose]
  unfold rt1InterpolantDivergenceCoeff
  rw [← Matrix.mulVec_mulVec]

/-! ## RT2 divergence reproduction and weak-divergence moments -/

lemma constraintMatrixRT2R_transpose_apply (r : Fin 6) (j : Fin 15) :
    constraintMatrixRT2Rᵀ r j = ((divergenceMatrixRT2 r j : ℚ) : ℝ) := by
  fin_cases r <;> fin_cases j <;>
    simp [constraintMatrixRT2R, divergenceMatrixRT2, Matrix.transpose_apply]

/-- Divergence of a reference `RT_2` basis field in the pressure basis
`(1, x, y, x², xy, y²)` has the explicit real coefficients of
`constraintMatrixRT2Rᵀ`. -/
lemma referenceDivergence_basisRT2R (j : Fin 15) :
    referenceDivergenceRT2R (basisRT2R j) =
      pressurePolyP2 (fun r : Fin 6 =>
        ((divergenceMatrixRT2 r j : ℚ) : ℝ)) := by
  change referenceDivergenceRT2R (mapRatToRealVec (basisRT2 j)) = _
  rw [divVecRT2R_mapRatToRealVec]
  change MvPolynomial.map (algebraMap ℚ ℝ) (divRT2 (basisRT2 j)) = _
  rw [divergenceMatrixRT2_apply j]
  rw [pressurePolyP2_eq_quadratic]
  simp [map_add, map_mul, map_pow]

/-- Divergence reproduction on the whole `RT_2` span in pressure-basis
coefficients. -/
theorem referenceDivergence_basisLinRT2R (c : Fin 15 → ℝ) :
    referenceDivergenceRT2R (basisLinRT2R c) =
      pressurePolyP2 (constraintMatrixRT2Rᵀ.mulVec c) := by
  let D : VecPolyR →ₗ[ℝ] R2PolyR :=
    { toFun := referenceDivergenceRT2R
      map_add' := referenceDivergenceRT2R_add
      map_smul' := referenceDivergenceRT2R_smul }
  have hsum :
      referenceDivergenceRT2R (basisLinRT2R c) =
        ∑ j : Fin 15, c j • referenceDivergenceRT2R (basisRT2R j) := by
    change D (basisLinRT2R c) = _
    change D (∑ j : Fin 15, c j • basisRT2R j) = _
    simp [D, map_sum, map_smul]
  rw [hsum]
  simp only [referenceDivergence_basisRT2R]
  have hlin :
      pressurePolyLinearP2
          (∑ j : Fin 15, c j • (fun r : Fin 6 =>
            ((divergenceMatrixRT2 r j : ℚ) : ℝ))) =
        ∑ j : Fin 15,
          c j • pressurePolyLinearP2
            (fun r : Fin 6 => ((divergenceMatrixRT2 r j : ℚ) : ℝ)) := by
    simp [map_sum, map_smul]
  change (∑ j : Fin 15,
      c j • pressurePolyLinearP2 (fun r : Fin 6 =>
        ((divergenceMatrixRT2 r j : ℚ) : ℝ))) =
    pressurePolyLinearP2 (constraintMatrixRT2Rᵀ.mulVec c)
  rw [← hlin]
  congr 1
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [constraintMatrixRT2R_transpose_apply r j]
  ring

/-- Coefficients of `div(I_h q)` in the `P_2` pressure basis. -/
noncomputable def rt2InterpolantDivergenceCoeff (q : VecPolyR) : Fin 6 → ℝ :=
  constraintMatrixRT2Rᵀ.mulVec (rt2FluxInterpCoeff q)

/-- Divergence of the `RT_2` interpolant is represented exactly by the
pressure-basis coefficients `constraintMatrixRT2Rᵀ *ᵥ rt2FluxInterpCoeff q`. -/
theorem referenceDivergence_referenceRT2InterpolantR (q : VecPolyR) :
    referenceDivergenceRT2R (referenceRT2InterpolantR q) =
      pressurePolyP2 (rt2InterpolantDivergenceCoeff q) := by
  rw [← rt2FluxInterpCoeff_basisLin q]
  rw [referenceDivergence_basisLinRT2R]
  rfl

/-- Weak divergence test vector of the `RT_2` interpolant against the `P_2`
pressure basis `{1, x, y, x², xy, y²}`. -/
noncomputable def rt2WeakDivergenceMomentVector (q : VecPolyR) : Fin 6 → ℝ :=
  loadVectorP2 (referenceDivergenceRT2R (referenceRT2InterpolantR q))

/-- Componentwise integral form of the weak divergence test vector. -/
theorem rt2WeakDivergenceMomentVector_apply (q : VecPolyR) (j : Fin 6) :
    rt2WeakDivergenceMomentVector q j =
      triIntegralR
        (referenceDivergenceRT2R (referenceRT2InterpolantR q) *
          pressureBasisP2 j) := rfl

/-- The weak divergence test vector is the pressure mass matrix applied to the
divergence coefficients. -/
theorem rt2WeakDivergenceMomentVector_eq_mulVec (q : VecPolyR) :
    rt2WeakDivergenceMomentVector q =
      pressureMassMatrixP2.mulVec (rt2InterpolantDivergenceCoeff q) := by
  unfold rt2WeakDivergenceMomentVector
  rw [referenceDivergence_referenceRT2InterpolantR q]
  rw [loadVectorP2_pressurePolyP2]

/-- The weak divergence test vector is equivalently the weak constraint matrix
transpose acting on the flux coefficients. -/
theorem rt2WeakDivergenceMomentVector_eq_weakConstraint (q : VecPolyR) :
    rt2WeakDivergenceMomentVector q =
      weakConstraintMatrixRT2ᵀ.mulVec (rt2FluxInterpCoeff q) := by
  rw [rt2WeakDivergenceMomentVector_eq_mulVec]
  rw [weakConstraintMatrixRT2_transpose]
  unfold rt2InterpolantDivergenceCoeff
  rw [← Matrix.mulVec_mulVec]

/-! ## Interpolation weak-divergence residual against pressure tests -/

/-- The interpolation weak-divergence residual against the `P_1` pressure
tests: the difference of `∫_T div(I_h q) χ_j` and `∫_T div(q) χ_j`. -/
noncomputable def rt1InterpolationDivergenceResidual (q : VecPolyR) : Fin 3 → ℝ :=
  rt1WeakDivergenceMomentVector q -
    loadVectorP1 (referenceDivergenceRT1R q)

/-- Componentwise integral form of the `RT_1` interpolation divergence
residual. -/
theorem rt1InterpolationDivergenceResidual_apply (q : VecPolyR) (j : Fin 3) :
    rt1InterpolationDivergenceResidual q j =
      triIntegralR
          (referenceDivergenceRT1R (referenceRT1InterpolantR q) *
            pressureBasisP1 j) -
        triIntegralR
          (referenceDivergenceRT1R q * pressureBasisP1 j) := rfl

/-- Explicit matrix formula for the `RT_1` interpolation divergence
residual. -/
theorem rt1InterpolationDivergenceResidual_eq (q : VecPolyR) :
    rt1InterpolationDivergenceResidual q =
      pressureMassMatrixP1.mulVec (rt1InterpolantDivergenceCoeff q) -
        loadVectorP1 (referenceDivergenceRT1R q) := by
  funext j
  simp [rt1InterpolationDivergenceResidual,
    rt1WeakDivergenceMomentVector_eq_mulVec]

/-- Weak divergence reproduction on the `RT_1` span: the interpolation
divergence residual vanishes identically on every `RT_1` field. -/
theorem rt1InterpolationDivergenceResidual_basisLinRT1R (c : Fin 8 → ℝ) :
    rt1InterpolationDivergenceResidual (basisLinRT1R c) = 0 := by
  have hdiv :
      referenceDivergenceRT1R (referenceRT1InterpolantR (basisLinRT1R c)) =
        referenceDivergenceRT1R (basisLinRT1R c) := by
    rw [referenceRT1InterpolantR_reproduce c]
  funext j
  simp [rt1InterpolationDivergenceResidual, rt1WeakDivergenceMomentVector, hdiv]

/-- The interpolation weak-divergence residual against the `P_2` pressure
tests. -/
noncomputable def rt2InterpolationDivergenceResidual (q : VecPolyR) : Fin 6 → ℝ :=
  rt2WeakDivergenceMomentVector q -
    loadVectorP2 (referenceDivergenceRT2R q)

/-- Componentwise integral form of the `RT_2` interpolation divergence
residual. -/
theorem rt2InterpolationDivergenceResidual_apply (q : VecPolyR) (j : Fin 6) :
    rt2InterpolationDivergenceResidual q j =
      triIntegralR
          (referenceDivergenceRT2R (referenceRT2InterpolantR q) *
            pressureBasisP2 j) -
        triIntegralR
          (referenceDivergenceRT2R q * pressureBasisP2 j) := rfl

/-- Explicit matrix formula for the `RT_2` interpolation divergence
residual. -/
theorem rt2InterpolationDivergenceResidual_eq (q : VecPolyR) :
    rt2InterpolationDivergenceResidual q =
      pressureMassMatrixP2.mulVec (rt2InterpolantDivergenceCoeff q) -
        loadVectorP2 (referenceDivergenceRT2R q) := by
  funext j
  simp [rt2InterpolationDivergenceResidual,
    rt2WeakDivergenceMomentVector_eq_mulVec]

/-- Weak divergence reproduction on the `RT_2` span: the interpolation
divergence residual vanishes identically on every `RT_2` field. -/
theorem rt2InterpolationDivergenceResidual_basisLinRT2R (c : Fin 15 → ℝ) :
    rt2InterpolationDivergenceResidual (basisLinRT2R c) = 0 := by
  have hdiv :
      referenceDivergenceRT2R (referenceRT2InterpolantR (basisLinRT2R c)) =
        referenceDivergenceRT2R (basisLinRT2R c) := by
    rw [referenceRT2InterpolantR_reproduce c]
  funext j
  simp [rt2InterpolationDivergenceResidual, rt2WeakDivergenceMomentVector, hdiv]

/-! ## Weak-divergence/load consistency residual -/

/-- Weak-divergence/load residual for the `RT_1`/`P_1` mixed pressure equation
`-div q = f`: `R_j = ∫_T div(I_h q) χ_j + ∫_T f χ_j`, `χ_j` the `P_1`
pressure basis. -/
noncomputable def rt1WeakDivergenceLoadResidual
    (q : VecPolyR) (f : R2PolyR) : Fin 3 → ℝ :=
  rt1WeakDivergenceMomentVector q + loadVectorP1 f

/-- Componentwise integral form of the `RT_1` weak-divergence/load residual. -/
theorem rt1WeakDivergenceLoadResidual_apply
    (q : VecPolyR) (f : R2PolyR) (j : Fin 3) :
    rt1WeakDivergenceLoadResidual q f j =
      triIntegralR
          (referenceDivergenceRT1R (referenceRT1InterpolantR q) *
            pressureBasisP1 j) +
        triIntegralR (f * pressureBasisP1 j) := rfl

/-- The residual combines the two terms into a single pressure-test integral. -/
theorem rt1WeakDivergenceLoadResidual_apply_integral
    (q : VecPolyR) (f : R2PolyR) (j : Fin 3) :
    rt1WeakDivergenceLoadResidual q f j =
      triIntegralR
        ((referenceDivergenceRT1R (referenceRT1InterpolantR q) + f) *
          pressureBasisP1 j) := by
  rw [rt1WeakDivergenceLoadResidual_apply]
  rw [add_mul, triIntegralR_add]

/-- Weak pairing of the `RT_1` residual against an arbitrary `P_1` test
polynomial. -/
theorem rt1WeakDivergenceLoadResidual_dot_pressurePoly
    (q : VecPolyR) (f : R2PolyR) (d : Fin 3 → ℝ) :
    (∑ j : Fin 3, d j * rt1WeakDivergenceLoadResidual q f j) =
      triIntegralR
        ((referenceDivergenceRT1R (referenceRT1InterpolantR q) + f) *
          pressurePolyP1 d) := by
  have h1 := loadVectorP1_dot_pressurePoly
    (referenceDivergenceRT1R (referenceRT1InterpolantR q)) d
  have h2 := loadVectorP1_dot_pressurePoly f d
  have hl :
      (∑ j : Fin 3, d j * rt1WeakDivergenceLoadResidual q f j) =
        (∑ j : Fin 3, d j *
            loadVectorP1 (referenceDivergenceRT1R
              (referenceRT1InterpolantR q)) j) +
          (∑ j : Fin 3, d j * loadVectorP1 f j) := by
    simp [rt1WeakDivergenceLoadResidual, rt1WeakDivergenceMomentVector,
      Finset.sum_add_distrib, mul_add]
  rw [hl, h1, h2]
  rw [add_mul, triIntegralR_add]

/-- Replacing the load by its `P_1` `L²`-Galerkin projection leaves the
weak-divergence/load residual unchanged (Galerkin consistency). -/
theorem rt1WeakDivergenceLoadResidual_pressureProjectionP1
    (q : VecPolyR) (f : R2PolyR) :
    rt1WeakDivergenceLoadResidual q (pressureProjectionP1 f) =
      rt1WeakDivergenceLoadResidual q f := by
  unfold rt1WeakDivergenceLoadResidual
  rw [loadVectorP1_pressureProjectionP1]

/-- Explicit matrix formula expressing the residual through the `P_1`
pressure projection coefficients and the flux divergence coefficients. -/
theorem rt1WeakDivergenceLoadResidual_eq_projected_mulVec
    (q : VecPolyR) (f : R2PolyR) :
    rt1WeakDivergenceLoadResidual q f =
      pressureMassMatrixP1.mulVec
        (rt1InterpolantDivergenceCoeff q + rt1PressureProjCoeff f) := by
  funext j
  simp only [rt1WeakDivergenceLoadResidual, Pi.add_apply]
  rw [rt1WeakDivergenceMomentVector_eq_mulVec]
  rw [Matrix.mulVec_add]
  rw [rt1PressureProjCoeff_normal f]
  rfl

/-- Weak-divergence/load residual for the `RT_2`/`P_2` mixed pressure equation
`-div q = f`: `R_j = ∫_T div(I_h q) χ_j + ∫_T f χ_j`, `χ_j` the `P_2`
pressure basis. -/
noncomputable def rt2WeakDivergenceLoadResidual
    (q : VecPolyR) (f : R2PolyR) : Fin 6 → ℝ :=
  rt2WeakDivergenceMomentVector q + loadVectorP2 f

/-- Componentwise integral form of the `RT_2` weak-divergence/load residual. -/
theorem rt2WeakDivergenceLoadResidual_apply
    (q : VecPolyR) (f : R2PolyR) (j : Fin 6) :
    rt2WeakDivergenceLoadResidual q f j =
      triIntegralR
          (referenceDivergenceRT2R (referenceRT2InterpolantR q) *
            pressureBasisP2 j) +
        triIntegralR (f * pressureBasisP2 j) := rfl

/-- The residual combines the two terms into a single pressure-test integral. -/
theorem rt2WeakDivergenceLoadResidual_apply_integral
    (q : VecPolyR) (f : R2PolyR) (j : Fin 6) :
    rt2WeakDivergenceLoadResidual q f j =
      triIntegralR
        ((referenceDivergenceRT2R (referenceRT2InterpolantR q) + f) *
          pressureBasisP2 j) := by
  rw [rt2WeakDivergenceLoadResidual_apply]
  rw [add_mul, triIntegralR_add]

/-- Weak pairing of the `RT_2` residual against an arbitrary `P_2` test
polynomial. -/
theorem rt2WeakDivergenceLoadResidual_dot_pressurePoly
    (q : VecPolyR) (f : R2PolyR) (d : Fin 6 → ℝ) :
    (∑ j : Fin 6, d j * rt2WeakDivergenceLoadResidual q f j) =
      triIntegralR
        ((referenceDivergenceRT2R (referenceRT2InterpolantR q) + f) *
          pressurePolyP2 d) := by
  have h1 := loadVectorP2_dot_pressurePoly
    (referenceDivergenceRT2R (referenceRT2InterpolantR q)) d
  have h2 := loadVectorP2_dot_pressurePoly f d
  have hl :
      (∑ j : Fin 6, d j * rt2WeakDivergenceLoadResidual q f j) =
        (∑ j : Fin 6, d j *
            loadVectorP2 (referenceDivergenceRT2R
              (referenceRT2InterpolantR q)) j) +
          (∑ j : Fin 6, d j * loadVectorP2 f j) := by
    simp [rt2WeakDivergenceLoadResidual, rt2WeakDivergenceMomentVector,
      Finset.sum_add_distrib, mul_add]
  rw [hl, h1, h2]
  rw [add_mul, triIntegralR_add]

/-- Replacing the load by its `P_2` `L²`-Galerkin projection leaves the
weak-divergence/load residual unchanged (Galerkin consistency). -/
theorem rt2WeakDivergenceLoadResidual_pressureProjectionP2
    (q : VecPolyR) (f : R2PolyR) :
    rt2WeakDivergenceLoadResidual q (pressureProjectionP2 f) =
      rt2WeakDivergenceLoadResidual q f := by
  unfold rt2WeakDivergenceLoadResidual
  rw [loadVectorP2_pressureProjectionP2]

/-- Explicit matrix formula expressing the residual through the `P_2`
pressure projection coefficients and the flux divergence coefficients. -/
theorem rt2WeakDivergenceLoadResidual_eq_projected_mulVec
    (q : VecPolyR) (f : R2PolyR) :
    rt2WeakDivergenceLoadResidual q f =
      pressureMassMatrixP2.mulVec
        (rt2InterpolantDivergenceCoeff q + rt2PressureProjCoeff f) := by
  funext j
  simp only [rt2WeakDivergenceLoadResidual, Pi.add_apply]
  rw [rt2WeakDivergenceMomentVector_eq_mulVec]
  rw [Matrix.mulVec_add]
  rw [rt2PressureProjCoeff_normal f]
  rfl

/-! ## Local weak-divergence integral equals boundary face moments -/

/-- Local weak-divergence integral of the `RT_1` interpolant (constant pressure
test) equals the sum of the three constant outward face moments of the input
flux field. -/
theorem referenceDivergenceIntegral_referenceRT1InterpolantR (q : VecPolyR) :
    referenceDivergenceIntegralRT1R (referenceRT1InterpolantR q) =
      faceMomentRT1R 0 0 q + faceMomentRT1R 1 0 q + faceMomentRT1R 2 0 q := by
  unfold referenceRT1InterpolantR
  rw [referenceInterpolantRT1R_divergenceIntegral]
  simp [referenceMomentRowRT1R]

/-- The same local weak-divergence/boundary-face identity written with the
actual reference-triangle Lebesgue integral. -/
theorem referenceDivergenceIntegral_referenceRT1InterpolantR_volume
    (q : VecPolyR) :
    (∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (referenceDivergenceRT1R (referenceRT1InterpolantR q)) ∂volume) =
      faceMomentRT1R 0 0 q + faceMomentRT1R 1 0 q + faceMomentRT1R 2 0 q := by
  rw [eval_integral_referenceTriangleSet_volume]
  exact referenceDivergenceIntegral_referenceRT1InterpolantR q

/-- The constant `P_1` pressure test `χ₀ = 1` of the `RT_1` weak divergence
vector equals the boundary face-moment flux. -/
theorem rt1WeakDivergenceMomentVector_zero_eq_boundaryFaceFlux (q : VecPolyR) :
    rt1WeakDivergenceMomentVector q 0 =
      faceMomentRT1R 0 0 q + faceMomentRT1R 1 0 q + faceMomentRT1R 2 0 q := by
  unfold rt1WeakDivergenceMomentVector
  change loadMomentP1
      (referenceDivergenceRT1R (referenceRT1InterpolantR q)) 0 = _
  unfold loadMomentP1 pressureBasisP1
  simp only [Matrix.cons_val_zero, mul_one]
  change referenceDivergenceIntegralRT1R
      (referenceRT1InterpolantR q) = _
  rw [referenceDivergenceIntegral_referenceRT1InterpolantR]

/-- Local weak-divergence integral of the `RT_2` interpolant (constant pressure
test) equals the sum of the three constant outward face moments of the input
flux field. -/
theorem referenceDivergenceIntegral_referenceRT2InterpolantR (q : VecPolyR) :
    referenceDivergenceIntegralRT2R (referenceRT2InterpolantR q) =
      faceMomentRT2R 0 0 q + faceMomentRT2R 1 0 q + faceMomentRT2R 2 0 q := by
  unfold referenceRT2InterpolantR
  rw [referenceInterpolantRT2R_divergenceIntegral]
  simp [referenceMomentRowRT2R, fin3OfNat]

/-- The same local weak-divergence/boundary-face identity written with the
actual reference-triangle Lebesgue integral. -/
theorem referenceDivergenceIntegral_referenceRT2InterpolantR_volume
    (q : VecPolyR) :
    (∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (referenceDivergenceRT2R (referenceRT2InterpolantR q)) ∂volume) =
      faceMomentRT2R 0 0 q + faceMomentRT2R 1 0 q + faceMomentRT2R 2 0 q := by
  rw [eval_integral_referenceTriangleSet_volume]
  exact referenceDivergenceIntegral_referenceRT2InterpolantR q

/-- The constant `P_2` pressure test `χ₀ = 1` of the `RT_2` weak divergence
vector equals the boundary face-moment flux. -/
theorem rt2WeakDivergenceMomentVector_zero_eq_boundaryFaceFlux (q : VecPolyR) :
    rt2WeakDivergenceMomentVector q 0 =
      faceMomentRT2R 0 0 q + faceMomentRT2R 1 0 q + faceMomentRT2R 2 0 q := by
  unfold rt2WeakDivergenceMomentVector
  change loadMomentP2
      (referenceDivergenceRT2R (referenceRT2InterpolantR q)) 0 = _
  unfold loadMomentP2 pressureBasisP2
  simp only [Matrix.cons_val_zero, mul_one]
  change referenceDivergenceIntegralRT2R
      (referenceRT2InterpolantR q) = _
  rw [referenceDivergenceIntegral_referenceRT2InterpolantR]

/-! ## Remaining analytic obligations (not assumed or proved here) -/

/-- `ℓ¹` norm of a finite real vector. -/
noncomputable def l1NormFin {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |v i|

/-- Quantitative local consistency obligation for `RT_1`: along a mesh family
with cell size `h > 0`, the `ℓ¹` norm of the reference weak-divergence/load
residual is bounded by `C_cons * h^k * dataNorm`, with `C_cons` independent of
`h`.  This predicate is **not** proved in this file. -/
def RT1WeakDivergenceConsistencyBound
    (q : ℝ → VecPolyR) (f : ℝ → R2PolyR) (k : ℕ)
    (C_cons dataNorm : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h →
    l1NormFin (rt1WeakDivergenceLoadResidual (q h) (f h)) ≤
      C_cons * h ^ k * dataNorm

/-- Quantitative local consistency obligation for `RT_2`.  This predicate is
**not** proved in this file. -/
def RT2WeakDivergenceConsistencyBound
    (q : ℝ → VecPolyR) (f : ℝ → R2PolyR) (k : ℕ)
    (C_cons dataNorm : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h →
    l1NormFin (rt2WeakDivergenceLoadResidual (q h) (f h)) ≤
      C_cons * h ^ k * dataNorm

/-- Mesh-uniform stability obligation for the linearized mixed KKT operator
`K h : E →ₗ[ℝ] R` on the actual global assembled space: a constant `C_stab`
independent of `h` controls the solution error by the residual.  This is the
remaining global analytic input; it is **not** asserted or proved here. -/
def MeshUniformMixedStability
    (E R : Type*) [NormedAddCommGroup E] [NormedAddCommGroup R]
    [Module ℝ E] [Module ℝ R]
    (K : ℝ → E →ₗ[ℝ] R) (C_stab : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ e : E, ‖e‖ ≤ C_stab * ‖K h e‖

/-- Conditional statement of what convergence needs: local `O(h^k)`
weak-divergence consistency plus mesh-uniform mixed stability.  Both fields
are analytic obligations for the concrete global scheme and are not discharged
by the reference-cell algebraic identities above. -/
structure MixedConsistencyStabilityObligations
    (E R : Type*) [NormedAddCommGroup E] [NormedAddCommGroup R]
    [Module ℝ E] [Module ℝ R]
    (K : ℝ → E →ₗ[ℝ] R) (residual : ℝ → R)
    (k : ℕ) (C_cons C_stab dataNorm : ℝ) : Prop where
  residual_bound : ∀ h : ℝ, 0 < h →
    ‖residual h‖ ≤ C_cons * h ^ k * dataNorm
  stability : MeshUniformMixedStability E R K C_stab

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.constraintMatrixRT2R_transpose_apply
#print axioms HOFVM.PFRTTri.pressurePolyP1_eq_linear
#print axioms HOFVM.PFRTTri.pressurePolyP2_eq_quadratic
#print axioms HOFVM.PFRTTri.referenceDivergence_basisLinRT1R
#print axioms HOFVM.PFRTTri.referenceDivergence_referenceRT1InterpolantR
#print axioms HOFVM.PFRTTri.rt1WeakDivergenceMomentVector_eq_mulVec
#print axioms HOFVM.PFRTTri.rt1WeakDivergenceMomentVector_eq_weakConstraint
#print axioms HOFVM.PFRTTri.referenceDivergence_basisLinRT2R
#print axioms HOFVM.PFRTTri.referenceDivergence_referenceRT2InterpolantR
#print axioms HOFVM.PFRTTri.rt2WeakDivergenceMomentVector_eq_mulVec
#print axioms HOFVM.PFRTTri.rt2WeakDivergenceMomentVector_eq_weakConstraint
#print axioms HOFVM.PFRTTri.rt1InterpolationDivergenceResidual_eq
#print axioms HOFVM.PFRTTri.rt1InterpolationDivergenceResidual_basisLinRT1R
#print axioms HOFVM.PFRTTri.rt2InterpolationDivergenceResidual_eq
#print axioms HOFVM.PFRTTri.rt2InterpolationDivergenceResidual_basisLinRT2R
#print axioms HOFVM.PFRTTri.rt1WeakDivergenceLoadResidual_dot_pressurePoly
#print axioms HOFVM.PFRTTri.rt1WeakDivergenceLoadResidual_pressureProjectionP1
#print axioms HOFVM.PFRTTri.rt1WeakDivergenceLoadResidual_eq_projected_mulVec
#print axioms HOFVM.PFRTTri.rt2WeakDivergenceLoadResidual_dot_pressurePoly
#print axioms HOFVM.PFRTTri.rt2WeakDivergenceLoadResidual_pressureProjectionP2
#print axioms HOFVM.PFRTTri.rt2WeakDivergenceLoadResidual_eq_projected_mulVec
#print axioms HOFVM.PFRTTri.referenceDivergenceIntegral_referenceRT1InterpolantR
#print axioms HOFVM.PFRTTri.referenceDivergenceIntegral_referenceRT1InterpolantR_volume
#print axioms HOFVM.PFRTTri.rt1WeakDivergenceMomentVector_zero_eq_boundaryFaceFlux
#print axioms HOFVM.PFRTTri.referenceDivergenceIntegral_referenceRT2InterpolantR
#print axioms HOFVM.PFRTTri.referenceDivergenceIntegral_referenceRT2InterpolantR_volume
#print axioms HOFVM.PFRTTri.rt2WeakDivergenceMomentVector_zero_eq_boundaryFaceFlux
