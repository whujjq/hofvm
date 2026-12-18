/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDiscreteErrorEquation
import HOFVM.PFRTTri.ReferenceInterpolationRT1
import HOFVM.PFRTTri.ReferenceInterpolationRT2
import HOFVM.PFRTTri.ReferencePressureProjection

/-!
# Concrete reference-cell interpolation residual and mixed error equation

This file instantiates the algebraic mixed error equation of
`ReferenceDiscreteErrorEquation.lean` with the *actual* reference-cell
`RT_1` / `RT_2` interpolation and pressure projection already constructed in
`ReferenceInterpolationRT1.lean`, `ReferenceInterpolationRT2.lean`, and
`ReferencePressureProjection.lean`.

For the reference `RT_1` system with mass `rt1MassMatrix a b c`, constraint
`constraintMatrixRT1`, and physical source right-hand side
`referenceSourceRHSRT1 fFlux f = (fFlux, loadVectorP1 f)`, the approximate
pair has

* flux component `rt1FluxInterpCoeff q`: the coefficient vector of the real
  `RT_1` interpolant `referenceRT1InterpolantR q` of a polynomial flux field
  `q : VecPolyR`, equivalently the unique coefficients realizing the eight
  reference moments `referenceMomentRowRT1R i q`;
* pressure component `rt1PressureProjCoeff p`: the coefficients of the
  reference `L²`-Galerkin pressure projection `pressureProjectionP1 p` of a
  polynomial pressure field `p : R2PolyR`, determined by the load moments
  `loadVectorP1 p`.

The discrete residual is the existing algebraic residual
`kktResidualGen W B rhs zI = rhs - kktMapGen W B zI`.  Its components are
identified explicitly as

* flux residual:
  `fFlux - W *ᵥ rt1FluxInterpCoeff q + B *ᵥ rt1PressureProjCoeff p`;
* pressure residual:
  `loadVectorP1 f + Bᵀ *ᵥ rt1FluxInterpCoeff q`.

Thus the flux residual contains the prescribed flux load, the mass action on
the moment-determined RT interpolant, and the constraint action on the chosen
pressure coefficients; the pressure residual contains the physical load
moments and the transpose constraint (divergence) action on the interpolated
flux.  The `RT_2` statements are identical with `P_2` load/constraint data.

For any discrete solution `zH` of the reference-cell KKT system, the error
`kktErrorGen zH zI = zH - zI` satisfies the same KKT operator with right-hand
side equal to this concrete residual.  Under the already proved reference
cell SPD mass and injective constraint hypotheses, the error vanishes iff the
residual vanishes.

Scope.  This is only the reference-cell interpolation/residual instantiation.
It does not include any global assembly, shared-face continuity, Dirichlet or
mixed boundary lifting, or pure-Neumann gauge.  In particular no analytic
consistency estimate, approximation estimate, or mesh-independent stability
bound for the inverse KKT map is proved here: those remain open and are
required before obtaining a convergence-order theorem.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Reference `RT_1` interpolation and pressure-projection data -/

/-- The eight reference `RT_1` moment rows of a real polynomial flux field. -/
noncomputable def rt1FluxMomentData (q : VecPolyR) : RT1MomentDataR :=
  fun i => referenceMomentRowRT1R i q

/-- Coefficient vector of the real reference-cell `RT_1` interpolant of `q`. -/
noncomputable def rt1FluxInterpCoeff (q : VecPolyR) : Fin 8 → ℝ :=
  referenceInterpolationCoeffsRT1R (rt1FluxMomentData q)

theorem rt1FluxInterpCoeff_eq (q : VecPolyR) :
    rt1FluxInterpCoeff q =
      referenceInterpolationCoeffsRT1R
        (fun i => referenceMomentRowRT1R i q) := rfl

/-- The coefficient vector expands to the real `RT_1` interpolant of `q`. -/
theorem rt1FluxInterpCoeff_basisLin (q : VecPolyR) :
    basisLinRT1R (rt1FluxInterpCoeff q) = referenceRT1InterpolantR q := rfl

/-- The interpolant coefficients reproduce every reference moment of `q`. -/
theorem rt1FluxInterpCoeff_moment (q : VecPolyR) (i : Fin 8) :
    referenceMomentRowRT1R i (basisLinRT1R (rt1FluxInterpCoeff q)) =
      referenceMomentRowRT1R i q := by
  change referenceMomentRowRT1R i
      (referenceInterpolantRT1R (rt1FluxMomentData q)) =
    rt1FluxMomentData q i
  exact referenceInterpolantRT1R_moment (rt1FluxMomentData q) i

/-- Coefficients of the reference-cell `P_1` pressure projection of `p`. -/
noncomputable def rt1PressureProjCoeff (p : R2PolyR) : Fin 3 → ℝ :=
  pressureProjectionCoeffP1 (loadVectorP1 p)

/-- The pressure projection coefficients solve the `P_1` load normal equations. -/
theorem rt1PressureProjCoeff_normal (p : R2PolyR) :
    pressureMassMatrixP1.mulVec (rt1PressureProjCoeff p) = loadVectorP1 p :=
  pressureMassMatrixP1_mulVec_pressureProjectionCoeffP1 (loadVectorP1 p)

/-- The pressure projection coefficients represent `pressureProjectionP1 p`. -/
theorem rt1PressureProjCoeff_poly (p : R2PolyR) :
    pressurePolyP1 (rt1PressureProjCoeff p) = pressureProjectionP1 p := rfl

/-- Reference-cell approximate pair with an arbitrary chosen pressure vector. -/
noncomputable def referenceRT1ApproxPair (q : VecPolyR) (u : Fin 3 → ℝ) :
    (Fin 8 → ℝ) × (Fin 3 → ℝ) :=
  (rt1FluxInterpCoeff q, u)

/-- Reference-cell approximate pair: real `RT_1` flux interpolant and `P_1`
`L²`-Galerkin pressure projection. -/
noncomputable def referenceRT1ProjectionPair (q : VecPolyR) (p : R2PolyR) :
    (Fin 8 → ℝ) × (Fin 3 → ℝ) :=
  referenceRT1ApproxPair q (rt1PressureProjCoeff p)

/-! ## Reference `RT_1` residual components and error equation -/

/-- Explicit components of the reference-cell `RT_1` residual for an arbitrary
chosen pressure vector: load, interpolant mass action, and constraint action. -/
theorem referenceRT1_residual_components
    {a b c : ℝ} (fFlux : Fin 8 → ℝ) (f : R2PolyR)
    (q : VecPolyR) (u : Fin 3 → ℝ) :
    kktResidualFluxGen (rt1MassMatrix a b c) constraintMatrixRT1
        (referenceSourceRHSRT1 fFlux f) (referenceRT1ApproxPair q u) =
      fFlux - (rt1MassMatrix a b c).mulVec (rt1FluxInterpCoeff q)
        + constraintMatrixRT1.mulVec u ∧
    kktResidualPressureGen constraintMatrixRT1
        (referenceSourceRHSRT1 fFlux f) (referenceRT1ApproxPair q u) =
      loadVectorP1 f + constraintMatrixRT1ᵀ.mulVec (rt1FluxInterpCoeff q) := by
  constructor
  · funext i
    simp [kktResidualFluxGen, referenceRT1ApproxPair, referenceSourceRHSRT1,
      Pi.sub_apply]
    ring
  · funext j
    simp [kktResidualPressureGen, referenceRT1ApproxPair, referenceSourceRHSRT1]

/-- The transpose constraint action on flux coefficients is the explicit
reference `RT_1` divergence matrix action. -/
theorem constraintMatrixRT1_transpose_mulVec_eq_divergence (v : Fin 8 → ℝ) :
    constraintMatrixRT1ᵀ.mulVec v = divergenceMatrixRT1.mulVec v := by
  simp [constraintMatrixRT1]

/-- Concrete reference-cell `RT_1` mixed error equation for any approximate
pair with arbitrary chosen pressure vector. -/
theorem referenceRT1_approx_error_equation
    {a b c : ℝ} (fFlux : Fin 8 → ℝ) (f : R2PolyR)
    (q : VecPolyR) (u : Fin 3 → ℝ)
    {zH : (Fin 8 → ℝ) × (Fin 3 → ℝ)}
    (hzH : kktMap (rt1MassMatrix a b c) constraintMatrixRT1 zH =
      referenceSourceRHSRT1 fFlux f) :
    kktMapGen (rt1MassMatrix a b c) constraintMatrixRT1
        (kktErrorGen zH (referenceRT1ApproxPair q u)) =
      kktResidualGen (rt1MassMatrix a b c) constraintMatrixRT1
        (referenceSourceRHSRT1 fFlux f) (referenceRT1ApproxPair q u) :=
  kkt_error_equation_gen (zI := referenceRT1ApproxPair q u) hzH

/-- Explicit flux and pressure components of the concrete reference-cell `RT_1`
error equation for an arbitrary chosen pressure vector. -/
theorem referenceRT1_approx_error_equation_components
    {a b c : ℝ} (fFlux : Fin 8 → ℝ) (f : R2PolyR)
    (q : VecPolyR) (u : Fin 3 → ℝ)
    {zH : (Fin 8 → ℝ) × (Fin 3 → ℝ)}
    (hzH : kktMap (rt1MassMatrix a b c) constraintMatrixRT1 zH =
      referenceSourceRHSRT1 fFlux f) :
    (rt1MassMatrix a b c).mulVec
          (kktErrorFluxGen zH (referenceRT1ApproxPair q u)) -
        constraintMatrixRT1.mulVec
          (kktErrorPressureGen zH (referenceRT1ApproxPair q u)) =
      fFlux - (rt1MassMatrix a b c).mulVec (rt1FluxInterpCoeff q)
        + constraintMatrixRT1.mulVec u ∧
    -(constraintMatrixRT1ᵀ.mulVec
          (kktErrorFluxGen zH (referenceRT1ApproxPair q u))) =
      loadVectorP1 f + constraintMatrixRT1ᵀ.mulVec (rt1FluxInterpCoeff q) := by
  constructor
  · rw [kkt_error_equation_gen_flux (zI := referenceRT1ApproxPair q u) hzH]
    exact (referenceRT1_residual_components (a := a) (b := b) (c := c)
      fFlux f q u).1
  · rw [kkt_error_equation_gen_pressure (zI := referenceRT1ApproxPair q u) hzH]
    exact (referenceRT1_residual_components (a := a) (b := b) (c := c)
      fFlux f q u).2

/-- Concrete reference-cell `RT_1` error equation for the interpolant /
projection pair. -/
theorem referenceRT1_interpolation_error_equation
    {a b c : ℝ} (fFlux : Fin 8 → ℝ) (f : R2PolyR)
    (q : VecPolyR) (p : R2PolyR)
    {zH : (Fin 8 → ℝ) × (Fin 3 → ℝ)}
    (hzH : kktMap (rt1MassMatrix a b c) constraintMatrixRT1 zH =
      referenceSourceRHSRT1 fFlux f) :
    kktMapGen (rt1MassMatrix a b c) constraintMatrixRT1
        (kktErrorGen zH (referenceRT1ProjectionPair q p)) =
      kktResidualGen (rt1MassMatrix a b c) constraintMatrixRT1
        (referenceSourceRHSRT1 fFlux f) (referenceRT1ProjectionPair q p) :=
  kkt_error_equation_gen (zI := referenceRT1ProjectionPair q p) hzH

/-- Explicit flux and pressure components of the reference-cell `RT_1` error
equation for the interpolant / projection pair. -/
theorem referenceRT1_interpolation_error_equation_components
    {a b c : ℝ} (fFlux : Fin 8 → ℝ) (f : R2PolyR)
    (q : VecPolyR) (p : R2PolyR)
    {zH : (Fin 8 → ℝ) × (Fin 3 → ℝ)}
    (hzH : kktMap (rt1MassMatrix a b c) constraintMatrixRT1 zH =
      referenceSourceRHSRT1 fFlux f) :
    (rt1MassMatrix a b c).mulVec
          (kktErrorFluxGen zH (referenceRT1ProjectionPair q p)) -
        constraintMatrixRT1.mulVec
          (kktErrorPressureGen zH (referenceRT1ProjectionPair q p)) =
      fFlux - (rt1MassMatrix a b c).mulVec (rt1FluxInterpCoeff q)
        + constraintMatrixRT1.mulVec (rt1PressureProjCoeff p) ∧
    -(constraintMatrixRT1ᵀ.mulVec
          (kktErrorFluxGen zH (referenceRT1ProjectionPair q p))) =
      loadVectorP1 f + constraintMatrixRT1ᵀ.mulVec (rt1FluxInterpCoeff q) := by
  simpa [referenceRT1ProjectionPair] using
    referenceRT1_approx_error_equation_components (a := a) (b := b) (c := c)
      fFlux f q (rt1PressureProjCoeff p) hzH

/-- Existence of the reference-cell `RT_1` discrete solution and the concrete
error equation for the interpolant / projection pair. -/
theorem referenceRT1_interpolation_error_equation_exists
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (fFlux : Fin 8 → ℝ) (f : R2PolyR) (q : VecPolyR) (p : R2PolyR) :
    ∃ zH : (Fin 8 → ℝ) × (Fin 3 → ℝ),
      kktMap (rt1MassMatrix a b c) constraintMatrixRT1 zH =
          referenceSourceRHSRT1 fFlux f ∧
        kktMapGen (rt1MassMatrix a b c) constraintMatrixRT1
            (kktErrorGen zH (referenceRT1ProjectionPair q p)) =
          kktResidualGen (rt1MassMatrix a b c) constraintMatrixRT1
            (referenceSourceRHSRT1 fFlux f) (referenceRT1ProjectionPair q p) := by
  obtain ⟨zH, hzH, _⟩ :=
    referenceRT1_load_kkt_exists_unique ha hdet fFlux f
  exact ⟨zH, hzH,
    referenceRT1_interpolation_error_equation fFlux f q p hzH⟩

/-- Under symmetric positive definite mass and injective constraints, the
reference-cell `RT_1` interpolation error vanishes iff its residual vanishes. -/
theorem referenceRT1_interpolation_error_eq_zero_iff_residual_eq_zero
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (fFlux : Fin 8 → ℝ) (f : R2PolyR) (q : VecPolyR) (p : R2PolyR)
    {zH : (Fin 8 → ℝ) × (Fin 3 → ℝ)}
    (hzH : kktMap (rt1MassMatrix a b c) constraintMatrixRT1 zH =
      referenceSourceRHSRT1 fFlux f) :
    kktErrorGen zH (referenceRT1ProjectionPair q p) = 0 ↔
      kktResidualGen (rt1MassMatrix a b c) constraintMatrixRT1
        (referenceSourceRHSRT1 fFlux f) (referenceRT1ProjectionPair q p) = 0 :=
  kkt_error_eq_zero_iff_residual_eq_zero
    (QuadPosDefGen.of_fin (rt1MassMatrix_quadPosDef ha hdet))
    constraintMatrixRT1_mulVec_injective hzH

/-! ## Reference `RT_2` interpolation and pressure-projection data -/

/-- The fifteen reference `RT_2` moment rows of a real polynomial flux field. -/
noncomputable def rt2FluxMomentData (q : VecPolyR) : RT2MomentDataR :=
  fun i => referenceMomentRowRT2R i q

/-- Coefficient vector of the real reference-cell `RT_2` interpolant of `q`. -/
noncomputable def rt2FluxInterpCoeff (q : VecPolyR) : Fin 15 → ℝ :=
  referenceInterpolationCoeffsRT2R (rt2FluxMomentData q)

theorem rt2FluxInterpCoeff_eq (q : VecPolyR) :
    rt2FluxInterpCoeff q =
      referenceInterpolationCoeffsRT2R
        (fun i => referenceMomentRowRT2R i q) := rfl

/-- The coefficient vector expands to the real `RT_2` interpolant of `q`. -/
theorem rt2FluxInterpCoeff_basisLin (q : VecPolyR) :
    basisLinRT2R (rt2FluxInterpCoeff q) = referenceRT2InterpolantR q := rfl

/-- The interpolant coefficients reproduce every reference moment of `q`. -/
theorem rt2FluxInterpCoeff_moment (q : VecPolyR) (i : Fin 15) :
    referenceMomentRowRT2R i (basisLinRT2R (rt2FluxInterpCoeff q)) =
      referenceMomentRowRT2R i q := by
  change referenceMomentRowRT2R i
      (referenceInterpolantRT2R (rt2FluxMomentData q)) =
    rt2FluxMomentData q i
  exact referenceInterpolantRT2R_moment (rt2FluxMomentData q) i

/-- Coefficients of the reference-cell `P_2` pressure projection of `p`. -/
noncomputable def rt2PressureProjCoeff (p : R2PolyR) : Fin 6 → ℝ :=
  pressureProjectionCoeffP2 (loadVectorP2 p)

/-- The pressure projection coefficients solve the `P_2` load normal equations. -/
theorem rt2PressureProjCoeff_normal (p : R2PolyR) :
    pressureMassMatrixP2.mulVec (rt2PressureProjCoeff p) = loadVectorP2 p :=
  pressureMassMatrixP2_mulVec_pressureProjectionCoeffP2 (loadVectorP2 p)

/-- The pressure projection coefficients represent `pressureProjectionP2 p`. -/
theorem rt2PressureProjCoeff_poly (p : R2PolyR) :
    pressurePolyP2 (rt2PressureProjCoeff p) = pressureProjectionP2 p := rfl

/-- Reference-cell approximate pair with an arbitrary chosen pressure vector. -/
noncomputable def referenceRT2ApproxPair (q : VecPolyR) (u : Fin 6 → ℝ) :
    (Fin 15 → ℝ) × (Fin 6 → ℝ) :=
  (rt2FluxInterpCoeff q, u)

/-- Reference-cell approximate pair: real `RT_2` flux interpolant and `P_2`
`L²`-Galerkin pressure projection. -/
noncomputable def referenceRT2ProjectionPair (q : VecPolyR) (p : R2PolyR) :
    (Fin 15 → ℝ) × (Fin 6 → ℝ) :=
  referenceRT2ApproxPair q (rt2PressureProjCoeff p)

/-! ## Reference `RT_2` residual components and error equation -/

/-- Explicit components of the reference-cell `RT_2` residual for an arbitrary
chosen pressure vector: load, interpolant mass action, and constraint action. -/
theorem referenceRT2_residual_components
    {a b c : ℝ} (fFlux : Fin 15 → ℝ) (f : R2PolyR)
    (q : VecPolyR) (u : Fin 6 → ℝ) :
    kktResidualFluxGen (rt2MassMatrix a b c) constraintMatrixRT2R
        (referenceSourceRHSRT2 fFlux f) (referenceRT2ApproxPair q u) =
      fFlux - (rt2MassMatrix a b c).mulVec (rt2FluxInterpCoeff q)
        + constraintMatrixRT2R.mulVec u ∧
    kktResidualPressureGen constraintMatrixRT2R
        (referenceSourceRHSRT2 fFlux f) (referenceRT2ApproxPair q u) =
      loadVectorP2 f + constraintMatrixRT2Rᵀ.mulVec (rt2FluxInterpCoeff q) := by
  constructor
  · funext i
    simp [kktResidualFluxGen, referenceRT2ApproxPair, referenceSourceRHSRT2,
      Pi.sub_apply]
    ring
  · funext j
    simp [kktResidualPressureGen, referenceRT2ApproxPair, referenceSourceRHSRT2]

/-- Concrete reference-cell `RT_2` mixed error equation for any approximate
pair with arbitrary chosen pressure vector. -/
theorem referenceRT2_approx_error_equation
    {a b c : ℝ} (fFlux : Fin 15 → ℝ) (f : R2PolyR)
    (q : VecPolyR) (u : Fin 6 → ℝ)
    {zH : (Fin 15 → ℝ) × (Fin 6 → ℝ)}
    (hzH : kktMap (rt2MassMatrix a b c) constraintMatrixRT2R zH =
      referenceSourceRHSRT2 fFlux f) :
    kktMapGen (rt2MassMatrix a b c) constraintMatrixRT2R
        (kktErrorGen zH (referenceRT2ApproxPair q u)) =
      kktResidualGen (rt2MassMatrix a b c) constraintMatrixRT2R
        (referenceSourceRHSRT2 fFlux f) (referenceRT2ApproxPair q u) :=
  kkt_error_equation_gen (zI := referenceRT2ApproxPair q u) hzH

/-- Explicit flux and pressure components of the concrete reference-cell `RT_2`
error equation for an arbitrary chosen pressure vector. -/
theorem referenceRT2_approx_error_equation_components
    {a b c : ℝ} (fFlux : Fin 15 → ℝ) (f : R2PolyR)
    (q : VecPolyR) (u : Fin 6 → ℝ)
    {zH : (Fin 15 → ℝ) × (Fin 6 → ℝ)}
    (hzH : kktMap (rt2MassMatrix a b c) constraintMatrixRT2R zH =
      referenceSourceRHSRT2 fFlux f) :
    (rt2MassMatrix a b c).mulVec
          (kktErrorFluxGen zH (referenceRT2ApproxPair q u)) -
        constraintMatrixRT2R.mulVec
          (kktErrorPressureGen zH (referenceRT2ApproxPair q u)) =
      fFlux - (rt2MassMatrix a b c).mulVec (rt2FluxInterpCoeff q)
        + constraintMatrixRT2R.mulVec u ∧
    -(constraintMatrixRT2Rᵀ.mulVec
          (kktErrorFluxGen zH (referenceRT2ApproxPair q u))) =
      loadVectorP2 f + constraintMatrixRT2Rᵀ.mulVec (rt2FluxInterpCoeff q) := by
  constructor
  · rw [kkt_error_equation_gen_flux (zI := referenceRT2ApproxPair q u) hzH]
    exact (referenceRT2_residual_components (a := a) (b := b) (c := c)
      fFlux f q u).1
  · rw [kkt_error_equation_gen_pressure (zI := referenceRT2ApproxPair q u) hzH]
    exact (referenceRT2_residual_components (a := a) (b := b) (c := c)
      fFlux f q u).2

/-- Concrete reference-cell `RT_2` error equation for the interpolant /
projection pair. -/
theorem referenceRT2_interpolation_error_equation
    {a b c : ℝ} (fFlux : Fin 15 → ℝ) (f : R2PolyR)
    (q : VecPolyR) (p : R2PolyR)
    {zH : (Fin 15 → ℝ) × (Fin 6 → ℝ)}
    (hzH : kktMap (rt2MassMatrix a b c) constraintMatrixRT2R zH =
      referenceSourceRHSRT2 fFlux f) :
    kktMapGen (rt2MassMatrix a b c) constraintMatrixRT2R
        (kktErrorGen zH (referenceRT2ProjectionPair q p)) =
      kktResidualGen (rt2MassMatrix a b c) constraintMatrixRT2R
        (referenceSourceRHSRT2 fFlux f) (referenceRT2ProjectionPair q p) :=
  kkt_error_equation_gen (zI := referenceRT2ProjectionPair q p) hzH

/-- Explicit flux and pressure components of the reference-cell `RT_2` error
equation for the interpolant / projection pair. -/
theorem referenceRT2_interpolation_error_equation_components
    {a b c : ℝ} (fFlux : Fin 15 → ℝ) (f : R2PolyR)
    (q : VecPolyR) (p : R2PolyR)
    {zH : (Fin 15 → ℝ) × (Fin 6 → ℝ)}
    (hzH : kktMap (rt2MassMatrix a b c) constraintMatrixRT2R zH =
      referenceSourceRHSRT2 fFlux f) :
    (rt2MassMatrix a b c).mulVec
          (kktErrorFluxGen zH (referenceRT2ProjectionPair q p)) -
        constraintMatrixRT2R.mulVec
          (kktErrorPressureGen zH (referenceRT2ProjectionPair q p)) =
      fFlux - (rt2MassMatrix a b c).mulVec (rt2FluxInterpCoeff q)
        + constraintMatrixRT2R.mulVec (rt2PressureProjCoeff p) ∧
    -(constraintMatrixRT2Rᵀ.mulVec
          (kktErrorFluxGen zH (referenceRT2ProjectionPair q p))) =
      loadVectorP2 f + constraintMatrixRT2Rᵀ.mulVec (rt2FluxInterpCoeff q) := by
  simpa [referenceRT2ProjectionPair] using
    referenceRT2_approx_error_equation_components (a := a) (b := b) (c := c)
      fFlux f q (rt2PressureProjCoeff p) hzH

/-- Existence of the reference-cell `RT_2` discrete solution and the concrete
error equation for the interpolant / projection pair. -/
theorem referenceRT2_interpolation_error_equation_exists
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (fFlux : Fin 15 → ℝ) (f : R2PolyR) (q : VecPolyR) (p : R2PolyR) :
    ∃ zH : (Fin 15 → ℝ) × (Fin 6 → ℝ),
      kktMap (rt2MassMatrix a b c) constraintMatrixRT2R zH =
          referenceSourceRHSRT2 fFlux f ∧
        kktMapGen (rt2MassMatrix a b c) constraintMatrixRT2R
            (kktErrorGen zH (referenceRT2ProjectionPair q p)) =
          kktResidualGen (rt2MassMatrix a b c) constraintMatrixRT2R
            (referenceSourceRHSRT2 fFlux f) (referenceRT2ProjectionPair q p) := by
  obtain ⟨zH, hzH, _⟩ :=
    referenceRT2_load_kkt_exists_unique ha hdet fFlux f
  exact ⟨zH, hzH,
    referenceRT2_interpolation_error_equation fFlux f q p hzH⟩

/-- Under symmetric positive definite mass and injective constraints, the
reference-cell `RT_2` interpolation error vanishes iff its residual vanishes. -/
theorem referenceRT2_interpolation_error_eq_zero_iff_residual_eq_zero
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (fFlux : Fin 15 → ℝ) (f : R2PolyR) (q : VecPolyR) (p : R2PolyR)
    {zH : (Fin 15 → ℝ) × (Fin 6 → ℝ)}
    (hzH : kktMap (rt2MassMatrix a b c) constraintMatrixRT2R zH =
      referenceSourceRHSRT2 fFlux f) :
    kktErrorGen zH (referenceRT2ProjectionPair q p) = 0 ↔
      kktResidualGen (rt2MassMatrix a b c) constraintMatrixRT2R
        (referenceSourceRHSRT2 fFlux f) (referenceRT2ProjectionPair q p) = 0 :=
  kkt_error_eq_zero_iff_residual_eq_zero
    (QuadPosDefGen.of_fin (rt2MassMatrix_quadPosDef ha hdet))
    constraintMatrixRT2R_mulVec_injective hzH

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt1FluxInterpCoeff_basisLin
#print axioms HOFVM.PFRTTri.rt1FluxInterpCoeff_moment
#print axioms HOFVM.PFRTTri.rt1PressureProjCoeff_normal
#print axioms HOFVM.PFRTTri.referenceRT1_residual_components
#print axioms HOFVM.PFRTTri.constraintMatrixRT1_transpose_mulVec_eq_divergence
#print axioms HOFVM.PFRTTri.referenceRT1_approx_error_equation
#print axioms HOFVM.PFRTTri.referenceRT1_approx_error_equation_components
#print axioms HOFVM.PFRTTri.referenceRT1_interpolation_error_equation
#print axioms HOFVM.PFRTTri.referenceRT1_interpolation_error_equation_components
#print axioms HOFVM.PFRTTri.referenceRT1_interpolation_error_equation_exists
#print axioms HOFVM.PFRTTri.referenceRT1_interpolation_error_eq_zero_iff_residual_eq_zero
#print axioms HOFVM.PFRTTri.rt2FluxInterpCoeff_basisLin
#print axioms HOFVM.PFRTTri.rt2FluxInterpCoeff_moment
#print axioms HOFVM.PFRTTri.rt2PressureProjCoeff_normal
#print axioms HOFVM.PFRTTri.referenceRT2_residual_components
#print axioms HOFVM.PFRTTri.referenceRT2_approx_error_equation
#print axioms HOFVM.PFRTTri.referenceRT2_approx_error_equation_components
#print axioms HOFVM.PFRTTri.referenceRT2_interpolation_error_equation
#print axioms HOFVM.PFRTTri.referenceRT2_interpolation_error_equation_components
#print axioms HOFVM.PFRTTri.referenceRT2_interpolation_error_equation_exists
#print axioms HOFVM.PFRTTri.referenceRT2_interpolation_error_eq_zero_iff_residual_eq_zero
