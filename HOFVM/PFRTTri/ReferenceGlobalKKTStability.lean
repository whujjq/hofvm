/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDiscreteErrorEquation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Residual-to-error stability for the finite global coupled KKT system

This file derives a finite-dimensional residual-to-error stability inequality
for the *fixed* globally coupled saddle-point KKT system of
`ReferenceGlobalCoupledAssembly.lean`.

For finite index types `ι`, `ν` and matrices `W : Matrix ι ι ℝ`,
`B : Matrix ι ν ℝ` with `QuadPosDefGen W` and injective `B.mulVec`, the map

`kktMapGen W B z = (W *ᵥ z.1 - B *ᵥ z.2, -(Bᵀ *ᵥ z.1))`

is a bijective linear endomorphism of `(ι → ℝ) × (ν → ℝ)`.  We package it as a
linear equivalence `kktLinearEquivGen`, define the explicit stability constant

`kktStabilityConstantGen W B hW hB
   = ‖inverse of kktLinearEquivGen (as a continuous linear map)‖ + 1`,

and prove

`‖z‖ ≤ kktStabilityConstantGen W B hW hB * ‖kktMapGen W B z‖`

for every `z`, together with the residual-to-error form

`‖kktErrorGen zH zI‖ ≤ C * ‖kktResidualGen W B rhs zI‖`

whenever `kktMapGen W B zH = rhs`.  The last estimate is the concrete
finite-dimensional stability input needed to turn the exact discrete error
equation of `ReferenceDiscreteErrorEquation.lean` into an error estimate.

The norm is the standard finite-dimensional norm: `ι → ℝ` carries Mathlib's
supremum norm and the product `(ι → ℝ) × (ν → ℝ)` carries the max norm.  All
norms on a finite-dimensional real vector space are equivalent, so the form of
the inequality does not depend on this choice.

The file also specializes the inequality to the globally coupled block-diagonal
system `(blockDiagMatrix W, stackedConstraint B C)` and to the concrete
two-cell `RT_1` continuity instance of `ReferenceGlobalCoupledAssembly.lean`.

## Scope and caveats

`kktStabilityConstantGen` is a constant for **one fixed finite global system**.
It depends on the finite index types and on the matrices `W`, `B` (and their
certificates).  It is **not** shown to be uniform over a family of meshes, it
is **not** `h`-independent, and this file does **not** prove `P_3` convergence.
In particular, the abstract `MixedResidualStability` / `StabilityEstimate`
predicates of `ReferenceMixedConvergenceInterface.lean` are **not** discharged
here: that interface demands a single mesh-uniform constant for all `h`, `k`,
and residual scales, whereas the present result only provides the
finite-dimensional inverse bound for each fixed assembled operator.  Obtaining
a mesh-family-uniform constant requires uniform kernel/inf-sup estimates on the
actual global boundary-class operator, which remains a separate obligation.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## General finite-dimensional inverse bound -/

/-- Explicit inverse stability constant of a bijective linear endomorphism of a
finite-dimensional real normed space: the operator norm of the inverse plus
one, hence positive and finite. -/
noncomputable def linearEquivInverseConstant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E ≃ₗ[ℝ] E) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (L.symm : E →ₗ[ℝ] E)‖ + 1

theorem linearEquivInverseConstant_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E ≃ₗ[ℝ] E) :
    0 < linearEquivInverseConstant L := by
  unfold linearEquivInverseConstant
  have h : 0 ≤ ‖LinearMap.toContinuousLinearMap (L.symm : E →ₗ[ℝ] E)‖ := norm_nonneg _
  linarith

/-- For a bijective linear endomorphism of a finite-dimensional real normed
space, the inverse is bounded and gives `‖z‖ ≤ C * ‖L z‖` with the explicit
constant `linearEquivInverseConstant L`. -/
theorem linearEquiv_norm_le_inverseConstant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E ≃ₗ[ℝ] E) (z : E) :
    ‖z‖ ≤ linearEquivInverseConstant L * ‖L z‖ := by
  let Linv : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (L.symm : E →ₗ[ℝ] E)
  have hb : ‖Linv (L z)‖ ≤ ‖Linv‖ * ‖L z‖ := Linv.le_opNorm (L z)
  have hz : Linv (L z) = z := by
    change (L.symm : E →ₗ[ℝ] E) (L z) = z
    exact L.symm_apply_apply z
  rw [hz] at hb
  have hle : ‖Linv‖ ≤ linearEquivInverseConstant L := by
    unfold linearEquivInverseConstant
    have h : 0 ≤ ‖LinearMap.toContinuousLinearMap (L.symm : E →ₗ[ℝ] E)‖ := norm_nonneg _
    linarith
  exact hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg (L z)))

/-! ## The finite-dimensional KKT linear equivalence -/

/-- The generalized finite-dimensional KKT map packaged as a linear
equivalence, using SPD mass and injective constraints. -/
noncomputable def kktLinearEquivGen {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ)
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec)) :
    ((ι → ℝ) × (ν → ℝ)) ≃ₗ[ℝ] ((ι → ℝ) × (ν → ℝ)) :=
  LinearEquiv.ofBijective (kktLinearGen W B) (kktMapGen_bijective hW hB)

theorem kktLinearEquivGen_apply {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec))
    (z : (ι → ℝ) × (ν → ℝ)) :
    kktLinearEquivGen W B hW hB z = kktMapGen W B z :=
  rfl

/-- The inverse equivalence recovers a state from its KKT image. -/
theorem kktLinearEquivGen_symm_apply {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec))
    (z : (ι → ℝ) × (ν → ℝ)) :
    (kktLinearEquivGen W B hW hB).symm (kktMapGen W B z) = z := by
  change (kktLinearEquivGen W B hW hB).symm (kktLinearEquivGen W B hW hB z) = z
  exact (kktLinearEquivGen W B hW hB).symm_apply_apply z

/-- Injectivity of the wrapped KKT equivalence (restating the existing
finite-dimensional injectivity at the equivalence level). -/
theorem kktLinearEquivGen_injective {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec)) :
    Function.Injective (kktLinearEquivGen W B hW hB) :=
  (kktLinearEquivGen W B hW hB).injective

/-- Explicit positive finite stability constant for the fixed finite KKT map:
the operator norm of its inverse plus one. -/
noncomputable def kktStabilityConstantGen {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ)
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec)) : ℝ :=
  linearEquivInverseConstant (kktLinearEquivGen W B hW hB)

theorem kktStabilityConstantGen_pos {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec)) :
    0 < kktStabilityConstantGen W B hW hB :=
  linearEquivInverseConstant_pos (kktLinearEquivGen W B hW hB)

/-! ## Residual-to-error stability inequalities -/

/-- **Residual-to-error stability inequality (explicit constant).**

For the fixed finite global KKT system, every state `z` satisfies
`‖z‖ ≤ C * ‖kktMapGen W B z‖`, with the explicit positive constant
`C = kktStabilityConstantGen W B hW hB`.

The constant is attached to the fixed finite index types and matrices; it is not
claimed to be mesh-family-uniform or `h`-independent. -/
theorem kkt_residual_to_error_bound_gen {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec))
    (z : (ι → ℝ) × (ν → ℝ)) :
    ‖z‖ ≤ kktStabilityConstantGen W B hW hB * ‖kktMapGen W B z‖ := by
  have h := linearEquiv_norm_le_inverseConstant (kktLinearEquivGen W B hW hB) z
  simpa [kktStabilityConstantGen, kktLinearEquivGen, kktLinearGen] using h

/-- **Residual-to-error stability inequality (existential constant).**

For each fixed finite system there exists `C > 0` with
`‖z‖ ≤ C * ‖kktMapGen W B z‖` for all `z`. -/
theorem kkt_residual_to_error_bound_exists {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : (ι → ℝ) × (ν → ℝ),
      ‖z‖ ≤ C * ‖kktMapGen W B z‖ :=
  ⟨kktStabilityConstantGen W B hW hB,
    kktStabilityConstantGen_pos hW hB,
    fun z => kkt_residual_to_error_bound_gen hW hB z⟩

/-- **Error-to-residual bound.**  If `zH` solves the KKT system with right-hand
side `rhs` and `zI` is an approximate state, then the error satisfies
`‖zH - zI‖ ≤ C * ‖rhs - kktMapGen W B zI‖`.

This is immediate from the exact algebraic error equation
`kktMapGen W B (zH - zI) = kktResidualGen W B rhs zI` of
`ReferenceDiscreteErrorEquation.lean` and the fixed-mesh stability inequality.
The constant is the same fixed-system constant and is not mesh-uniform. -/
theorem kkt_error_residual_bound_gen {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec))
    {rhs : (ι → ℝ) × (ν → ℝ)}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B zH = rhs) :
    ‖kktErrorGen zH zI‖ ≤
      kktStabilityConstantGen W B hW hB * ‖kktResidualGen W B rhs zI‖ := by
  have h := kkt_residual_to_error_bound_gen (W := W) (B := B) hW hB
    (kktErrorGen zH zI)
  rw [kkt_error_equation_gen hzH] at h
  exact h

/-- Existential form of the error-to-residual bound. -/
theorem kkt_error_residual_bound_exists {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec))
    {rhs : (ι → ℝ) × (ν → ℝ)}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B zH = rhs) :
    ∃ C : ℝ, 0 < C ∧
      ‖kktErrorGen zH zI‖ ≤ C * ‖kktResidualGen W B rhs zI‖ :=
  ⟨kktStabilityConstantGen W B hW hB,
    kktStabilityConstantGen_pos hW hB,
    kkt_error_residual_bound_gen hW hB hzH⟩

/-! ## Global coupled block-diagonal / stacked-constraint system -/

/-- Fixed-mesh residual-to-error stability for the globally coupled system
`(blockDiagMatrix W, stackedConstraint B C)`: SPD local mass blocks and an
injective stacked constraint imply a positive finite inverse constant. -/
theorem global_coupled_kkt_residual_to_error_bound
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (hW : ∀ c, QuadPosDef (W c))
    (hBstack : Function.Injective (stackedConstraint B C).mulVec) :
    ∃ Cst : ℝ, 0 < Cst ∧
      ∀ z : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ),
        ‖z‖ ≤ Cst *
          ‖kktMapGen (blockDiagMatrix W) (stackedConstraint B C) z‖ :=
  kkt_residual_to_error_bound_exists
    (blockDiagMatrix_quadPosDefGen W hW) hBstack

/-- Fixed-mesh error-to-residual stability for the globally coupled system:
if `zH` solves the coupled KKT system with right-hand side `rhs`, then every
approximate state `zI` satisfies
`‖zH - zI‖ ≤ C * ‖kktResidualGen ... zI‖`. -/
theorem global_coupled_kkt_error_residual_bound
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (hW : ∀ c, QuadPosDef (W c))
    (hBstack : Function.Injective (stackedConstraint B C).mulVec)
    {rhs : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)}
    {zH zI : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)}
    (hzH : kktMapGen (blockDiagMatrix W) (stackedConstraint B C) zH = rhs) :
    ∃ Cst : ℝ, 0 < Cst ∧
      ‖kktErrorGen zH zI‖ ≤
        Cst * ‖kktResidualGen (blockDiagMatrix W) (stackedConstraint B C) rhs zI‖ :=
  kkt_error_residual_bound_exists
    (blockDiagMatrix_quadPosDefGen W hW) hBstack hzH

/-! ## Concrete two-cell `RT_1` continuity instance -/

/-- Fixed-mesh residual-to-error stability for the concrete two-cell `RT_1`
coupled system with mass `rt1MassMatrix 1 0 1` and the continuity row of
`ReferenceGlobalCoupledAssembly.lean`. -/
theorem continuityExample_kkt_residual_to_error_bound :
    ∃ Cst : ℝ, 0 < Cst ∧
      ∀ z : (Fin 2 × Fin 8 → ℝ) × (Sum (Fin 2 × Fin 3) (Fin 1) → ℝ),
        ‖z‖ ≤ Cst *
          ‖kktMapGen
            (blockDiagMatrix (fun _ : Fin 2 => rt1MassMatrix 1 0 1))
            continuityExampleBstack z‖ := by
  refine kkt_residual_to_error_bound_exists
    (W := blockDiagMatrix (fun _ : Fin 2 => rt1MassMatrix 1 0 1))
    (B := continuityExampleBstack) ?_ continuityExampleBstack_mulVec_injective
  exact blockDiagMatrix_quadPosDefGen
    (fun _ : Fin 2 => rt1MassMatrix 1 0 1)
    (fun _ => rt1MassMatrix_quadPosDef (a := 1) (b := 0) (c := 1)
      (by norm_num) (by norm_num))

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.linearEquivInverseConstant_pos
#print axioms HOFVM.PFRTTri.linearEquiv_norm_le_inverseConstant
#print axioms HOFVM.PFRTTri.kktLinearEquivGen_apply
#print axioms HOFVM.PFRTTri.kktLinearEquivGen_symm_apply
#print axioms HOFVM.PFRTTri.kktLinearEquivGen_injective
#print axioms HOFVM.PFRTTri.kktStabilityConstantGen_pos
#print axioms HOFVM.PFRTTri.kkt_residual_to_error_bound_gen
#print axioms HOFVM.PFRTTri.kkt_residual_to_error_bound_exists
#print axioms HOFVM.PFRTTri.kkt_error_residual_bound_gen
#print axioms HOFVM.PFRTTri.kkt_error_residual_bound_exists
#print axioms HOFVM.PFRTTri.global_coupled_kkt_residual_to_error_bound
#print axioms HOFVM.PFRTTri.global_coupled_kkt_error_residual_bound
#print axioms HOFVM.PFRTTri.continuityExample_kkt_residual_to_error_bound
