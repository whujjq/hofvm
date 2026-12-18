/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGlobalLoadAssembly

/-!
# Discrete mixed error equation for the global coupled KKT system

This file formalizes the *exact algebraic* discrete error equation for the
mixed saddle-point KKT system of `ReferenceGlobalCoupledAssembly.lean`.

For arbitrary finite index types `ι` (flux degrees of freedom) and `ν`
(constraint / pressure multipliers), an approximate pair
`zI : (ι → ℝ) × (ν → ℝ)` and a prescribed right-hand side `rhs` have mixed
residual

`kktResidualGen W B rhs zI = rhs - kktMapGen W B zI`,

with flux component
`rhs.1 - (W *ᵥ zI.1 - B *ᵥ zI.2)` and pressure component
`rhs.2 + Bᵀ *ᵥ zI.1`.  If `zH` is a solution, `kktMapGen W B zH = rhs`, and
the error is `e = zH - zI`, then linearity of `kktMapGen` (via
`kktLinearGen`) gives the exact algebraic error equation

`kktMapGen W B e = kktResidualGen W B rhs zI`.

Componentwise this is the flux equation
`W *ᵥ e.1 - B *ᵥ e.2 = rhs.1 - (W *ᵥ zI.1 - B *ᵥ zI.2)`
and the pressure equation
`-(Bᵀ *ᵥ e.1) = rhs.2 + Bᵀ *ᵥ zI.1`.

Under the existing SPD / injective-constraint hypotheses
(`QuadPosDefGen W` and `Function.Injective B.mulVec`), the residual vanishes
if and only if the error vanishes, and the error is the unique solution of the
KKT system with right-hand side equal to the residual.

The file also instantiates the equation for:

* the globally coupled block-diagonal mass `blockDiagMatrix W` and stacked
  constraint `stackedConstraint B C` (arbitrary right-hand side);
* the global block-diagonal `RT_1` and `RT_2` systems of
  `ReferenceGlobalLoadAssembly.lean`, with right-hand sides
  `globalSourceRHSRT1` / `globalSourceRHSRT2` (arbitrary prescribed flux load
  plus assembled pressure load), producing explicit flux and pressure error
  equations.

Scope and caveats.  Everything here is algebraic.  The residual of an
approximate pair is generally nonzero; the equation `kktMapGen W B e = r`
merely transports the residual into the error.  Passing to a convergence or
error estimate additionally requires analytic consistency and approximation
estimates (bounds on the residual in an appropriate dual norm, including the
pressure projection/interpolation error and the cellwise source approximation)
together with a mesh-independent stability bound for the inverse KKT map.
None of those analytic estimates is asserted here, and this file does not
state the `P_3` convergence theorem.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Generic finite-index error and residual -/

/-- Flux component of the KKT error between a solution pair `zH` and an
approximate pair `zI`. -/
noncomputable def kktErrorFluxGen {ι ν : Type*} [Fintype ι] [Fintype ν]
    (zH zI : (ι → ℝ) × (ν → ℝ)) : ι → ℝ :=
  zH.1 - zI.1

/-- Pressure / multiplier component of the KKT error. -/
noncomputable def kktErrorPressureGen {ι ν : Type*} [Fintype ι] [Fintype ν]
    (zH zI : (ι → ℝ) × (ν → ℝ)) : ν → ℝ :=
  zH.2 - zI.2

/-- Two-field KKT error `e = zH - zI` decomposed into flux and pressure
components. -/
noncomputable def kktErrorGen {ι ν : Type*} [Fintype ι] [Fintype ν]
    (zH zI : (ι → ℝ) × (ν → ℝ)) : (ι → ℝ) × (ν → ℝ) :=
  (kktErrorFluxGen zH zI, kktErrorPressureGen zH zI)

/-- Flux component of the mixed KKT residual `r = rhs - kktMapGen W B zI`. -/
noncomputable def kktResidualFluxGen {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ)
    (rhs : (ι → ℝ) × (ν → ℝ)) (zI : (ι → ℝ) × (ν → ℝ)) : ι → ℝ :=
  rhs.1 - (W.mulVec zI.1 - B.mulVec zI.2)

/-- Pressure / multiplier component of the mixed KKT residual. -/
noncomputable def kktResidualPressureGen {ι ν : Type*} [Fintype ι] [Fintype ν]
    (B : Matrix ι ν ℝ)
    (rhs : (ι → ℝ) × (ν → ℝ)) (zI : (ι → ℝ) × (ν → ℝ)) : ν → ℝ :=
  rhs.2 + Bᵀ.mulVec zI.1

/-- Mixed KKT residual of an approximate pair relative to a right-hand side. -/
noncomputable def kktResidualGen {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ)
    (rhs : (ι → ℝ) × (ν → ℝ)) (zI : (ι → ℝ) × (ν → ℝ)) :
    (ι → ℝ) × (ν → ℝ) :=
  rhs - kktMapGen W B zI

lemma kktErrorGen_eq_components {ι ν : Type*} [Fintype ι] [Fintype ν]
    (zH zI : (ι → ℝ) × (ν → ℝ)) :
    kktErrorGen zH zI =
      (kktErrorFluxGen zH zI, kktErrorPressureGen zH zI) := rfl

lemma kktResidualGen_eq_components {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ)
    (rhs : (ι → ℝ) × (ν → ℝ)) (zI : (ι → ℝ) × (ν → ℝ)) :
    kktResidualGen W B rhs zI =
      (kktResidualFluxGen W B rhs zI, kktResidualPressureGen B rhs zI) := by
  apply Prod.ext
  · funext i
    simp [kktResidualGen, kktResidualFluxGen, kktMapGen]
  · funext j
    simp [kktResidualGen, kktResidualPressureGen, kktMapGen, sub_eq_add_neg]

/-- An approximate pair is exact exactly when its mixed residual vanishes. -/
theorem kktResidualGen_eq_zero_iff {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ)
    (rhs : (ι → ℝ) × (ν → ℝ)) (zI : (ι → ℝ) × (ν → ℝ)) :
    kktResidualGen W B rhs zI = 0 ↔ kktMapGen W B zI = rhs := by
  unfold kktResidualGen
  rw [sub_eq_zero, eq_comm]

/-! ## Exact algebraic error equation -/

/-- Exact algebraic mixed error equation: if `zH` solves the KKT system and
`zI` is approximate, then the error `e = zH - zI` solves the same linear KKT
operator with right-hand side equal to the residual of `zI`. -/
theorem kkt_error_equation_gen {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    {rhs : (ι → ℝ) × (ν → ℝ)}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B zH = rhs) :
    kktMapGen W B (kktErrorGen zH zI) = kktResidualGen W B rhs zI := by
  have hlin : kktMapGen W B (zH - zI) =
      kktMapGen W B zH - kktMapGen W B zI := by
    have h := map_sub (kktLinearGen W B) zH zI
    change kktMapGen W B (zH - zI) =
      kktMapGen W B zH - kktMapGen W B zI at h
    exact h
  have herr : kktErrorGen zH zI = zH - zI := rfl
  change kktMapGen W B (kktErrorGen zH zI) = rhs - kktMapGen W B zI
  rw [herr, hlin, hzH]

/-- Flux component of the exact error equation. -/
theorem kkt_error_equation_gen_flux {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    {rhs : (ι → ℝ) × (ν → ℝ)}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B zH = rhs) :
    W.mulVec (kktErrorFluxGen zH zI) -
        B.mulVec (kktErrorPressureGen zH zI) =
      kktResidualFluxGen W B rhs zI := by
  have h := congrArg Prod.fst (kkt_error_equation_gen (zI := zI) hzH)
  simpa [kktMapGen, kktErrorGen, kktErrorFluxGen, kktErrorPressureGen,
    kktResidualGen, kktResidualFluxGen] using h

/-- Pressure / multiplier component of the exact error equation. -/
theorem kkt_error_equation_gen_pressure {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    {rhs : (ι → ℝ) × (ν → ℝ)}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B zH = rhs) :
    -(Bᵀ.mulVec (kktErrorFluxGen zH zI)) =
      kktResidualPressureGen B rhs zI := by
  have h := congrArg Prod.snd (kkt_error_equation_gen (zI := zI) hzH)
  simpa [kktMapGen, kktErrorGen, kktErrorFluxGen,
    kktResidualGen, kktResidualPressureGen] using h

/-- Pointwise flux component of the exact error equation. -/
theorem kkt_error_equation_gen_flux_apply {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    {rhs : (ι → ℝ) × (ν → ℝ)}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B zH = rhs) (i : ι) :
    (W.mulVec (kktErrorFluxGen zH zI) -
        B.mulVec (kktErrorPressureGen zH zI)) i =
      kktResidualFluxGen W B rhs zI i :=
  congrFun (kkt_error_equation_gen_flux (zI := zI) hzH) i

/-- Pointwise pressure component of the exact error equation. -/
theorem kkt_error_equation_gen_pressure_apply {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    {rhs : (ι → ℝ) × (ν → ℝ)}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B zH = rhs) (j : ν) :
    (-(Bᵀ.mulVec (kktErrorFluxGen zH zI))) j =
      kktResidualPressureGen B rhs zI j :=
  congrFun (kkt_error_equation_gen_pressure (zI := zI) hzH) j

/-- Under SPD mass and injective constraints, the discrete error vanishes
if and only if the residual vanishes.  This is an exact algebraic statement,
not a norm estimate. -/
theorem kkt_error_eq_zero_iff_residual_eq_zero
    {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec))
    {rhs : (ι → ℝ) × (ν → ℝ)}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B zH = rhs) :
    kktErrorGen zH zI = 0 ↔ kktResidualGen W B rhs zI = 0 := by
  rw [← kkt_error_equation_gen hzH]
  exact (kktMapGen_eq_zero_iff hW hB (kktErrorGen zH zI)).symm

/-- The error is the unique solution of the KKT system whose right-hand side
is the residual. -/
theorem kkt_error_unique
    {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec))
    {rhs : (ι → ℝ) × (ν → ℝ)}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B zH = rhs)
    {e : (ι → ℝ) × (ν → ℝ)}
    (he : kktMapGen W B e = kktResidualGen W B rhs zI) :
    e = kktErrorGen zH zI := by
  apply kktMapGen_injective hW hB
  rw [he, kkt_error_equation_gen hzH]

/-! ## Global coupled block-diagonal mass and stacked constraint -/

/-- Global coupled error equation for block-diagonal mass `blockDiagMatrix W`
and stacked constraint `stackedConstraint B C`, for an arbitrary right-hand
side. -/
theorem global_coupled_kkt_error_equation
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    {rhs : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)}
    {zH zI : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)}
    (hzH : kktMapGen (blockDiagMatrix W) (stackedConstraint B C) zH = rhs) :
    kktMapGen (blockDiagMatrix W) (stackedConstraint B C)
        (kktErrorGen zH zI) =
      kktResidualGen (blockDiagMatrix W) (stackedConstraint B C) rhs zI :=
  kkt_error_equation_gen hzH

/-- Explicit flux and pressure components of the global coupled error
equation. -/
theorem global_coupled_kkt_error_equation_components
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    {rhs : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)}
    {zH zI : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)}
    (hzH : kktMapGen (blockDiagMatrix W) (stackedConstraint B C) zH = rhs) :
    (blockDiagMatrix W).mulVec (kktErrorFluxGen zH zI) -
        (stackedConstraint B C).mulVec (kktErrorPressureGen zH zI) =
      kktResidualFluxGen (blockDiagMatrix W) (stackedConstraint B C) rhs zI ∧
    -((stackedConstraint B C)ᵀ.mulVec (kktErrorFluxGen zH zI)) =
      kktResidualPressureGen (stackedConstraint B C) rhs zI :=
  ⟨kkt_error_equation_gen_flux (zI := zI) hzH, kkt_error_equation_gen_pressure (zI := zI) hzH⟩

/-! ## Global block-diagonal RT1 / RT2 source right-hand sides

The global right-hand sides `globalSourceRHSRT1` / `globalSourceRHSRT2` pair
an arbitrary prescribed flux block with the assembled pressure load
(`globalLoadVectorP1` / `globalLoadVectorP2`).  The next two theorems record
the exact error equation for these concrete global systems; the flux residual
below is the difference between the prescribed flux block and the discrete
flux balance, and the pressure residual carries the assembled load. -/

/-- Exact global `RT_1` error equation with the assembled source right-hand
side. -/
theorem global_block_diag_rt1_source_error_equation
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {a b c : ℝ}
    (fFlux : Cell × Fin 8 → ℝ) (f : Cell → R2PolyR)
    {zH zI : (Cell × Fin 8 → ℝ) × (Cell × Fin 3 → ℝ)}
    (hzH : kktMapGen
        (blockDiagMatrix (fun _ : Cell => rt1MassMatrix a b c))
        (blockDiagRect (fun _ : Cell => constraintMatrixRT1)) zH =
      globalSourceRHSRT1 fFlux f) :
    kktMapGen
        (blockDiagMatrix (fun _ : Cell => rt1MassMatrix a b c))
        (blockDiagRect (fun _ : Cell => constraintMatrixRT1))
        (kktErrorGen zH zI) =
      kktResidualGen
        (blockDiagMatrix (fun _ : Cell => rt1MassMatrix a b c))
        (blockDiagRect (fun _ : Cell => constraintMatrixRT1))
        (globalSourceRHSRT1 fFlux f) zI :=
  kkt_error_equation_gen hzH

/-- Explicit flux and pressure components of the global `RT_1` error equation
with the assembled source right-hand side. -/
theorem global_block_diag_rt1_source_error_equation_components
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {a b c : ℝ}
    (fFlux : Cell × Fin 8 → ℝ) (f : Cell → R2PolyR)
    {zH zI : (Cell × Fin 8 → ℝ) × (Cell × Fin 3 → ℝ)}
    (hzH : kktMapGen
        (blockDiagMatrix (fun _ : Cell => rt1MassMatrix a b c))
        (blockDiagRect (fun _ : Cell => constraintMatrixRT1)) zH =
      globalSourceRHSRT1 fFlux f) :
    (blockDiagMatrix (fun _ : Cell => rt1MassMatrix a b c)).mulVec
          (kktErrorFluxGen zH zI) -
        (blockDiagRect (fun _ : Cell => constraintMatrixRT1)).mulVec
          (kktErrorPressureGen zH zI) =
      fFlux -
        ((blockDiagMatrix (fun _ : Cell => rt1MassMatrix a b c)).mulVec zI.1 -
          (blockDiagRect (fun _ : Cell => constraintMatrixRT1)).mulVec zI.2) ∧
    -((blockDiagRect (fun _ : Cell => constraintMatrixRT1))ᵀ.mulVec
          (kktErrorFluxGen zH zI)) =
      globalLoadVectorP1 f +
        (blockDiagRect (fun _ : Cell => constraintMatrixRT1))ᵀ.mulVec zI.1 := by
  have hflux := kkt_error_equation_gen_flux (zI := zI) hzH
  have hpress := kkt_error_equation_gen_pressure (zI := zI) hzH
  constructor
  · simpa [kktResidualFluxGen, globalSourceRHSRT1] using hflux
  · simpa [kktResidualPressureGen, globalSourceRHSRT1] using hpress

/-- Existence of the global `RT_1` solution and the exact error equation for
every approximate pair. -/
theorem global_block_diag_rt1_source_error_equation_exists
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (fFlux : Cell × Fin 8 → ℝ) (f : Cell → R2PolyR) :
    ∃ zH : (Cell × Fin 8 → ℝ) × (Cell × Fin 3 → ℝ),
      kktMapGen
          (blockDiagMatrix (fun _ : Cell => rt1MassMatrix a b c))
          (blockDiagRect (fun _ : Cell => constraintMatrixRT1)) zH =
        globalSourceRHSRT1 fFlux f ∧
      ∀ zI : (Cell × Fin 8 → ℝ) × (Cell × Fin 3 → ℝ),
        kktMapGen
            (blockDiagMatrix (fun _ : Cell => rt1MassMatrix a b c))
            (blockDiagRect (fun _ : Cell => constraintMatrixRT1))
            (kktErrorGen zH zI) =
          kktResidualGen
            (blockDiagMatrix (fun _ : Cell => rt1MassMatrix a b c))
            (blockDiagRect (fun _ : Cell => constraintMatrixRT1))
            (globalSourceRHSRT1 fFlux f) zI := by
  obtain ⟨zH, hzH, _⟩ :=
    global_block_diag_rt1_source_kkt_exists_unique ha hdet fFlux f
  exact ⟨zH, hzH, fun zI => kkt_error_equation_gen hzH⟩

/-- Exact global `RT_2` error equation with the assembled source right-hand
side. -/
theorem global_block_diag_rt2_source_error_equation
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {a b c : ℝ}
    (fFlux : Cell × Fin 15 → ℝ) (f : Cell → R2PolyR)
    {zH zI : (Cell × Fin 15 → ℝ) × (Cell × Fin 6 → ℝ)}
    (hzH : kktMapGen
        (blockDiagMatrix (fun _ : Cell => rt2MassMatrix a b c))
        (blockDiagRect (fun _ : Cell => constraintMatrixRT2R)) zH =
      globalSourceRHSRT2 fFlux f) :
    kktMapGen
        (blockDiagMatrix (fun _ : Cell => rt2MassMatrix a b c))
        (blockDiagRect (fun _ : Cell => constraintMatrixRT2R))
        (kktErrorGen zH zI) =
      kktResidualGen
        (blockDiagMatrix (fun _ : Cell => rt2MassMatrix a b c))
        (blockDiagRect (fun _ : Cell => constraintMatrixRT2R))
        (globalSourceRHSRT2 fFlux f) zI :=
  kkt_error_equation_gen hzH

/-- Explicit flux and pressure components of the global `RT_2` error equation
with the assembled source right-hand side. -/
theorem global_block_diag_rt2_source_error_equation_components
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {a b c : ℝ}
    (fFlux : Cell × Fin 15 → ℝ) (f : Cell → R2PolyR)
    {zH zI : (Cell × Fin 15 → ℝ) × (Cell × Fin 6 → ℝ)}
    (hzH : kktMapGen
        (blockDiagMatrix (fun _ : Cell => rt2MassMatrix a b c))
        (blockDiagRect (fun _ : Cell => constraintMatrixRT2R)) zH =
      globalSourceRHSRT2 fFlux f) :
    (blockDiagMatrix (fun _ : Cell => rt2MassMatrix a b c)).mulVec
          (kktErrorFluxGen zH zI) -
        (blockDiagRect (fun _ : Cell => constraintMatrixRT2R)).mulVec
          (kktErrorPressureGen zH zI) =
      fFlux -
        ((blockDiagMatrix (fun _ : Cell => rt2MassMatrix a b c)).mulVec zI.1 -
          (blockDiagRect (fun _ : Cell => constraintMatrixRT2R)).mulVec zI.2) ∧
    -((blockDiagRect (fun _ : Cell => constraintMatrixRT2R))ᵀ.mulVec
          (kktErrorFluxGen zH zI)) =
      globalLoadVectorP2 f +
        (blockDiagRect (fun _ : Cell => constraintMatrixRT2R))ᵀ.mulVec zI.1 := by
  have hflux := kkt_error_equation_gen_flux (zI := zI) hzH
  have hpress := kkt_error_equation_gen_pressure (zI := zI) hzH
  constructor
  · simpa [kktResidualFluxGen, globalSourceRHSRT2] using hflux
  · simpa [kktResidualPressureGen, globalSourceRHSRT2] using hpress

/-- Existence of the global `RT_2` solution and the exact error equation for
every approximate pair. -/
theorem global_block_diag_rt2_source_error_equation_exists
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (fFlux : Cell × Fin 15 → ℝ) (f : Cell → R2PolyR) :
    ∃ zH : (Cell × Fin 15 → ℝ) × (Cell × Fin 6 → ℝ),
      kktMapGen
          (blockDiagMatrix (fun _ : Cell => rt2MassMatrix a b c))
          (blockDiagRect (fun _ : Cell => constraintMatrixRT2R)) zH =
        globalSourceRHSRT2 fFlux f ∧
      ∀ zI : (Cell × Fin 15 → ℝ) × (Cell × Fin 6 → ℝ),
        kktMapGen
            (blockDiagMatrix (fun _ : Cell => rt2MassMatrix a b c))
            (blockDiagRect (fun _ : Cell => constraintMatrixRT2R))
            (kktErrorGen zH zI) =
          kktResidualGen
            (blockDiagMatrix (fun _ : Cell => rt2MassMatrix a b c))
            (blockDiagRect (fun _ : Cell => constraintMatrixRT2R))
            (globalSourceRHSRT2 fFlux f) zI := by
  obtain ⟨zH, hzH, _⟩ :=
    global_block_diag_rt2_source_kkt_exists_unique ha hdet fFlux f
  exact ⟨zH, hzH, fun zI => kkt_error_equation_gen hzH⟩

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.kktResidualGen_eq_components
#print axioms HOFVM.PFRTTri.kktResidualGen_eq_zero_iff
#print axioms HOFVM.PFRTTri.kkt_error_equation_gen
#print axioms HOFVM.PFRTTri.kkt_error_equation_gen_flux
#print axioms HOFVM.PFRTTri.kkt_error_equation_gen_pressure
#print axioms HOFVM.PFRTTri.kkt_error_equation_gen_flux_apply
#print axioms HOFVM.PFRTTri.kkt_error_equation_gen_pressure_apply
#print axioms HOFVM.PFRTTri.kkt_error_eq_zero_iff_residual_eq_zero
#print axioms HOFVM.PFRTTri.kkt_error_unique
#print axioms HOFVM.PFRTTri.global_coupled_kkt_error_equation
#print axioms HOFVM.PFRTTri.global_coupled_kkt_error_equation_components
#print axioms HOFVM.PFRTTri.global_block_diag_rt1_source_error_equation
#print axioms HOFVM.PFRTTri.global_block_diag_rt1_source_error_equation_components
#print axioms HOFVM.PFRTTri.global_block_diag_rt1_source_error_equation_exists
#print axioms HOFVM.PFRTTri.global_block_diag_rt2_source_error_equation
#print axioms HOFVM.PFRTTri.global_block_diag_rt2_source_error_equation_components
#print axioms HOFVM.PFRTTri.global_block_diag_rt2_source_error_equation_exists
