/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGlobalPressureProjection
import HOFVM.PFRTTri.ReferencePureNeumannCompatibility

/-!
# Global mean-zero gauge from the block pressure mass matrix

The local pure-Neumann gauge used in `ReferencePureNeumannGauge.lean` is
`constantPressureVec3/6 = (1, 0, 0)`, i.e. it normalizes the constant-pressure
coefficient `u 0` (equivalently `g ⬝ u = u 0`).  The locked spec and the
numerical adapter instead impose the physical mean-zero pressure condition
`∫_Ω p_h dx = 0`.  In coefficient coordinates this is the functional

`g ⬝ u = ∑_j (∫_T χ_j) u_j = (M_p *ᵥ e₀) ⬝ u`,

where `M_p` is the pressure mass matrix and `e₀ = (1, 0, …)` is the local
constant-pressure coefficient vector.  This file formalizes that functional
for the block reference-cell assembly of `ReferenceGlobalPressureProjection`:

* local coefficient-coordinate gauges `localMeanZeroGaugeP1/P2`, defined from the
  local pressure mass matrices and `constantPressureVec3/6`;
* their cellwise integral identity `localMeanZeroGaugeP1 u =
  triIntegralR (pressurePolyP1 u)` (and the `P₂` analogue), i.e. they equal the
  spec mean-zero gauge `∫_T p_u = 0` on a single cell;
* the global gauge vectors `globalMeanGaugeRowP1/P2` and functionals
  `globalMeanZeroGaugeP1/P2`, defined from the block pressure mass matrices
  `globalPressureMassMatrixP1/P2` and the global constant-pressure vectors
  `globalConstantPressureVecP1/P2`;
* the global mean functional equals the sum of the cell pressure integrals and
  for `Cell = Unit` equals the single-cell spec mean-zero gauge exactly;
* the gauge is nonzero on the constant-pressure mode
  `a • globalConstantPressureVecP1/P2` (`a ≠ 0`, `Nonempty Cell`), with value
  `card Cell * (a / 2)`, and the global gauge vector pairs nontrivially with
  the constant-pressure mode; the local gauge rows pair with the local kernel
  vectors with value `1/2 ≠ 0`;
* the exact relation to the existing gauge `constantPressureVec3/6`: the spec
  gauge row is `(1/2, 1/6, 1/6)` for `P₁` and
  `(1/2, 1/6, 1/6, 1/12, 1/24, 1/12)` for `P₂`, hence on the constant-pressure
  kernel line `a • e₀` it is `(1/2)` times the existing gauge; off that line
  the two gauges differ (`=(1/2) u₀ + (1/6)(u₁ + u₂)` for `P₁`);
* the spec-mean-zero local gauge `g = M_p e₀` is shown to be a valid
  nondegenerate pure-Neumann gauge for the reference `RT_1`/`RT_2` systems:
  `gaugeSquareKKT` is bijective and the compatible right-hand sides have
  unique solutions with zero multiplier.

## Scope and remaining obligations

Everything here is on the **reference-cell block assembly**: all finite cells
are identified with the same reference triangle, so cell pressure integrals are
unnormalized reference integrals and there is no per-cell Jacobian weight.  The
numerical adapter uses `detJ_K * ∫_T χ_j` for cell `K`; the physical
`detJ_K`-weighted global functional is not formalized here.  Also not
formalized: the global pure-Neumann constraint kernel characterization, the
global boundary/Neumann compatibility condition, and the global gauge-augmented
KKT solve (the latter does not follow from the existing assets without the
global constraint-kernel theorem).
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Local `P₁` mean-zero gauge -/

/-- Coefficient-coordinate gauge row for the reference `P₁` mean-zero pressure
gauge: `g = M_p *ᵥ e₀`, whose entries are `∫_T χ_j`. -/
noncomputable def localMeanGaugeRowP1 : Fin 3 → ℝ :=
  pressureMassMatrixP1.mulVec constantPressureVec3

/-- Local mean-zero pressure functional on reference `P₁` coefficients. -/
noncomputable def localMeanZeroGaugeP1 (u : Fin 3 → ℝ) : ℝ :=
  dotProduct localMeanGaugeRowP1 u

/-- Local `P₂` mean-zero gauge row `g = M_p *ᵥ e₀`. -/
noncomputable def localMeanGaugeRowP2 : Fin 6 → ℝ :=
  pressureMassMatrixP2.mulVec constantPressureVec6

/-- Local mean-zero pressure functional on reference `P₂` coefficients. -/
noncomputable def localMeanZeroGaugeP2 (u : Fin 6 → ℝ) : ℝ :=
  dotProduct localMeanGaugeRowP2 u

theorem pressureMassMatrixP1_transpose :
    pressureMassMatrixP1ᵀ = pressureMassMatrixP1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pressureMassMatrixP1]

theorem pressureMassMatrixP2_transpose :
    pressureMassMatrixP2ᵀ = pressureMassMatrixP2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pressureMassMatrixP2]

/-- Explicit local `P₁` mean-zero gauge row `(1/2, 1/6, 1/6)`. -/
theorem localMeanGaugeRowP1_eq :
    localMeanGaugeRowP1 = ![1 / 2, 1 / 6, 1 / 6] := by
  ext i
  fin_cases i <;>
    simp [localMeanGaugeRowP1, pressureMassMatrixP1, constantPressureVec3,
      Matrix.mulVec, dotProduct]

/-- Explicit local `P₂` mean-zero gauge row
`(1/2, 1/6, 1/6, 1/12, 1/24, 1/12)`. -/
theorem localMeanGaugeRowP2_eq :
    localMeanGaugeRowP2 =
      ![1 / 2, 1 / 6, 1 / 6, 1 / 12, 1 / 24, 1 / 12] := by
  ext i
  fin_cases i <;>
    simp [localMeanGaugeRowP2, pressureMassMatrixP2, constantPressureVec6,
      Matrix.mulVec, dotProduct]

/-- The local `P₁` gauge row is the transpose action of the local pressure
mass matrix on the constant-pressure vector. -/
theorem localMeanZeroGaugeP1_eq_pressureMassMatrixP1_mulVec (u : Fin 3 → ℝ) :
    localMeanZeroGaugeP1 u = (pressureMassMatrixP1.mulVec u) 0 := by
  have h := dotProduct_mulVec_transpose_apply pressureMassMatrixP1
    constantPressureVec3 u
  rw [pressureMassMatrixP1_transpose] at h
  rw [localMeanZeroGaugeP1, localMeanGaugeRowP1, ← h]
  simp [constantPressureVec3, dotProduct]

/-- The local `P₂` gauge row is the transpose action of the local pressure
mass matrix on the constant-pressure vector. -/
theorem localMeanZeroGaugeP2_eq_pressureMassMatrixP2_mulVec (u : Fin 6 → ℝ) :
    localMeanZeroGaugeP2 u = (pressureMassMatrixP2.mulVec u) 0 := by
  have h := dotProduct_mulVec_transpose_apply pressureMassMatrixP2
    constantPressureVec6 u
  rw [pressureMassMatrixP2_transpose] at h
  rw [localMeanZeroGaugeP2, localMeanGaugeRowP2, ← h]
  simp [constantPressureVec6, dotProduct]

/-- The local `P₁` mean functional equals the reference-cell pressure integral. -/
theorem localMeanZeroGaugeP1_eq_triIntegralR (u : Fin 3 → ℝ) :
    localMeanZeroGaugeP1 u = triIntegralR (pressurePolyP1 u) := by
  rw [localMeanZeroGaugeP1_eq_pressureMassMatrixP1_mulVec,
    ← loadVectorP1_pressurePolyP1]
  simp [loadVectorP1, loadMomentP1, pressureBasisP1]

/-- The local `P₂` mean functional equals the reference-cell pressure integral. -/
theorem localMeanZeroGaugeP2_eq_triIntegralR (u : Fin 6 → ℝ) :
    localMeanZeroGaugeP2 u = triIntegralR (pressurePolyP2 u) := by
  rw [localMeanZeroGaugeP2_eq_pressureMassMatrixP2_mulVec,
    ← loadVectorP2_pressurePolyP2]
  simp [loadVectorP2, loadMomentP2, pressureBasisP2]

/-- Coordinate formula for the local `P₁` mean functional. -/
theorem localMeanZeroGaugeP1_apply (u : Fin 3 → ℝ) :
    localMeanZeroGaugeP1 u =
      (1 / 2) * u 0 + (1 / 6) * u 1 + (1 / 6) * u 2 := by
  simp [localMeanZeroGaugeP1, localMeanGaugeRowP1_eq, dotProduct,
    Fin.sum_univ_three]

/-- Coordinate formula for the local `P₂` mean functional. -/
theorem localMeanZeroGaugeP2_apply (u : Fin 6 → ℝ) :
    localMeanZeroGaugeP2 u =
      (1 / 2) * u 0 + (1 / 6) * u 1 + (1 / 6) * u 2 +
        (1 / 12) * u 3 + (1 / 24) * u 4 + (1 / 12) * u 5 := by
  simp [localMeanZeroGaugeP2, localMeanGaugeRowP2_eq, dotProduct,
    Fin.sum_univ_succ]
  ring

/-- Exact relation to the existing `P₁` gauge `u ↦ u 0`:
the spec mean gauge is `1/2` of the coefficient gauge on the constant mode
plus the nonconstant-coefficient terms. -/
theorem localMeanZeroGaugeP1_eq_half_existingGauge_add (u : Fin 3 → ℝ) :
    localMeanZeroGaugeP1 u =
      (1 / 2) * dotProduct constantPressureVec3 u +
        (1 / 6) * (u 1 + u 2) := by
  rw [localMeanZeroGaugeP1_apply]
  simp [dotProduct, constantPressureVec3]
  ring

/-- Exact relation to the existing `P₂` gauge `u ↦ u 0`. -/
theorem localMeanZeroGaugeP2_eq_half_existingGauge_add (u : Fin 6 → ℝ) :
    localMeanZeroGaugeP2 u =
      (1 / 2) * dotProduct constantPressureVec6 u +
        (1 / 6) * u 1 + (1 / 6) * u 2 + (1 / 12) * u 3 +
          (1 / 24) * u 4 + (1 / 12) * u 5 := by
  rw [localMeanZeroGaugeP2_apply]
  simp [dotProduct, constantPressureVec6]

/-- Value of the local `P₁` mean gauge on the constant-pressure kernel line. -/
theorem localMeanZeroGaugeP1_constPressure (a : ℝ) :
    localMeanZeroGaugeP1 (a • constantPressureVec3) = a * (1 / 2) := by
  rw [localMeanZeroGaugeP1_apply]
  simp [constantPressureVec3]
  ring

/-- Value of the local `P₂` mean gauge on the constant-pressure kernel line. -/
theorem localMeanZeroGaugeP2_constPressure (a : ℝ) :
    localMeanZeroGaugeP2 (a • constantPressureVec6) = a * (1 / 2) := by
  rw [localMeanZeroGaugeP2_apply]
  simp [constantPressureVec6]
  ring

/-- The local `P₁` gauge row pairs with the local kernel constant vector with
value `1/2 ≠ 0` (the existing coefficient gauge pairs with value `1`). -/
theorem dotProduct_localMeanGaugeRowP1_constantPressureVec3 :
    dotProduct localMeanGaugeRowP1 constantPressureVec3 = 1 / 2 := by
  have h := localMeanZeroGaugeP1_constPressure 1
  simpa [localMeanZeroGaugeP1] using h

/-- The local `P₂` gauge row pairs with the local kernel constant vector with
value `1/2 ≠ 0`. -/
theorem dotProduct_localMeanGaugeRowP2_constantPressureVec6 :
    dotProduct localMeanGaugeRowP2 constantPressureVec6 = 1 / 2 := by
  have h := localMeanZeroGaugeP2_constPressure 1
  simpa [localMeanZeroGaugeP2] using h

theorem dotProduct_localMeanGaugeRowP1_constantPressureVec3_ne_zero :
    dotProduct localMeanGaugeRowP1 constantPressureVec3 ≠ 0 := by
  rw [dotProduct_localMeanGaugeRowP1_constantPressureVec3]
  norm_num

theorem dotProduct_localMeanGaugeRowP2_constantPressureVec6_ne_zero :
    dotProduct localMeanGaugeRowP2 constantPressureVec6 ≠ 0 := by
  rw [dotProduct_localMeanGaugeRowP2_constantPressureVec6]
  norm_num

/-- On the constant-pressure kernel line the spec mean gauge is `1/2` times the
existing coefficient gauge `dotProduct constantPressureVec3 (a • e₀)`. -/
theorem localMeanZeroGaugeP1_constPressure_eq_half_existing (a : ℝ) :
    localMeanZeroGaugeP1 (a • constantPressureVec3) =
      (1 / 2) *
        dotProduct constantPressureVec3 (a • constantPressureVec3) := by
  rw [localMeanZeroGaugeP1_constPressure, dotProduct_smul,
    dot_constantPressureVec3_self]
  simp [smul_eq_mul]
  ring

/-- On the constant-pressure kernel line the `P₂` spec mean gauge is `1/2`
times the existing coefficient gauge. -/
theorem localMeanZeroGaugeP2_constPressure_eq_half_existing (a : ℝ) :
    localMeanZeroGaugeP2 (a • constantPressureVec6) =
      (1 / 2) *
        dotProduct constantPressureVec6 (a • constantPressureVec6) := by
  rw [localMeanZeroGaugeP2_constPressure, dotProduct_smul,
    dot_constantPressureVec6_self]
  simp [smul_eq_mul]
  ring

/-! ## Global block-assembled mean-zero gauge -/

/-- Global constant-pressure coefficient vector for `P₁`: coefficient `1` of
the constant basis function on every cell. -/
noncomputable def globalConstantPressureVecP1 {Cell : Type*} : Cell × Fin 3 → ℝ :=
  fun x => constantPressureVec3 x.2

/-- Global constant-pressure coefficient vector for `P₂`. -/
noncomputable def globalConstantPressureVecP2 {Cell : Type*} : Cell × Fin 6 → ℝ :=
  fun x => constantPressureVec6 x.2

/-- Global `P₁` mean-zero gauge row, built from the block pressure mass matrix
and the global constant-pressure vector: `g = M_glob *ᵥ e₀`. -/
noncomputable def globalMeanGaugeRowP1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] : Cell × Fin 3 → ℝ :=
  (globalPressureMassMatrixP1 (Cell := Cell)).mulVec
    (globalConstantPressureVecP1 (Cell := Cell))

/-- Global `P₂` mean-zero gauge row `g = M_glob *ᵥ e₀`. -/
noncomputable def globalMeanGaugeRowP2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] : Cell × Fin 6 → ℝ :=
  (globalPressureMassMatrixP2 (Cell := Cell)).mulVec
    (globalConstantPressureVecP2 (Cell := Cell))

/-- Global `P₁` mean-zero gauge functional on cellwise pressure coefficient
vectors. -/
noncomputable def globalMeanZeroGaugeP1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (u : Cell × Fin 3 → ℝ) : ℝ :=
  dotProduct (globalMeanGaugeRowP1 (Cell := Cell)) u

/-- Global `P₂` mean-zero gauge functional on cellwise pressure coefficient
vectors. -/
noncomputable def globalMeanZeroGaugeP2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (u : Cell × Fin 6 → ℝ) : ℝ :=
  dotProduct (globalMeanGaugeRowP2 (Cell := Cell)) u

theorem globalMeanGaugeRowP1_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (c : Cell) (i : Fin 3) :
    globalMeanGaugeRowP1 (Cell := Cell) (c, i) = localMeanGaugeRowP1 i := by
  simp [globalMeanGaugeRowP1, globalPressureMassMatrixP1,
    blockDiagMatrix_mulVec_apply, localMeanGaugeRowP1,
    globalConstantPressureVecP1]

theorem globalMeanGaugeRowP2_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (c : Cell) (i : Fin 6) :
    globalMeanGaugeRowP2 (Cell := Cell) (c, i) = localMeanGaugeRowP2 i := by
  simp [globalMeanGaugeRowP2, globalPressureMassMatrixP2,
    blockDiagMatrix_mulVec_apply, localMeanGaugeRowP2,
    globalConstantPressureVecP2]

/-- The global `P₁` mean functional is the sum of the local cell mean
functionals. -/
theorem globalMeanZeroGaugeP1_eq_sum_local {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (u : Cell × Fin 3 → ℝ) :
    globalMeanZeroGaugeP1 (Cell := Cell) u =
      ∑ c : Cell, localMeanZeroGaugeP1 (fun i : Fin 3 => u (c, i)) := by
  simp [globalMeanZeroGaugeP1, localMeanZeroGaugeP1, dotProduct,
    Fintype.sum_prod_type, globalMeanGaugeRowP1_apply]

/-- The global `P₂` mean functional is the sum of the local cell mean
functionals. -/
theorem globalMeanZeroGaugeP2_eq_sum_local {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (u : Cell × Fin 6 → ℝ) :
    globalMeanZeroGaugeP2 (Cell := Cell) u =
      ∑ c : Cell, localMeanZeroGaugeP2 (fun i : Fin 6 => u (c, i)) := by
  simp [globalMeanZeroGaugeP2, localMeanZeroGaugeP2, dotProduct,
    Fintype.sum_prod_type, globalMeanGaugeRowP2_apply]

/-- The global `P₁` mean functional equals the sum of the cellwise reference
pressure integrals (the block-assembly mean-zero gauge). -/
theorem globalMeanZeroGaugeP1_eq_sum_triIntegralR {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (u : Cell × Fin 3 → ℝ) :
    globalMeanZeroGaugeP1 (Cell := Cell) u =
      ∑ c : Cell,
        triIntegralR (pressurePolyP1 (fun i : Fin 3 => u (c, i))) := by
  rw [globalMeanZeroGaugeP1_eq_sum_local]
  exact Finset.sum_congr rfl fun c _ =>
    localMeanZeroGaugeP1_eq_triIntegralR (fun i : Fin 3 => u (c, i))

/-- The global `P₂` mean functional equals the sum of the cellwise reference
pressure integrals. -/
theorem globalMeanZeroGaugeP2_eq_sum_triIntegralR {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (u : Cell × Fin 6 → ℝ) :
    globalMeanZeroGaugeP2 (Cell := Cell) u =
      ∑ c : Cell,
        triIntegralR (pressurePolyP2 (fun i : Fin 6 => u (c, i))) := by
  rw [globalMeanZeroGaugeP2_eq_sum_local]
  exact Finset.sum_congr rfl fun c _ =>
    localMeanZeroGaugeP2_eq_triIntegralR (fun i : Fin 6 => u (c, i))

theorem globalMeanZeroGaugeP1_eq_zero_iff {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (u : Cell × Fin 3 → ℝ) :
    globalMeanZeroGaugeP1 (Cell := Cell) u = 0 ↔
      ∑ c : Cell,
        triIntegralR (pressurePolyP1 (fun i : Fin 3 => u (c, i))) = 0 := by
  rw [globalMeanZeroGaugeP1_eq_sum_triIntegralR]

theorem globalMeanZeroGaugeP2_eq_zero_iff {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (u : Cell × Fin 6 → ℝ) :
    globalMeanZeroGaugeP2 (Cell := Cell) u = 0 ↔
      ∑ c : Cell,
        triIntegralR (pressurePolyP2 (fun i : Fin 6 => u (c, i))) = 0 := by
  rw [globalMeanZeroGaugeP2_eq_sum_triIntegralR]

/-- On a single cell the global `P₁` gauge equals the spec mean-zero gauge
`u ↦ ∫_T p_u`. -/
theorem globalMeanZeroGaugeP1_unit_eq_specMeanZero (u : Fin 3 → ℝ) :
    globalMeanZeroGaugeP1 (Cell := Unit)
        (fun x : Unit × Fin 3 => u x.2) =
      triIntegralR (pressurePolyP1 u) := by
  rw [globalMeanZeroGaugeP1_eq_sum_triIntegralR]
  simp

/-- On a single cell the global `P₂` gauge equals the spec mean-zero gauge. -/
theorem globalMeanZeroGaugeP2_unit_eq_specMeanZero (u : Fin 6 → ℝ) :
    globalMeanZeroGaugeP2 (Cell := Unit)
        (fun x : Unit × Fin 6 => u x.2) =
      triIntegralR (pressurePolyP2 u) := by
  rw [globalMeanZeroGaugeP2_eq_sum_triIntegralR]
  simp

/-- On a single cell, vanishing of the global `P₁` gauge is exactly the spec
mean-zero condition. -/
theorem globalMeanZeroGaugeP1_unit_eq_zero_iff (u : Fin 3 → ℝ) :
    globalMeanZeroGaugeP1 (Cell := Unit)
        (fun x : Unit × Fin 3 => u x.2) = 0 ↔
      triIntegralR (pressurePolyP1 u) = 0 := by
  rw [globalMeanZeroGaugeP1_unit_eq_specMeanZero]

/-- On a single cell, vanishing of the global `P₂` gauge is exactly the spec
mean-zero condition. -/
theorem globalMeanZeroGaugeP2_unit_eq_zero_iff (u : Fin 6 → ℝ) :
    globalMeanZeroGaugeP2 (Cell := Unit)
        (fun x : Unit × Fin 6 => u x.2) = 0 ↔
      triIntegralR (pressurePolyP2 u) = 0 := by
  rw [globalMeanZeroGaugeP2_unit_eq_specMeanZero]

/-- Value of the global `P₁` mean gauge on the global constant-pressure mode. -/
theorem globalMeanZeroGaugeP1_constPressure {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (a : ℝ) :
    globalMeanZeroGaugeP1 (Cell := Cell)
        (a • globalConstantPressureVecP1 (Cell := Cell)) =
      (Fintype.card Cell : ℝ) * (a * (1 / 2)) := by
  rw [globalMeanZeroGaugeP1_eq_sum_local]
  have hterm : ∀ c : Cell,
      localMeanZeroGaugeP1
        (fun i : Fin 3 =>
          (a • globalConstantPressureVecP1 (Cell := Cell)) (c, i)) =
        a * (1 / 2) := by
    intro c
    have hv : (fun i : Fin 3 =>
        (a • globalConstantPressureVecP1 (Cell := Cell)) (c, i)) =
        a • constantPressureVec3 := by
      funext i
      simp [globalConstantPressureVecP1, Pi.smul_apply]
    rw [hv, localMeanZeroGaugeP1_constPressure]
  have hsum :
      (∑ c : Cell,
        localMeanZeroGaugeP1
          (fun i : Fin 3 =>
            (a • globalConstantPressureVecP1 (Cell := Cell)) (c, i))) =
        ∑ _c : Cell, (a * (1 / 2)) :=
    Finset.sum_congr rfl fun c _ => hterm c
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Value of the global `P₂` mean gauge on the global constant-pressure mode. -/
theorem globalMeanZeroGaugeP2_constPressure {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (a : ℝ) :
    globalMeanZeroGaugeP2 (Cell := Cell)
        (a • globalConstantPressureVecP2 (Cell := Cell)) =
      (Fintype.card Cell : ℝ) * (a * (1 / 2)) := by
  rw [globalMeanZeroGaugeP2_eq_sum_local]
  have hterm : ∀ c : Cell,
      localMeanZeroGaugeP2
        (fun i : Fin 6 =>
          (a • globalConstantPressureVecP2 (Cell := Cell)) (c, i)) =
        a * (1 / 2) := by
    intro c
    have hv : (fun i : Fin 6 =>
        (a • globalConstantPressureVecP2 (Cell := Cell)) (c, i)) =
        a • constantPressureVec6 := by
      funext i
      simp [globalConstantPressureVecP2, Pi.smul_apply]
    rw [hv, localMeanZeroGaugeP2_constPressure]
  have hsum :
      (∑ c : Cell,
        localMeanZeroGaugeP2
          (fun i : Fin 6 =>
            (a • globalConstantPressureVecP2 (Cell := Cell)) (c, i))) =
        ∑ _c : Cell, (a * (1 / 2)) :=
    Finset.sum_congr rfl fun c _ => hterm c
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The global `P₁` mean gauge is nonzero on every nonzero constant-pressure
mode on a nonempty finite cell set. -/
theorem globalMeanZeroGaugeP1_constPressure_ne_zero {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] [Nonempty Cell] {a : ℝ} (ha : a ≠ 0) :
    globalMeanZeroGaugeP1 (Cell := Cell)
        (a • globalConstantPressureVecP1 (Cell := Cell)) ≠ 0 := by
  rw [globalMeanZeroGaugeP1_constPressure]
  have hcardpos : 0 < Fintype.card Cell :=
    Finset.card_pos.mpr Finset.univ_nonempty
  have hcard : (Fintype.card Cell : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt hcardpos
  exact mul_ne_zero hcard (mul_ne_zero ha (by norm_num))

/-- The global `P₂` mean gauge is nonzero on every nonzero constant-pressure
mode on a nonempty finite cell set. -/
theorem globalMeanZeroGaugeP2_constPressure_ne_zero {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] [Nonempty Cell] {a : ℝ} (ha : a ≠ 0) :
    globalMeanZeroGaugeP2 (Cell := Cell)
        (a • globalConstantPressureVecP2 (Cell := Cell)) ≠ 0 := by
  rw [globalMeanZeroGaugeP2_constPressure]
  have hcardpos : 0 < Fintype.card Cell :=
    Finset.card_pos.mpr Finset.univ_nonempty
  have hcard : (Fintype.card Cell : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt hcardpos
  exact mul_ne_zero hcard (mul_ne_zero ha (by norm_num))

/-- The global `P₁` gauge row pairs with the global constant-pressure vector
with value `card Cell * (1/2)`. -/
theorem dotProduct_globalMeanGaugeRowP1_globalConstantPressureVecP1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    dotProduct (globalMeanGaugeRowP1 (Cell := Cell))
        (globalConstantPressureVecP1 (Cell := Cell)) =
      (Fintype.card Cell : ℝ) * (1 / 2) := by
  have h := globalMeanZeroGaugeP1_constPressure (Cell := Cell) (a := 1)
  simpa [globalMeanZeroGaugeP1, one_smul] using h

/-- The global `P₂` gauge row pairs with the global constant-pressure vector
with value `card Cell * (1/2)`. -/
theorem dotProduct_globalMeanGaugeRowP2_globalConstantPressureVecP2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    dotProduct (globalMeanGaugeRowP2 (Cell := Cell))
        (globalConstantPressureVecP2 (Cell := Cell)) =
      (Fintype.card Cell : ℝ) * (1 / 2) := by
  have h := globalMeanZeroGaugeP2_constPressure (Cell := Cell) (a := 1)
  simpa [globalMeanZeroGaugeP2, one_smul] using h

/-- The global `P₁` gauge row is nonzero on the global kernel constant vector
whenever the cell set is nonempty. -/
theorem dotProduct_globalMeanGaugeRowP1_globalConstantPressureVecP1_ne_zero
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] [Nonempty Cell] :
    dotProduct (globalMeanGaugeRowP1 (Cell := Cell))
        (globalConstantPressureVecP1 (Cell := Cell)) ≠ 0 := by
  rw [dotProduct_globalMeanGaugeRowP1_globalConstantPressureVecP1]
  have hcardpos : 0 < Fintype.card Cell :=
    Finset.card_pos.mpr Finset.univ_nonempty
  have hcard : (Fintype.card Cell : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt hcardpos
  exact mul_ne_zero hcard (by norm_num)

/-- The global `P₂` gauge row is nonzero on the global kernel constant vector
whenever the cell set is nonempty. -/
theorem dotProduct_globalMeanGaugeRowP2_globalConstantPressureVecP2_ne_zero
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] [Nonempty Cell] :
    dotProduct (globalMeanGaugeRowP2 (Cell := Cell))
        (globalConstantPressureVecP2 (Cell := Cell)) ≠ 0 := by
  rw [dotProduct_globalMeanGaugeRowP2_globalConstantPressureVecP2]
  have hcardpos : 0 < Fintype.card Cell :=
    Finset.card_pos.mpr Finset.univ_nonempty
  have hcard : (Fintype.card Cell : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt hcardpos
  exact mul_ne_zero hcard (by norm_num)

/-- The global constant-pressure vector has self dot product `card Cell`. -/
theorem dotProduct_globalConstantPressureVecP1_self
    {Cell : Type*} [Fintype Cell] :
    dotProduct (globalConstantPressureVecP1 (Cell := Cell))
        (globalConstantPressureVecP1 (Cell := Cell)) =
      (Fintype.card Cell : ℝ) := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp [globalConstantPressureVecP1, constantPressureVec3]

/-- The global `P₁` constant-pressure vector has self dot product `card Cell`. -/
theorem dotProduct_globalConstantPressureVecP2_self
    {Cell : Type*} [Fintype Cell] :
    dotProduct (globalConstantPressureVecP2 (Cell := Cell))
        (globalConstantPressureVecP2 (Cell := Cell)) =
      (Fintype.card Cell : ℝ) := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp [globalConstantPressureVecP2, constantPressureVec6]

/-- On the global constant-pressure mode the `P₁` spec mean gauge is `1/2`
times the existing constant-coefficient global gauge. -/
theorem globalMeanZeroGaugeP1_constPressure_eq_half_existing {Cell : Type*}
    [Fintype Cell] [DecidableEq Cell] (a : ℝ) :
    globalMeanZeroGaugeP1 (Cell := Cell)
        (a • globalConstantPressureVecP1 (Cell := Cell)) =
      (1 / 2) * dotProduct (globalConstantPressureVecP1 (Cell := Cell))
        (a • globalConstantPressureVecP1 (Cell := Cell)) := by
  rw [globalMeanZeroGaugeP1_constPressure,
    dotProduct_smul, dotProduct_globalConstantPressureVecP1_self]
  simp [smul_eq_mul]
  ring

/-- On the global constant-pressure mode the `P₂` spec mean gauge is `1/2`
times the existing constant-coefficient global gauge. -/
theorem globalMeanZeroGaugeP2_constPressure_eq_half_existing {Cell : Type*}
    [Fintype Cell] [DecidableEq Cell] (a : ℝ) :
    globalMeanZeroGaugeP2 (Cell := Cell)
        (a • globalConstantPressureVecP2 (Cell := Cell)) =
      (1 / 2) * dotProduct (globalConstantPressureVecP2 (Cell := Cell))
        (a • globalConstantPressureVecP2 (Cell := Cell)) := by
  rw [globalMeanZeroGaugeP2_constPressure,
    dotProduct_smul, dotProduct_globalConstantPressureVecP2_self]
  simp [smul_eq_mul]
  ring

/-! ## Local spec-gauge KKT consequences (from existing assets) -/

/-- The reference `RT_1` pure-Neumann KKT system with the spec mean-zero gauge
`g = M_p e₀` is bijective, using the existing kernel characterization. -/
theorem referenceRT1_pureNeumann_specMeanZero_gauge_bijective {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (gaugeSquareKKT (freeMassMatrixRT1 a b c)
        freeWeakConstraintMatrixRT1 localMeanGaugeRowP1) := by
  apply gaugeSquareKKT_bijective_of_kernel_vec
    (k := constantPressureVec3)
  · exact freeMassMatrixRT1_quadPosDef ha hdet
  · intro u hu
    obtain ⟨lam, hlam⟩ := freeWeakConstraintMatrixRT1_kernel u hu
    refine ⟨lam, ?_⟩
    rw [hlam]
    congr 1
  · exact dotProduct_localMeanGaugeRowP1_constantPressureVec3_ne_zero

/-- The reference `RT_2` pure-Neumann KKT system with the spec mean-zero gauge
`g = M_p e₀` is bijective. -/
theorem referenceRT2_pureNeumann_specMeanZero_gauge_bijective {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (gaugeSquareKKT (freeMassMatrixRT2 a b c)
        freeWeakConstraintMatrixRT2 localMeanGaugeRowP2) := by
  apply gaugeSquareKKT_bijective_of_kernel_vec
    (k := constantPressureVec6)
  · exact freeMassMatrixRT2_quadPosDef ha hdet
  · intro u hu
    obtain ⟨lam, hlam⟩ := freeWeakConstraintMatrixRT2_kernel u hu
    refine ⟨lam, ?_⟩
    rw [hlam]
    congr 1
  · exact dotProduct_localMeanGaugeRowP2_constantPressureVec6_ne_zero

/-- For the spec mean-zero gauge, a compatible reference `RT_1` RHS forces the
gauge multiplier to vanish. -/
theorem referenceRT1_pureNeumann_specMeanZero_multiplier_zero
    {a b c : ℝ} (r0 : Fin 2 → ℝ) (r1 : Fin 3 → ℝ)
    (z : ((Fin 2 → ℝ) × (Fin 3 → ℝ)) × ℝ)
    (hcompat : dotProduct r1 constantPressureVec3 = 0)
    (hz : gaugeSquareKKT (freeMassMatrixRT1 a b c) freeWeakConstraintMatrixRT1
      localMeanGaugeRowP1 z = ((r0, r1), 0)) :
    z.2 = 0 :=
  gaugeSquareKKT_multiplier_zero_of_compatible r0 z
    freeWeakConstraintMatrixRT1_mulVec_constantPressureVec3
    dotProduct_localMeanGaugeRowP1_constantPressureVec3_ne_zero hcompat hz

/-- For the spec mean-zero gauge, a compatible reference `RT_2` RHS forces the
gauge multiplier to vanish. -/
theorem referenceRT2_pureNeumann_specMeanZero_multiplier_zero
    {a b c : ℝ} (r0 : Fin 6 → ℝ) (r1 : Fin 6 → ℝ)
    (z : ((Fin 6 → ℝ) × (Fin 6 → ℝ)) × ℝ)
    (hcompat : dotProduct r1 constantPressureVec6 = 0)
    (hz : gaugeSquareKKT (freeMassMatrixRT2 a b c) freeWeakConstraintMatrixRT2
      localMeanGaugeRowP2 z = ((r0, r1), 0)) :
    z.2 = 0 :=
  gaugeSquareKKT_multiplier_zero_of_compatible r0 z
    freeWeakConstraintMatrixRT2_mulVec_constantPressureVec6
    dotProduct_localMeanGaugeRowP2_constantPressureVec6_ne_zero hcompat hz

/-- Existence and uniqueness for compatible reference `RT_1` pure-Neumann
right-hand sides under the spec mean-zero gauge. -/
theorem referenceRT1_pureNeumann_specMeanZero_compatible_exists_unique
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (r0 : Fin 2 → ℝ) (r1 : Fin 3 → ℝ)
    (hcompat : dotProduct r1 constantPressureVec3 = 0) :
    ∃! z : ((Fin 2 → ℝ) × (Fin 3 → ℝ)) × ℝ,
      z.2 = 0 ∧
        gaugeSquareKKT (freeMassMatrixRT1 a b c)
          freeWeakConstraintMatrixRT1 localMeanGaugeRowP1 z = ((r0, r1), 0) := by
  have hb := referenceRT1_pureNeumann_specMeanZero_gauge_bijective ha hdet
  obtain ⟨z, hz⟩ := hb.2 ((r0, r1), 0)
  have hz2 : z.2 = 0 :=
    referenceRT1_pureNeumann_specMeanZero_multiplier_zero r0 r1 z hcompat hz
  refine ⟨z, ⟨hz2, hz⟩, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw.2, hz])

/-- Existence and uniqueness for compatible reference `RT_2` pure-Neumann
right-hand sides under the spec mean-zero gauge. -/
theorem referenceRT2_pureNeumann_specMeanZero_compatible_exists_unique
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (r0 : Fin 6 → ℝ) (r1 : Fin 6 → ℝ)
    (hcompat : dotProduct r1 constantPressureVec6 = 0) :
    ∃! z : ((Fin 6 → ℝ) × (Fin 6 → ℝ)) × ℝ,
      z.2 = 0 ∧
        gaugeSquareKKT (freeMassMatrixRT2 a b c)
          freeWeakConstraintMatrixRT2 localMeanGaugeRowP2 z = ((r0, r1), 0) := by
  have hb := referenceRT2_pureNeumann_specMeanZero_gauge_bijective ha hdet
  obtain ⟨z, hz⟩ := hb.2 ((r0, r1), 0)
  have hz2 : z.2 = 0 :=
    referenceRT2_pureNeumann_specMeanZero_multiplier_zero r0 r1 z hcompat hz
  refine ⟨z, ⟨hz2, hz⟩, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw.2, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.localMeanGaugeRowP1
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP1
#print axioms HOFVM.PFRTTri.localMeanGaugeRowP2
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP2
#print axioms HOFVM.PFRTTri.localMeanGaugeRowP1_eq
#print axioms HOFVM.PFRTTri.localMeanGaugeRowP2_eq
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP1_eq_pressureMassMatrixP1_mulVec
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP2_eq_pressureMassMatrixP2_mulVec
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP1_eq_triIntegralR
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP2_eq_triIntegralR
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP1_apply
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP2_apply
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP1_eq_half_existingGauge_add
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP2_eq_half_existingGauge_add
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP1_constPressure
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP2_constPressure
#print axioms HOFVM.PFRTTri.dotProduct_localMeanGaugeRowP1_constantPressureVec3
#print axioms HOFVM.PFRTTri.dotProduct_localMeanGaugeRowP2_constantPressureVec6
#print axioms HOFVM.PFRTTri.dotProduct_localMeanGaugeRowP1_constantPressureVec3_ne_zero
#print axioms HOFVM.PFRTTri.dotProduct_localMeanGaugeRowP2_constantPressureVec6_ne_zero
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP1_constPressure_eq_half_existing
#print axioms HOFVM.PFRTTri.localMeanZeroGaugeP2_constPressure_eq_half_existing
#print axioms HOFVM.PFRTTri.globalConstantPressureVecP1
#print axioms HOFVM.PFRTTri.globalConstantPressureVecP2
#print axioms HOFVM.PFRTTri.globalMeanGaugeRowP1
#print axioms HOFVM.PFRTTri.globalMeanGaugeRowP2
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP1
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP2
#print axioms HOFVM.PFRTTri.globalMeanGaugeRowP1_apply
#print axioms HOFVM.PFRTTri.globalMeanGaugeRowP2_apply
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP1_eq_sum_local
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP2_eq_sum_local
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP1_eq_sum_triIntegralR
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP2_eq_sum_triIntegralR
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP1_eq_zero_iff
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP2_eq_zero_iff
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP1_unit_eq_specMeanZero
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP2_unit_eq_specMeanZero
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP1_unit_eq_zero_iff
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP2_unit_eq_zero_iff
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP1_constPressure
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP2_constPressure
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP1_constPressure_ne_zero
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP2_constPressure_ne_zero
#print axioms HOFVM.PFRTTri.dotProduct_globalMeanGaugeRowP1_globalConstantPressureVecP1
#print axioms HOFVM.PFRTTri.dotProduct_globalMeanGaugeRowP2_globalConstantPressureVecP2
#print axioms HOFVM.PFRTTri.dotProduct_globalMeanGaugeRowP1_globalConstantPressureVecP1_ne_zero
#print axioms HOFVM.PFRTTri.dotProduct_globalMeanGaugeRowP2_globalConstantPressureVecP2_ne_zero
#print axioms HOFVM.PFRTTri.dotProduct_globalConstantPressureVecP1_self
#print axioms HOFVM.PFRTTri.dotProduct_globalConstantPressureVecP2_self
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP1_constPressure_eq_half_existing
#print axioms HOFVM.PFRTTri.globalMeanZeroGaugeP2_constPressure_eq_half_existing
#print axioms HOFVM.PFRTTri.referenceRT1_pureNeumann_specMeanZero_gauge_bijective
#print axioms HOFVM.PFRTTri.referenceRT2_pureNeumann_specMeanZero_gauge_bijective
#print axioms HOFVM.PFRTTri.referenceRT1_pureNeumann_specMeanZero_multiplier_zero
#print axioms HOFVM.PFRTTri.referenceRT2_pureNeumann_specMeanZero_multiplier_zero
#print axioms HOFVM.PFRTTri.referenceRT1_pureNeumann_specMeanZero_compatible_exists_unique
#print axioms HOFVM.PFRTTri.referenceRT2_pureNeumann_specMeanZero_compatible_exists_unique
