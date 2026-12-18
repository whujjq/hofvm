/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGlobalLoadAssembly
import HOFVM.PFRTTri.ReferencePressureProjectionLebesgue

/-!
# Block-assembled global `P₁`/`P₂` pressure projection

`ReferenceGlobalLoadAssembly.lean` assembles the per-reference-cell pressure
load vectors `loadVectorP1`/`loadVectorP2` into the global load vectors
`globalLoadVectorP1`/`globalLoadVectorP2` on `Cell × Fin 3` and
`Cell × Fin 6`, and defines the block-diagonal load moment matrices
`globalLoadMomentMatrixP1`/`globalLoadMomentMatrixP2` whose blocks are
`loadMomentMatrixP1 = pressureMassMatrixP1` and
`loadMomentMatrixP2 = pressureMassMatrixP2`.

This file performs the pressure-projection step on that assembled data:

* `globalPressureMassMatrixP1` / `globalPressureMassMatrixP2`: block-diagonal
  pressure mass matrices equal to the existing global load moment matrices;
* `globalPressureMassEquivP1` / `globalPressureMassEquivP2`: their inverses as
  linear equivalences on `Cell × Fin n → ℝ`;
* `globalPressureProjectionCoeffP1` / `globalPressureProjectionCoeffP2`: the
  block-assembled projection coefficient maps, defined by inverting the global
  pressure mass matrix, with the global normal equations
  `M_glob *ᵥ c = b` and coefficient uniqueness;
* `globalPressurePolyLinearP1` / `globalPressurePolyLinearP2`,
  `globalPressureProjectionOfLoadP1` / `globalPressureProjectionOfLoadP2`, and
  the cellwise global pressure projection operators
  `globalPressureProjectionP1` / `globalPressureProjectionP2` on
  `Cell → R2PolyR`, obtained by composing the block coefficient map with the
  global load functional and the per-cell pressure polynomial map.

The projection coefficient vector is proved to be cellwise equal to the
reference-cell coefficients of the corresponding cell load:
`globalPressureProjectionCoeffP1 b (c, i) =
pressureProjectionCoeffP1 (fun j => b (c, j)) i`, and the global projection
operator is proved to be the cellwise reference projection
`globalPressureProjectionP1 f = fun c => pressureProjectionP1 (f c)`.
Consequently the global operator satisfies the cellwise and summed Galerkin
equations, orthogonal projection identities, linearity, and idempotence
pointwise and globally.

## Pairing conventions: symbolic `triIntegralR` versus actual `L²`

The global assembly identifies every finite cell with the same reference
triangle, exactly as the existing global load vectors do.  Two pairing
conventions appear below:

* `triIntegralR` is the symbolic reference-cell moment functional used
  throughout the development;
* `referenceL2Pairing p q = ∫ z in referenceTriangleSet,
  eval_z p * eval_z q ∂volume` is the actual two-dimensional Lebesgue `L²`
  pairing on the reference triangle from
  `ReferencePressureProjectionLebesgue.lean`.

For polynomials the existing bridge theorem
`referenceL2Pairing_eq_triIntegralR` identifies the two pairings.  Both sets of
Galerkin/orthogonality statements are proved below.  Neither is a pairing on
the *physical* mesh with per-cell Jacobians/affine pullbacks: this file only
assembles reference-cell pairings cell by cell, matching the scope of
`ReferenceGlobalLoadAssembly.lean`.

## Out of scope

The global continuity/boundary coupling and the fully coupled stacked KKT
system of `ReferenceGlobalCoupledAssembly.lean` are deliberately out of
scope.  No boundary or global KKT lifting contribution is added to the load
right-hand side here.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Block-diagonal pressure mass matrices -/

/-- Global `P₁` pressure mass matrix: block-diagonal assembly of the
reference-cell pressure mass blocks. -/
noncomputable def globalPressureMassMatrixP1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ :=
  blockDiagMatrix (fun _ : Cell => pressureMassMatrixP1)

/-- Global `P₂` pressure mass matrix: block-diagonal assembly of the
reference-cell pressure mass blocks. -/
noncomputable def globalPressureMassMatrixP2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] : Matrix (Cell × Fin 6) (Cell × Fin 6) ℝ :=
  blockDiagMatrix (fun _ : Cell => pressureMassMatrixP2)

/-- The block-diagonal `P₁` pressure mass matrix is the existing global load
moment matrix. -/
theorem globalPressureMassMatrixP1_eq_globalLoadMomentMatrixP1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    globalPressureMassMatrixP1 (Cell := Cell) = globalLoadMomentMatrixP1 := by
  ext x y
  rcases x with ⟨c, i⟩
  rcases y with ⟨d, j⟩
  by_cases h : c = d
  · subst h
    simp [globalPressureMassMatrixP1, globalLoadMomentMatrixP1,
      blockDiagMatrix, blockDiagRect, loadMomentMatrixP1_eq_pressureMassMatrixP1]
  · simp [globalPressureMassMatrixP1, globalLoadMomentMatrixP1,
      blockDiagMatrix, blockDiagRect, h]

/-- The block-diagonal `P₂` pressure mass matrix is the existing global load
moment matrix. -/
theorem globalPressureMassMatrixP2_eq_globalLoadMomentMatrixP2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    globalPressureMassMatrixP2 (Cell := Cell) = globalLoadMomentMatrixP2 := by
  ext x y
  rcases x with ⟨c, i⟩
  rcases y with ⟨d, j⟩
  by_cases h : c = d
  · subst h
    simp [globalPressureMassMatrixP2, globalLoadMomentMatrixP2,
      blockDiagMatrix, blockDiagRect, loadMomentMatrixP2_eq_pressureMassMatrixP2]
  · simp [globalPressureMassMatrixP2, globalLoadMomentMatrixP2,
      blockDiagMatrix, blockDiagRect, h]

/-- Cellwise action of a block-diagonal matrix on a block vector. -/
lemma blockDiagMatrix_mulVec_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] {n : ℕ} (W : Cell → Matrix (Fin n) (Fin n) ℝ)
    (v : Cell × Fin n → ℝ) (c : Cell) (i : Fin n) :
    (blockDiagMatrix W).mulVec v (c, i) =
      (W c).mulVec (fun j => v (c, j)) i := by
  simp [blockDiagMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.mem_univ]

/-- The block-diagonal `P₁` pressure mass matrix has injective `mulVec`. -/
theorem globalPressureMassMatrixP1_mulVec_injective
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    Function.Injective (globalPressureMassMatrixP1 (Cell := Cell)).mulVec := by
  intro u v huv
  funext x
  rcases x with ⟨c, i⟩
  have hcomp : pressureMassMatrixP1.mulVec (fun j => u (c, j)) =
      pressureMassMatrixP1.mulVec (fun j => v (c, j)) := by
    funext j
    have h := congrFun huv (c, j)
    rw [globalPressureMassMatrixP1,
      blockDiagMatrix_mulVec_apply, blockDiagMatrix_mulVec_apply] at h
    exact h
  have hcell := pressureMassMatrixP1_mulVec_injective hcomp
  exact congrFun hcell i

/-- The block-diagonal `P₂` pressure mass matrix has injective `mulVec`. -/
theorem globalPressureMassMatrixP2_mulVec_injective
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    Function.Injective (globalPressureMassMatrixP2 (Cell := Cell)).mulVec := by
  intro u v huv
  funext x
  rcases x with ⟨c, i⟩
  have hcomp : pressureMassMatrixP2.mulVec (fun j => u (c, j)) =
      pressureMassMatrixP2.mulVec (fun j => v (c, j)) := by
    funext j
    have h := congrFun huv (c, j)
    rw [globalPressureMassMatrixP2,
      blockDiagMatrix_mulVec_apply, blockDiagMatrix_mulVec_apply] at h
    exact h
  have hcell := pressureMassMatrixP2_mulVec_injective hcomp
  exact congrFun hcell i

lemma globalPressureMassMatrixP1_mulVecLin_injective
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    Function.Injective (globalPressureMassMatrixP1 (Cell := Cell)).mulVecLin := by
  intro x y hxy
  simp only [Matrix.mulVecLin_apply] at hxy
  exact globalPressureMassMatrixP1_mulVec_injective hxy

lemma globalPressureMassMatrixP2_mulVecLin_injective
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    Function.Injective (globalPressureMassMatrixP2 (Cell := Cell)).mulVecLin := by
  intro x y hxy
  simp only [Matrix.mulVecLin_apply] at hxy
  exact globalPressureMassMatrixP2_mulVec_injective hxy

/-- The global `P₁` pressure mass matrix as a linear equivalence on the global
coefficient space. -/
noncomputable def globalPressureMassEquivP1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] :
    (Cell × Fin 3 → ℝ) ≃ₗ[ℝ] (Cell × Fin 3 → ℝ) :=
  LinearMap.linearEquivOfInjective
    (globalPressureMassMatrixP1 (Cell := Cell)).mulVecLin
    globalPressureMassMatrixP1_mulVecLin_injective (by simp)

/-- The global `P₂` pressure mass matrix as a linear equivalence on the global
coefficient space. -/
noncomputable def globalPressureMassEquivP2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] :
    (Cell × Fin 6 → ℝ) ≃ₗ[ℝ] (Cell × Fin 6 → ℝ) :=
  LinearMap.linearEquivOfInjective
    (globalPressureMassMatrixP2 (Cell := Cell)).mulVecLin
    globalPressureMassMatrixP2_mulVecLin_injective (by simp)

@[simp]
theorem globalPressureMassEquivP1_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (c : Cell × Fin 3 → ℝ) :
    globalPressureMassEquivP1 (Cell := Cell) c =
      (globalPressureMassMatrixP1 (Cell := Cell)).mulVec c := by
  simp [globalPressureMassEquivP1]

@[simp]
theorem globalPressureMassEquivP2_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (c : Cell × Fin 6 → ℝ) :
    globalPressureMassEquivP2 (Cell := Cell) c =
      (globalPressureMassMatrixP2 (Cell := Cell)).mulVec c := by
  simp [globalPressureMassEquivP2]

/-! ## Block pressure projection coefficients -/

/-- Block-assembled `P₁` pressure projection coefficients, obtained by
inverting the global pressure mass matrix. -/
noncomputable def globalPressureProjectionCoeffP1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] :
    (Cell × Fin 3 → ℝ) →ₗ[ℝ] (Cell × Fin 3 → ℝ) :=
  (globalPressureMassEquivP1 (Cell := Cell)).symm.toLinearMap

/-- Block-assembled `P₂` pressure projection coefficients, obtained by
inverting the global pressure mass matrix. -/
noncomputable def globalPressureProjectionCoeffP2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] :
    (Cell × Fin 6 → ℝ) →ₗ[ℝ] (Cell × Fin 6 → ℝ) :=
  (globalPressureMassEquivP2 (Cell := Cell)).symm.toLinearMap

@[simp]
theorem globalPressureProjectionCoeffP1_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (b : Cell × Fin 3 → ℝ) :
    globalPressureProjectionCoeffP1 (Cell := Cell) b =
      (globalPressureMassEquivP1 (Cell := Cell)).symm b := rfl

@[simp]
theorem globalPressureProjectionCoeffP2_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (b : Cell × Fin 6 → ℝ) :
    globalPressureProjectionCoeffP2 (Cell := Cell) b =
      (globalPressureMassEquivP2 (Cell := Cell)).symm b := rfl

/-- Global normal equations for the assembled `P₁` projection coefficients. -/
theorem globalPressureMassMatrixP1_mulVec_globalPressureProjectionCoeffP1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (b : Cell × Fin 3 → ℝ) :
    (globalPressureMassMatrixP1 (Cell := Cell)).mulVec
        (globalPressureProjectionCoeffP1 (Cell := Cell) b) = b := by
  have h := (globalPressureMassEquivP1 (Cell := Cell)).apply_symm_apply b
  simpa only [globalPressureMassEquivP1_apply,
    globalPressureProjectionCoeffP1_apply] using h

/-- Global normal equations for the assembled `P₂` projection coefficients. -/
theorem globalPressureMassMatrixP2_mulVec_globalPressureProjectionCoeffP2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (b : Cell × Fin 6 → ℝ) :
    (globalPressureMassMatrixP2 (Cell := Cell)).mulVec
        (globalPressureProjectionCoeffP2 (Cell := Cell) b) = b := by
  have h := (globalPressureMassEquivP2 (Cell := Cell)).apply_symm_apply b
  simpa only [globalPressureMassEquivP2_apply,
    globalPressureProjectionCoeffP2_apply] using h

/-- Uniqueness of the assembled `P₁` projection coefficients. -/
theorem globalPressureProjectionCoeffP1_eq_of_mulVec_eq
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {b c : Cell × Fin 3 → ℝ}
    (hc : (globalPressureMassMatrixP1 (Cell := Cell)).mulVec c = b) :
    globalPressureProjectionCoeffP1 (Cell := Cell) b = c := by
  apply (globalPressureMassEquivP1 (Cell := Cell)).injective
  rw [globalPressureMassEquivP1_apply,
    globalPressureMassMatrixP1_mulVec_globalPressureProjectionCoeffP1,
    globalPressureMassEquivP1_apply, hc]

/-- Uniqueness of the assembled `P₂` projection coefficients. -/
theorem globalPressureProjectionCoeffP2_eq_of_mulVec_eq
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {b c : Cell × Fin 6 → ℝ}
    (hc : (globalPressureMassMatrixP2 (Cell := Cell)).mulVec c = b) :
    globalPressureProjectionCoeffP2 (Cell := Cell) b = c := by
  apply (globalPressureMassEquivP2 (Cell := Cell)).injective
  rw [globalPressureMassEquivP2_apply,
    globalPressureMassMatrixP2_mulVec_globalPressureProjectionCoeffP2,
    globalPressureMassEquivP2_apply, hc]

/-- The assembled `P₁` coefficients are exactly the cellwise reference
coefficients of the corresponding load blocks. -/
theorem globalPressureProjectionCoeffP1_apply_eq_cellwise
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (b : Cell × Fin 3 → ℝ) (c : Cell) (i : Fin 3) :
    globalPressureProjectionCoeffP1 (Cell := Cell) b (c, i) =
      pressureProjectionCoeffP1 (fun j : Fin 3 => b (c, j)) i := by
  have hx : pressureMassMatrixP1.mulVec
      (fun j : Fin 3 => globalPressureProjectionCoeffP1 (Cell := Cell) b (c, j)) =
      (fun j : Fin 3 => b (c, j)) := by
    funext j
    have h := congrFun
      (globalPressureMassMatrixP1_mulVec_globalPressureProjectionCoeffP1
        (Cell := Cell) b) (c, j)
    rw [globalPressureMassMatrixP1, blockDiagMatrix_mulVec_apply] at h
    exact h
  have hcoe := pressureProjectionCoeffP1_eq_of_mulVec_eq hx
  exact (congrFun hcoe i).symm

/-- The assembled `P₂` coefficients are exactly the cellwise reference
coefficients of the corresponding load blocks. -/
theorem globalPressureProjectionCoeffP2_apply_eq_cellwise
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (b : Cell × Fin 6 → ℝ) (c : Cell) (i : Fin 6) :
    globalPressureProjectionCoeffP2 (Cell := Cell) b (c, i) =
      pressureProjectionCoeffP2 (fun j : Fin 6 => b (c, j)) i := by
  have hx : pressureMassMatrixP2.mulVec
      (fun j : Fin 6 => globalPressureProjectionCoeffP2 (Cell := Cell) b (c, j)) =
      (fun j : Fin 6 => b (c, j)) := by
    funext j
    have h := congrFun
      (globalPressureMassMatrixP2_mulVec_globalPressureProjectionCoeffP2
        (Cell := Cell) b) (c, j)
    rw [globalPressureMassMatrixP2, blockDiagMatrix_mulVec_apply] at h
    exact h
  have hcoe := pressureProjectionCoeffP2_eq_of_mulVec_eq hx
  exact (congrFun hcoe i).symm

/-! ## Cellwise global pressure projection operators -/

/-- Global coefficient-to-pressure-polynomial map for `P₁`. -/
noncomputable def globalPressurePolyLinearP1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] :
    (Cell × Fin 3 → ℝ) →ₗ[ℝ] (Cell → R2PolyR) where
  toFun coeff c := pressurePolyP1 (fun i : Fin 3 => coeff (c, i))
  map_add' coeff d := by
    funext c
    simp [pressurePolyP1, add_smul, Finset.sum_add_distrib]
  map_smul' a coeff := by
    funext c
    simp [pressurePolyP1, Finset.smul_sum, smul_smul]

/-- Global coefficient-to-pressure-polynomial map for `P₂`. -/
noncomputable def globalPressurePolyLinearP2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] :
    (Cell × Fin 6 → ℝ) →ₗ[ℝ] (Cell → R2PolyR) where
  toFun coeff c := pressurePolyP2 (fun i : Fin 6 => coeff (c, i))
  map_add' coeff d := by
    funext c
    simp [pressurePolyP2, add_smul, Finset.sum_add_distrib]
  map_smul' a coeff := by
    funext c
    simp [pressurePolyP2, Finset.smul_sum, smul_smul]

@[simp]
theorem globalPressurePolyLinearP1_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (coeff : Cell × Fin 3 → ℝ) (c : Cell) :
    globalPressurePolyLinearP1 (Cell := Cell) coeff c =
      pressurePolyP1 (fun i : Fin 3 => coeff (c, i)) := rfl

@[simp]
theorem globalPressurePolyLinearP2_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (coeff : Cell × Fin 6 → ℝ) (c : Cell) :
    globalPressurePolyLinearP2 (Cell := Cell) coeff c =
      pressurePolyP2 (fun i : Fin 6 => coeff (c, i)) := rfl

/-- `P₁` pressure projection of an arbitrary global load vector, as a linear
map into cellwise pressure polynomials. -/
noncomputable def globalPressureProjectionOfLoadP1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] :
    (Cell × Fin 3 → ℝ) →ₗ[ℝ] (Cell → R2PolyR) :=
  (globalPressurePolyLinearP1 (Cell := Cell)).comp
    (globalPressureProjectionCoeffP1 (Cell := Cell))

/-- `P₂` pressure projection of an arbitrary global load vector, as a linear
map into cellwise pressure polynomials. -/
noncomputable def globalPressureProjectionOfLoadP2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] :
    (Cell × Fin 6 → ℝ) →ₗ[ℝ] (Cell → R2PolyR) :=
  (globalPressurePolyLinearP2 (Cell := Cell)).comp
    (globalPressureProjectionCoeffP2 (Cell := Cell))

@[simp]
theorem globalPressureProjectionOfLoadP1_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (b : Cell × Fin 3 → ℝ) :
    globalPressureProjectionOfLoadP1 (Cell := Cell) b =
      fun c => pressurePolyP1
        (fun i : Fin 3 => globalPressureProjectionCoeffP1 (Cell := Cell) b (c, i)) := rfl

@[simp]
theorem globalPressureProjectionOfLoadP2_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (b : Cell × Fin 6 → ℝ) :
    globalPressureProjectionOfLoadP2 (Cell := Cell) b =
      fun c => pressurePolyP2
        (fun i : Fin 6 => globalPressureProjectionCoeffP2 (Cell := Cell) b (c, i)) := rfl

/-- Cellwise global `P₁` pressure projection operator on assembled source
data: cell `c` is projected by the reference-cell `P₁` projection. -/
noncomputable def globalPressureProjectionP1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] :
    (Cell → R2PolyR) →ₗ[ℝ] (Cell → R2PolyR) :=
  (globalPressureProjectionOfLoadP1 (Cell := Cell)).comp
    (globalLoadFunctionalP1 (Cell := Cell))

/-- Cellwise global `P₂` pressure projection operator on assembled source
data: cell `c` is projected by the reference-cell `P₂` projection. -/
noncomputable def globalPressureProjectionP2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] :
    (Cell → R2PolyR) →ₗ[ℝ] (Cell → R2PolyR) :=
  (globalPressureProjectionOfLoadP2 (Cell := Cell)).comp
    (globalLoadFunctionalP2 (Cell := Cell))

theorem globalPressureProjectionP1_eq_cellwise {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (f : Cell → R2PolyR) :
    globalPressureProjectionP1 (Cell := Cell) f =
      fun c => pressureProjectionP1 (f c) := by
  funext c
  show pressurePolyP1 (fun i : Fin 3 =>
      globalPressureProjectionCoeffP1 (Cell := Cell)
        (globalLoadVectorP1 f) (c, i)) =
    pressureProjectionP1 (f c)
  rw [pressureProjectionP1_apply]
  congr 1
  funext i
  rw [globalPressureProjectionCoeffP1_apply_eq_cellwise]
  rfl

theorem globalPressureProjectionP2_eq_cellwise {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (f : Cell → R2PolyR) :
    globalPressureProjectionP2 (Cell := Cell) f =
      fun c => pressureProjectionP2 (f c) := by
  funext c
  show pressurePolyP2 (fun i : Fin 6 =>
      globalPressureProjectionCoeffP2 (Cell := Cell)
        (globalLoadVectorP2 f) (c, i)) =
    pressureProjectionP2 (f c)
  rw [pressureProjectionP2_apply]
  congr 1
  funext i
  rw [globalPressureProjectionCoeffP2_apply_eq_cellwise]
  rfl

@[simp]
theorem globalPressureProjectionP1_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (f : Cell → R2PolyR) :
    globalPressureProjectionP1 (Cell := Cell) f =
      fun c => pressureProjectionP1 (f c) :=
  globalPressureProjectionP1_eq_cellwise f

@[simp]
theorem globalPressureProjectionP2_apply {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (f : Cell → R2PolyR) :
    globalPressureProjectionP2 (Cell := Cell) f =
      fun c => pressureProjectionP2 (f c) :=
  globalPressureProjectionP2_eq_cellwise f

/-! ## Global normal and Galerkin equations relative to load/mass blocks -/

/-- The global `P₁` projection has the same global load vector as the data. -/
theorem globalLoadVectorP1_globalPressureProjectionP1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] (f : Cell → R2PolyR) :
    globalLoadVectorP1 (globalPressureProjectionP1 (Cell := Cell) f) =
      globalLoadVectorP1 f := by
  funext x
  rcases x with ⟨c, i⟩
  rw [globalLoadVectorP1_apply, globalPressureProjectionP1_apply]
  exact congrFun (loadVectorP1_pressureProjectionP1 (f c)) i

/-- The global `P₂` projection has the same global load vector as the data. -/
theorem globalLoadVectorP2_globalPressureProjectionP2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] (f : Cell → R2PolyR) :
    globalLoadVectorP2 (globalPressureProjectionP2 (Cell := Cell) f) =
      globalLoadVectorP2 f := by
  funext x
  rcases x with ⟨c, i⟩
  rw [globalLoadVectorP2_apply, globalPressureProjectionP2_apply]
  exact congrFun (loadVectorP2_pressureProjectionP2 (f c)) i

/-- Global normal equations for the `P₁` projection of assembled data. -/
theorem globalPressureProjectionP1_normalEquations
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] (f : Cell → R2PolyR) :
    (globalPressureMassMatrixP1 (Cell := Cell)).mulVec
        (globalPressureProjectionCoeffP1 (Cell := Cell)
          (globalLoadVectorP1 f)) =
      globalLoadVectorP1 f :=
  globalPressureMassMatrixP1_mulVec_globalPressureProjectionCoeffP1
    (Cell := Cell) (globalLoadVectorP1 f)

/-- Global normal equations for the `P₂` projection of assembled data. -/
theorem globalPressureProjectionP2_normalEquations
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] (f : Cell → R2PolyR) :
    (globalPressureMassMatrixP2 (Cell := Cell)).mulVec
        (globalPressureProjectionCoeffP2 (Cell := Cell)
          (globalLoadVectorP2 f)) =
      globalLoadVectorP2 f :=
  globalPressureMassMatrixP2_mulVec_globalPressureProjectionCoeffP2
    (Cell := Cell) (globalLoadVectorP2 f)

/-- Cellwise normal equations for the assembled `P₁` projection against the
reference-cell load and mass blocks. -/
theorem globalPressureProjectionP1_cell_normalEquations
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) :
    pressureMassMatrixP1.mulVec
        (fun i : Fin 3 => globalPressureProjectionCoeffP1 (Cell := Cell)
          (globalLoadVectorP1 f) (c, i)) =
      loadVectorP1 (f c) := by
  funext i
  have h := congrFun
    (globalPressureMassMatrixP1_mulVec_globalPressureProjectionCoeffP1
      (Cell := Cell) (globalLoadVectorP1 f)) (c, i)
  rw [globalPressureMassMatrixP1, blockDiagMatrix_mulVec_apply] at h
  exact h

/-- Cellwise normal equations for the assembled `P₂` projection against the
reference-cell load and mass blocks. -/
theorem globalPressureProjectionP2_cell_normalEquations
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) :
    pressureMassMatrixP2.mulVec
        (fun i : Fin 6 => globalPressureProjectionCoeffP2 (Cell := Cell)
          (globalLoadVectorP2 f) (c, i)) =
      loadVectorP2 (f c) := by
  funext i
  have h := congrFun
    (globalPressureMassMatrixP2_mulVec_globalPressureProjectionCoeffP2
      (Cell := Cell) (globalLoadVectorP2 f)) (c, i)
  rw [globalPressureMassMatrixP2, blockDiagMatrix_mulVec_apply] at h
  exact h

/-- Global `P₁` load-pairing Galerkin equation in dot-product form. -/
theorem dotProduct_globalLoadVectorP1_globalPressureProjectionP1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 3 → ℝ) :
    dotProduct (globalLoadVectorP1
        (globalPressureProjectionP1 (Cell := Cell) f)) u =
      dotProduct (globalLoadVectorP1 f) u := by
  rw [globalLoadVectorP1_globalPressureProjectionP1]

/-- Global `P₂` load-pairing Galerkin equation in dot-product form. -/
theorem dotProduct_globalLoadVectorP2_globalPressureProjectionP2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 6 → ℝ) :
    dotProduct (globalLoadVectorP2
        (globalPressureProjectionP2 (Cell := Cell) f)) u =
      dotProduct (globalLoadVectorP2 f) u := by
  rw [globalLoadVectorP2_globalPressureProjectionP2]

/-! ## Symbolic `triIntegralR` Galerkin equations and orthogonality -/

/-- Pointwise `P₁` Galerkin equation for the global projection in the symbolic
reference pairing `triIntegralR`. -/
theorem triIntegralR_globalPressureProjectionP1_mul_pressureBasisP1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (j : Fin 3) :
    triIntegralR
        (globalPressureProjectionP1 (Cell := Cell) f c * pressureBasisP1 j) =
      triIntegralR (f c * pressureBasisP1 j) := by
  simp only [globalPressureProjectionP1_apply]
  exact triIntegralR_pressureProjectionP1_mul_pressureBasisP1 (f c) j

/-- Pointwise `P₂` Galerkin equation for the global projection in the symbolic
reference pairing `triIntegralR`. -/
theorem triIntegralR_globalPressureProjectionP2_mul_pressureBasisP2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (j : Fin 6) :
    triIntegralR
        (globalPressureProjectionP2 (Cell := Cell) f c * pressureBasisP2 j) =
      triIntegralR (f c * pressureBasisP2 j) := by
  simp only [globalPressureProjectionP2_apply]
  exact triIntegralR_pressureProjectionP2_mul_pressureBasisP2 (f c) j

/-- Summed `P₁` Galerkin equation against block pressure multipliers in the
symbolic reference pairing `triIntegralR`. -/
theorem triIntegralR_globalPressureProjectionP1_galerkin
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 3 → ℝ) :
    (∑ c : Cell, triIntegralR
        (globalPressureProjectionP1 (Cell := Cell) f c *
          pressurePolyP1 (fun i => u (c, i)))) =
      ∑ c : Cell, triIntegralR
        (f c * pressurePolyP1 (fun i => u (c, i))) := by
  calc
    ∑ c : Cell, triIntegralR
        (globalPressureProjectionP1 (Cell := Cell) f c *
          pressurePolyP1 (fun i => u (c, i)))
        = dotProduct (globalLoadVectorP1
            (globalPressureProjectionP1 (Cell := Cell) f)) u :=
          (globalLoadVectorP1_dot_pressurePoly
            (globalPressureProjectionP1 (Cell := Cell) f) u).symm
    _ = dotProduct (globalLoadVectorP1 f) u := by
          rw [globalLoadVectorP1_globalPressureProjectionP1]
    _ = ∑ c : Cell, triIntegralR
        (f c * pressurePolyP1 (fun i => u (c, i))) :=
          globalLoadVectorP1_dot_pressurePoly f u

/-- Summed `P₂` Galerkin equation against block pressure multipliers in the
symbolic reference pairing `triIntegralR`. -/
theorem triIntegralR_globalPressureProjectionP2_galerkin
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 6 → ℝ) :
    (∑ c : Cell, triIntegralR
        (globalPressureProjectionP2 (Cell := Cell) f c *
          pressurePolyP2 (fun i => u (c, i)))) =
      ∑ c : Cell, triIntegralR
        (f c * pressurePolyP2 (fun i => u (c, i))) := by
  calc
    ∑ c : Cell, triIntegralR
        (globalPressureProjectionP2 (Cell := Cell) f c *
          pressurePolyP2 (fun i => u (c, i)))
        = dotProduct (globalLoadVectorP2
            (globalPressureProjectionP2 (Cell := Cell) f)) u :=
          (globalLoadVectorP2_dot_pressurePoly
            (globalPressureProjectionP2 (Cell := Cell) f) u).symm
    _ = dotProduct (globalLoadVectorP2 f) u := by
          rw [globalLoadVectorP2_globalPressureProjectionP2]
    _ = ∑ c : Cell, triIntegralR
        (f c * pressurePolyP2 (fun i => u (c, i))) :=
          globalLoadVectorP2_dot_pressurePoly f u

/-- Cellwise `P₁` Galerkin orthogonality in the symbolic reference pairing. -/
theorem triIntegralR_globalPressureProjectionP1_orthogonal
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (d : Fin 3 → ℝ) :
    triIntegralR
        ((globalPressureProjectionP1 (Cell := Cell) f c - f c) *
          pressurePolyP1 d) = 0 := by
  simp only [globalPressureProjectionP1_apply]
  exact pressureProjectionP1_orthogonal (f c) d

/-- Cellwise `P₂` Galerkin orthogonality in the symbolic reference pairing. -/
theorem triIntegralR_globalPressureProjectionP2_orthogonal
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (d : Fin 6 → ℝ) :
    triIntegralR
        ((globalPressureProjectionP2 (Cell := Cell) f c - f c) *
          pressurePolyP2 d) = 0 := by
  simp only [globalPressureProjectionP2_apply]
  exact pressureProjectionP2_orthogonal (f c) d

/-- Summed `P₁` Galerkin orthogonality against block pressure multipliers in
the symbolic reference pairing. -/
theorem triIntegralR_globalPressureProjectionP1_orthogonal_sum
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 3 → ℝ) :
    (∑ c : Cell, triIntegralR
        ((globalPressureProjectionP1 (Cell := Cell) f c - f c) *
          pressurePolyP1 (fun i => u (c, i)))) = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  exact triIntegralR_globalPressureProjectionP1_orthogonal f c
    (fun i => u (c, i))

/-- Summed `P₂` Galerkin orthogonality against block pressure multipliers in
the symbolic reference pairing. -/
theorem triIntegralR_globalPressureProjectionP2_orthogonal_sum
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 6 → ℝ) :
    (∑ c : Cell, triIntegralR
        ((globalPressureProjectionP2 (Cell := Cell) f c - f c) *
          pressurePolyP2 (fun i => u (c, i)))) = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  exact triIntegralR_globalPressureProjectionP2_orthogonal f c
    (fun i => u (c, i))

/-- Dot-product form of global `P₁` orthogonality relative to the global load
block. -/
theorem dotProduct_globalLoadVectorP1_globalPressureProjectionP1_sub
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 3 → ℝ) :
    dotProduct (globalLoadVectorP1
        (fun c => globalPressureProjectionP1 (Cell := Cell) f c - f c)) u = 0 := by
  have hsub : globalLoadVectorP1
        (fun c => globalPressureProjectionP1 (Cell := Cell) f c - f c) =
      globalLoadVectorP1 (globalPressureProjectionP1 (Cell := Cell) f) -
        globalLoadVectorP1 f := by
    funext x
    rcases x with ⟨c, i⟩
    have hcell := congrFun (map_sub loadFunctionalP1
      (globalPressureProjectionP1 (Cell := Cell) f c) (f c)) i
    simpa [globalLoadVectorP1, loadFunctionalP1, Pi.sub_apply] using hcell
  rw [hsub, globalLoadVectorP1_globalPressureProjectionP1, sub_self]
  simp

/-- Dot-product form of global `P₂` orthogonality relative to the global load
block. -/
theorem dotProduct_globalLoadVectorP2_globalPressureProjectionP2_sub
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 6 → ℝ) :
    dotProduct (globalLoadVectorP2
        (fun c => globalPressureProjectionP2 (Cell := Cell) f c - f c)) u = 0 := by
  have hsub : globalLoadVectorP2
        (fun c => globalPressureProjectionP2 (Cell := Cell) f c - f c) =
      globalLoadVectorP2 (globalPressureProjectionP2 (Cell := Cell) f) -
        globalLoadVectorP2 f := by
    funext x
    rcases x with ⟨c, i⟩
    have hcell := congrFun (map_sub loadFunctionalP2
      (globalPressureProjectionP2 (Cell := Cell) f c) (f c)) i
    simpa [globalLoadVectorP2, loadFunctionalP2, Pi.sub_apply] using hcell
  rw [hsub, globalLoadVectorP2_globalPressureProjectionP2, sub_self]
  simp

/-! ## Actual Lebesgue `L²` Galerkin equations and orthogonality

The pairings below use `referenceL2Pairing`, the actual two-dimensional
Lebesgue integral over the reference triangle, and are the direct transfers
through `referenceL2Pairing_eq_triIntegralR`. -/

/-- Pointwise `P₁` Galerkin equation in the actual reference-triangle `L²`
pairing. -/
theorem referenceL2Pairing_globalPressureProjectionP1_mul_pressureBasisP1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (j : Fin 3) :
    referenceL2Pairing
        (globalPressureProjectionP1 (Cell := Cell) f c) (pressureBasisP1 j) =
      referenceL2Pairing (f c) (pressureBasisP1 j) := by
  simp only [globalPressureProjectionP1_apply]
  exact referenceL2Pairing_pressureProjectionP1_mul_pressureBasisP1 (f c) j

/-- Pointwise `P₂` Galerkin equation in the actual reference-triangle `L²`
pairing. -/
theorem referenceL2Pairing_globalPressureProjectionP2_mul_pressureBasisP2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (j : Fin 6) :
    referenceL2Pairing
        (globalPressureProjectionP2 (Cell := Cell) f c) (pressureBasisP2 j) =
      referenceL2Pairing (f c) (pressureBasisP2 j) := by
  simp only [globalPressureProjectionP2_apply]
  exact referenceL2Pairing_pressureProjectionP2_mul_pressureBasisP2 (f c) j

/-- Summed `P₁` Galerkin equation against block pressure multipliers in the
actual reference-triangle `L²` pairing. -/
theorem referenceL2Pairing_globalPressureProjectionP1_galerkin
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 3 → ℝ) :
    (∑ c : Cell, referenceL2Pairing
        (globalPressureProjectionP1 (Cell := Cell) f c)
        (pressurePolyP1 (fun i => u (c, i)))) =
      ∑ c : Cell, referenceL2Pairing (f c)
        (pressurePolyP1 (fun i => u (c, i))) := by
  apply Finset.sum_congr rfl
  intro c _
  simp only [globalPressureProjectionP1_apply]
  exact referenceL2Pairing_pressureProjectionP1_pressurePolyP1 (f c)
    (fun i => u (c, i))

/-- Summed `P₂` Galerkin equation against block pressure multipliers in the
actual reference-triangle `L²` pairing. -/
theorem referenceL2Pairing_globalPressureProjectionP2_galerkin
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 6 → ℝ) :
    (∑ c : Cell, referenceL2Pairing
        (globalPressureProjectionP2 (Cell := Cell) f c)
        (pressurePolyP2 (fun i => u (c, i)))) =
      ∑ c : Cell, referenceL2Pairing (f c)
        (pressurePolyP2 (fun i => u (c, i))) := by
  apply Finset.sum_congr rfl
  intro c _
  simp only [globalPressureProjectionP2_apply]
  exact referenceL2Pairing_pressureProjectionP2_pressurePolyP2 (f c)
    (fun i => u (c, i))

/-- Cellwise `P₁` Galerkin orthogonality in the actual reference-triangle `L²`
pairing. -/
theorem referenceL2Pairing_globalPressureProjectionP1_orthogonal
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (d : Fin 3 → ℝ) :
    referenceL2Pairing
        (globalPressureProjectionP1 (Cell := Cell) f c - f c)
        (pressurePolyP1 d) = 0 := by
  simp only [globalPressureProjectionP1_apply]
  exact referenceL2Pairing_pressureProjectionP1_orthogonal (f c) d

/-- Cellwise `P₂` Galerkin orthogonality in the actual reference-triangle `L²`
pairing. -/
theorem referenceL2Pairing_globalPressureProjectionP2_orthogonal
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (d : Fin 6 → ℝ) :
    referenceL2Pairing
        (globalPressureProjectionP2 (Cell := Cell) f c - f c)
        (pressurePolyP2 d) = 0 := by
  simp only [globalPressureProjectionP2_apply]
  exact referenceL2Pairing_pressureProjectionP2_orthogonal (f c) d

/-- Summed `P₁` Galerkin orthogonality against block pressure multipliers in
the actual reference-triangle `L²` pairing. -/
theorem referenceL2Pairing_globalPressureProjectionP1_orthogonal_sum
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 3 → ℝ) :
    (∑ c : Cell, referenceL2Pairing
        (globalPressureProjectionP1 (Cell := Cell) f c - f c)
        (pressurePolyP1 (fun i => u (c, i)))) = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  exact referenceL2Pairing_globalPressureProjectionP1_orthogonal f c
    (fun i => u (c, i))

/-- Summed `P₂` Galerkin orthogonality against block pressure multipliers in
the actual reference-triangle `L²` pairing. -/
theorem referenceL2Pairing_globalPressureProjectionP2_orthogonal_sum
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 6 → ℝ) :
    (∑ c : Cell, referenceL2Pairing
        (globalPressureProjectionP2 (Cell := Cell) f c - f c)
        (pressurePolyP2 (fun i => u (c, i)))) = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  exact referenceL2Pairing_globalPressureProjectionP2_orthogonal f c
    (fun i => u (c, i))

/-! ## Linearity and idempotence -/

theorem globalPressureProjectionCoeffP1_add
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (b d : Cell × Fin 3 → ℝ) :
    globalPressureProjectionCoeffP1 (Cell := Cell) (b + d) =
      globalPressureProjectionCoeffP1 (Cell := Cell) b +
        globalPressureProjectionCoeffP1 (Cell := Cell) d :=
  map_add (globalPressureProjectionCoeffP1 (Cell := Cell)) b d

theorem globalPressureProjectionCoeffP1_smul
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (b : Cell × Fin 3 → ℝ) :
    globalPressureProjectionCoeffP1 (Cell := Cell) (a • b) =
      a • globalPressureProjectionCoeffP1 (Cell := Cell) b :=
  map_smul (globalPressureProjectionCoeffP1 (Cell := Cell)) a b

theorem globalPressureProjectionCoeffP2_add
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (b d : Cell × Fin 6 → ℝ) :
    globalPressureProjectionCoeffP2 (Cell := Cell) (b + d) =
      globalPressureProjectionCoeffP2 (Cell := Cell) b +
        globalPressureProjectionCoeffP2 (Cell := Cell) d :=
  map_add (globalPressureProjectionCoeffP2 (Cell := Cell)) b d

theorem globalPressureProjectionCoeffP2_smul
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (b : Cell × Fin 6 → ℝ) :
    globalPressureProjectionCoeffP2 (Cell := Cell) (a • b) =
      a • globalPressureProjectionCoeffP2 (Cell := Cell) b :=
  map_smul (globalPressureProjectionCoeffP2 (Cell := Cell)) a b

theorem globalPressureProjectionP1_add
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f g : Cell → R2PolyR) :
    globalPressureProjectionP1 (Cell := Cell) (f + g) =
      globalPressureProjectionP1 (Cell := Cell) f +
        globalPressureProjectionP1 (Cell := Cell) g :=
  map_add (globalPressureProjectionP1 (Cell := Cell)) f g

theorem globalPressureProjectionP1_smul
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (f : Cell → R2PolyR) :
    globalPressureProjectionP1 (Cell := Cell) (a • f) =
      a • globalPressureProjectionP1 (Cell := Cell) f :=
  map_smul (globalPressureProjectionP1 (Cell := Cell)) a f

theorem globalPressureProjectionP1_zero
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    globalPressureProjectionP1 (Cell := Cell) 0 = 0 :=
  map_zero (globalPressureProjectionP1 (Cell := Cell))

theorem globalPressureProjectionP2_add
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f g : Cell → R2PolyR) :
    globalPressureProjectionP2 (Cell := Cell) (f + g) =
      globalPressureProjectionP2 (Cell := Cell) f +
        globalPressureProjectionP2 (Cell := Cell) g :=
  map_add (globalPressureProjectionP2 (Cell := Cell)) f g

theorem globalPressureProjectionP2_smul
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (f : Cell → R2PolyR) :
    globalPressureProjectionP2 (Cell := Cell) (a • f) =
      a • globalPressureProjectionP2 (Cell := Cell) f :=
  map_smul (globalPressureProjectionP2 (Cell := Cell)) a f

theorem globalPressureProjectionP2_zero
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    globalPressureProjectionP2 (Cell := Cell) 0 = 0 :=
  map_zero (globalPressureProjectionP2 (Cell := Cell))

/-- The global `P₁` projection is idempotent on all polynomial data. -/
theorem globalPressureProjectionP1_idem
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] (f : Cell → R2PolyR) :
    globalPressureProjectionP1 (Cell := Cell)
        (globalPressureProjectionP1 (Cell := Cell) f) =
      globalPressureProjectionP1 (Cell := Cell) f := by
  funext c
  simp only [globalPressureProjectionP1_apply]
  have h := pressureProjectionP1_apply (f c)
  rw [h, pressureProjectionP1_idem]

/-- The global `P₂` projection is idempotent on all polynomial data. -/
theorem globalPressureProjectionP2_idem
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] (f : Cell → R2PolyR) :
    globalPressureProjectionP2 (Cell := Cell)
        (globalPressureProjectionP2 (Cell := Cell) f) =
      globalPressureProjectionP2 (Cell := Cell) f := by
  funext c
  simp only [globalPressureProjectionP2_apply]
  have h := pressureProjectionP2_apply (f c)
  rw [h, pressureProjectionP2_idem]

/-- The global `P₁` projection fixes global cellwise `P₁` pressure data. -/
theorem globalPressureProjectionP1_idem_on_pressureSpace
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (coeff : Cell × Fin 3 → ℝ) :
    globalPressureProjectionP1 (Cell := Cell)
        (fun c => pressurePolyP1 (fun i => coeff (c, i))) =
      fun c => pressurePolyP1 (fun i => coeff (c, i)) := by
  funext c
  simp only [globalPressureProjectionP1_apply]
  exact pressureProjectionP1_idem (fun i => coeff (c, i))

/-- The global `P₂` projection fixes global cellwise `P₂` pressure data. -/
theorem globalPressureProjectionP2_idem_on_pressureSpace
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (coeff : Cell × Fin 6 → ℝ) :
    globalPressureProjectionP2 (Cell := Cell)
        (fun c => pressurePolyP2 (fun i => coeff (c, i))) =
      fun c => pressurePolyP2 (fun i => coeff (c, i)) := by
  funext c
  simp only [globalPressureProjectionP2_apply]
  exact pressureProjectionP2_idem (fun i => coeff (c, i))

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.globalPressureMassMatrixP1
#print axioms HOFVM.PFRTTri.globalPressureMassMatrixP2
#print axioms HOFVM.PFRTTri.globalPressureMassMatrixP1_eq_globalLoadMomentMatrixP1
#print axioms HOFVM.PFRTTri.globalPressureMassMatrixP2_eq_globalLoadMomentMatrixP2
#print axioms HOFVM.PFRTTri.blockDiagMatrix_mulVec_apply
#print axioms HOFVM.PFRTTri.globalPressureMassMatrixP1_mulVec_injective
#print axioms HOFVM.PFRTTri.globalPressureMassMatrixP2_mulVec_injective
#print axioms HOFVM.PFRTTri.globalPressureMassEquivP1
#print axioms HOFVM.PFRTTri.globalPressureMassEquivP2
#print axioms HOFVM.PFRTTri.globalPressureProjectionCoeffP1
#print axioms HOFVM.PFRTTri.globalPressureProjectionCoeffP2
#print axioms HOFVM.PFRTTri.globalPressureMassMatrixP1_mulVec_globalPressureProjectionCoeffP1
#print axioms HOFVM.PFRTTri.globalPressureMassMatrixP2_mulVec_globalPressureProjectionCoeffP2
#print axioms HOFVM.PFRTTri.globalPressureProjectionCoeffP1_eq_of_mulVec_eq
#print axioms HOFVM.PFRTTri.globalPressureProjectionCoeffP2_eq_of_mulVec_eq
#print axioms HOFVM.PFRTTri.globalPressureProjectionCoeffP1_apply_eq_cellwise
#print axioms HOFVM.PFRTTri.globalPressureProjectionCoeffP2_apply_eq_cellwise
#print axioms HOFVM.PFRTTri.globalPressurePolyLinearP1
#print axioms HOFVM.PFRTTri.globalPressurePolyLinearP2
#print axioms HOFVM.PFRTTri.globalPressureProjectionOfLoadP1
#print axioms HOFVM.PFRTTri.globalPressureProjectionOfLoadP2
#print axioms HOFVM.PFRTTri.globalPressureProjectionP1
#print axioms HOFVM.PFRTTri.globalPressureProjectionP2
#print axioms HOFVM.PFRTTri.globalPressureProjectionP1_eq_cellwise
#print axioms HOFVM.PFRTTri.globalPressureProjectionP2_eq_cellwise
#print axioms HOFVM.PFRTTri.globalPressureProjectionP1_apply
#print axioms HOFVM.PFRTTri.globalPressureProjectionP2_apply
#print axioms HOFVM.PFRTTri.globalLoadVectorP1_globalPressureProjectionP1
#print axioms HOFVM.PFRTTri.globalLoadVectorP2_globalPressureProjectionP2
#print axioms HOFVM.PFRTTri.globalPressureProjectionP1_normalEquations
#print axioms HOFVM.PFRTTri.globalPressureProjectionP2_normalEquations
#print axioms HOFVM.PFRTTri.globalPressureProjectionP1_cell_normalEquations
#print axioms HOFVM.PFRTTri.globalPressureProjectionP2_cell_normalEquations
#print axioms HOFVM.PFRTTri.dotProduct_globalLoadVectorP1_globalPressureProjectionP1
#print axioms HOFVM.PFRTTri.dotProduct_globalLoadVectorP2_globalPressureProjectionP2
#print axioms HOFVM.PFRTTri.triIntegralR_globalPressureProjectionP1_mul_pressureBasisP1
#print axioms HOFVM.PFRTTri.triIntegralR_globalPressureProjectionP2_mul_pressureBasisP2
#print axioms HOFVM.PFRTTri.triIntegralR_globalPressureProjectionP1_galerkin
#print axioms HOFVM.PFRTTri.triIntegralR_globalPressureProjectionP2_galerkin
#print axioms HOFVM.PFRTTri.triIntegralR_globalPressureProjectionP1_orthogonal
#print axioms HOFVM.PFRTTri.triIntegralR_globalPressureProjectionP2_orthogonal
#print axioms HOFVM.PFRTTri.triIntegralR_globalPressureProjectionP1_orthogonal_sum
#print axioms HOFVM.PFRTTri.triIntegralR_globalPressureProjectionP2_orthogonal_sum
#print axioms HOFVM.PFRTTri.dotProduct_globalLoadVectorP1_globalPressureProjectionP1_sub
#print axioms HOFVM.PFRTTri.dotProduct_globalLoadVectorP2_globalPressureProjectionP2_sub
#print axioms HOFVM.PFRTTri.referenceL2Pairing_globalPressureProjectionP1_mul_pressureBasisP1
#print axioms HOFVM.PFRTTri.referenceL2Pairing_globalPressureProjectionP2_mul_pressureBasisP2
#print axioms HOFVM.PFRTTri.referenceL2Pairing_globalPressureProjectionP1_galerkin
#print axioms HOFVM.PFRTTri.referenceL2Pairing_globalPressureProjectionP2_galerkin
#print axioms HOFVM.PFRTTri.referenceL2Pairing_globalPressureProjectionP1_orthogonal
#print axioms HOFVM.PFRTTri.referenceL2Pairing_globalPressureProjectionP2_orthogonal
#print axioms HOFVM.PFRTTri.referenceL2Pairing_globalPressureProjectionP1_orthogonal_sum
#print axioms HOFVM.PFRTTri.referenceL2Pairing_globalPressureProjectionP2_orthogonal_sum
#print axioms HOFVM.PFRTTri.globalPressureProjectionCoeffP1_add
#print axioms HOFVM.PFRTTri.globalPressureProjectionCoeffP1_smul
#print axioms HOFVM.PFRTTri.globalPressureProjectionCoeffP2_add
#print axioms HOFVM.PFRTTri.globalPressureProjectionCoeffP2_smul
#print axioms HOFVM.PFRTTri.globalPressureProjectionP1_add
#print axioms HOFVM.PFRTTri.globalPressureProjectionP1_smul
#print axioms HOFVM.PFRTTri.globalPressureProjectionP1_zero
#print axioms HOFVM.PFRTTri.globalPressureProjectionP2_add
#print axioms HOFVM.PFRTTri.globalPressureProjectionP2_smul
#print axioms HOFVM.PFRTTri.globalPressureProjectionP2_zero
#print axioms HOFVM.PFRTTri.globalPressureProjectionP1_idem
#print axioms HOFVM.PFRTTri.globalPressureProjectionP2_idem
#print axioms HOFVM.PFRTTri.globalPressureProjectionP1_idem_on_pressureSpace
#print axioms HOFVM.PFRTTri.globalPressureProjectionP2_idem_on_pressureSpace
