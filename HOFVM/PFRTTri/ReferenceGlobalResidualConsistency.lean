/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDivergenceConsistency
import HOFVM.PFRTTri.ReferenceGlobalLoadAssembly
import HOFVM.PFRTTri.ReferencePressureProjection
import HOFVM.PFRTTri.ReferenceInterpolationResidual
import HOFVM.PFRTTri.ReferenceGlobalPressureProjection

/-!
# Global cell-summed weak-divergence / load residual consistency interface

`ReferenceDivergenceConsistency.lean` isolates the reference-cell
weak-divergence, interpolation-defect and weak-divergence/load residuals for the
mixed `RT_1`/`P_1` and `RT_2`/`P_2` schemes.  `ReferenceGlobalLoadAssembly.lean`
assembles the cellwise pressure load vectors into global load vectors, block
load moment matrices, and the block-diagonal weak constraints, without touching
the continuity/boundary coupling.

This file closes the algebraic gap between the two: for a finite cell type
`Cell` it assembles the *cellwise* weak-constraint and load moment formulas into
global cell-summed residual vectors and proves their exact algebraic forms.

## What is proved

For `RT_1`/`P_1` (and verbatim with `RT_2`/`P_2` in the second half):

* `globalWeakDivergenceMomentRT1 u`: the global weak-divergence moment vector,
  assembled blockwise as
  `blockDiagRect (fun _ => weakConstraintMatrixRT1ᵀ) *ᵥ u`, where
  `u : Cell × Fin 8 → ℝ` is global flux coefficient data.  Cellwise it is the
  sum of the three pressure test moments of the interpolated divergence;
* `globalWeakDivergenceLoadResidualRT1 u f`: the global cell-summed
  weak-divergence/load residual `M_glob *ᵥ u + globalLoadVectorP1 f`, with the
  cellwise integral formula
  `∫_T div(I_h q) χ_j + ∫_T f χ_j` and the cellwise matrix formula
  `∫_T div(I_h q) χ_j` in terms of `weakConstraintMatrixRT1ᵀ`;
* the global projected algebraic formula
  ```
  globalWeakDivergenceLoadResidualRT1 u f =
    globalLoadMomentMatrixP1.mulVec
      (((blockDiagRect (fun _ => constraintMatrixRT1))ᵀ.mulVec u) +
        globalPressureProjectionCoeffP1 (globalLoadVectorP1 f))
  ```
  expressing the residual through the global load moment block,
  the global constraint block, the global load vector and the global
  pressure projection coefficients of `ReferenceGlobalLoadAssembly.lean` /
  `ReferenceGlobalPressureProjection.lean`;
* linearity in the flux coefficients and in the cellwise load, as well as the
  induced linear map
  `globalWeakDivergenceLoadResidualRT1Functional`;
* the same statements for interpolation data `q : Cell → VecPolyR` through the
  cellwise interpolant coefficients `rt1FluxInterpCoeff` (including linearity of
  the interpolation coefficients themselves), with cellwise component formula
  `rt1WeakDivergenceLoadResidual (q c) (f c) j`;
* `globalInterpolationDivergenceResidualRT1 q`: the global interpolation
  weak-divergence defect `∫_T div(I_h q) χ - ∫_T div(q) χ`.  It **vanishes
  cellwise on the global `RT_1` span** (flux coefficients `u` on each cell),
  and the global weak-divergence/load residual vanishes cellwise when the flux
  lies in the cellwise `RT_1` span and the load cancels it,
  `f c = - div(q c)` (equivalently when the load moments cancel the divergence
  moments).

## Remaining analytic obligations (explicitly not proved)

The file ends with predicates recording, without assuming or proving them, the
two analytic inputs that the algebra above does **not** supply:

* `GlobalRT1WeakDivergenceLoadConsistencyBound` /
  `GlobalRT2WeakDivergenceLoadConsistencyBound`: the `ℓ¹` norm of the global
  residual is `O(h^k)` with a mesh-size independent constant;
* `MeshUniformMixedStability` (imported from
  `ReferenceDivergenceConsistency.lean`): mesh-uniform stability of the global
  mixed KKT operator on the actual assembled space (including boundary and
  continuity rows), packaged with the residual bound in
  `GlobalMixedConsistencyStabilityObligations`.

No theorem in this file asserts either analytic obligation, and the
cell-summed identities here are purely algebraic.  In particular this file does
not prove a convergence-order theorem, a global physical-mesh error estimate,
the boundary/continuity coupling of the fully coupled KKT system, or
mesh-uniform stability.
-/

namespace HOFVM.PFRTTri

open Matrix MvPolynomial
open scoped BigOperators

/-! ## Block-assembled matrix helpers -/

/-- Cellwise action of a block-diagonal rectangular matrix on a block vector. -/
lemma blockDiagRect_mulVec_apply {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {n m : ℕ} (B : Cell → Matrix (Fin n) (Fin m) ℝ)
    (v : Cell × Fin m → ℝ) (c : Cell) (i : Fin n) :
    (blockDiagRect B).mulVec v (c, i) =
      (B c).mulVec (fun j : Fin m => v (c, j)) i := by
  simp [blockDiagRect, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.mem_univ]

/-- Transpose of a block-diagonal rectangular matrix. -/
lemma blockDiagRect_transpose {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {n m : ℕ} (B : Cell → Matrix (Fin n) (Fin m) ℝ) :
    (blockDiagRect B)ᵀ = blockDiagRect (fun c => (B c)ᵀ) := by
  ext x y
  rcases x with ⟨c, i⟩
  rcases y with ⟨d, j⟩
  by_cases h : c = d
  · subst h
    simp [blockDiagRect, Matrix.transpose_apply]
  · have hdc : d ≠ c := fun hdc => h hdc.symm
    simp [blockDiagRect, Matrix.transpose_apply, h, hdc]

/-! ## RT1 global weak-divergence and load residuals -/

/-- Global weak-divergence moment vector of `RT_1` flux coefficient data
`u : Cell × Fin 8 → ℝ`, assembled blockwise from the weak constraint transpose. -/
noncomputable def globalWeakDivergenceMomentRT1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (u : Cell × Fin 8 → ℝ) : Cell × Fin 3 → ℝ :=
  (blockDiagRect (fun _ : Cell => weakConstraintMatrixRT1ᵀ)).mulVec u

/-- Componentwise formula for the global `RT_1` weak-divergence moment vector:
the cellwise weak-constraint moment formula. -/
theorem globalWeakDivergenceMomentRT1_apply
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u : Cell × Fin 8 → ℝ) (c : Cell) (j : Fin 3) :
    globalWeakDivergenceMomentRT1 u (c, j) =
      (weakConstraintMatrixRT1ᵀ.mulVec
        (fun i : Fin 8 => u (c, i))) j := by
  rw [globalWeakDivergenceMomentRT1, blockDiagRect_mulVec_apply]

/-- The global weak-divergence moment vector is the block-diagonal weak
constraint transpose applied to the flux coefficients. -/
theorem globalWeakDivergenceMomentRT1_eq_mulVec
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u : Cell × Fin 8 → ℝ) :
    globalWeakDivergenceMomentRT1 u =
      (blockDiagRect (fun _ : Cell => weakConstraintMatrixRT1ᵀ)).mulVec u := rfl

/-- Global cell-summed weak-divergence/load residual for `RT_1`/`P_1`:
the global weak-divergence moment vector plus the assembled pressure load. -/
noncomputable def globalWeakDivergenceLoadResidualRT1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u : Cell × Fin 8 → ℝ) (f : Cell → R2PolyR) : Cell × Fin 3 → ℝ :=
  globalWeakDivergenceMomentRT1 u + globalLoadVectorP1 f

/-- Componentwise cell-summed formula for the global `RT_1`
weak-divergence/load residual. -/
theorem globalWeakDivergenceLoadResidualRT1_apply
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u : Cell × Fin 8 → ℝ) (f : Cell → R2PolyR) (c : Cell) (j : Fin 3) :
    globalWeakDivergenceLoadResidualRT1 u f (c, j) =
      (weakConstraintMatrixRT1ᵀ.mulVec
        (fun i : Fin 8 => u (c, i))) j + loadVectorP1 (f c) j := by
  simp [globalWeakDivergenceLoadResidualRT1,
    globalWeakDivergenceMomentRT1_apply, globalLoadVectorP1_apply]

/-- Global flux interpolation coefficients of `RT_1`: cellwise
`rt1FluxInterpCoeff (q c)`. -/
noncomputable def globalFluxInterpCoeffRT1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (q : Cell → VecPolyR) : Cell × Fin 8 → ℝ :=
  fun x => rt1FluxInterpCoeff (q x.1) x.2

/-- Global cell-summed weak-divergence/load residual built from cellwise
`RT_1` interpolants of a vector-polynomial flux family `q`. -/
noncomputable def globalInterpolationWeakDivergenceLoadResidualRT1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (f : Cell → R2PolyR) : Cell × Fin 3 → ℝ :=
  globalWeakDivergenceLoadResidualRT1 (globalFluxInterpCoeffRT1 q) f

/-- The global `RT_1` interpolation residual is exactly the cellwise local
weak-divergence/load residual of `rt1WeakDivergenceLoadResidual`. -/
theorem globalInterpolationWeakDivergenceLoadResidualRT1_apply
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (f : Cell → R2PolyR) (c : Cell) (j : Fin 3) :
    globalInterpolationWeakDivergenceLoadResidualRT1 q f (c, j) =
      rt1WeakDivergenceLoadResidual (q c) (f c) j := by
  simp only [globalInterpolationWeakDivergenceLoadResidualRT1,
    globalWeakDivergenceLoadResidualRT1_apply, globalFluxInterpCoeffRT1,
    Pi.add_apply, rt1WeakDivergenceLoadResidual]
  rw [← rt1WeakDivergenceMomentVector_eq_weakConstraint]

/-- Componentwise integral form of the global `RT_1` residual: the weak
divergence of the cellwise interpolant paired with the pressure test plus the
load pairing. -/
theorem globalInterpolationWeakDivergenceLoadResidualRT1_apply_integral
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (f : Cell → R2PolyR) (c : Cell) (j : Fin 3) :
    globalInterpolationWeakDivergenceLoadResidualRT1 q f (c, j) =
      triIntegralR
          (referenceDivergenceRT1R (referenceRT1InterpolantR (q c)) *
            pressureBasisP1 j) +
        triIntegralR (f c * pressureBasisP1 j) := by
  rw [globalInterpolationWeakDivergenceLoadResidualRT1_apply,
    rt1WeakDivergenceLoadResidual_apply]

/-- The global `RT_1` weak-divergence/load residual is the block weak
constraint transpose acting on the flux coefficients plus the global load. -/
theorem globalInterpolationWeakDivergenceLoadResidualRT1_eq_mulVec
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (f : Cell → R2PolyR) :
    globalInterpolationWeakDivergenceLoadResidualRT1 q f =
      (blockDiagRect (fun _ : Cell => weakConstraintMatrixRT1ᵀ)).mulVec
          (globalFluxInterpCoeffRT1 q) +
        globalLoadVectorP1 f := rfl

/-- **Global projected algebraic formula for the `RT_1` residual.**
The cell-summed weak-divergence/load residual equals the global load moment
block applied to the sum of the global constraint-block transpose action on
the flux coefficients and the global pressure projection coefficients of the
assembled load vector. -/
theorem globalWeakDivergenceLoadResidualRT1_eq_loadMomentMatrix
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u : Cell × Fin 8 → ℝ) (f : Cell → R2PolyR) :
    globalWeakDivergenceLoadResidualRT1 u f =
      globalLoadMomentMatrixP1.mulVec
        (((blockDiagRect (fun _ : Cell => constraintMatrixRT1))ᵀ.mulVec u) +
          globalPressureProjectionCoeffP1 (globalLoadVectorP1 f)) := by
  funext x
  rcases x with ⟨c, j⟩
  have hrel : ∀ i : Fin 3,
      ((((blockDiagRect (fun _ : Cell => constraintMatrixRT1))ᵀ.mulVec u) +
          globalPressureProjectionCoeffP1 (globalLoadVectorP1 f)) (c, i)) =
        (constraintMatrixRT1ᵀ.mulVec
          (fun k : Fin 8 => u (c, k))) i +
          rt1PressureProjCoeff (f c) i := by
    intro i
    rw [Pi.add_apply]
    have h1 : (((blockDiagRect (fun _ : Cell => constraintMatrixRT1))ᵀ.mulVec
        u) (c, i)) =
        (constraintMatrixRT1ᵀ.mulVec
          (fun k : Fin 8 => u (c, k))) i := by
      rw [blockDiagRect_transpose, blockDiagRect_mulVec_apply]
    have h2 : globalPressureProjectionCoeffP1 (globalLoadVectorP1 f) (c, i) =
        rt1PressureProjCoeff (f c) i := by
      rw [globalPressureProjectionCoeffP1_apply_eq_cellwise]
      simp [rt1PressureProjCoeff, globalLoadVectorP1]
    rw [h1, h2]
  rw [globalWeakDivergenceLoadResidualRT1, Pi.add_apply,
    globalWeakDivergenceMomentRT1_apply, globalLoadVectorP1_apply,
    globalLoadMomentMatrixP1, blockDiagRect_mulVec_apply,
    loadMomentMatrixP1_eq_pressureMassMatrixP1]
  have hv : (fun i : Fin 3 =>
      (((blockDiagRect (fun _ : Cell => constraintMatrixRT1))ᵀ.mulVec u) +
        globalPressureProjectionCoeffP1 (globalLoadVectorP1 f)) (c, i)) =
      constraintMatrixRT1ᵀ.mulVec (fun k : Fin 8 => u (c, k)) +
        rt1PressureProjCoeff (f c) := by
    funext i
    exact hrel i
  rw [hv, Matrix.mulVec_add]
  rw [Matrix.mulVec_mulVec, ← weakConstraintMatrixRT1_transpose,
    rt1PressureProjCoeff_normal]
  rw [Pi.add_apply]

/-- The projected formula in the interpolation data `q`. -/
theorem globalInterpolationWeakDivergenceLoadResidualRT1_eq_loadMomentMatrix
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (f : Cell → R2PolyR) :
    globalInterpolationWeakDivergenceLoadResidualRT1 q f =
      globalLoadMomentMatrixP1.mulVec
        (((blockDiagRect (fun _ : Cell => constraintMatrixRT1))ᵀ.mulVec
            (globalFluxInterpCoeffRT1 q)) +
          globalPressureProjectionCoeffP1 (globalLoadVectorP1 f)) := by
  unfold globalInterpolationWeakDivergenceLoadResidualRT1
  exact globalWeakDivergenceLoadResidualRT1_eq_loadMomentMatrix
    (globalFluxInterpCoeffRT1 q) f

/-! ## Linearity of the `RT_1` residual -/

lemma globalWeakDivergenceLoadResidualRT1_add
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u v : Cell × Fin 8 → ℝ) (f g : Cell → R2PolyR) :
    globalWeakDivergenceLoadResidualRT1 (u + v) (f + g) =
      globalWeakDivergenceLoadResidualRT1 u f +
        globalWeakDivergenceLoadResidualRT1 v g := by
  simp only [globalWeakDivergenceLoadResidualRT1, globalWeakDivergenceMomentRT1,
    Matrix.mulVec_add, globalLoadVectorP1_add]
  abel

lemma globalWeakDivergenceLoadResidualRT1_smul
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (u : Cell × Fin 8 → ℝ) (f : Cell → R2PolyR) :
    globalWeakDivergenceLoadResidualRT1 (a • u) (a • f) =
      a • globalWeakDivergenceLoadResidualRT1 u f := by
  unfold globalWeakDivergenceLoadResidualRT1 globalWeakDivergenceMomentRT1
  rw [Matrix.mulVec_smul, globalLoadVectorP1_smul, smul_add]

/-- The global `RT_1` weak-divergence/load residual as a linear map of the
flux coefficient block and the cellwise load block. -/
noncomputable def globalWeakDivergenceLoadResidualRT1Functional
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    ((Cell × Fin 8 → ℝ) × (Cell → R2PolyR)) →ₗ[ℝ] (Cell × Fin 3 → ℝ) where
  toFun p := globalWeakDivergenceLoadResidualRT1 p.1 p.2
  map_add' p q := by
    rcases p with ⟨u, f⟩
    rcases q with ⟨v, g⟩
    exact globalWeakDivergenceLoadResidualRT1_add u v f g
  map_smul' a p := by
    rcases p with ⟨u, f⟩
    exact globalWeakDivergenceLoadResidualRT1_smul a u f

/-! ## Linearity of the `RT_1` interpolation residual in the flux family -/

lemma rt1FluxInterpCoeff_add (q r : VecPolyR) :
    rt1FluxInterpCoeff (q + r) =
      rt1FluxInterpCoeff q + rt1FluxInterpCoeff r := by
  have h := referenceInterpolationCoeffsRT1R_unique
    (m := fun i => referenceMomentRowRT1R i (q + r))
    (c := rt1FluxInterpCoeff q + rt1FluxInterpCoeff r) ?_
  · exact h.symm
  · funext i
    rw [map_add, referenceMomentRowRT1R_add,
      rt1FluxInterpCoeff_moment q i, rt1FluxInterpCoeff_moment r i,
      referenceMomentRowRT1R_add]

lemma rt1FluxInterpCoeff_smul (a : ℝ) (q : VecPolyR) :
    rt1FluxInterpCoeff (a • q) = a • rt1FluxInterpCoeff q := by
  have h := referenceInterpolationCoeffsRT1R_unique
    (m := fun i => referenceMomentRowRT1R i (a • q))
    (c := a • rt1FluxInterpCoeff q) ?_
  · exact h.symm
  · funext i
    rw [map_smul, referenceMomentRowRT1R_smul,
      rt1FluxInterpCoeff_moment q i, referenceMomentRowRT1R_smul]

lemma globalFluxInterpCoeffRT1_add
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q r : Cell → VecPolyR) :
    globalFluxInterpCoeffRT1 (q + r) =
      globalFluxInterpCoeffRT1 q + globalFluxInterpCoeffRT1 r := by
  funext x
  rcases x with ⟨c, i⟩
  exact congrFun (rt1FluxInterpCoeff_add (q c) (r c)) i

lemma globalFluxInterpCoeffRT1_smul
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (q : Cell → VecPolyR) :
    globalFluxInterpCoeffRT1 (a • q) = a • globalFluxInterpCoeffRT1 q := by
  funext x
  rcases x with ⟨c, i⟩
  exact congrFun (rt1FluxInterpCoeff_smul a (q c)) i

lemma globalInterpolationWeakDivergenceLoadResidualRT1_add
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q r : Cell → VecPolyR) (f g : Cell → R2PolyR) :
    globalInterpolationWeakDivergenceLoadResidualRT1 (q + r) (f + g) =
      globalInterpolationWeakDivergenceLoadResidualRT1 q f +
        globalInterpolationWeakDivergenceLoadResidualRT1 r g := by
  unfold globalInterpolationWeakDivergenceLoadResidualRT1
  rw [globalFluxInterpCoeffRT1_add]
  exact globalWeakDivergenceLoadResidualRT1_add _ _ _ _

lemma globalInterpolationWeakDivergenceLoadResidualRT1_smul
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (q : Cell → VecPolyR) (f : Cell → R2PolyR) :
    globalInterpolationWeakDivergenceLoadResidualRT1 (a • q) (a • f) =
      a • globalInterpolationWeakDivergenceLoadResidualRT1 q f := by
  unfold globalInterpolationWeakDivergenceLoadResidualRT1
  rw [globalFluxInterpCoeffRT1_smul]
  exact globalWeakDivergenceLoadResidualRT1_smul a _ _

/-! ## `RT_1` interpolation divergence defect and span vanishing -/

/-- Global interpolation weak-divergence defect for `RT_1`: the cellwise
`rt1InterpolationDivergenceResidual` assembled over `Cell`. -/
noncomputable def globalInterpolationDivergenceResidualRT1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) : Cell × Fin 3 → ℝ :=
  fun x => rt1InterpolationDivergenceResidual (q x.1) x.2

/-- Componentwise integral form of the global `RT_1` interpolation divergence
defect. -/
theorem globalInterpolationDivergenceResidualRT1_apply
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (c : Cell) (j : Fin 3) :
    globalInterpolationDivergenceResidualRT1 q (c, j) =
      triIntegralR
          (referenceDivergenceRT1R
              (referenceRT1InterpolantR (q c)) * pressureBasisP1 j) -
        triIntegralR
          (referenceDivergenceRT1R (q c) * pressureBasisP1 j) :=
  rt1InterpolationDivergenceResidual_apply (q c) j

/-- Block-matrix form of the global `RT_1` interpolation divergence defect. -/
theorem globalInterpolationDivergenceResidualRT1_eq_sub
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) :
    globalInterpolationDivergenceResidualRT1 q =
      globalWeakDivergenceMomentRT1 (globalFluxInterpCoeffRT1 q) -
        globalLoadVectorP1
          (fun c => referenceDivergenceRT1R (q c)) := by
  funext x
  rcases x with ⟨c, j⟩
  change rt1InterpolationDivergenceResidual (q c) j =
      (globalWeakDivergenceMomentRT1 (globalFluxInterpCoeffRT1 q) -
        globalLoadVectorP1
          (fun c => referenceDivergenceRT1R (q c))) (c, j)
  rw [Pi.sub_apply, globalWeakDivergenceMomentRT1_apply,
    globalLoadVectorP1_apply]
  have hcoeff : (fun i : Fin 8 => globalFluxInterpCoeffRT1 q (c, i)) =
      rt1FluxInterpCoeff (q c) := by
    funext i
    rfl
  rw [hcoeff, rt1InterpolationDivergenceResidual, Pi.sub_apply,
    rt1WeakDivergenceMomentVector_eq_weakConstraint]

/-- **The global `RT_1` interpolation divergence residual vanishes cellwise on
the `RT_1` span.** -/
theorem globalInterpolationDivergenceResidualRT1_basisLin
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (coeff : Cell → Fin 8 → ℝ) :
    globalInterpolationDivergenceResidualRT1
        (fun c => basisLinRT1R (coeff c)) = 0 := by
  funext x
  rcases x with ⟨c, j⟩
  exact congrFun (rt1InterpolationDivergenceResidual_basisLinRT1R (coeff c)) j

/-- The local `RT_1` weak-divergence/load residual of a span field vanishes
when the load has zero moments against the pressure tests after the divergence
is removed, in particular when `f = -div q`. -/
lemma rt1WeakDivergenceLoadResidual_basisLinRT1R_of_load_eq_neg_div
    (cvec : Fin 8 → ℝ) (f : R2PolyR)
    (hf : f = - referenceDivergenceRT1R (basisLinRT1R cvec)) :
    rt1WeakDivergenceLoadResidual (basisLinRT1R cvec) f = 0 := by
  funext j
  unfold rt1WeakDivergenceLoadResidual
  have hmom : rt1WeakDivergenceMomentVector (basisLinRT1R cvec) =
      loadVectorP1 (referenceDivergenceRT1R (basisLinRT1R cvec)) := by
    unfold rt1WeakDivergenceMomentVector
    rw [referenceRT1InterpolantR_reproduce cvec]
  have hneg : loadVectorP1
      (- referenceDivergenceRT1R (basisLinRT1R cvec)) =
      - loadVectorP1 (referenceDivergenceRT1R (basisLinRT1R cvec)) := by
    simpa [loadFunctionalP1] using map_neg loadFunctionalP1
      (referenceDivergenceRT1R (basisLinRT1R cvec))
  rw [Pi.add_apply, hmom, hf, hneg]
  simp

/-- **The global `RT_1` weak-divergence/load residual vanishes cellwise when the
flux lies in the cellwise `RT_1` span and the load cancels the flux
divergence.** -/
theorem globalInterpolationWeakDivergenceLoadResidualRT1_basisLin_of_load
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (coeff : Cell → Fin 8 → ℝ) (f : Cell → R2PolyR)
    (hf : ∀ c, f c = - referenceDivergenceRT1R
      (basisLinRT1R (coeff c))) :
    globalInterpolationWeakDivergenceLoadResidualRT1
        (fun c => basisLinRT1R (coeff c)) f = 0 := by
  funext x
  rcases x with ⟨c, j⟩
  rw [globalInterpolationWeakDivergenceLoadResidualRT1_apply]
  exact congrFun (rt1WeakDivergenceLoadResidual_basisLinRT1R_of_load_eq_neg_div
    (coeff c) (f c) (hf c)) j

/-! ## RT2 global weak-divergence and load residuals -/

/-- Global weak-divergence moment vector of `RT_2` flux coefficient data
`u : Cell × Fin 15 → ℝ`. -/
noncomputable def globalWeakDivergenceMomentRT2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (u : Cell × Fin 15 → ℝ) : Cell × Fin 6 → ℝ :=
  (blockDiagRect (fun _ : Cell => weakConstraintMatrixRT2ᵀ)).mulVec u

/-- Componentwise formula for the global `RT_2` weak-divergence moment vector. -/
theorem globalWeakDivergenceMomentRT2_apply
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u : Cell × Fin 15 → ℝ) (c : Cell) (j : Fin 6) :
    globalWeakDivergenceMomentRT2 u (c, j) =
      (weakConstraintMatrixRT2ᵀ.mulVec
        (fun i : Fin 15 => u (c, i))) j := by
  rw [globalWeakDivergenceMomentRT2, blockDiagRect_mulVec_apply]

/-- The global weak-divergence moment vector is the block-diagonal weak
constraint transpose applied to the flux coefficients. -/
theorem globalWeakDivergenceMomentRT2_eq_mulVec
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u : Cell × Fin 15 → ℝ) :
    globalWeakDivergenceMomentRT2 u =
      (blockDiagRect (fun _ : Cell => weakConstraintMatrixRT2ᵀ)).mulVec u := rfl

/-- Global cell-summed weak-divergence/load residual for `RT_2`/`P_2`. -/
noncomputable def globalWeakDivergenceLoadResidualRT2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u : Cell × Fin 15 → ℝ) (f : Cell → R2PolyR) : Cell × Fin 6 → ℝ :=
  globalWeakDivergenceMomentRT2 u + globalLoadVectorP2 f

/-- Componentwise cell-summed formula for the global `RT_2`
weak-divergence/load residual. -/
theorem globalWeakDivergenceLoadResidualRT2_apply
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u : Cell × Fin 15 → ℝ) (f : Cell → R2PolyR) (c : Cell) (j : Fin 6) :
    globalWeakDivergenceLoadResidualRT2 u f (c, j) =
      (weakConstraintMatrixRT2ᵀ.mulVec
        (fun i : Fin 15 => u (c, i))) j + loadVectorP2 (f c) j := by
  simp [globalWeakDivergenceLoadResidualRT2,
    globalWeakDivergenceMomentRT2_apply, globalLoadVectorP2_apply]

/-- Global flux interpolation coefficients of `RT_2`. -/
noncomputable def globalFluxInterpCoeffRT2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (q : Cell → VecPolyR) : Cell × Fin 15 → ℝ :=
  fun x => rt2FluxInterpCoeff (q x.1) x.2

/-- Global cell-summed weak-divergence/load residual built from cellwise
`RT_2` interpolants of a vector-polynomial flux family `q`. -/
noncomputable def globalInterpolationWeakDivergenceLoadResidualRT2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (f : Cell → R2PolyR) : Cell × Fin 6 → ℝ :=
  globalWeakDivergenceLoadResidualRT2 (globalFluxInterpCoeffRT2 q) f

/-- The global `RT_2` interpolation residual is exactly the cellwise local
weak-divergence/load residual of `rt2WeakDivergenceLoadResidual`. -/
theorem globalInterpolationWeakDivergenceLoadResidualRT2_apply
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (f : Cell → R2PolyR) (c : Cell) (j : Fin 6) :
    globalInterpolationWeakDivergenceLoadResidualRT2 q f (c, j) =
      rt2WeakDivergenceLoadResidual (q c) (f c) j := by
  simp only [globalInterpolationWeakDivergenceLoadResidualRT2,
    globalWeakDivergenceLoadResidualRT2_apply, globalFluxInterpCoeffRT2,
    Pi.add_apply, rt2WeakDivergenceLoadResidual]
  rw [← rt2WeakDivergenceMomentVector_eq_weakConstraint]

/-- Componentwise integral form of the global `RT_2` residual. -/
theorem globalInterpolationWeakDivergenceLoadResidualRT2_apply_integral
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (f : Cell → R2PolyR) (c : Cell) (j : Fin 6) :
    globalInterpolationWeakDivergenceLoadResidualRT2 q f (c, j) =
      triIntegralR
          (referenceDivergenceRT2R (referenceRT2InterpolantR (q c)) *
            pressureBasisP2 j) +
        triIntegralR (f c * pressureBasisP2 j) := by
  rw [globalInterpolationWeakDivergenceLoadResidualRT2_apply,
    rt2WeakDivergenceLoadResidual_apply]

/-- **Global projected algebraic formula for the `RT_2` residual.** -/
theorem globalWeakDivergenceLoadResidualRT2_eq_loadMomentMatrix
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u : Cell × Fin 15 → ℝ) (f : Cell → R2PolyR) :
    globalWeakDivergenceLoadResidualRT2 u f =
      globalLoadMomentMatrixP2.mulVec
        (((blockDiagRect (fun _ : Cell => constraintMatrixRT2R))ᵀ.mulVec u) +
          globalPressureProjectionCoeffP2 (globalLoadVectorP2 f)) := by
  funext x
  rcases x with ⟨c, j⟩
  have hrel : ∀ i : Fin 6,
      ((((blockDiagRect (fun _ : Cell => constraintMatrixRT2R))ᵀ.mulVec u) +
          globalPressureProjectionCoeffP2 (globalLoadVectorP2 f)) (c, i)) =
        (constraintMatrixRT2Rᵀ.mulVec
          (fun k : Fin 15 => u (c, k))) i +
          rt2PressureProjCoeff (f c) i := by
    intro i
    rw [Pi.add_apply]
    have h1 : (((blockDiagRect (fun _ : Cell => constraintMatrixRT2R))ᵀ.mulVec
        u) (c, i)) =
        (constraintMatrixRT2Rᵀ.mulVec
          (fun k : Fin 15 => u (c, k))) i := by
      rw [blockDiagRect_transpose, blockDiagRect_mulVec_apply]
    have h2 : globalPressureProjectionCoeffP2 (globalLoadVectorP2 f) (c, i) =
        rt2PressureProjCoeff (f c) i := by
      rw [globalPressureProjectionCoeffP2_apply_eq_cellwise]
      simp [rt2PressureProjCoeff, globalLoadVectorP2]
    rw [h1, h2]
  rw [globalWeakDivergenceLoadResidualRT2, Pi.add_apply,
    globalWeakDivergenceMomentRT2_apply, globalLoadVectorP2_apply,
    globalLoadMomentMatrixP2, blockDiagRect_mulVec_apply,
    loadMomentMatrixP2_eq_pressureMassMatrixP2]
  have hv : (fun i : Fin 6 =>
      (((blockDiagRect (fun _ : Cell => constraintMatrixRT2R))ᵀ.mulVec u) +
        globalPressureProjectionCoeffP2 (globalLoadVectorP2 f)) (c, i)) =
      constraintMatrixRT2Rᵀ.mulVec (fun k : Fin 15 => u (c, k)) +
        rt2PressureProjCoeff (f c) := by
    funext i
    exact hrel i
  rw [hv, Matrix.mulVec_add]
  rw [Matrix.mulVec_mulVec, ← weakConstraintMatrixRT2_transpose,
    rt2PressureProjCoeff_normal]
  rw [Pi.add_apply]

/-- The projected formula in the interpolation data `q` for `RT_2`. -/
theorem globalInterpolationWeakDivergenceLoadResidualRT2_eq_loadMomentMatrix
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (f : Cell → R2PolyR) :
    globalInterpolationWeakDivergenceLoadResidualRT2 q f =
      globalLoadMomentMatrixP2.mulVec
        (((blockDiagRect (fun _ : Cell => constraintMatrixRT2R))ᵀ.mulVec
            (globalFluxInterpCoeffRT2 q)) +
          globalPressureProjectionCoeffP2 (globalLoadVectorP2 f)) := by
  unfold globalInterpolationWeakDivergenceLoadResidualRT2
  exact globalWeakDivergenceLoadResidualRT2_eq_loadMomentMatrix
    (globalFluxInterpCoeffRT2 q) f

/-! ## Linearity of the `RT_2` residual -/

lemma globalWeakDivergenceLoadResidualRT2_add
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (u v : Cell × Fin 15 → ℝ) (f g : Cell → R2PolyR) :
    globalWeakDivergenceLoadResidualRT2 (u + v) (f + g) =
      globalWeakDivergenceLoadResidualRT2 u f +
        globalWeakDivergenceLoadResidualRT2 v g := by
  simp only [globalWeakDivergenceLoadResidualRT2, globalWeakDivergenceMomentRT2,
    Matrix.mulVec_add, globalLoadVectorP2_add]
  abel

lemma globalWeakDivergenceLoadResidualRT2_smul
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (u : Cell × Fin 15 → ℝ) (f : Cell → R2PolyR) :
    globalWeakDivergenceLoadResidualRT2 (a • u) (a • f) =
      a • globalWeakDivergenceLoadResidualRT2 u f := by
  unfold globalWeakDivergenceLoadResidualRT2 globalWeakDivergenceMomentRT2
  rw [Matrix.mulVec_smul, globalLoadVectorP2_smul, smul_add]

/-- The global `RT_2` weak-divergence/load residual as a linear map of the
flux coefficient block and the cellwise load block. -/
noncomputable def globalWeakDivergenceLoadResidualRT2Functional
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    ((Cell × Fin 15 → ℝ) × (Cell → R2PolyR)) →ₗ[ℝ] (Cell × Fin 6 → ℝ) where
  toFun p := globalWeakDivergenceLoadResidualRT2 p.1 p.2
  map_add' p q := by
    rcases p with ⟨u, f⟩
    rcases q with ⟨v, g⟩
    exact globalWeakDivergenceLoadResidualRT2_add u v f g
  map_smul' a p := by
    rcases p with ⟨u, f⟩
    exact globalWeakDivergenceLoadResidualRT2_smul a u f

/-! ## Linearity of the `RT_2` interpolation residual in the flux family -/

lemma rt2FluxInterpCoeff_add (q r : VecPolyR) :
    rt2FluxInterpCoeff (q + r) =
      rt2FluxInterpCoeff q + rt2FluxInterpCoeff r := by
  have h := referenceInterpolationCoeffsRT2R_unique
    (m := fun i => referenceMomentRowRT2R i (q + r))
    (c := rt2FluxInterpCoeff q + rt2FluxInterpCoeff r) ?_
  · exact h.symm
  · funext i
    rw [map_add, referenceMomentRowRT2R_add,
      rt2FluxInterpCoeff_moment q i, rt2FluxInterpCoeff_moment r i,
      referenceMomentRowRT2R_add]

lemma rt2FluxInterpCoeff_smul (a : ℝ) (q : VecPolyR) :
    rt2FluxInterpCoeff (a • q) = a • rt2FluxInterpCoeff q := by
  have h := referenceInterpolationCoeffsRT2R_unique
    (m := fun i => referenceMomentRowRT2R i (a • q))
    (c := a • rt2FluxInterpCoeff q) ?_
  · exact h.symm
  · funext i
    rw [map_smul, referenceMomentRowRT2R_smul,
      rt2FluxInterpCoeff_moment q i, referenceMomentRowRT2R_smul]

lemma globalFluxInterpCoeffRT2_add
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q r : Cell → VecPolyR) :
    globalFluxInterpCoeffRT2 (q + r) =
      globalFluxInterpCoeffRT2 q + globalFluxInterpCoeffRT2 r := by
  funext x
  rcases x with ⟨c, i⟩
  exact congrFun (rt2FluxInterpCoeff_add (q c) (r c)) i

lemma globalFluxInterpCoeffRT2_smul
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (q : Cell → VecPolyR) :
    globalFluxInterpCoeffRT2 (a • q) = a • globalFluxInterpCoeffRT2 q := by
  funext x
  rcases x with ⟨c, i⟩
  exact congrFun (rt2FluxInterpCoeff_smul a (q c)) i

lemma globalInterpolationWeakDivergenceLoadResidualRT2_add
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q r : Cell → VecPolyR) (f g : Cell → R2PolyR) :
    globalInterpolationWeakDivergenceLoadResidualRT2 (q + r) (f + g) =
      globalInterpolationWeakDivergenceLoadResidualRT2 q f +
        globalInterpolationWeakDivergenceLoadResidualRT2 r g := by
  unfold globalInterpolationWeakDivergenceLoadResidualRT2
  rw [globalFluxInterpCoeffRT2_add]
  exact globalWeakDivergenceLoadResidualRT2_add _ _ _ _

lemma globalInterpolationWeakDivergenceLoadResidualRT2_smul
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (q : Cell → VecPolyR) (f : Cell → R2PolyR) :
    globalInterpolationWeakDivergenceLoadResidualRT2 (a • q) (a • f) =
      a • globalInterpolationWeakDivergenceLoadResidualRT2 q f := by
  unfold globalInterpolationWeakDivergenceLoadResidualRT2
  rw [globalFluxInterpCoeffRT2_smul]
  exact globalWeakDivergenceLoadResidualRT2_smul a _ _

/-! ## `RT_2` interpolation divergence defect and span vanishing -/

/-- Global interpolation weak-divergence defect for `RT_2`. -/
noncomputable def globalInterpolationDivergenceResidualRT2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) : Cell × Fin 6 → ℝ :=
  fun x => rt2InterpolationDivergenceResidual (q x.1) x.2

/-- Componentwise integral form of the global `RT_2` interpolation divergence
defect. -/
theorem globalInterpolationDivergenceResidualRT2_apply
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) (c : Cell) (j : Fin 6) :
    globalInterpolationDivergenceResidualRT2 q (c, j) =
      triIntegralR
          (referenceDivergenceRT2R
              (referenceRT2InterpolantR (q c)) * pressureBasisP2 j) -
        triIntegralR
          (referenceDivergenceRT2R (q c) * pressureBasisP2 j) :=
  rt2InterpolationDivergenceResidual_apply (q c) j

/-- Block-matrix form of the global `RT_2` interpolation divergence defect. -/
theorem globalInterpolationDivergenceResidualRT2_eq_sub
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : Cell → VecPolyR) :
    globalInterpolationDivergenceResidualRT2 q =
      globalWeakDivergenceMomentRT2 (globalFluxInterpCoeffRT2 q) -
        globalLoadVectorP2
          (fun c => referenceDivergenceRT2R (q c)) := by
  funext x
  rcases x with ⟨c, j⟩
  change rt2InterpolationDivergenceResidual (q c) j =
      (globalWeakDivergenceMomentRT2 (globalFluxInterpCoeffRT2 q) -
        globalLoadVectorP2
          (fun c => referenceDivergenceRT2R (q c))) (c, j)
  rw [Pi.sub_apply, globalWeakDivergenceMomentRT2_apply,
    globalLoadVectorP2_apply]
  have hcoeff : (fun i : Fin 15 => globalFluxInterpCoeffRT2 q (c, i)) =
      rt2FluxInterpCoeff (q c) := by
    funext i
    rfl
  rw [hcoeff, rt2InterpolationDivergenceResidual, Pi.sub_apply,
    rt2WeakDivergenceMomentVector_eq_weakConstraint]

/-- **The global `RT_2` interpolation divergence residual vanishes cellwise on
the `RT_2` span.** -/
theorem globalInterpolationDivergenceResidualRT2_basisLin
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (coeff : Cell → Fin 15 → ℝ) :
    globalInterpolationDivergenceResidualRT2
        (fun c => basisLinRT2R (coeff c)) = 0 := by
  funext x
  rcases x with ⟨c, j⟩
  exact congrFun (rt2InterpolationDivergenceResidual_basisLinRT2R (coeff c)) j

/-- The local `RT_2` weak-divergence/load residual of a span field vanishes when
the load cancels the flux divergence. -/
lemma rt2WeakDivergenceLoadResidual_basisLinRT2R_of_load_eq_neg_div
    (cvec : Fin 15 → ℝ) (f : R2PolyR)
    (hf : f = - referenceDivergenceRT2R (basisLinRT2R cvec)) :
    rt2WeakDivergenceLoadResidual (basisLinRT2R cvec) f = 0 := by
  funext j
  unfold rt2WeakDivergenceLoadResidual
  have hmom : rt2WeakDivergenceMomentVector (basisLinRT2R cvec) =
      loadVectorP2 (referenceDivergenceRT2R (basisLinRT2R cvec)) := by
    unfold rt2WeakDivergenceMomentVector
    rw [referenceRT2InterpolantR_reproduce cvec]
  have hneg : loadVectorP2
      (- referenceDivergenceRT2R (basisLinRT2R cvec)) =
      - loadVectorP2 (referenceDivergenceRT2R (basisLinRT2R cvec)) := by
    simpa [loadFunctionalP2] using map_neg loadFunctionalP2
      (referenceDivergenceRT2R (basisLinRT2R cvec))
  rw [Pi.add_apply, hmom, hf, hneg]
  simp

/-- **The global `RT_2` weak-divergence/load residual vanishes cellwise when the
flux lies in the cellwise `RT_2` span and the load cancels the flux
divergence.** -/
theorem globalInterpolationWeakDivergenceLoadResidualRT2_basisLin_of_load
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (coeff : Cell → Fin 15 → ℝ) (f : Cell → R2PolyR)
    (hf : ∀ c, f c = - referenceDivergenceRT2R
      (basisLinRT2R (coeff c))) :
    globalInterpolationWeakDivergenceLoadResidualRT2
        (fun c => basisLinRT2R (coeff c)) f = 0 := by
  funext x
  rcases x with ⟨c, j⟩
  rw [globalInterpolationWeakDivergenceLoadResidualRT2_apply]
  exact congrFun (rt2WeakDivergenceLoadResidual_basisLinRT2R_of_load_eq_neg_div
    (coeff c) (f c) (hf c)) j

/-! ## Remaining analytic obligations (not assumed or proved here) -/

/-- Global `ℓ¹` norm of a finite cell-moment vector. -/
noncomputable def l1NormProdFin {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {n : ℕ} (v : Cell × Fin n → ℝ) : ℝ :=
  ∑ x : Cell × Fin n, |v x|

/-- Quantitative global consistency obligation for `RT_1`: along a mesh family
with cell size `h > 0`, the `ℓ¹` norm of the global cell-summed
weak-divergence/load residual is bounded by `C_cons * h^k * dataNorm` with
`C_cons` independent of `h`.  This predicate is **not** proved in this file. -/
def GlobalRT1WeakDivergenceLoadConsistencyBound
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : ℝ → Cell → VecPolyR) (f : ℝ → Cell → R2PolyR) (k : ℕ)
    (C_cons dataNorm : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h →
    l1NormProdFin
        (globalInterpolationWeakDivergenceLoadResidualRT1 (q h) (f h)) ≤
      C_cons * h ^ k * dataNorm

/-- Quantitative global consistency obligation for `RT_2`.  This predicate is
**not** proved in this file. -/
def GlobalRT2WeakDivergenceLoadConsistencyBound
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (q : ℝ → Cell → VecPolyR) (f : ℝ → Cell → R2PolyR) (k : ℕ)
    (C_cons dataNorm : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h →
    l1NormProdFin
        (globalInterpolationWeakDivergenceLoadResidualRT2 (q h) (f h)) ≤
      C_cons * h ^ k * dataNorm

/-- Conditional package of the two analytic inputs still missing for the global
`RT_1`/`P_1` convergence step: the `O(h^k)` global consistency bound and the
mesh-uniform mixed stability obligation (imported from
`ReferenceDivergenceConsistency.lean`).  Neither field is proved here; this
structure only records the precise obligations. -/
structure GlobalMixedConsistencyStabilityObligations
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (E R : Type*) [NormedAddCommGroup E] [NormedAddCommGroup R]
    [Module ℝ E] [Module ℝ R]
    (K : ℝ → E →ₗ[ℝ] R)
    (q : ℝ → Cell → VecPolyR) (f : ℝ → Cell → R2PolyR)
    (k : ℕ) (C_cons C_stab dataNorm : ℝ) : Prop where
  residual_bound : GlobalRT1WeakDivergenceLoadConsistencyBound q f k
    C_cons dataNorm
  stability : MeshUniformMixedStability E R K C_stab

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.blockDiagRect_mulVec_apply
#print axioms HOFVM.PFRTTri.blockDiagRect_transpose
#print axioms HOFVM.PFRTTri.globalWeakDivergenceMomentRT1_apply
#print axioms HOFVM.PFRTTri.globalWeakDivergenceLoadResidualRT1_apply
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT1_apply
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT1_apply_integral
#print axioms HOFVM.PFRTTri.globalWeakDivergenceLoadResidualRT1_eq_loadMomentMatrix
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT1_eq_loadMomentMatrix
#print axioms HOFVM.PFRTTri.globalWeakDivergenceLoadResidualRT1_add
#print axioms HOFVM.PFRTTri.globalWeakDivergenceLoadResidualRT1_smul
#print axioms HOFVM.PFRTTri.globalWeakDivergenceLoadResidualRT1Functional
#print axioms HOFVM.PFRTTri.rt1FluxInterpCoeff_add
#print axioms HOFVM.PFRTTri.rt1FluxInterpCoeff_smul
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT1_add
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT1_smul
#print axioms HOFVM.PFRTTri.globalInterpolationDivergenceResidualRT1_apply
#print axioms HOFVM.PFRTTri.globalInterpolationDivergenceResidualRT1_eq_sub
#print axioms HOFVM.PFRTTri.globalInterpolationDivergenceResidualRT1_basisLin
#print axioms HOFVM.PFRTTri.rt1WeakDivergenceLoadResidual_basisLinRT1R_of_load_eq_neg_div
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT1_basisLin_of_load
#print axioms HOFVM.PFRTTri.globalWeakDivergenceMomentRT2_apply
#print axioms HOFVM.PFRTTri.globalWeakDivergenceLoadResidualRT2_apply
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT2_apply
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT2_apply_integral
#print axioms HOFVM.PFRTTri.globalWeakDivergenceLoadResidualRT2_eq_loadMomentMatrix
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT2_eq_loadMomentMatrix
#print axioms HOFVM.PFRTTri.globalWeakDivergenceLoadResidualRT2_add
#print axioms HOFVM.PFRTTri.globalWeakDivergenceLoadResidualRT2_smul
#print axioms HOFVM.PFRTTri.globalWeakDivergenceLoadResidualRT2Functional
#print axioms HOFVM.PFRTTri.rt2FluxInterpCoeff_add
#print axioms HOFVM.PFRTTri.rt2FluxInterpCoeff_smul
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT2_add
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT2_smul
#print axioms HOFVM.PFRTTri.globalInterpolationDivergenceResidualRT2_apply
#print axioms HOFVM.PFRTTri.globalInterpolationDivergenceResidualRT2_eq_sub
#print axioms HOFVM.PFRTTri.globalInterpolationDivergenceResidualRT2_basisLin
#print axioms HOFVM.PFRTTri.rt2WeakDivergenceLoadResidual_basisLinRT2R_of_load_eq_neg_div
#print axioms HOFVM.PFRTTri.globalInterpolationWeakDivergenceLoadResidualRT2_basisLin_of_load
