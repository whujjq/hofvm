/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePhysicalLoad
import HOFVM.PFRTTri.ReferenceGlobalCoupledAssembly
import HOFVM.PFRTTri.ReferenceWeakConstraintBridge

/-!
# Global finite-cell load assembly for the mixed RT scheme

`ReferencePhysicalLoad.lean` defines the per-reference-cell pressure load
vectors `loadVectorP1` and `loadVectorP2`.  Because every cell of a finite mesh
is identified with the same reference triangle, the global pressure load vector
is obtained by assembling these local moment vectors cell by cell.

This file adds:

* `globalLoadVectorP1` / `globalLoadVectorP2`, the global pressure load vectors
  on `Cell × Fin 3` and `Cell × Fin 6` assembled from per-cell polynomial
  source data `f : Cell → R2PolyR`;
* linearity of these global vectors in the source data, both pointwise and as
  linear maps (`globalLoadFunctionalP1` / `globalLoadFunctionalP2`);
* compatibility with block-diagonal pressure constraints: the block-diagonal
  load moments are the block diagonal of the local load moment matrices, the
  block-diagonal weak constraints factor through them exactly as in the
  reference cell, and the global load vector forms the expected cellwise sum
  against pressure multipliers;
* the global source right-hand sides `globalSourceRHSRT1` /
  `globalSourceRHSRT2`, consisting of an arbitrary prescribed flux/load block
  and the assembled pressure load vector;
* existence and uniqueness for the block-diagonal RT1/RT2 KKT systems (and for
  the block-diagonal reduced/weak-constraint KKT systems) under the existing
  cellwise SPD and injective-constraint hypotheses.

Scope caveat.  This is the assembled *cell-load* right-hand side only.  It does
not yet include the global continuity/boundary coupling of
`ReferenceGlobalCoupledAssembly.lean`: for a fully coupled stacked constraint
`stackedConstraint B C`, the RHS flux block would need an additional
boundary/continuity lifting contribution, and the pressure and continuity
multiplier blocks are coupled.  The full coupled source RHS shift and its
assembly are left as a separate obligation.
-/

namespace HOFVM.PFRTTri

open MvPolynomial Matrix
open scoped BigOperators

/-! ## Global pressure load vectors -/

/-- Global `P_1` pressure load vector assembled from per-cell reference load
moments: on cell `c` it is `loadVectorP1 (f c)`. -/
noncomputable def globalLoadVectorP1 {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) : Cell × Fin 3 → ℝ :=
  fun x => loadVectorP1 (f x.1) x.2

/-- Global `P_2` pressure load vector assembled from per-cell reference load
moments: on cell `c` it is `loadVectorP2 (f c)`. -/
noncomputable def globalLoadVectorP2 {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) : Cell × Fin 6 → ℝ :=
  fun x => loadVectorP2 (f x.1) x.2

lemma globalLoadVectorP1_apply {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (i : Fin 3) :
    globalLoadVectorP1 f (c, i) = loadVectorP1 (f c) i := rfl

lemma globalLoadVectorP2_apply {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (i : Fin 6) :
    globalLoadVectorP2 f (c, i) = loadVectorP2 (f c) i := rfl

/-! ## Linearity in the cellwise source data -/

lemma globalLoadVectorP1_add {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f g : Cell → R2PolyR) :
    globalLoadVectorP1 (f + g) = globalLoadVectorP1 f + globalLoadVectorP1 g := by
  funext x
  rcases x with ⟨c, i⟩
  exact congrFun (loadVectorP1_add (f c) (g c)) i

lemma globalLoadVectorP1_smul {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (f : Cell → R2PolyR) :
    globalLoadVectorP1 (a • f) = a • globalLoadVectorP1 f := by
  funext x
  rcases x with ⟨c, i⟩
  have h := congrFun (loadVectorP1_smul a (f c)) i
  simpa [globalLoadVectorP1, Pi.smul_apply, smul_eq_mul] using h

lemma globalLoadVectorP2_add {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f g : Cell → R2PolyR) :
    globalLoadVectorP2 (f + g) = globalLoadVectorP2 f + globalLoadVectorP2 g := by
  funext x
  rcases x with ⟨c, i⟩
  exact congrFun (loadVectorP2_add (f c) (g c)) i

lemma globalLoadVectorP2_smul {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a : ℝ) (f : Cell → R2PolyR) :
    globalLoadVectorP2 (a • f) = a • globalLoadVectorP2 f := by
  funext x
  rcases x with ⟨c, i⟩
  have h := congrFun (loadVectorP2_smul a (f c)) i
  simpa [globalLoadVectorP2, Pi.smul_apply, smul_eq_mul] using h

/-- Global `P_1` pressure load functional `f ↦ (loadVectorP1 (f c))_c`. -/
noncomputable def globalLoadFunctionalP1 {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    (Cell → R2PolyR) →ₗ[ℝ] (Cell × Fin 3 → ℝ) where
  toFun := globalLoadVectorP1
  map_add' := globalLoadVectorP1_add
  map_smul' := globalLoadVectorP1_smul

/-- Global `P_2` pressure load functional `f ↦ (loadVectorP2 (f c))_c`. -/
noncomputable def globalLoadFunctionalP2 {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    (Cell → R2PolyR) →ₗ[ℝ] (Cell × Fin 6 → ℝ) where
  toFun := globalLoadVectorP2
  map_add' := globalLoadVectorP2_add
  map_smul' := globalLoadVectorP2_smul

/-! ## Pairing with block-diagonal pressure multipliers -/

/-- Dot product decomposition of the assembled `P_1` load vector. -/
theorem globalLoadVectorP1_dot {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 3 → ℝ) :
    dotProduct (globalLoadVectorP1 f) u =
      ∑ c : Cell, ∑ i : Fin 3, u (c, i) * loadVectorP1 (f c) i := by
  simp [dotProduct, globalLoadVectorP1, Fintype.sum_prod_type, mul_comm]

/-- Dot product decomposition of the assembled `P_2` load vector. -/
theorem globalLoadVectorP2_dot {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (u : Cell × Fin 6 → ℝ) :
    dotProduct (globalLoadVectorP2 f) u =
      ∑ c : Cell, ∑ i : Fin 6, u (c, i) * loadVectorP2 (f c) i := by
  simp [dotProduct, globalLoadVectorP2, Fintype.sum_prod_type, mul_comm]

/-- The global `P_1` load pairing against a cellwise pressure multiplier is the
sum of the per-cell load pairings against the corresponding pressure
polynomials. -/
theorem globalLoadVectorP1_dot_pressurePoly {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (f : Cell → R2PolyR) (u : Cell × Fin 3 → ℝ) :
    dotProduct (globalLoadVectorP1 f) u =
      ∑ c : Cell, triIntegralR (f c * pressurePolyP1 (fun i => u (c, i))) := by
  rw [globalLoadVectorP1_dot]
  apply Finset.sum_congr rfl
  intro c _
  exact loadVectorP1_dot_pressurePoly (f c) (fun i => u (c, i))

/-- The global `P_2` load pairing against a cellwise pressure multiplier is the
sum of the per-cell load pairings against the corresponding pressure
polynomials. -/
theorem globalLoadVectorP2_dot_pressurePoly {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] (f : Cell → R2PolyR) (u : Cell × Fin 6 → ℝ) :
    dotProduct (globalLoadVectorP2 f) u =
      ∑ c : Cell, triIntegralR (f c * pressurePolyP2 (fun i => u (c, i))) := by
  rw [globalLoadVectorP2_dot]
  apply Finset.sum_congr rfl
  intro c _
  exact loadVectorP2_dot_pressurePoly (f c) (fun i => u (c, i))

/-! ## Block-diagonal load moment matrices and weak constraints -/

/-- Product of two block-diagonal rectangular matrices is block-diagonal with
cellwise products. -/
theorem blockDiagRect_mul_blockDiagRect
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {nq nu nw : ℕ} (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (M : Cell → Matrix (Fin nu) (Fin nw) ℝ) :
    blockDiagRect B * blockDiagRect M =
      blockDiagRect (fun c => B c * M c) := by
  ext x y
  rcases x with ⟨c, i⟩
  rcases y with ⟨d, k⟩
  by_cases hcd : c = d
  · subst hcd
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [blockDiagRect]
    have hterm : ∀ c' : Cell,
        (∑ j : Fin nu,
          (if c = c' then B c i j else 0) *
            (if c' = c then M c' j k else 0)) =
          if c = c' then (B c * M c) i k else 0 := by
      intro c'
      by_cases h : c = c'
      · subst h
        simp [Matrix.mul_apply]
      · simp [h]
    simp only [hterm]
    simp
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hzero : (∑ c' : Cell, ∑ j : Fin nu,
        (if c = c' then B c i j else 0) *
          (if c' = d then M c' j k else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro c' _
      apply Finset.sum_eq_zero
      intro j _
      by_cases h1 : c = c'
      · subst h1
        simp [hcd]
      · simp [h1]
    simp only [blockDiagRect]
    rw [hzero]
    simp [hcd]

/-- Block-diagonal `P_1` load moment matrix. -/
noncomputable def globalLoadMomentMatrixP1 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ :=
  blockDiagRect (fun _ : Cell => loadMomentMatrixP1)

/-- Block-diagonal `P_2` load moment matrix. -/
noncomputable def globalLoadMomentMatrixP2 {Cell : Type*} [Fintype Cell]
    [DecidableEq Cell] : Matrix (Cell × Fin 6) (Cell × Fin 6) ℝ :=
  blockDiagRect (fun _ : Cell => loadMomentMatrixP2)

/-- The block-diagonal weak `RT_1` pressure constraint factors through the
block-diagonal `P_1` load moment matrix. -/
theorem blockDiagWeakConstraintRT1_eq_mul_loadMomentMatrix
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    blockDiagRect (fun _ : Cell => weakConstraintMatrixRT1) =
      blockDiagRect (fun _ : Cell => constraintMatrixRT1) *
        globalLoadMomentMatrixP1 := by
  rw [globalLoadMomentMatrixP1, blockDiagRect_mul_blockDiagRect]
  simp [weakConstraintMatrixRT1_eq_constraintMatrixRT1_mul_loadMomentMatrix]

/-- The block-diagonal weak `RT_2` pressure constraint factors through the
block-diagonal `P_2` load moment matrix. -/
theorem blockDiagWeakConstraintRT2_eq_mul_loadMomentMatrix
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    blockDiagRect (fun _ : Cell => weakConstraintMatrixRT2) =
      blockDiagRect (fun _ : Cell => constraintMatrixRT2R) *
        globalLoadMomentMatrixP2 := by
  rw [globalLoadMomentMatrixP2, blockDiagRect_mul_blockDiagRect]
  simp [weakConstraintMatrixRT2_eq_constraintMatrixRT2R_mul_loadMomentMatrix]

/-! ## Global source right-hand sides -/

/-- Global `RT_1` source right-hand side: arbitrary prescribed flux/load block
plus the assembled `P_1` pressure load vector. -/
noncomputable def globalSourceRHSRT1 {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (fFlux : Cell × Fin 8 → ℝ) (f : Cell → R2PolyR) :
    (Cell × Fin 8 → ℝ) × (Cell × Fin 3 → ℝ) :=
  (fFlux, globalLoadVectorP1 f)

/-- Global `RT_2` source right-hand side: arbitrary prescribed flux/load block
plus the assembled `P_2` pressure load vector. -/
noncomputable def globalSourceRHSRT2 {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (fFlux : Cell × Fin 15 → ℝ) (f : Cell → R2PolyR) :
    (Cell × Fin 15 → ℝ) × (Cell × Fin 6 → ℝ) :=
  (fFlux, globalLoadVectorP2 f)

/-- The global `RT_1` load functional `f ↦ (0, globalLoadVectorP1 f)`. -/
noncomputable def globalLoadFunctionalRT1 {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    (Cell → R2PolyR) →ₗ[ℝ] ((Cell × Fin 8 → ℝ) × (Cell × Fin 3 → ℝ)) where
  toFun f := (0, globalLoadVectorP1 f)
  map_add' f g := by
    apply Prod.ext
    · simp
    · simp [globalLoadVectorP1_add]
  map_smul' a f := by
    apply Prod.ext
    · simp
    · simp [globalLoadVectorP1_smul]

/-- The global `RT_2` load functional `f ↦ (0, globalLoadVectorP2 f)`. -/
noncomputable def globalLoadFunctionalRT2 {Cell : Type*} [Fintype Cell] [DecidableEq Cell] :
    (Cell → R2PolyR) →ₗ[ℝ] ((Cell × Fin 15 → ℝ) × (Cell × Fin 6 → ℝ)) where
  toFun f := (0, globalLoadVectorP2 f)
  map_add' f g := by
    apply Prod.ext
    · simp
    · simp [globalLoadVectorP2_add]
  map_smul' a f := by
    apply Prod.ext
    · simp
    · simp [globalLoadVectorP2_smul]

lemma globalSourceRHSRT1_eq_add {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (fFlux : Cell × Fin 8 → ℝ) (f : Cell → R2PolyR) :
    globalSourceRHSRT1 fFlux f = (fFlux, 0) + globalLoadFunctionalRT1 f := by
  apply Prod.ext
  · simp [globalSourceRHSRT1, globalLoadFunctionalRT1]
  · funext i
    simp [globalSourceRHSRT1, globalLoadFunctionalRT1]

lemma globalSourceRHSRT2_eq_add {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (fFlux : Cell × Fin 15 → ℝ) (f : Cell → R2PolyR) :
    globalSourceRHSRT2 fFlux f = (fFlux, 0) + globalLoadFunctionalRT2 f := by
  apply Prod.ext
  · simp [globalSourceRHSRT2, globalLoadFunctionalRT2]
  · funext i
    simp [globalSourceRHSRT2, globalLoadFunctionalRT2]

/-! ## Solvability of the block-diagonal global KKT systems -/

/-- Global block-diagonal KKT bijectivity from cellwise SPD mass and injective
cellwise constraints. -/
theorem global_block_diag_kkt_bijective
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (hW : ∀ c, QuadPosDef (W c))
    (hB : ∀ c, Function.Injective (B c).mulVec) :
    Function.Bijective (kktMapGen (blockDiagMatrix W) (blockDiagRect B)) :=
  kktMapGen_bijective (blockDiagMatrix_quadPosDefGen W hW)
    (blockDiagRect_mulVec_injective B hB)

/-- Global block-diagonal KKT existence and uniqueness for every right-hand
side. -/
theorem global_block_diag_kkt_exists_unique
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (hW : ∀ c, QuadPosDef (W c))
    (hB : ∀ c, Function.Injective (B c).mulVec)
    (rhs : (Cell × Fin nq → ℝ) × (Cell × Fin nu → ℝ)) :
    ∃! z : (Cell × Fin nq → ℝ) × (Cell × Fin nu → ℝ),
      kktMapGen (blockDiagMatrix W) (blockDiagRect B) z = rhs := by
  have hb := global_block_diag_kkt_bijective W B hW hB
  obtain ⟨z, hz⟩ := hb.2 rhs
  exact ⟨z, hz, fun w hw => hb.1 (by rw [hw, hz])⟩

/-- Unique solvability of the global block-diagonal `RT_1` KKT system for the
assembled source right-hand side. -/
theorem global_block_diag_rt1_source_kkt_exists_unique
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (fFlux : Cell × Fin 8 → ℝ) (f : Cell → R2PolyR) :
    ∃! z : (Cell × Fin 8 → ℝ) × (Cell × Fin 3 → ℝ),
      kktMapGen
        (blockDiagMatrix (fun _ : Cell => rt1MassMatrix a b c))
        (blockDiagRect (fun _ : Cell => constraintMatrixRT1)) z =
        globalSourceRHSRT1 fFlux f :=
  global_block_diag_kkt_exists_unique
    (fun _ : Cell => rt1MassMatrix a b c)
    (fun _ : Cell => constraintMatrixRT1)
    (fun _ => rt1MassMatrix_quadPosDef ha hdet)
    (fun _ => constraintMatrixRT1_mulVec_injective)
    (globalSourceRHSRT1 fFlux f)

/-- Unique solvability of the global block-diagonal `RT_2` KKT system for the
assembled source right-hand side. -/
theorem global_block_diag_rt2_source_kkt_exists_unique
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (fFlux : Cell × Fin 15 → ℝ) (f : Cell → R2PolyR) :
    ∃! z : (Cell × Fin 15 → ℝ) × (Cell × Fin 6 → ℝ),
      kktMapGen
        (blockDiagMatrix (fun _ : Cell => rt2MassMatrix a b c))
        (blockDiagRect (fun _ : Cell => constraintMatrixRT2R)) z =
        globalSourceRHSRT2 fFlux f :=
  global_block_diag_kkt_exists_unique
    (fun _ : Cell => rt2MassMatrix a b c)
    (fun _ : Cell => constraintMatrixRT2R)
    (fun _ => rt2MassMatrix_quadPosDef ha hdet)
    (fun _ => constraintMatrixRT2R_mulVec_injective)
    (globalSourceRHSRT2 fFlux f)

/-! ## Block-diagonal reduced / weak-constraint KKT systems -/

/-- Global block-diagonal reduced KKT existence and uniqueness for a common
reduction map `F`. -/
theorem global_reduced_block_diag_kkt_exists_unique
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nf : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (F : Matrix (Fin nq) (Fin nf) ℝ)
    (hW : ∀ c, QuadPosDef (W c))
    (hF : Function.Injective F.mulVec)
    (hBF : ∀ c, Function.Injective ((Fᵀ * B c).mulVec))
    (rhs : (Cell × Fin nf → ℝ) × (Cell × Fin nu → ℝ)) :
    ∃! z : (Cell × Fin nf → ℝ) × (Cell × Fin nu → ℝ),
      kktMapGen
        (blockDiagMatrix (fun c => Fᵀ * W c * F))
        (blockDiagRect (fun c => Fᵀ * B c)) z = rhs := by
  have hWF : ∀ c, QuadPosDef (Fᵀ * W c * F) := by
    intro c
    refine ⟨?_, ?_⟩
    · simp [Matrix.transpose_mul, (hW c).1, Matrix.mul_assoc]
    · intro x hx
      have hFx : F.mulVec x ≠ 0 := by
        intro h0
        exact hx (hF (by simpa using h0))
      have hquad : dotProduct x ((Fᵀ * W c * F).mulVec x) =
          dotProduct (F.mulVec x) (W c |>.mulVec (F.mulVec x)) := by
        rw [show Fᵀ * W c * F = Fᵀ * (W c * F) by rw [Matrix.mul_assoc],
          ← Matrix.mulVec_mulVec]
        have htw : dotProduct x (Fᵀ.mulVec ((W c * F).mulVec x)) =
            dotProduct (F.mulVec x) ((W c * F).mulVec x) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [htw, ← Matrix.mulVec_mulVec]
      rw [hquad]
      exact (hW c).2 (F.mulVec x) hFx
  exact global_block_diag_kkt_exists_unique
    (fun c => Fᵀ * W c * F)
    (fun c => Fᵀ * B c)
    hWF hBF rhs

/-- Unique solvability of the global block-diagonal reduced `RT_1`
weak-constraint KKT system with the assembled `P_1` load right-hand side. -/
theorem global_reduced_rt1_weak_source_kkt_exists_unique
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (fFlux : Cell × Fin 6 → ℝ) (f : Cell → R2PolyR) :
    ∃! z : (Cell × Fin 6 → ℝ) × (Cell × Fin 3 → ℝ),
      kktMapGen
        (blockDiagMatrix (fun _ : Cell => Fᵀ * rt1MassMatrix a b c * F))
        (blockDiagRect (fun _ : Cell => Fᵀ * weakConstraintMatrixRT1)) z =
        (fFlux, globalLoadVectorP1 f) :=
  global_reduced_block_diag_kkt_exists_unique
    (fun _ : Cell => rt1MassMatrix a b c)
    (fun _ : Cell => weakConstraintMatrixRT1)
    F
    (fun _ => rt1MassMatrix_quadPosDef ha hdet)
    F_mulVec_injective
    (fun _ => F_transpose_weakConstraintMatrixRT1_mulVec_injective)
    (fFlux, globalLoadVectorP1 f)

/-- Unique solvability of the global block-diagonal reduced `RT_2`
weak-constraint KKT system with the assembled `P_2` load right-hand side. -/
theorem global_reduced_rt2_weak_source_kkt_exists_unique
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (fFlux : Cell × Fin 12 → ℝ) (f : Cell → R2PolyR) :
    ∃! z : (Cell × Fin 12 → ℝ) × (Cell × Fin 6 → ℝ),
      kktMapGen
        (blockDiagMatrix (fun _ : Cell => FRT2ᵀ * rt2MassMatrix a b c * FRT2))
        (blockDiagRect (fun _ : Cell => FRT2ᵀ * weakConstraintMatrixRT2)) z =
        (fFlux, globalLoadVectorP2 f) :=
  global_reduced_block_diag_kkt_exists_unique
    (fun _ : Cell => rt2MassMatrix a b c)
    (fun _ : Cell => weakConstraintMatrixRT2)
    FRT2
    (fun _ => rt2MassMatrix_quadPosDef ha hdet)
    FRT2_mulVec_injective
    (fun _ => F_transpose_weakConstraintMatrixRT2_mulVec_injective)
    (fFlux, globalLoadVectorP2 f)

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.globalLoadVectorP1_add
#print axioms HOFVM.PFRTTri.globalLoadVectorP1_smul
#print axioms HOFVM.PFRTTri.globalLoadVectorP2_add
#print axioms HOFVM.PFRTTri.globalLoadVectorP2_smul
#print axioms HOFVM.PFRTTri.globalLoadFunctionalP1
#print axioms HOFVM.PFRTTri.globalLoadFunctionalP2
#print axioms HOFVM.PFRTTri.globalLoadVectorP1_dot_pressurePoly
#print axioms HOFVM.PFRTTri.globalLoadVectorP2_dot_pressurePoly
#print axioms HOFVM.PFRTTri.blockDiagRect_mul_blockDiagRect
#print axioms HOFVM.PFRTTri.blockDiagWeakConstraintRT1_eq_mul_loadMomentMatrix
#print axioms HOFVM.PFRTTri.blockDiagWeakConstraintRT2_eq_mul_loadMomentMatrix
#print axioms HOFVM.PFRTTri.globalSourceRHSRT1
#print axioms HOFVM.PFRTTri.globalSourceRHSRT2
#print axioms HOFVM.PFRTTri.globalLoadFunctionalRT1
#print axioms HOFVM.PFRTTri.globalLoadFunctionalRT2
#print axioms HOFVM.PFRTTri.globalSourceRHSRT1_eq_add
#print axioms HOFVM.PFRTTri.globalSourceRHSRT2_eq_add
#print axioms HOFVM.PFRTTri.global_block_diag_kkt_bijective
#print axioms HOFVM.PFRTTri.global_block_diag_kkt_exists_unique
#print axioms HOFVM.PFRTTri.global_block_diag_rt1_source_kkt_exists_unique
#print axioms HOFVM.PFRTTri.global_block_diag_rt2_source_kkt_exists_unique
#print axioms HOFVM.PFRTTri.global_reduced_block_diag_kkt_exists_unique
#print axioms HOFVM.PFRTTri.global_reduced_rt1_weak_source_kkt_exists_unique
#print axioms HOFVM.PFRTTri.global_reduced_rt2_weak_source_kkt_exists_unique
