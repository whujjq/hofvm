/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGlobalBlockAssembly
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Global coupled finite-cell assembly

`ReferenceGlobalBlockAssembly.lean` assembles independent local cell KKT
systems into a block-diagonal product: the constraints never link different
cells.  This file adds the first genuinely *coupled* global assembly step.

The main objects are:

* `QuadPosDefGen`: symmetric positive definiteness on an arbitrary finite index
  type (not only `Fin n`);
* `kktMapGen`: the mixed saddle-point KKT map on arbitrary finite index types,
  proved bijective for SPD flux mass and injective constraint matrix;
* the block-diagonal global mass `blockDiagMatrix W`, proved SPD globally;
* a generic continuity constraint `C : Matrix (Cell × Fin nq) (Fin nc) ℝ`, and
  the stacked constraint matrix `stackedConstraint B C`, which combines the
  local pressure blocks `blockDiagRect B` with `C` in a single column block;
* `global_coupled_kkt_bijective` and `global_coupled_kkt_exists_unique`:
  if the stacked constraint has injective `mulVec`, then the globally coupled
  KKT system with block-diagonal mass is bijective and uniquely solvable for
  every right-hand side;
* a non-vacuous concrete instance with two local `RT_1` cells, their concrete
  local pressure constraint matrix `constraintMatrixRT1`, and one actual
  two-cell continuity row coupling a flux degree of freedom across cells.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Generic finite-index SPD and KKT -/

/-- Symmetric positive definiteness on an arbitrary finite index type. -/
def QuadPosDefGen {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) : Prop :=
  Wᵀ = W ∧ ∀ x : ι → ℝ, x ≠ 0 → 0 < dotProduct x (W.mulVec x)

theorem QuadPosDefGen.mulVec_eq_zero {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hW : QuadPosDefGen W) {x : ι → ℝ}
    (hx : W.mulVec x = 0) : x = 0 := by
  by_contra hne
  have hpos := hW.2 x hne
  rw [hx, dotProduct_zero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- Bilinear-form identity `u ⬝ᵥ (B *ᵥ v) = (Bᵀ *ᵥ u) ⬝ᵥ v`. -/
theorem dotProduct_mulVec_transpose_apply {ι ν : Type*} [Fintype ι] [Fintype ν]
    (B : Matrix ι ν ℝ) (u : ι → ℝ) (v : ν → ℝ) :
    dotProduct u (B.mulVec v) = dotProduct (Bᵀ.mulVec u) v := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    mul_comm]

/-- Generalized mixed saddle-point KKT map on arbitrary finite index types. -/
def kktMapGen {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ)
    (z : (ι → ℝ) × (ν → ℝ)) : (ι → ℝ) × (ν → ℝ) :=
  (W.mulVec z.1 - B.mulVec z.2, -(Bᵀ.mulVec z.1))

/-- Homogeneous generalized KKT system has only the zero solution. -/
theorem kktMapGen_eq_zero_iff {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec))
    (z : (ι → ℝ) × (ν → ℝ)) :
    kktMapGen W B z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have h1 : W.mulVec z.1 = B.mulVec z.2 :=
      sub_eq_zero.1 (Prod.ext_iff.1 hz).1
    have h2 : Bᵀ.mulVec z.1 = 0 :=
      neg_eq_zero.1 (Prod.ext_iff.1 hz).2
    have hdot : dotProduct z.1 (W.mulVec z.1) = 0 := by
      rw [h1, dotProduct_mulVec_transpose_apply B z.1 z.2, h2]
      simp
    have hz1 : z.1 = 0 := by
      by_contra hne
      have hpos := hW.2 z.1 hne
      rw [hdot] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    have hz2 : z.2 = 0 := by
      apply hB
      rw [Matrix.mulVec_zero, ← h1, hz1, Matrix.mulVec_zero]
    exact Prod.ext hz1 hz2
  · intro hz
    rw [hz]
    simp [kktMapGen]

/-- Generalized KKT map is injective for SPD mass and injective constraints. -/
theorem kktMapGen_injective {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec)) :
    Function.Injective (kktMapGen W B) := by
  intro z z' hzz'
  have hsub : kktMapGen W B (z - z') = 0 := by
    have hlin : kktMapGen W B (z - z') = kktMapGen W B z - kktMapGen W B z' := by
      apply Prod.ext
      · funext i
        simp [kktMapGen, Matrix.mulVec_sub]
        abel
      · funext j
        simp [kktMapGen, Matrix.mulVec_sub]
        abel
    rw [hlin, hzz', sub_self]
  exact sub_eq_zero.1 ((kktMapGen_eq_zero_iff hW hB (z - z')).1 hsub)

noncomputable def kktLinearGen {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) :
    ((ι → ℝ) × (ν → ℝ)) →ₗ[ℝ] ((ι → ℝ) × (ν → ℝ)) where
  toFun := kktMapGen W B
  map_add' := by
    intro z w
    apply Prod.ext
    · funext i
      simp [kktMapGen, Matrix.mulVec_add]
      abel
    · funext j
      simp [kktMapGen, Matrix.mulVec_add]
      abel
  map_smul' := by
    intro s z
    apply Prod.ext
    · funext i
      simp [kktMapGen, Matrix.mulVec_smul]
      ring
    · funext j
      simp [kktMapGen, Matrix.mulVec_smul]

/-- Generalized KKT map is bijective for SPD mass and injective constraints. -/
theorem kktMapGen_bijective {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective (B.mulVec)) :
    Function.Bijective (kktMapGen W B) := by
  refine ⟨kktMapGen_injective hW hB, ?_⟩
  have hinj : Function.Injective (kktLinearGen W B) := kktMapGen_injective hW hB
  exact LinearMap.injective_iff_surjective.mp hinj

/-- The original `QuadPosDef` is the `Fin n` specialization of `QuadPosDefGen`. -/
theorem QuadPosDefGen.of_fin {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : QuadPosDef W) : QuadPosDefGen W := hW

/-! ## Global block-diagonal mass -/

/-- Block-diagonal assembly of locally SPD cell mass matrices is globally SPD. -/
theorem blockDiagMatrix_quadPosDefGen
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {n : ℕ}
    (W : Cell → Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ c, QuadPosDef (W c)) :
    QuadPosDefGen (blockDiagMatrix W) := by
  refine ⟨?_, ?_⟩
  · exact blockDiagMatrix_symm W (fun c => (hW c).1)
  · intro v hv
    exact blockDiagMatrix_quadratic_pos W (fun c => (hW c).2) v hv

theorem blockDiagMatrix_quadPosDefGen_symm
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {n : ℕ}
    (W : Cell → Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ c, QuadPosDef (W c)) :
    (blockDiagMatrix W)ᵀ = blockDiagMatrix W :=
  (blockDiagMatrix_quadPosDefGen W hW).1

theorem blockDiagMatrix_quadPosDefGen_pos
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {n : ℕ}
    (W : Cell → Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ c, QuadPosDef (W c))
    (v : Cell × Fin n → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v ((blockDiagMatrix W).mulVec v) :=
  (blockDiagMatrix_quadPosDefGen W hW).2 v hv

/-! ## Coupled stacked constraints and global KKT -/

/-- Stack local pressure constraints `blockDiagRect B` with a global continuity
constraint `C` in one column block. -/
noncomputable def stackedConstraint {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {nq nu nc : ℕ} (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ) :
    Matrix (Cell × Fin nq) (Sum (Cell × Fin nu) (Fin nc)) ℝ :=
  Matrix.fromCols (blockDiagRect B) C

/-- Action of the stacked constraint on a pair of local and continuity
multiplier coefficients. -/
theorem stackedConstraint_mulVec
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {nq nu nc : ℕ} (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (u : Sum (Cell × Fin nu) (Fin nc) → ℝ) :
    (stackedConstraint B C).mulVec u =
      (blockDiagRect B).mulVec (fun x => u (Sum.inl x)) +
        C.mulVec (fun k => u (Sum.inr k)) := by
  simp [stackedConstraint, Matrix.fromCols_mulVec, Function.comp_def]

/-- Sufficient criterion for injectivity of the stacked constraint: local
constraint injectivity plus the absence of a nonzero continuity multiplier
lying in the local constraint column space. -/
theorem stackedConstraint_mulVec_injective_of_separation
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {nq nu nc : ℕ} (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (hB : Function.Injective (blockDiagRect B).mulVec)
    (hsep : ∀ (uL : Cell × Fin nu → ℝ) (uC : Fin nc → ℝ),
      (blockDiagRect B).mulVec uL + C.mulVec uC = 0 → uC = 0) :
    Function.Injective (stackedConstraint B C).mulVec := by
  intro u v huv
  have hzero : (stackedConstraint B C).mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  rw [stackedConstraint_mulVec] at hzero
  have hC0 : (fun k : Fin nc => (u - v) (Sum.inr k)) = 0 :=
    hsep (fun x => (u - v) (Sum.inl x)) (fun k => (u - v) (Sum.inr k)) hzero
  have hL0 : (fun x : Cell × Fin nu => (u - v) (Sum.inl x)) = 0 := by
    rw [hC0, Matrix.mulVec_zero, add_zero] at hzero
    have hzero' : (blockDiagRect B).mulVec
        (fun x : Cell × Fin nu => (u - v) (Sum.inl x)) =
        (blockDiagRect B).mulVec 0 := by
      simpa using hzero
    exact hB hzero'
  have hCeq : (fun k : Fin nc => u (Sum.inr k)) =
      (fun k : Fin nc => v (Sum.inr k)) := by
    funext k
    have hk := congrFun hC0 k
    simp at hk
    exact sub_eq_zero.1 hk
  funext z
  rcases z with x | k
  · have hx := congrFun hL0 x
    simp at hx
    exact sub_eq_zero.1 hx
  · exact congrFun hCeq k

/-- Generic finite-mesh coupled assembly: SPD local mass blocks, injective
stacked local+continuity constraints, block-diagonal global mass. -/
theorem global_coupled_kkt_bijective
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (hW : ∀ c, QuadPosDef (W c))
    (hBstack : Function.Injective (stackedConstraint B C).mulVec) :
    Function.Bijective
      (kktMapGen (blockDiagMatrix W) (stackedConstraint B C)) :=
  kktMapGen_bijective (blockDiagMatrix_quadPosDefGen W hW) hBstack

/-- Every right-hand side of the globally coupled KKT system has a unique
solution. -/
theorem global_coupled_kkt_exists_unique
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (hW : ∀ c, QuadPosDef (W c))
    (hBstack : Function.Injective (stackedConstraint B C).mulVec)
    (rhs : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)) :
    ∃! z : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ),
      kktMapGen (blockDiagMatrix W) (stackedConstraint B C) z = rhs := by
  have hb := global_coupled_kkt_bijective W B C hW hBstack
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

/-! ## Non-vacuous concrete continuity instance

Two local `RT_1` cells are coupled by one actual continuity row supported on
flux degree of freedom `0` in both cells:
`w (0, 0) - w (1, 0) = 0`.  This row is orthogonal to every local `RT_1`
pressure constraint row (row `0` of `constraintMatrixRT1` is zero), so the
continuity multiplier is forced to vanish and the stacked constraint remains
injective.  This is a concrete finite-rank computation, not an assumption.
-/

/-- Row `0` of the reference `RT_1` pressure constraint matrix is zero. -/
lemma constraintMatrixRT1_apply_zero (j : Fin 3) :
    constraintMatrixRT1 0 j = 0 := by
  fin_cases j <;> simp [constraintMatrixRT1, divergenceMatrixRT1]

/-- One two-cell continuity row: `flux(0,0) - flux(1,0) = 0`. -/
noncomputable def continuityExampleC : Matrix (Fin 2 × Fin 8) (Fin 1) ℝ :=
  fun x _ =>
    if x = ((0 : Fin 2), (0 : Fin 8)) then 1
    else if x = ((1 : Fin 2), (0 : Fin 8)) then -1
    else 0

/-- The concrete stacked constraint for two `RT_1` cells and one continuity row. -/
noncomputable def continuityExampleBstack :
    Matrix (Fin 2 × Fin 8) (Sum (Fin 2 × Fin 3) (Fin 1)) ℝ :=
  stackedConstraint (fun _ : Fin 2 => constraintMatrixRT1) continuityExampleC

/-- Evaluation of the concrete stacked constraint at the isolated flux row
`(cell 0, flux dof 0)`: local `RT_1` rows vanish there, leaving the continuity
multiplier. -/
lemma continuityExampleBstack_mulVec_row_zero
    (w : Sum (Fin 2 × Fin 3) (Fin 1) → ℝ) :
    (continuityExampleBstack.mulVec w) ((0 : Fin 2), (0 : Fin 8)) =
      w (Sum.inr (0 : Fin 1)) := by
  rw [continuityExampleBstack, stackedConstraint_mulVec]
  have hrow : ∀ (c : Fin 2 × Fin 3),
      (blockDiagRect (fun _ : Fin 2 => constraintMatrixRT1))
        ((0 : Fin 2), (0 : Fin 8)) c = 0 := by
    intro c
    obtain ⟨cell, j⟩ := c
    by_cases hc : (0 : Fin 2) = cell
    · subst hc
      simp [blockDiagRect, constraintMatrixRT1_apply_zero]
    · simp [blockDiagRect, hc]
  have hlocal :
      ((blockDiagRect (fun _ : Fin 2 => constraintMatrixRT1)).mulVec
        (fun x => w (Sum.inl x))) ((0 : Fin 2), (0 : Fin 8)) = 0 := by
    simp [Matrix.mulVec, dotProduct, hrow]
  have hcont :
      (continuityExampleC.mulVec (fun k => w (Sum.inr k)))
        ((0 : Fin 2), (0 : Fin 8)) = w (Sum.inr (0 : Fin 1)) := by
    simp [Matrix.mulVec, dotProduct, continuityExampleC]
  change ((blockDiagRect (fun _ : Fin 2 => constraintMatrixRT1)).mulVec
      (fun x => w (Sum.inl x))) ((0 : Fin 2), (0 : Fin 8)) +
      (continuityExampleC.mulVec (fun k => w (Sum.inr k)))
        ((0 : Fin 2), (0 : Fin 8)) = w (Sum.inr (0 : Fin 1))
  rw [hlocal, hcont, zero_add]

/-- The concrete two-cell stacked constraint has injective `mulVec` (full
column rank), verified by explicit finite coordinates. -/
theorem continuityExampleBstack_mulVec_injective :
    Function.Injective continuityExampleBstack.mulVec := by
  intro u v huv
  have hurow := continuityExampleBstack_mulVec_row_zero u
  have hvrow := continuityExampleBstack_mulVec_row_zero v
  have hCu : u (Sum.inr (0 : Fin 1)) = v (Sum.inr (0 : Fin 1)) := by
    rw [← hurow, ← hvrow, huv]
  have hCm :
      continuityExampleC.mulVec (fun k => u (Sum.inr k)) =
        continuityExampleC.mulVec (fun k => v (Sum.inr k)) := by
    funext x
    simp [Matrix.mulVec, dotProduct, continuityExampleC, hCu]
  have hlocal :
      (blockDiagRect (fun _ : Fin 2 => constraintMatrixRT1)).mulVec
          (fun x : Fin 2 × Fin 3 => u (Sum.inl x)) =
        (blockDiagRect (fun _ : Fin 2 => constraintMatrixRT1)).mulVec
          (fun x : Fin 2 × Fin 3 => v (Sum.inl x)) := by
    funext x
    have h := congrFun huv x
    simp only [continuityExampleBstack, stackedConstraint_mulVec] at h
    rw [hCm] at h
    exact add_right_cancel h
  have hLinj := blockDiagRect_mulVec_injective
    (fun _ : Fin 2 => constraintMatrixRT1)
    (fun _ => constraintMatrixRT1_mulVec_injective)
  have hL := hLinj hlocal
  funext x
  rcases x with x | k
  · exact congrFun hL x
  · have hk : k = (0 : Fin 1) := Subsingleton.elim k 0
    rw [hk]
    exact hCu

/-- Fully concrete coupled KKT bijectivity for two constant-tensor `RT_1`
cells with mass `rt1MassMatrix 1 0 1` and the continuity row above. -/
theorem continuityExample_kkt_bijective :
    Function.Bijective
      (kktMapGen
        (blockDiagMatrix (fun _ : Fin 2 => rt1MassMatrix 1 0 1))
        continuityExampleBstack) := by
  apply global_coupled_kkt_bijective
  · intro c
    exact rt1MassMatrix_quadPosDef (a := 1) (b := 0) (c := 1)
      (by norm_num) (by norm_num)
  · exact continuityExampleBstack_mulVec_injective

/-- Existence and uniqueness for every right-hand side of the concrete
two-cell coupled KKT system. -/
theorem continuityExample_kkt_exists_unique
    (rhs : (Fin 2 × Fin 8 → ℝ) × (Sum (Fin 2 × Fin 3) (Fin 1) → ℝ)) :
    ∃! z : (Fin 2 × Fin 8 → ℝ) × (Sum (Fin 2 × Fin 3) (Fin 1) → ℝ),
      kktMapGen
        (blockDiagMatrix (fun _ : Fin 2 => rt1MassMatrix 1 0 1))
        continuityExampleBstack z = rhs := by
  have hb := continuityExample_kkt_bijective
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.QuadPosDefGen.mulVec_eq_zero
#print axioms HOFVM.PFRTTri.dotProduct_mulVec_transpose_apply
#print axioms HOFVM.PFRTTri.kktMapGen_eq_zero_iff
#print axioms HOFVM.PFRTTri.kktMapGen_injective
#print axioms HOFVM.PFRTTri.kktMapGen_bijective
#print axioms HOFVM.PFRTTri.QuadPosDefGen.of_fin
#print axioms HOFVM.PFRTTri.blockDiagMatrix_quadPosDefGen
#print axioms HOFVM.PFRTTri.blockDiagMatrix_quadPosDefGen_symm
#print axioms HOFVM.PFRTTri.blockDiagMatrix_quadPosDefGen_pos
#print axioms HOFVM.PFRTTri.stackedConstraint_mulVec
#print axioms HOFVM.PFRTTri.stackedConstraint_mulVec_injective_of_separation
#print axioms HOFVM.PFRTTri.global_coupled_kkt_bijective
#print axioms HOFVM.PFRTTri.global_coupled_kkt_exists_unique
#print axioms HOFVM.PFRTTri.constraintMatrixRT1_apply_zero
#print axioms HOFVM.PFRTTri.continuityExampleBstack_mulVec_row_zero
#print axioms HOFVM.PFRTTri.continuityExampleBstack_mulVec_injective
#print axioms HOFVM.PFRTTri.continuityExample_kkt_bijective
#print axioms HOFVM.PFRTTri.continuityExample_kkt_exists_unique
