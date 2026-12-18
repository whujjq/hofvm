/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.KktAlgebra
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Macro pressure Schur complement SPD transfer for `pf-rt-polygon-macro`

This module formalizes a bounded algebraic bridge for the cell-centered
polygon macro RT/FVE format `pf-rt-polygon-macro` (spec
`research/energy/candidates/pf-rt-polygon-macro/spec.md`).  It is intentionally
*not* a convergence or mesh-uniform stability theorem.

The macro format keeps the original polygon `K` as the pressure/conservation
cell; a fixed ear-clipping auxiliary triangulation represents the flux inside
`K`, and one `P_r(K)` pressure block is kept per original polygon.  In the
adapter `py/fvm_research/adapters/pf_rt_polygon_macro.py` the fine constraint
matrix `B_fine`, the fine energy matrix `W`, and the macro pressure transfer `T`
satisfy

* `B_macro = B_fine * T` (adapter line `B = fctx["B"] @ T`),
* `f_macro = T^T * f_fine` (adapter line `f_r = T.T @ fctx["f_r"]`).

The generalized pressure Schur complement is `A = B_f^T W_ff^{-1} B_f` after
essential Neumann elimination (spec §5).  The algebraic transfer is:

1. **Congruence:** if `A_fine` is symmetric positive definite and `T` is
   injective (full column rank), then `T^T * A_fine * T` is symmetric positive
   definite and has trivial kernel (`congruence_quadPosDef`,
   `congruence_mulVec_eq_zero_iff`).
2. **Assembly identity:** `B_macro = B_fine * T` implies
   `schur W B_macro = T^T * schur W B_fine * T`
   (`schur_macro_eq_congruence`), so for SPD `W` and injective `B_fine` and `T`,
   `schur W (B_fine * T)` is SPD and has trivial kernel
   (`macro_schur_quadPosDef`, `macro_schur_kernel_trivial`).  The macro normal
   equation is the Galerkin projection of the fine normal equation
   (`macro_reduced_equation`).
3. **Block structure of the actual transfer:** `macroPressureTransfer` is the
   flattened form of the adapter's `T`: row `tau * np + i` and column
   `K * np + j` carry the local `np × np` coefficient matrix `localBlock tau`
   when `tau` is an auxiliary triangle owned by macro cell `K`, and `0`
   otherwise.  If every local block is injective and every macro cell owns at
   least one triangle (`owner` surjective), the global transfer is injective
   (`macroPressureTransfer_mulVec_injective`).
4. **Concrete local blocks for `r = 1, 2`:** `transferBlockRT1` and
   `transferBlockRT2` are the exact local coefficient matrices assembled by the
   adapter in `Qmons` order `(0,0),(0,1),(1,0)` (for `r=1`) and
   `(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)` (for `r=2`), expressed through
   `alpha = (v0 - c_K) / h_K` and `beta = J / h_K`.  Both are injective when
   `beta00 * beta11 - beta01 * beta10 ≠ 0`; in particular when the auxiliary
   triangle has nonzero Jacobian determinant and `h_K ≠ 0`
   (`transferBlockRT1_injective_of_triangle`,
   `transferBlockRT2_injective_of_triangle`).  These formulas were checked
   numerically against the adapter's assembled `T` on the `nonconvex_l_hanging`,
   `hanging` and `voronoi_mixed` meshes for `r=1,2` (max entry error `0`).

**What is NOT proved here (remaining format obligations):**

* `W_ff` (or `W`) SPD and `B_f` column rank are hypotheses, not discharged from
  the ear-clipping triangulation/RT basis;
* ear-clipping admissibility, positive auxiliary Jacobians and positive macro
  pressure scales are geometric hypotheses; only the `r=1,2` local block
  injectivity implication from them is proved here;
* surjectivity of `owner` (every macro cell owns a triangle) is a hypothesis;
* no mesh-uniform coercivity/SPD constant, no inf-sup stability, no
  approximation/consistency estimate, no convergence-order theorem, no
  arbitrary-polygon theorem, and no claim about the full KKT saddle matrix
  (which is not SPD; spec §5).

The SPD statements are about the pressure Schur complement only.
-/

namespace HOFVM.PFRTPolygonMacro

open Matrix
open scoped BigOperators
open HOFVM.PFRTTri

/-! ## 1. Congruence and SPD transfer -/

/-- Quadratic-form identity for a congruence `Tᵀ * A * T`:
`x ⬝ᵥ (Tᵀ A T) x = (T x) ⬝ᵥ A (T x)`. -/
theorem congruence_dotProduct {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) :
    dotProduct x ((Tᵀ * A * T).mulVec x) =
      dotProduct (T.mulVec x) (A.mulVec (T.mulVec x)) := by
  rw [show Tᵀ * A * T = Tᵀ * (A * T) by rw [Matrix.mul_assoc], ← Matrix.mulVec_mulVec]
  have htw : dotProduct x (Tᵀ.mulVec ((A * T).mulVec x)) =
      dotProduct (T.mulVec x) ((A * T).mulVec x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [htw, Matrix.mulVec_mulVec]

/-- Congruence of a symmetric matrix by `T` is symmetric. -/
theorem congruence_symm {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A)
    (T : Matrix (Fin n) (Fin m) ℝ) : (Tᵀ * A * T)ᵀ = Tᵀ * A * T := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
    Matrix.mul_assoc]

/-- **Congruence preserves symmetric positive definiteness.**
If `A` is SPD and `T` is injective/full column rank, then `Tᵀ * A * T` is SPD. -/
theorem congruence_quadPosDef {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : QuadPosDef A) {T : Matrix (Fin n) (Fin m) ℝ}
    (hT : Function.Injective T.mulVec) :
    QuadPosDef (Tᵀ * A * T) := by
  refine ⟨congruence_symm hA.1 T, ?_⟩
  intro x hx
  have hTx : T.mulVec x ≠ 0 := by
    intro h0
    exact hx (hT (by simpa using h0))
  rw [congruence_dotProduct]
  exact hA.2 (T.mulVec x) hTx

/-- **Congruence has trivial kernel.**  If `A` is SPD and `T` is injective, then
`Tᵀ * A * T` has the same trivial kernel as `T`: `(Tᵀ A T) x = 0 ↔ x = 0`. -/
theorem congruence_mulVec_eq_zero_iff {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : QuadPosDef A) {T : Matrix (Fin n) (Fin m) ℝ}
    (hT : Function.Injective T.mulVec) (x : Fin m → ℝ) :
    (Tᵀ * A * T).mulVec x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hTx : T.mulVec x = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct (T.mulVec x) (A.mulVec (T.mulVec x)) := hA.2 _ hne
      have hzero : dotProduct (T.mulVec x) (A.mulVec (T.mulVec x)) = 0 := by
        rw [← congruence_dotProduct A T x, hx]
        simp
      linarith
    exact hT (by simpa using hTx)
  · intro hx
    rw [hx]
    simp

/-! ## 2. Macro constraint/load assembly and Schur SPD transfer -/

/-- **Assembly identity under congruence.**  If the macro constraint matrix is
assembled as `B_macro = B_fine * T`, then the macro generalized pressure Schur
complement is the congruence of the fine one:
`schur W B_macro = Tᵀ * schur W B_fine * T`. -/
theorem schur_macro_eq_congruence {nf nFine nMacro : ℕ}
    (W : Matrix (Fin nf) (Fin nf) ℝ)
    (B_fine : Matrix (Fin nf) (Fin nFine) ℝ)
    (T : Matrix (Fin nFine) (Fin nMacro) ℝ)
    (B_macro : Matrix (Fin nf) (Fin nMacro) ℝ)
    (hB : B_macro = B_fine * T) :
    schur W B_macro = Tᵀ * schur W B_fine * T := by
  rw [hB]
  unfold schur
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Macro pressure Schur complement SPD transfer.**
If `W` is SPD, the fine constraint matrix `B_fine` is injective (full column
rank), and the macro pressure transfer `T` is injective, then the assembled
macro Schur complement `schur W (B_fine * T)` is SPD. -/
theorem macro_schur_quadPosDef {nf nFine nMacro : ℕ}
    {W : Matrix (Fin nf) (Fin nf) ℝ} {B_fine : Matrix (Fin nf) (Fin nFine) ℝ}
    {T : Matrix (Fin nFine) (Fin nMacro) ℝ}
    (hW : QuadPosDef W) (hB : Function.Injective B_fine.mulVec)
    (hT : Function.Injective T.mulVec) :
    QuadPosDef (schur W (B_fine * T)) := by
  rw [schur_macro_eq_congruence W B_fine T (B_fine * T) rfl]
  exact congruence_quadPosDef (schur_quadPosDef hW hB) hT

/-- **Macro pressure Schur kernel is trivial.**  Under the hypotheses of
`macro_schur_quadPosDef`, the only macro pressure vector with zero generalized
Schur residual is zero. -/
theorem macro_schur_kernel_trivial {nf nFine nMacro : ℕ}
    {W : Matrix (Fin nf) (Fin nf) ℝ} {B_fine : Matrix (Fin nf) (Fin nFine) ℝ}
    {T : Matrix (Fin nFine) (Fin nMacro) ℝ}
    (hW : QuadPosDef W) (hB : Function.Injective B_fine.mulVec)
    (hT : Function.Injective T.mulVec) {x : Fin nMacro → ℝ}
    (hx : (schur W (B_fine * T)).mulVec x = 0) : x = 0 :=
  QuadPosDef.mulVec_eq_zero (macro_schur_quadPosDef hW hB hT) hx

/-- **Macro normal equation as Galerkin projection.**  If the fine generalized
Schur normal equation `A_fine (T u_macro) = f_fine` holds on the macro pressure
subspace and the macro load is assembled as `f_macro = Tᵀ f_fine`, then the
congruent macro system `(Tᵀ A_fine T) u_macro = f_macro` holds. -/
theorem macro_reduced_equation {nFine nMacro : ℕ}
    (A_fine : Matrix (Fin nFine) (Fin nFine) ℝ)
    (T : Matrix (Fin nFine) (Fin nMacro) ℝ)
    (u_macro : Fin nMacro → ℝ) (f_fine : Fin nFine → ℝ)
    (f_macro : Fin nMacro → ℝ)
    (hload : f_macro = Tᵀ.mulVec f_fine)
    (hnormal : A_fine.mulVec (T.mulVec u_macro) = f_fine) :
    (Tᵀ * A_fine * T).mulVec u_macro = f_macro := by
  rw [hload]
  calc
    (Tᵀ * A_fine * T).mulVec u_macro
        = Tᵀ.mulVec (A_fine.mulVec (T.mulVec u_macro)) := by
            rw [show Tᵀ * A_fine * T = Tᵀ * (A_fine * T) by rw [Matrix.mul_assoc]]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = Tᵀ.mulVec f_fine := by rw [hnormal]

/-! ## 3. Block structure of the actual adapter transfer -/

/-- Block transfer on product indices `(fine triangle, reference basis index) ×
(macro cell, macro basis index)`.  For a fine triangle `τ` owned by macro cell
`K = owner τ`, the `np × np` block is `localBlock τ`; all other macro-column
blocks are zero.  This is the block form of the adapter's sparse assembly
`rows.append(fine_cid * nq + i)`, `cols.append(macro_cid * nq + j)` with
`T[fine_cid * nq + i, macro_cid * nq + j] = localBlock τ i j`. -/
def blockTransfer {nFine nMacro np : ℕ}
    (owner : Fin nFine → Fin nMacro)
    (localBlock : Fin nFine → Matrix (Fin np) (Fin np) ℝ) :
    Matrix (Fin nFine × Fin np) (Fin nMacro × Fin np) ℝ :=
  fun x y => if owner x.1 = y.1 then localBlock x.1 x.2 y.2 else 0

/-- Row action of `blockTransfer`: triangle `τ` sees only its owner macro-cell
coefficients passed through `localBlock τ`. -/
theorem blockTransfer_mulVec_apply {nFine nMacro np : ℕ}
    (owner : Fin nFine → Fin nMacro)
    (localBlock : Fin nFine → Matrix (Fin np) (Fin np) ℝ)
    (x : Fin nMacro × Fin np → ℝ) (τ : Fin nFine) (i : Fin np) :
    (blockTransfer owner localBlock).mulVec x (τ, i) =
      (localBlock τ).mulVec (fun j : Fin np => x (owner τ, j)) i := by
  simp only [Matrix.mulVec, dotProduct, blockTransfer, Fintype.sum_prod_type]
  have hinner : ∀ K : Fin nMacro,
      (∑ j : Fin np, (if owner τ = K then localBlock τ i j else 0) * x (K, j)) =
        if owner τ = K then (∑ j : Fin np, localBlock τ i j * x (K, j)) else 0 := by
    intro K
    by_cases h : owner τ = K
    · simp [h]
    · simp [h]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_univ]

/-- **Block transfer injectivity.**  If all local blocks are injective and every
macro cell owns at least one auxiliary triangle (`owner` surjective), the global
product-indexed transfer is injective. -/
theorem blockTransfer_mulVec_injective {nFine nMacro np : ℕ}
    (owner : Fin nFine → Fin nMacro)
    (localBlock : Fin nFine → Matrix (Fin np) (Fin np) ℝ)
    (hblock : ∀ τ, Function.Injective (localBlock τ).mulVec)
    (hsurj : Function.Surjective owner) :
    Function.Injective (blockTransfer owner localBlock).mulVec := by
  intro x y hxy
  have hz : (blockTransfer owner localBlock).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hxτ : ∀ τ : Fin nFine, (fun j : Fin np => (x - y) (owner τ, j)) = 0 := by
    intro τ
    have h0 : (localBlock τ).mulVec (fun j : Fin np => (x - y) (owner τ, j)) = 0 := by
      funext i
      have hzi := congrFun hz (τ, i)
      rw [← blockTransfer_mulVec_apply]
      exact hzi
    exact hblock τ (by simpa using h0)
  have hsub : x - y = 0 := by
    funext p
    rcases p with ⟨K, j⟩
    obtain ⟨τ, hτ⟩ := hsurj K
    have hτj := congrFun (hxτ τ) j
    simp only [Pi.zero_apply, hτ] at hτj
    exact hτj
  exact sub_eq_zero.1 hsub

/-- Flattened macro pressure transfer matching the adapter's sparse matrix
dimensions `(nFine * np) × (nMacro * np)`.  The row `τ * np + i` and column
`K * np + j` correspond to `finProdFinEquiv (τ, i) = i + np * τ` and
`finProdFinEquiv (K, j) = j + np * K`, exactly the adapter's index arithmetic
`fine_cid * nq + i`, `macro_cid * nq + j`. -/
def macroPressureTransfer {nFine nMacro np : ℕ}
    (owner : Fin nFine → Fin nMacro)
    (localBlock : Fin nFine → Matrix (Fin np) (Fin np) ℝ) :
    Matrix (Fin (nFine * np)) (Fin (nMacro * np)) ℝ :=
  (blockTransfer owner localBlock).submatrix
    (finProdFinEquiv.symm : Fin (nFine * np) → Fin nFine × Fin np)
    (finProdFinEquiv.symm : Fin (nMacro * np) → Fin nMacro × Fin np)

/-- Flattened row action of `macroPressureTransfer` in terms of `localBlock`. -/
theorem macroPressureTransfer_mulVec_apply {nFine nMacro np : ℕ}
    (owner : Fin nFine → Fin nMacro)
    (localBlock : Fin nFine → Matrix (Fin np) (Fin np) ℝ)
    (x : Fin (nMacro * np) → ℝ) (τ : Fin nFine) (i : Fin np) :
    (macroPressureTransfer owner localBlock).mulVec x (finProdFinEquiv (τ, i)) =
      (localBlock τ).mulVec (fun j : Fin np => x (finProdFinEquiv (owner τ, j))) i := by
  have h := Matrix.submatrix_mulVec_equiv (blockTransfer owner localBlock) x
    (finProdFinEquiv.symm : Fin (nFine * np) → Fin nFine × Fin np)
    (finProdFinEquiv.symm : Fin (nMacro * np) ≃ Fin nMacro × Fin np)
  have h' := congrFun h (finProdFinEquiv (τ, i))
  simpa [macroPressureTransfer, blockTransfer_mulVec_apply] using h'

/-- **Macro pressure transfer injectivity from local triangle blocks.**
If every local transfer block `localBlock τ` is injective and `owner` is
surjective, then the flattened macro pressure transfer is injective/full column
rank. -/
theorem macroPressureTransfer_mulVec_injective {nFine nMacro np : ℕ}
    (owner : Fin nFine → Fin nMacro)
    (localBlock : Fin nFine → Matrix (Fin np) (Fin np) ℝ)
    (hblock : ∀ τ, Function.Injective (localBlock τ).mulVec)
    (hsurj : Function.Surjective owner) :
    Function.Injective (macroPressureTransfer owner localBlock).mulVec := by
  intro x y hxy
  let z : Fin (nMacro * np) → ℝ := x - y
  have hz : (macroPressureTransfer owner localBlock).mulVec z = 0 := by
    change (macroPressureTransfer owner localBlock).mulVec (x - y) = 0
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hb : (blockTransfer owner localBlock).mulVec (z ∘ finProdFinEquiv) = 0 := by
    funext p
    rcases p with ⟨τ, i⟩
    have hp : (macroPressureTransfer owner localBlock).mulVec z (finProdFinEquiv (τ, i)) = 0 :=
      congrFun hz (finProdFinEquiv (τ, i))
    rw [macroPressureTransfer_mulVec_apply] at hp
    rw [blockTransfer_mulVec_apply]
    simpa [Function.comp_apply] using hp
  have hz0 : z ∘ finProdFinEquiv = 0 := by
    have hinj := blockTransfer_mulVec_injective owner localBlock hblock hsurj
    exact hinj (by simpa using hb)
  have hz' : z = 0 := by
    funext c
    have hc := congrFun hz0 (finProdFinEquiv.symm c)
    simp only [Function.comp_apply, Pi.zero_apply] at hc
    rw [Equiv.apply_symm_apply] at hc
    exact hc
  have hxy' : x - y = 0 := by simpa [z] using hz'
  exact sub_eq_zero.1 hxy'

/-- **Macro Schur SPD for the actual block transfer.**  If `W` is SPD,
`B_fine` is injective, every local pressure-transfer block is injective and
every macro cell owns a triangle, then the assembled macro pressure Schur
complement is SPD. -/
theorem macro_blockTransfer_schur_quadPosDef {nf nFine nMacro np : ℕ}
    {W : Matrix (Fin nf) (Fin nf) ℝ}
    {B_fine : Matrix (Fin nf) (Fin (nFine * np)) ℝ}
    (owner : Fin nFine → Fin nMacro)
    (localBlock : Fin nFine → Matrix (Fin np) (Fin np) ℝ)
    (hW : QuadPosDef W) (hB : Function.Injective B_fine.mulVec)
    (hblock : ∀ τ, Function.Injective (localBlock τ).mulVec)
    (hsurj : Function.Surjective owner) :
    QuadPosDef (schur W (B_fine * macroPressureTransfer owner localBlock)) :=
  macro_schur_quadPosDef hW hB
    (macroPressureTransfer_mulVec_injective owner localBlock hblock hsurj)

/-- Trivial kernel of the assembled macro pressure Schur complement for the
actual block transfer. -/
theorem macro_blockTransfer_schur_kernel_trivial {nf nFine nMacro np : ℕ}
    {W : Matrix (Fin nf) (Fin nf) ℝ}
    {B_fine : Matrix (Fin nf) (Fin (nFine * np)) ℝ}
    (owner : Fin nFine → Fin nMacro)
    (localBlock : Fin nFine → Matrix (Fin np) (Fin np) ℝ)
    (hW : QuadPosDef W) (hB : Function.Injective B_fine.mulVec)
    (hblock : ∀ τ, Function.Injective (localBlock τ).mulVec)
    (hsurj : Function.Surjective owner) {x : Fin (nMacro * np) → ℝ}
    (hx : (schur W (B_fine * macroPressureTransfer owner localBlock)).mulVec x = 0) :
    x = 0 :=
  QuadPosDef.mulVec_eq_zero
    (macro_blockTransfer_schur_quadPosDef owner localBlock hW hB hblock hsurj) hx

/-! ## 4. Concrete local transfer blocks for `r = 1, 2`

The adapter enumerates `Qmons` as `[(a, b) for a in range(r+1) for b in range(r+1-a)]`,
i.e. in order `(0,0),(0,1),(1,0)` for `r=1` (`1, y, x`) and
`(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)` for `r=2` (`1, y, y², x, xy, x²`).
With `alpha = (v0 - c_K)/h_K` and `beta = J/h_K` (where the triangle is
`v0 + J (xi, eta)`), the macro monomials in reference coordinates are
`x/h_K = a + p xi + q eta`, `y/h_K = b + r xi + s eta`, with
`a = alpha_x`, `b = alpha_y`, `p = beta00`, `q = beta01`, `r = beta10`,
`s = beta11`.  The matrices below are the exact coefficient matrices assembled
by the adapter (`T` rows = reference basis monomials, columns = macro basis
monomials). -/

/-- Local `r = 1` macro pressure transfer block, in `Qmons` order
`[1, y, x]`: row `i` is the reference basis monomial `(1, eta, xi)`, column `j`
is the macro monomial `(1, y/h, x/h)`. -/
def transferBlockRT1 (a b p q r s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, b, a;
     0, s, q;
     0, r, p]

/-- Local `r = 1` block is injective iff `p * s - q * r ≠ 0` (up to scaling, it
is the Jacobian determinant of the affine triangle map). -/
theorem transferBlockRT1_injective (a b p q r s : ℝ) (hd : p * s - q * r ≠ 0) :
    Function.Injective (transferBlockRT1 a b p q r s).mulVec := by
  intro x y hxy
  let c : Fin 3 → ℝ := x - y
  have hc : (transferBlockRT1 a b p q r s).mulVec c = 0 := by
    change (transferBlockRT1 a b p q r s).mulVec (x - y) = 0
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp [transferBlockRT1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  have hc1 : c 1 = 0 := by
    have hmul : (p * s - q * r) * c 1 = 0 := by
      linear_combination p * h1 - q * h2
    exact (mul_eq_zero.1 hmul).resolve_left hd
  have hc2 : c 2 = 0 := by
    have hmul : (p * s - q * r) * c 2 = 0 := by
      linear_combination s * h2 - r * h1
    exact (mul_eq_zero.1 hmul).resolve_left hd
  have hc0 : c 0 = 0 := by
    have h0' := h0
    rw [hc1, hc2] at h0'
    simpa using h0'
  have hcEq : c = 0 := by
    funext i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hxy' : x - y = 0 := by simpa [c] using hcEq
  exact sub_eq_zero.1 hxy'

/-- **`r = 1` local block injectivity from triangle/macro geometry.**
Here `J00,J01,J10,J11` are the entries of the triangle map
`J = [v1 - v0, v2 - v0]` (columns), `h` is the macro pressure scale `h_K`, and
`J00 * J11 - J01 * J10 = det J` is the affine triangle Jacobian determinant.
If `h ≠ 0` and `det J ≠ 0`, then `p * s - q * r = det J / h^2 ≠ 0`, so the
adapter's `r=1` local transfer block is injective. -/
theorem transferBlockRT1_injective_of_triangle
    (a b J00 J01 J10 J11 h : ℝ) (hh : h ≠ 0)
    (hdet : J00 * J11 - J01 * J10 ≠ 0) :
    Function.Injective
      (transferBlockRT1 a b (J00 / h) (J01 / h) (J10 / h) (J11 / h)).mulVec := by
  apply transferBlockRT1_injective
  have hd : (J00 / h) * (J11 / h) - (J01 / h) * (J10 / h)
      = (J00 * J11 - J01 * J10) / h ^ 2 := by
    field_simp
  rw [hd]
  exact div_ne_zero hdet (pow_ne_zero 2 hh)

/-- Local `r = 2` macro pressure transfer block, in `Qmons` order
`[1, y, y², x, xy, x²]`; row `i` is `(1, eta, eta², xi, xi*eta, xi²)` and column
`j` is the corresponding macro monomial. -/
def transferBlockRT2 (a b p q r s : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, b, b ^ 2, a, a * b, a ^ 2;
     0, s, 2 * b * s, q, a * s + b * q, 2 * a * q;
     0, 0, s ^ 2, 0, q * s, q ^ 2;
     0, r, 2 * b * r, p, a * r + b * p, 2 * a * p;
     0, 0, 2 * r * s, 0, p * s + q * r, 2 * p * q;
     0, 0, r ^ 2, 0, p * r, p ^ 2]

/-- **`r = 2` local block injectivity.**  Splitting the six coefficient
equations by total degree, the quadratic homogeneous part gives
`c₂ = c₄ = c₅ = 0` via `(p*s - q*r)²`, then the linear part gives `c₁ = c₃ = 0`,
and the constant row gives `c₀ = 0`. -/
theorem transferBlockRT2_injective (a b p q r s : ℝ) (hd : p * s - q * r ≠ 0) :
    Function.Injective (transferBlockRT2 a b p q r s).mulVec := by
  intro x y hxy
  let c : Fin 6 → ℝ := x - y
  have hc : (transferBlockRT2 a b p q r s).mulVec c = 0 := by
    change (transferBlockRT2 a b p q r s).mulVec (x - y) = 0
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  have h3 := congrFun hc 3
  have h4 := congrFun hc 4
  have h5 := congrFun hc 5
  simp [transferBlockRT2, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5
  ring_nf at h0 h1 h2 h3 h4 h5
  -- Quadratic homogeneous part: rows 2 (eta^2), 4 (xi*eta), 5 (xi^2).
  have hc2 : c 2 = 0 := by
    have hcomb : (p * s - q * r) ^ 2 * c 2 = 0 := by
      linear_combination (q ^ 2) * h5 - (q * p) * h4 + (p ^ 2) * h2
    exact (mul_eq_zero.1 hcomb).resolve_left (pow_ne_zero 2 hd)
  have hc5 : c 5 = 0 := by
    have hcomb : (p * s - q * r) ^ 2 * c 5 = 0 := by
      linear_combination (s ^ 2) * h5 - (s * r) * h4 + (r ^ 2) * h2
    exact (mul_eq_zero.1 hcomb).resolve_left (pow_ne_zero 2 hd)
  have hc4 : c 4 = 0 := by
    have hcomb : (-2 * (p * s - q * r) ^ 2) * c 4 = 0 := by
      linear_combination (4 * q * s) * h5 - (2 * (p * s + q * r)) * h4
        + (4 * p * r) * h2
    have hne : (-2 * (p * s - q * r) ^ 2) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)
    exact (mul_eq_zero.1 hcomb).resolve_left hne
  -- Linear part: rows 1 (eta) and 3 (xi), after the quadratic coefficients vanish.
  have h1' := h1
  have h3' := h3
  rw [hc2, hc4, hc5] at h1' h3'
  ring_nf at h1' h3'
  have hc1 : c 1 = 0 := by
    have hmul : (p * s - q * r) * c 1 = 0 := by
      linear_combination p * h1' - q * h3'
    exact (mul_eq_zero.1 hmul).resolve_left hd
  have hc3 : c 3 = 0 := by
    have hmul : (p * s - q * r) * c 3 = 0 := by
      linear_combination s * h3' - r * h1'
    exact (mul_eq_zero.1 hmul).resolve_left hd
  -- Constant row.
  have hc0 : c 0 = 0 := by
    have h0' := h0
    rw [hc1, hc2, hc3, hc4, hc5] at h0'
    ring_nf at h0'
    simpa using h0'
  have hcEq : c = 0 := by
    funext i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
  have hxy' : x - y = 0 := by simpa [c] using hcEq
  exact sub_eq_zero.1 hxy'

/-- **`r = 2` local block injectivity from triangle/macro geometry.**
Same `J`, `h` convention as `transferBlockRT1_injective_of_triangle`: nonzero
macro scale and nonzero affine triangle Jacobian determinant imply
`p * s - q * r = det J / h^2 ≠ 0`, hence the `r=2` local block is injective. -/
theorem transferBlockRT2_injective_of_triangle
    (a b J00 J01 J10 J11 h : ℝ) (hh : h ≠ 0)
    (hdet : J00 * J11 - J01 * J10 ≠ 0) :
    Function.Injective
      (transferBlockRT2 a b (J00 / h) (J01 / h) (J10 / h) (J11 / h)).mulVec := by
  apply transferBlockRT2_injective
  have hd : (J00 / h) * (J11 / h) - (J01 / h) * (J10 / h)
      = (J00 * J11 - J01 * J10) / h ^ 2 := by
    field_simp
  rw [hd]
  exact div_ne_zero hdet (pow_ne_zero 2 hh)

/-- **`r = 1` global macro pressure transfer injectivity from geometry.**
For each auxiliary triangle `τ`, `a τ` and `b τ` are the components of
`alpha_τ = (v0_τ - c_K) / h_K`, `J00 τ, J01 τ, J10 τ, J11 τ` are the entries of
`J_τ = [v1_τ - v0_τ, v2_τ - v0_τ]`, and `h τ` is the owning macro pressure scale
`h_K`.  If every auxiliary triangle has nonzero Jacobian determinant and nonzero
macro scale, and every macro cell owns at least one triangle, then the `r = 1`
flattened macro pressure transfer is injective. -/
theorem macroPressureTransfer_RT1_injective {nFine nMacro : ℕ}
    (owner : Fin nFine → Fin nMacro) (hsurj : Function.Surjective owner)
    (a b J00 J01 J10 J11 h : Fin nFine → ℝ)
    (hh : ∀ τ, h τ ≠ 0)
    (hdet : ∀ τ, J00 τ * J11 τ - J01 τ * J10 τ ≠ 0) :
    Function.Injective (macroPressureTransfer owner
      (fun τ => transferBlockRT1 (a τ) (b τ) (J00 τ / h τ) (J01 τ / h τ)
        (J10 τ / h τ) (J11 τ / h τ))).mulVec :=
  macroPressureTransfer_mulVec_injective owner _
    (fun τ => transferBlockRT1_injective_of_triangle _ _ _ _ _ _ _ (hh τ) (hdet τ))
    hsurj

/-- **`r = 2` global macro pressure transfer injectivity from geometry.**
Same data and hypotheses as `macroPressureTransfer_RT1_injective`, with the
`r = 2` local blocks. -/
theorem macroPressureTransfer_RT2_injective {nFine nMacro : ℕ}
    (owner : Fin nFine → Fin nMacro) (hsurj : Function.Surjective owner)
    (a b J00 J01 J10 J11 h : Fin nFine → ℝ)
    (hh : ∀ τ, h τ ≠ 0)
    (hdet : ∀ τ, J00 τ * J11 τ - J01 τ * J10 τ ≠ 0) :
    Function.Injective (macroPressureTransfer owner
      (fun τ => transferBlockRT2 (a τ) (b τ) (J00 τ / h τ) (J01 τ / h τ)
        (J10 τ / h τ) (J11 τ / h τ))).mulVec :=
  macroPressureTransfer_mulVec_injective owner _
    (fun τ => transferBlockRT2_injective_of_triangle _ _ _ _ _ _ _ (hh τ) (hdet τ))
    hsurj

end HOFVM.PFRTPolygonMacro

-- Red-light assertions: should list only standard axioms, no sorryAx.
#print axioms HOFVM.PFRTPolygonMacro.congruence_quadPosDef
#print axioms HOFVM.PFRTPolygonMacro.congruence_mulVec_eq_zero_iff
#print axioms HOFVM.PFRTPolygonMacro.schur_macro_eq_congruence
#print axioms HOFVM.PFRTPolygonMacro.macro_schur_quadPosDef
#print axioms HOFVM.PFRTPolygonMacro.macro_schur_kernel_trivial
#print axioms HOFVM.PFRTPolygonMacro.macro_reduced_equation
#print axioms HOFVM.PFRTPolygonMacro.macroPressureTransfer_mulVec_injective
#print axioms HOFVM.PFRTPolygonMacro.macro_blockTransfer_schur_quadPosDef
#print axioms HOFVM.PFRTPolygonMacro.transferBlockRT1_injective
#print axioms HOFVM.PFRTPolygonMacro.transferBlockRT2_injective
#print axioms HOFVM.PFRTPolygonMacro.macroPressureTransfer_RT1_injective
#print axioms HOFVM.PFRTPolygonMacro.macroPressureTransfer_RT2_injective
