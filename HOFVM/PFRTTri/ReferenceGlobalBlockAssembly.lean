/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.KktBijective
import HOFVM.PFRTTri.ReferenceVariableFinitePatch
import HOFVM.PFRTTri.LocalConstraintRT1
import HOFVM.PFRTTri.ReferenceRT2KKT

/-!
# Block-diagonal finite-cell assembly

A finite family of local cell systems can be assembled into a block-diagonal
mass matrix and block-diagonal constraint matrix.  This file proves SPD of the
mass matrix and injectivity of the constraint from the local properties.  It
does not yet impose shared-face continuity (incidence) or boundary conditions.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def blockDiagMatrix {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {n : ℕ} (W : Cell → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Cell × Fin n) (Cell × Fin n) ℝ :=
  fun x y => if x.1 = y.1 then W x.1 x.2 y.2 else 0

lemma blockDiagMatrix_dotProduct {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {n : ℕ} (W : Cell → Matrix (Fin n) (Fin n) ℝ) (v : Cell × Fin n → ℝ) :
    dotProduct v ((blockDiagMatrix W).mulVec v)
      = ∑ c : Cell, dotProduct (fun i : Fin n => v (c, i))
          ((W c).mulVec (fun i : Fin n => v (c, i))) := by
  simp [dotProduct, Matrix.mulVec, blockDiagMatrix, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem blockDiagMatrix_symm {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {n : ℕ} (W : Cell → Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ c, (W c)ᵀ = W c) :
    (blockDiagMatrix W)ᵀ = blockDiagMatrix W := by
  ext x y
  rcases x with ⟨c, i⟩
  rcases y with ⟨d, j⟩
  by_cases h : c = d
  · subst h
    have hcij := congrFun (congrFun (hW c) i) j
    simpa [blockDiagMatrix, Matrix.transpose_apply] using hcij
  · have hdc : d ≠ c := fun hdc => h hdc.symm
    simp [blockDiagMatrix, h, hdc]

theorem blockDiagMatrix_quadratic_pos {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {n : ℕ} (W : Cell → Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ c, ∀ z : Fin n → ℝ, z ≠ 0 →
      0 < dotProduct z ((W c).mulVec z))
    (v : Cell × Fin n → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v ((blockDiagMatrix W).mulVec v) := by
  rw [blockDiagMatrix_dotProduct]
  have hnonneg : ∀ c : Cell, 0 ≤ dotProduct (fun i : Fin n => v (c, i))
      ((W c).mulVec (fun i : Fin n => v (c, i))) := by
    intro c
    by_cases hz : (fun i : Fin n => v (c, i)) = 0
    · simp [hz]
    · exact le_of_lt (hW c _ hz)
  have hex : ∃ c : Cell, (fun i : Fin n => v (c, i)) ≠ 0 := by
    by_contra h
    apply hv
    funext x
    rcases x with ⟨c, i⟩
    have hc : (fun i : Fin n => v (c, i)) = 0 := by
      by_contra hc
      exact h ⟨c, hc⟩
    exact congrFun hc i
  obtain ⟨c0, hc0⟩ := hex
  exact Finset.sum_pos' (fun c _ => hnonneg c)
    ⟨c0, Finset.mem_univ c0, hW c0 _ hc0⟩

noncomputable def blockDiagRect {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {n m : ℕ} (B : Cell → Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Cell × Fin n) (Cell × Fin m) ℝ :=
  fun x y => if x.1 = y.1 then B x.1 x.2 y.2 else 0

theorem blockDiagRect_mulVec_injective {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {n m : ℕ} (B : Cell → Matrix (Fin n) (Fin m) ℝ)
    (hB : ∀ c, Function.Injective (B c).mulVec) :
    Function.Injective (blockDiagRect B).mulVec := by
  intro u v huv
  funext x
  rcases x with ⟨c, j⟩
  have hcomp : ∀ d : Cell, (B d).mulVec (fun k : Fin m => u (d, k)) =
      (B d).mulVec (fun k : Fin m => v (d, k)) := by
    intro d
    funext i
    have h := congrFun huv (d, i)
    have h' : ((blockDiagRect B).mulVec u) (d, i) =
        (B d).mulVec (fun k : Fin m => u (d, k)) i := by
      simp [blockDiagRect, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Finset.sum_ite_eq', Finset.mem_univ]
    have h'' : ((blockDiagRect B).mulVec v) (d, i) =
        (B d).mulVec (fun k : Fin m => v (d, k)) i := by
      simp [blockDiagRect, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Finset.sum_ite_eq', Finset.mem_univ]
    rw [h'] at h
    rw [h''] at h
    exact h
  have hcd : (fun k : Fin m => u (c, k)) = (fun k : Fin m => v (c, k)) :=
    hB c (hcomp c)
  exact congrFun hcd j

theorem blockDiagMatrix_rt1VarMass_symm
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a00 a01 a10 a11 : Cell → ℝ × ℝ → ℝ)
    (h00 : ∀ c, Continuous (a00 c)) (h01 : ∀ c, Continuous (a01 c))
    (h10 : ∀ c, Continuous (a10 c)) (h11 : ∀ c, Continuous (a11 c))
    (hsym : ∀ c, a01 c = a10 c)
    (hpos : ∀ c z, z ∈ referenceTriangleSet → ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 c z * w 0 ^ 2 + a01 c z * w 0 * w 1
        + a10 c z * w 1 * w 0 + a11 c z * w 1 ^ 2) :
    (blockDiagMatrix (fun c => rt1VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c)))ᵀ
      = blockDiagMatrix (fun c => rt1VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c)) := by
  apply blockDiagMatrix_symm
  intro c
  exact (rt1VarMassMatrix_quadPosDef_of_pointwise (a00 c) (a01 c) (a10 c) (a11 c)
    (h00 c) (h01 c) (h10 c) (h11 c) (hsym c)
    (fun z hz w hw => hpos c z hz w hw)).1

theorem blockDiagMatrix_rt1VarMass_quadratic_pos
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a00 a01 a10 a11 : Cell → ℝ × ℝ → ℝ)
    (h00 : ∀ c, Continuous (a00 c)) (h01 : ∀ c, Continuous (a01 c))
    (h10 : ∀ c, Continuous (a10 c)) (h11 : ∀ c, Continuous (a11 c))
    (hsym : ∀ c, a01 c = a10 c)
    (hpos : ∀ c z, z ∈ referenceTriangleSet → ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 c z * w 0 ^ 2 + a01 c z * w 0 * w 1
        + a10 c z * w 1 * w 0 + a11 c z * w 1 ^ 2)
    (v : Cell × Fin 8 → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v
      ((blockDiagMatrix (fun c => rt1VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c))).mulVec v) := by
  apply blockDiagMatrix_quadratic_pos
  intro c z hz
  exact (rt1VarMassMatrix_quadPosDef_of_pointwise (a00 c) (a01 c) (a10 c) (a11 c)
    (h00 c) (h01 c) (h10 c) (h11 c) (hsym c)
    (fun z hz w hw => hpos c z hz w hw)).2 z hz
  exact hv

theorem blockDiagMatrix_rt2VarMass_symm
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a00 a01 a10 a11 : Cell → (Fin 2 → ℝ) → ℝ)
    (h00 : ∀ c, Continuous (a00 c)) (h01 : ∀ c, Continuous (a01 c))
    (h10 : ∀ c, Continuous (a10 c)) (h11 : ∀ c, Continuous (a11 c))
    (hsym : ∀ c, a01 c = a10 c)
    (hpos : ∀ c x, x ∈ referenceTriangleSetFin → ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 c x * w 0 ^ 2 + a01 c x * w 0 * w 1
        + a10 c x * w 1 * w 0 + a11 c x * w 1 ^ 2) :
    (blockDiagMatrix (fun c => rt2VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c)))ᵀ
      = blockDiagMatrix (fun c => rt2VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c)) := by
  apply blockDiagMatrix_symm
  intro c
  exact (rt2VarMassMatrix_quadPosDef_of_pointwise (a00 c) (a01 c) (a10 c) (a11 c)
    (h00 c) (h01 c) (h10 c) (h11 c) (hsym c)
    (fun x hx w hw => hpos c x hx w hw)).1

theorem blockDiagMatrix_rt2VarMass_quadratic_pos
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (a00 a01 a10 a11 : Cell → (Fin 2 → ℝ) → ℝ)
    (h00 : ∀ c, Continuous (a00 c)) (h01 : ∀ c, Continuous (a01 c))
    (h10 : ∀ c, Continuous (a10 c)) (h11 : ∀ c, Continuous (a11 c))
    (hsym : ∀ c, a01 c = a10 c)
    (hpos : ∀ c x, x ∈ referenceTriangleSetFin → ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 c x * w 0 ^ 2 + a01 c x * w 0 * w 1
        + a10 c x * w 1 * w 0 + a11 c x * w 1 ^ 2)
    (v : Cell × Fin 15 → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v
      ((blockDiagMatrix (fun c => rt2VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c))).mulVec v) := by
  apply blockDiagMatrix_quadratic_pos
  intro c z hz
  exact (rt2VarMassMatrix_quadPosDef_of_pointwise (a00 c) (a01 c) (a10 c) (a11 c)
    (h00 c) (h01 c) (h10 c) (h11 c) (hsym c)
    (fun x hx w hw => hpos c x hx w hw)).2 z hz
  exact hv

theorem finite_patch_product_kkt_bijective
    {Cell : Type*} [Fintype Cell] {nq nu : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (hW : ∀ c, QuadPosDef (W c))
    (hB : ∀ c, Function.Injective (B c).mulVec) :
    Function.Bijective (fun z : Cell → ((Fin nq → ℝ) × (Fin nu → ℝ)) =>
      fun c => kktMap (W c) (B c) (z c)) := by
  constructor
  · intro z w hzw
    funext c
    exact (kktMap_bijective (hW c) (hB c)).1 (congrFun hzw c)
  · intro rhs
    choose z hz using fun c => (kktMap_bijective (hW c) (hB c)).2 (rhs c)
    exact ⟨z, funext hz⟩

theorem finite_patch_product_kkt_exists_unique
    {Cell : Type*} [Fintype Cell] {nq nu : ℕ}
    (W : Cell → Matrix (Fin nq) (Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (hW : ∀ c, QuadPosDef (W c))
    (hB : ∀ c, Function.Injective (B c).mulVec)
    (rhs : Cell → ((Fin nq → ℝ) × (Fin nu → ℝ))) :
    ∃! z : Cell → ((Fin nq → ℝ) × (Fin nu → ℝ)),
      (fun z c => kktMap (W c) (B c) (z c)) z = rhs := by
  have hb := finite_patch_product_kkt_bijective W B hW hB
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

theorem finite_patch_rt1Var_product_kkt_bijective
    {Cell : Type*} [Fintype Cell]
    (a00 a01 a10 a11 : Cell → ℝ × ℝ → ℝ)
    (h00 : ∀ c, Continuous (a00 c)) (h01 : ∀ c, Continuous (a01 c))
    (h10 : ∀ c, Continuous (a10 c)) (h11 : ∀ c, Continuous (a11 c))
    (hsym : ∀ c, a01 c = a10 c)
    (hpos : ∀ c z, z ∈ referenceTriangleSet → ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 c z * w 0 ^ 2 + a01 c z * w 0 * w 1
        + a10 c z * w 1 * w 0 + a11 c z * w 1 ^ 2) :
    Function.Bijective (fun z : Cell → ((Fin 8 → ℝ) × (Fin 3 → ℝ)) =>
      fun c => kktMap (rt1VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c))
        constraintMatrixRT1 (z c)) := by
  apply finite_patch_product_kkt_bijective
  · intro c
    exact rt1VarMassMatrix_quadPosDef_of_pointwise (a00 c) (a01 c) (a10 c) (a11 c)
      (h00 c) (h01 c) (h10 c) (h11 c) (hsym c)
      (fun z hz w hw => hpos c z hz w hw)
  · intro c
    exact constraintMatrixRT1_mulVec_injective

theorem finite_patch_rt2Var_product_kkt_bijective
    {Cell : Type*} [Fintype Cell]
    (a00 a01 a10 a11 : Cell → (Fin 2 → ℝ) → ℝ)
    (h00 : ∀ c, Continuous (a00 c)) (h01 : ∀ c, Continuous (a01 c))
    (h10 : ∀ c, Continuous (a10 c)) (h11 : ∀ c, Continuous (a11 c))
    (hsym : ∀ c, a01 c = a10 c)
    (hpos : ∀ c x, x ∈ referenceTriangleSetFin → ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 c x * w 0 ^ 2 + a01 c x * w 0 * w 1
        + a10 c x * w 1 * w 0 + a11 c x * w 1 ^ 2) :
    Function.Bijective (fun z : Cell → ((Fin 15 → ℝ) × (Fin 6 → ℝ)) =>
      fun c => kktMap (rt2VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c))
        constraintMatrixRT2R (z c)) := by
  apply finite_patch_product_kkt_bijective
  · intro c
    exact rt2VarMassMatrix_quadPosDef_of_pointwise (a00 c) (a01 c) (a10 c) (a11 c)
      (h00 c) (h01 c) (h10 c) (h11 c) (hsym c)
      (fun x hx w hw => hpos c x hx w hw)
  · intro c
    exact constraintMatrixRT2R_mulVec_injective

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.finite_patch_rt2Var_product_kkt_bijective
#print axioms HOFVM.PFRTTri.finite_patch_rt1Var_product_kkt_bijective
#print axioms HOFVM.PFRTTri.finite_patch_product_kkt_bijective
#print axioms HOFVM.PFRTTri.blockDiagMatrix_rt2VarMass_quadratic_pos
#print axioms HOFVM.PFRTTri.blockDiagMatrix_rt1VarMass_quadratic_pos
#print axioms HOFVM.PFRTTri.blockDiagMatrix_symm
#print axioms HOFVM.PFRTTri.blockDiagMatrix_quadratic_pos
#print axioms HOFVM.PFRTTri.blockDiagRect_mulVec_injective
