/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Adjugate
import HOFVM.PFRTTri.ReferenceTensorEnergy

/-!
# Affine-Piola pulled-back constant-tensor energy

For an affine map with Jacobian `J` (`det J > 0`) and a constant SPD tensor
`Λ`, the contravariant Piola pullback of the vector flux energy gives the
reference-cell quadratic form with `M = Jᵀ Λ⁻¹ J` and prefactor `1 / det J`.
This file proves that `M` is SPD and therefore the pulled-back energy is
positive for every nonzero reference `RT_1` coefficient vector.

This is the local affine/algebraic pullback step.  The measure-theoretic
change-of-variables identity and the global assembly are later layers.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def affinePiolaM (J LamInv : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Jᵀ * LamInv * J

/-- Entrywise SPD facts for a real symmetric positive definite 2×2 matrix. -/
theorem posDef_fin2_entries {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    0 < M 0 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  constructor
  · have hx : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := by
      simp
    have h := hM.dotProduct_mulVec_pos (x := (![(1 : ℝ), 0] : Fin 2 → ℝ)) hx
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  · have hdet : 0 < M.det := hM.det_pos
    simpa [Matrix.det_fin_two] using hdet

theorem affinePiolaM_pos {J LamInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : 0 < J.det) (hLam : LamInv.PosDef) :
    (affinePiolaM J LamInv).PosDef := by
  have hJinj : Function.Injective J.mulVec :=
    Matrix.mulVec_injective_of_det_ne_zero (ne_of_gt hJ)
  have h := hLam.conjTranspose_mul_mul_same (B := J) hJinj
  simpa [affinePiolaM, Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem affinePiolaM_symm {J LamInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hLamSymm : LamInvᵀ = LamInv) :
    (affinePiolaM J LamInv)ᵀ = affinePiolaM J LamInv := by
  simp [affinePiolaM, Matrix.transpose_mul, hLamSymm, Matrix.mul_assoc]

/-- The affine-Piola pullback of the constant-tensor flux energy. -/
noncomputable def affinePiolaEnergy (J LamInv : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 8 → ℝ) : ℝ :=
  let M := affinePiolaM J LamInv
  (1 / J.det) * rt1Energy (M 0 0) (M 0 1) (M 1 1) v

theorem quadPosDef_smul {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : QuadPosDef W) {c : ℝ} (hc : 0 < c) :
    QuadPosDef (c • W) := by
  refine ⟨?_, ?_⟩
  · ext i j
    have hsym : W j i = W i j := by
      have h := congrFun (congrFun hW.1 j) i
      simpa [Matrix.transpose_apply] using h.symm
    simp [Matrix.transpose_apply, hsym]
  · intro x hx
    have hpos : 0 < dotProduct x (W.mulVec x) := hW.2 x hx
    have hmul : dotProduct x ((c • W).mulVec x) =
        c * dotProduct x (W.mulVec x) := by
      rw [Matrix.smul_mulVec, dotProduct_smul]
      simp [smul_eq_mul]
    rw [hmul]
    exact mul_pos hc hpos

/-- Physical local mass matrix for an affine triangle, constant tensor and
contravariant Piola pullback. -/
noncomputable def affinePiolaMassMatrix (J LamInv : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  let M := affinePiolaM J LamInv
  (1 / J.det) • rt1MassMatrix (M 0 0) (M 0 1) (M 1 1)

theorem affinePiolaEnergy_pos {J LamInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : 0 < J.det) (hLam : LamInv.PosDef)
    {v : Fin 8 → ℝ} (hv : v ≠ 0) :
    0 < affinePiolaEnergy J LamInv v := by
  let M := affinePiolaM J LamInv
  have hM : M.PosDef := affinePiolaM_pos hJ hLam
  have hentries := posDef_fin2_entries hM
  have hMt : Mᵀ = M := affinePiolaM_symm hLam.1.eq
  have h10 : M 1 0 = M 0 1 := by
    have h := congrFun (congrFun hMt 1) 0
    simpa [Matrix.transpose_apply] using h.symm
  have hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 0 1 := by
    have h := hentries.2
    rw [h10] at h
    exact h
  have hpos : 0 < rt1Energy (M 0 0) (M 0 1) (M 1 1) v :=
    rt1Energy_pos hentries.1 (by simpa [pow_two] using hdet) hv
  unfold affinePiolaEnergy
  exact mul_pos (one_div_pos.mpr hJ) hpos

theorem affinePiolaMassMatrix_quadPosDef {J LamInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : 0 < J.det) (hLam : LamInv.PosDef) :
    QuadPosDef (affinePiolaMassMatrix J LamInv) := by
  let M := affinePiolaM J LamInv
  have hM : M.PosDef := affinePiolaM_pos hJ hLam
  have hentries := posDef_fin2_entries hM
  have hMt : Mᵀ = M := affinePiolaM_symm hLam.1.eq
  have h10 : M 1 0 = M 0 1 := by
    have h := congrFun (congrFun hMt 1) 0
    simpa [Matrix.transpose_apply] using h.symm
  have hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 0 1 := by
    have h := hentries.2
    rw [h10] at h
    exact h
  have hW : QuadPosDef (rt1MassMatrix (M 0 0) (M 0 1) (M 1 1)) :=
    rt1MassMatrix_quadPosDef hentries.1 (by simpa [pow_two] using hdet)
  have hscale : 0 < 1 / J.det := one_div_pos.mpr hJ
  unfold affinePiolaMassMatrix
  exact quadPosDef_smul hW hscale

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.affinePiolaEnergy_pos
#print axioms HOFVM.PFRTTri.affinePiolaMassMatrix_quadPosDef
