/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRTDofReal
import HOFVM.PFRTTri.ReferenceWeakNeumannKernel

/-!
# RT1 boundary-face decomposition

The real RT1 moment matrix splits a flux coefficient vector into a boundary
face-moment lift (the first six moment rows) plus an interior free-flux
component (`freeFluxN`).  This is the algebraic flux space underlying a local
Dirichlet boundary condition.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def fluxInteriorMomentEmbedding : Matrix (Fin 8) (Fin 2) ℝ :=
  fun i j => if (i : ℕ) = 6 + (j : ℕ) then 1 else 0

lemma dofMatrixRT1R_mul_freeFluxN :
    dofMatrixRT1R * freeFluxN = fluxInteriorMomentEmbedding := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofMatrixRT1R, dofMatrix, freeFluxN, fluxInteriorMomentEmbedding,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

noncomputable def faceDataEmbeddingRT1 (g : Fin 6 → ℝ) : Fin 8 → ℝ :=
  fun i => if h : (i : ℕ) < 6 then g ⟨i, h⟩ else 0

noncomputable def interiorPartRT1 (m : Fin 8 → ℝ) : Fin 2 → ℝ :=
  fun j => m ⟨6 + (j : ℕ), by omega⟩

theorem dofMatrixRT1R_faceDataEmbedding (g : Fin 6 → ℝ) :
    dofMatrixRT1R.mulVec (dofLeftInverseRT1R.mulVec (faceDataEmbeddingRT1 g))
      = faceDataEmbeddingRT1 g := by
  calc
    dofMatrixRT1R.mulVec (dofLeftInverseRT1R.mulVec (faceDataEmbeddingRT1 g))
        = (dofMatrixRT1R * dofLeftInverseRT1R).mulVec (faceDataEmbeddingRT1 g) := by
          rw [Matrix.mulVec_mulVec]
    _ = faceDataEmbeddingRT1 g := by
      rw [dofMatrixRT1R_mul_left_inverse, Matrix.one_mulVec]

noncomputable def facePartRT1 (m : Fin 8 → ℝ) : Fin 6 → ℝ :=
  fun j => m ⟨(j : ℕ), by have := j.isLt; omega⟩

theorem rt1_flux_decomposition (c : Fin 8 → ℝ) :
    c = dofLeftInverseRT1R.mulVec
          (faceDataEmbeddingRT1 (facePartRT1 (dofMatrixRT1R.mulVec c)))
        + freeFluxN.mulVec (interiorPartRT1 (dofMatrixRT1R.mulVec c)) := by
  apply dofMatrixRT1R_mulVec_bijective.1
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [dofMatrixRT1R_mul_left_inverse, Matrix.one_mulVec,
    dofMatrixRT1R_mul_freeFluxN]
  ext i
  fin_cases i <;>
    simp [faceDataEmbeddingRT1, facePartRT1, interiorPartRT1,
      fluxInteriorMomentEmbedding, Matrix.mulVec, Fin.sum_univ_two]

noncomputable def rt1FaceLift (g : Fin 6 → ℝ) : Fin 8 → ℝ :=
  dofLeftInverseRT1R.mulVec (faceDataEmbeddingRT1 g)

noncomputable def rt1PrescribedFlux (g : Fin 6 → ℝ) (x : Fin 2 → ℝ) : Fin 8 → ℝ :=
  rt1FaceLift g + freeFluxN.mulVec x

theorem rt1PrescribedFlux_faceMoment (g : Fin 6 → ℝ) (x : Fin 2 → ℝ) (j : Fin 6) :
    (dofMatrixRT1R.mulVec (rt1PrescribedFlux g x))
      ⟨(j : ℕ), by have := j.isLt; omega⟩ = g j := by
  rw [rt1PrescribedFlux, Matrix.mulVec_add, rt1FaceLift, Matrix.mulVec_mulVec,
    dofMatrixRT1R_mul_left_inverse, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, dofMatrixRT1R_mul_freeFluxN]
  have h6 : (j : ℕ) ≠ 6 := by have := j.isLt; omega
  have h7 : (j : ℕ) ≠ 7 := by have := j.isLt; omega
  simp [faceDataEmbeddingRT1, fluxInteriorMomentEmbedding, Matrix.mulVec,
    Fin.sum_univ_two, j.isLt, h6, h7]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt1PrescribedFlux_faceMoment
#print axioms HOFVM.PFRTTri.rt1_flux_decomposition
