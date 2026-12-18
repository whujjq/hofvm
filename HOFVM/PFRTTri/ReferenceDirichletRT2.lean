/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRTDofReal
import HOFVM.PFRTTri.ReferenceWeakNeumannKernelRT2

/-!
# RT2 boundary-face decomposition

RT1's face-moment boundary parametrization for the 15-dimensional RT2
coefficient space: nine face moments are prescribed, six interior moments are
the free `freeFluxNRT2` parameters.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def fluxInteriorMomentEmbeddingRT2 : Matrix (Fin 15) (Fin 6) ℝ :=
  fun i j => if (i : ℕ) = 9 + (j : ℕ) then 1 else 0

set_option maxHeartbeats 3000000 in
lemma dofMatrixRT2R_mul_freeFluxNRT2 :
    dofMatrixRT2R * freeFluxNRT2 = fluxInteriorMomentEmbeddingRT2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofMatrixRT2R, dofMatrixRT2, freeFluxNRT2, fluxInteriorMomentEmbeddingRT2,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

noncomputable def faceDataEmbeddingRT2 (g : Fin 9 → ℝ) : Fin 15 → ℝ :=
  fun i => if h : (i : ℕ) < 9 then g ⟨i, h⟩ else 0

noncomputable def facePartRT2 (m : Fin 15 → ℝ) : Fin 9 → ℝ :=
  fun j => m ⟨(j : ℕ), by have := j.isLt; omega⟩

noncomputable def interiorPartRT2 (m : Fin 15 → ℝ) : Fin 6 → ℝ :=
  fun j => m ⟨9 + (j : ℕ), by have := j.isLt; omega⟩

noncomputable def rt2FaceLift (g : Fin 9 → ℝ) : Fin 15 → ℝ :=
  dofLeftInverseRT2R.mulVec (faceDataEmbeddingRT2 g)

noncomputable def rt2PrescribedFlux (g : Fin 9 → ℝ) (x : Fin 6 → ℝ) : Fin 15 → ℝ :=
  rt2FaceLift g + freeFluxNRT2.mulVec x

theorem dofMatrixRT2R_faceDataEmbedding (g : Fin 9 → ℝ) :
    dofMatrixRT2R.mulVec (dofLeftInverseRT2R.mulVec (faceDataEmbeddingRT2 g))
      = faceDataEmbeddingRT2 g := by
  calc
    dofMatrixRT2R.mulVec (dofLeftInverseRT2R.mulVec (faceDataEmbeddingRT2 g))
        = (dofMatrixRT2R * dofLeftInverseRT2R).mulVec (faceDataEmbeddingRT2 g) := by
          rw [Matrix.mulVec_mulVec]
    _ = faceDataEmbeddingRT2 g := by
      rw [dofMatrixRT2R_mul_left_inverse, Matrix.one_mulVec]

theorem rt2PrescribedFlux_faceMoment (g : Fin 9 → ℝ) (x : Fin 6 → ℝ) (j : Fin 9) :
    (dofMatrixRT2R.mulVec (rt2PrescribedFlux g x))
      ⟨(j : ℕ), by have := j.isLt; omega⟩ = g j := by
  rw [rt2PrescribedFlux, Matrix.mulVec_add, rt2FaceLift, Matrix.mulVec_mulVec,
    dofMatrixRT2R_mul_left_inverse, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, dofMatrixRT2R_mul_freeFluxNRT2]
  have h9 : (j : ℕ) ≠ 9 := by have := j.isLt; omega
  have h10 : (j : ℕ) ≠ 10 := by have := j.isLt; omega
  have h11 : (j : ℕ) ≠ 11 := by have := j.isLt; omega
  have h12 : (j : ℕ) ≠ 12 := by have := j.isLt; omega
  have h13 : (j : ℕ) ≠ 13 := by have := j.isLt; omega
  have h14 : (j : ℕ) ≠ 14 := by have := j.isLt; omega
  simp [faceDataEmbeddingRT2, fluxInteriorMomentEmbeddingRT2, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, j.isLt, h9, h10, h11, h12, h13, h14]

theorem rt2_flux_decomposition (c : Fin 15 → ℝ) :
    c = dofLeftInverseRT2R.mulVec
          (faceDataEmbeddingRT2 (facePartRT2 (dofMatrixRT2R.mulVec c)))
        + freeFluxNRT2.mulVec (interiorPartRT2 (dofMatrixRT2R.mulVec c)) := by
  apply dofMatrixRT2R_mulVec_bijective.1
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [dofMatrixRT2R_mul_left_inverse, Matrix.one_mulVec,
    dofMatrixRT2R_mul_freeFluxNRT2]
  ext i
  fin_cases i <;>
    simp [faceDataEmbeddingRT2, facePartRT2, interiorPartRT2,
      fluxInteriorMomentEmbeddingRT2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt2PrescribedFlux_faceMoment
#print axioms HOFVM.PFRTTri.rt2_flux_decomposition
