/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2Constraint
import HOFVM.PFRTTri.ReferenceRT2DOF
import HOFVM.PFRTTri.ReferenceRT2Energy

/-!
# Weak RT2 divergence constraint with zero boundary moments

The two-dimensional `P_2` pressure pairing leaves exactly the constant-pressure
kernel on the six free interior flux DOFs of the reference `RT_2` cell.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Mass matrix of the reference `P_2` pressure basis `(1,x,y,x²,xy,y²)`. -/
noncomputable def pressureMassMatrixP2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![
    1 / 2, 1 / 6, 1 / 6, 1 / 12, 1 / 24, 1 / 12;
    1 / 6, 1 / 12, 1 / 24, 1 / 20, 1 / 60, 1 / 60;
    1 / 6, 1 / 24, 1 / 12, 1 / 60, 1 / 60, 1 / 20;
    1 / 12, 1 / 20, 1 / 60, 1 / 30, 1 / 120, 1 / 180;
    1 / 24, 1 / 60, 1 / 60, 1 / 120, 1 / 180, 1 / 120;
    1 / 12, 1 / 60, 1 / 20, 1 / 180, 1 / 120, 1 / 30
  ]

noncomputable def constraintMatrixRT2Real : Matrix (Fin 15) (Fin 6) ℝ :=
  constraintMatrixRT2.map (fun q : ℚ => (q : ℝ))

noncomputable def weakConstraintMatrixRT2 : Matrix (Fin 15) (Fin 6) ℝ :=
  constraintMatrixRT2Real * pressureMassMatrixP2

/-- The six free interior flux DOF columns (columns 9–14 of
`dofLeftInverseRT2`, zero-based). -/
noncomputable def freeFluxNRT2 : Matrix (Fin 15) (Fin 6) ℝ :=
  !![
    0, 0, 0, 0, 0, 0;
    180, -270, -240, 60, -120, -90;
    0, 0, 0, 0, 0, 0;
    -450, 810, 510, -150, 390, 180;
    -300, 360, 660, -300, 420, 540;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    60, -90, -120, 180, -240, -270;
    0, 0, 0, 0, 0, 0;
    -300, 540, 420, -300, 660, 360;
    -150, 180, 390, -450, 510, 810;
    270, -540, -270, 90, -270, -90;
    360, -540, -720, 360, -720, -540;
    90, -90, -270, 270, -270, -540
  ]

noncomputable def freeWeakConstraintMatrixRT2 : Matrix (Fin 6) (Fin 6) ℝ :=
  freeFluxNRT2ᵀ * weakConstraintMatrixRT2

set_option maxHeartbeats 1200000 in
theorem freeWeakConstraintMatrixRT2_eq :
    freeWeakConstraintMatrixRT2 = !![
      0, -1, 0, 0, 0, 0;
      0, 0, 0, -2, 0, 0;
      0, 0, 0, 0, -1, 0;
      0, 0, -1, 0, 0, 0;
      0, 0, 0, 0, -1, 0;
      0, 0, 0, 0, 0, -2
    ] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freeWeakConstraintMatrixRT2, freeFluxNRT2, weakConstraintMatrixRT2,
      constraintMatrixRT2Real, pressureMassMatrixP2, constraintMatrixRT2,
      divergenceMatrixRT2, Matrix.mul_apply, Matrix.map_apply,
      Fin.sum_univ_succ] <;> norm_num

theorem freeWeakConstraintMatrixRT2_kernel
    (p : Fin 6 → ℝ)
    (hp : freeWeakConstraintMatrixRT2.mulVec p = 0) :
    ∃ lam : ℝ, p = lam • (fun i : Fin 6 => if i = 0 then 1 else 0) := by
  refine ⟨p 0, ?_⟩
  have h0 : -p 1 = 0 := by
    have := congrFun hp 0
    simpa [freeWeakConstraintMatrixRT2_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using this
  have h1 : -2 * p 3 = 0 := by
    have := congrFun hp 1
    simpa [freeWeakConstraintMatrixRT2_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using this
  have h2 : -p 4 = 0 := by
    have := congrFun hp 2
    simpa [freeWeakConstraintMatrixRT2_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using this
  have h3 : -p 2 = 0 := by
    have := congrFun hp 3
    simpa [freeWeakConstraintMatrixRT2_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using this
  have h5 : -2 * p 5 = 0 := by
    have := congrFun hp 5
    simpa [freeWeakConstraintMatrixRT2_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using this
  have hp1 : p 1 = 0 := by linarith
  have hp2 : p 2 = 0 := by linarith
  have hp3 : p 3 = 0 := by linarith
  have hp4 : p 4 = 0 := by linarith
  have hp5 : p 5 = 0 := by linarith
  funext i
  fin_cases i <;> simp [hp1, hp2, hp3, hp4, hp5]

theorem freeFluxNRT2_mulVec_injective :
    Function.Injective freeFluxNRT2.mulVec := by
  intro x y h
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h8 := congrFun h 8
  have h10 := congrFun h 10
  have h11 := congrFun h 11
  simp [freeFluxNRT2, Matrix.mulVec, vecHead, vecTail] at h1 h3 h4 h8 h10 h11
  have hx0 : x 0 = y 0 := by linarith
  have hx1 : x 1 = y 1 := by linarith
  have hx2 : x 2 = y 2 := by linarith
  have hx3 : x 3 = y 3 := by linarith
  have hx4 : x 4 = y 4 := by linarith
  have hx5 : x 5 = y 5 := by linarith
  funext i
  fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4, hx5]

noncomputable def freeMassMatrixRT2 (a b c : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  freeFluxNRT2ᵀ * rt2MassMatrix a b c * freeFluxNRT2

theorem freeMassMatrixRT2_quadPosDef {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    QuadPosDef (freeMassMatrixRT2 a b c) := by
  have hW : QuadPosDef (rt2MassMatrix a b c) := rt2MassMatrix_quadPosDef ha hdet
  refine ⟨?_, ?_⟩
  · simp [freeMassMatrixRT2, Matrix.transpose_mul, hW.1, Matrix.mul_assoc]
  · intro x hx
    have hNx : freeFluxNRT2.mulVec x ≠ 0 := by
      intro h0
      apply hx
      apply freeFluxNRT2_mulVec_injective
      simpa using h0
    have hpos := hW.2 (freeFluxNRT2.mulVec x) hNx
    have hdot : dotProduct x ((freeMassMatrixRT2 a b c).mulVec x) =
        dotProduct (freeFluxNRT2.mulVec x)
          ((rt2MassMatrix a b c).mulVec (freeFluxNRT2.mulVec x)) := by
      calc
        dotProduct x ((freeMassMatrixRT2 a b c).mulVec x)
            = dotProduct x ((freeFluxNRT2ᵀ *
                (rt2MassMatrix a b c * freeFluxNRT2)).mulVec x) := by
          simp [freeMassMatrixRT2, Matrix.mul_assoc]
        _ = dotProduct x (freeFluxNRT2ᵀ.mulVec
              ((rt2MassMatrix a b c * freeFluxNRT2).mulVec x)) := by
          rw [← Matrix.mulVec_mulVec]
        _ = dotProduct ((rt2MassMatrix a b c * freeFluxNRT2).mulVec x)
              (freeFluxNRT2.mulVec x) := by
          rw [Matrix.dotProduct_transpose_mulVec]
        _ = dotProduct (freeFluxNRT2.mulVec x)
              ((rt2MassMatrix a b c * freeFluxNRT2).mulVec x) := by
          rw [dotProduct_comm]
        _ = dotProduct (freeFluxNRT2.mulVec x)
              ((rt2MassMatrix a b c).mulVec (freeFluxNRT2.mulVec x)) := by
          rw [← Matrix.mulVec_mulVec]
    rw [hdot]
    exact hpos

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.freeWeakConstraintMatrixRT2_eq
#print axioms HOFVM.PFRTTri.freeWeakConstraintMatrixRT2_kernel
#print axioms HOFVM.PFRTTri.freeFluxNRT2_mulVec_injective
#print axioms HOFVM.PFRTTri.freeMassMatrixRT2_quadPosDef
