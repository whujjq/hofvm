/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceMixedRT1
import HOFVM.PFRTTri.ReferenceMixedRT2
import HOFVM.PFRTTri.ReferenceWeakNeumannKernel
import HOFVM.PFRTTri.ReferenceWeakNeumannKernelRT2

/-!
# Bridge from unweighted to weak mass-weighted RT constraints

The mixed reference KKT theorems in `ReferenceMixedRT1` and `ReferenceMixedRT2`
use the unweighted divergence-transpose constraint `Fᵀ * constraintMatrixRT*`.
The weak Neumann-kernel files instead use the mass-weighted constraint
`weakConstraintMatrixRT* = constraintMatrix * pressureMassMatrix`.
Both constraint matrices have the same columns up to right multiplication by an
invertible pressure mass matrix.  This file proves injectivity of the pressure
mass matrices, gives the generic composition bridge for rectangular matrices,
and transfers the mixed KKT bijectivity and existence/uniqueness results to the
weak constraint convention.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Generic injectivity bridge for rectangular real matrices: if `A.mulVec`
and `M.mulVec` are injective, then so is `(A * M).mulVec`. -/
theorem mulVec_mul_injective {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {M : Matrix (Fin n) (Fin k) ℝ}
    (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec) :
    Function.Injective ((A * M).mulVec) := by
  intro x y h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hM (hA h)

/-- The `P_1` pressure mass matrix is injective. -/
theorem pressureMassMatrixP1_mulVec_injective :
    Function.Injective pressureMassMatrixP1.mulVec := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [pressureMassMatrixP1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    at h0 h1 h2
  funext i
  fin_cases i <;> simp
  all_goals linarith

/-- Explicit left inverse of `pressureMassMatrixP2`. -/
noncomputable def pressureMassMatrixP2LeftInverse :
    Matrix (Fin 6) (Fin 6) ℝ :=
  !![
    72, -240, -240, 180, 360, 180;
    -240, 1200, 600, -1080, -1440, -360;
    -240, 600, 1200, -360, -1440, -1080;
    180, -1080, -360, 1080, 1080, 180;
    360, -1440, -1440, 1080, 2880, 1080;
    180, -360, -1080, 180, 1080, 1080
  ]

set_option maxHeartbeats 4000000 in
theorem pressureMassMatrixP2LeftInverse_mul :
    pressureMassMatrixP2LeftInverse * pressureMassMatrixP2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pressureMassMatrixP2LeftInverse, pressureMassMatrixP2, Matrix.mul_apply,
      Fin.sum_univ_succ] <;>
    norm_num

/-- The `P_2` pressure mass matrix is injective. -/
theorem pressureMassMatrixP2_mulVec_injective :
    Function.Injective pressureMassMatrixP2.mulVec := by
  intro x y h
  have h' : pressureMassMatrixP2LeftInverse.mulVec
        (pressureMassMatrixP2.mulVec x) =
      pressureMassMatrixP2LeftInverse.mulVec
        (pressureMassMatrixP2.mulVec y) :=
    congrArg pressureMassMatrixP2LeftInverse.mulVec h
  have hx : pressureMassMatrixP2LeftInverse.mulVec
        (pressureMassMatrixP2.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, pressureMassMatrixP2LeftInverse_mul,
      Matrix.one_mulVec]
  have hy : pressureMassMatrixP2LeftInverse.mulVec
        (pressureMassMatrixP2.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec, pressureMassMatrixP2LeftInverse_mul,
      Matrix.one_mulVec]
  rw [hx, hy] at h'
  exact h'

/-- `constraintMatrixRT2Real` agrees with the explicit real constraint matrix
`constraintMatrixRT2R` used by the mixed RT2 KKT theorem. -/
lemma constraintMatrixRT2Real_eq_constraintMatrixRT2R :
    constraintMatrixRT2Real = constraintMatrixRT2R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [constraintMatrixRT2Real, constraintMatrixRT2, divergenceMatrixRT2,
      constraintMatrixRT2R, Matrix.map_apply, Matrix.transpose_apply]

/-- The weak RT1 reduced constraint `Fᵀ * weakConstraintMatrixRT1` is injective. -/
theorem F_transpose_weakConstraintMatrixRT1_mulVec_injective :
    Function.Injective ((Fᵀ * weakConstraintMatrixRT1).mulVec) := by
  have h : Fᵀ * weakConstraintMatrixRT1 =
      (Fᵀ * constraintMatrixRT1) * pressureMassMatrixP1 := by
    simp [weakConstraintMatrixRT1, Matrix.mul_assoc]
  rw [h]
  exact mulVec_mul_injective F_transpose_constraintMatrixRT1_mulVec_injective
    pressureMassMatrixP1_mulVec_injective

/-- The weak RT2 reduced constraint `FRT2ᵀ * weakConstraintMatrixRT2` is
injective. -/
theorem F_transpose_weakConstraintMatrixRT2_mulVec_injective :
    Function.Injective ((FRT2ᵀ * weakConstraintMatrixRT2).mulVec) := by
  have h : FRT2ᵀ * weakConstraintMatrixRT2 =
      (FRT2ᵀ * constraintMatrixRT2R) * pressureMassMatrixP2 := by
    rw [weakConstraintMatrixRT2, constraintMatrixRT2Real_eq_constraintMatrixRT2R,
      Matrix.mul_assoc]
  rw [h]
  exact mulVec_mul_injective F_transpose_constraintMatrixRT2R_mulVec_injective
    pressureMassMatrixP2_mulVec_injective

/-- Mixed RT1 reduced KKT map with the weak mass-weighted constraint is
bijective. -/
theorem mixed_rt1_kkt_weak_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (Fᵀ * rt1MassMatrix a b c * F)
        (Fᵀ * weakConstraintMatrixRT1)) :=
  reduced_kkt_bijective (rt1MassMatrix_quadPosDef ha hdet) F_mulVec_injective
    F_transpose_weakConstraintMatrixRT1_mulVec_injective

/-- Mixed RT1 weak-constraint KKT system has a unique solution for every
right-hand side. -/
theorem mixed_rt1_kkt_weak_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 6 → ℝ) × (Fin 3 → ℝ)) :
    ∃! z : (Fin 6 → ℝ) × (Fin 3 → ℝ),
      kktMap (Fᵀ * rt1MassMatrix a b c * F)
        (Fᵀ * weakConstraintMatrixRT1) z = rhs :=
  reduced_kkt_exists_unique (rt1MassMatrix_quadPosDef ha hdet) F_mulVec_injective
    F_transpose_weakConstraintMatrixRT1_mulVec_injective rhs

/-- Mixed RT2 reduced KKT map with the weak mass-weighted constraint is
bijective. -/
theorem mixed_rt2_kkt_weak_bijective (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (FRT2ᵀ * rt2MassMatrix a b c * FRT2)
        (FRT2ᵀ * weakConstraintMatrixRT2)) :=
  reduced_kkt_bijective (rt2MassMatrix_quadPosDef ha hdet) FRT2_mulVec_injective
    F_transpose_weakConstraintMatrixRT2_mulVec_injective

/-- Mixed RT2 weak-constraint KKT system has a unique solution for every
right-hand side. -/
theorem mixed_rt2_kkt_weak_exists_unique (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 12 → ℝ) × (Fin 6 → ℝ)) :
    ∃! z : (Fin 12 → ℝ) × (Fin 6 → ℝ),
      kktMap (FRT2ᵀ * rt2MassMatrix a b c * FRT2)
        (FRT2ᵀ * weakConstraintMatrixRT2) z = rhs :=
  reduced_kkt_exists_unique (rt2MassMatrix_quadPosDef ha hdet) FRT2_mulVec_injective
    F_transpose_weakConstraintMatrixRT2_mulVec_injective rhs

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.mulVec_mul_injective
#print axioms HOFVM.PFRTTri.pressureMassMatrixP1_mulVec_injective
#print axioms HOFVM.PFRTTri.pressureMassMatrixP2_mulVec_injective
#print axioms HOFVM.PFRTTri.constraintMatrixRT2Real_eq_constraintMatrixRT2R
#print axioms HOFVM.PFRTTri.F_transpose_weakConstraintMatrixRT1_mulVec_injective
#print axioms HOFVM.PFRTTri.F_transpose_weakConstraintMatrixRT2_mulVec_injective
#print axioms HOFVM.PFRTTri.mixed_rt1_kkt_weak_bijective
#print axioms HOFVM.PFRTTri.mixed_rt1_kkt_weak_exists_unique
#print axioms HOFVM.PFRTTri.mixed_rt2_kkt_weak_bijective
#print axioms HOFVM.PFRTTri.mixed_rt2_kkt_weak_exists_unique
