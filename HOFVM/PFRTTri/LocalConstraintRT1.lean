/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import HOFVM.PFRTTri.KktAlgebra
import HOFVM.PFRTTri.ReferenceTensorEnergy

/-!
# Reference `RT_1` divergence-matrix and constraint full column rank

In the scaled reference `RT_1` basis, with pressure basis `{1, x, y}`, the
divergence map has the explicit matrix `divergenceMatrixRT1`.  Its transpose
`constraintMatrixRT1` is the `8 × 3` matrix `B` appearing in the mixed KKT
algebra `KktAlgebra.lean`.  This file proves that `B.mulVec` is injective
(full column rank), discharging the reference-cell `B` injectivity obligation.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Divergence matrix from reference `RT_1` coefficients to `P_1` coefficients
`(1, x, y)`. -/
noncomputable def divergenceMatrixRT1 : Matrix (Fin 3) (Fin 8) ℝ :=
  !![
    0, 1, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 1, 0
  ]

/-- Mixed constraint matrix `B = (divergence matrix)ᵀ`, `8 × 3`. -/
noncomputable def constraintMatrixRT1 : Matrix (Fin 8) (Fin 3) ℝ :=
  divergenceMatrixRT1ᵀ

theorem constraintMatrixRT1_mulVec_injective :
    Function.Injective constraintMatrixRT1.mulVec := by
  intro u v h
  have h1 := congrFun h 1
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp [constraintMatrixRT1, divergenceMatrixRT1, Matrix.mulVec_apply_eq_sum,
    Fin.sum_univ_three] at h1 h6 h7
  ext i
  fin_cases i <;> simp [h1, h6, h7]

/-- Concrete reference `RT_1` Schur complement is SPD for every SPD flux mass
matrix `W`, using the proved full column rank of `B`. -/
theorem constraintMatrixRT1_schur_quadPosDef {W : Matrix (Fin 8) (Fin 8) ℝ}
    (hW : QuadPosDef W) :
    QuadPosDef (schur W constraintMatrixRT1) :=
  schur_quadPosDef hW constraintMatrixRT1_mulVec_injective

/-- Concrete reference `RT_1` mixed KKT map is injective for every SPD flux
mass matrix `W`. -/
theorem constraintMatrixRT1_kktMap_injective {W : Matrix (Fin 8) (Fin 8) ℝ}
    (hW : QuadPosDef W) :
    Function.Injective (kktMap W constraintMatrixRT1) :=
  kktMap_injective hW constraintMatrixRT1_mulVec_injective

/-- The concrete constant-tensor reference flux matrix `W = rt1MassMatrix a b c`
is SPD and therefore its mixed Schur complement is SPD. -/
theorem referenceRT1_schur_quadPosDef {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    QuadPosDef (schur (rt1MassMatrix a b c) constraintMatrixRT1) :=
  constraintMatrixRT1_schur_quadPosDef (rt1MassMatrix_quadPosDef ha hdet)

/-- The concrete constant-tensor reference mixed KKT map is injective. -/
theorem referenceRT1_kktMap_injective {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Injective (kktMap (rt1MassMatrix a b c) constraintMatrixRT1) :=
  constraintMatrixRT1_kktMap_injective (rt1MassMatrix_quadPosDef ha hdet)

noncomputable def referenceKKTLinear {a b c : ℝ} :
    ((Fin 8 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] ((Fin 8 → ℝ) × (Fin 3 → ℝ)) where
  toFun := kktMap (rt1MassMatrix a b c) constraintMatrixRT1
  map_add' := by
    intro z w
    apply Prod.ext <;> funext i <;>
      simp [kktMap, Matrix.mulVec_add, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm]
  map_smul' := by
    intro s z
    apply Prod.ext
    · funext i
      simp [kktMap, Matrix.mulVec_smul]
      ring
    · funext i
      simp [kktMap, Matrix.mulVec_smul]

theorem referenceRT1_kktMap_bijective {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective (kktMap (rt1MassMatrix a b c) constraintMatrixRT1) := by
  refine ⟨referenceRT1_kktMap_injective ha hdet, ?_⟩
  have hinj : Function.Injective (referenceKKTLinear (a := a) (b := b) (c := c)) :=
    referenceRT1_kktMap_injective ha hdet
  exact (LinearMap.injective_iff_surjective.mp hinj)

theorem referenceRT1_kktMap_exists_unique {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 8 → ℝ) × (Fin 3 → ℝ)) :
    ∃! z : (Fin 8 → ℝ) × (Fin 3 → ℝ),
      kktMap (rt1MassMatrix a b c) constraintMatrixRT1 z = rhs := by
  have hb := referenceRT1_kktMap_bijective ha hdet
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.constraintMatrixRT1_mulVec_injective
#print axioms HOFVM.PFRTTri.constraintMatrixRT1_schur_quadPosDef
#print axioms HOFVM.PFRTTri.constraintMatrixRT1_kktMap_injective
#print axioms HOFVM.PFRTTri.rt1MassMatrix_quadPosDef
#print axioms HOFVM.PFRTTri.referenceRT1_schur_quadPosDef
#print axioms HOFVM.PFRTTri.referenceRT1_kktMap_injective
#print axioms HOFVM.PFRTTri.referenceRT1_kktMap_bijective
#print axioms HOFVM.PFRTTri.referenceRT1_kktMap_exists_unique
