/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.AffinePiolaEnergy
import HOFVM.PFRTTri.LocalConstraintRT1

/-!
# Affine-Piola physical local KKT solvability

The physical affine-Piola mass matrix is SPD (proved in `AffinePiolaEnergy`)
and the reference constraint matrix has full column rank.  Hence the
finite-dimensional physical local KKT map is injective, and therefore
bijective, giving a unique local mixed solution for every local right-hand
side.

The physical constraint matrix is still the reference one here; the Piola
change-of-variables identity and global assembly remain later layers.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def affinePiolaKKTLinear {J LamInv : Matrix (Fin 2) (Fin 2) ℝ} :
    ((Fin 8 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] ((Fin 8 → ℝ) × (Fin 3 → ℝ)) where
  toFun := kktMap (affinePiolaMassMatrix J LamInv) constraintMatrixRT1
  map_add' := by
    intro z w
    apply Prod.ext
    · funext i
      simp [kktMap, Matrix.mulVec_add, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm]
    · funext i
      simp [kktMap, Matrix.mulVec_add]
      abel
  map_smul' := by
    intro s z
    apply Prod.ext
    · funext i
      simp [kktMap, Matrix.mulVec_smul]
      ring
    · funext i
      simp [kktMap, Matrix.mulVec_smul]

theorem affinePiolaKKT_bijective {J LamInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : 0 < J.det) (hLam : LamInv.PosDef) :
    Function.Bijective
      (kktMap (affinePiolaMassMatrix J LamInv) constraintMatrixRT1) := by
  refine ⟨?_, ?_⟩
  · exact constraintMatrixRT1_kktMap_injective
      (affinePiolaMassMatrix_quadPosDef hJ hLam)
  · have hinj : Function.Injective
        (affinePiolaKKTLinear (J := J) (LamInv := LamInv)) :=
      constraintMatrixRT1_kktMap_injective
        (affinePiolaMassMatrix_quadPosDef hJ hLam)
    exact LinearMap.injective_iff_surjective.mp hinj

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.affinePiolaKKT_bijective
