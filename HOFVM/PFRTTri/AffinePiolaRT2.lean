/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2KKT
import HOFVM.PFRTTri.AffinePiolaEnergy

/-!
# Affine-Piola physical `r=2` local KKT solvability

The physical `r=2` affine-Piola mass matrix is the scaled reference mass
matrix with transformed SPD tensor entries.  Its SPD property and the reference
`r=2` constraint full column rank imply bijectivity of the physical local mixed
KKT map.  The physical constraint transformation, measure change of variables
and global assembly remain later layers.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def affinePiolaRT2MassMatrix {J LamInv : Matrix (Fin 2) (Fin 2) ℝ} :
    Matrix (Fin 15) (Fin 15) ℝ :=
  rt2MassMatrix
    ((affinePiolaM J LamInv) 0 0 / J.det)
    ((affinePiolaM J LamInv) 0 1 / J.det)
    ((affinePiolaM J LamInv) 1 1 / J.det)

theorem affinePiolaRT2MassMatrix_eq_smul {J LamInv : Matrix (Fin 2) (Fin 2) ℝ} :
    affinePiolaRT2MassMatrix (J := J) (LamInv := LamInv) =
      (1 / J.det) •
        rt2MassMatrix
          ((affinePiolaM J LamInv) 0 0)
          ((affinePiolaM J LamInv) 0 1)
          ((affinePiolaM J LamInv) 1 1) := by
  unfold affinePiolaRT2MassMatrix
  have h := rt2MassMatrix_scale (1 / J.det)
    ((affinePiolaM J LamInv) 0 0)
    ((affinePiolaM J LamInv) 0 1)
    ((affinePiolaM J LamInv) 1 1)
  rw [show (affinePiolaM J LamInv) 0 0 / J.det =
        (1 / J.det) * (affinePiolaM J LamInv) 0 0 by ring,
      show (affinePiolaM J LamInv) 0 1 / J.det =
        (1 / J.det) * (affinePiolaM J LamInv) 0 1 by ring,
      show (affinePiolaM J LamInv) 1 1 / J.det =
        (1 / J.det) * (affinePiolaM J LamInv) 1 1 by ring]
  exact h.symm

theorem affinePiolaRT2MassMatrix_quadPosDef {J LamInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : 0 < J.det) (hLam : LamInv.PosDef) :
    QuadPosDef (affinePiolaRT2MassMatrix (J := J) (LamInv := LamInv)) := by
  let M := affinePiolaM J LamInv
  have hM : M.PosDef := affinePiolaM_pos hJ hLam
  have he := posDef_fin2_entries hM
  have hMt : Mᵀ = M := affinePiolaM_symm hLam.1.eq
  have h10 : M 1 0 = M 0 1 := by
    have h := congrFun (congrFun hMt 1) 0
    simpa [Matrix.transpose_apply] using h.symm
  have hdetM : 0 < M 0 0 * M 1 1 - M 0 1 * M 0 1 := by
    have h := he.2
    rw [h10] at h
    exact h
  have hdet : 0 <
      (M 0 0 / J.det) * (M 1 1 / J.det)
        - (M 0 1 / J.det) ^ 2 := by
    have hd : J.det ≠ 0 := ne_of_gt hJ
    have hrewrite :
        (M 0 0 / J.det) * (M 1 1 / J.det) - (M 0 1 / J.det) ^ 2
          = (M 0 0 * M 1 1 - M 0 1 * M 0 1) / (J.det ^ 2) := by
      field_simp [hd]
    rw [hrewrite]
    exact div_pos hdetM (pow_pos hJ 2)
  unfold affinePiolaRT2MassMatrix
  exact rt2MassMatrix_quadPosDef (div_pos he.1 hJ) hdet

theorem affinePiolaRT2KKT_bijective {J LamInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : 0 < J.det) (hLam : LamInv.PosDef) :
    Function.Bijective
      (kktMap (affinePiolaRT2MassMatrix (J := J) (LamInv := LamInv))
        constraintMatrixRT2R) :=
  kktMap_bijective (affinePiolaRT2MassMatrix_quadPosDef hJ hLam)
    constraintMatrixRT2R_mulVec_injective

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.affinePiolaRT2KKT_bijective
