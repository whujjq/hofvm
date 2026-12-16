/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2Energy
import HOFVM.PFRTTri.ReferenceRT2Constraint
import HOFVM.PFRTTri.KktBijective

/-!
# Reference `r=2` local mixed KKT solvability

Combining the explicit `15 × 15` reference `RT_2` mass-matrix SPD theorem with
full column rank of the `15 × 6` constraint matrix gives bijectivity of the
reference `r=2` local mixed KKT map for every right-hand side.

This is still the reference-cell local mixed algebra; `r=2` DOF/unisolvence,
physical Piola constraints, global assembly/boundary/gauge and P3–P5 remain
separate obligations.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- Real `15 × 6` reference `r=2` constraint matrix. -/
noncomputable def constraintMatrixRT2R : Matrix (Fin 15) (Fin 6) ℝ :=
  !![
    0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    0, 2, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0;
    0, 0, 2, 0, 0, 0;
    0, 0, 0, 4, 0, 0;
    0, 0, 0, 0, 4, 0;
    0, 0, 0, 0, 0, 4
  ]

theorem constraintMatrixRT2R_mulVec_injective :
    Function.Injective constraintMatrixRT2R.mulVec := by
  intro u v h
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h12 := congrFun h 12
  have h13 := congrFun h 13
  have h14 := congrFun h 14
  simp [constraintMatrixRT2R, Matrix.mulVec_apply_eq_sum,
    Fin.sum_univ_succ] at h1 h3 h4 h12 h13 h14
  ext i
  fin_cases i <;> simp [h1, h3, h4, h12, h13, h14]

theorem referenceRT2_kktMap_bijective {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (kktMap (rt2MassMatrix a b c) constraintMatrixRT2R) :=
  kktMap_bijective (rt2MassMatrix_quadPosDef ha hdet)
    constraintMatrixRT2R_mulVec_injective

theorem referenceRT2_kktMap_exists_unique {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2)
    (rhs : (Fin 15 → ℝ) × (Fin 6 → ℝ)) :
    ∃! z : (Fin 15 → ℝ) × (Fin 6 → ℝ),
      kktMap (rt2MassMatrix a b c) constraintMatrixRT2R z = rhs := by
  have hb := referenceRT2_kktMap_bijective ha hdet
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referenceRT2_kktMap_bijective
#print axioms HOFVM.PFRTTri.referenceRT2_kktMap_exists_unique
#print axioms HOFVM.PFRTTri.constraintMatrixRT2R_mulVec_injective
