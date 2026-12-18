/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePureNeumannGauge

/-!
# Local pure-Neumann compatibility

For the reference RT1/RT2 pure-Neumann gauge KKT systems, the scalar gauge
multiplier vanishes precisely when the pressure RHS is orthogonal to the
constant-pressure kernel vector.  This isolates the compatibility condition of
the ungauged singular local problem.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

lemma gaugeSquareKKT_multiplier_zero_of_compatible {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {g k r1 : Fin m → ℝ} (r0 : Fin n → ℝ) (z : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ)
    (hBk : B.mulVec k = 0) (hgk : dotProduct g k ≠ 0)
    (hcompat : dotProduct r1 k = 0)
    (hz : gaugeSquareKKT W B g z = ((r0, r1), 0)) :
    z.2 = 0 := by
  have hpair := congrArg Prod.fst hz
  have h2 : -((Bᵀ).mulVec z.1.1) + z.2 • g = r1 := by
    simpa [gaugeSquareKKT] using congrArg Prod.snd hpair
  have hdot := congrArg (fun v : Fin m → ℝ => dotProduct k v) h2
  rw [dotProduct_add, dotProduct_neg, dotProduct_smul] at hdot
  have htrans0 : dotProduct ((Bᵀ).mulVec z.1.1) k =
      dotProduct z.1.1 (B.mulVec k) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have htrans : dotProduct k ((Bᵀ).mulVec z.1.1) = 0 := by
    rw [dotProduct_comm, htrans0, hBk, dotProduct_zero]
  rw [htrans] at hdot
  have hcompat' : dotProduct k r1 = 0 := by
    rw [dotProduct_comm]
    exact hcompat
  rw [hcompat'] at hdot
  have hmult : z.2 * dotProduct g k = 0 := by
    simpa [smul_eq_mul, dotProduct_comm] using hdot
  exact (mul_eq_zero.1 hmult).resolve_right hgk

lemma freeWeakConstraintMatrixRT1_mulVec_constantPressureVec3 :
    freeWeakConstraintMatrixRT1.mulVec constantPressureVec3 = 0 := by
  rw [freeWeakConstraintMatrixRT1_eq]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, constantPressureVec3, Fin.sum_univ_three]

lemma freeWeakConstraintMatrixRT2_mulVec_constantPressureVec6 :
    freeWeakConstraintMatrixRT2.mulVec constantPressureVec6 = 0 := by
  rw [freeWeakConstraintMatrixRT2_eq]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, constantPressureVec6, Fin.sum_univ_three]

lemma dot_constantPressureVec3_self : dotProduct constantPressureVec3 constantPressureVec3 = 1 := by
  simp [dotProduct, constantPressureVec3, Fin.sum_univ_three]

lemma dot_constantPressureVec6_self : dotProduct constantPressureVec6 constantPressureVec6 = 1 := by
  simp [dotProduct, constantPressureVec6, Fin.sum_univ_three]

theorem referenceRT1_pureNeumann_compatible_exists_unique {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (r0 : Fin 2 → ℝ) (r1 : Fin 3 → ℝ)
    (hcompat : dotProduct r1 constantPressureVec3 = 0) :
    ∃! z : ((Fin 2 → ℝ) × (Fin 3 → ℝ)) × ℝ,
      z.2 = 0 ∧
        gaugeSquareKKT (freeMassMatrixRT1 a b c) freeWeakConstraintMatrixRT1
          constantPressureVec3 z = ((r0, r1), 0) := by
  have hb := referenceRT1_pureNeumann_gauge_exists_unique ha hdet ((r0, r1), 0)
  obtain ⟨z, hz, huniq⟩ := hb
  have hz2 : z.2 = 0 := gaugeSquareKKT_multiplier_zero_of_compatible r0 z
    freeWeakConstraintMatrixRT1_mulVec_constantPressureVec3
    (by rw [dot_constantPressureVec3_self]; norm_num) hcompat hz
  refine ⟨z, ⟨hz2, hz⟩, ?_⟩
  intro w hw
  exact huniq w hw.2

theorem referenceRT2_pureNeumann_compatible_exists_unique {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (r0 : Fin 6 → ℝ) (r1 : Fin 6 → ℝ)
    (hcompat : dotProduct r1 constantPressureVec6 = 0) :
    ∃! z : ((Fin 6 → ℝ) × (Fin 6 → ℝ)) × ℝ,
      z.2 = 0 ∧
        gaugeSquareKKT (freeMassMatrixRT2 a b c) freeWeakConstraintMatrixRT2
          constantPressureVec6 z = ((r0, r1), 0) := by
  have hb := referenceRT2_pureNeumann_gauge_exists_unique ha hdet ((r0, r1), 0)
  obtain ⟨z, hz, huniq⟩ := hb
  have hz2 : z.2 = 0 := gaugeSquareKKT_multiplier_zero_of_compatible r0 z
    freeWeakConstraintMatrixRT2_mulVec_constantPressureVec6
    (by rw [dot_constantPressureVec6_self]; norm_num) hcompat hz
  refine ⟨z, ⟨hz2, hz⟩, ?_⟩
  intro w hw
  exact huniq w hw.2

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referenceRT1_pureNeumann_compatible_exists_unique
#print axioms HOFVM.PFRTTri.referenceRT2_pureNeumann_compatible_exists_unique
