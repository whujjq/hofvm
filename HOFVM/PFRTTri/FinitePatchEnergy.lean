/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.AffinePiolaEnergy
import HOFVM.PFRTTri.AffinePiolaRT2

/-!
# SPD product energy on an arbitrary finite patch

For any finite collection of affine cells with positive Jacobian determinants
and SPD coefficient matrices, the sum of the local affine-Piola quadratic
energies is positive whenever at least one cell has a nonzero flux vector.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

theorem finite_patch_energy_posRT1 {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ)
    (LamInv : Cell → Matrix (Fin 2) (Fin 2) ℝ)
    (hJ : ∀ c, 0 < (J c).det)
    (hLam : ∀ c, (LamInv c).PosDef)
    (v : Cell → Fin 8 → ℝ) (hv : ∃ c, v c ≠ 0) :
    0 < ∑ c : Cell,
      dotProduct (v c) ((affinePiolaMassMatrix (J := J c) (LamInv := LamInv c)).mulVec (v c)) := by
  classical
  obtain ⟨c0, hc0⟩ := hv
  have hnonneg : ∀ c, 0 ≤
      dotProduct (v c) ((affinePiolaMassMatrix (J := J c) (LamInv := LamInv c)).mulVec (v c)) := by
    intro c
    by_cases hzero : v c = 0
    · simp [hzero]
    · exact le_of_lt ((affinePiolaMassMatrix_quadPosDef (hJ c) (hLam c)).2 (v c) hzero)
  have hpos : 0 <
      dotProduct (v c0) ((affinePiolaMassMatrix (J := J c0) (LamInv := LamInv c0)).mulVec (v c0)) :=
    (affinePiolaMassMatrix_quadPosDef (hJ c0) (hLam c0)).2 (v c0) hc0
  exact Finset.sum_pos' (fun c _ => hnonneg c) ⟨c0, Finset.mem_univ c0, hpos⟩

theorem finite_patch_energy_posRT2 {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ)
    (LamInv : Cell → Matrix (Fin 2) (Fin 2) ℝ)
    (hJ : ∀ c, 0 < (J c).det)
    (hLam : ∀ c, (LamInv c).PosDef)
    (v : Cell → Fin 15 → ℝ) (hv : ∃ c, v c ≠ 0) :
    0 < ∑ c : Cell,
      dotProduct (v c)
        ((affinePiolaRT2MassMatrix (J := J c) (LamInv := LamInv c)).mulVec (v c)) := by
  classical
  obtain ⟨c0, hc0⟩ := hv
  have hnonneg : ∀ c, 0 ≤
      dotProduct (v c)
        ((affinePiolaRT2MassMatrix (J := J c) (LamInv := LamInv c)).mulVec (v c)) := by
    intro c
    by_cases hzero : v c = 0
    · simp [hzero]
    · exact le_of_lt ((affinePiolaRT2MassMatrix_quadPosDef (hJ c) (hLam c)).2 (v c) hzero)
  have hpos : 0 <
      dotProduct (v c0)
        ((affinePiolaRT2MassMatrix (J := J c0) (LamInv := LamInv c0)).mulVec (v c0)) :=
    (affinePiolaRT2MassMatrix_quadPosDef (hJ c0) (hLam c0)).2 (v c0) hc0
  exact Finset.sum_pos' (fun c _ => hnonneg c) ⟨c0, Finset.mem_univ c0, hpos⟩

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.finite_patch_energy_posRT1
#print axioms HOFVM.PFRTTri.finite_patch_energy_posRT2
