/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePointwiseCoercivity

/-!
# Finite-patch variable-coefficient reference mass energy positivity

Sums the pointwise-SPD variable-coefficient RT1/RT2 mass energies over an
arbitrary finite patch of reference cells.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

theorem finite_patch_rt1VarMass_energy_pos {Cell : Type*} [Fintype Cell]
    (a00 a01 a10 a11 : Cell → ℝ × ℝ → ℝ)
    (h00 : ∀ c, Continuous (a00 c)) (h01 : ∀ c, Continuous (a01 c))
    (h10 : ∀ c, Continuous (a10 c)) (h11 : ∀ c, Continuous (a11 c))
    (hsym : ∀ c, a01 c = a10 c)
    (hpos : ∀ c z, z ∈ referenceTriangleSet → ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 c z * w 0 ^ 2 + a01 c z * w 0 * w 1
        + a10 c z * w 1 * w 0 + a11 c z * w 1 ^ 2)
    (v : Cell → Fin 8 → ℝ) (hv : ∃ c, v c ≠ 0) :
    0 < ∑ c : Cell,
      dotProduct (v c)
        ((rt1VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c)).mulVec (v c)) := by
  classical
  obtain ⟨c0, hc0⟩ := hv
  have hpd : ∀ c, QuadPosDef
      (rt1VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c)) := fun c =>
    rt1VarMassMatrix_quadPosDef_of_pointwise (a00 c) (a01 c) (a10 c) (a11 c)
      (h00 c) (h01 c) (h10 c) (h11 c) (hsym c)
      (fun z hz w hw => hpos c z hz w hw)
  have hnonneg : ∀ c, 0 ≤ dotProduct (v c)
      ((rt1VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c)).mulVec (v c)) := by
    intro c
    by_cases hz : v c = 0
    · simp [hz]
    · exact le_of_lt ((hpd c).2 (v c) hz)
  have hpos0 : 0 < dotProduct (v c0)
      ((rt1VarMassMatrix (a00 c0) (a01 c0) (a10 c0) (a11 c0)).mulVec (v c0)) :=
    (hpd c0).2 (v c0) hc0
  exact Finset.sum_pos' (fun c _ => hnonneg c)
    ⟨c0, Finset.mem_univ c0, hpos0⟩

theorem finite_patch_rt2VarMass_energy_pos {Cell : Type*} [Fintype Cell]
    (a00 a01 a10 a11 : Cell → (Fin 2 → ℝ) → ℝ)
    (h00 : ∀ c, Continuous (a00 c)) (h01 : ∀ c, Continuous (a01 c))
    (h10 : ∀ c, Continuous (a10 c)) (h11 : ∀ c, Continuous (a11 c))
    (hsym : ∀ c, a01 c = a10 c)
    (hpos : ∀ c x, x ∈ referenceTriangleSetFin → ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 < a00 c x * w 0 ^ 2 + a01 c x * w 0 * w 1
        + a10 c x * w 1 * w 0 + a11 c x * w 1 ^ 2)
    (v : Cell → Fin 15 → ℝ) (hv : ∃ c, v c ≠ 0) :
    0 < ∑ c : Cell,
      dotProduct (v c)
        ((rt2VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c)).mulVec (v c)) := by
  classical
  obtain ⟨c0, hc0⟩ := hv
  have hpd : ∀ c, QuadPosDef
      (rt2VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c)) := fun c =>
    rt2VarMassMatrix_quadPosDef_of_pointwise (a00 c) (a01 c) (a10 c) (a11 c)
      (h00 c) (h01 c) (h10 c) (h11 c) (hsym c)
      (fun x hx w hw => hpos c x hx w hw)
  have hnonneg : ∀ c, 0 ≤ dotProduct (v c)
      ((rt2VarMassMatrix (a00 c) (a01 c) (a10 c) (a11 c)).mulVec (v c)) := by
    intro c
    by_cases hz : v c = 0
    · simp [hz]
    · exact le_of_lt ((hpd c).2 (v c) hz)
  have hpos0 : 0 < dotProduct (v c0)
      ((rt2VarMassMatrix (a00 c0) (a01 c0) (a10 c0) (a11 c0)).mulVec (v c0)) :=
    (hpd c0).2 (v c0) hc0
  exact Finset.sum_pos' (fun c _ => hnonneg c)
    ⟨c0, Finset.mem_univ c0, hpos0⟩

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.finite_patch_rt1VarMass_energy_pos
#print axioms HOFVM.PFRTTri.finite_patch_rt2VarMass_energy_pos
