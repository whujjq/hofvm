/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceEnergyMeasure
import HOFVM.PFRTTri.ReferenceRT2EnergyMeasure
import HOFVM.PFRTTri.AffinePiolaMeasure

/-!
# Actual L2 norms of reference `RT_1` and `RT_2` flux fields

The coefficient-to-field maps are interpreted as actual vector polynomials on
the reference triangle; their two-dimensional Lebesgue square integrals are
identified with the corresponding positive definite energy matrices.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def referenceL2Sq (q : R2PolyR × R2PolyR) : ℝ :=
  ∫ x in referenceTriangleSetFin,
    (MvPolynomial.eval (fun j : Fin 2 => x j) q.1) ^ 2
      + (MvPolynomial.eval (fun j : Fin 2 => x j) q.2) ^ 2 ∂volume

noncomputable def rt1Field (v : Fin 8 → ℝ) : R2PolyR × R2PolyR :=
  (scalarPoly (rt1D0 v), scalarPoly (rt1D1 v))

noncomputable def rt2Field (v : Fin 15 → ℝ) : R2PolyR × R2PolyR :=
  (scalarPoly3 (rt2XVec v), scalarPoly3 (rt2YVec v))

theorem rt1Field_l2Sq_eq_energy (v : Fin 8 → ℝ) :
    referenceL2Sq (rt1Field v) = rt1Energy 1 0 1 v := by
  unfold referenceL2Sq rt1Field
  dsimp only
  have h := rt1Energy_eq_fin_integral 1 0 1 v
  simp only [one_mul, zero_mul, mul_zero, zero_add, add_zero] at h
  exact h.symm

theorem rt2Field_l2Sq_eq_energy (v : Fin 15 → ℝ) :
    referenceL2Sq (rt2Field v) = rt2Energy 1 0 1 v := by
  unfold referenceL2Sq rt2Field
  dsimp only
  have h := rt2Energy_eq_fin_integral 1 0 1 v
  simp only [one_mul, zero_mul, mul_zero, zero_add, add_zero] at h
  exact h.symm

theorem rt1Field_l2Sq_pos {v : Fin 8 → ℝ} (hv : v ≠ 0) :
    0 < referenceL2Sq (rt1Field v) := by
  rw [rt1Field_l2Sq_eq_energy]
  exact rt1Energy_pos (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 * 1 - 0 ^ 2) hv

theorem rt2Field_l2Sq_pos {v : Fin 15 → ℝ} (hv : v ≠ 0) :
    0 < referenceL2Sq (rt2Field v) := by
  rw [rt2Field_l2Sq_eq_energy]
  exact rt2Energy_pos (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 * 1 - 0 ^ 2) hv

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt1Field_l2Sq_pos
#print axioms HOFVM.PFRTTri.rt2Field_l2Sq_pos
