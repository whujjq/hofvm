/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceTaylorTriangle
import HOFVM.PFRTTri.ReferenceReproductionNorms

/-!
# Second-order Taylor expansion and reference RT2
-/

namespace HOFVM.PFRTTri

open Set
open MvPolynomial
open MeasureTheory
open scoped BigOperators

theorem taylorPolyAt_two_eq_quadratic
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (x : Fin 2 → ℝ) :
    HOFVM.taylorPolyAt u 2 0 x =
      u 0 + fderiv ℝ u 0 x
        + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 u 0
          (fun _ : Fin 2 => x) := by
  unfold HOFVM.taylorPolyAt
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]
  norm_num
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hlin1 : ContDiff ℝ 1 (fun s : ℝ => s • x) := by fun_prop
  have hlin2 : ContDiff ℝ 2 (fun s : ℝ => s • x) := by fun_prop
  have hf1 : ContDiff ℝ 1 (fun s : ℝ => u (s • x)) := hu1.comp hlin1
  have hf2 : ContDiff ℝ 2 (fun s : ℝ => u (s • x)) := hu.comp hlin2
  have hd1 : derivWithin (fun s : ℝ => u (s • x)) (Icc (0 : ℝ) 1) 0 =
      fderiv ℝ u 0 x := by
    rw [← iteratedDerivWithin_one, iteratedDerivWithin_eq_iteratedDeriv (n := 1)
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hf1.contDiffAt (by simp)]
    simpa [iteratedFDeriv_one_apply] using
      HOFVM.iteratedDeriv_line_eq u 0 x 1 0 hu1
  have hd2 : iteratedDerivWithin 2 (fun s : ℝ => u (s • x)) (Icc (0 : ℝ) 1) 0 =
      iteratedFDeriv ℝ 2 u 0 (fun _ : Fin 2 => x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 2)
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hf2.contDiffAt (by simp)]
    simpa using HOFVM.iteratedDeriv_line_eq u 0 x 2 0 hu
  rw [hd1, hd2]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.taylorPolyAt_two_eq_quadratic
