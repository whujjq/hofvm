import Mathlib
import HOFVM.GaussQuadrature

/-!
# G4 求积 transport：仿射换元 + 三点 Gauss 在任意线段上的精确性

把参考区间 [-1, 1] 上的 `gauss3_exact` 运输到任意线段 `[s0, s1]`：
仿射换元 `s = m + h·t`（`m = (s0+s1)/2`，`h = (s1-s0)/2`）把线段积分映到
参考区间，再对仿射复合后的多项式施加 `gauss3_exact`。
-/

open scoped Interval
open intervalIntegral

noncomputable section

namespace HOFVM.GaussQuadrature

/-- 线段中点 `(s0 + s1) / 2`。 -/
def segMid (s0 s1 : ℝ) : ℝ := (s0 + s1) / 2

/-- 线段半长 `(s1 - s0) / 2`。 -/
def segHalf (s0 s1 : ℝ) : ℝ := (s1 - s0) / 2

lemma segMid_add_segHalf_mul_neg_one (s0 s1 : ℝ) :
    segMid s0 s1 + segHalf s0 s1 * (-1 : ℝ) = s0 := by
  unfold segMid segHalf
  field_simp
  ring

lemma segMid_add_segHalf_mul_one (s0 s1 : ℝ) :
    segMid s0 s1 + segHalf s0 s1 * (1 : ℝ) = s1 := by
  unfold segMid segHalf
  field_simp
  ring

/-- (1) 仿射换元：`∫_s0^s1 g s = h · ∫_{-1}^1 g(m + h·t)`。 -/
lemma integral_affine_segment (g : ℝ → ℝ) (s0 s1 : ℝ) :
    ∫ s in s0..s1, g s =
      segHalf s0 s1 * ∫ t in (-1:ℝ)..1, g (segMid s0 s1 + segHalf s0 s1 * t) := by
  rw [← smul_eq_mul]
  rw [smul_integral_comp_add_mul (f := g) (c := segHalf s0 s1) (d := segMid s0 s1)]
  rw [segMid_add_segHalf_mul_neg_one, segMid_add_segHalf_mul_one]

/-- 仿射单项式在参考区间上的 Gauss 精确性（消去分母的形式）。 -/
lemma gauss3_affine_monomial_cleared (n : Fin 6) (m h : ℝ) :
    ((m + h)^((n:ℕ)+1) - (m - h)^((n:ℕ)+1)) =
      (h * ((n:ℕ)+1 : ℝ)) * gauss3 (fun t => (m + h * t)^(n:ℕ)) := by
  fin_cases n <;> simp [gauss3] <;> ring_nf <;>
    simp only [gaussNode_sq, gaussNode_pow_four] <;> ring

/-- 仿射单项式 `t ↦ (m + h·t)^n` 在 [-1, 1] 上被三点 Gauss 精确积分。 -/
lemma gauss3_affine_monomial (n : Fin 6) (m h : ℝ) :
    ∫ t in (-1:ℝ)..1, (m + h * t)^(n:ℕ) = gauss3 (fun t => (m + h * t)^(n:ℕ)) := by
  by_cases hh : h = 0
  · subst h
    simp [gauss3, smul_eq_mul]
    ring
  · rw [integral_comp_add_mul (f := fun s : ℝ => s ^ (n:ℕ)) (c := h) (d := m) hh]
    rw [smul_eq_mul]
    rw [integral_pow]
    fin_cases n <;> simp [gauss3] <;> field_simp [hh] <;> ring_nf <;>
      simp only [gaussNode_sq, gaussNode_pow_four] <;> ring

/-- 仿射复合多项式 `t ↦ polyAt c (m + h·t)` 在 [-1, 1] 上被三点 Gauss 精确积分。 -/
lemma gauss3_affine_exact (c : Fin 6 → ℝ) (m h : ℝ) :
    ∫ t in (-1:ℝ)..1, polyAt c (m + h * t) = gauss3 (fun t => polyAt c (m + h * t)) := by
  simp only [polyAt, gauss3]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [gauss3_affine_monomial i m h]
    simp only [gauss3]
    ring
  · intro i _
    have hcont : Continuous (fun x : ℝ => c i * (m + h * x) ^ (i : ℕ)) := by
      continuity
    exact hcont.intervalIntegrable (-1 : ℝ) 1

/-- (2) 线段上的 Gauss 精确性：次数 ≤ 5 的多项式在 `[s0, s1]` 上被三点 Gauss 精确积分。 -/
theorem gauss3_segment_exact (c : Fin 6 → ℝ) (s0 s1 : ℝ) :
    ∫ s in s0..s1, polyAt c s =
      segHalf s0 s1 * gauss3 (fun t => polyAt c (segMid s0 s1 + segHalf s0 s1 * t)) := by
  rw [integral_affine_segment (polyAt c) s0 s1]
  rw [gauss3_affine_exact c (segMid s0 s1) (segHalf s0 s1)]

end HOFVM.GaussQuadrature

#print axioms HOFVM.GaussQuadrature.gauss3_segment_exact
