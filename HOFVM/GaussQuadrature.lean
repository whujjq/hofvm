/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# 三点 Gauss–Legendre 求积在 [-1, 1] 上的精确性

三点 Gauss–Legendre 规则用节点 `-√(3/5)`, `0`, `√(3/5)`、权重 `5/9`, `8/9`, `5/9`。
本文件证明它对 [-1, 1] 上次数 ≤ 5 的**所有**多项式精确：

    ∫ x in -1..1, p x = gauss3 p

（`gauss3_exact`）。这是 HOFVM 缺口 G4（T4 求积）的核心引理：P2/P3/P4 面通量被积
（常数 Λ、直边）次数 ≤ 4 < 5，故三点 Gauss 逐项精确，与精确面积分一致。

红灯断言：`lake env lean HOFVM/GaussQuadrature.lean` 退出 0 且 `#print axioms` 仅
`[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。

**尚未覆盖**（单独义务）：把 HOFVM 的面几何（`cellMid` / `integratedNormal`）映射到
参考面 [-1, 1] 的「transport」引理，即 `∫_σ g ds = |σ|/2 · ∫_{-1}^1 g(param(t)) dt`，
再把 `gauss3` 接到 `sipgFlux` 的积分口径。
-/

open scoped Interval
open intervalIntegral

noncomputable section

namespace HOFVM.GaussQuadrature

/-- 正 Gauss–Legendre 节点 `√(3/5)`。 -/
def gaussNode : ℝ := Real.sqrt (3 / 5)

/-- `gaussNode ^ 2 = 3 / 5`。 -/
lemma gaussNode_sq : gaussNode ^ 2 = (3 / 5 : ℝ) := by
  rw [gaussNode]
  exact Real.sq_sqrt (by norm_num)

/-- `gaussNode ^ 4 = 9 / 25`。 -/
lemma gaussNode_pow_four : gaussNode ^ 4 = (9 / 25 : ℝ) := by
  calc
    gaussNode ^ 4 = (gaussNode ^ 2) ^ 2 := by ring
    _ = ((3 / 5 : ℝ)) ^ 2 := by rw [gaussNode_sq]
    _ = (9 / 25 : ℝ) := by norm_num

/-- 三点 Gauss–Legendre 求积（[-1, 1]）。 -/
def gauss3 (f : ℝ → ℝ) : ℝ :=
  (5 / 9 : ℝ) * f (-gaussNode) + (8 / 9 : ℝ) * f 0 + (5 / 9 : ℝ) * f gaussNode

/-- 以 `Fin 6 → ℝ` 系数向量给出的多项式求值（次数 ≤ 5）。 -/
def polyAt (c : Fin 6 → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 6, c i * x ^ (i : ℕ)

/-- Gauss 规则对每个单项式 `x ↦ x ^ n`（`n = 0, …, 5`）精确。 -/
lemma gauss3_monomial (n : Fin 6) :
    ∫ x in (-1 : ℝ)..1, x ^ (n : ℕ) = gauss3 (fun x => x ^ (n : ℕ)) := by
  fin_cases n <;> norm_num [gauss3, gaussNode_sq, gaussNode_pow_four] <;> ring

/-- Gauss 规则对次数 ≤ 5 的**所有**多项式精确。 -/
theorem gauss3_exact (c : Fin 6 → ℝ) :
    ∫ x in (-1 : ℝ)..1, polyAt c x = gauss3 (polyAt c) := by
  simp only [polyAt, gauss3]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [gauss3_monomial i]
    simp only [gauss3]
    ring
  · intro i hi
    exact (continuous_const.mul (continuous_id.pow (i : ℕ))).intervalIntegrable (-1 : ℝ) 1

/-! ## 任意线段上的 Gauss 精确性（仿射 transport） -/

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

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.GaussQuadrature.gauss3_exact
#print axioms HOFVM.GaussQuadrature.gauss3_segment_exact
