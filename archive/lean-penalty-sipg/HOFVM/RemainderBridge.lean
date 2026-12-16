/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.RemainderBounds
import HOFVM.LineRestriction
import Mathlib.Data.Rat.Cast.Order

/-!
# ℝ 分析界 → 代数分量界的桥（L1.5 component-bounds 收口）

真实光滑函数的采样值与导数是 **ℝ 值**，因此 `RemainderBounds.lean`（ℚ 代数层）
不能通过单纯 `Rat.cast` 直接复用；本文件建立**同形的 ℝ 标量镜像**并用
`reconR_cast` 把镜像与 ℚ 定义钉死（防镜像写错的变异测试）。

* `reconR` / `gradR`：`reconstructAvg` / `gradAvg` 的 ℝ 标量镜像；
* `abs_reconR_le` / `absNorm_gradR_le`：ℝ 版分量界（证明与 ℚ 版同构）；
* `reconR_bound_of_component_bounds`：给定 δu/δm/δH 分量上界即得残余重构值界；
* `segment_recon_remainder_le`：把 `LineRestriction` 的三条 segment Taylor 界
  代入分量界，得到「残余重构值 ≤ C·(几何因子)」的缝合定理。

全部 0 sorry。
-/

namespace HOFVM

open CMath

/-! ## ℝ 标量镜像 -/

/-- ℝ 值平均保持重构（`reconstructAvg` 的同形标量镜像）。 -/
noncomputable def reconR (u m0 m1 hxx hxy hyy ξ0 ξ1 s00 s01 s11 : ℝ) : ℝ :=
  u - (hxx * s00 + 2 * hxy * s01 + hyy * s11) / 2
    + m0 * ξ0 + m1 * ξ1
    + (hxx * ξ0 * ξ0 + 2 * hxy * ξ0 * ξ1 + hyy * ξ1 * ξ1) / 2

/-- ℝ 值重构梯度分量（`gradAvg` 的同形镜像，每分量三参数）。 -/
noncomputable def gradR (m h1 h2 ξ0 ξ1 : ℝ) : ℝ := m + h1 * ξ0 + h2 * ξ1

/-- 镜像保真：ℚ 数据的 `reconstructAvg` cast 到 ℝ 与 `reconR` 一致。 -/
theorem reconR_cast (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    reconR (d.u : ℝ) (d.m 0 : ℝ) (d.m 1 : ℝ) (d.H.hxx : ℝ) (d.H.hxy : ℝ) (d.H.hyy : ℝ)
      (xiAvg v x 0 : ℝ) (xiAvg v x 1 : ℝ)
      (sigmaAvg v 0 0 : ℝ) (sigmaAvg v 0 1 : ℝ) (sigmaAvg v 1 1 : ℝ)
      = (reconstructAvg d v x : ℝ) := by
  unfold reconR reconstructAvg
  push_cast
  ring

/-! ## ℝ 版标量引理（与 ℚ 版同构证明） -/

theorem abs_sub_add3_le_real (a b c d e : ℝ) :
    |a - b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 : |a - b + c + d + e| ≤ |a - b + c + d| + |e| := abs_add_le _ _
  have h2 : |a - b + c + d| ≤ |a - b + c| + |d| := abs_add_le _ _
  have h3 : |a - b + c| ≤ |a - b| + |c| := abs_add_le _ _
  have h4 : |a - b| ≤ |a| + |b| := abs_sub _ _
  have h5 : |a - b| + |c| ≤ (|a| + |b|) + |c| := add_le_add h4 le_rfl
  have h6 : (|a - b| + |c|) + |d| ≤ ((|a| + |b|) + |c|) + |d| := add_le_add h5 le_rfl
  have h7 : ((|a - b| + |c|) + |d|) + |e| ≤ (((|a| + |b|) + |c|) + |d|) + |e| :=
    add_le_add h6 le_rfl
  linarith [h1, h2, h3, h7]

theorem abs_second_moment_le_real (hxx hxy hyy s00 s01 s11 : ℝ) :
    |(hxx * s00 + 2 * hxy * s01 + hyy * s11) / 2|
      ≤ 2 * (|hxx| + |hxy| + |hyy|) * (|s00| + |s01| + |s11|) := by
  have hdiv : |(hxx * s00 + 2 * hxy * s01 + hyy * s11) / 2|
      ≤ |hxx * s00 + 2 * hxy * s01 + hyy * s11| := by
    rw [abs_div]
    exact div_le_self (abs_nonneg _) (by norm_num)
  have hsum : |hxx * s00 + 2 * hxy * s01 + hyy * s11|
      ≤ |hxx * s00| + |2 * hxy * s01| + |hyy * s11| := by
    calc |hxx * s00 + 2 * hxy * s01 + hyy * s11|
        ≤ |hxx * s00 + 2 * hxy * s01| + |hyy * s11| := abs_add_le _ _
      _ ≤ (|hxx * s00| + |2 * hxy * s01|) + |hyy * s11| :=
          add_le_add (abs_add_le _ _) le_rfl
  have k0 : |hxx * s00| = |hxx| * |s00| := abs_mul _ _
  have k1 : |2 * hxy * s01| = 2 * |hxy| * |s01| := by
    rw [abs_mul, abs_mul, abs_two]
  have k2 : |hyy * s11| = |hyy| * |s11| := abs_mul _ _
  have b0 : |hxx| * |s00| ≤ |hxx| * (|s00| + |s01| + |s11|) := by
    have t : |s00| ≤ |s00| + |s01| + |s11| := by nlinarith [abs_nonneg s01, abs_nonneg s11]
    exact mul_le_mul_of_nonneg_left t (abs_nonneg _)
  have b1 : 2 * |hxy| * |s01| ≤ 2 * |hxy| * (|s00| + |s01| + |s11|) := by
    have t : |s01| ≤ |s00| + |s01| + |s11| := by nlinarith [abs_nonneg s00, abs_nonneg s11]
    exact mul_le_mul_of_nonneg_left t (mul_nonneg (by norm_num) (abs_nonneg hxy))
  have b2 : |hyy| * |s11| ≤ |hyy| * (|s00| + |s01| + |s11|) := by
    have t : |s11| ≤ |s00| + |s01| + |s11| := by nlinarith [abs_nonneg s00, abs_nonneg s01]
    exact mul_le_mul_of_nonneg_left t (abs_nonneg _)
  rw [k0, k1, k2] at hsum
  nlinarith [hdiv, hsum, b0, b1, b2,
    abs_nonneg hxx, abs_nonneg hxy, abs_nonneg hyy,
    abs_nonneg s00, abs_nonneg s01, abs_nonneg s11]

theorem abs_linear_term_le_real (m0 m1 x0 x1 : ℝ) :
    |m0 * x0| + |m1 * x1| ≤ (|m0| + |m1|) * (|x0| + |x1|) := by
  have a : |m0 * x0| = |m0| * |x0| := abs_mul _ _
  have b : |m1 * x1| = |m1| * |x1| := abs_mul _ _
  rw [a, b]
  have c0 : |m0| * |x0| ≤ |m0| * (|x0| + |x1|) := by
    have t : |x0| ≤ |x0| + |x1| := by nlinarith [abs_nonneg x1]
    exact mul_le_mul_of_nonneg_left t (abs_nonneg _)
  have c1 : |m1| * |x1| ≤ |m1| * (|x0| + |x1|) := by
    have t : |x1| ≤ |x0| + |x1| := by nlinarith [abs_nonneg x0]
    exact mul_le_mul_of_nonneg_left t (abs_nonneg _)
  nlinarith [c0, c1, abs_nonneg m0, abs_nonneg m1, abs_nonneg x0, abs_nonneg x1]

theorem abs_quad_term_le_real (hxx hxy hyy x0 x1 : ℝ) :
    |(hxx * x0 * x0 + 2 * hxy * x0 * x1 + hyy * x1 * x1) / 2|
      ≤ 2 * (|hxx| + |hxy| + |hyy|) * ((|x0| + |x1|) * (|x0| + |x1|)) := by
  have hdiv : |(hxx * x0 * x0 + 2 * hxy * x0 * x1 + hyy * x1 * x1) / 2|
      ≤ |hxx * x0 * x0 + 2 * hxy * x0 * x1 + hyy * x1 * x1| := by
    rw [abs_div]
    exact div_le_self (abs_nonneg _) (by norm_num)
  have hsum : |hxx * x0 * x0 + 2 * hxy * x0 * x1 + hyy * x1 * x1|
      ≤ |hxx * x0 * x0| + |2 * hxy * x0 * x1| + |hyy * x1 * x1| := by
    calc |hxx * x0 * x0 + 2 * hxy * x0 * x1 + hyy * x1 * x1|
        ≤ |hxx * x0 * x0 + 2 * hxy * x0 * x1| + |hyy * x1 * x1| := abs_add_le _ _
      _ ≤ (|hxx * x0 * x0| + |2 * hxy * x0 * x1|) + |hyy * x1 * x1| :=
          add_le_add (abs_add_le _ _) le_rfl
  have a0 : |hxx * x0 * x0| = |hxx| * (|x0| * |x0|) := by
    rw [abs_mul, abs_mul]
    ring
  have a1 : |2 * hxy * x0 * x1| = 2 * |hxy| * (|x0| * |x1|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    ring
  have a2 : |hyy * x1 * x1| = |hyy| * (|x1| * |x1|) := by
    rw [abs_mul, abs_mul]
    ring
  have q0 : |x0| * |x0| ≤ (|x0| + |x1|) * (|x0| + |x1|) := by
    nlinarith [abs_nonneg x0, abs_nonneg x1]
  have q1 : |x0| * |x1| ≤ (|x0| + |x1|) * (|x0| + |x1|) := by
    nlinarith [abs_nonneg x0, abs_nonneg x1]
  have q2 : |x1| * |x1| ≤ (|x0| + |x1|) * (|x0| + |x1|) := by
    nlinarith [abs_nonneg x0, abs_nonneg x1]
  rw [a0, a1, a2] at hsum
  nlinarith [hdiv, hsum, q0, q1, q2,
    abs_nonneg hxx, abs_nonneg hxy, abs_nonneg hyy,
    abs_nonneg x0, abs_nonneg x1]

/-! ## ℝ 版分量界 -/

/-- **ℝ 版重构值分量界**：与 `abs_reconstructAvg_le` 同形。 -/
theorem abs_reconR_le (u m0 m1 hxx hxy hyy ξ0 ξ1 s00 s01 s11 : ℝ) :
    |reconR u m0 m1 hxx hxy hyy ξ0 ξ1 s00 s01 s11| ≤
      |u| + 2 * (|m0| + |m1|) * (|ξ0| + |ξ1|)
        + 2 * (|hxx| + |hxy| + |hyy|)
            * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) := by
  unfold reconR
  have hsplit := abs_sub_add3_le_real u
    ((hxx * s00 + 2 * hxy * s01 + hyy * s11) / 2)
    (m0 * ξ0) (m1 * ξ1)
    ((hxx * ξ0 * ξ0 + 2 * hxy * ξ0 * ξ1 + hyy * ξ1 * ξ1) / 2)
  have hX := abs_second_moment_le_real hxx hxy hyy s00 s01 s11
  have hL := abs_linear_term_le_real m0 m1 ξ0 ξ1
  have hY := abs_quad_term_le_real hxx hxy hyy ξ0 ξ1
  have nn : 0 ≤ (|m0| + |m1|) * (|ξ0| + |ξ1|) :=
    mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  nlinarith [hsplit, hX, hL, hY, nn, abs_nonneg u,
    abs_nonneg m0, abs_nonneg m1, abs_nonneg hxx, abs_nonneg hxy, abs_nonneg hyy,
    abs_nonneg s00, abs_nonneg s01, abs_nonneg s11, abs_nonneg ξ0, abs_nonneg ξ1]

/-- ℝ 版梯度分量界（单分量）。 -/
theorem abs_gradR_le (m h1 h2 ξ0 ξ1 : ℝ) :
    |gradR m h1 h2 ξ0 ξ1| ≤ |m| + |h1| * |ξ0| + |h2| * |ξ1| := by
  unfold gradR
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_mul, abs_mul]

/-- ℝ 版梯度联合界（两分量，与 `absNorm_gradAvg_le` 同形）。 -/
theorem absNorm_gradR_le (m0 m1 hxx hxy hyy ξ0 ξ1 : ℝ) :
    |gradR m0 hxx hxy ξ0 ξ1| + |gradR m1 hxy hyy ξ0 ξ1| ≤
      (|m0| + |m1|) + (|hxx| + |hxy| + |hyy|) * (|ξ0| + |ξ1|) := by
  have h0 := abs_gradR_le m0 hxx hxy ξ0 ξ1
  have h1 := abs_gradR_le m1 hxy hyy ξ0 ξ1
  have p1 : 0 ≤ |hxx| * |ξ1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have p2 : 0 ≤ |hyy| * |ξ0| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have key : (|hxx| + |hxy| + |hyy|) * (|ξ0| + |ξ1|)
      = |hxx| * |ξ0| + |hxx| * |ξ1| + |hxy| * |ξ0| + |hxy| * |ξ1|
        + |hyy| * |ξ0| + |hyy| * |ξ1| := by ring
  rw [key]
  nlinarith [h0, h1, p1, p2,
    abs_nonneg m0, abs_nonneg m1, abs_nonneg hxx, abs_nonneg hxy, abs_nonneg hyy,
    abs_nonneg ξ0, abs_nonneg ξ1]

/-! ## 分量上界 ⇒ 残余重构值界 -/

/-- **分量上界传播**：`|δu| ≤ Au`、`|δm_i| ≤ Am`、`|δH_ij| ≤ AH`（常数非负）
蕴含残余重构值受 `Au + 4·Am·|ξ| + 6·AH·(|Σ|+|ξ|²)` 控制。 -/
theorem reconR_bound_of_component_bounds
    (δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11 Au Am AH : ℝ)
    (hu : |δu| ≤ Au) (hm0 : |δm0| ≤ Am) (hm1 : |δm1| ≤ Am)
    (hxx : |δhxx| ≤ AH) (hxy : |δhxy| ≤ AH) (hyy : |δhyy| ≤ AH)
    (hAu : 0 ≤ Au) (hAm : 0 ≤ Am) (hAH : 0 ≤ AH) :
    |reconR δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11| ≤
      Au + 2 * (2 * Am) * (|ξ0| + |ξ1|)
        + 2 * (3 * AH) * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) := by
  have hbase := abs_reconR_le δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11
  have hX : 0 ≤ |ξ0| + |ξ1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hY : 0 ≤ |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) := by
    have : 0 ≤ (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) := mul_nonneg hX hX
    have s : 0 ≤ |s00| + |s01| + |s11| :=
      add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    linarith
  have gm : |δm0| + |δm1| ≤ 2 * Am := by linarith
  have gH : |δhxx| + |δhxy| + |δhyy| ≤ 3 * AH := by linarith
  have step1 : 2 * (|δm0| + |δm1|) * (|ξ0| + |ξ1|) ≤ 2 * (2 * Am) * (|ξ0| + |ξ1|) := by
    have : |δm0| + |δm1| ≥ 0 := add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [gm, hX, hAm]
  have step2 : 2 * (|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      ≤ 2 * (3 * AH) * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) := by
    nlinarith [gH, hY, hAH]
  linarith [hbase, hu, step1, step2]

/-- **segment Taylor 界 × 分量传播**（缝合定理）：
沿线段的三阶方向导界为 `C ≥ 0` 时，残余数据（真实值 − 二次 Taylor 值）
代入重构公式，其绝对值受 `C·(1/6 + 2|ξ| + 6(|Σ|+|ξ|²))` 控制。 -/
theorem segment_recon_remainder_le
    (δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11 C : ℝ)
    (hu : |δu| ≤ C / 6) (hm0 : |δm0| ≤ C / 2) (hm1 : |δm1| ≤ C / 2)
    (hxx : |δhxx| ≤ C) (hxy : |δhxy| ≤ C) (hyy : |δhyy| ≤ C) (hC : 0 ≤ C) :
    |reconR δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11| ≤
      C * (1 / 6 + 2 * (|ξ0| + |ξ1|)
        + 6 * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by
  have h := reconR_bound_of_component_bounds δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11
    (C / 6) (C / 2) C hu hm0 hm1 hxx hxy hyy (by positivity) (by positivity) hC
  have hexp : C / 6 + 2 * (2 * (C / 2)) * (|ξ0| + |ξ1|)
      + 2 * (3 * C) * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      = C * (1 / 6 + 2 * (|ξ0| + |ξ1|)
        + 6 * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by ring
  rw [hexp] at h
  exact h

end HOFVM

#print axioms HOFVM.reconR_cast
#print axioms HOFVM.abs_reconR_le
#print axioms HOFVM.absNorm_gradR_le
#print axioms HOFVM.reconR_bound_of_component_bounds
#print axioms HOFVM.segment_recon_remainder_le
