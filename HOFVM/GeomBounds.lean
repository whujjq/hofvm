/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.AvgReconstruction
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# 几何量界（L1.5 缺口 3）

形状正则网格上，局部坐标与二阶中心矩受网格尺寸 `h` 的幂次控制：

* `xiAvg_mid_le`：中点保持局部坐标界（纯代数）；
* `xiAvg_cellMid_le`：面中点局部坐标 `|ξ_i| ≤ h`；
* `triAvg_xi_mul_le` / `sigmaAvg_le`：二阶中心矩 `|Σ_ij| ≤ h²`。

形状正则 `ShapeRegular v h` 是标准网格假设的 Lean 化表述：
非退化（`area ≠ 0`）、重心扇三角剖分一致定向（`ringArea ≥ 0`）、
顶点与形心相对重心的位移 `≤ h`（`h` 为直径）。全部 0 sorry。
-/

namespace HOFVM

open CMath

/-! ## 形状正则假设 -/

/-- 形状正则：非退化 + 重心扇一致定向 + 顶点/形心局部坐标 ≤ h。 -/
structure ShapeRegular {n : ℕ} (v : Fin n → Pt) (h : ℚ) : Prop where
  area_ne : area v ≠ 0
  ring_pos : ∀ σ : Fin n, 0 ≤ ringArea v σ
  vert_xi_le : ∀ σ : Fin n, ∀ i : Fin 2, |xiAvg v (v σ) i| ≤ h
  bary_xi_le : ∀ i : Fin 2, |xiAvg v (barycenter v) i| ≤ h

/-! ## 中点保持局部坐标界 -/

/-- 三点平均的绝对值界（分母 3 的显式版）。 -/
theorem abs_avg3_le (p1 p2 p3 h : ℚ)
    (h1 : |p1| ≤ h) (h2 : |p2| ≤ h) (h3 : |p3| ≤ h) :
    |(p1 + p2 + p3) / 3| ≤ h := by
  rw [abs_div]
  have hthree : |(3 : ℚ)| = 3 := by norm_num
  rw [hthree]
  have hsum : |p1 + p2 + p3| ≤ 3 * h := by
    have e1 : |p1 + p2 + p3| ≤ |p1| + |p2| + |p3| := by
      calc |p1 + p2 + p3| ≤ |p1 + p2| + |p3| := abs_add_le _ _
        _ ≤ (|p1| + |p2|) + |p3| := add_le_add (abs_add_le _ _) le_rfl
    nlinarith [e1, h1, h2, h3]
  have hdiv : |p1 + p2 + p3| / 3 ≤ (3 * h) / 3 :=
    div_le_div_of_nonneg_right hsum (by norm_num)
  norm_num at hdiv
  exact hdiv

/-- 中点保持局部坐标界：`ξ(mid a b) = (ξ(a) + ξ(b))/2`。 -/
theorem xiAvg_mid_le {n : ℕ} (v : Fin n → Pt) (a b : Pt) (h : ℚ) (i : Fin 2)
    (ha : |xiAvg v a i| ≤ h) (hb : |xiAvg v b i| ≤ h) :
    |xiAvg v (mid a b) i| ≤ h := by
  change |mid a b i - meanCenter v i| ≤ h
  have hmid : mid a b i - meanCenter v i = ((a i - meanCenter v i) + (b i - meanCenter v i)) / 2 := by
    simp only [mid]
    ring_nf
  rw [hmid, abs_div]
  have htri : |(a i - meanCenter v i) + (b i - meanCenter v i)| / |(2 : ℚ)|
      ≤ (|a i - meanCenter v i| + |b i - meanCenter v i|) / |(2 : ℚ)| := by
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    exact abs_add_le _ _
  have htwo : |(2 : ℚ)| = 2 := by norm_num
  rw [htwo] at htri
  have ha' : |a i - meanCenter v i| ≤ h := by simpa [xiAvg] using ha
  have hb' : |b i - meanCenter v i| ≤ h := by simpa [xiAvg] using hb
  have hsum : |a i - meanCenter v i| + |b i - meanCenter v i| ≤ 2 * h := by
    nlinarith [ha', hb']
  nlinarith

/-- 面中点局部坐标界：`|ξ_i(x_σ)| ≤ h`。 -/
theorem xiAvg_cellMid_le {n : ℕ} (v : Fin n → Pt) (σ : Fin n) (h : ℚ)
    (hr : ShapeRegular v h) (i : Fin 2) :
    |xiAvg v (cellMid v σ) i| ≤ h := by
  simpa [cellMid] using
    xiAvg_mid_le v (v σ) (v (finRotate n σ)) h i (hr.vert_xi_le σ i) (hr.vert_xi_le (finRotate n σ) i)

/-! ## 二阶中心矩界 -/

/-- 单个扇三角形的 `ξ_i ξ_j` 三边中点平均值 ≤ h²。 -/
theorem triAvg_xi_mul_le {n : ℕ} (v : Fin n → Pt) (σ : Fin n) (h : ℚ)
    (hr : ShapeRegular v h) (i j : Fin 2) :
    |triAvg (barycenter v) (v σ) (v (finRotate n σ))
        (fun x => xiAvg v x i * xiAvg v x j)| ≤ h * h := by
  unfold triAvg
  refine abs_avg3_le _ _ _ (h * h) ?_ ?_ ?_
  · rw [abs_mul]
    have hi : |xiAvg v (mid (barycenter v) (v σ)) i| ≤ h :=
      xiAvg_mid_le v (barycenter v) (v σ) h i (hr.bary_xi_le i) (hr.vert_xi_le σ i)
    have hj : |xiAvg v (mid (barycenter v) (v σ)) j| ≤ h :=
      xiAvg_mid_le v (barycenter v) (v σ) h j (hr.bary_xi_le j) (hr.vert_xi_le σ j)
    exact mul_le_mul hi hj (abs_nonneg _) (le_trans (abs_nonneg _) hi)
  · rw [abs_mul]
    have hi : |xiAvg v (mid (v σ) (v (finRotate n σ))) i| ≤ h :=
      xiAvg_mid_le v (v σ) (v (finRotate n σ)) h i (hr.vert_xi_le σ i) (hr.vert_xi_le (finRotate n σ) i)
    have hj : |xiAvg v (mid (v σ) (v (finRotate n σ))) j| ≤ h :=
      xiAvg_mid_le v (v σ) (v (finRotate n σ)) h j (hr.vert_xi_le σ j) (hr.vert_xi_le (finRotate n σ) j)
    exact mul_le_mul hi hj (abs_nonneg _) (le_trans (abs_nonneg _) hi)
  · rw [abs_mul]
    have hi : |xiAvg v (mid (v (finRotate n σ)) (barycenter v)) i| ≤ h :=
      xiAvg_mid_le v (v (finRotate n σ)) (barycenter v) h i
        (hr.vert_xi_le (finRotate n σ) i) (hr.bary_xi_le i)
    have hj : |xiAvg v (mid (v (finRotate n σ)) (barycenter v)) j| ≤ h :=
      xiAvg_mid_le v (v (finRotate n σ)) (barycenter v) h j
        (hr.vert_xi_le (finRotate n σ) j) (hr.bary_xi_le j)
    exact mul_le_mul hi hj (abs_nonneg _) (le_trans (abs_nonneg _) hi)

/-- **二阶中心矩界**：`|Σ_ij| ≤ h²`。 -/
theorem sigmaAvg_le {n : ℕ} (v : Fin n → Pt) (h : ℚ) (hr : ShapeRegular v h)
    (i j : Fin 2) : |sigmaAvg v i j| ≤ h * h := by
  unfold sigmaAvg cellAverage
  let t : Fin n → ℚ := fun σ =>
    triAvg (barycenter v) (v σ) (v (finRotate n σ)) (fun x => xiAvg v x i * xiAvg v x j)
  have ht : ∀ σ : Fin n, |t σ| ≤ h * h := by
    intro σ
    unfold t
    exact triAvg_xi_mul_le v σ h hr i j
  have harea_nonneg : 0 ≤ area v := by
    rw [← sum_ringArea_eq_area v]
    exact Finset.sum_nonneg (fun σ _ => hr.ring_pos σ)
  have harea_pos : 0 < area v := lt_of_le_of_ne harea_nonneg (Ne.symm hr.area_ne)
  calc
    |(∑ σ : Fin n, ringArea v σ * t σ) / area v|
        = |∑ σ : Fin n, ringArea v σ * t σ| / |area v| := by rw [abs_div]
    _ = |∑ σ : Fin n, ringArea v σ * t σ| / area v := by
        rw [abs_of_nonneg harea_nonneg]
    _ ≤ (∑ σ : Fin n, |ringArea v σ * t σ|) / area v := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt harea_pos)
        exact Finset.abs_sum_le_sum_abs (fun σ => ringArea v σ * t σ) Finset.univ
    _ ≤ (∑ σ : Fin n, ringArea v σ * (h * h)) / area v := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt harea_pos)
        refine Finset.sum_le_sum ?_
        intro σ _
        have h1 : |ringArea v σ * t σ| = ringArea v σ * |t σ| := by
          rw [abs_mul, abs_of_nonneg (hr.ring_pos σ)]
        rw [h1]
        exact mul_le_mul_of_nonneg_left (ht σ) (hr.ring_pos σ)
    _ = h * h := by
        rw [sum_ringArea_const v (h * h)]
        field_simp [hr.area_ne]

end HOFVM

#print axioms HOFVM.abs_avg3_le
#print axioms HOFVM.xiAvg_mid_le
#print axioms HOFVM.xiAvg_cellMid_le
#print axioms HOFVM.triAvg_xi_mul_le
#print axioms HOFVM.sigmaAvg_le
