/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.ConsistencyBound

/-!
# 残余缺陷的代数传播（L1.5 收口第二步）

把 `fluxDefectGrad` / `fluxDefectJump` 的界从「整体残余缺陷」拆到**分量误差**：
残余数据 `δu, δm, δH` 与真实梯度余项 `δg` 满足逐分量上界时，面型缺陷受控。

由此，ℝ 分析层的待估目标被精确收口为一件事：**Taylor 余项的分量界**
（$|δu|\lesssim h^{3},|δm|\lesssim h^{2},|δH|\lesssim h,|δg|\lesssim h^{2}$），
其余全是 ℚ 代数。常数取宽松的显式值，只影响常数不影响阶。
-/

namespace HOFVM

open CMath

/-- Hessian 分量绝对值和范数。 -/
def absNormHess (H : HessMom) : ℚ := |H.hxx| + |H.hxy| + |H.hyy|

/-- 二阶中心矩分量绝对值和。 -/
def absNormSigma {n : ℕ} (v : Fin n → Pt) : ℚ :=
  |sigmaAvg v 0 0| + |sigmaAvg v 0 1| + |sigmaAvg v 1 1|

/-! ## 分量控制引理 -/

/-- 范数控制：`absNorm (Λ p) ≤ 2 · (Σ|Λij|) · absNorm p`。 -/
theorem absNorm_matvec_le (Λ : Matrix (Fin 2) (Fin 2) ℚ) (p : Pt) :
    absNorm (CMath.CellMatrix.matvec Λ p) ≤
      2 * (|Λ 0 0| + |Λ 0 1| + |Λ 1 0| + |Λ 1 1|) * (|p 0| + |p 1|) := by
  unfold CMath.CellMatrix.matvec absNorm
  simp only [Fin.sum_univ_two]
  have h0 : |Λ 0 0 * p 0 + Λ 0 1 * p 1| ≤ |Λ 0 0| * |p 0| + |Λ 0 1| * |p 1| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  have h1 : |Λ 1 0 * p 0 + Λ 1 1 * p 1| ≤ |Λ 1 0| * |p 0| + |Λ 1 1| * |p 1| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  have b0 : |Λ 0 0| * |p 0| ≤ |Λ 0 0| * (|p 0| + |p 1|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
  have b1 : |Λ 0 1| * |p 1| ≤ |Λ 0 1| * (|p 0| + |p 1|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
  have b2 : |Λ 1 0| * |p 0| ≤ |Λ 1 0| * (|p 0| + |p 1|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
  have b3 : |Λ 1 1| * |p 1| ≤ |Λ 1 1| * (|p 0| + |p 1|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
  refine (add_le_add h0 h1).trans ?_
  nlinarith [b0, b1, b2, b3,
    abs_nonneg (p 0), abs_nonneg (p 1),
    abs_nonneg (Λ 0 0), abs_nonneg (Λ 0 1), abs_nonneg (Λ 1 0), abs_nonneg (Λ 1 1)]

/-- 梯度重构的分量界：`absNorm(∇p) ≤ |m| + |H|·|ξ|`。 -/
theorem absNorm_gradAvg_le (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    absNorm (gradAvg d v x) ≤
      (|d.m 0| + |d.m 1|)
        + (|d.H.hxx| + |d.H.hxy| + |d.H.hyy|) * (|xiAvg v x 0| + |xiAvg v x 1|) := by
  have habs : absNorm (gradAvg d v x)
      = |d.m 0 + d.H.hxx * xiAvg v x 0 + d.H.hxy * xiAvg v x 1|
        + |d.m 1 + d.H.hxy * xiAvg v x 0 + d.H.hyy * xiAvg v x 1| := by
    unfold gradAvg absNorm
    rfl
  rw [habs]
  have h0 : |d.m 0 + d.H.hxx * xiAvg v x 0 + d.H.hxy * xiAvg v x 1|
      ≤ |d.m 0| + |d.H.hxx| * |xiAvg v x 0| + |d.H.hxy| * |xiAvg v x 1| := by
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul]
  have h1 : |d.m 1 + d.H.hxy * xiAvg v x 0 + d.H.hyy * xiAvg v x 1|
      ≤ |d.m 1| + |d.H.hxy| * |xiAvg v x 0| + |d.H.hyy| * |xiAvg v x 1| := by
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul]
  have p1 : 0 ≤ |d.H.hxx| * |xiAvg v x 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have p2 : 0 ≤ |d.H.hyy| * |xiAvg v x 0| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have key : (|d.H.hxx| + |d.H.hxy| + |d.H.hyy|) * (|xiAvg v x 0| + |xiAvg v x 1|)
      = |d.H.hxx| * |xiAvg v x 0| + |d.H.hxx| * |xiAvg v x 1|
        + |d.H.hxy| * |xiAvg v x 0| + |d.H.hxy| * |xiAvg v x 1|
        + |d.H.hyy| * |xiAvg v x 0| + |d.H.hyy| * |xiAvg v x 1| := by ring
  rw [key]
  nlinarith [h0, h1, p1, p2,
    abs_nonneg (d.m 0), abs_nonneg (d.m 1),
    abs_nonneg (d.H.hxx), abs_nonneg (d.H.hxy), abs_nonneg (d.H.hyy),
    abs_nonneg (xiAvg v x 0), abs_nonneg (xiAvg v x 1)]

/-- 五项拆绝对值（避免大表达式嵌套）。 -/
theorem abs_sub_add3_le (a b c d e : ℚ) :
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

/-- 二阶矩项：`|(H:Σ)/2| ≤ 2·(|H|分量和)·(|Σ|分量和)`。 -/
theorem abs_second_moment_le (hxx hxy hyy s00 s01 s11 : ℚ) :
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

/-- 线性项：`|m·ξ|分量和 ≤ (|m|分量和)·(|ξ|分量和)`。 -/
theorem abs_linear_term_le (m0 m1 x0 x1 : ℚ) :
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

/-- 二次项：`|(H:ξξ)/2| ≤ 2·(|H|分量和)·(|ξ|分量和)²`。 -/
theorem abs_quad_term_le (hxx hxy hyy x0 x1 : ℚ) :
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

/-- 重构值的分量界（宽松常数）：
    `|p_K(x)| ≤ |u| + 2|m||ξ| + 2|H|(|Σ| + |ξ|²)`。 -/
theorem abs_reconstructAvg_le (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    |reconstructAvg d v x| ≤
      |d.u| + 2 * (|d.m 0| + |d.m 1|) * (|xiAvg v x 0| + |xiAvg v x 1|)
        + 2 * (|d.H.hxx| + |d.H.hxy| + |d.H.hyy|)
            * (|sigmaAvg v 0 0| + |sigmaAvg v 0 1| + |sigmaAvg v 1 1|
              + (|xiAvg v x 0| + |xiAvg v x 1|) * (|xiAvg v x 0| + |xiAvg v x 1|)) := by
  unfold reconstructAvg
  have hsplit := abs_sub_add3_le d.u
    ((d.H.hxx * sigmaAvg v 0 0 + 2 * d.H.hxy * sigmaAvg v 0 1
      + d.H.hyy * sigmaAvg v 1 1) / 2)
    (d.m 0 * xiAvg v x 0)
    (d.m 1 * xiAvg v x 1)
    ((d.H.hxx * xiAvg v x 0 * xiAvg v x 0 + 2 * d.H.hxy * xiAvg v x 0 * xiAvg v x 1
      + d.H.hyy * xiAvg v x 1 * xiAvg v x 1) / 2)
  have hX := abs_second_moment_le (d.H.hxx) (d.H.hxy) (d.H.hyy)
    (sigmaAvg v 0 0) (sigmaAvg v 0 1) (sigmaAvg v 1 1)
  have hL := abs_linear_term_le (d.m 0) (d.m 1) (xiAvg v x 0) (xiAvg v x 1)
  have hY := abs_quad_term_le (d.H.hxx) (d.H.hxy) (d.H.hyy) (xiAvg v x 0) (xiAvg v x 1)
  have nn : 0 ≤ (|d.m 0| + |d.m 1|) * (|xiAvg v x 0| + |xiAvg v x 1|) :=
    mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  nlinarith [hsplit, hX, hL, hY, nn, abs_nonneg d.u,
    abs_nonneg (d.m 0), abs_nonneg (d.m 1),
    abs_nonneg (d.H.hxx), abs_nonneg (d.H.hxy), abs_nonneg (d.H.hyy),
    abs_nonneg (sigmaAvg v 0 0), abs_nonneg (sigmaAvg v 0 1), abs_nonneg (sigmaAvg v 1 1),
    abs_nonneg (xiAvg v x 0), abs_nonneg (xiAvg v x 1)]

end HOFVM

#print axioms HOFVM.absNorm_matvec_le
#print axioms HOFVM.absNorm_gradAvg_le
#print axioms HOFVM.abs_reconstructAvg_le
#print axioms HOFVM.abs_second_moment_le
#print axioms HOFVM.abs_quad_term_le
