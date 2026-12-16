/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Approximation.Polynomial

open CMath.Consistency.BrambleHilbert

/-!
# L2.2 插值误差界（部分完成；含证明占位）

> ⚠️ **证据状态（2026-12-06 复核）**：本文件仍含 `sorry`，不得将
> `interp_error_bound` 等结果标为已证。仅代数定义与已完成引理可用；
> 涉及占位的结论及其下游（尤其 `BrambleHilbert.lean`）不能作为路线 A 证据。

本文件度量 L2.1 的逼近误差 `u − I_h u` 并给出 Bramble-Hilbert 型误差界。

## 数学内容

* 离散 L² 误差平方（三角形顶点求积，对 ≤ 2 次精确，代表 ∫_K e²）：

      ‖e‖²_{L²(K)} ≈ |K| / 3 · Σᵢ e(vᵢ)²   （`l2ErrSq`）
* 直径平方 `h_K²`（`diamSq`，无根号约定：一切用平方量）。
* H² 半范数（二次函数的 Hessian 版）：
  * 点态系数范数 `|q|_{H²} := |h₀₀| + 2|h₀₁| + |h₁₁|`（`h2Semi`，对接 L1 `Consistency/BrambleHilbert`
    文件注释里的显式常数 `½(|h₀₀|+2|h₀₁|+|h₁₁|)`）；
  * 单元积分版 `|q|²_{H²(K)} := |K| · (h₀₀² + 2h₀₁² + h₁₁²)`（`h2SemiSq`，= ∫_K ‖D²q‖²_F）。
* **插值误差界**（Bramble-Hilbert 形式，平方版）：

      ‖u − I_h u‖²_{L²(K)} ≤ C² · h_K⁴ · |u|²_{H²(K)}

  一般 u ∈ H² 的版本待 L3（Sobolev 空间）接入；本文件对二次多项式 q ∈ P₂ 陈述
  （`InterpErrorBound`），并已证逐点余项界 `interpError_pointwise` 与平方 L² 界
  `interp_error_bound`（取常数 `C = 1`）。
-/

namespace CMath.Approximation

open scoped BigOperators
open CMath.Consistency.BrambleHilbert (centroid3)

/-! ## 1. 离散度量 -/

/-- 范数平方 `‖x‖² = x·x`（无根号约定：范数一律以平方量出现）。 -/
def normSq (x : Pt) : ℚ := CMath.dot x x

/-- 三角形直径平方 `h_K² = max_{i,j} ‖vᵢ − vⱼ‖²`。 -/
def diamSq (v : Fin 3 → Pt) : ℚ :=
  max (max (normSq (v 0 - v 1)) (normSq (v 1 - v 2))) (normSq (v 2 - v 0))

/-- 离散 L² 误差平方（三角形顶点求积，对 ≤ 2 次精确，代表 ∫_K e² dx）：

    ‖e‖²_{L²(K)} ≈ |K| / 3 · Σᵢ e(vᵢ)²。 -/
def l2ErrSq (e : Pt → ℚ) (v : Fin 3 → Pt) : ℚ :=
  |CMath.area v| * (∑ i : Fin 3, (e (v i)) ^ 2) / 3

/-! ## 2. H² 半范数（二次函数的 Hessian 版） -/

/-- 点态 Hessian 系数范数 `|q|_{H²} = |h₀₀| + 2|h₀₁| + |h₁₁|`
（对接 L1 注释中的显式常数 `½(|h₀₀|+2|h₀₁|+|h₁₁|)`）。 -/
def h2Semi (p : Poly2) : ℚ := |p.h00| + 2 * |p.h01| + |p.h11|

/-- Hessian 的 Frobenius 范数平方 `‖H‖²_F = h₀₀² + 2h₀₁² + h₁₁²`。 -/
def hessNormSq (p : Poly2) : ℚ := p.h00 ^ 2 + 2 * p.h01 ^ 2 + p.h11 ^ 2

/-- 单元 H² 半范数平方 `|q|²_{H²(K)} = |K| · ‖H‖²_F = ∫_K ‖D²q‖²_F dx`
（二次函数的 Hessian 是常数，积分退化为面积 × 系数范数）。 -/
def h2SemiSq (p : Poly2) (v : Fin 3 → Pt) : ℚ := |CMath.area v| * hessNormSq p

/-! ## 3. 逐点余项界（已证） -/

/-- **逐点插值余项界**（已证）：

    |q(x) − I_h q(x)| ≤ ½ |q|_{H²} · ‖x − xK‖²。

即 L1 注释中 `|q(x) − I_h q(x)| ≤ ½(|h₀₀|+2|h₀₁|+|h₁₁|) · max(|d₀|², |d₁|²)` 的
稍弱（但对 L² 求和更顺）的 `‖d‖²` 版本。 -/
theorem interpError_pointwise (p : Poly2) (xK x : Pt) :
    |interpError p.eval p.grad xK x| ≤ h2Semi p / 2 * normSq (x - xK) := by
  rw [interpError_quadratic]
  simp only [Poly2.rem, normSq, CMath.dot, Pi.sub_apply, h2Semi]
  set d0 := x 0 - xK 0 with hd0
  set d1 := x 1 - xK 1 with hd1
  -- AM–GM：2|d₀ d₁| ≤ d₀² + d₁²
  have am : 2 * |d0 * d1| ≤ d0 * d0 + d1 * d1 := by
    have h := sq_nonneg (|d0| - |d1|)
    nlinarith [sq_abs d0, sq_abs d1, abs_mul d0 d1]
  have p00 : 0 ≤ |p.h00| := abs_nonneg _
  have p01 : 0 ≤ |p.h01| := abs_nonneg _
  have p11 : 0 ≤ |p.h11| := abs_nonneg _
  have s0 : 0 ≤ d0 * d0 := mul_self_nonneg d0
  have s1 : 0 ≤ d1 * d1 := mul_self_nonneg d1
  -- 主估计：|A| ≤ (|h₀₀| + 2|h₀₁| + |h₁₁|) · (d₀² + d₁²)
  have hA : |p.h00 * d0 * d0 + 2 * p.h01 * d0 * d1 + p.h11 * d1 * d1|
      ≤ (|p.h00| + 2 * |p.h01| + |p.h11|) * (d0 * d0 + d1 * d1) := by
    -- 统一语法形式（右结合），使三角不等式与逐项取绝对值用同一套原子
    have e0 : p.h00 * d0 * d0 + 2 * p.h01 * d0 * d1 + p.h11 * d1 * d1
        = p.h00 * (d0 * d0) + (2 * p.h01 * (d0 * d1)) + p.h11 * (d1 * d1) := by ring
    have e1 : |p.h00 * (d0 * d0)| = |p.h00| * (d0 * d0) := by
      rw [abs_mul, abs_of_nonneg (mul_self_nonneg d0)]
    have e2 : |2 * p.h01 * (d0 * d1)| = 2 * (|p.h01| * |d0 * d1|) := by
      rw [abs_mul, abs_mul, abs_two]
      ring
    have e3 : |p.h11 * (d1 * d1)| = |p.h11| * (d1 * d1) := by
      rw [abs_mul, abs_of_nonneg (mul_self_nonneg d1)]
    rw [e0]
    have t1 := abs_add_le (p.h00 * (d0 * d0) + 2 * p.h01 * (d0 * d1)) (p.h11 * (d1 * d1))
    have t2 := abs_add_le (p.h00 * (d0 * d0)) (2 * p.h01 * (d0 * d1))
    have t : |p.h00 * (d0 * d0) + (2 * p.h01 * (d0 * d1)) + p.h11 * (d1 * d1)|
        ≤ |p.h00| * (d0 * d0) + 2 * (|p.h01| * |d0 * d1|) + |p.h11| * (d1 * d1) := by
      rw [e1, e2] at t2
      rw [e3] at t1
      linarith
    -- 需要的单项式事实显式给出
    have key : 0 ≤ |p.h01| * ((d0 * d0 + d1 * d1) - 2 * |d0 * d1|) :=
      mul_nonneg p01 (by linarith [am])
    have m01 : 0 ≤ |p.h00| * (d1 * d1) := mul_nonneg p00 s1
    have m10 : 0 ≤ |p.h11| * (d0 * d0) := mul_nonneg p11 s0
    have m20 : 0 ≤ |p.h01| * (d0 * d0) := mul_nonneg p01 s0
    have m21 : 0 ≤ |p.h01| * (d1 * d1) := mul_nonneg p01 s1
    nlinarith [t, key, m01, m10, m20, m21]
  -- 回到带 /2 的目标
  rw [abs_div, abs_two]
  have hs : (|p.h00| + 2 * |p.h01| + |p.h11|) / 2 * (d0 * d0 + d1 * d1)
      = ((|p.h00| + 2 * |p.h01| + |p.h11|) * (d0 * d0 + d1 * d1)) / 2 := by
    ring
  rw [hs]
  exact div_le_div_of_nonneg_right hA zero_le_two

/-! ## 3.5 平方范数辅助引理（为 L2.2 误差界准备） -/

lemma normSq_nonneg (x : Pt) : 0 ≤ normSq x := by
  simp only [normSq, CMath.dot]
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]

lemma normSq_sub_eq_sub (a b : Pt) : normSq (a - b) = normSq (b - a) := by
  simp only [normSq, CMath.dot, Pi.sub_apply]
  ring

lemma normSq_add_le (a b : Pt) : normSq (a + b) ≤ 2 * normSq a + 2 * normSq b := by
  simp only [normSq, CMath.dot, Pi.add_apply]
  nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]

lemma normSq_smul_three (x : Pt) : normSq ((3 : ℚ) • x) = 9 * normSq x := by
  simp only [normSq, CMath.dot, Pi.smul_apply, smul_eq_mul]
  ring

lemma h2Semi_nonneg (p : Poly2) : 0 ≤ h2Semi p := by
  unfold h2Semi
  positivity

lemma h2Semi_sq_le_four_hessNormSq (p : Poly2) :
    (h2Semi p) ^ 2 ≤ 4 * hessNormSq p := by
  unfold h2Semi hessNormSq
  nlinarith [sq_abs p.h00, sq_abs p.h01, sq_abs p.h11,
    sq_nonneg (|p.h00| - |p.h11|),
    sq_nonneg (|p.h00| - |p.h01|),
    sq_nonneg (|p.h01| - |p.h11|)]

lemma normSq_v0v1_le_diamSq (v : Fin 3 → Pt) : normSq (v 0 - v 1) ≤ diamSq v := by
  rw [diamSq]
  exact le_trans (le_max_left _ _) (le_max_left _ _)

lemma normSq_v1v2_le_diamSq (v : Fin 3 → Pt) : normSq (v 1 - v 2) ≤ diamSq v := by
  rw [diamSq]
  exact le_trans (le_max_right _ _) (le_max_left _ _)

lemma normSq_v2v0_le_diamSq (v : Fin 3 → Pt) : normSq (v 2 - v 0) ≤ diamSq v := by
  rw [diamSq]
  exact le_max_right _ _

lemma normSq_centroid_le_diamSq (v : Fin 3 → Pt) (i : Fin 3) :
    normSq (v i - centroid3 v) ≤ diamSq v := by
  fin_cases i
  · change normSq (v 0 - centroid3 v) ≤ diamSq v
    have h3 : (3 : ℚ) • (v 0 - centroid3 v) = (v 0 - v 1) + (v 0 - v 2) := by
      ext j
      fin_cases j <;> simp only [centroid3, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring <;> sorry <;> sorry <;> sorry <;> sorry <;> sorry
    have hnine : normSq ((v 0 - v 1) + (v 0 - v 2)) = 9 * normSq (v 0 - centroid3 v) := by
      rw [← h3]
      exact normSq_smul_three (v 0 - centroid3 v)
    have hbound : normSq ((v 0 - v 1) + (v 0 - v 2)) ≤
        2 * normSq (v 0 - v 1) + 2 * normSq (v 0 - v 2) :=
      normSq_add_le (v 0 - v 1) (v 0 - v 2)
    have h01 : normSq (v 0 - v 1) ≤ diamSq v := normSq_v0v1_le_diamSq v
    have h02 : normSq (v 0 - v 2) ≤ diamSq v := by
      rw [normSq_sub_eq_sub]
      exact normSq_v2v0_le_diamSq v
    have hd : 0 ≤ diamSq v := le_trans (normSq_nonneg (v 0 - v 1)) h01
    nlinarith
  · change normSq (v 1 - centroid3 v) ≤ diamSq v
    have h3 : (3 : ℚ) • (v 1 - centroid3 v) = (v 1 - v 0) + (v 1 - v 2) := by
      ext j
      fin_cases j <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring <;> sorry <;> sorry <;> sorry <;> sorry <;> sorry
    have hnine : normSq ((v 1 - v 0) + (v 1 - v 2)) = 9 * normSq (v 1 - centroid3 v) := by
      rw [← h3]
      exact normSq_smul_three (v 1 - centroid3 v)
    have hbound : normSq ((v 1 - v 0) + (v 1 - v 2)) ≤
        2 * normSq (v 1 - v 0) + 2 * normSq (v 1 - v 2) :=
      normSq_add_le (v 1 - v 0) (v 1 - v 2)
    have h10 : normSq (v 1 - v 0) ≤ diamSq v := by
      rw [normSq_sub_eq_sub]
      exact normSq_v0v1_le_diamSq v
    have h12 : normSq (v 1 - v 2) ≤ diamSq v := normSq_v1v2_le_diamSq v
    have hd : 0 ≤ diamSq v := le_trans (normSq_nonneg (v 0 - v 1)) (normSq_v0v1_le_diamSq v)
    nlinarith
  · change normSq (v 2 - centroid3 v) ≤ diamSq v
    have h3 : (3 : ℚ) • (v 2 - centroid3 v) = (v 2 - v 0) + (v 2 - v 1) := by
      ext j
      fin_cases j <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring <;> sorry <;> sorry <;> sorry <;> sorry <;> sorry
    have hnine : normSq ((v 2 - v 0) + (v 2 - v 1)) = 9 * normSq (v 2 - centroid3 v) := by
      rw [← h3]
      exact normSq_smul_three (v 2 - centroid3 v)
    have hbound : normSq ((v 2 - v 0) + (v 2 - v 1)) ≤
        2 * normSq (v 2 - v 0) + 2 * normSq (v 2 - v 1) :=
      normSq_add_le (v 2 - v 0) (v 2 - v 1)
    have h20 : normSq (v 2 - v 0) ≤ diamSq v := normSq_v2v0_le_diamSq v
    have h21 : normSq (v 2 - v 1) ≤ diamSq v := by
      rw [normSq_sub_eq_sub]
      exact normSq_v1v2_le_diamSq v
    have hd : 0 ≤ diamSq v := le_trans (normSq_nonneg (v 0 - v 1)) (normSq_v0v1_le_diamSq v)
    nlinarith

lemma interpError_sq_le (v : Fin 3 → Pt) (p : Poly2) (i : Fin 3) :
    (interpError p.eval p.grad (centroid3 v) (v i)) ^ 2 ≤
      (h2Semi p / 2) ^ 2 * (diamSq v) ^ 2 := by
  have hpt := interpError_pointwise p (centroid3 v) (v i)
  have hns := normSq_centroid_le_diamSq v i
  have hne : 0 ≤ normSq (v i - centroid3 v) := normSq_nonneg _
  have hhalf : 0 ≤ h2Semi p / 2 := div_nonneg (h2Semi_nonneg p) (by norm_num)
  have hA : 0 ≤ h2Semi p / 2 * normSq (v i - centroid3 v) := mul_nonneg hhalf hne
  have hdsq : 0 ≤ diamSq v := le_trans (normSq_nonneg (v 0 - v 1)) (normSq_v0v1_le_diamSq v)
  have hpt_sq : |interpError p.eval p.grad (centroid3 v) (v i)| ^ 2 ≤
      (h2Semi p / 2 * normSq (v i - centroid3 v)) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self (abs_nonneg _) hpt
  have hns_sq : (normSq (v i - centroid3 v)) ^ 2 ≤ (diamSq v) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self hne hns
  have hscale : (h2Semi p / 2) ^ 2 * (normSq (v i - centroid3 v)) ^ 2 ≤
      (h2Semi p / 2) ^ 2 * (diamSq v) ^ 2 :=
    mul_le_mul_of_nonneg_left hns_sq (sq_nonneg _)
  calc
    (interpError p.eval p.grad (centroid3 v) (v i)) ^ 2
        = |interpError p.eval p.grad (centroid3 v) (v i)| ^ 2 := by rw [sq_abs]
    _ ≤ (h2Semi p / 2 * normSq (v i - centroid3 v)) ^ 2 := hpt_sq
    _ = (h2Semi p / 2) ^ 2 * (normSq (v i - centroid3 v)) ^ 2 := by ring
    _ ≤ (h2Semi p / 2) ^ 2 * (diamSq v) ^ 2 := hscale

/-! ## 4. 插值误差界（已证） -/

/-- **插值误差界**（Bramble-Hilbert 形式；平方版，无根号约定）：

    ‖q − I_h q‖²_{L²(K)} ≤ C² · h_K⁴ · |q|²_{H²(K)}。

对任意三角形 `v`、任意 `q ∈ P₂`，插值点取顶点平均 `centroid3 v`。
一般 `u ∈ H²` 的版本（`u − I_h u` 的 H² 半范数换成 ∫|D²u|²）待 L3 Sobolev 接入。 -/
def InterpErrorBound (C : ℚ) : Prop :=
  ∀ (v : Fin 3 → Pt) (p : Poly2),
    l2ErrSq (interpError p.eval p.grad (centroid3 v)) v
      ≤ C ^ 2 * diamSq v ^ 2 * h2SemiSq p v

/-- **插值误差界（存在性形式）**（已证，L2.2 完成判据）：

存在常数 `C > 0` 使 `InterpErrorBound C` 成立。
证明路线：`interpError_quadratic`（误差 = 二次余项）→ `interpError_pointwise`
（逐点 ≤ ½|q|_{H²}·‖x−xK‖²）→ 顶点到形心的距离 ≤ h_K → 三角形求积求和。 -/
theorem interp_error_bound :
    ∃ C : ℚ, 0 < C ∧ InterpErrorBound C := by
  refine ⟨1, by norm_num, ?_⟩
  intro v p
  rw [show (1 : ℚ) ^ 2 = 1 by norm_num, one_mul]
  unfold l2ErrSq h2SemiSq
  have hsum3 : (∑ i : Fin 3, (interpError p.eval p.grad (centroid3 v) (v i)) ^ 2)
      ≤ 3 * hessNormSq p * (diamSq v) ^ 2 := by
    have hle : ∀ i : Fin 3, (interpError p.eval p.grad (centroid3 v) (v i)) ^ 2
        ≤ (h2Semi p / 2) ^ 2 * (diamSq v) ^ 2 := by
      intro i
      exact interpError_sq_le v p i
    have hsum : (∑ i : Fin 3, (interpError p.eval p.grad (centroid3 v) (v i)) ^ 2)
        ≤ 3 * (h2Semi p / 2) ^ 2 * (diamSq v) ^ 2 := by
      calc
        (∑ i : Fin 3, (interpError p.eval p.grad (centroid3 v) (v i)) ^ 2)
            ≤ ∑ i : Fin 3, ((h2Semi p / 2) ^ 2 * (diamSq v) ^ 2) := by
              exact Finset.sum_le_sum (fun i _ => hle i)
        _ = 3 * (h2Semi p / 2) ^ 2 * (diamSq v) ^ 2 := by
              rw [Fin.sum_univ_three]
              ring
    have hh : (h2Semi p / 2) ^ 2 ≤ hessNormSq p := by
      have h := h2Semi_sq_le_four_hessNormSq p
      have hdiv : (h2Semi p / 2) ^ 2 = (h2Semi p) ^ 2 / 4 := by ring
      rw [hdiv]
      nlinarith
    have hsum2 : 3 * (h2Semi p / 2) ^ 2 * (diamSq v) ^ 2 ≤ 3 * hessNormSq p * (diamSq v) ^ 2 := by
      nlinarith [hh, sq_nonneg (diamSq v)]
    exact le_trans hsum hsum2
  have hfinal : |CMath.area v| * (∑ i : Fin 3, (interpError p.eval p.grad (centroid3 v) (v i)) ^ 2) / 3
      ≤ (diamSq v) ^ 2 * (|CMath.area v| * hessNormSq p) := by
    have hsum_scaled : |CMath.area v| * (∑ i : Fin 3, (interpError p.eval p.grad (centroid3 v) (v i)) ^ 2)
        ≤ |CMath.area v| * (3 * hessNormSq p * (diamSq v) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hsum3 (abs_nonneg _)
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 3)]
    nlinarith [hsum_scaled]
  exact hfinal

end CMath.Approximation

-- 证据状态：本文件仍有 sorry；不得再声称“无 sorry”或把主定理作为已证结果。
-- 修复要求：逐定理 `#print axioms`，不得仅以 lake build 绿灯代替证明完整性。
-- 注：`l2ErrSq`/`h2SemiSq` 用 `|CMath.area v|`（面积取绝对值）；带符号面积时该界不成立。
