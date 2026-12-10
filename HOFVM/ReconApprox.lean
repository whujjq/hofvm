/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.CellMomHigh

/-!
# Proposition 6：重构的 Sobolev 逼近性质（Assumption 4 / eq:approx-local, eq:approx-global）

本文件把论文 §3 的 Proposition 6 表述成**代数桥**：给定矩余项界
`|d_{K,α} − ∂^α u(x_K)| ≤ C h_K^{k+1−|α|} |u|_{H^{k+1}(ω_K)}`（输入 binder），
配合（ii）重构的多项式再现（`reconstructAvg_exact_quadratic` /
`reconstructAvg3/4` 的平均保持与再现）与（iii）平均保持恒等式
（`cellAverage_reconstructAvg*`），得出 Sobolev 逼近
`‖u − I_h u‖_{L²(K)} + h_K ‖∇(u − I_h u)‖_{L²(K)} ≤ C h_K^{k+1} |u|_{H^{k+1}(ω_K)}`
及全局后果 `‖u − I_h u‖_{L²(Ω)} ≤ C h^{k+1} |u|_{H^{k+1}(Ω)}`、
`‖u − I_h u‖_{1,h} ≤ C h^k |u|_{H^{k+1}(Ω)}`。

口径声明（诚实边界）：本文件是**代数/离散**桥——误差逐点拆成
`Taylor 余项 + 残余重构`（Taylor 余项界作为显式 binder，对应论文的
Bramble–Hilbert/Taylor 输入），并把 L²/H¹ 范数取为**有限样本点上的离散 L² 与
离散破碎 H¹**（平方形）。完整连续 Sobolev 范数（`∫_K` 与 `|·|_{H^{k+1}}` 的
正则性/可积性）需另立分析层；本文件只证「矩余项 → 逼近」的代数骨架，
0 sorry、仅标准三公理。
-/

namespace HOFVM

open scoped BigOperators

/-! ## 1. Prop 6 所断言的结论（抽象谓词） -/

/-- **局部 Sobolev 逼近**（eq:approx-local）：`valerr = ‖u − I_h u‖_{L²(K)}`
（或其离散代理）、`graderr = ‖∇(u − I_h u)‖_{L²(K)}`、`hK` 胞直径、
`S = |u|_{H^{k+1}(ω_K)}`。 -/
def ReconApproxLocal (C hK : ℝ) (k : ℕ) (S valerr graderr : ℝ) : Prop :=
  valerr + hK * graderr ≤ C * hK ^ (k + 1) * S

/-- **全局 Sobolev 逼近**（eq:approx-global）。 -/
def ReconApproxGlobal (C h : ℝ) (k : ℕ) (S valerr graderr : ℝ) : Prop :=
  valerr ≤ C * h ^ (k + 1) * S ∧ graderr ≤ C * h ^ k * S

/-! ## 2. 离散 L² / 破碎 H¹ 范数（有限样本，平方形） -/

/-- 有限样本点上的离散 L² 平方：`∑ |f|²`。 -/
noncomputable def discL2Sq {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  ∑ i, f i * f i

/-- 有限样本点上的离散破碎 H¹ 半范平方：`∑ (|g₀|² + |g₁|²)`（梯度两分量）。 -/
noncomputable def discH1Sq {ι : Type*} [Fintype ι] (g0 g1 : ι → ℝ) : ℝ :=
  ∑ i, (g0 i * g0 i + g1 i * g1 i)

/-- 逐点界 ⇒ 离散 L² 界。 -/
theorem discL2Sq_le_of_pointwise {ι : Type*} [Fintype ι] (f : ι → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ i, |f i| ≤ B) :
    discL2Sq f ≤ (Fintype.card ι : ℝ) * B * B := by
  unfold discL2Sq
  have hsq : ∀ i, f i * f i ≤ B * B := by
    intro i
    have hf : f i * f i = |f i| * |f i| := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (f i))]
    rw [hf]
    exact mul_le_mul (h i) (h i) (abs_nonneg _) hB
  calc
    (∑ i, f i * f i) ≤ ∑ i, (B * B) := Finset.sum_le_sum (fun i _ => hsq i)
    _ = (Fintype.card ι : ℝ) * B * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring

/-- 逐点界 ⇒ 离散破碎 H¹ 界。 -/
theorem discH1Sq_le_of_pointwise {ι : Type*} [Fintype ι] (g0 g1 : ι → ℝ) (B : ℝ)
    (h : ∀ i, |g0 i| + |g1 i| ≤ B) :
    discH1Sq g0 g1 ≤ (Fintype.card ι : ℝ) * B * B := by
  unfold discH1Sq
  have hsq : ∀ i, g0 i * g0 i + g1 i * g1 i ≤ B * B := by
    intro i
    have hb : 0 ≤ B := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) (h i)
    have hdecomp : g0 i * g0 i + g1 i * g1 i ≤ (|g0 i| + |g1 i|) * (|g0 i| + |g1 i|) := by
      have hg0 : g0 i * g0 i = |g0 i| * |g0 i| := by
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (g0 i))]
      have hg1 : g1 i * g1 i = |g1 i| * |g1 i| := by
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (g1 i))]
      rw [hg0, hg1]
      nlinarith [abs_nonneg (g0 i), abs_nonneg (g1 i)]
    have hsum : (|g0 i| + |g1 i|) * (|g0 i| + |g1 i|) ≤ B * B := by
      have hc : 0 ≤ |g0 i| + |g1 i| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      exact mul_le_mul (h i) (h i) hc hb
    exact le_trans hdecomp hsum
  calc
    (∑ i, (g0 i * g0 i + g1 i * g1 i)) ≤ ∑ i, (B * B) := Finset.sum_le_sum (fun i _ => hsq i)
    _ = (Fintype.card ι : ℝ) * B * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring

/-! ## 3. 高阶重构梯度的 ℝ 镜像（`gradAvg` 的 P3/P4 同形，梯度无中心矩修正项） -/

/-- P3 残余梯度第 0 分量镜像。 -/
noncomputable def gradR3_0 (m0 hxx hxy t30 t21 t12 ξ0 ξ1 : ℝ) : ℝ :=
  m0 + hxx * ξ0 + hxy * ξ1 + (t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1) / 2

/-- P3 残余梯度第 1 分量镜像。 -/
noncomputable def gradR3_1 (m1 hxy hyy t21 t12 t03 ξ0 ξ1 : ℝ) : ℝ :=
  m1 + hxy * ξ0 + hyy * ξ1 + (t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1) / 2

/-- P4 残余梯度第 0 分量镜像。 -/
noncomputable def gradR4_0 (m0 hxx hxy t30 t21 t12 q40 q31 q22 q13 ξ0 ξ1 : ℝ) : ℝ :=
  m0 + hxx * ξ0 + hxy * ξ1 + (t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1) / 2
    + (q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1 + 3 * q22 * ξ0 * ξ1 ^ 2 + q13 * ξ1 ^ 3) / 6

/-- P4 残余梯度第 1 分量镜像。 -/
noncomputable def gradR4_1 (m1 hxy hyy t21 t12 t03 q31 q22 q13 q04 ξ0 ξ1 : ℝ) : ℝ :=
  m1 + hxy * ξ0 + hyy * ξ1 + (t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1) / 2
    + (q31 * ξ0 ^ 3 + 3 * q22 * ξ0 ^ 2 * ξ1 + 3 * q13 * ξ0 * ξ1 ^ 2 + q04 * ξ1 ^ 3) / 6

/-! ## 4. 高阶梯度分量界（order-counting：三角不等式 + |ξ0|+|ξ1| ≤ h） -/

/-- 单项式阶计数：`|ξ0|^a · |ξ1|^b ≤ h^(a+b)`（`|ξ0|+|ξ1| ≤ h`）。 -/
private lemma abs_monomial_le_hpow (ξ0 ξ1 h : ℝ) (a b : ℕ)
    (hξ : |ξ0| + |ξ1| ≤ h) :
    |ξ0| ^ a * |ξ1| ^ b ≤ h ^ (a + b) := by
  have h1 := abs_pow_mul_le ξ0 ξ1 a b
  have h2 : (|ξ0| + |ξ1|) ^ (a + b) ≤ h ^ (a + b) :=
    pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hξ _
  exact h1.trans h2

/-- 三次梯度多项式（P3 梯度中的二阶项）阶计数界：系数 1,2,1。 -/
private lemma abs_cubic_grad_poly_le (t30 t21 t12 ξ0 ξ1 h : ℝ)
    (hξ : |ξ0| + |ξ1| ≤ h) :
    |t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1|
      ≤ (|t30| + 2 * |t21| + |t12|) * h ^ 2 := by
  have htri : |t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1|
      ≤ |t30 * ξ0 * ξ0| + |2 * t21 * ξ0 * ξ1| + |t12 * ξ1 * ξ1| := by
    calc
      _ ≤ |t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1| + |t12 * ξ1 * ξ1| := abs_add_le _ _
      _ ≤ (|t30 * ξ0 * ξ0| + |2 * t21 * ξ0 * ξ1|) + |t12 * ξ1 * ξ1| :=
          add_le_add (abs_add_le _ _) le_rfl
  have m00 : |ξ0| * |ξ0| ≤ h ^ 2 := by
    have := abs_monomial_le_hpow ξ0 ξ1 h 2 0 hξ
    simpa [pow_two, pow_zero, mul_one] using this
  have m01 : |ξ0| * |ξ1| ≤ h ^ 2 := by
    have := abs_monomial_le_hpow ξ0 ξ1 h 1 1 hξ
    simpa [pow_two] using this
  have m11 : |ξ1| * |ξ1| ≤ h ^ 2 := by
    have := abs_monomial_le_hpow ξ0 ξ1 h 0 2 hξ
    simpa [pow_two, pow_zero, one_mul] using this
  have k0 : |t30 * ξ0 * ξ0| = |t30| * |ξ0| * |ξ0| := by rw [abs_mul, abs_mul]
  have k1 : |2 * t21 * ξ0 * ξ1| = 2 * |t21| * |ξ0| * |ξ1| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have k2 : |t12 * ξ1 * ξ1| = |t12| * |ξ1| * |ξ1| := by rw [abs_mul, abs_mul]
  have b0 : |t30| * |ξ0| * |ξ0| ≤ |t30| * h ^ 2 := by
    have e : |t30| * |ξ0| * |ξ0| = |t30| * (|ξ0| * |ξ0|) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left m00 (abs_nonneg _)
  have b1 : 2 * |t21| * |ξ0| * |ξ1| ≤ 2 * |t21| * h ^ 2 := by
    have e : 2 * |t21| * |ξ0| * |ξ1| = 2 * |t21| * (|ξ0| * |ξ1|) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left m01 (by positivity : 0 ≤ 2 * |t21|)
  have b2 : |t12| * |ξ1| * |ξ1| ≤ |t12| * h ^ 2 := by
    have e : |t12| * |ξ1| * |ξ1| = |t12| * (|ξ1| * |ξ1|) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left m11 (abs_nonneg _)
  have hsum_le : |t30| * |ξ0| * |ξ0| + 2 * |t21| * |ξ0| * |ξ1| + |t12| * |ξ1| * |ξ1|
      ≤ |t30| * h ^ 2 + 2 * |t21| * h ^ 2 + |t12| * h ^ 2 :=
    add_le_add (add_le_add b0 b1) b2
  have hsum : |t30| * h ^ 2 + 2 * |t21| * h ^ 2 + |t12| * h ^ 2
      = (|t30| + 2 * |t21| + |t12|) * h ^ 2 := by ring
  rw [k0, k1, k2] at htri
  simpa [hsum] using (htri.trans hsum_le)

/-- 四次梯度多项式（P4 梯度中的三阶项）阶计数界：系数 1,3,3,1。 -/
private lemma abs_quartic_grad_poly_le (q40 q31 q22 q13 ξ0 ξ1 h : ℝ)
    (hξ : |ξ0| + |ξ1| ≤ h) :
    |q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1 + 3 * q22 * ξ0 * ξ1 ^ 2 + q13 * ξ1 ^ 3|
      ≤ (|q40| + 3 * |q31| + 3 * |q22| + |q13|) * h ^ 3 := by
  have htri : |q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1 + 3 * q22 * ξ0 * ξ1 ^ 2 + q13 * ξ1 ^ 3|
      ≤ |q40 * ξ0 ^ 3| + |3 * q31 * ξ0 ^ 2 * ξ1| + |3 * q22 * ξ0 * ξ1 ^ 2| + |q13 * ξ1 ^ 3| := by
    calc
      _ ≤ |q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1 + 3 * q22 * ξ0 * ξ1 ^ 2| + |q13 * ξ1 ^ 3| :=
        abs_add_le _ _
      _ ≤ (|q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1| + |3 * q22 * ξ0 * ξ1 ^ 2|) + |q13 * ξ1 ^ 3| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|q40 * ξ0 ^ 3| + |3 * q31 * ξ0 ^ 2 * ξ1|) + |3 * q22 * ξ0 * ξ1 ^ 2|) + |q13 * ξ1 ^ 3| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
  have m30 : |ξ0| ^ 3 ≤ h ^ 3 := by
    have := abs_monomial_le_hpow ξ0 ξ1 h 3 0 hξ
    simpa [pow_zero, mul_one] using this
  have m21 : |ξ0| ^ 2 * |ξ1| ≤ h ^ 3 := by
    have := abs_monomial_le_hpow ξ0 ξ1 h 2 1 hξ
    simpa [pow_one] using this
  have m12 : |ξ0| * |ξ1| ^ 2 ≤ h ^ 3 := by
    have := abs_monomial_le_hpow ξ0 ξ1 h 1 2 hξ
    simpa [pow_one] using this
  have m03 : |ξ1| ^ 3 ≤ h ^ 3 := by
    have := abs_monomial_le_hpow ξ0 ξ1 h 0 3 hξ
    simpa [pow_zero, one_mul] using this
  have k0 : |q40 * ξ0 ^ 3| = |q40| * |ξ0| ^ 3 := by rw [abs_mul, abs_pow]
  have k1 : |3 * q31 * ξ0 ^ 2 * ξ1| = 3 * |q31| * (|ξ0| ^ 2 * |ξ1|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have k2 : |3 * q22 * ξ0 * ξ1 ^ 2| = 3 * |q22| * (|ξ0| * |ξ1| ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have k3 : |q13 * ξ1 ^ 3| = |q13| * |ξ1| ^ 3 := by rw [abs_mul, abs_pow]
  have b0 : |q40| * |ξ0| ^ 3 ≤ |q40| * h ^ 3 := mul_le_mul_of_nonneg_left m30 (abs_nonneg _)
  have b1 : 3 * |q31| * (|ξ0| ^ 2 * |ξ1|) ≤ 3 * |q31| * h ^ 3 :=
    mul_le_mul_of_nonneg_left m21 (by positivity : 0 ≤ 3 * |q31|)
  have b2 : 3 * |q22| * (|ξ0| * |ξ1| ^ 2) ≤ 3 * |q22| * h ^ 3 :=
    mul_le_mul_of_nonneg_left m12 (by positivity : 0 ≤ 3 * |q22|)
  have b3 : |q13| * |ξ1| ^ 3 ≤ |q13| * h ^ 3 := mul_le_mul_of_nonneg_left m03 (abs_nonneg _)
  have hsum_le : |q40| * |ξ0| ^ 3 + 3 * |q31| * (|ξ0| ^ 2 * |ξ1|)
      + 3 * |q22| * (|ξ0| * |ξ1| ^ 2) + |q13| * |ξ1| ^ 3
      ≤ |q40| * h ^ 3 + 3 * |q31| * h ^ 3 + 3 * |q22| * h ^ 3 + |q13| * h ^ 3 :=
    add_le_add (add_le_add (add_le_add b0 b1) b2) b3
  have hsum : |q40| * h ^ 3 + 3 * |q31| * h ^ 3 + 3 * |q22| * h ^ 3 + |q13| * h ^ 3
      = (|q40| + 3 * |q31| + 3 * |q22| + |q13|) * h ^ 3 := by ring
  rw [k0, k1, k2, k3] at htri
  simpa [hsum] using (htri.trans hsum_le)

/-! ## 5. 值桥（矩余项 → 残余重构值） -/

/-- **P2 值桥**：`|δu|≤Cu·h³·S`、`|δm|≤Cm·h²·S`、`|δH|≤CH·h·S` + 几何缩放
⇒ `|reconR δ| ≤ (Cu + 4Cm + 6CH)·h³·S`。 -/
theorem recon2_value_bound_of_moments
    (δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11 Cu Cm CH h S : ℝ)
    (hu : |δu| ≤ Cu * h ^ 3 * S)
    (hm0 : |δm0| ≤ Cm * h ^ 2 * S) (hm1 : |δm1| ≤ Cm * h ^ 2 * S)
    (hxx : |δhxx| ≤ CH * h * S) (hxy : |δhxy| ≤ CH * h * S) (hyy : |δhyy| ≤ CH * h * S)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2) :
    |reconR δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11|
      ≤ (Cu + 4 * Cm + 6 * CH) * h ^ 3 * S := by
  have hrb := reconR_bound_of_component_bounds δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11
    (Cu * h ^ 3 * S) (Cm * h ^ 2 * S) (CH * h * S)
    hu hm0 hm1 hxx hxy hyy
    (by positivity) (by positivity) (by positivity)
  have t1 : Cu * h ^ 3 * S ≤ Cu * h ^ 3 * S := le_rfl
  have t2 : 2 * (2 * (Cm * h ^ 2 * S)) * (|ξ0| + |ξ1|) ≤ 4 * Cm * h ^ 3 * S := by
    have e1 : 2 * (2 * (Cm * h ^ 2 * S)) * (|ξ0| + |ξ1|)
        = 4 * Cm * (h ^ 2 * S * (|ξ0| + |ξ1|)) := by ring
    have e2 : 4 * Cm * h ^ 3 * S = 4 * Cm * (h ^ 2 * S * h) := by ring
    have hle : h ^ 2 * S * (|ξ0| + |ξ1|) ≤ h ^ 2 * S * h :=
      mul_le_mul_of_nonneg_left hξ (mul_nonneg (pow_nonneg hh 2) hS)
    have hm : 0 ≤ 4 * Cm := by positivity
    nlinarith [e1, e2, mul_le_mul_of_nonneg_left hle hm]
  have t3 : 2 * (3 * (CH * h * S))
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      ≤ 6 * CH * h ^ 3 * S := by
    have e1 : 2 * (3 * (CH * h * S))
          * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        = 6 * CH * (h * S * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by ring
    have e2 : 6 * CH * h ^ 3 * S = 6 * CH * (h * S * h ^ 2) := by ring
    have hle : h * S * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        ≤ h * S * h ^ 2 := mul_le_mul_of_nonneg_left hs (mul_nonneg hh hS)
    have hm : 0 ≤ 6 * CH := by positivity
    nlinarith [e1, e2, mul_le_mul_of_nonneg_left hle hm]
  have hkey : Cu * h ^ 3 * S + 4 * Cm * h ^ 3 * S + 6 * CH * h ^ 3 * S
      = (Cu + 4 * Cm + 6 * CH) * h ^ 3 * S := by ring
  nlinarith [hrb, t1, t2, t3, hkey]

/-- **P3 值桥**（`segment_recon_remainder3_le_of_geom` 的 S 参数化薄包装）。 -/
theorem recon3_value_bound_of_moments
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 Cu Cm CH CT h S : ℝ)
    (hu : |δu| ≤ Cu * h ^ 4 * S)
    (hm0 : |δm0| ≤ Cm * h ^ 3 * S) (hm1 : |δm1| ≤ Cm * h ^ 3 * S)
    (hxx : |δhxx| ≤ CH * h ^ 2 * S) (hxy : |δhxy| ≤ CH * h ^ 2 * S) (hyy : |δhyy| ≤ CH * h ^ 2 * S)
    (ht30 : |δt30| ≤ CT * h * S) (ht21 : |δt21| ≤ CT * h * S)
    (ht12 : |δt12| ≤ CT * h * S) (ht03 : |δt03| ≤ CT * h * S)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT)
    (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2)
    (hr : |r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3 ≤ h ^ 3) :
    |reconR3 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 ξ0 ξ1 s00 s01 s11
      r30 r21 r12 r03| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 * S := by
  have h := segment_recon_remainder3_le_of_geom δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 (Cu * S) (Cm * S) (CH * S) (CT * S) h
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hu)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hm0)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hm1)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hxx)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hxy)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hyy)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using ht30)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using ht21)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using ht12)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using ht03)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hh hξ hs hr
  simpa [add_mul, mul_add, mul_assoc, mul_left_comm, mul_comm] using h

/-- **P4 值桥**（`segment_recon_remainder4_le_of_geom` 的 S 参数化薄包装）。 -/
theorem recon4_value_bound_of_moments
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13 δq04
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04 Cu Cm CH CT CQ h S : ℝ)
    (hu : |δu| ≤ Cu * h ^ 5 * S)
    (hm0 : |δm0| ≤ Cm * h ^ 4 * S) (hm1 : |δm1| ≤ Cm * h ^ 4 * S)
    (hxx : |δhxx| ≤ CH * h ^ 3 * S) (hxy : |δhxy| ≤ CH * h ^ 3 * S) (hyy : |δhyy| ≤ CH * h ^ 3 * S)
    (ht30 : |δt30| ≤ CT * h ^ 2 * S) (ht21 : |δt21| ≤ CT * h ^ 2 * S)
    (ht12 : |δt12| ≤ CT * h ^ 2 * S) (ht03 : |δt03| ≤ CT * h ^ 2 * S)
    (hq40 : |δq40| ≤ CQ * h * S) (hq31 : |δq31| ≤ CQ * h * S) (hq22 : |δq22| ≤ CQ * h * S)
    (hq13 : |δq13| ≤ CQ * h * S) (hq04 : |δq04| ≤ CQ * h * S)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2)
    (hr : |r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3 ≤ h ^ 3)
    (hw : |w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4 ≤ h ^ 4) :
    |reconR4 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13 δq04
      ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04|
      ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 * S := by
  have h := segment_recon_remainder4_le_of_geom δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    δq40 δq31 δq22 δq13 δq04 ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04
    (Cu * S) (Cm * S) (CH * S) (CT * S) (CQ * S) h
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hu)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hm0)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hm1)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hxx)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hxy)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hyy)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using ht30)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using ht21)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using ht12)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using ht03)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hq40)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hq31)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hq22)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hq13)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hq04)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hh hξ hs hr hw
  simpa [add_mul, mul_add, mul_assoc, mul_left_comm, mul_comm] using h

/-! ## 6. 梯度桥（矩余项 → 残余梯度，H¹ 半范内容） -/

set_option maxHeartbeats 0 in
/-- **P2 梯度桥**：`|δm|≤Cm·h²·S`、`|δH|≤CH·h·S` + `|ξ|≤h`
⇒ `|gradR₀| + |gradR₁| ≤ (2Cm + 3CH)·h²·S`。 -/
theorem grad2_norm_bound_of_moments
    (m0 m1 hxx hxy hyy ξ0 ξ1 Cm CH h S : ℝ)
    (hm0 : |m0| ≤ Cm * h ^ 2 * S) (hm1 : |m1| ≤ Cm * h ^ 2 * S)
    (hhxx : |hxx| ≤ CH * h * S) (hhxy : |hxy| ≤ CH * h * S) (hhyy : |hyy| ≤ CH * h * S)
    (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h) :
    |gradR m0 hxx hxy ξ0 ξ1| + |gradR m1 hxy hyy ξ0 ξ1| ≤ (2 * Cm + 3 * CH) * h ^ 2 * S := by
  have hgn := absNorm_gradR_le m0 m1 hxx hxy hyy ξ0 ξ1
  have gm : |m0| + |m1| ≤ 2 * Cm * h ^ 2 * S := by nlinarith [hm0, hm1]
  have gH : (|hxx| + |hxy| + |hyy|) * (|ξ0| + |ξ1|) ≤ 3 * CH * h * S * h := by
    have hsum : |hxx| + |hxy| + |hyy| ≤ 3 * CH * h * S := by nlinarith [hhxx, hhxy, hhyy]
    have hnn : 0 ≤ |hxx| + |hxy| + |hyy| := by positivity
    have hc : 0 ≤ |ξ0| + |ξ1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hb : 0 ≤ 3 * CH * h * S := by positivity
    exact mul_le_mul hsum hξ hc hb
  have hkey : 2 * Cm * h ^ 2 * S + 3 * CH * h * S * h = (2 * Cm + 3 * CH) * h ^ 2 * S := by ring
  nlinarith [hgn, gm, gH, hkey]

set_option maxHeartbeats 0 in
/-- **P3 梯度桥**：`|δm|≤Cm·h³·S`、`|δH|≤CH·h²·S`、`|δT|≤CT·h·S` + `|ξ|≤h`
⇒ `|gradR3₀| + |gradR3₁| ≤ (2Cm + 3CH + 4CT)·h³·S`。 -/
theorem grad3_norm_bound_of_moments
    (m0 m1 hxx hxy hyy t30 t21 t12 t03 ξ0 ξ1 Cm CH CT h S : ℝ)
    (hm0 : |m0| ≤ Cm * h ^ 3 * S) (hm1 : |m1| ≤ Cm * h ^ 3 * S)
    (hhxx : |hxx| ≤ CH * h ^ 2 * S) (hhxy : |hxy| ≤ CH * h ^ 2 * S) (hhyy : |hyy| ≤ CH * h ^ 2 * S)
    (ht30 : |t30| ≤ CT * h * S) (ht21 : |t21| ≤ CT * h * S)
    (ht12 : |t12| ≤ CT * h * S) (ht03 : |t03| ≤ CT * h * S)
    (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h) :
    |gradR3_0 m0 hxx hxy t30 t21 t12 ξ0 ξ1| + |gradR3_1 m1 hxy hyy t21 t12 t03 ξ0 ξ1|
      ≤ (2 * Cm + 3 * CH + 4 * CT) * h ^ 3 * S := by
  have hlin : |gradR m0 hxx hxy ξ0 ξ1| + |gradR m1 hxy hyy ξ0 ξ1|
      ≤ (|m0| + |m1|) + (|hxx| + |hxy| + |hyy|) * (|ξ0| + |ξ1|) :=
    absNorm_gradR_le m0 m1 hxx hxy hyy ξ0 ξ1
  have hc0 : |gradR3_0 m0 hxx hxy t30 t21 t12 ξ0 ξ1|
      ≤ |gradR m0 hxx hxy ξ0 ξ1|
        + |(t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1) / 2| := by
    unfold gradR3_0 gradR
    exact abs_add_le _ _
  have hc1 : |gradR3_1 m1 hxy hyy t21 t12 t03 ξ0 ξ1|
      ≤ |gradR m1 hxy hyy ξ0 ξ1|
        + |(t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1) / 2| := by
    unfold gradR3_1 gradR
    exact abs_add_le _ _
  have hcub0 : |(t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1) / 2|
      = |t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1| / 2 := by
    rw [abs_div]; norm_num
  have hcub1 : |(t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1) / 2|
      = |t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1| / 2 := by
    rw [abs_div]; norm_num
  have hb0 := abs_cubic_grad_poly_le t30 t21 t12 ξ0 ξ1 h hξ
  have hb1 := abs_cubic_grad_poly_le t21 t12 t03 ξ0 ξ1 h hξ
  have hcubsum : |t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1|
        + |t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1|
      ≤ (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 := by
    have hs : (|t30| + 2 * |t21| + |t12|) * h ^ 2 + (|t21| + 2 * |t12| + |t03|) * h ^ 2
        = (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 := by ring
    simpa [hs] using (add_le_add hb0 hb1)
  have gm : |m0| + |m1| ≤ 2 * Cm * h ^ 3 * S := by nlinarith [hm0, hm1]
  have gH : (|hxx| + |hxy| + |hyy|) * (|ξ0| + |ξ1|) ≤ 3 * CH * h ^ 3 * S := by
    have hsum : |hxx| + |hxy| + |hyy| ≤ 3 * CH * h ^ 2 * S := by nlinarith [hhxx, hhxy, hhyy]
    have hnn : 0 ≤ |hxx| + |hxy| + |hyy| := by positivity
    have hc : 0 ≤ |ξ0| + |ξ1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hb : 0 ≤ 3 * CH * h ^ 2 * S := by positivity
    have hmul := mul_le_mul hsum hξ hc hb
    have e : (3 * CH * h ^ 2 * S) * h = 3 * CH * h ^ 3 * S := by ring
    nlinarith [hmul, e]
  have gT : (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 / 2 ≤ 4 * CT * h ^ 3 * S := by
    have hsum : |t30| + 3 * |t21| + 3 * |t12| + |t03| ≤ 8 * CT * h * S := by
      nlinarith [ht30, ht21, ht12, ht03]
    have hhmul := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ h ^ 2)
    have hdiv : (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 / 2
        ≤ (8 * CT * h * S) * h ^ 2 / 2 := div_le_div_of_nonneg_right hhmul (by norm_num)
    have e2 : (8 * CT * h * S) * h ^ 2 = 8 * CT * h ^ 3 * S := by ring
    have e3 : (8 * CT * h ^ 3 * S) / 2 = 4 * CT * h ^ 3 * S := by ring
    nlinarith [hdiv, e2, e3]
  have hgrad_sum : |gradR3_0 m0 hxx hxy t30 t21 t12 ξ0 ξ1| + |gradR3_1 m1 hxy hyy t21 t12 t03 ξ0 ξ1|
      ≤ (|m0| + |m1|) + (|hxx| + |hxy| + |hyy|) * (|ξ0| + |ξ1|)
        + (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 / 2 := by
    have hl : |gradR3_0 m0 hxx hxy t30 t21 t12 ξ0 ξ1| + |gradR3_1 m1 hxy hyy t21 t12 t03 ξ0 ξ1|
        ≤ (|gradR m0 hxx hxy ξ0 ξ1| + |gradR m1 hxy hyy ξ0 ξ1|)
          + (|t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1|
            + |t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1|) / 2 := by
      nlinarith [hc0, hc1, hcub0, hcub1]
    have hcubhalf : (|t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1|
          + |t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1|) / 2
        ≤ (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 / 2 := by
      nlinarith [hcubsum]
    nlinarith [hl, hcubhalf, hlin]
  have hkey : 2 * Cm * h ^ 3 * S + 3 * CH * h ^ 3 * S + 4 * CT * h ^ 3 * S
      = (2 * Cm + 3 * CH + 4 * CT) * h ^ 3 * S := by ring
  nlinarith [hgrad_sum, gm, gH, gT, hkey]

set_option maxHeartbeats 0 in
/-- **P4 梯度桥**：`|δm|≤Cm·h⁴·S`、`|δH|≤CH·h³·S`、`|δT|≤CT·h²·S`、`|δQ|≤CQ·h·S`
⇒ `|gradR4₀| + |gradR4₁| ≤ (2Cm + 3CH + 4CT + 3CQ)·h⁴·S`。 -/
theorem grad4_norm_bound_of_moments
    (m0 m1 hxx hxy hyy t30 t21 t12 t03 q40 q31 q22 q13 q04 ξ0 ξ1 Cm CH CT CQ h S : ℝ)
    (hm0 : |m0| ≤ Cm * h ^ 4 * S) (hm1 : |m1| ≤ Cm * h ^ 4 * S)
    (hhxx : |hxx| ≤ CH * h ^ 3 * S) (hhxy : |hxy| ≤ CH * h ^ 3 * S) (hhyy : |hyy| ≤ CH * h ^ 3 * S)
    (ht30 : |t30| ≤ CT * h ^ 2 * S) (ht21 : |t21| ≤ CT * h ^ 2 * S)
    (ht12 : |t12| ≤ CT * h ^ 2 * S) (ht03 : |t03| ≤ CT * h ^ 2 * S)
    (hq40 : |q40| ≤ CQ * h * S) (hq31 : |q31| ≤ CQ * h * S) (hq22 : |q22| ≤ CQ * h * S)
    (hq13 : |q13| ≤ CQ * h * S) (hq04 : |q04| ≤ CQ * h * S)
    (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hS : 0 ≤ S) (hh : 0 ≤ h) (hξ : |ξ0| + |ξ1| ≤ h) :
    |gradR4_0 m0 hxx hxy t30 t21 t12 q40 q31 q22 q13 ξ0 ξ1|
      + |gradR4_1 m1 hxy hyy t21 t12 t03 q31 q22 q13 q04 ξ0 ξ1|
      ≤ (2 * Cm + 3 * CH + 4 * CT + 3 * CQ) * h ^ 4 * S := by
  have hlin : |gradR m0 hxx hxy ξ0 ξ1| + |gradR m1 hxy hyy ξ0 ξ1|
      ≤ (|m0| + |m1|) + (|hxx| + |hxy| + |hyy|) * (|ξ0| + |ξ1|) :=
    absNorm_gradR_le m0 m1 hxx hxy hyy ξ0 ξ1
  have hc0 : |gradR4_0 m0 hxx hxy t30 t21 t12 q40 q31 q22 q13 ξ0 ξ1|
      ≤ |gradR m0 hxx hxy ξ0 ξ1|
        + |(t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1) / 2|
        + |(q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1 + 3 * q22 * ξ0 * ξ1 ^ 2 + q13 * ξ1 ^ 3) / 6| := by
    unfold gradR4_0 gradR
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hc1 : |gradR4_1 m1 hxy hyy t21 t12 t03 q31 q22 q13 q04 ξ0 ξ1|
      ≤ |gradR m1 hxy hyy ξ0 ξ1|
        + |(t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1) / 2|
        + |(q31 * ξ0 ^ 3 + 3 * q22 * ξ0 ^ 2 * ξ1 + 3 * q13 * ξ0 * ξ1 ^ 2 + q04 * ξ1 ^ 3) / 6| := by
    unfold gradR4_1 gradR
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hcub0 : |(t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1) / 2|
      = |t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1| / 2 := by rw [abs_div]; norm_num
  have hcub1 : |(t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1) / 2|
      = |t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1| / 2 := by rw [abs_div]; norm_num
  have hquar0 : |(q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1 + 3 * q22 * ξ0 * ξ1 ^ 2 + q13 * ξ1 ^ 3) / 6|
      = |q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1 + 3 * q22 * ξ0 * ξ1 ^ 2 + q13 * ξ1 ^ 3| / 6 := by
    rw [abs_div]; norm_num
  have hquar1 : |(q31 * ξ0 ^ 3 + 3 * q22 * ξ0 ^ 2 * ξ1 + 3 * q13 * ξ0 * ξ1 ^ 2 + q04 * ξ1 ^ 3) / 6|
      = |q31 * ξ0 ^ 3 + 3 * q22 * ξ0 ^ 2 * ξ1 + 3 * q13 * ξ0 * ξ1 ^ 2 + q04 * ξ1 ^ 3| / 6 := by
    rw [abs_div]; norm_num
  have hb0 := abs_cubic_grad_poly_le t30 t21 t12 ξ0 ξ1 h hξ
  have hb1 := abs_cubic_grad_poly_le t21 t12 t03 ξ0 ξ1 h hξ
  have hq0 := abs_quartic_grad_poly_le q40 q31 q22 q13 ξ0 ξ1 h hξ
  have hq1 := abs_quartic_grad_poly_le q31 q22 q13 q04 ξ0 ξ1 h hξ
  have hcubsum : |t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1|
        + |t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1|
      ≤ (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 := by
    have hs : (|t30| + 2 * |t21| + |t12|) * h ^ 2 + (|t21| + 2 * |t12| + |t03|) * h ^ 2
        = (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 := by ring
    simpa [hs] using (add_le_add hb0 hb1)
  have hquarsum : |q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1 + 3 * q22 * ξ0 * ξ1 ^ 2 + q13 * ξ1 ^ 3|
        + |q31 * ξ0 ^ 3 + 3 * q22 * ξ0 ^ 2 * ξ1 + 3 * q13 * ξ0 * ξ1 ^ 2 + q04 * ξ1 ^ 3|
      ≤ (|q40| + 4 * |q31| + 6 * |q22| + 4 * |q13| + |q04|) * h ^ 3 := by
    have hs : (|q40| + 3 * |q31| + 3 * |q22| + |q13|) * h ^ 3
          + (|q31| + 3 * |q22| + 3 * |q13| + |q04|) * h ^ 3
        = (|q40| + 4 * |q31| + 6 * |q22| + 4 * |q13| + |q04|) * h ^ 3 := by ring
    simpa [hs] using (add_le_add hq0 hq1)
  have gm : |m0| + |m1| ≤ 2 * Cm * h ^ 4 * S := by nlinarith [hm0, hm1]
  have gH : (|hxx| + |hxy| + |hyy|) * (|ξ0| + |ξ1|) ≤ 3 * CH * h ^ 4 * S := by
    have hsum : |hxx| + |hxy| + |hyy| ≤ 3 * CH * h ^ 3 * S := by nlinarith [hhxx, hhxy, hhyy]
    have hnn : 0 ≤ |hxx| + |hxy| + |hyy| := by positivity
    have hc : 0 ≤ |ξ0| + |ξ1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hb : 0 ≤ 3 * CH * h ^ 3 * S := by positivity
    have hmul := mul_le_mul hsum hξ hc hb
    have e : (3 * CH * h ^ 3 * S) * h = 3 * CH * h ^ 4 * S := by ring
    nlinarith [hmul, e]
  have gT : (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 / 2 ≤ 4 * CT * h ^ 4 * S := by
    have hsum : |t30| + 3 * |t21| + 3 * |t12| + |t03| ≤ 8 * CT * h ^ 2 * S := by
      nlinarith [ht30, ht21, ht12, ht03]
    have hhmul := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ h ^ 2)
    have hdiv : (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 / 2
        ≤ (8 * CT * h ^ 2 * S) * h ^ 2 / 2 := div_le_div_of_nonneg_right hhmul (by norm_num)
    have e2 : (8 * CT * h ^ 2 * S) * h ^ 2 = 8 * CT * h ^ 4 * S := by ring
    have e3 : (8 * CT * h ^ 4 * S) / 2 = 4 * CT * h ^ 4 * S := by ring
    nlinarith [hdiv, e2, e3]
  have gQ : (|q40| + 4 * |q31| + 6 * |q22| + 4 * |q13| + |q04|) * h ^ 3 / 6 ≤ 3 * CQ * h ^ 4 * S := by
    have hsum : |q40| + 4 * |q31| + 6 * |q22| + 4 * |q13| + |q04| ≤ 16 * CQ * h * S := by
      nlinarith [hq40, hq31, hq22, hq13, hq04]
    have hhmul := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ h ^ 3)
    have hdiv : (|q40| + 4 * |q31| + 6 * |q22| + 4 * |q13| + |q04|) * h ^ 3 / 6
        ≤ (16 * CQ * h * S) * h ^ 3 / 6 := div_le_div_of_nonneg_right hhmul (by norm_num)
    have e2 : (16 * CQ * h * S) * h ^ 3 = 16 * CQ * h ^ 4 * S := by ring
    have e3 : (16 * CQ * h ^ 4 * S) / 6 ≤ 3 * CQ * h ^ 4 * S := by
      have hnn : 0 ≤ CQ * h ^ 4 * S := by positivity
      have h16 : (16 : ℝ) / 6 ≤ 3 := by norm_num
      calc
        (16 * CQ * h ^ 4 * S) / 6 = (16 / 6 : ℝ) * (CQ * h ^ 4 * S) := by ring
        _ ≤ 3 * (CQ * h ^ 4 * S) := mul_le_mul_of_nonneg_right h16 hnn
        _ = 3 * CQ * h ^ 4 * S := by ring
    nlinarith [hdiv, e2, e3]
  have hgrad_sum : |gradR4_0 m0 hxx hxy t30 t21 t12 q40 q31 q22 q13 ξ0 ξ1|
        + |gradR4_1 m1 hxy hyy t21 t12 t03 q31 q22 q13 q04 ξ0 ξ1|
      ≤ (|m0| + |m1|) + (|hxx| + |hxy| + |hyy|) * (|ξ0| + |ξ1|)
        + (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 / 2
        + (|q40| + 4 * |q31| + 6 * |q22| + 4 * |q13| + |q04|) * h ^ 3 / 6 := by
    have hl : |gradR4_0 m0 hxx hxy t30 t21 t12 q40 q31 q22 q13 ξ0 ξ1|
          + |gradR4_1 m1 hxy hyy t21 t12 t03 q31 q22 q13 q04 ξ0 ξ1|
        ≤ (|gradR m0 hxx hxy ξ0 ξ1| + |gradR m1 hxy hyy ξ0 ξ1|)
          + (|t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1|
            + |t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1|) / 2
          + (|q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1 + 3 * q22 * ξ0 * ξ1 ^ 2 + q13 * ξ1 ^ 3|
            + |q31 * ξ0 ^ 3 + 3 * q22 * ξ0 ^ 2 * ξ1 + 3 * q13 * ξ0 * ξ1 ^ 2 + q04 * ξ1 ^ 3|) / 6 := by
      nlinarith [hc0, hc1, hcub0, hcub1, hquar0, hquar1]
    have hcubhalf : (|t30 * ξ0 * ξ0 + 2 * t21 * ξ0 * ξ1 + t12 * ξ1 * ξ1|
          + |t21 * ξ0 * ξ0 + 2 * t12 * ξ0 * ξ1 + t03 * ξ1 * ξ1|) / 2
        ≤ (|t30| + 3 * |t21| + 3 * |t12| + |t03|) * h ^ 2 / 2 := by
      nlinarith [hcubsum]
    have hquarhalf : (|q40 * ξ0 ^ 3 + 3 * q31 * ξ0 ^ 2 * ξ1 + 3 * q22 * ξ0 * ξ1 ^ 2 + q13 * ξ1 ^ 3|
          + |q31 * ξ0 ^ 3 + 3 * q22 * ξ0 ^ 2 * ξ1 + 3 * q13 * ξ0 * ξ1 ^ 2 + q04 * ξ1 ^ 3|) / 6
        ≤ (|q40| + 4 * |q31| + 6 * |q22| + 4 * |q13| + |q04|) * h ^ 3 / 6 := by
      nlinarith [hquarsum]
    nlinarith [hl, hcubhalf, hquarhalf, hlin]
  have hkey : 2 * Cm * h ^ 4 * S + 3 * CH * h ^ 4 * S + 4 * CT * h ^ 4 * S + 3 * CQ * h ^ 4 * S
      = (2 * Cm + 3 * CH + 4 * CT + 3 * CQ) * h ^ 4 * S := by ring
  nlinarith [hgrad_sum, gm, gH, gT, gQ, hkey]

/-! ## 7. 通用局部/全局组合 -/

/-- **通用局部桥**（与阶无关）：值误差 ≤ Cv·h^{k+1}·S、梯度误差 ≤ Cg·h^k·S
⇒ `ReconApproxLocal`（因 `h·(梯度) ≤ Cg·h^{k+1}·S`）。 -/
theorem reconApproxLocal_of_orders
    (Cv Cg h S valerr graderr : ℝ) (k : ℕ)
    (hval : valerr ≤ Cv * h ^ (k + 1) * S)
    (hgrad : graderr ≤ Cg * h ^ k * S)
    (hCg : 0 ≤ Cg) (hh : 0 ≤ h) :
    ReconApproxLocal (Cv + Cg) h k S valerr graderr := by
  unfold ReconApproxLocal
  have hg : h * graderr ≤ h * (Cg * h ^ k * S) := mul_le_mul_of_nonneg_left hgrad hh
  have e : h * (Cg * h ^ k * S) = Cg * h ^ (k + 1) * S := by
    rw [pow_succ]
    ring
  nlinarith [hval, hg, e]

/-- **全局 L² 后果（抽象求和）**：逐胞 `e_K ≤ C h^{k+1} S_K` + 胞间半范平方可加性
`∑ S_K² ≤ S²`（bounded patch overlap 的抽象形）⇒ 离散全局 L² 平方 ≤ `(C h^{k+1} S)²`。 -/
theorem globalL2sq_bound (C h S : ℝ) (k : ℕ) {ι : Type*} [Fintype ι]
    (e Sloc : ι → ℝ)
    (he0 : ∀ K, 0 ≤ e K) (hS0 : ∀ K, 0 ≤ Sloc K)
    (hval : ∀ K, e K ≤ C * h ^ (k + 1) * Sloc K)
    (hSadd : ∑ K, Sloc K * Sloc K ≤ S * S)
    (hC : 0 ≤ C) (hh : 0 ≤ h) :
    discL2Sq e ≤ C * h ^ (k + 1) * C * h ^ (k + 1) * S * S := by
  unfold discL2Sq
  have hmul : ∀ K, e K * e K ≤ (C * h ^ (k + 1) * Sloc K) * (C * h ^ (k + 1) * Sloc K) := by
    intro K
    have hb : 0 ≤ C * h ^ (k + 1) * Sloc K :=
      mul_nonneg (mul_nonneg hC (pow_nonneg hh _)) (hS0 K)
    exact mul_le_mul (hval K) (hval K) (he0 K) hb
  have hsum : (∑ K, e K * e K) ≤ ∑ K, (C * h ^ (k + 1) * Sloc K) * (C * h ^ (k + 1) * Sloc K) :=
    Finset.sum_le_sum (fun K _ => hmul K)
  have hfac : (∑ K, (C * h ^ (k + 1) * Sloc K) * (C * h ^ (k + 1) * Sloc K))
      = (C * h ^ (k + 1)) * (C * h ^ (k + 1)) * (∑ K, Sloc K * Sloc K) := by
    calc
      (∑ K, (C * h ^ (k + 1) * Sloc K) * (C * h ^ (k + 1) * Sloc K))
        = ∑ K, (C * h ^ (k + 1)) * (C * h ^ (k + 1)) * (Sloc K * Sloc K) := by
          apply Finset.sum_congr rfl
          intro K _
          ring
      _ = (C * h ^ (k + 1)) * (C * h ^ (k + 1)) * (∑ K, Sloc K * Sloc K) := by
          rw [Finset.mul_sum]
  have hSle : (C * h ^ (k + 1)) * (C * h ^ (k + 1)) * (∑ K, Sloc K * Sloc K)
      ≤ (C * h ^ (k + 1)) * (C * h ^ (k + 1)) * (S * S) := by
    have hnn : 0 ≤ (C * h ^ (k + 1)) * (C * h ^ (k + 1)) := by positivity
    exact mul_le_mul_of_nonneg_left hSadd hnn
  nlinarith [hsum, hfac, hSle]

/-- **全局破碎 H¹ 后果（抽象求和）**：逐胞 `|g₀|+|g₁| ≤ C h^k S_K` + 可加性
⇒ 离散全局 H¹ 平方 ≤ `(C h^k S)²`。 -/
theorem globalH1sq_bound (C h S : ℝ) (k : ℕ) {ι : Type*} [Fintype ι]
    (g0 g1 Sloc : ι → ℝ)
    (hS0 : ∀ K, 0 ≤ Sloc K)
    (hgrad : ∀ K, |g0 K| + |g1 K| ≤ C * h ^ k * Sloc K)
    (hSadd : ∑ K, Sloc K * Sloc K ≤ S * S)
    (hC : 0 ≤ C) (hh : 0 ≤ h) :
    discH1Sq g0 g1 ≤ C * h ^ k * C * h ^ k * S * S := by
  unfold discH1Sq
  have hsq : ∀ K, g0 K * g0 K + g1 K * g1 K ≤ (C * h ^ k * Sloc K) * (C * h ^ k * Sloc K) := by
    intro K
    have hb : 0 ≤ C * h ^ k * Sloc K := mul_nonneg (mul_nonneg hC (pow_nonneg hh _)) (hS0 K)
    have hK : |g0 K| + |g1 K| ≤ C * h ^ k * Sloc K := hgrad K
    have hsq1 : (|g0 K| + |g1 K|) * (|g0 K| + |g1 K|) ≤ (C * h ^ k * Sloc K) * (C * h ^ k * Sloc K) :=
      mul_le_mul hK hK (add_nonneg (abs_nonneg _) (abs_nonneg _)) hb
    have hdecomp : g0 K * g0 K + g1 K * g1 K ≤ (|g0 K| + |g1 K|) * (|g0 K| + |g1 K|) := by
      have hg0 : g0 K * g0 K = |g0 K| * |g0 K| := by
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (g0 K))]
      have hg1 : g1 K * g1 K = |g1 K| * |g1 K| := by
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (g1 K))]
      rw [hg0, hg1]
      nlinarith [abs_nonneg (g0 K), abs_nonneg (g1 K)]
    exact le_trans hdecomp hsq1
  have hsum : (∑ K, (g0 K * g0 K + g1 K * g1 K))
      ≤ ∑ K, (C * h ^ k * Sloc K) * (C * h ^ k * Sloc K) := Finset.sum_le_sum (fun K _ => hsq K)
  have hfac : (∑ K, (C * h ^ k * Sloc K) * (C * h ^ k * Sloc K))
      = (C * h ^ k) * (C * h ^ k) * (∑ K, Sloc K * Sloc K) := by
    calc
      (∑ K, (C * h ^ k * Sloc K) * (C * h ^ k * Sloc K))
        = ∑ K, (C * h ^ k) * (C * h ^ k) * (Sloc K * Sloc K) := by
          apply Finset.sum_congr rfl
          intro K _
          ring
      _ = (C * h ^ k) * (C * h ^ k) * (∑ K, Sloc K * Sloc K) := by
          rw [Finset.mul_sum]
  have hSle : (C * h ^ k) * (C * h ^ k) * (∑ K, Sloc K * Sloc K)
      ≤ (C * h ^ k) * (C * h ^ k) * (S * S) := by
    have hnn : 0 ≤ (C * h ^ k) * (C * h ^ k) := by positivity
    exact mul_le_mul_of_nonneg_left hSadd hnn
  nlinarith [hsum, hfac, hSle]

/-! ## 8. Prop 6 的组合桥（矩余项 + Taylor 余项 ⇒ 局部 Sobolev 逼近） -/

/-- **P2 局部 Sobolev 逼近桥**（Prop 6 的 k=2 例化，核心桥）：
值误差 = Taylor 值余项 + 残余重构值，梯度误差 = Taylor 梯度余项 + 残余梯度。
给定 (i) 矩余项界（|δu|≤Cu·h³·S、|δm|≤Cm·h²·S、|δH|≤CH·h·S）、
(ii) 多项式再现（`reconstructAvg_exact_quadratic`，Taylor 项与重构线性分离）、
(iii) 平均保持（`cellAverage_reconstructAvg`，δu = 胞平均 − 点值），
再加 Taylor 余项界（显式 binder），即得 eq:approx-local（常数
`(Cval+Cu+4Cm+6CH) + (Cgrad+2Cm+3CH)` = Cval+Cgrad+Cu+6Cm+9CH）。 -/
theorem reconApprox_local2
    (Cval Cgrad Cu Cm CH h S : ℝ) (taylorVal taylorGrad : ℝ)
    (δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11 : ℝ)
    (htval : taylorVal ≤ Cval * h ^ 3 * S)
    (htgrad : taylorGrad ≤ Cgrad * h ^ 2 * S)
    (hu : |δu| ≤ Cu * h ^ 3 * S)
    (hm0 : |δm0| ≤ Cm * h ^ 2 * S) (hm1 : |δm1| ≤ Cm * h ^ 2 * S)
    (hxx : |δhxx| ≤ CH * h * S) (hxy : |δhxy| ≤ CH * h * S) (hyy : |δhyy| ≤ CH * h * S)
    (hCval : 0 ≤ Cval) (hCgrad : 0 ≤ Cgrad)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH)
    (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2) :
    ReconApproxLocal ((Cval + Cu + 4 * Cm + 6 * CH) + (Cgrad + 2 * Cm + 3 * CH)) h 2 S
      (taylorVal + |reconR δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11|)
      (taylorGrad + (|gradR δm0 δhxx δhxy ξ0 ξ1| + |gradR δm1 δhxy δhyy ξ0 ξ1|)) := by
  have hval := recon2_value_bound_of_moments δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11
    Cu Cm CH h S hu hm0 hm1 hxx hxy hyy hCu hCm hCH hS hh hξ hs
  have hval' : taylorVal + |reconR δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11|
      ≤ (Cval + Cu + 4 * Cm + 6 * CH) * h ^ 3 * S := by
    nlinarith [htval, hval]
  have hgrad := grad2_norm_bound_of_moments δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 Cm CH h S
    hm0 hm1 hxx hxy hyy hCm hCH hS hh hξ
  have hgrad' : taylorGrad + (|gradR δm0 δhxx δhxy ξ0 ξ1| + |gradR δm1 δhxy δhyy ξ0 ξ1|)
      ≤ (Cgrad + 2 * Cm + 3 * CH) * h ^ 2 * S := by
    nlinarith [htgrad, hgrad]
  exact reconApproxLocal_of_orders (Cval + Cu + 4 * Cm + 6 * CH) (Cgrad + 2 * Cm + 3 * CH)
    h S (taylorVal + |reconR δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11|)
    (taylorGrad + (|gradR δm0 δhxx δhxy ξ0 ξ1| + |gradR δm1 δhxy δhyy ξ0 ξ1|)) 2
    hval' hgrad' (by positivity) hh

/-- **P3 局部 Sobolev 逼近桥**（k=3 例化，常数 = Cval+Cgrad+Cu+6Cm+9CH+12CT）。 -/
theorem reconApprox_local3
    (Cval Cgrad Cu Cm CH CT h S : ℝ) (taylorVal taylorGrad : ℝ)
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 : ℝ)
    (htval : taylorVal ≤ Cval * h ^ 4 * S)
    (htgrad : taylorGrad ≤ Cgrad * h ^ 3 * S)
    (hu : |δu| ≤ Cu * h ^ 4 * S)
    (hm0 : |δm0| ≤ Cm * h ^ 3 * S) (hm1 : |δm1| ≤ Cm * h ^ 3 * S)
    (hxx : |δhxx| ≤ CH * h ^ 2 * S) (hxy : |δhxy| ≤ CH * h ^ 2 * S) (hyy : |δhyy| ≤ CH * h ^ 2 * S)
    (ht30 : |δt30| ≤ CT * h * S) (ht21 : |δt21| ≤ CT * h * S)
    (ht12 : |δt12| ≤ CT * h * S) (ht03 : |δt03| ≤ CT * h * S)
    (hCval : 0 ≤ Cval) (hCgrad : 0 ≤ Cgrad)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT)
    (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2)
    (hr : |r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3 ≤ h ^ 3) :
    ReconApproxLocal ((Cval + Cu + 4 * Cm + 6 * CH + 8 * CT) + (Cgrad + 2 * Cm + 3 * CH + 4 * CT))
      h 3 S
      (taylorVal + |reconR3 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 ξ0 ξ1 s00 s01 s11
        r30 r21 r12 r03|)
      (taylorGrad + (|gradR3_0 δm0 δhxx δhxy δt30 δt21 δt12 ξ0 ξ1|
        + |gradR3_1 δm1 δhxy δhyy δt21 δt12 δt03 ξ0 ξ1|)) := by
  have hval := recon3_value_bound_of_moments δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 Cu Cm CH CT h S
    hu hm0 hm1 hxx hxy hyy ht30 ht21 ht12 ht03 hCu hCm hCH hCT hS hh hξ hs hr
  have hval' : taylorVal + |reconR3 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 ξ0 ξ1 s00 s01 s11
        r30 r21 r12 r03|
      ≤ (Cval + Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 * S := by
    nlinarith [htval, hval]
  have hgrad := grad3_norm_bound_of_moments δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 ξ0 ξ1
    Cm CH CT h S hm0 hm1 hxx hxy hyy ht30 ht21 ht12 ht03 hCm hCH hCT hS hh hξ
  have hgrad' : taylorGrad + (|gradR3_0 δm0 δhxx δhxy δt30 δt21 δt12 ξ0 ξ1|
        + |gradR3_1 δm1 δhxy δhyy δt21 δt12 δt03 ξ0 ξ1|)
      ≤ (Cgrad + 2 * Cm + 3 * CH + 4 * CT) * h ^ 3 * S := by
    nlinarith [htgrad, hgrad]
  exact reconApproxLocal_of_orders (Cval + Cu + 4 * Cm + 6 * CH + 8 * CT)
    (Cgrad + 2 * Cm + 3 * CH + 4 * CT) h S
    (taylorVal + |reconR3 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 ξ0 ξ1 s00 s01 s11
      r30 r21 r12 r03|)
    (taylorGrad + (|gradR3_0 δm0 δhxx δhxy δt30 δt21 δt12 ξ0 ξ1|
      + |gradR3_1 δm1 δhxy δhyy δt21 δt12 δt03 ξ0 ξ1|)) 3
    hval' hgrad' (by positivity) hh

/-- **P4 局部 Sobolev 逼近桥**（k=4 例化，常数 = Cval+Cgrad+Cu+6Cm+9CH+12CT+19CQ）。 -/
theorem reconApprox_local4
    (Cval Cgrad Cu Cm CH CT CQ h S : ℝ) (taylorVal taylorGrad : ℝ)
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13 δq04
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04 : ℝ)
    (htval : taylorVal ≤ Cval * h ^ 5 * S)
    (htgrad : taylorGrad ≤ Cgrad * h ^ 4 * S)
    (hu : |δu| ≤ Cu * h ^ 5 * S)
    (hm0 : |δm0| ≤ Cm * h ^ 4 * S) (hm1 : |δm1| ≤ Cm * h ^ 4 * S)
    (hxx : |δhxx| ≤ CH * h ^ 3 * S) (hxy : |δhxy| ≤ CH * h ^ 3 * S) (hyy : |δhyy| ≤ CH * h ^ 3 * S)
    (ht30 : |δt30| ≤ CT * h ^ 2 * S) (ht21 : |δt21| ≤ CT * h ^ 2 * S)
    (ht12 : |δt12| ≤ CT * h ^ 2 * S) (ht03 : |δt03| ≤ CT * h ^ 2 * S)
    (hq40 : |δq40| ≤ CQ * h * S) (hq31 : |δq31| ≤ CQ * h * S) (hq22 : |δq22| ≤ CQ * h * S)
    (hq13 : |δq13| ≤ CQ * h * S) (hq04 : |δq04| ≤ CQ * h * S)
    (hCval : 0 ≤ Cval) (hCgrad : 0 ≤ Cgrad)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2)
    (hr : |r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3 ≤ h ^ 3)
    (hw : |w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4 ≤ h ^ 4) :
    ReconApproxLocal ((Cval + Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ)
        + (Cgrad + 2 * Cm + 3 * CH + 4 * CT + 3 * CQ)) h 4 S
      (taylorVal + |reconR4 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13 δq04
        ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04|)
      (taylorGrad + (|gradR4_0 δm0 δhxx δhxy δt30 δt21 δt12 δq40 δq31 δq22 δq13 ξ0 ξ1|
        + |gradR4_1 δm1 δhxy δhyy δt21 δt12 δt03 δq31 δq22 δq13 δq04 ξ0 ξ1|)) := by
  have hval := recon4_value_bound_of_moments δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    δq40 δq31 δq22 δq13 δq04 ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04
    Cu Cm CH CT CQ h S
    hu hm0 hm1 hxx hxy hyy ht30 ht21 ht12 ht03 hq40 hq31 hq22 hq13 hq04
    hCu hCm hCH hCT hCQ hS hh hξ hs hr hw
  have hval' : taylorVal + |reconR4 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22
        δq13 δq04 ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04|
      ≤ (Cval + Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 * S := by
    nlinarith [htval, hval]
  have hgrad := grad4_norm_bound_of_moments δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    δq40 δq31 δq22 δq13 δq04 ξ0 ξ1 Cm CH CT CQ h S
    hm0 hm1 hxx hxy hyy ht30 ht21 ht12 ht03 hq40 hq31 hq22 hq13 hq04
    hCm hCH hCT hCQ hS hh hξ
  have hgrad' : taylorGrad + (|gradR4_0 δm0 δhxx δhxy δt30 δt21 δt12 δq40 δq31 δq22 δq13 ξ0 ξ1|
        + |gradR4_1 δm1 δhxy δhyy δt21 δt12 δt03 δq31 δq22 δq13 δq04 ξ0 ξ1|)
      ≤ (Cgrad + 2 * Cm + 3 * CH + 4 * CT + 3 * CQ) * h ^ 4 * S := by
    nlinarith [htgrad, hgrad]
  exact reconApproxLocal_of_orders (Cval + Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ)
    (Cgrad + 2 * Cm + 3 * CH + 4 * CT + 3 * CQ) h S
    (taylorVal + |reconR4 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13 δq04
      ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04|)
    (taylorGrad + (|gradR4_0 δm0 δhxx δhxy δt30 δt21 δt12 δq40 δq31 δq22 δq13 ξ0 ξ1|
      + |gradR4_1 δm1 δhxy δhyy δt21 δt12 δt03 δq31 δq22 δq13 δq04 ξ0 ξ1|)) 4
    hval' hgrad' (by positivity) hh

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.ReconApproxLocal
#print axioms HOFVM.ReconApproxGlobal
#print axioms HOFVM.discL2Sq_le_of_pointwise
#print axioms HOFVM.discH1Sq_le_of_pointwise
#print axioms HOFVM.recon2_value_bound_of_moments
#print axioms HOFVM.recon3_value_bound_of_moments
#print axioms HOFVM.recon4_value_bound_of_moments
#print axioms HOFVM.grad2_norm_bound_of_moments
#print axioms HOFVM.grad3_norm_bound_of_moments
#print axioms HOFVM.grad4_norm_bound_of_moments
#print axioms HOFVM.reconApproxLocal_of_orders
#print axioms HOFVM.globalL2sq_bound
#print axioms HOFVM.globalH1sq_bound
#print axioms HOFVM.reconApprox_local2
#print axioms HOFVM.reconApprox_local3
#print axioms HOFVM.reconApprox_local4
