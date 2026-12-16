/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Assumption 3：一致稳定多项式恢复的谱界（恢复采样左逆的谱强化）

`AverageLeftInverse.lean` 把「满列秩 ⇔ 正规矩阵可逆」在 **ℚ** 上建立为纯代数事实
（`normal_det_unit_iff_fullColumnRank`、`lsLeftInverse_mul`），但**不给出**正规矩阵
可逆性的**均匀程度**：网格细化下条件数是否保持有界？这正是论文新分析 Assumption 3
（§3, `as:recovery`）要固化的一步。

## 数学内容（ℝ 层，谱界是分析对象）

在缩放单项式基 `ψ_α^K(x) = ((x-x_K)/h_K)^α`（`|α| ≤ k`）下，最小二乘采样矩阵

    M_{K,L,α} = 1/|L| ∫_L ψ_α^K dx

`W_K` 为对角正权重矩阵。Assumption 3 是**一致谱界**

    c₀ I ≤ M_Kᵀ W_K M_K ≤ C₀ I ,   c₀, C₀ > 0 与 h, K 无关。

本文件把它形式化为 `RecoverySpectralBound`（在 ℝ 上、以二次型口径书写，
避免引入 Loewner 偏序 / 特征值机械）：

    ∀ d,  c₀ · ‖d‖² ≤ (N d) ⬝ᵥ d ≤ C₀ · ‖d‖² ,   N = Aᵀ W A ,  ‖d‖² = d ⬝ᵥ d。

## 主结论（全部 0 sorry）

* **(a) 谱下界 ⇒ 正定 ⇒ 可逆**：`normalMatrix_posDef` / `normalMatrix_posDef_strict`
  / `normalMatrix_isUnit` —— 下界 `c₀‖d‖² ≤ (N d)⬝ᵥd` 迫使 `N d = 0 ⟹ d = 0`，
  故 `N.mulVec` 单射，由 `Matrix.mulVec_injective_iff_isUnit` 得 `IsUnit N`。
  这是 `AverageLeftInverse.normal_det_unit_iff_fullColumnRank` 的谱强化
  （那里满列秩是假设，这里由谱下界**推出**）。
* **(b) 恢复稳定性（经 1/c₀）**：`recovery_stability_sq`（`c₀²‖d‖² ≤ ‖N d‖²`，
  由柯西–施瓦茨 + 下界）与 `lsRecoverW_stability`（最小二乘解 `d = (AᵀWA)⁻¹AᵀWb`
  的系数受缩放数据 `AᵀWb` 以 `1/c₀` 控制）。这是「正规矩阵最小特征值控制恢复系数」的
  代数陈述，也是 `lsLeftInverse_mul`（`AverageLeftInverse.lean`）的加权推广
  `lsLeftInverseW_mul`。
* **(c) 条件矩余项桥**：`moment_remainder_le` / `coeffMoment_remainder_le` ——
  在**显式 binder**（Bramble–Hilbert 数据界 + 矩泛函 Lipschitz 界 + 缩放）下给出
  `|d_{K,α} − ∂^α u(x_K)| ≤ s·E/c₀`；代入 `s = α! h_K^{-|α|}`、`E = C h_K^{k+1}|u|`
  即得论文的 `C h_K^{k+1-|α|}|u|`。Bramble–Hilbert 与多项式的 `α!h^{-|α|}` 缩放
  **不进本文件**（作为定理参数），交付的是桥，不是 Bramble–Hilbert 证明。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/RecoverySpectral.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

open Matrix
open scoped BigOperators

variable {M N : ℕ}

/-! ## 1. 正规矩阵与谱界结构 -/

/-- 正规矩阵 `N = Aᵀ W A`（加权最小二乘采样）。 -/
def normalMatrix (A : Matrix (Fin M) (Fin N) ℝ) (W : Matrix (Fin M) (Fin M) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Aᵀ * W * A

/-- 平方欧氏范数 `‖d‖² = d ⬝ᵥ d = ∑ᵢ dᵢ²`。 -/
def sqNorm {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  dotProduct d d

/-- 加权最小二乘左逆 `(AᵀWA)⁻¹ (AᵀW)`（`AverageLeftInverse.lsLeftInverse` 的加权推广）。 -/
noncomputable def lsLeftInverseW (A : Matrix (Fin M) (Fin N) ℝ)
    (W : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  (normalMatrix A W)⁻¹ * (Aᵀ * W)

/-- 加权最小二乘恢复：从采样数据恢复缩放系数向量。 -/
noncomputable def lsRecoverW (A : Matrix (Fin M) (Fin N) ℝ)
    (W : Matrix (Fin M) (Fin M) ℝ) (data : Fin M → ℝ) : Fin N → ℝ :=
  lsLeftInverseW A W *ᵥ data

/-- **Assumption 3**：一致稳定多项式恢复谱界。

在缩放单项式基下要求一致谱界 `c₀ I ≤ MᵀWM ≤ C₀ I`，即对一切缩放系数向量 `d`：

`c₀ · ‖d‖² ≤ (N d) ⬝ᵥ d ≤ C₀ · ‖d‖²`，其中 `N = Aᵀ W A`，`0 < c₀ ≤ C₀` 与 `h, K` 无关。

（`W_K` 对角、正、一致有界是语境假设，其结论不依赖对角性；此处只固化谱界本身。） -/
structure RecoverySpectralBound {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (W : Matrix (Fin M) (Fin M) ℝ) where
  c0 : ℝ
  C0 : ℝ
  hc0_pos : 0 < c0
  hC0_pos : 0 < C0
  lower : ∀ d : Fin N → ℝ, c0 * sqNorm d ≤ dotProduct ((normalMatrix A W).mulVec d) d
  upper : ∀ d : Fin N → ℝ, dotProduct ((normalMatrix A W).mulVec d) d ≤ C0 * sqNorm d

/-! ## 2. dotProduct 的柯西–施瓦茨 -/

/-- dotProduct 的柯西–施瓦茨不等式（平方形式）：`(v⬝w)² ≤ (v⬝v)(w⬝w)`。 -/
theorem dotProduct_sq_le (v w : Fin N → ℝ) :
    (dotProduct v w) ^ 2 ≤ (dotProduct v v) * (dotProduct w w) := by
  unfold dotProduct
  simpa [pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := v) (g := w))

/-! ## 3. (a) 谱下界 ⇒ 正定 ⇒ 可逆 -/

/-- 平方范数非负：`0 ≤ ‖d‖²`。 -/
theorem sqNorm_nonneg (d : Fin N → ℝ) : 0 ≤ sqNorm d := by
  unfold sqNorm
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (d i))

/-- **(a) 谱下界 ⇒ 正定**：`N d = 0 ⟹ d = 0`。

证明（纯内积论证，非硬分析）：`N d = 0` 使 `(N d)⬝ᵥd = 0`，下界给出
`c₀‖d‖² ≤ 0`；又 `0 < c₀`、`0 ≤ ‖d‖²`，故 `‖d‖² = 0`，由
`dotProduct_self_eq_zero` 得 `d = 0`。 -/
theorem normalMatrix_posDef (h : RecoverySpectralBound A W) (d : Fin N → ℝ) :
    (normalMatrix A W).mulVec d = 0 → d = 0 := by
  intro hN
  have hlower := h.lower d
  have hzero : dotProduct ((normalMatrix A W).mulVec d) d = 0 := by
    rw [hN]
    simp
  have hle : h.c0 * sqNorm d ≤ 0 := by
    simpa [hzero] using hlower
  have hnonneg : 0 ≤ sqNorm d := sqNorm_nonneg d
  have hsq : sqNorm d = 0 := le_antisymm (by
    by_contra hne
    have hpos : 0 < sqNorm d := lt_of_not_ge hne
    have : 0 < h.c0 * sqNorm d := mul_pos h.hc0_pos hpos
    linarith) hnonneg
  unfold sqNorm at hsq
  exact (dotProduct_self_eq_zero.mp hsq)

/-- **(a) 严格正定**：`d ≠ 0` 时 `0 < (N d)⬝ᵥd`。 -/
theorem normalMatrix_posDef_strict (h : RecoverySpectralBound A W) {d : Fin N → ℝ}
    (hd : d ≠ 0) : 0 < dotProduct ((normalMatrix A W).mulVec d) d := by
  have hnonneg : 0 ≤ sqNorm d := sqNorm_nonneg d
  have hpos : 0 < sqNorm d := by
    have hne : dotProduct d d ≠ 0 := by
      exact mt (dotProduct_self_eq_zero.mp) hd
    unfold sqNorm
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hc : 0 < h.c0 * sqNorm d := mul_pos h.hc0_pos hpos
  exact lt_of_lt_of_le hc (h.lower d)

/-- **(a) 谱下界 ⇒ 正规矩阵可逆**（`IsUnit (AᵀWA)`）。

由 `normalMatrix_posDef`，`N.mulVec` 单射；`Matrix.mulVec_injective_iff_isUnit`
把方阵单射转为环中的可逆元。 -/
theorem normalMatrix_isUnit (h : RecoverySpectralBound A W) :
    IsUnit (normalMatrix A W) := by
  apply Matrix.mulVec_injective_iff_isUnit.1
  intro x y hxy
  have hz : (normalMatrix A W).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.1 (normalMatrix_posDef h (x - y) hz)

/-! ## 4. (b) 恢复稳定性（经 1/c₀） -/

/-- **(b) 最小特征值控制算子作用**：`c₀² ‖d‖² ≤ ‖N d‖²`。

由下界 `c₀‖d‖² ≤ (N d)⬝ᵥd`（两侧非负，平方）+ 柯西–施瓦茨
`(d⬝Nd)² ≤ ‖d‖²·‖Nd‖²` 得 `(c₀‖d‖²)² ≤ ‖d‖²·‖Nd‖²`，约去 `‖d‖²`（>0 分支）即得。 -/
theorem recovery_stability_sq (h : RecoverySpectralBound A W) (d : Fin N → ℝ) :
    h.c0 ^ 2 * sqNorm d ≤ sqNorm ((normalMatrix A W).mulVec d) := by
  set Nd : Fin N → ℝ := (normalMatrix A W).mulVec d
  have ha_nonneg : 0 ≤ sqNorm d := sqNorm_nonneg d
  have hb_nonneg : 0 ≤ dotProduct Nd d :=
    le_trans (mul_nonneg (le_of_lt h.hc0_pos) ha_nonneg) (h.lower d)
  have hsq_lower : (h.c0 * sqNorm d) ^ 2 ≤ (dotProduct Nd d) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (le_of_lt h.hc0_pos) ha_nonneg) hb_nonneg).2 (h.lower d)
  have hcs := dotProduct_sq_le d Nd
  have hsym : dotProduct Nd d = dotProduct d Nd := by
    simp [dotProduct, mul_comm]
  have hchain : (h.c0 * sqNorm d) ^ 2 ≤ sqNorm d * sqNorm Nd := by
    calc (h.c0 * sqNorm d) ^ 2
        ≤ (dotProduct Nd d) ^ 2 := hsq_lower
      _ = (dotProduct d Nd) ^ 2 := by rw [hsym]
      _ ≤ (dotProduct d d) * (dotProduct Nd Nd) := hcs
      _ = sqNorm d * sqNorm Nd := rfl
  by_cases hzero : sqNorm d = 0
  · rw [hzero]
    simpa using (sqNorm_nonneg Nd)
  · have hpos : 0 < sqNorm d := lt_of_le_of_ne ha_nonneg (Ne.symm hzero)
    have hc : sqNorm d * (h.c0 ^ 2 * sqNorm d) ≤ sqNorm d * sqNorm Nd := by
      have hring : (h.c0 * sqNorm d) ^ 2 = sqNorm d * (h.c0 ^ 2 * sqNorm d) := by ring
      rw [← hring]
      exact hchain
    exact le_of_mul_le_mul_left hc hpos

/-- **正规方程**：最小二乘解 `lsRecoverW A W b` 满足 `N (lsRecoverW …) = Aᵀ W b`。 -/
theorem normalMatrix_mul_lsRecoverW (hU : IsUnit (normalMatrix A W)) (data : Fin M → ℝ) :
    (normalMatrix A W).mulVec (lsRecoverW A W data) = (Aᵀ * W).mulVec data := by
  have hdet : IsUnit (normalMatrix A W).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  unfold lsRecoverW lsLeftInverseW
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (normalMatrix A W) hdet,
    Matrix.one_mul]

/-- **加权最小二乘左逆**：`(AᵀWA)⁻¹(AᵀW) · A = 1`（`AverageLeftInverse.lsLeftInverse_mul` 的加权推广）。 -/
theorem lsLeftInverseW_mul (hU : IsUnit (normalMatrix A W)) :
    lsLeftInverseW A W * A = 1 := by
  have hdet : IsUnit (normalMatrix A W).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  unfold lsLeftInverseW
  rw [Matrix.mul_assoc]
  change (normalMatrix A W)⁻¹ * (normalMatrix A W) = 1
  exact Matrix.nonsing_inv_mul (normalMatrix A W) hdet

/-- **恢复复现**：从多项式精确采样数据 `A·coef` 恢复出原系数 `coef`（reproduction）。 -/
theorem lsRecoverW_reproduces (hU : IsUnit (normalMatrix A W)) (coef : Fin N → ℝ) :
    lsRecoverW A W (A.mulVec coef) = coef := by
  unfold lsRecoverW
  rw [Matrix.mulVec_mulVec, lsLeftInverseW_mul hU, Matrix.one_mulVec]

/-- **(b) 最小二乘恢复稳定性**：`c₀² ‖lsRecoverW b‖² ≤ ‖AᵀW b‖²`，
即恢复系数被缩放数据以 `1/c₀` 控制（正规矩阵最小特征值控制恢复系数）。 -/
theorem lsRecoverW_stability (h : RecoverySpectralBound A W) (data : Fin M → ℝ) :
    h.c0 ^ 2 * sqNorm (lsRecoverW A W data) ≤ sqNorm ((Aᵀ * W).mulVec data) := by
  have hU : IsUnit (normalMatrix A W) := normalMatrix_isUnit h
  have hN := normalMatrix_mul_lsRecoverW hU data
  have hstab := recovery_stability_sq h (lsRecoverW A W data)
  rwa [hN] at hstab

/-! ## 5. (c) 条件矩余项桥 -/

/-- **(c) 矩余项桥（平方形式）**：谱界 + 显式 binder 给出恢复系数的矩误差界。

Binder（诚实、不进本文件证明）：
* `hμ`：矩泛函 `μ`（物理导数 `d ↦ ∂^α q_K(x_K)`）在缩放系数范数下的平方 Lipschitz 界
  `|μ v|² ≤ s²·‖v‖²`——缩放单项式基下 `s = α! h_K^{-|α|}`；
* `hdata`：残余缩放数据 `AᵀW(b − A·d_ref)`（即 `u − πu` 的单元平均与缩放基的加权矩）
  被 `E` 平方控制——Bramble–Hilbert 后果 `‖·‖ ≤ C h_K^{k+1}|u|_{H^{k+1}(ω_K)}`。

结论：`|μ(lsRecoverW b) − μ d_ref|² ≤ s²·(E²/c₀²)`。 -/
theorem moment_remainder_sq_le (h : RecoverySpectralBound A W)
    (μ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (s E : ℝ) (hs : 0 ≤ s)
    (hμ : ∀ v : Fin N → ℝ, |μ v| ^ 2 ≤ s ^ 2 * sqNorm v)
    (b : Fin M → ℝ) (d_ref : Fin N → ℝ)
    (hdata : sqNorm ((Aᵀ * W).mulVec (b - A.mulVec d_ref)) ≤ E ^ 2) :
    |μ (lsRecoverW A W b) - μ d_ref| ^ 2 ≤ s ^ 2 * (E ^ 2 / h.c0 ^ 2) := by
  have hU : IsUnit (normalMatrix A W) := normalMatrix_isUnit h
  have hrepro : lsRecoverW A W (A.mulVec d_ref) = d_ref := lsRecoverW_reproduces hU d_ref
  have hdiff : lsRecoverW A W b - d_ref = lsRecoverW A W (b - A.mulVec d_ref) := by
    calc lsRecoverW A W b - d_ref
        = lsRecoverW A W b - lsRecoverW A W (A.mulVec d_ref) := by rw [hrepro]
      _ = lsLeftInverseW A W *ᵥ b - lsLeftInverseW A W *ᵥ (A.mulVec d_ref) := rfl
      _ = lsLeftInverseW A W *ᵥ (b - A.mulVec d_ref) := by rw [← Matrix.mulVec_sub]
      _ = lsRecoverW A W (b - A.mulVec d_ref) := rfl
  have htarget : μ (lsRecoverW A W b) - μ d_ref = μ (lsRecoverW A W (b - A.mulVec d_ref)) := by
    calc μ (lsRecoverW A W b) - μ d_ref
        = μ (lsRecoverW A W b - d_ref) := (map_sub μ (lsRecoverW A W b) d_ref).symm
      _ = μ (lsRecoverW A W (b - A.mulVec d_ref)) := by rw [hdiff]
  have hμb := hμ (lsRecoverW A W (b - A.mulVec d_ref))
  have hstab : sqNorm (lsRecoverW A W (b - A.mulVec d_ref)) ≤ E ^ 2 / h.c0 ^ 2 := by
    have h0 := lsRecoverW_stability h (b - A.mulVec d_ref)
    have hc0sq : 0 < h.c0 ^ 2 := sq_pos_of_ne_zero (ne_of_gt h.hc0_pos)
    exact (le_div_iff₀ hc0sq).2 (by
      rw [mul_comm]
      exact le_trans h0 hdata)
  have hmult : s ^ 2 * sqNorm (lsRecoverW A W (b - A.mulVec d_ref))
      ≤ s ^ 2 * (E ^ 2 / h.c0 ^ 2) :=
    mul_le_mul_of_nonneg_left hstab (sq_nonneg s)
  calc |μ (lsRecoverW A W b) - μ d_ref| ^ 2
      = |μ (lsRecoverW A W (b - A.mulVec d_ref))| ^ 2 := by rw [htarget]
    _ ≤ s ^ 2 * sqNorm (lsRecoverW A W (b - A.mulVec d_ref)) := hμb
    _ ≤ s ^ 2 * (E ^ 2 / h.c0 ^ 2) := hmult

/-- **(c) 矩余项桥（绝对值形式）**：`|μ(lsRecoverW b) − μ d_ref| ≤ s·E/c₀`。

代入 `s = α! h_K^{-|α|}`、`E = C h_K^{k+1}|u|`、`μ d_ref = ∂^α u(x_K)` 即得论文的
`|d_{K,α} − ∂^α u(x_K)| ≤ C h_K^{k+1-|α|}|u|`。 -/
theorem moment_remainder_le (h : RecoverySpectralBound A W)
    (μ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (s E : ℝ) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (hμ : ∀ v : Fin N → ℝ, |μ v| ^ 2 ≤ s ^ 2 * sqNorm v)
    (b : Fin M → ℝ) (d_ref : Fin N → ℝ)
    (hdata : sqNorm ((Aᵀ * W).mulVec (b - A.mulVec d_ref)) ≤ E ^ 2) :
    |μ (lsRecoverW A W b) - μ d_ref| ≤ s * (E / h.c0) := by
  have hsq := moment_remainder_sq_le h μ s E hs hμ b d_ref hdata
  have halg : s ^ 2 * (E ^ 2 / h.c0 ^ 2) = (s * (E / h.c0)) ^ 2 := by
    field_simp [ne_of_gt h.hc0_pos]
  have hsq2 : (μ (lsRecoverW A W b) - μ d_ref) ^ 2 ≤ (s * (E / h.c0)) ^ 2 := by
    rw [halg, sq_abs (μ (lsRecoverW A W b) - μ d_ref)] at hsq
    exact hsq
  have hnonneg : 0 ≤ s * (E / h.c0) :=
    mul_nonneg hs (div_nonneg hE (le_of_lt h.hc0_pos))
  exact abs_le_of_sq_le_sq hsq2 hnonneg

/-! ## 6. 具体矩泛函例化（坐标矩 `μ(d) = s·d i`） -/

/-- 坐标矩泛函：`μ_i(d) = s · d i`（缩放单项式基下 `s = α! h_K^{-|α|}`，`d i` 即 `d_{K,α}`）。 -/
def coeffMoment (s : ℝ) (i : Fin N) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun v => s * v i
  map_add' := by intro v w; simp [mul_add]
  map_smul' := by intro r v; simp [mul_left_comm]

/-- 坐标 ≤ 平方范数：`(d i)² ≤ ‖d‖²`（单项是平方和的一项）。 -/
theorem sqNorm_coord_le (v : Fin N → ℝ) (i : Fin N) :
    (v i) ^ 2 ≤ sqNorm v := by
  unfold sqNorm
  rw [pow_two]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

/-- 坐标矩泛函的平方 Lipschitz 界：`|s·(v i)|² ≤ s²·‖v‖²`。 -/
theorem coeffMoment_sq_le (s : ℝ) (i : Fin N) (v : Fin N → ℝ) :
    |(coeffMoment s i) v| ^ 2 ≤ s ^ 2 * sqNorm v := by
  have hcoord := sqNorm_coord_le v i
  have h1 : |(coeffMoment s i) v| ^ 2 = s ^ 2 * (v i) ^ 2 := by
    simp [coeffMoment, sq_abs, mul_pow]
  rw [h1]
  exact mul_le_mul_of_nonneg_left hcoord (sq_nonneg s)

/-- **(c) 具体坐标矩余项**：谱界下，第 `i` 个缩放矩 `s·(lsRecoverW b) i` 与参考
`s·(d_ref) i` 之差受 `s·E/c₀` 控制（`s = α! h_K^{-|α|}` 时即物理矩余项界）。 -/
theorem coeffMoment_remainder_le (h : RecoverySpectralBound A W)
    (i : Fin N) (s E : ℝ) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (b : Fin M → ℝ) (d_ref : Fin N → ℝ)
    (hdata : sqNorm ((Aᵀ * W).mulVec (b - A.mulVec d_ref)) ≤ E ^ 2) :
    |s * (lsRecoverW A W b) i - s * d_ref i| ≤ s * (E / h.c0) := by
  have hμ := coeffMoment_sq_le s i
  have h := moment_remainder_le h (coeffMoment s i) s E hs hE hμ b d_ref hdata
  simpa [coeffMoment] using h

end HOFVM

#print axioms HOFVM.dotProduct_sq_le
#print axioms HOFVM.normalMatrix_posDef
#print axioms HOFVM.normalMatrix_posDef_strict
#print axioms HOFVM.normalMatrix_isUnit
#print axioms HOFVM.recovery_stability_sq
#print axioms HOFVM.lsLeftInverseW_mul
#print axioms HOFVM.lsRecoverW_reproduces
#print axioms HOFVM.lsRecoverW_stability
#print axioms HOFVM.moment_remainder_sq_le
#print axioms HOFVM.moment_remainder_le
#print axioms HOFVM.coeffMoment_remainder_le
