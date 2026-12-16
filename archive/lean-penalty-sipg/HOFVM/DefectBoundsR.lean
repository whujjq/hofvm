/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.FluxDefectBound
import HOFVM.GeomBounds
import HOFVM.RemainderBridge


namespace HOFVM

open Set CMath

/-! ## 0. 桥：ℚ → ℝ 的逐分量 cast（部分待补桥已在探针内补上） -/

/-- ℚ 绝对值不等式经 `Rat.cast` 保序。 -/
theorem abs_castRat_le {q H : ℚ} (hq : |q| ≤ H) : |(q : ℝ)| ≤ (H : ℝ) := by
  exact_mod_cast hq

/-- `Pt`（= Fin 2 → ℚ）逐分量 cast 到 `Fin 2 → ℝ`。 -/
def castPtR (p : Pt) : Fin 2 → ℝ := fun i => (p i : ℝ)

/-- 面中点局部坐标的 ℝ 分量界：`|ξ_i(x_σ)| ≤ h`（`xiAvg_cellMid_le` 的 cast 版）。 -/
theorem castPtR_xiAvg_cellMid_le {n : ℕ} (v : Fin n → Pt) (σ : Fin n) (h : ℚ)
    (hr : ShapeRegular v h) (i : Fin 2) :
    |castPtR (xiAvg v (cellMid v σ)) i| ≤ (h : ℝ) := by
  have hi := xiAvg_cellMid_le v σ h hr i
  show |((xiAvg v (cellMid v σ) i : ℚ) : ℝ)| ≤ (h : ℝ)
  exact abs_castRat_le hi

/-- 二阶中心矩的 ℝ 分量界：`|Σ_ij| ≤ h²`（`sigmaAvg_le` 的 cast 版）。 -/
theorem castPtR_sigmaAvg_le {n : ℕ} (v : Fin n → Pt) (h : ℚ) (hr : ShapeRegular v h)
    (i j : Fin 2) : |((sigmaAvg v i j : ℚ) : ℝ)| ≤ ((h * h : ℚ) : ℝ) :=
  abs_castRat_le (sigmaAvg_le v h hr i j)

/-! ## 一、梯度缺陷面界 -/

/-- **梯度缺陷面界**：`gradient_defect_le`（抽象 E，‖ξ‖²）具体化到面中点
`ξ = castPtR (xiAvg v (cellMid v σ))`，`xiAvg_cellMid_le` 给出 `‖ξ‖ ≤ h`
（sup 范数下逐分量 ≤ h ⇒ 范数 ≤ h），故 `‖∇p(x_σ) − ∇u(x_σ)‖ ≤ M·h²`。 -/
theorem gradient_defect_faceMid_le
    (f : (Fin 2 → ℝ) → ℝ) (c : Fin 2 → ℝ) (M : ℝ) {n : ℕ} (v : Fin n → Pt)
    (σ : Fin n) (h : ℚ) (hr : ShapeRegular v h) (hf : ContDiff ℝ 3 f)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 f (c + t • castPtR (xiAvg v (cellMid v σ)))‖ ≤ M) :
    ‖(fderiv ℝ f c + (fderiv ℝ (fderiv ℝ f) c) (castPtR (xiAvg v (cellMid v σ))))
        - fderiv ℝ f (c + castPtR (xiAvg v (cellMid v σ)))‖ ≤
      M * (h : ℝ) ^ 2 := by
  set ξ : Fin 2 → ℝ := castPtR (xiAvg v (cellMid v σ)) with hξ
  have hcomp : ∀ i : Fin 2, ‖ξ i‖ ≤ (h : ℝ) := by
    intro i
    have hi : |ξ i| ≤ (h : ℝ) := by
      rw [hξ]
      exact castPtR_xiAvg_cellMid_le v σ h hr i
    simpa [Real.norm_eq_abs] using hi
  have hh : (0 : ℝ) ≤ (h : ℝ) :=
    le_trans (abs_nonneg _) (castPtR_xiAvg_cellMid_le v σ h hr 0)
  have hxi : ‖ξ‖ ≤ (h : ℝ) := (pi_norm_le_iff_of_nonneg hh).2 hcomp
  have hxi2 : ‖ξ‖ ^ 2 ≤ (h : ℝ) ^ 2 := by
    have := mul_le_mul hxi hxi (norm_nonneg ξ) hh
    simpa [pow_two] using this
  have hM0 : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM 0 (mem_Icc.2 ⟨le_rfl, by norm_num⟩))
  have hgrad := gradient_defect_le f c ξ M hf hM
  have hlast : M * ‖ξ‖ ^ 2 ≤ M * (h : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hxi2 hM0
  exact le_trans hgrad hlast

/-! ## 二、跳跃缺陷面界 -/

/-- **单侧残余重构的三阶界**（Au/Am/AH 分离版）：
分量界 `|δu| ≤ Cu·h³`、`|δm_i| ≤ Cm·h²`、`|δH_ij| ≤ CH·h`，几何因子
`|ξ_i| ≤ h`、`|Σ_ij| ≤ h²` 时，`reconR_bound_of_component_bounds` 给出

  |reconR| ≤ Cu·h³ + 4·Cm·h²·(|ξ0|+|ξ1|) + 6·CH·h·(|Σ|+|ξ|²)
           ≤ (Cu + 8·Cm + 42·CH)·h³

即任务口径 `C·(h³ + h²·h + h·h²) = C·h³`，三个 O(h³) 通道的常数显式为 1/8/42。 -/
theorem reconR_cubic_le
    (δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11 Cu Cm CH h : ℝ)
    (hu : |δu| ≤ Cu * h ^ 3) (hm0 : |δm0| ≤ Cm * h ^ 2) (hm1 : |δm1| ≤ Cm * h ^ 2)
    (hxx : |δhxx| ≤ CH * h) (hxy : |δhxy| ≤ CH * h) (hyy : |δhyy| ≤ CH * h)
    (hξ0 : |ξ0| ≤ h) (hξ1 : |ξ1| ≤ h)
    (hs00 : |s00| ≤ h ^ 2) (hs01 : |s01| ≤ h ^ 2) (hs11 : |s11| ≤ h ^ 2)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hh : 0 ≤ h) :
    |reconR δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11| ≤
      (Cu + 8 * Cm + 42 * CH) * h ^ 3 := by
  have hAu : 0 ≤ Cu * h ^ 3 := mul_nonneg hCu (pow_nonneg hh 3)
  have hAm : 0 ≤ Cm * h ^ 2 := mul_nonneg hCm (pow_nonneg hh 2)
  have hAH : 0 ≤ CH * h := mul_nonneg hCH hh
  have hb := reconR_bound_of_component_bounds δu δm0 δm1 δhxx δhxy δhyy
    ξ0 ξ1 s00 s01 s11 (Cu * h ^ 3) (Cm * h ^ 2) (CH * h)
    hu hm0 hm1 hxx hxy hyy hAu hAm hAH
  have hX : |ξ0| + |ξ1| ≤ 2 * h := by linarith [hξ0, hξ1]
  have hS : |s00| + |s01| + |s11| ≤ 3 * h ^ 2 := by linarith [hs00, hs01, hs11]
  have hX2 : (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ 4 * h ^ 2 := by
    have t := mul_le_mul hX hX (add_nonneg (abs_nonneg ξ0) (abs_nonneg ξ1))
      (by nlinarith [hh])
    nlinarith [t]
  have hSY : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ 7 * h ^ 2 := by
    linarith [hS, hX2]
  have step2 : 2 * (2 * (Cm * h ^ 2)) * (|ξ0| + |ξ1|) ≤ 8 * Cm * h ^ 3 := by
    have e : 2 * (2 * (Cm * h ^ 2)) * (2 * h) = 8 * Cm * h ^ 3 := by ring
    have hle : 2 * (2 * (Cm * h ^ 2)) * (|ξ0| + |ξ1|)
        ≤ 2 * (2 * (Cm * h ^ 2)) * (2 * h) :=
      mul_le_mul_of_nonneg_left hX (by linarith [hAm])
    rw [e] at hle
    exact hle
  have step3 : 2 * (3 * (CH * h)) *
        (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) ≤
      42 * CH * h ^ 3 := by
    have e : 2 * (3 * (CH * h)) * (7 * h ^ 2) = 42 * CH * h ^ 3 := by ring
    have hle : 2 * (3 * (CH * h)) *
          (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) ≤
        2 * (3 * (CH * h)) * (7 * h ^ 2) :=
      mul_le_mul_of_nonneg_left hSY (by linarith [hAH])
    rw [e] at hle
    exact hle
  have hfinal : Cu * h ^ 3 + 2 * (2 * (Cm * h ^ 2)) * (|ξ0| + |ξ1|)
        + 2 * (3 * (CH * h))
          * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) ≤
      Cu * h ^ 3 + 8 * Cm * h ^ 3 + 42 * CH * h ^ 3 :=
    add_le_add (add_le_add le_rfl step2) step3
  have heq : Cu * h ^ 3 + 8 * Cm * h ^ 3 + 42 * CH * h ^ 3
      = (Cu + 8 * Cm + 42 * CH) * h ^ 3 := by ring
  exact le_trans hb (hfinal.trans_eq heq)

/-- **跳跃缺陷面界**：两侧残余重构（K、L 共面）各受 `(Cu+8Cm+42CH)·h³` 控制
⇒ 重构值跳跃 `≤ 2·(Cu+8Cm+42CH)·h³`；乘罚参数 `η ≤ η0/h`（显式 binder）
⇒ 跳跃缺陷 `|η·(u_K − u_L)| ≤ 2·(Cu+8Cm+42CH)·η0·h²`。 -/
theorem jump_defect_face_le
    (δuK δmK0 δmK1 δhxxK δhxyK δhyyK ξ0K ξ1K s00K s01K s11K : ℝ)
    (δuL δmL0 δmL1 δhxxL δhxyL δhyyL ξ0L ξ1L s00L s01L s11L : ℝ)
    (Cu Cm CH η η0 h : ℝ)
    (huK : |δuK| ≤ Cu * h ^ 3) (hmK0 : |δmK0| ≤ Cm * h ^ 2)
    (hmK1 : |δmK1| ≤ Cm * h ^ 2)
    (hxxK : |δhxxK| ≤ CH * h) (hxyK : |δhxyK| ≤ CH * h) (hyyK : |δhyyK| ≤ CH * h)
    (huL : |δuL| ≤ Cu * h ^ 3) (hmL0 : |δmL0| ≤ Cm * h ^ 2)
    (hmL1 : |δmL1| ≤ Cm * h ^ 2)
    (hxxL : |δhxxL| ≤ CH * h) (hxyL : |δhxyL| ≤ CH * h) (hyyL : |δhyyL| ≤ CH * h)
    (hξK0 : |ξ0K| ≤ h) (hξK1 : |ξ1K| ≤ h)
    (hsK00 : |s00K| ≤ h ^ 2) (hsK01 : |s01K| ≤ h ^ 2) (hsK11 : |s11K| ≤ h ^ 2)
    (hξL0 : |ξ0L| ≤ h) (hξL1 : |ξ1L| ≤ h)
    (hsL00 : |s00L| ≤ h ^ 2) (hsL01 : |s01L| ≤ h ^ 2) (hsL11 : |s11L| ≤ h ^ 2)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hh : 0 < h)
    (hη : η ≤ η0 / h) (hηnn : 0 ≤ η) :
    |η * (reconR δuK δmK0 δmK1 δhxxK δhxyK δhyyK ξ0K ξ1K s00K s01K s11K
          - reconR δuL δmL0 δmL1 δhxxL δhxyL δhyyL ξ0L ξ1L s00L s01L s11L)| ≤
      2 * (Cu + 8 * Cm + 42 * CH) * η0 * h ^ 2 := by
  have bK := reconR_cubic_le δuK δmK0 δmK1 δhxxK δhxyK δhyyK ξ0K ξ1K s00K s01K s11K
    Cu Cm CH h huK hmK0 hmK1 hxxK hxyK hyyK hξK0 hξK1 hsK00 hsK01 hsK11
    hCu hCm hCH (le_of_lt hh)
  have bL := reconR_cubic_le δuL δmL0 δmL1 δhxxL δhxyL δhyyL ξ0L ξ1L s00L s01L s11L
    Cu Cm CH h huL hmL0 hmL1 hxxL hxyL hyyL hξL0 hξL1 hsL00 hsL01 hsL11
    hCu hCm hCH (le_of_lt hh)
  set rK := reconR δuK δmK0 δmK1 δhxxK δhxyK δhyyK ξ0K ξ1K s00K s01K s11K with hrK
  set rL := reconR δuL δmL0 δmL1 δhxxL δhxyL δhyyL ξ0L ξ1L s00L s01L s11L with hrL
  have hj : |rK - rL| ≤ |rK| + |rL| := abs_sub _ _
  have hj2 : |rK| + |rL| ≤ 2 * (Cu + 8 * Cm + 42 * CH) * h ^ 3 := by
    have t := add_le_add bK bL
    have e : (Cu + 8 * Cm + 42 * CH) * h ^ 3 + (Cu + 8 * Cm + 42 * CH) * h ^ 3
        = 2 * (Cu + 8 * Cm + 42 * CH) * h ^ 3 := by ring
    rw [e] at t
    exact t
  have hηeq : |η * (rK - rL)| = η * |rK - rL| := by
    rw [abs_mul, abs_of_nonneg hηnn]
  have hbound : η * |rK - rL|
      ≤ (η0 / h) * (2 * (Cu + 8 * Cm + 42 * CH) * h ^ 3) :=
    mul_le_mul hη (le_trans hj hj2) (abs_nonneg _) (le_trans hηnn hη)
  have heq : (η0 / h) * (2 * (Cu + 8 * Cm + 42 * CH) * h ^ 3)
      = 2 * (Cu + 8 * Cm + 42 * CH) * η0 * h ^ 2 := by
    have hh0 : h ≠ 0 := ne_of_gt hh
    field_simp [hh0]
  rw [hηeq, hrK, hrL]
  exact hbound.trans_eq heq

/-! ## 三、面缺陷合成（ℝ 层重做 `physicalFluxDefect_bound_of_parts`） -/

/-- ℝ 层逐点绝对值和范数（对齐 ℚ 层 `absNorm`）。 -/
def absNormR (p : Fin 2 → ℝ) : ℝ := |p 0| + |p 1|

theorem absNormR_nonneg (p : Fin 2 → ℝ) : 0 ≤ absNormR p := by
  unfold absNormR
  positivity

theorem absNormR_le_two_norm (p : Fin 2 → ℝ) : absNormR p ≤ 2 * ‖p‖ := by
  have h0 : |p 0| ≤ ‖p‖ := by
    have := norm_le_pi_norm p 0
    rwa [Real.norm_eq_abs] at this
  have h1 : |p 1| ≤ ‖p‖ := by
    have := norm_le_pi_norm p 1
    rwa [Real.norm_eq_abs] at this
  unfold absNormR
  linarith

/-- ℝ 层点积（对齐 ℚ 层 `dot`）。 -/
def dotR (a b : Fin 2 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1

theorem abs_dotR_le (a b : Fin 2 → ℝ) : |dotR a b| ≤ absNormR a * absNormR b := by
  unfold dotR
  have h : |a 0 * b 0 + a 1 * b 1| ≤ |a 0 * b 0| + |a 1 * b 1| := abs_add_le _ _
  have h2 : |a 0 * b 0| + |a 1 * b 1| = |a 0| * |b 0| + |a 1| * |b 1| := by
    rw [abs_mul, abs_mul]
  have h3 : |a 0| * |b 0| + |a 1| * |b 1| ≤ absNormR a * absNormR b := by
    unfold absNormR
    have e1 : 0 ≤ |a 1| * |b 0| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have e2 : 0 ≤ |a 0| * |b 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    simp only [add_mul, mul_add]
    nlinarith
  exact le_trans h ((le_of_eq h2).trans h3)

/-- ℝ 层矩阵向量积（对齐 `CMath.CellMatrix.matvec`，2×2 显式）。 -/
def matvecR (Λ : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => Λ i 0 * w 0 + Λ i 1 * w 1

/-- 矩阵行绝对值和（算子范数上界的显式常数）。 -/
def rowAbsSum (Λ : Fin 2 → Fin 2 → ℝ) : ℝ := |Λ 0 0| + |Λ 0 1| + |Λ 1 0| + |Λ 1 1|

theorem rowAbsSum_nonneg (Λ : Fin 2 → Fin 2 → ℝ) : 0 ≤ rowAbsSum Λ := by
  unfold rowAbsSum
  positivity

theorem absNormR_matvecR_le (Λ : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ) :
    absNormR (matvecR Λ w) ≤ rowAbsSum Λ * absNormR w := by
  have h0 : |matvecR Λ w 0| ≤ (|Λ 0 0| + |Λ 0 1|) * absNormR w := by
    have e : matvecR Λ w 0 = Λ 0 0 * w 0 + Λ 0 1 * w 1 := rfl
    rw [e]
    have t1 : |Λ 0 0 * w 0 + Λ 0 1 * w 1|
        ≤ |Λ 0 0 * w 0| + |Λ 0 1 * w 1| := abs_add_le _ _
    have t2 : |Λ 0 0 * w 0| = |Λ 0 0| * |w 0| := abs_mul _ _
    have t3 : |Λ 0 1 * w 1| = |Λ 0 1| * |w 1| := abs_mul _ _
    rw [t2, t3] at t1
    have b0 : |Λ 0 0| * |w 0| ≤ |Λ 0 0| * absNormR w := by
      have : |w 0| ≤ absNormR w := by
        unfold absNormR
        nlinarith [abs_nonneg (w 1)]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have b1 : |Λ 0 1| * |w 1| ≤ |Λ 0 1| * absNormR w := by
      have : |w 1| ≤ absNormR w := by
        unfold absNormR
        nlinarith [abs_nonneg (w 0)]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have e2 : (|Λ 0 0| + |Λ 0 1|) * absNormR w
        = |Λ 0 0| * absNormR w + |Λ 0 1| * absNormR w := by ring
    rw [e2]
    exact le_trans t1 (add_le_add b0 b1)
  have h1 : |matvecR Λ w 1| ≤ (|Λ 1 0| + |Λ 1 1|) * absNormR w := by
    have e : matvecR Λ w 1 = Λ 1 0 * w 0 + Λ 1 1 * w 1 := rfl
    rw [e]
    have t1 : |Λ 1 0 * w 0 + Λ 1 1 * w 1|
        ≤ |Λ 1 0 * w 0| + |Λ 1 1 * w 1| := abs_add_le _ _
    have t2 : |Λ 1 0 * w 0| = |Λ 1 0| * |w 0| := abs_mul _ _
    have t3 : |Λ 1 1 * w 1| = |Λ 1 1| * |w 1| := abs_mul _ _
    rw [t2, t3] at t1
    have b0 : |Λ 1 0| * |w 0| ≤ |Λ 1 0| * absNormR w := by
      have : |w 0| ≤ absNormR w := by
        unfold absNormR
        nlinarith [abs_nonneg (w 1)]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have b1 : |Λ 1 1| * |w 1| ≤ |Λ 1 1| * absNormR w := by
      have : |w 1| ≤ absNormR w := by
        unfold absNormR
        nlinarith [abs_nonneg (w 0)]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have e2 : (|Λ 1 0| + |Λ 1 1|) * absNormR w
        = |Λ 1 0| * absNormR w + |Λ 1 1| * absNormR w := by ring
    rw [e2]
    exact le_trans t1 (add_le_add b0 b1)
  have hsum : absNormR (matvecR Λ w)
      = |matvecR Λ w 0| + |matvecR Λ w 1| := rfl
  rw [hsum]
  have e3 : (|Λ 0 0| + |Λ 0 1|) * absNormR w + (|Λ 1 0| + |Λ 1 1|) * absNormR w
      = rowAbsSum Λ * absNormR w := by
    unfold rowAbsSum
    ring
  rw [← e3]
  exact add_le_add h0 h1

/-- ℝ 层梯度部分（对齐 ℚ 层 `fluxDefectGrad`）：`−⟨Λ·gAvg, N⟩ + ⟨Λ·g, N⟩`。 -/
def fluxDefectGradR (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g N : Fin 2 → ℝ) : ℝ :=
  -dotR (matvecR Λ gAvg) N + dotR (matvecR Λ g) N

theorem fluxDefectGradR_eq (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g N : Fin 2 → ℝ) :
    fluxDefectGradR Λ gAvg g N = dotR (matvecR Λ (g - gAvg)) N := by
  have hsub : matvecR Λ (g - gAvg) = matvecR Λ g - matvecR Λ gAvg := by
    funext i
    simp only [matvecR, Pi.sub_apply]
    ring
  have hdot (a b c : Fin 2 → ℝ) : dotR (a - b) c = dotR a c - dotR b c := by
    unfold dotR
    simp only [Pi.sub_apply]
    ring
  unfold fluxDefectGradR
  rw [hsub, hdot]
  ring

/-- ℝ 层跳跃部分（对齐 ℚ 层 `fluxDefectJump`）：`η · (u_K − u_L)`。 -/
def fluxDefectJumpR (η uJump : ℝ) : ℝ := η * uJump

/-- ℝ 层总面缺陷（对齐 `physicalFluxDefect` 的两部分拆分）。 -/
def faceFluxDefectR (η : ℝ) (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g N : Fin 2 → ℝ)
    (uJump : ℝ) : ℝ :=
  fluxDefectGradR Λ gAvg g N + fluxDefectJumpR η uJump

/-- **面缺陷收口（ℝ 层重做 of_parts）**：梯度部分与跳跃部分各自受
`C·h²·L` 控制 ⇒ 总面缺陷受 `(Cg + Cj)·h²·L` 控制（镜像
`physicalFluxDefect_bound_of_parts`）。 -/
theorem faceFluxDefectR_bound_of_parts
    (η : ℝ) (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g N : Fin 2 → ℝ) (uJump Cg Cj h L : ℝ)
    (hg : |fluxDefectGradR Λ gAvg g N| ≤ Cg * h ^ 2 * L)
    (hj : |fluxDefectJumpR η uJump| ≤ Cj * h ^ 2 * L) :
    |faceFluxDefectR η Λ gAvg g N uJump| ≤ (Cg + Cj) * h ^ 2 * L := by
  show |fluxDefectGradR Λ gAvg g N + fluxDefectJumpR η uJump| ≤ _
  have habs := abs_add_le (fluxDefectGradR Λ gAvg g N) (fluxDefectJumpR η uJump)
  have hkey : Cg * h ^ 2 * L + Cj * h ^ 2 * L = (Cg + Cj) * h ^ 2 * L := by ring
  exact habs.trans ((add_le_add hg hj).trans_eq hkey)

/-- **面缺陷合成（总面缺陷 ≤ C·h²·|σ|）**：

* 梯度部分：`hgdef : ‖gAvg − g‖ ≤ M·h²`（来自定理 1，两侧重构梯度取平均）
  经 `Λ` 放大（`rowAbsSum Λ`）与面法向量 `N`（`absNormR N ≤ L = |σ|`）点积
  ⇒ `|fluxDefectGradR| ≤ (2·rowAbsSum Λ·M)·h²·L`；
* 跳跃部分：`hjump : |uJump| ≤ Cj·h³`（来自定理 2，Cj = 2·(Cu+8Cm+42CH)）
  乘罚参数 `hη : η ≤ η0 / h` ⇒ `|fluxDefectJumpR| ≤ (Cj·η0/L)·h²·L`；
* 由 `faceFluxDefectR_bound_of_parts` 合成：

  |总面缺陷| ≤ (2·rowAbsSum Λ·M + Cj·η0/L)·h²·L = C·h²·|σ|。

注：若 SIPG 罚参数按面长缩放 `η ≤ η0·L/h`，则 C = 2·rowAbsSum Λ·M + Cj·η0
与 L 无关；现约定 `η ≤ η0/h`，故 C 含 `η0/L` 因子。 -/
theorem face_defect_total_le
    (Λ : Fin 2 → Fin 2 → ℝ) (N g gAvg : Fin 2 → ℝ) (uJump η η0 M Cj h L : ℝ)
    (hgdef : ‖gAvg - g‖ ≤ M * h ^ 2)
    (hjump : |uJump| ≤ Cj * h ^ 3)
    (hN : absNormR N ≤ L) (hL0 : 0 < L)
    (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ M) (hh : 0 < h) :
    |faceFluxDefectR η Λ gAvg g N uJump| ≤
      (2 * rowAbsSum Λ * M + Cj * η0 / L) * h ^ 2 * L := by
  -- 梯度部分
  have hgrad : |fluxDefectGradR Λ gAvg g N| ≤ (2 * rowAbsSum Λ * M) * h ^ 2 * L := by
    rw [fluxDefectGradR_eq]
    have hd1 : |dotR (matvecR Λ (g - gAvg)) N|
        ≤ absNormR (matvecR Λ (g - gAvg)) * absNormR N := abs_dotR_le _ _
    have hd2 : absNormR (matvecR Λ (g - gAvg))
        ≤ rowAbsSum Λ * absNormR (g - gAvg) := absNormR_matvecR_le Λ (g - gAvg)
    have hd3 : absNormR (g - gAvg) ≤ 2 * ‖g - gAvg‖ := absNormR_le_two_norm (g - gAvg)
    have hnn : 0 ≤ absNormR N := absNormR_nonneg N
    have hr : 0 ≤ rowAbsSum Λ := rowAbsSum_nonneg Λ
    have s1 : absNormR (matvecR Λ (g - gAvg)) * absNormR N
        ≤ (rowAbsSum Λ * absNormR (g - gAvg)) * absNormR N :=
      mul_le_mul_of_nonneg_right hd2 hnn
    have s2 : (rowAbsSum Λ * absNormR (g - gAvg)) * absNormR N
        ≤ (rowAbsSum Λ * (2 * ‖g - gAvg‖)) * absNormR N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd3 hr) hnn
    have s3 : (rowAbsSum Λ * (2 * ‖g - gAvg‖)) * absNormR N
        ≤ (rowAbsSum Λ * (2 * (M * h ^ 2))) * L := by
      have k1 : rowAbsSum Λ * (2 * ‖g - gAvg‖)
          ≤ rowAbsSum Λ * (2 * (M * h ^ 2)) := by
        have : 2 * ‖g - gAvg‖ ≤ 2 * (M * h ^ 2) := by
          rw [norm_sub_rev g gAvg]
          linarith [hgdef]
        exact mul_le_mul_of_nonneg_left this hr
      exact mul_le_mul k1 hN hnn
        (mul_nonneg hr (mul_nonneg (by norm_num)
          (mul_nonneg hM0 (pow_nonneg (le_of_lt hh) 2))))
    have heq : (rowAbsSum Λ * (2 * (M * h ^ 2))) * L
        = (2 * rowAbsSum Λ * M) * h ^ 2 * L := by ring
    exact le_trans hd1 ((s1.trans (s2.trans s3)).trans_eq heq)
  -- 跳跃部分
  have hjump' : |fluxDefectJumpR η uJump| ≤ (Cj * η0 / L) * h ^ 2 * L := by
    have h1 : |fluxDefectJumpR η uJump| = η * |uJump| := by
      unfold fluxDefectJumpR
      rw [abs_mul, abs_of_nonneg hηnn]
    have h2 : η * |uJump| ≤ (η0 / h) * (Cj * h ^ 3) :=
      mul_le_mul hη hjump (abs_nonneg _) (le_trans hηnn hη)
    have h3 : (η0 / h) * (Cj * h ^ 3) = Cj * η0 * h ^ 2 := by
      have hh0 : h ≠ 0 := ne_of_gt hh
      field_simp [hh0]
    have h4 : (Cj * η0 / L) * h ^ 2 * L = Cj * η0 * h ^ 2 := by
      have hL0' : L ≠ 0 := ne_of_gt hL0
      field_simp [hL0']
    rw [h1]
    exact (h2.trans_eq h3).trans_eq h4.symm
  -- 合成
  exact faceFluxDefectR_bound_of_parts η Λ gAvg g N uJump
    (2 * rowAbsSum Λ * M) (Cj * η0 / L) h L hgrad hjump'

end HOFVM

#print axioms HOFVM.gradient_defect_faceMid_le
#print axioms HOFVM.reconR_cubic_le
#print axioms HOFVM.jump_defect_face_le
#print axioms HOFVM.faceFluxDefectR_bound_of_parts
#print axioms HOFVM.face_defect_total_le
