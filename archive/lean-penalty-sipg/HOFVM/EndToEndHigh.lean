/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
P3/P4 端到端条件收敛定理探针（/tmp/end_to_end_high.lean）
==========================================================

概念纪律（收敛三层，勿混）：
① 局部重构余项（已做：TaylorGeneric / CellMomHigh）；
② 全局能量范数（本探针 P3/P4 版）；
③ 全局 L²（对偶，L2Duality 已做；本探针只做例化）。

本探针拼两条**端到端条件定理**（仿 HOFVM/EndToEnd.lean 的 P2 版 fvm_end_to_end_energy）：
* P3：`fvm_end_to_end_energy_k3` ⇒ `energyNorm ≤ C·h³`，
  经 `l2_error_of_dual_k1`（k=3）⇒ `L² ≤ C·h⁴`（`l2_convergence_k3`）；
* P4：`fvm_end_to_end_energy_k4` ⇒ `energyNorm ≤ C·h⁴`，
  经 `l2_error_of_dual_k1`（k=4）⇒ `L² ≤ C·h⁵`（`l2_convergence_k4`）。

与 P2 版的差异（阶数 / 分量界 / 复用）：
* **梯度腿升阶**：P2 用 `gradient_defect_le`（ContDiff 3，δm=O(h²)）；
  P3/P4 用 TaylorGeneric `gradient_remainder_k3` / `gradient_remainder_generic_le (k:=4)`
  （ContDiff 4/5，δm 型 O(h³)/O(h⁴)），代理梯度 `taylorGAvg3/4` 取 taylorWithinEval 形
  （与显式多项式形的桥 = taylorWithinEval 展开，留主代理/后续；见账本）。
* **罚-跳腿升阶**：P2 `hjump : |uJump| ≤ Cj·h³`；P3/P4 为 `Cj·h⁴ / Cj·h⁵`
  （由 CellMomHigh δ 分量界 `segment_recon_remainder3/4_le_of_geom` 经
  `reconR3/4_geom_bound` + `uJump3/4_le_two_bounds` 给出，Cj := 2·(Cu+4Cm+6CH+8CT[+16CQ])）。
* **面缺陷界**：P2 `face_defect_cubic_of_L_le`（h³，常数 `2·rowAbsSum·M3 + Cj·η0/L0`）；
  P3/P4 `face_defect_p3/p4_of_L_le`：`|faceFluxDefectR| ≤ (2·rowAbsSum·Mg·L + Cj·η0)·h^{3,4}`，
  罚-跳腿 J = (η0/h)·Cj·h⁴ = Cj·η0·h³ 为**尖锐口径**（不除以 L），故 P3 面缺陷 =
  max(梯度 O(h⁴), 罚-跳 O(h³)) = O(h³)；P4 同理 O(h⁴)。⇒ 不再需要 P2 的
  L0/hL0/hLpos 弱化口径；但均匀化常数 `faceConst3/4 = 2·rowAbsSum·Mg·h + Cj·η0`
  含 h 一阶（梯度腿 L ≤ h 吸收），阶由罚-跳腿设定（账本披露）。
* **直接复用（0 新证）**：`xi_le_of_shapeRegular`、`norm_pi_single_one_le`、
  `defectPairing`、`abs_defectPairing_le_uniform`（P2 探针已并入 HOFVM/EndToEnd.lean）、
  `fvm_convergence_energy_eta_large`（NormBridge）、`l2_error_of_dual_k1`（L2Duality）、
  `faceFluxDefectR` 系列（DefectBoundsR）、`segment_recon_remainder3/4_le_of_geom`（CellMomHigh）。

命名 binder（主代理用装配代理产出替换；另一代理在证 P3/P4 装配一致性
hrow3/hrow4/hcell3/hcell4）：
  ① hrow3/hrow4 : ∀ v, aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v
     （装配一致性，能量口径；矩阵口径源头 = AssemblyConsistency.hrow_of_hrhs 输出形态
      `∀ K, truncationResidual A uExact rhs K = directedDefectSum left right D K`，
      经 hrowG/hrowQ 胶合 + aH 端接线得能量口径；签名对齐装配代理输出形态的要求
      已记入账本，主代理替换时二选一或补桥）
  ② hDface3/hDface4 : 面缺陷识别（同 P2 hDface，P3/P4 版 taylorGAvg3/4）
L² 线五 binder（hdual/hdualreg/happrox/horth/hB）同 L2Duality 账本，不重复。

本探针只写 /tmp，不改 HOFVM/ 正式文件。
编译：cd /Users/jage/AI/hofvm && lake env lean /tmp/end_to_end_high.lean
-/
import HOFVM.EndToEnd
import HOFVM.L2Duality
import HOFVM.CellMomHigh
import HOFVM.TaylorGeneric

set_option linter.unusedVariables false

namespace HOFVM.EndToEndHighProbe

open CMath AssembleProbe Matrix HOFVM.EndToEndProbe HOFVM.L2DualProbe


/-- P3 代理平均梯度 `taylorGAvg3`（taylorWithinEval 形，k=3 多项式）：
    `s ↦ ∇u(c+sξ)` 沿线的 2 阶 Taylor 多项式在 s=1 处的值，按分量抽取。 -/
noncomputable def taylorGAvg3 (u : (Fin 2 → ℝ) → ℝ) (c ξ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => taylorWithinEval (fun s : ℝ => fderiv ℝ u (c + s • ξ)) 2 (Set.Icc (0:ℝ) 1) 0 1
    (Pi.single i (1:ℝ))

/-- P4 代理平均梯度 `taylorGAvg4`（3 阶 Taylor 多项式）。 -/
noncomputable def taylorGAvg4 (u : (Fin 2 → ℝ) → ℝ) (c ξ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => taylorWithinEval (fun s : ℝ => fderiv ℝ u (c + s • ξ)) 3 (Set.Icc (0:ℝ) 1) 0 1
    (Pi.single i (1:ℝ))

/-- P4 梯度余项（TaylorGeneric 泛型 k=4 的显式包装，δm 型 O(h⁴)）。 -/
theorem gradient_remainder_k4 (u : (Fin 2 → ℝ) → ℝ) (c ξ : Fin 2 → ℝ) {M h : ℝ}
    (hf : ContDiff ℝ 5 u) (hh : 0 ≤ h) (hξ : ‖ξ‖ ≤ h)
    (hM : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 5 u (c + t • ξ)‖ ≤ M) :
    ‖fderiv ℝ u (c + ξ)
        - taylorWithinEval (fun s : ℝ => fderiv ℝ u (c + s • ξ)) 3 (Set.Icc (0:ℝ) 1) 0 1‖
      ≤ M * h ^ 4 / 24 := by
  have hgen := gradient_remainder_generic_le (k := 4) u c ξ hf (by norm_num) hh hξ hM
  simpa [Nat.factorial] using hgen

/-- **P3 光滑性 → 梯度缺陷界**（消费 `hf : ContDiff ℝ 4 u` 与四阶导界 `hM`）：
    `‖taylorGAvg3 u c ξ − taylorG u c ξ‖ ≤ M·h³`（`‖ξ‖ ≤ h`；sharp 常数 M/6 被弱化）。 -/
theorem taylor_gdef3_of_smooth (u : (Fin 2 → ℝ) → ℝ) (c ξ : Fin 2 → ℝ) (M h : ℝ)
    (hf : ContDiff ℝ 4 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 4 u x‖ ≤ M)
    (hξ : ‖ξ‖ ≤ h) (hM0 : 0 ≤ M) (hh : 0 ≤ h) :
    ‖taylorGAvg3 u c ξ - taylorG u c ξ‖ ≤ M * h ^ 3 := by
  set ℓ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    taylorWithinEval (fun s : ℝ => fderiv ℝ u (c + s • ξ)) 2 (Set.Icc (0:ℝ) 1) 0 1
      - fderiv ℝ u (c + ξ) with hℓ
  have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 4 u (c + t • ξ)‖ ≤ M := by
    intro t _; exact hM _
  have hℓbound : ‖ℓ‖ ≤ M * h ^ 3 := by
    rw [hℓ]
    have hgr := gradient_remainder_k3 u c ξ hf hh hξ hseg
    have hsymm :
        ‖taylorWithinEval (fun s : ℝ => fderiv ℝ u (c + s • ξ)) 2 (Set.Icc (0:ℝ) 1) 0 1
            - fderiv ℝ u (c + ξ)‖
        = ‖fderiv ℝ u (c + ξ)
            - taylorWithinEval (fun s : ℝ => fderiv ℝ u (c + s • ξ)) 2 (Set.Icc (0:ℝ) 1) 0 1‖ :=
      norm_sub_rev _ _
    rw [hsymm]
    have h2 : M * h ^ 3 / 6 ≤ M * h ^ 3 :=
      div_le_self (mul_nonneg hM0 (pow_nonneg hh 3)) (by norm_num)
    exact le_trans hgr h2
  have hMh : 0 ≤ M * h ^ 3 := mul_nonneg hM0 (pow_nonneg hh 3)
  refine (pi_norm_le_iff_of_nonneg hMh).2 ?_
  intro i
  have heq : (taylorGAvg3 u c ξ - taylorG u c ξ) i = ℓ (Pi.single i (1:ℝ)) := by
    simp only [Pi.sub_apply, taylorGAvg3, taylorG, hℓ, _root_.sub_apply]
  have hle : |ℓ (Pi.single i (1:ℝ))| ≤ ‖ℓ‖ * ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ := by
    have h := ContinuousLinearMap.le_opNorm ℓ (Pi.single i (1:ℝ))
    rwa [Real.norm_eq_abs] at h
  have hpe : ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ 1 := norm_pi_single_one_le i
  have hchain : ‖ℓ‖ * ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ M * h ^ 3 := by
    calc ‖ℓ‖ * ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ ‖ℓ‖ * 1 :=
        mul_le_mul_of_nonneg_left hpe (norm_nonneg ℓ)
      _ = ‖ℓ‖ := mul_one _
      _ ≤ M * h ^ 3 := hℓbound
  have habs : ‖(taylorGAvg3 u c ξ - taylorG u c ξ) i‖ = |ℓ (Pi.single i (1:ℝ))| := by
    rw [heq, Real.norm_eq_abs]
  rw [habs]
  exact le_trans hle hchain

/-- **P4 光滑性 → 梯度缺陷界**（消费 `hf : ContDiff ℝ 5 u` 与五阶导界 `hM`）：
    `‖taylorGAvg4 u c ξ − taylorG u c ξ‖ ≤ M·h⁴`。 -/
theorem taylor_gdef4_of_smooth (u : (Fin 2 → ℝ) → ℝ) (c ξ : Fin 2 → ℝ) (M h : ℝ)
    (hf : ContDiff ℝ 5 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 5 u x‖ ≤ M)
    (hξ : ‖ξ‖ ≤ h) (hM0 : 0 ≤ M) (hh : 0 ≤ h) :
    ‖taylorGAvg4 u c ξ - taylorG u c ξ‖ ≤ M * h ^ 4 := by
  set ℓ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    taylorWithinEval (fun s : ℝ => fderiv ℝ u (c + s • ξ)) 3 (Set.Icc (0:ℝ) 1) 0 1
      - fderiv ℝ u (c + ξ) with hℓ
  have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 5 u (c + t • ξ)‖ ≤ M := by
    intro t _; exact hM _
  have hℓbound : ‖ℓ‖ ≤ M * h ^ 4 := by
    rw [hℓ]
    have hgr := gradient_remainder_k4 u c ξ hf hh hξ hseg
    have hsymm :
        ‖taylorWithinEval (fun s : ℝ => fderiv ℝ u (c + s • ξ)) 3 (Set.Icc (0:ℝ) 1) 0 1
            - fderiv ℝ u (c + ξ)‖
        = ‖fderiv ℝ u (c + ξ)
            - taylorWithinEval (fun s : ℝ => fderiv ℝ u (c + s • ξ)) 3 (Set.Icc (0:ℝ) 1) 0 1‖ :=
      norm_sub_rev _ _
    rw [hsymm]
    have h2 : M * h ^ 4 / 24 ≤ M * h ^ 4 :=
      div_le_self (mul_nonneg hM0 (pow_nonneg hh 4)) (by norm_num)
    exact le_trans hgr h2
  have hMh : 0 ≤ M * h ^ 4 := mul_nonneg hM0 (pow_nonneg hh 4)
  refine (pi_norm_le_iff_of_nonneg hMh).2 ?_
  intro i
  have heq : (taylorGAvg4 u c ξ - taylorG u c ξ) i = ℓ (Pi.single i (1:ℝ)) := by
    simp only [Pi.sub_apply, taylorGAvg4, taylorG, hℓ, _root_.sub_apply]
  have hle : |ℓ (Pi.single i (1:ℝ))| ≤ ‖ℓ‖ * ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ := by
    have h := ContinuousLinearMap.le_opNorm ℓ (Pi.single i (1:ℝ))
    rwa [Real.norm_eq_abs] at h
  have hpe : ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ 1 := norm_pi_single_one_le i
  have hchain : ‖ℓ‖ * ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ M * h ^ 4 := by
    calc ‖ℓ‖ * ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ ‖ℓ‖ * 1 :=
        mul_le_mul_of_nonneg_left hpe (norm_nonneg ℓ)
      _ = ‖ℓ‖ := mul_one _
      _ ≤ M * h ^ 4 := hℓbound
  have habs : ‖(taylorGAvg4 u c ξ - taylorG u c ξ) i‖ = |ℓ (Pi.single i (1:ℝ))| := by
    rw [heq, Real.norm_eq_abs]
  rw [habs]
  exact le_trans hle hchain

/-! ## 2. P3/P4 面缺陷界（δ 分量界 + 罚-跳腿尖锐口径） -/

/-- **P3 面缺陷界**（O(h³) 型）：
    梯度腿 `‖gAvg − g‖ ≤ Mg·h³`（δm 型，taylor_gdef3_of_smooth 供）·|N| ≤ L ⇒ O(h³·L)；
    罚-跳腿 `|uJump| ≤ Cj·h⁴`（δu 型，CellMomHigh 供）·η ≤ η0/h ⇒ Cj·η0·h³（**尖锐**，不除 L）；
    合成 `|faceFluxDefectR| ≤ (2·rowAbsSum Λ·Mg·L + Cj·η0)·h³`。 -/
theorem face_defect_p3_of_L_le
    (Λ : Fin 2 → Fin 2 → ℝ) (N g gAvg : Fin 2 → ℝ) (uJump η η0 Mg Cj h L : ℝ)
    (hgdef : ‖gAvg - g‖ ≤ Mg * h ^ 3) (hjump : |uJump| ≤ Cj * h ^ 4)
    (hN : absNormR N ≤ L) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ Mg) (hhpos : 0 < h) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) :
    |faceFluxDefectR η Λ gAvg g N uJump| ≤ (2 * rowAbsSum Λ * Mg * L + Cj * η0) * h ^ 3 := by
  have hgrad : |fluxDefectGradR Λ gAvg g N| ≤ 2 * rowAbsSum Λ * Mg * h ^ 3 * L := by
    rw [fluxDefectGradR_eq]
    have hd1 : |dotR (matvecR Λ (g - gAvg)) N|
        ≤ absNormR (matvecR Λ (g - gAvg)) * absNormR N := abs_dotR_le _ _
    have hd2 : absNormR (matvecR Λ (g - gAvg))
        ≤ rowAbsSum Λ * absNormR (g - gAvg) := absNormR_matvecR_le Λ (g - gAvg)
    have hd3 : absNormR (g - gAvg) ≤ 2 * ‖g - gAvg‖ := absNormR_le_two_norm (g - gAvg)
    have hg : ‖g - gAvg‖ ≤ Mg * h ^ 3 := by
      rw [norm_sub_rev g gAvg]
      exact hgdef
    have hnn : 0 ≤ absNormR N := absNormR_nonneg N
    have hr : 0 ≤ rowAbsSum Λ := rowAbsSum_nonneg Λ
    have s1 : absNormR (matvecR Λ (g - gAvg)) * absNormR N
        ≤ (rowAbsSum Λ * absNormR (g - gAvg)) * absNormR N :=
      mul_le_mul_of_nonneg_right hd2 hnn
    have s2 : (rowAbsSum Λ * absNormR (g - gAvg)) * absNormR N
        ≤ (rowAbsSum Λ * (2 * ‖g - gAvg‖)) * absNormR N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd3 hr) hnn
    have s3 : (rowAbsSum Λ * (2 * ‖g - gAvg‖)) * absNormR N
        ≤ (rowAbsSum Λ * (2 * (Mg * h ^ 3))) * L := by
      have k1 : rowAbsSum Λ * (2 * ‖g - gAvg‖)
          ≤ rowAbsSum Λ * (2 * (Mg * h ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by norm_num)) hr
      exact mul_le_mul k1 hN hnn
        (mul_nonneg hr (mul_nonneg (by norm_num)
          (mul_nonneg hM0 (pow_nonneg (le_of_lt hhpos) 3))))
    have heq : (rowAbsSum Λ * (2 * (Mg * h ^ 3))) * L
        = 2 * rowAbsSum Λ * Mg * h ^ 3 * L := by ring
    exact le_trans hd1 ((s1.trans (s2.trans s3)).trans_eq heq)
  have hjump' : |fluxDefectJumpR η uJump| ≤ Cj * η0 * h ^ 3 := by
    have h1 : |fluxDefectJumpR η uJump| = η * |uJump| := by
      unfold fluxDefectJumpR
      rw [abs_mul, abs_of_nonneg hηnn]
    have h2 : η * |uJump| ≤ (η0 / h) * (Cj * h ^ 4) :=
      mul_le_mul hη hjump (abs_nonneg _) (le_trans hηnn hη)
    have h3 : (η0 / h) * (Cj * h ^ 4) = Cj * η0 * h ^ 3 := by
      have hh0 : h ≠ 0 := ne_of_gt hhpos
      field_simp [hh0]
    rw [h1]
    exact h2.trans_eq h3
  show |fluxDefectGradR Λ gAvg g N + fluxDefectJumpR η uJump| ≤ _
  have hadd := abs_add_le (fluxDefectGradR Λ gAvg g N) (fluxDefectJumpR η uJump)
  have hkey : 2 * rowAbsSum Λ * Mg * h ^ 3 * L + Cj * η0 * h ^ 3
      = (2 * rowAbsSum Λ * Mg * L + Cj * η0) * h ^ 3 := by ring
  exact hadd.trans ((add_le_add hgrad hjump').trans_eq hkey)

/-- **P4 面缺陷界**（O(h⁴) 型）：同 P3，梯度腿 h⁴、罚-跳腿 (η0/h)·Cj·h⁵ = Cj·η0·h⁴。 -/
theorem face_defect_p4_of_L_le
    (Λ : Fin 2 → Fin 2 → ℝ) (N g gAvg : Fin 2 → ℝ) (uJump η η0 Mg Cj h L : ℝ)
    (hgdef : ‖gAvg - g‖ ≤ Mg * h ^ 4) (hjump : |uJump| ≤ Cj * h ^ 5)
    (hN : absNormR N ≤ L) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ Mg) (hhpos : 0 < h) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) :
    |faceFluxDefectR η Λ gAvg g N uJump| ≤ (2 * rowAbsSum Λ * Mg * L + Cj * η0) * h ^ 4 := by
  have hgrad : |fluxDefectGradR Λ gAvg g N| ≤ 2 * rowAbsSum Λ * Mg * h ^ 4 * L := by
    rw [fluxDefectGradR_eq]
    have hd1 : |dotR (matvecR Λ (g - gAvg)) N|
        ≤ absNormR (matvecR Λ (g - gAvg)) * absNormR N := abs_dotR_le _ _
    have hd2 : absNormR (matvecR Λ (g - gAvg))
        ≤ rowAbsSum Λ * absNormR (g - gAvg) := absNormR_matvecR_le Λ (g - gAvg)
    have hd3 : absNormR (g - gAvg) ≤ 2 * ‖g - gAvg‖ := absNormR_le_two_norm (g - gAvg)
    have hg : ‖g - gAvg‖ ≤ Mg * h ^ 4 := by
      rw [norm_sub_rev g gAvg]
      exact hgdef
    have hnn : 0 ≤ absNormR N := absNormR_nonneg N
    have hr : 0 ≤ rowAbsSum Λ := rowAbsSum_nonneg Λ
    have s1 : absNormR (matvecR Λ (g - gAvg)) * absNormR N
        ≤ (rowAbsSum Λ * absNormR (g - gAvg)) * absNormR N :=
      mul_le_mul_of_nonneg_right hd2 hnn
    have s2 : (rowAbsSum Λ * absNormR (g - gAvg)) * absNormR N
        ≤ (rowAbsSum Λ * (2 * ‖g - gAvg‖)) * absNormR N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd3 hr) hnn
    have s3 : (rowAbsSum Λ * (2 * ‖g - gAvg‖)) * absNormR N
        ≤ (rowAbsSum Λ * (2 * (Mg * h ^ 4))) * L := by
      have k1 : rowAbsSum Λ * (2 * ‖g - gAvg‖)
          ≤ rowAbsSum Λ * (2 * (Mg * h ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by norm_num)) hr
      exact mul_le_mul k1 hN hnn
        (mul_nonneg hr (mul_nonneg (by norm_num)
          (mul_nonneg hM0 (pow_nonneg (le_of_lt hhpos) 4))))
    have heq : (rowAbsSum Λ * (2 * (Mg * h ^ 4))) * L
        = 2 * rowAbsSum Λ * Mg * h ^ 4 * L := by ring
    exact le_trans hd1 ((s1.trans (s2.trans s3)).trans_eq heq)
  have hjump' : |fluxDefectJumpR η uJump| ≤ Cj * η0 * h ^ 4 := by
    have h1 : |fluxDefectJumpR η uJump| = η * |uJump| := by
      unfold fluxDefectJumpR
      rw [abs_mul, abs_of_nonneg hηnn]
    have h2 : η * |uJump| ≤ (η0 / h) * (Cj * h ^ 5) :=
      mul_le_mul hη hjump (abs_nonneg _) (le_trans hηnn hη)
    have h3 : (η0 / h) * (Cj * h ^ 5) = Cj * η0 * h ^ 4 := by
      have hh0 : h ≠ 0 := ne_of_gt hhpos
      field_simp [hh0]
    rw [h1]
    exact h2.trans_eq h3
  show |fluxDefectGradR Λ gAvg g N + fluxDefectJumpR η uJump| ≤ _
  have hadd := abs_add_le (fluxDefectGradR Λ gAvg g N) (fluxDefectJumpR η uJump)
  have hkey : 2 * rowAbsSum Λ * Mg * h ^ 4 * L + Cj * η0 * h ^ 4
      = (2 * rowAbsSum Λ * Mg * L + Cj * η0) * h ^ 4 := by ring
  exact hadd.trans ((add_le_add hgrad hjump').trans_eq hkey)

/-- P3 面缺陷统一常数（均匀化后）：`faceConst3 = 2·rowAbsSum ΛR·Mg·h + Cj·η0`。
    ⚠️ 含 h 一阶（梯度腿 L ≤ h 吸收）；h³ 阶由罚-跳腿 Cj·η0·h³ 设定。 -/
noncomputable def faceConst3 (ΛR : Fin 2 → Fin 2 → ℝ) (Mg Cj η0 h : ℝ) : ℝ :=
  2 * rowAbsSum ΛR * Mg * h + Cj * η0

/-- P4 面缺陷统一常数：`faceConst4 = 2·rowAbsSum ΛR·Mg·h + Cj·η0`（同型）。 -/
noncomputable def faceConst4 (ΛR : Fin 2 → Fin 2 → ℝ) (Mg Cj η0 h : ℝ) : ℝ :=
  2 * rowAbsSum ΛR * Mg * h + Cj * η0

theorem faceConst3_nonneg (ΛR : Fin 2 → Fin 2 → ℝ) (Mg Cj η0 h : ℝ)
    (hM0 : 0 ≤ Mg) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) (hh : 0 ≤ h) :
    0 ≤ faceConst3 ΛR Mg Cj η0 h := by
  have h1 : 0 ≤ 2 * rowAbsSum ΛR * Mg * h :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rowAbsSum_nonneg ΛR)) hM0) hh
  have h2 : 0 ≤ Cj * η0 := mul_nonneg hCj hη0
  unfold faceConst3
  linarith

theorem faceConst4_nonneg (ΛR : Fin 2 → Fin 2 → ℝ) (Mg Cj η0 h : ℝ)
    (hM0 : 0 ≤ Mg) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) (hh : 0 ≤ h) :
    0 ≤ faceConst4 ΛR Mg Cj η0 h := by
  have h1 : 0 ≤ 2 * rowAbsSum ΛR * Mg * h :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rowAbsSum_nonneg ΛR)) hM0) hh
  have h2 : 0 ≤ Cj * η0 := mul_nonneg hCj hη0
  unfold faceConst4
  linarith

/-! ## 2b. CellMomHigh δ 分量界 → 值跳界（hjump3/4 的 discharge 路径） -/

/-- 单侧 P3 重构残余界（CellMomHigh `segment_recon_remainder3_le_of_geom` 直接例化）：
    δ 分量界 |δu|≤Cu·h⁴、|δm|≤Cm·h³、|δH|≤CH·h²、|δT|≤CT·h + 几何界 ⇒ O(h⁴)。 -/
theorem reconR3_geom_bound
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 Cu Cm CH CT h : ℝ)
    (hu : |δu| ≤ Cu * h ^ 4) (hm0 : |δm0| ≤ Cm * h ^ 3) (hm1 : |δm1| ≤ Cm * h ^ 3)
    (hxx : |δhxx| ≤ CH * h ^ 2) (hxy : |δhxy| ≤ CH * h ^ 2) (hyy : |δhyy| ≤ CH * h ^ 2)
    (ht30 : |δt30| ≤ CT * h) (ht21 : |δt21| ≤ CT * h) (ht12 : |δt12| ≤ CT * h)
    (ht03 : |δt03| ≤ CT * h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2)
    (hr : |r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3 ≤ h ^ 3) :
    |reconR3 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 ξ0 ξ1 s00 s01 s11
      r30 r21 r12 r03| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 :=
  segment_recon_remainder3_le_of_geom δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 Cu Cm CH CT h
    hu hm0 hm1 hxx hxy hyy ht30 ht21 ht12 ht03 hCu hCm hCH hCT hh hξ hs hr

/-- 两侧 P3 重构残余 ⇒ 值跳界：`|uJump| ≤ 2·(Cu+4Cm+6CH+8CT)·h⁴`
    （即 hjump3 口径，Cj3 := 2·(Cu+4Cm+6CH+8CT)）。 -/
theorem uJump3_le_two_bounds (RK RL Cu Cm CH CT h uJump : ℝ)
    (hK : |RK| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4)
    (hL : |RL| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4)
    (hU : uJump = RK - RL) :
    |uJump| ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by
  rw [hU]
  have h1 : |RK - RL| ≤ |RK| + |RL| := by
    have htri : |RK + -RL| ≤ |RK| + |RL| := by
      have h := abs_add_le RK (-RL)
      rw [abs_neg] at h
      exact h
    rw [sub_eq_add_neg]
    exact htri
  have h2 : |RK| + |RL|
      ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 + (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 :=
    add_le_add hK hL
  have h3 : (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4
        + (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4
      = 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by ring
  exact h1.trans (h2.trans (le_of_eq h3))

/-- 单侧 P4 重构残余界（CellMomHigh `segment_recon_remainder4_le_of_geom` 直接例化）：
    δ 分量界 |δu|≤Cu·h⁵、|δm|≤Cm·h⁴、|δH|≤CH·h³、|δT|≤CT·h²、|δQ|≤CQ·h + 几何界 ⇒ O(h⁵)。 -/
theorem reconR4_geom_bound
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13 δq04
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04 Cu Cm CH CT CQ h : ℝ)
    (hu : |δu| ≤ Cu * h ^ 5) (hm0 : |δm0| ≤ Cm * h ^ 4) (hm1 : |δm1| ≤ Cm * h ^ 4)
    (hxx : |δhxx| ≤ CH * h ^ 3) (hxy : |δhxy| ≤ CH * h ^ 3) (hyy : |δhyy| ≤ CH * h ^ 3)
    (ht30 : |δt30| ≤ CT * h ^ 2) (ht21 : |δt21| ≤ CT * h ^ 2)
    (ht12 : |δt12| ≤ CT * h ^ 2) (ht03 : |δt03| ≤ CT * h ^ 2)
    (hq40 : |δq40| ≤ CQ * h) (hq31 : |δq31| ≤ CQ * h) (hq22 : |δq22| ≤ CQ * h)
    (hq13 : |δq13| ≤ CQ * h) (hq04 : |δq04| ≤ CQ * h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2)
    (hr : |r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3 ≤ h ^ 3)
    (hw : |w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4 ≤ h ^ 4) :
    |reconR4 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13
      δq04 ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04|
      ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 :=
  segment_recon_remainder4_le_of_geom δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    δq40 δq31 δq22 δq13 δq04
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04 Cu Cm CH CT CQ h
    hu hm0 hm1 hxx hxy hyy ht30 ht21 ht12 ht03 hq40 hq31 hq22 hq13 hq04
    hCu hCm hCH hCT hCQ hh hξ hs hr hw

/-- 两侧 P4 重构残余 ⇒ 值跳界：`|uJump| ≤ 2·(Cu+4Cm+6CH+8CT+16CQ)·h⁵`
    （即 hjump4 口径，Cj4 := 2·(Cu+4Cm+6CH+8CT+16CQ)）。 -/
theorem uJump4_le_two_bounds (RK RL Cu Cm CH CT CQ h uJump : ℝ)
    (hK : |RK| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5)
    (hL : |RL| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5)
    (hU : uJump = RK - RL) :
    |uJump| ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by
  rw [hU]
  have h1 : |RK - RL| ≤ |RK| + |RL| := by
    have htri : |RK + -RL| ≤ |RK| + |RL| := by
      have h := abs_add_le RK (-RL)
      rw [abs_neg] at h
      exact h
    rw [sub_eq_add_neg]
    exact htri
  have h2 : |RK| + |RL|
      ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5
          + (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 :=
    add_le_add hK hL
  have h3 : (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5
        + (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5
      = 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by ring
  exact h1.trans (h2.trans (le_of_eq h3))

/-! ## 3. 主定理：P3 端到端条件收敛（energyNorm ≤ C·h³） -/

/-- **P3 端到端条件收敛定理（energyNorm 口径，0 sorry）**：

    `energyNorm faces ηs (uExact - u_h) ≤ (√F·faceConst3/√ηmin / c)·h³`，
    `faceConst3 = 2·rowAbsSum ΛR·M4·h + Cj·η0`，`c = coerConst C_grad ηs`。

    证明链（仿 P2 `fvm_end_to_end_energy`）：
    * 一致性腿：hf(ContDiff 4)/hM(四阶导)/hSR/hη → 逐面 `|Dpair f| ≤ faceConst3·h³`
      （taylor_gdef3_of_smooth + face_defect_p3_of_L_le + hDface3）
      →（hrow3 + 加权 Cauchy–Schwarz）`Consistent (aH) (energyNorm) (√F·faceConst3/√ηmin) h 3`；
    * 强制腿：`fvm_convergence_energy_eta_large`（c = coerConst，η 大 ⇒ c > 0）；
    * 汇总：能量界 h³。有效阶仍受 √F h-标度影响（同 P2 账本 B1）。 -/
theorem fvm_end_to_end_energy_k3 {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (C_grad : ℚ) (hE : 0 < F) (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin F, 0 < ηs f)
    (hbig : ∀ f : Fin F, 4 * C_grad < ηs f)
    (hgradCtrl : FaceGradCtrl)
    -- 误差（矩空间，energy 口径）
    (uExact u_h : Fin C → CellMom)
    -- 面缺陷载体（分析层）
    (Dpair : Fin F → ℝ)
    (ΛR : Fin 2 → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (cs Ns : Fin F → Fin 2 → ℝ) (Ls : Fin F → ℝ) (uJump : Fin F → ℝ)
    (M4 Cj η0 ηmin : ℝ) (hQ : ℚ)
    (hf : ContDiff ℝ 4 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 4 u x‖ ≤ M4)
    (hSR : ∀ f : Fin F, ShapeRegular (faces f).v hQ)
    (hQpos : 0 < hQ) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0)
    (hN : ∀ f : Fin F, absNormR (Ns f) ≤ Ls f)
    (hLh : ∀ f : Fin F, Ls f ≤ (hQ:ℝ))
    (hηle : ∀ f : Fin F, ((ηs f : ℚ) : ℝ) ≤ η0 / (hQ:ℝ))
    (hjump : ∀ f : Fin F, |uJump f| ≤ Cj * (hQ:ℝ) ^ 4)
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hηminpos : 0 < ηmin)
    -- 命名 binder（装配一致性 hrow3 + 面缺陷识别 hDface3；主代理替换）
    (hrow3 : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hDface3 : ∀ f : Fin F,
      |Dpair f| ≤ |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
        (taylorGAvg3 u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
        (Ns f) (uJump f)|) :
    energyNorm faces ηs (uExact - u_h)
      ≤ ((Real.sqrt (F : ℝ) * faceConst3 ΛR M4 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 3 := by
  have hhpos : 0 < (hQ:ℝ) := by exact_mod_cast hQpos
  have hM0 : 0 ≤ M4 := le_trans (norm_nonneg _) (hM 0)
  have hηnn : ∀ f : Fin F, 0 ≤ ((ηs f : ℚ) : ℝ) :=
    fun f => le_of_lt (by exact_mod_cast hηs f)
  -- 分析层（真消费 hf / hM / hSR / hη）
  have hξ : ∀ f : Fin F, ‖faceXi faces f‖ ≤ (hQ:ℝ) := by
    intro f
    show ‖castPtR (xiAvg (faces f).v (cellMid (faces f).v (faces f).σ))‖ ≤ (hQ:ℝ)
    exact xi_le_of_shapeRegular (faces f).v (faces f).σ hQ (hSR f)
  have hgdef : ∀ f : Fin F,
      ‖taylorGAvg3 u (cs f) (faceXi faces f) - taylorG u (cs f) (faceXi faces f)‖
        ≤ M4 * (hQ:ℝ) ^ 3 := by
    intro f
    exact taylor_gdef3_of_smooth u (cs f) (faceXi faces f) M4 (hQ:ℝ) hf hM (hξ f) hM0
      (le_of_lt hhpos)
  -- 逐面缺陷界（face_defect_p3_of_L_le + Ls f ≤ hQ 均匀化）
  have hbound : ∀ f : Fin F,
      |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
          (taylorGAvg3 u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
          (Ns f) (uJump f)| ≤ faceConst3 ΛR M4 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 3 := by
    intro f
    have h1 := face_defect_p3_of_L_le ΛR (Ns f)
      (taylorG u (cs f) (faceXi faces f)) (taylorGAvg3 u (cs f) (faceXi faces f))
      (uJump f) ((ηs f : ℚ) : ℝ) η0 M4 Cj (hQ:ℝ) (Ls f)
      (hgdef f) (hjump f) (hN f) (hηle f) (hηnn f) hM0 hhpos hCj hη0
    have hmono : 2 * rowAbsSum ΛR * M4 * Ls f + Cj * η0
        ≤ faceConst3 ΛR M4 Cj η0 (hQ:ℝ) := by
      have h2 : 2 * rowAbsSum ΛR * M4 * Ls f ≤ 2 * rowAbsSum ΛR * M4 * (hQ:ℝ) :=
        mul_le_mul_of_nonneg_left (hLh f)
          (mul_nonneg (mul_nonneg (by norm_num) (rowAbsSum_nonneg ΛR)) hM0)
      unfold faceConst3
      linarith
    have h2 : (2 * rowAbsSum ΛR * M4 * Ls f + Cj * η0) * (hQ:ℝ) ^ 3
        ≤ faceConst3 ΛR M4 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hmono (pow_nonneg (le_of_lt hhpos) 3)
    exact le_trans h1 h2
  -- 面缺陷识别 ⇒ Dpair 统一界
  have hDbound : ∀ f : Fin F,
      |Dpair f| ≤ faceConst3 ΛR M4 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 3 :=
    fun f => le_trans (hDface3 f) (hbound f)
  -- 一致性（energy 口径）：加权 Cauchy–Schwarz
  have hcons : Consistent (aH Λ ηs faces) uExact u_h (energyNorm faces ηs)
      (Real.sqrt (F : ℝ) * faceConst3 ΛR M4 Cj η0 (hQ:ℝ) / Real.sqrt ηmin) (hQ:ℝ) 3 := by
    intro v
    have h1 : |aH Λ ηs faces (uExact - u_h) v| = |defectPairing Dpair faces v| := by
      rw [hrow3 v]
    rw [h1]
    have h2 : |defectPairing Dpair faces v|
        ≤ (Real.sqrt (F : ℝ) * (faceConst3 ΛR M4 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 3)
              / Real.sqrt ηmin)
            * energyNorm faces ηs v :=
      abs_defectPairing_le_uniform Λ ηs faces hηs Dpair v
        (faceConst3 ΛR M4 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 3) ηmin hDbound hηmin
        (mul_nonneg (faceConst3_nonneg ΛR M4 Cj η0 (hQ:ℝ) hM0 hCj hη0 (le_of_lt hhpos))
          (pow_nonneg (le_of_lt hhpos) 3)) hηminpos
    have h3 : (Real.sqrt (F : ℝ) * (faceConst3 ΛR M4 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 3)
          / Real.sqrt ηmin)
        = (Real.sqrt (F : ℝ) * faceConst3 ΛR M4 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
            * (hQ:ℝ) ^ 3 := by
      ring
    rw [h3] at h2
    exact h2
  -- 强制腿 + 汇总（fvm_convergence_energy_eta_large）
  have hCcons : 0 ≤ Real.sqrt (F : ℝ) * faceConst3 ΛR M4 Cj η0 (hQ:ℝ) / Real.sqrt ηmin :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (faceConst3_nonneg ΛR M4 Cj η0 (hQ:ℝ)
      hM0 hCj hη0 (le_of_lt hhpos))) (Real.sqrt_nonneg _)
  exact fvm_convergence_energy_eta_large Λ ηs C_grad faces hE hC hηs hgradCtrl hbig
    uExact u_h (Real.sqrt (F : ℝ) * faceConst3 ΛR M4 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
    (hQ:ℝ) 3 hCcons (le_of_lt hhpos) hcons

/-! ## 4. 主定理：P4 端到端条件收敛（energyNorm ≤ C·h⁴） -/

/-- **P4 端到端条件收敛定理（energyNorm 口径，0 sorry）**：

    `energyNorm faces ηs (uExact - u_h) ≤ (√F·faceConst4/√ηmin / c)·h⁴`。
    与 k3 同链，光滑性升 ContDiff 5 / 五阶导，罚-跳腿 |uJump| ≤ Cj·h⁵。 -/
theorem fvm_end_to_end_energy_k4 {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (C_grad : ℚ) (hE : 0 < F) (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin F, 0 < ηs f)
    (hbig : ∀ f : Fin F, 4 * C_grad < ηs f)
    (hgradCtrl : FaceGradCtrl)
    (uExact u_h : Fin C → CellMom)
    (Dpair : Fin F → ℝ)
    (ΛR : Fin 2 → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (cs Ns : Fin F → Fin 2 → ℝ) (Ls : Fin F → ℝ) (uJump : Fin F → ℝ)
    (M5 Cj η0 ηmin : ℝ) (hQ : ℚ)
    (hf : ContDiff ℝ 5 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 5 u x‖ ≤ M5)
    (hSR : ∀ f : Fin F, ShapeRegular (faces f).v hQ)
    (hQpos : 0 < hQ) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0)
    (hN : ∀ f : Fin F, absNormR (Ns f) ≤ Ls f)
    (hLh : ∀ f : Fin F, Ls f ≤ (hQ:ℝ))
    (hηle : ∀ f : Fin F, ((ηs f : ℚ) : ℝ) ≤ η0 / (hQ:ℝ))
    (hjump : ∀ f : Fin F, |uJump f| ≤ Cj * (hQ:ℝ) ^ 5)
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hηminpos : 0 < ηmin)
    (hrow4 : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hDface4 : ∀ f : Fin F,
      |Dpair f| ≤ |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
        (taylorGAvg4 u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
        (Ns f) (uJump f)|) :
    energyNorm faces ηs (uExact - u_h)
      ≤ ((Real.sqrt (F : ℝ) * faceConst4 ΛR M5 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 4 := by
  have hhpos : 0 < (hQ:ℝ) := by exact_mod_cast hQpos
  have hM0 : 0 ≤ M5 := le_trans (norm_nonneg _) (hM 0)
  have hηnn : ∀ f : Fin F, 0 ≤ ((ηs f : ℚ) : ℝ) :=
    fun f => le_of_lt (by exact_mod_cast hηs f)
  have hξ : ∀ f : Fin F, ‖faceXi faces f‖ ≤ (hQ:ℝ) := by
    intro f
    show ‖castPtR (xiAvg (faces f).v (cellMid (faces f).v (faces f).σ))‖ ≤ (hQ:ℝ)
    exact xi_le_of_shapeRegular (faces f).v (faces f).σ hQ (hSR f)
  have hgdef : ∀ f : Fin F,
      ‖taylorGAvg4 u (cs f) (faceXi faces f) - taylorG u (cs f) (faceXi faces f)‖
        ≤ M5 * (hQ:ℝ) ^ 4 := by
    intro f
    exact taylor_gdef4_of_smooth u (cs f) (faceXi faces f) M5 (hQ:ℝ) hf hM (hξ f) hM0
      (le_of_lt hhpos)
  have hbound : ∀ f : Fin F,
      |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
          (taylorGAvg4 u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
          (Ns f) (uJump f)| ≤ faceConst4 ΛR M5 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 4 := by
    intro f
    have h1 := face_defect_p4_of_L_le ΛR (Ns f)
      (taylorG u (cs f) (faceXi faces f)) (taylorGAvg4 u (cs f) (faceXi faces f))
      (uJump f) ((ηs f : ℚ) : ℝ) η0 M5 Cj (hQ:ℝ) (Ls f)
      (hgdef f) (hjump f) (hN f) (hηle f) (hηnn f) hM0 hhpos hCj hη0
    have hmono : 2 * rowAbsSum ΛR * M5 * Ls f + Cj * η0
        ≤ faceConst4 ΛR M5 Cj η0 (hQ:ℝ) := by
      have h2 : 2 * rowAbsSum ΛR * M5 * Ls f ≤ 2 * rowAbsSum ΛR * M5 * (hQ:ℝ) :=
        mul_le_mul_of_nonneg_left (hLh f)
          (mul_nonneg (mul_nonneg (by norm_num) (rowAbsSum_nonneg ΛR)) hM0)
      unfold faceConst4
      linarith
    have h2 : (2 * rowAbsSum ΛR * M5 * Ls f + Cj * η0) * (hQ:ℝ) ^ 4
        ≤ faceConst4 ΛR M5 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right hmono (pow_nonneg (le_of_lt hhpos) 4)
    exact le_trans h1 h2
  have hDbound : ∀ f : Fin F,
      |Dpair f| ≤ faceConst4 ΛR M5 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 4 :=
    fun f => le_trans (hDface4 f) (hbound f)
  have hcons : Consistent (aH Λ ηs faces) uExact u_h (energyNorm faces ηs)
      (Real.sqrt (F : ℝ) * faceConst4 ΛR M5 Cj η0 (hQ:ℝ) / Real.sqrt ηmin) (hQ:ℝ) 4 := by
    intro v
    have h1 : |aH Λ ηs faces (uExact - u_h) v| = |defectPairing Dpair faces v| := by
      rw [hrow4 v]
    rw [h1]
    have h2 : |defectPairing Dpair faces v|
        ≤ (Real.sqrt (F : ℝ) * (faceConst4 ΛR M5 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 4)
              / Real.sqrt ηmin)
            * energyNorm faces ηs v :=
      abs_defectPairing_le_uniform Λ ηs faces hηs Dpair v
        (faceConst4 ΛR M5 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 4) ηmin hDbound hηmin
        (mul_nonneg (faceConst4_nonneg ΛR M5 Cj η0 (hQ:ℝ) hM0 hCj hη0 (le_of_lt hhpos))
          (pow_nonneg (le_of_lt hhpos) 4)) hηminpos
    have h3 : (Real.sqrt (F : ℝ) * (faceConst4 ΛR M5 Cj η0 (hQ:ℝ) * (hQ:ℝ) ^ 4)
          / Real.sqrt ηmin)
        = (Real.sqrt (F : ℝ) * faceConst4 ΛR M5 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
            * (hQ:ℝ) ^ 4 := by
      ring
    rw [h3] at h2
    exact h2
  have hCcons : 0 ≤ Real.sqrt (F : ℝ) * faceConst4 ΛR M5 Cj η0 (hQ:ℝ) / Real.sqrt ηmin :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (faceConst4_nonneg ΛR M5 Cj η0 (hQ:ℝ)
      hM0 hCj hη0 (le_of_lt hhpos))) (Real.sqrt_nonneg _)
  exact fvm_convergence_energy_eta_large Λ ηs C_grad faces hE hC hηs hgradCtrl hbig
    uExact u_h (Real.sqrt (F : ℝ) * faceConst4 ΛR M5 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
    (hQ:ℝ) 4 hCcons (le_of_lt hhpos) hcons

/-! ## 5. L² 提升例化（`l2_error_of_dual_k1` k=3/4，一步） + 端到端合成 -/

/-- **L² 提升例化（k=3）**：`henergy : energyNorm ≤ C_E·h³` ⇒ `L² ≤ (M·C_reg·C_app·C_E)·h⁴`。
    `l2_error_of_dual_k1` 直接例化 k=3。 -/
theorem l2_convergence_k3 {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (uExact u_h φ w₀ : Fin C → CellMom) (M C_reg C_app h C_E : ℝ)
    (hdual : DualProblem (aH Λ ηs faces) l2Inner (uExact - u_h) φ)
    (hdualreg : energyNorm faces ηs φ ≤ C_reg * l2Of (uExact - u_h))
    (happrox : energyNorm faces ηs (φ - w₀) ≤ C_app * h * energyNorm faces ηs φ)
    (horth : aH Λ ηs faces (uExact - u_h) w₀ = 0)
    (hB : ∀ v w : Fin C → CellMom,
      |aH Λ ηs faces v w| ≤ M * energyNorm faces ηs v * energyNorm faces ηs w)
    (henergy : energyNorm faces ηs (uExact - u_h) ≤ C_E * h ^ 3)
    (hM : 0 ≤ M) (hC : 0 ≤ C_reg) (hCa : 0 ≤ C_app) (hh : 0 ≤ h) (hCE : 0 ≤ C_E) :
    l2Of (uExact - u_h) ≤ ((M * C_reg * C_app) * C_E) * h ^ 4 :=
  l2_error_of_dual_k1 Λ ηs faces uExact u_h φ w₀ M C_reg C_app h C_E 3
    hdual hdualreg happrox horth hB henergy hM hC hCa hh hCE

/-- **L² 提升例化（k=4）**：`henergy : energyNorm ≤ C_E·h⁴` ⇒ `L² ≤ (M·C_reg·C_app·C_E)·h⁵`。 -/
theorem l2_convergence_k4 {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (uExact u_h φ w₀ : Fin C → CellMom) (M C_reg C_app h C_E : ℝ)
    (hdual : DualProblem (aH Λ ηs faces) l2Inner (uExact - u_h) φ)
    (hdualreg : energyNorm faces ηs φ ≤ C_reg * l2Of (uExact - u_h))
    (happrox : energyNorm faces ηs (φ - w₀) ≤ C_app * h * energyNorm faces ηs φ)
    (horth : aH Λ ηs faces (uExact - u_h) w₀ = 0)
    (hB : ∀ v w : Fin C → CellMom,
      |aH Λ ηs faces v w| ≤ M * energyNorm faces ηs v * energyNorm faces ηs w)
    (henergy : energyNorm faces ηs (uExact - u_h) ≤ C_E * h ^ 4)
    (hM : 0 ≤ M) (hC : 0 ≤ C_reg) (hCa : 0 ≤ C_app) (hh : 0 ≤ h) (hCE : 0 ≤ C_E) :
    l2Of (uExact - u_h) ≤ ((M * C_reg * C_app) * C_E) * h ^ 5 :=
  l2_error_of_dual_k1 Λ ηs faces uExact u_h φ w₀ M C_reg C_app h C_E 4
    hdual hdualreg happrox horth hB henergy hM hC hCa hh hCE

/-- **端到端合成（P3 全链）**：装配一致性 + 分析层 + 强制性 + 对偶提升
    ⇒ `L² ≤ (M·C_reg·C_app)·(√F·faceConst3/√ηmin/c)·h⁴`。 -/
theorem l2_end_to_end_k3 {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (C_grad : ℚ) (hE : 0 < F) (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin F, 0 < ηs f)
    (hbig : ∀ f : Fin F, 4 * C_grad < ηs f)
    (hgradCtrl : FaceGradCtrl)
    (uExact u_h : Fin C → CellMom)
    (Dpair : Fin F → ℝ)
    (ΛR : Fin 2 → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (cs Ns : Fin F → Fin 2 → ℝ) (Ls : Fin F → ℝ) (uJump : Fin F → ℝ)
    (M4 Cj η0 ηmin : ℝ) (hQ : ℚ)
    (hf : ContDiff ℝ 4 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 4 u x‖ ≤ M4)
    (hSR : ∀ f : Fin F, ShapeRegular (faces f).v hQ)
    (hQpos : 0 < hQ) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0)
    (hN : ∀ f : Fin F, absNormR (Ns f) ≤ Ls f)
    (hLh : ∀ f : Fin F, Ls f ≤ (hQ:ℝ))
    (hηle : ∀ f : Fin F, ((ηs f : ℚ) : ℝ) ≤ η0 / (hQ:ℝ))
    (hjump : ∀ f : Fin F, |uJump f| ≤ Cj * (hQ:ℝ) ^ 4)
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hηminpos : 0 < ηmin)
    (hrow3 : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hDface3 : ∀ f : Fin F,
      |Dpair f| ≤ |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
        (taylorGAvg3 u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
        (Ns f) (uJump f)|)
    (φ w₀ : Fin C → CellMom) (M C_reg C_app : ℝ)
    (hdual : DualProblem (aH Λ ηs faces) l2Inner (uExact - u_h) φ)
    (hdualreg : energyNorm faces ηs φ ≤ C_reg * l2Of (uExact - u_h))
    (happrox : energyNorm faces ηs (φ - w₀) ≤ C_app * (hQ:ℝ) * energyNorm faces ηs φ)
    (horth : aH Λ ηs faces (uExact - u_h) w₀ = 0)
    (hB : ∀ v w : Fin C → CellMom,
      |aH Λ ηs faces v w| ≤ M * energyNorm faces ηs v * energyNorm faces ηs w)
    (hMpos : 0 ≤ M) (hCreg : 0 ≤ C_reg) (hCapp : 0 ≤ C_app) :
    l2Of (uExact - u_h)
      ≤ ((M * C_reg * C_app)
          * ((Real.sqrt (F : ℝ) * faceConst3 ΛR M4 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
              / ((coerConst C_grad ηs hE : ℚ) : ℝ))) * (hQ:ℝ) ^ 4 := by
  have henergy := fvm_end_to_end_energy_k3 Λ ηs faces C_grad hE hC hηs hbig hgradCtrl
    uExact u_h Dpair ΛR u cs Ns Ls uJump M4 Cj η0 ηmin hQ
    hf hM hSR hQpos hCj hη0 hN hLh hηle hjump hηmin hηminpos hrow3 hDface3
  have hhpos : 0 < (hQ:ℝ) := by exact_mod_cast hQpos
  have hCE : 0 ≤ (Real.sqrt (F : ℝ) * faceConst3 ΛR M4 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
      / ((coerConst C_grad ηs hE : ℚ) : ℝ) := by
    have hcoepos : 0 < ((coerConst C_grad ηs hE : ℚ) : ℝ) :=
      hbridge_eta_large Λ ηs C_grad faces hE hC hηs hbig
    exact div_nonneg
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (faceConst3_nonneg ΛR M4 Cj η0 (hQ:ℝ)
          (le_trans (norm_nonneg _) (hM 0)) hCj hη0 (le_of_lt hhpos)))
        (Real.sqrt_nonneg _)) (le_of_lt hcoepos)
  exact l2_convergence_k3 Λ ηs faces uExact u_h φ w₀ M C_reg C_app (hQ:ℝ)
    ((Real.sqrt (F : ℝ) * faceConst3 ΛR M4 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
        / ((coerConst C_grad ηs hE : ℚ) : ℝ))
    hdual hdualreg happrox horth hB henergy hMpos hCreg hCapp (le_of_lt hhpos) hCE

/-- **端到端合成（P4 全链）**：⇒ `L² ≤ (M·C_reg·C_app)·(√F·faceConst4/√ηmin/c)·h⁵`。 -/
theorem l2_end_to_end_k4 {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (C_grad : ℚ) (hE : 0 < F) (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin F, 0 < ηs f)
    (hbig : ∀ f : Fin F, 4 * C_grad < ηs f)
    (hgradCtrl : FaceGradCtrl)
    (uExact u_h : Fin C → CellMom)
    (Dpair : Fin F → ℝ)
    (ΛR : Fin 2 → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (cs Ns : Fin F → Fin 2 → ℝ) (Ls : Fin F → ℝ) (uJump : Fin F → ℝ)
    (M5 Cj η0 ηmin : ℝ) (hQ : ℚ)
    (hf : ContDiff ℝ 5 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 5 u x‖ ≤ M5)
    (hSR : ∀ f : Fin F, ShapeRegular (faces f).v hQ)
    (hQpos : 0 < hQ) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0)
    (hN : ∀ f : Fin F, absNormR (Ns f) ≤ Ls f)
    (hLh : ∀ f : Fin F, Ls f ≤ (hQ:ℝ))
    (hηle : ∀ f : Fin F, ((ηs f : ℚ) : ℝ) ≤ η0 / (hQ:ℝ))
    (hjump : ∀ f : Fin F, |uJump f| ≤ Cj * (hQ:ℝ) ^ 5)
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hηminpos : 0 < ηmin)
    (hrow4 : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hDface4 : ∀ f : Fin F,
      |Dpair f| ≤ |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
        (taylorGAvg4 u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
        (Ns f) (uJump f)|)
    (φ w₀ : Fin C → CellMom) (M C_reg C_app : ℝ)
    (hdual : DualProblem (aH Λ ηs faces) l2Inner (uExact - u_h) φ)
    (hdualreg : energyNorm faces ηs φ ≤ C_reg * l2Of (uExact - u_h))
    (happrox : energyNorm faces ηs (φ - w₀) ≤ C_app * (hQ:ℝ) * energyNorm faces ηs φ)
    (horth : aH Λ ηs faces (uExact - u_h) w₀ = 0)
    (hB : ∀ v w : Fin C → CellMom,
      |aH Λ ηs faces v w| ≤ M * energyNorm faces ηs v * energyNorm faces ηs w)
    (hMpos : 0 ≤ M) (hCreg : 0 ≤ C_reg) (hCapp : 0 ≤ C_app) :
    l2Of (uExact - u_h)
      ≤ ((M * C_reg * C_app)
          * ((Real.sqrt (F : ℝ) * faceConst4 ΛR M5 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
              / ((coerConst C_grad ηs hE : ℚ) : ℝ))) * (hQ:ℝ) ^ 5 := by
  have henergy := fvm_end_to_end_energy_k4 Λ ηs faces C_grad hE hC hηs hbig hgradCtrl
    uExact u_h Dpair ΛR u cs Ns Ls uJump M5 Cj η0 ηmin hQ
    hf hM hSR hQpos hCj hη0 hN hLh hηle hjump hηmin hηminpos hrow4 hDface4
  have hhpos : 0 < (hQ:ℝ) := by exact_mod_cast hQpos
  have hCE : 0 ≤ (Real.sqrt (F : ℝ) * faceConst4 ΛR M5 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
      / ((coerConst C_grad ηs hE : ℚ) : ℝ) := by
    have hcoepos : 0 < ((coerConst C_grad ηs hE : ℚ) : ℝ) :=
      hbridge_eta_large Λ ηs C_grad faces hE hC hηs hbig
    exact div_nonneg
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (faceConst4_nonneg ΛR M5 Cj η0 (hQ:ℝ)
          (le_trans (norm_nonneg _) (hM 0)) hCj hη0 (le_of_lt hhpos)))
        (Real.sqrt_nonneg _)) (le_of_lt hcoepos)
  exact l2_convergence_k4 Λ ηs faces uExact u_h φ w₀ M C_reg C_app (hQ:ℝ)
    ((Real.sqrt (F : ℝ) * faceConst4 ΛR M5 Cj η0 (hQ:ℝ) / Real.sqrt ηmin)
        / ((coerConst C_grad ηs hE : ℚ) : ℝ))
    hdual hdualreg happrox horth hB henergy hMpos hCreg hCapp (le_of_lt hhpos) hCE

/-! ## 6. 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx -/

#print axioms HOFVM.EndToEndHighProbe.gradient_remainder_k4
#print axioms HOFVM.EndToEndHighProbe.taylor_gdef3_of_smooth
#print axioms HOFVM.EndToEndHighProbe.taylor_gdef4_of_smooth
#print axioms HOFVM.EndToEndHighProbe.face_defect_p3_of_L_le
#print axioms HOFVM.EndToEndHighProbe.face_defect_p4_of_L_le
#print axioms HOFVM.EndToEndHighProbe.faceConst3_nonneg
#print axioms HOFVM.EndToEndHighProbe.faceConst4_nonneg
#print axioms HOFVM.EndToEndHighProbe.reconR3_geom_bound
#print axioms HOFVM.EndToEndHighProbe.uJump3_le_two_bounds
#print axioms HOFVM.EndToEndHighProbe.reconR4_geom_bound
#print axioms HOFVM.EndToEndHighProbe.uJump4_le_two_bounds
#print axioms HOFVM.EndToEndHighProbe.fvm_end_to_end_energy_k3
#print axioms HOFVM.EndToEndHighProbe.fvm_end_to_end_energy_k4
#print axioms HOFVM.EndToEndHighProbe.l2_convergence_k3
#print axioms HOFVM.EndToEndHighProbe.l2_convergence_k4
#print axioms HOFVM.EndToEndHighProbe.l2_end_to_end_k3
#print axioms HOFVM.EndToEndHighProbe.l2_end_to_end_k4

end HOFVM.EndToEndHighProbe
