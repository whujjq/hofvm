/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
P3/P4 装配一致性例化探针（/tmp/assembly_high.lean）
=====================================================

任务：把 P3/P4 的局部面缺陷界接到全局单元残差界（hcell），即 P2 的
`hrow`/`hcell` 链（HOFVM/AssemblyConsistency.lean）的 P3/P4 例化。
只写本探针，不改 HOFVM/ 正式文件；0 error 0 sorry 后由主代理审后入库。

内容：
1. **泛型幂面缺陷界**（`face_defect_total_le` 的 p 阶泛化，P2 = p = 2）：
   `faceFluxDefectR_bound_of_parts_pow` → `face_defect_total_le_pow`
   （‖gAvg−g‖ ≤ M·h^p、|uJump| ≤ Cj·h^{p+1}、|N| ≤ L ⇒ ≤(2·rowAbsSum Λ·M+Cj·η0/L)·h^p·L）
   → `face_defect_pow_of_L_le`（L ≤ h ⇒ ≤(…)·h^{p+1}）。
2. **P3/P4 跳缺陷**（CellMomHigh 分量界例化）：两侧 `segment_recon_remainder3/4_le_of_geom`
   ⇒ |rK−rL| ≤ Cj3·h⁴ / Cj4·h⁵；η ≤ η0/h ⇒ η·[p] ≤ Cj3·η0·h³ / Cj4·η0·h⁴。
3. **P3/P4 面缺陷界**（DefectBoundsR 的 P3/P4 版）：
   |faceFluxDefectR3| ≤ (2·rowAbsSum Λ·M3+Cj3·η0/L)·h³·L、
   |faceFluxDefectR4| ≤ (2·rowAbsSum Λ·M4+Cj4·η0/L)·h⁴·L（分量界 → 端到端）。
4. **hrow3/hrow4**：`hrow_of_hrhs` 对 D 参数化 ⇒ P3/P4 零新证，
   只换 `D = faceDefectOf`（`faceFluxDefectR` 的 Pk 数据版）。
5. **hcell3/hcell4**：hrow + 面界 ⇒ |truncationResidual K| ≤ 2·M·C3·h⁴ / 2·M·C4·h⁵。
6. 收敛推论（`fvm_convergence_of_assembly` 例化，保守强制性口径）。

红灯断言：`lake env lean /tmp/assembly_high.lean` 退出 0 且无 sorry；
`#print axioms` 仅列标准三项公理。
-/
import HOFVM.DefectBoundsR
import HOFVM.CellMomHigh
import HOFVM.AssemblyConsistency

namespace AssemblyHighProbe

open HOFVM AssembleProbe AssemblyConsProbe Matrix


/-- **两部分合成（p 阶）**：梯度部分 + 跳跃部分各受 `C·h^p·L` 控制
⇒ 总面缺陷 ≤ `(Cg+Cj)·h^p·L`（`faceFluxDefectR_bound_of_parts` 的 p 阶泛化）。 -/
theorem faceFluxDefectR_bound_of_parts_pow {p : ℕ}
    (η : ℝ) (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g N : Fin 2 → ℝ) (uJump Cg Cj h L : ℝ)
    (hg : |fluxDefectGradR Λ gAvg g N| ≤ Cg * h ^ p * L)
    (hj : |fluxDefectJumpR η uJump| ≤ Cj * h ^ p * L) :
    |faceFluxDefectR η Λ gAvg g N uJump| ≤ (Cg + Cj) * h ^ p * L := by
  show |fluxDefectGradR Λ gAvg g N + fluxDefectJumpR η uJump| ≤ _
  have habs := abs_add_le (fluxDefectGradR Λ gAvg g N) (fluxDefectJumpR η uJump)
  have hkey : Cg * h ^ p * L + Cj * h ^ p * L = (Cg + Cj) * h ^ p * L := by ring
  exact habs.trans ((add_le_add hg hj).trans_eq hkey)

/-- **泛型幂面缺陷界**：`‖gAvg−g‖ ≤ M·h^p`（梯度缺陷）+ `|uJump| ≤ Cj·h^{p+1}`（重构跳跃）
+ `|N| ≤ L` + 罚参数 `η ≤ η0/h` ⇒

  |faceFluxDefectR| ≤ (2·rowAbsSum Λ·M + Cj·η0/L)·h^p·L。

梯度部分 = `dotR (matvecR Λ (g−gAvg)) N` ≤ 2·rowAbsSum Λ·M·h^p·L；
跳跃部分 = `η·uJump` ≤ (η0/h)·Cj·h^{p+1} = Cj·η0·h^p = (Cj·η0/L)·h^p·L。
`p = 2` 即 `HOFVM.face_defect_total_le`（P2 口径），p = 3/4 为 P3/P4 口径。 -/
theorem face_defect_total_le_pow {p : ℕ}
    (Λ : Fin 2 → Fin 2 → ℝ) (N g gAvg : Fin 2 → ℝ) (uJump η η0 M Cj h L : ℝ)
    (hgdef : ‖gAvg - g‖ ≤ M * h ^ p)
    (hjump : |uJump| ≤ Cj * h ^ (p + 1))
    (hN : absNormR N ≤ L) (hLpos : 0 < L)
    (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ M) (hh : 0 < h) :
    |faceFluxDefectR η Λ gAvg g N uJump| ≤
      (2 * rowAbsSum Λ * M + Cj * η0 / L) * h ^ p * L := by
  -- 梯度部分（与 `face_defect_total_le` 同型，h² → h^p）
  have hgrad : |fluxDefectGradR Λ gAvg g N| ≤ (2 * rowAbsSum Λ * M) * h ^ p * L := by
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
        ≤ (rowAbsSum Λ * (2 * (M * h ^ p))) * L := by
      have k1 : rowAbsSum Λ * (2 * ‖g - gAvg‖)
          ≤ rowAbsSum Λ * (2 * (M * h ^ p)) := by
        have : 2 * ‖g - gAvg‖ ≤ 2 * (M * h ^ p) := by
          rw [norm_sub_rev g gAvg]
          linarith [hgdef]
        exact mul_le_mul_of_nonneg_left this hr
      exact mul_le_mul k1 hN hnn
        (mul_nonneg hr (mul_nonneg (by norm_num)
          (mul_nonneg hM0 (pow_nonneg (le_of_lt hh) p))))
    have heq : (rowAbsSum Λ * (2 * (M * h ^ p))) * L
        = (2 * rowAbsSum Λ * M) * h ^ p * L := by ring
    exact le_trans hd1 ((s1.trans (s2.trans s3)).trans_eq heq)
  -- 跳跃部分：η·|uJump| ≤ (η0/h)·Cj·h^{p+1} = Cj·η0·h^p = (Cj·η0/L)·h^p·L
  have hjump' : |fluxDefectJumpR η uJump| ≤ (Cj * η0 / L) * h ^ p * L := by
    have h1 : |fluxDefectJumpR η uJump| = η * |uJump| := by
      unfold fluxDefectJumpR
      rw [abs_mul, abs_of_nonneg hηnn]
    have h2 : η * |uJump| ≤ (η0 / h) * (Cj * h ^ (p + 1)) :=
      mul_le_mul hη hjump (abs_nonneg _) (le_trans hηnn hη)
    have h3 : (η0 / h) * (Cj * h ^ (p + 1)) = Cj * η0 * h ^ p := by
      have hh0 : h ≠ 0 := ne_of_gt hh
      calc (η0 / h) * (Cj * h ^ (p + 1))
          = (η0 / h) * (Cj * (h ^ p * h)) := by rw [pow_succ]
        _ = ((η0 / h) * h) * (Cj * h ^ p) := by ring
        _ = η0 * (Cj * h ^ p) := by rw [div_mul_cancel₀ η0 hh0]
        _ = Cj * η0 * h ^ p := by ring
    have h4 : (Cj * η0 / L) * h ^ p * L = Cj * η0 * h ^ p := by
      have hL0' : L ≠ 0 := ne_of_gt hLpos
      calc (Cj * η0 / L) * h ^ p * L
          = (Cj * η0 / L) * L * h ^ p := by ring
        _ = Cj * η0 * h ^ p := by rw [div_mul_cancel₀ (Cj * η0) hL0']
    rw [h1]
    exact (h2.trans_eq h3).trans_eq h4.symm
  exact faceFluxDefectR_bound_of_parts_pow η Λ gAvg g N uJump
    (2 * rowAbsSum Λ * M) (Cj * η0 / L) h L hgrad hjump'

/-- **L ≤ h 幂提升**（`face_defect_cubic_of_L_le` 的 p 阶泛化）：
`h^p·L ≤ h^p·h = h^{p+1}` ⇒ `|faceFluxDefectR| ≤ (2·rowAbsSum Λ·M+Cj·η0/L)·h^{p+1}`。 -/
theorem face_defect_pow_of_L_le {p : ℕ}
    (Λ : Fin 2 → Fin 2 → ℝ) (N g gAvg : Fin 2 → ℝ) (uJump η η0 M Cj h L : ℝ)
    (hgdef : ‖gAvg - g‖ ≤ M * h ^ p)
    (hjump : |uJump| ≤ Cj * h ^ (p + 1))
    (hN : absNormR N ≤ L) (hLpos : 0 < L) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ M) (hhpos : 0 < h) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) (hLh : L ≤ h) :
    |faceFluxDefectR η Λ gAvg g N uJump| ≤
      (2 * rowAbsSum Λ * M + Cj * η0 / L) * h ^ (p + 1) := by
  have h1 := face_defect_total_le_pow Λ N g gAvg uJump η η0 M Cj h L
    hgdef hjump hN hLpos hη hηnn hM0 hhpos
  have hL2 : h ^ p * L ≤ h ^ (p + 1) := by
    have e : h ^ p * h = h ^ (p + 1) := (pow_succ h p).symm
    have := mul_le_mul_of_nonneg_left hLh (pow_nonneg (le_of_lt hhpos) p)
    rw [e] at this
    exact this
  have hconst : 0 ≤ 2 * rowAbsSum Λ * M + Cj * η0 / L := by
    have a1 : 0 ≤ rowAbsSum Λ := rowAbsSum_nonneg Λ
    have a2 : 0 ≤ Cj * η0 / L := div_nonneg (mul_nonneg hCj hη0) (le_of_lt hLpos)
    positivity
  have hstep : (2 * rowAbsSum Λ * M + Cj * η0 / L) * h ^ p * L
      ≤ (2 * rowAbsSum Λ * M + Cj * η0 / L) * h ^ (p + 1) := by
    have e : (2 * rowAbsSum Λ * M + Cj * η0 / L) * h ^ p * L
        = (2 * rowAbsSum Λ * M + Cj * η0 / L) * (h ^ p * L) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hL2 hconst
  exact h1.trans hstep

/-! ## 2. 两侧重构值差（通用小引理） -/

/-- 两侧各 `≤ C·h^p` ⇒ 差 `≤ 2·C·h^p`。 -/
theorem abs_sub_le_two_of_abs_le (rK rL C h : ℝ) {p : ℕ}
    (bK : |rK| ≤ C * h ^ p) (bL : |rL| ≤ C * h ^ p) :
    |rK - rL| ≤ 2 * C * h ^ p := by
  have hj : |rK - rL| ≤ |rK| + |rL| := abs_sub rK rL
  have t := add_le_add bK bL
  have e : C * h ^ p + C * h ^ p = 2 * C * h ^ p := by ring
  rw [e] at t
  exact hj.trans t

/-! ## 3. P3 跳缺陷（CellMomHigh 分量界 → η·[p]） -/

/-- **P3 两侧重构跳跃界**（分量界版）：两侧 P3 分量界
（δu≤Cu·h⁴、δm≤Cm·h³、δH≤CH·h²、δT≤CT·h）+ 几何缩放
⇒ `|rK − rL| ≤ 2·(Cu+4Cm+6CH+8CT)·h⁴`（Cj3 = 2·(Cu+4Cm+6CH+8CT)）。 -/
theorem jump_bound3_of_component_bounds
    (δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
     ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K : ℝ)
    (δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
     ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L : ℝ)
    (Cu Cm CH CT h : ℝ)
    (huK : |δuK| ≤ Cu * h ^ 4) (hmK0 : |δmK0| ≤ Cm * h ^ 3) (hmK1 : |δmK1| ≤ Cm * h ^ 3)
    (hxxK : |δhxxK| ≤ CH * h ^ 2) (hxyK : |δhxyK| ≤ CH * h ^ 2) (hyyK : |δhyyK| ≤ CH * h ^ 2)
    (ht30K : |δt30K| ≤ CT * h) (ht21K : |δt21K| ≤ CT * h) (ht12K : |δt12K| ≤ CT * h)
    (ht03K : |δt03K| ≤ CT * h)
    (huL : |δuL| ≤ Cu * h ^ 4) (hmL0 : |δmL0| ≤ Cm * h ^ 3) (hmL1 : |δmL1| ≤ Cm * h ^ 3)
    (hxxL : |δhxxL| ≤ CH * h ^ 2) (hxyL : |δhxyL| ≤ CH * h ^ 2) (hyyL : |δhyyL| ≤ CH * h ^ 2)
    (ht30L : |δt30L| ≤ CT * h) (ht21L : |δt21L| ≤ CT * h) (ht12L : |δt12L| ≤ CT * h)
    (ht03L : |δt03L| ≤ CT * h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hh : 0 ≤ h)
    (hξK : |ξ0K| + |ξ1K| ≤ h)
    (hsK : |s00K| + |s01K| + |s11K| + (|ξ0K| + |ξ1K|) * (|ξ0K| + |ξ1K|) ≤ h ^ 2)
    (hrK : |r30K| + |r21K| + |r12K| + |r03K| + (|ξ0K| + |ξ1K|) ^ 3 ≤ h ^ 3)
    (hξL : |ξ0L| + |ξ1L| ≤ h)
    (hsL : |s00L| + |s01L| + |s11L| + (|ξ0L| + |ξ1L|) * (|ξ0L| + |ξ1L|) ≤ h ^ 2)
    (hrL : |r30L| + |r21L| + |r12L| + |r03L| + (|ξ0L| + |ξ1L|) ^ 3 ≤ h ^ 3) :
    |reconR3 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
        ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
      - reconR3 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
        ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L|
      ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by
  have bK := segment_recon_remainder3_le_of_geom δuK δmK0 δmK1 δhxxK δhxyK δhyyK
    δt30K δt21K δt12K δt03K ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
    Cu Cm CH CT h huK hmK0 hmK1 hxxK hxyK hyyK ht30K ht21K ht12K ht03K
    hCu hCm hCH hCT hh hξK hsK hrK
  have bL := segment_recon_remainder3_le_of_geom δuL δmL0 δmL1 δhxxL δhxyL δhyyL
    δt30L δt21L δt12L δt03L ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L
    Cu Cm CH CT h huL hmL0 hmL1 hxxL hxyL hyyL ht30L ht21L ht12L ht03L
    hCu hCm hCH hCT hh hξL hsL hrL
  exact abs_sub_le_two_of_abs_le
    (reconR3 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
      ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K)
    (reconR3 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
      ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L)
    (Cu + 4 * Cm + 6 * CH + 8 * CT) h bK bL

/-- **P3 跳缺陷（η·[p] = (η0/h)·O(h⁴) = O(h³)）**：P3 分量界 + `η ≤ η0/h`
⇒ `|η·(rK − rL)| ≤ 2·(Cu+4Cm+6CH+8CT)·η0·h³`。 -/
theorem fluxDefectJumpR_P3_le_of_component_bounds
    (δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
     ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K : ℝ)
    (δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
     ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L : ℝ)
    (Cu Cm CH CT η η0 h : ℝ)
    (huK : |δuK| ≤ Cu * h ^ 4) (hmK0 : |δmK0| ≤ Cm * h ^ 3) (hmK1 : |δmK1| ≤ Cm * h ^ 3)
    (hxxK : |δhxxK| ≤ CH * h ^ 2) (hxyK : |δhxyK| ≤ CH * h ^ 2) (hyyK : |δhyyK| ≤ CH * h ^ 2)
    (ht30K : |δt30K| ≤ CT * h) (ht21K : |δt21K| ≤ CT * h) (ht12K : |δt12K| ≤ CT * h)
    (ht03K : |δt03K| ≤ CT * h)
    (huL : |δuL| ≤ Cu * h ^ 4) (hmL0 : |δmL0| ≤ Cm * h ^ 3) (hmL1 : |δmL1| ≤ Cm * h ^ 3)
    (hxxL : |δhxxL| ≤ CH * h ^ 2) (hxyL : |δhxyL| ≤ CH * h ^ 2) (hyyL : |δhyyL| ≤ CH * h ^ 2)
    (ht30L : |δt30L| ≤ CT * h) (ht21L : |δt21L| ≤ CT * h) (ht12L : |δt12L| ≤ CT * h)
    (ht03L : |δt03L| ≤ CT * h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT)
    (hη : η ≤ η0 / h) (hηnn : 0 ≤ η) (hh : 0 < h)
    (hξK : |ξ0K| + |ξ1K| ≤ h)
    (hsK : |s00K| + |s01K| + |s11K| + (|ξ0K| + |ξ1K|) * (|ξ0K| + |ξ1K|) ≤ h ^ 2)
    (hrK : |r30K| + |r21K| + |r12K| + |r03K| + (|ξ0K| + |ξ1K|) ^ 3 ≤ h ^ 3)
    (hξL : |ξ0L| + |ξ1L| ≤ h)
    (hsL : |s00L| + |s01L| + |s11L| + (|ξ0L| + |ξ1L|) * (|ξ0L| + |ξ1L|) ≤ h ^ 2)
    (hrL : |r30L| + |r21L| + |r12L| + |r03L| + (|ξ0L| + |ξ1L|) ^ 3 ≤ h ^ 3) :
    |fluxDefectJumpR η
        (reconR3 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
          ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
        - reconR3 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
          ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L)|
      ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * η0 * h ^ 3 := by
  have hj := jump_bound3_of_component_bounds δuK δmK0 δmK1 δhxxK δhxyK δhyyK
    δt30K δt21K δt12K δt03K ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
    δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
    ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L
    Cu Cm CH CT h huK hmK0 hmK1 hxxK hxyK hyyK ht30K ht21K ht12K ht03K
    huL hmL0 hmL1 hxxL hxyL hyyL ht30L ht21L ht12L ht03L
    hCu hCm hCH hCT (le_of_lt hh) hξK hsK hrK hξL hsL hrL
  set rK := reconR3 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
    ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K with hrKeq
  set rL := reconR3 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
    ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L with hrLeq
  have hηeq : |fluxDefectJumpR η (rK - rL)| = η * |rK - rL| := by
    unfold fluxDefectJumpR
    rw [abs_mul, abs_of_nonneg hηnn]
  have hbound : η * |rK - rL|
      ≤ (η0 / h) * (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4) :=
    mul_le_mul hη hj (abs_nonneg _) (le_trans hηnn hη)
  have heq : (η0 / h) * (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4)
      = 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * η0 * h ^ 3 := by
    have hh0 : h ≠ 0 := ne_of_gt hh
    calc (η0 / h) * (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4)
        = (η0 / h) * h * (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 3) := by ring
      _ = η0 * (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 3) := by
        rw [div_mul_cancel₀ η0 hh0]
      _ = 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * η0 * h ^ 3 := by ring
  rw [hrKeq, hrLeq, hηeq]
  exact hbound.trans_eq heq

/-- **P3 面缺陷界（DefectBoundsR 的 P3 版，分量界端到端）**：
P3 分量界（δu≤Cu·h⁴、δm≤Cm·h³、δH≤CH·h²、δT≤CT·h）+ 梯度缺陷界
`‖gAvg−g‖ ≤ M3·h³`（来源：TaylorGeneric `gradient_remainder_k3`，M3 = M/6）
+ 罚参数 `η ≤ η0/h` + `|N| ≤ L` ⇒

  |faceFluxDefectR3| ≤ (2·rowAbsSum Λ·M3 + 2·(Cu+4Cm+6CH+8CT)·η0/L)·h³·L。

梯度部分 O(h³)·L，跳缺陷 η·[p] = (η0/h)·O(h⁴) = O(h³)。 -/
theorem face_defect_P3_of_component_bounds
    (δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
     ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K : ℝ)
    (δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
     ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L : ℝ)
    (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g N : Fin 2 → ℝ) (Cu Cm CH CT η η0 M3 h L : ℝ)
    (hgdef : ‖gAvg - g‖ ≤ M3 * h ^ 3)
    (hN : absNormR N ≤ L) (hLpos : 0 < L) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hM3 : 0 ≤ M3)
    (hh : 0 < h)
    (huK : |δuK| ≤ Cu * h ^ 4) (hmK0 : |δmK0| ≤ Cm * h ^ 3) (hmK1 : |δmK1| ≤ Cm * h ^ 3)
    (hxxK : |δhxxK| ≤ CH * h ^ 2) (hxyK : |δhxyK| ≤ CH * h ^ 2) (hyyK : |δhyyK| ≤ CH * h ^ 2)
    (ht30K : |δt30K| ≤ CT * h) (ht21K : |δt21K| ≤ CT * h) (ht12K : |δt12K| ≤ CT * h)
    (ht03K : |δt03K| ≤ CT * h)
    (huL : |δuL| ≤ Cu * h ^ 4) (hmL0 : |δmL0| ≤ Cm * h ^ 3) (hmL1 : |δmL1| ≤ Cm * h ^ 3)
    (hxxL : |δhxxL| ≤ CH * h ^ 2) (hxyL : |δhxyL| ≤ CH * h ^ 2) (hyyL : |δhyyL| ≤ CH * h ^ 2)
    (ht30L : |δt30L| ≤ CT * h) (ht21L : |δt21L| ≤ CT * h) (ht12L : |δt12L| ≤ CT * h)
    (ht03L : |δt03L| ≤ CT * h)
    (hξK : |ξ0K| + |ξ1K| ≤ h)
    (hsK : |s00K| + |s01K| + |s11K| + (|ξ0K| + |ξ1K|) * (|ξ0K| + |ξ1K|) ≤ h ^ 2)
    (hrK : |r30K| + |r21K| + |r12K| + |r03K| + (|ξ0K| + |ξ1K|) ^ 3 ≤ h ^ 3)
    (hξL : |ξ0L| + |ξ1L| ≤ h)
    (hsL : |s00L| + |s01L| + |s11L| + (|ξ0L| + |ξ1L|) * (|ξ0L| + |ξ1L|) ≤ h ^ 2)
    (hrL : |r30L| + |r21L| + |r12L| + |r03L| + (|ξ0L| + |ξ1L|) ^ 3 ≤ h ^ 3) :
    |faceFluxDefectR η Λ gAvg g N
        (reconR3 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
          ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
        - reconR3 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
          ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L)|
      ≤ (2 * rowAbsSum Λ * M3 + 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * η0 / L) * h ^ 3 * L := by
  have hj := jump_bound3_of_component_bounds δuK δmK0 δmK1 δhxxK δhxyK δhyyK
    δt30K δt21K δt12K δt03K ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
    δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
    ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L
    Cu Cm CH CT h huK hmK0 hmK1 hxxK hxyK hyyK ht30K ht21K ht12K ht03K
    huL hmL0 hmL1 hxxL hxyL hyyL ht30L ht21L ht12L ht03L
    hCu hCm hCH hCT (le_of_lt hh) hξK hsK hrK hξL hsL hrL
  exact face_defect_total_le_pow (p := 3) Λ N g gAvg
    (reconR3 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
      ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
    - reconR3 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
      ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L)
    η η0 M3 (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT)) h L
    hgdef hj hN hLpos hη hηnn hM3 hh

/-! ## 4. P4 跳缺陷与面缺陷界（同型，O(h⁵)/O(h⁴)） -/

/-- **P4 两侧重构跳跃界**：P4 分量界（δu≤Cu·h⁵、δm≤Cm·h⁴、δH≤CH·h³、
δT≤CT·h²、δQ≤CQ·h）⇒ `|rK − rL| ≤ 2·(Cu+4Cm+6CH+8CT+16CQ)·h⁵`。 -/
theorem jump_bound4_of_component_bounds
    (δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
     δq40K δq31K δq22K δq13K δq04K
     ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
     w40K w31K w22K w13K w04K : ℝ)
    (δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
     δq40L δq31L δq22L δq13L δq04L
     ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L
     w40L w31L w22L w13L w04L : ℝ)
    (Cu Cm CH CT CQ h : ℝ)
    (huK : |δuK| ≤ Cu * h ^ 5) (hmK0 : |δmK0| ≤ Cm * h ^ 4) (hmK1 : |δmK1| ≤ Cm * h ^ 4)
    (hxxK : |δhxxK| ≤ CH * h ^ 3) (hxyK : |δhxyK| ≤ CH * h ^ 3) (hyyK : |δhyyK| ≤ CH * h ^ 3)
    (ht30K : |δt30K| ≤ CT * h ^ 2) (ht21K : |δt21K| ≤ CT * h ^ 2)
    (ht12K : |δt12K| ≤ CT * h ^ 2) (ht03K : |δt03K| ≤ CT * h ^ 2)
    (hq40K : |δq40K| ≤ CQ * h) (hq31K : |δq31K| ≤ CQ * h) (hq22K : |δq22K| ≤ CQ * h)
    (hq13K : |δq13K| ≤ CQ * h) (hq04K : |δq04K| ≤ CQ * h)
    (huL : |δuL| ≤ Cu * h ^ 5) (hmL0 : |δmL0| ≤ Cm * h ^ 4) (hmL1 : |δmL1| ≤ Cm * h ^ 4)
    (hxxL : |δhxxL| ≤ CH * h ^ 3) (hxyL : |δhxyL| ≤ CH * h ^ 3) (hyyL : |δhyyL| ≤ CH * h ^ 3)
    (ht30L : |δt30L| ≤ CT * h ^ 2) (ht21L : |δt21L| ≤ CT * h ^ 2)
    (ht12L : |δt12L| ≤ CT * h ^ 2) (ht03L : |δt03L| ≤ CT * h ^ 2)
    (hq40L : |δq40L| ≤ CQ * h) (hq31L : |δq31L| ≤ CQ * h) (hq22L : |δq22L| ≤ CQ * h)
    (hq13L : |δq13L| ≤ CQ * h) (hq04L : |δq04L| ≤ CQ * h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hh : 0 ≤ h)
    (hξK : |ξ0K| + |ξ1K| ≤ h)
    (hsK : |s00K| + |s01K| + |s11K| + (|ξ0K| + |ξ1K|) * (|ξ0K| + |ξ1K|) ≤ h ^ 2)
    (hrK : |r30K| + |r21K| + |r12K| + |r03K| + (|ξ0K| + |ξ1K|) ^ 3 ≤ h ^ 3)
    (hwK : |w40K| + |w31K| + |w22K| + |w13K| + |w04K| + (|ξ0K| + |ξ1K|) ^ 4 ≤ h ^ 4)
    (hξL : |ξ0L| + |ξ1L| ≤ h)
    (hsL : |s00L| + |s01L| + |s11L| + (|ξ0L| + |ξ1L|) * (|ξ0L| + |ξ1L|) ≤ h ^ 2)
    (hrL : |r30L| + |r21L| + |r12L| + |r03L| + (|ξ0L| + |ξ1L|) ^ 3 ≤ h ^ 3)
    (hwL : |w40L| + |w31L| + |w22L| + |w13L| + |w04L| + (|ξ0L| + |ξ1L|) ^ 4 ≤ h ^ 4) :
    |reconR4 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
        δq40K δq31K δq22K δq13K δq04K
        ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
        w40K w31K w22K w13K w04K
      - reconR4 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
        δq40L δq31L δq22L δq13L δq04L
        ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L
        w40L w31L w22L w13L w04L|
      ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by
  have bK := segment_recon_remainder4_le_of_geom δuK δmK0 δmK1 δhxxK δhxyK δhyyK
    δt30K δt21K δt12K δt03K δq40K δq31K δq22K δq13K δq04K
    ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
    w40K w31K w22K w13K w04K
    Cu Cm CH CT CQ h huK hmK0 hmK1 hxxK hxyK hyyK ht30K ht21K ht12K ht03K
    hq40K hq31K hq22K hq13K hq04K
    hCu hCm hCH hCT hCQ hh hξK hsK hrK hwK
  have bL := segment_recon_remainder4_le_of_geom δuL δmL0 δmL1 δhxxL δhxyL δhyyL
    δt30L δt21L δt12L δt03L δq40L δq31L δq22L δq13L δq04L
    ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L
    w40L w31L w22L w13L w04L
    Cu Cm CH CT CQ h huL hmL0 hmL1 hxxL hxyL hyyL ht30L ht21L ht12L ht03L
    hq40L hq31L hq22L hq13L hq04L
    hCu hCm hCH hCT hCQ hh hξL hsL hrL hwL
  exact abs_sub_le_two_of_abs_le
    (reconR4 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
      δq40K δq31K δq22K δq13K δq04K
      ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K w40K w31K w22K w13K w04K)
    (reconR4 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
      δq40L δq31L δq22L δq13L δq04L
      ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L w40L w31L w22L w13L w04L)
    (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) h bK bL

/-- **P4 跳缺陷（η·[p] = (η0/h)·O(h⁵) = O(h⁴)）**：
`|η·(rK − rL)| ≤ 2·(Cu+4Cm+6CH+8CT+16CQ)·η0·h⁴`。 -/
theorem fluxDefectJumpR_P4_le_of_component_bounds
    (δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
     δq40K δq31K δq22K δq13K δq04K
     ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
     w40K w31K w22K w13K w04K : ℝ)
    (δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
     δq40L δq31L δq22L δq13L δq04L
     ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L
     w40L w31L w22L w13L w04L : ℝ)
    (Cu Cm CH CT CQ η η0 h : ℝ)
    (huK : |δuK| ≤ Cu * h ^ 5) (hmK0 : |δmK0| ≤ Cm * h ^ 4) (hmK1 : |δmK1| ≤ Cm * h ^ 4)
    (hxxK : |δhxxK| ≤ CH * h ^ 3) (hxyK : |δhxyK| ≤ CH * h ^ 3) (hyyK : |δhyyK| ≤ CH * h ^ 3)
    (ht30K : |δt30K| ≤ CT * h ^ 2) (ht21K : |δt21K| ≤ CT * h ^ 2)
    (ht12K : |δt12K| ≤ CT * h ^ 2) (ht03K : |δt03K| ≤ CT * h ^ 2)
    (hq40K : |δq40K| ≤ CQ * h) (hq31K : |δq31K| ≤ CQ * h) (hq22K : |δq22K| ≤ CQ * h)
    (hq13K : |δq13K| ≤ CQ * h) (hq04K : |δq04K| ≤ CQ * h)
    (huL : |δuL| ≤ Cu * h ^ 5) (hmL0 : |δmL0| ≤ Cm * h ^ 4) (hmL1 : |δmL1| ≤ Cm * h ^ 4)
    (hxxL : |δhxxL| ≤ CH * h ^ 3) (hxyL : |δhxyL| ≤ CH * h ^ 3) (hyyL : |δhyyL| ≤ CH * h ^ 3)
    (ht30L : |δt30L| ≤ CT * h ^ 2) (ht21L : |δt21L| ≤ CT * h ^ 2)
    (ht12L : |δt12L| ≤ CT * h ^ 2) (ht03L : |δt03L| ≤ CT * h ^ 2)
    (hq40L : |δq40L| ≤ CQ * h) (hq31L : |δq31L| ≤ CQ * h) (hq22L : |δq22L| ≤ CQ * h)
    (hq13L : |δq13L| ≤ CQ * h) (hq04L : |δq04L| ≤ CQ * h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hη : η ≤ η0 / h) (hηnn : 0 ≤ η) (hh : 0 < h)
    (hξK : |ξ0K| + |ξ1K| ≤ h)
    (hsK : |s00K| + |s01K| + |s11K| + (|ξ0K| + |ξ1K|) * (|ξ0K| + |ξ1K|) ≤ h ^ 2)
    (hrK : |r30K| + |r21K| + |r12K| + |r03K| + (|ξ0K| + |ξ1K|) ^ 3 ≤ h ^ 3)
    (hwK : |w40K| + |w31K| + |w22K| + |w13K| + |w04K| + (|ξ0K| + |ξ1K|) ^ 4 ≤ h ^ 4)
    (hξL : |ξ0L| + |ξ1L| ≤ h)
    (hsL : |s00L| + |s01L| + |s11L| + (|ξ0L| + |ξ1L|) * (|ξ0L| + |ξ1L|) ≤ h ^ 2)
    (hrL : |r30L| + |r21L| + |r12L| + |r03L| + (|ξ0L| + |ξ1L|) ^ 3 ≤ h ^ 3)
    (hwL : |w40L| + |w31L| + |w22L| + |w13L| + |w04L| + (|ξ0L| + |ξ1L|) ^ 4 ≤ h ^ 4) :
    |fluxDefectJumpR η
        (reconR4 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
          δq40K δq31K δq22K δq13K δq04K
          ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
          w40K w31K w22K w13K w04K
        - reconR4 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
          δq40L δq31L δq22L δq13L δq04L
          ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L
          w40L w31L w22L w13L w04L)|
      ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * η0 * h ^ 4 := by
  have hj := jump_bound4_of_component_bounds δuK δmK0 δmK1 δhxxK δhxyK δhyyK
    δt30K δt21K δt12K δt03K δq40K δq31K δq22K δq13K δq04K
    ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K w40K w31K w22K w13K w04K
    δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
    δq40L δq31L δq22L δq13L δq04L
    ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L w40L w31L w22L w13L w04L
    Cu Cm CH CT CQ h huK hmK0 hmK1 hxxK hxyK hyyK ht30K ht21K ht12K ht03K
    hq40K hq31K hq22K hq13K hq04K
    huL hmL0 hmL1 hxxL hxyL hyyL ht30L ht21L ht12L ht03L
    hq40L hq31L hq22L hq13L hq04L
    hCu hCm hCH hCT hCQ (le_of_lt hh) hξK hsK hrK hwK hξL hsL hrL hwL
  set rK := reconR4 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
    δq40K δq31K δq22K δq13K δq04K
    ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K w40K w31K w22K w13K w04K with hrKeq
  set rL := reconR4 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
    δq40L δq31L δq22L δq13L δq04L
    ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L w40L w31L w22L w13L w04L with hrLeq
  have hηeq : |fluxDefectJumpR η (rK - rL)| = η * |rK - rL| := by
    unfold fluxDefectJumpR
    rw [abs_mul, abs_of_nonneg hηnn]
  have hbound : η * |rK - rL|
      ≤ (η0 / h) * (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5) :=
    mul_le_mul hη hj (abs_nonneg _) (le_trans hηnn hη)
  have heq : (η0 / h) * (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5)
      = 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * η0 * h ^ 4 := by
    have hh0 : h ≠ 0 := ne_of_gt hh
    calc (η0 / h) * (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5)
        = (η0 / h) * h
            * (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 4) := by ring
      _ = η0 * (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 4) := by
        rw [div_mul_cancel₀ η0 hh0]
      _ = 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * η0 * h ^ 4 := by ring
  rw [hrKeq, hrLeq, hηeq]
  exact hbound.trans_eq heq

/-- **P4 面缺陷界（DefectBoundsR 的 P4 版，分量界端到端）**：
P4 分量界 + `‖gAvg−g‖ ≤ M4·h⁴` + `η ≤ η0/h` + `|N| ≤ L` ⇒

  |faceFluxDefectR4| ≤ (2·rowAbsSum Λ·M4 + 2·(Cu+4Cm+6CH+8CT+16CQ)·η0/L)·h⁴·L。 -/
theorem face_defect_P4_of_component_bounds
    (δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
     δq40K δq31K δq22K δq13K δq04K
     ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
     w40K w31K w22K w13K w04K : ℝ)
    (δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
     δq40L δq31L δq22L δq13L δq04L
     ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L
     w40L w31L w22L w13L w04L : ℝ)
    (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g N : Fin 2 → ℝ)
    (Cu Cm CH CT CQ η η0 M4 h L : ℝ)
    (hgdef : ‖gAvg - g‖ ≤ M4 * h ^ 4)
    (hN : absNormR N ≤ L) (hLpos : 0 < L) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hM4 : 0 ≤ M4) (hh : 0 < h)
    (huK : |δuK| ≤ Cu * h ^ 5) (hmK0 : |δmK0| ≤ Cm * h ^ 4) (hmK1 : |δmK1| ≤ Cm * h ^ 4)
    (hxxK : |δhxxK| ≤ CH * h ^ 3) (hxyK : |δhxyK| ≤ CH * h ^ 3) (hyyK : |δhyyK| ≤ CH * h ^ 3)
    (ht30K : |δt30K| ≤ CT * h ^ 2) (ht21K : |δt21K| ≤ CT * h ^ 2)
    (ht12K : |δt12K| ≤ CT * h ^ 2) (ht03K : |δt03K| ≤ CT * h ^ 2)
    (hq40K : |δq40K| ≤ CQ * h) (hq31K : |δq31K| ≤ CQ * h) (hq22K : |δq22K| ≤ CQ * h)
    (hq13K : |δq13K| ≤ CQ * h) (hq04K : |δq04K| ≤ CQ * h)
    (huL : |δuL| ≤ Cu * h ^ 5) (hmL0 : |δmL0| ≤ Cm * h ^ 4) (hmL1 : |δmL1| ≤ Cm * h ^ 4)
    (hxxL : |δhxxL| ≤ CH * h ^ 3) (hxyL : |δhxyL| ≤ CH * h ^ 3) (hyyL : |δhyyL| ≤ CH * h ^ 3)
    (ht30L : |δt30L| ≤ CT * h ^ 2) (ht21L : |δt21L| ≤ CT * h ^ 2)
    (ht12L : |δt12L| ≤ CT * h ^ 2) (ht03L : |δt03L| ≤ CT * h ^ 2)
    (hq40L : |δq40L| ≤ CQ * h) (hq31L : |δq31L| ≤ CQ * h) (hq22L : |δq22L| ≤ CQ * h)
    (hq13L : |δq13L| ≤ CQ * h) (hq04L : |δq04L| ≤ CQ * h)
    (hξK : |ξ0K| + |ξ1K| ≤ h)
    (hsK : |s00K| + |s01K| + |s11K| + (|ξ0K| + |ξ1K|) * (|ξ0K| + |ξ1K|) ≤ h ^ 2)
    (hrK : |r30K| + |r21K| + |r12K| + |r03K| + (|ξ0K| + |ξ1K|) ^ 3 ≤ h ^ 3)
    (hwK : |w40K| + |w31K| + |w22K| + |w13K| + |w04K| + (|ξ0K| + |ξ1K|) ^ 4 ≤ h ^ 4)
    (hξL : |ξ0L| + |ξ1L| ≤ h)
    (hsL : |s00L| + |s01L| + |s11L| + (|ξ0L| + |ξ1L|) * (|ξ0L| + |ξ1L|) ≤ h ^ 2)
    (hrL : |r30L| + |r21L| + |r12L| + |r03L| + (|ξ0L| + |ξ1L|) ^ 3 ≤ h ^ 3)
    (hwL : |w40L| + |w31L| + |w22L| + |w13L| + |w04L| + (|ξ0L| + |ξ1L|) ^ 4 ≤ h ^ 4) :
    |faceFluxDefectR η Λ gAvg g N
        (reconR4 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
          δq40K δq31K δq22K δq13K δq04K
          ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K
          w40K w31K w22K w13K w04K
        - reconR4 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
          δq40L δq31L δq22L δq13L δq04L
          ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L
          w40L w31L w22L w13L w04L)|
      ≤ (2 * rowAbsSum Λ * M4 + 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * η0 / L)
          * h ^ 4 * L := by
  have hj := jump_bound4_of_component_bounds δuK δmK0 δmK1 δhxxK δhxyK δhyyK
    δt30K δt21K δt12K δt03K δq40K δq31K δq22K δq13K δq04K
    ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K w40K w31K w22K w13K w04K
    δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
    δq40L δq31L δq22L δq13L δq04L
    ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L w40L w31L w22L w13L w04L
    Cu Cm CH CT CQ h huK hmK0 hmK1 hxxK hxyK hyyK ht30K ht21K ht12K ht03K
    hq40K hq31K hq22K hq13K hq04K
    huL hmL0 hmL1 hxxL hxyL hyyL ht30L ht21L ht12L ht03L
    hq40L hq31L hq22L hq13L hq04L
    hCu hCm hCH hCT hCQ (le_of_lt hh) hξK hsK hrK hwK hξL hsL hrL hwL
  exact face_defect_total_le_pow (p := 4) Λ N g gAvg
    (reconR4 δuK δmK0 δmK1 δhxxK δhxyK δhyyK δt30K δt21K δt12K δt03K
      δq40K δq31K δq22K δq13K δq04K
      ξ0K ξ1K s00K s01K s11K r30K r21K r12K r03K w40K w31K w22K w13K w04K
    - reconR4 δuL δmL0 δmL1 δhxxL δhxyL δhyyL δt30L δt21L δt12L δt03L
      δq40L δq31L δq22L δq13L δq04L
      ξ0L ξ1L s00L s01L s11L r30L r21L r12L r03L w40L w31L w22L w13L w04L)
    η η0 M4 (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ)) h L
    hgdef hj hN hLpos hη hηnn hM4 hh

/-! ## 5. hrow3/hrow4：`hrow_of_hrhs` 的 P3/P4 例化（D 参数化 ⇒ 零新证） -/

/-- Pk 数据版面缺陷函数：`D K L = faceFluxDefectR η Λ (gAvg K L) (g K L) (Nf K L) (uJump K L)`。
`faceFluxDefectR` 泛函对 P2/P3/P4 通用，阶信息全在输入界里（分量界/梯度缺陷界）。 -/
def faceDefectOf {C : ℕ} (η : ℝ) (Λ : Fin 2 → Fin 2 → ℝ)
    (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ) (uJump : Fin C → Fin C → ℝ) :
    Fin C → Fin C → ℝ :=
  fun K L => faceFluxDefectR η Λ (gAvg K L) (g K L) (Nf K L) (uJump K L)

/-- **hrow3 例化**：装配行分解 `hrowSplit3` + 精确平衡 `hrhs3`
⇒ `truncationResidual K = directedDefectSum left right (faceDefectOf …) K`。
`hrow_of_hrhs` 对 D 类型参数化（`directedDefectSum`/`faceContrib` 亦然），
故 P3 版零新证，只换 `D := faceDefectOf`。 -/
theorem hrow3_of_hrhs {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (left right : Fin M → Fin C)
    (η : ℝ) (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ)
    (uJump : Fin C → Fin C → ℝ) (exactSum : Fin C → ℝ)
    (hrowSplit : ∀ K : Fin C, (A *ᵥ uExact) K
      = exactSum K + directedDefectSum left right (faceDefectOf η Λ gAvg g Nf uJump) K)
    (hrhs : ∀ K : Fin C, rhs K = exactSum K) :
    ∀ K : Fin C, truncationResidual A uExact rhs K
      = directedDefectSum left right (faceDefectOf η Λ gAvg g Nf uJump) K :=
  hrow_of_hrhs A uExact rhs left right (faceDefectOf η Λ gAvg g Nf uJump) exactSum
    hrowSplit hrhs

/-- **hrow4 例化**：与 `hrow3_of_hrhs` 同型（同一 D 泛函，P4 数据），
P2 的 `hrow_of_hrhs` 直接覆盖。 -/
theorem hrow4_of_hrhs {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (left right : Fin M → Fin C)
    (η : ℝ) (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ)
    (uJump : Fin C → Fin C → ℝ) (exactSum : Fin C → ℝ)
    (hrowSplit : ∀ K : Fin C, (A *ᵥ uExact) K
      = exactSum K + directedDefectSum left right (faceDefectOf η Λ gAvg g Nf uJump) K)
    (hrhs : ∀ K : Fin C, rhs K = exactSum K) :
    ∀ K : Fin C, truncationResidual A uExact rhs K
      = directedDefectSum left right (faceDefectOf η Λ gAvg g Nf uJump) K :=
  hrow_of_hrhs A uExact rhs left right (faceDefectOf η Λ gAvg g Nf uJump) exactSum
    hrowSplit hrhs

/-! ## 6. hcell3/hcell4：面缺陷界 + hrow ⇒ 单元残差界 -/

/-- **hface3（面界打包，P3）**：`|D K L| = |faceFluxDefectR …| ≤ C3·h⁴`（Lb 上界 + Lb ≤ h），
C3 = 2·rowAbsSum Λ·M3 + Cj3·η0/Lb（Cj3 = 2·(Cu+4Cm+6CH+8CT)，见
`jump_bound3_of_component_bounds`）。镜像 `hface_of_faceFluxDefectR`。 -/
theorem hface3_of_faceFluxDefectR {C : ℕ} (D : Fin C → Fin C → ℝ)
    (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ)
    (uJump : Fin C → Fin C → ℝ) (η η0 M3 Cj3 h Lb : ℝ)
    (hD : ∀ K L, D K L = faceFluxDefectR η Λ (gAvg K L) (g K L) (Nf K L) (uJump K L))
    (hgdef : ∀ K L, ‖gAvg K L - g K L‖ ≤ M3 * h ^ 3)
    (hjump : ∀ K L, |uJump K L| ≤ Cj3 * h ^ 4)
    (hN : ∀ K L, absNormR (Nf K L) ≤ Lb) (hLpos : 0 < Lb) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ M3) (hhpos : 0 < h) (hCj : 0 ≤ Cj3) (hη0 : 0 ≤ η0) (hLb : Lb ≤ h) :
    ∀ K L : Fin C, |D K L| ≤ (2 * rowAbsSum Λ * M3 + Cj3 * η0 / Lb) * h ^ 4 := by
  intro K L
  rw [hD K L]
  exact face_defect_pow_of_L_le (p := 3) Λ (Nf K L) (g K L) (gAvg K L) (uJump K L)
    η η0 M3 Cj3 h Lb (hgdef K L) (hjump K L) (hN K L) hLpos hη hηnn hM0 hhpos hCj hη0 hLb

/-- **hcell3 例化（端到端）**：hrow3 + hface3 ⇒
`|truncationResidual K| ≤ 2·M·C3·h⁴`，C3 = 2·rowAbsSum Λ·M3 + Cj3·η0/Lb。 -/
theorem hcell3_of_faceFluxDefectR {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (left right : Fin M → Fin C)
    (η : ℝ) (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ)
    (uJump : Fin C → Fin C → ℝ) (exactSum : Fin C → ℝ) (η0 M3 Cj3 h Lb : ℝ)
    (hrowSplit : ∀ K : Fin C, (A *ᵥ uExact) K
      = exactSum K + directedDefectSum left right (faceDefectOf η Λ gAvg g Nf uJump) K)
    (hrhs : ∀ K : Fin C, rhs K = exactSum K)
    (hgdef : ∀ K L, ‖gAvg K L - g K L‖ ≤ M3 * h ^ 3)
    (hjump : ∀ K L, |uJump K L| ≤ Cj3 * h ^ 4)
    (hN : ∀ K L, absNormR (Nf K L) ≤ Lb) (hLpos : 0 < Lb) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ M3) (hhpos : 0 < h) (hCj : 0 ≤ Cj3) (hη0 : 0 ≤ η0) (hLb : Lb ≤ h) :
    ∀ K : Fin C, |truncationResidual A uExact rhs K|
      ≤ 2 * (M : ℝ) * (2 * rowAbsSum Λ * M3 + Cj3 * η0 / Lb) * h ^ 4 :=
  fun K => cell_residual_le_of_face_bounds A uExact rhs left right
    (faceDefectOf η Λ gAvg g Nf uJump)
    (hrow3_of_hrhs A uExact rhs left right η Λ gAvg g Nf uJump exactSum hrowSplit hrhs)
    (2 * rowAbsSum Λ * M3 + Cj3 * η0 / Lb) h 3
    (hface3_of_faceFluxDefectR (faceDefectOf η Λ gAvg g Nf uJump) Λ gAvg g Nf uJump
      η η0 M3 Cj3 h Lb (fun _ _ => rfl) hgdef hjump hN hLpos hη hηnn hM0 hhpos hCj hη0 hLb)
    K

/-- **hface4（面界打包，P4）**：`|D K L| ≤ C4·h⁵`，C4 = 2·rowAbsSum Λ·M4 + Cj4·η0/Lb
（Cj4 = 2·(Cu+4Cm+6CH+8CT+16CQ)）。 -/
theorem hface4_of_faceFluxDefectR {C : ℕ} (D : Fin C → Fin C → ℝ)
    (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ)
    (uJump : Fin C → Fin C → ℝ) (η η0 M4 Cj4 h Lb : ℝ)
    (hD : ∀ K L, D K L = faceFluxDefectR η Λ (gAvg K L) (g K L) (Nf K L) (uJump K L))
    (hgdef : ∀ K L, ‖gAvg K L - g K L‖ ≤ M4 * h ^ 4)
    (hjump : ∀ K L, |uJump K L| ≤ Cj4 * h ^ 5)
    (hN : ∀ K L, absNormR (Nf K L) ≤ Lb) (hLpos : 0 < Lb) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ M4) (hhpos : 0 < h) (hCj : 0 ≤ Cj4) (hη0 : 0 ≤ η0) (hLb : Lb ≤ h) :
    ∀ K L : Fin C, |D K L| ≤ (2 * rowAbsSum Λ * M4 + Cj4 * η0 / Lb) * h ^ 5 := by
  intro K L
  rw [hD K L]
  exact face_defect_pow_of_L_le (p := 4) Λ (Nf K L) (g K L) (gAvg K L) (uJump K L)
    η η0 M4 Cj4 h Lb (hgdef K L) (hjump K L) (hN K L) hLpos hη hηnn hM0 hhpos hCj hη0 hLb

/-- **hcell4 例化（端到端）**：hrow4 + hface4 ⇒
`|truncationResidual K| ≤ 2·M·C4·h⁵`，C4 = 2·rowAbsSum Λ·M4 + Cj4·η0/Lb。 -/
theorem hcell4_of_faceFluxDefectR {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (left right : Fin M → Fin C)
    (η : ℝ) (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ)
    (uJump : Fin C → Fin C → ℝ) (exactSum : Fin C → ℝ) (η0 M4 Cj4 h Lb : ℝ)
    (hrowSplit : ∀ K : Fin C, (A *ᵥ uExact) K
      = exactSum K + directedDefectSum left right (faceDefectOf η Λ gAvg g Nf uJump) K)
    (hrhs : ∀ K : Fin C, rhs K = exactSum K)
    (hgdef : ∀ K L, ‖gAvg K L - g K L‖ ≤ M4 * h ^ 4)
    (hjump : ∀ K L, |uJump K L| ≤ Cj4 * h ^ 5)
    (hN : ∀ K L, absNormR (Nf K L) ≤ Lb) (hLpos : 0 < Lb) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ M4) (hhpos : 0 < h) (hCj : 0 ≤ Cj4) (hη0 : 0 ≤ η0) (hLb : Lb ≤ h) :
    ∀ K : Fin C, |truncationResidual A uExact rhs K|
      ≤ 2 * (M : ℝ) * (2 * rowAbsSum Λ * M4 + Cj4 * η0 / Lb) * h ^ 5 :=
  fun K => cell_residual_le_of_face_bounds A uExact rhs left right
    (faceDefectOf η Λ gAvg g Nf uJump)
    (hrow4_of_hrhs A uExact rhs left right η Λ gAvg g Nf uJump exactSum hrowSplit hrhs)
    (2 * rowAbsSum Λ * M4 + Cj4 * η0 / Lb) h 4
    (hface4_of_faceFluxDefectR (faceDefectOf η Λ gAvg g Nf uJump) Λ gAvg g Nf uJump
      η η0 M4 Cj4 h Lb (fun _ _ => rfl) hgdef hjump hN hLpos hη hηnn hM0 hhpos hCj hη0 hLb)
    K

/-! ## 7. 收敛推论（`fvm_convergence_of_assembly` 例化，保守强制性口径） -/

/-- **P3 条件收敛**：hcell3 + 强制性 + 网格基数 ⇒
`‖uExact − u_h‖ ≤ (c1·2·M·C3/c)·h²`（sup 范数，k−1 = 3−1 阶）。 -/
theorem fvm_convergence_P3 {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hsol : A *ᵥ u_h = rhs)
    (left right : Fin M → Fin C)
    (η : ℝ) (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ)
    (uJump : Fin C → Fin C → ℝ) (exactSum : Fin C → ℝ) (η0 M3 Cj3 c c1 h Lb : ℝ)
    (hrowSplit : ∀ K : Fin C, (A *ᵥ uExact) K
      = exactSum K + directedDefectSum left right (faceDefectOf η Λ gAvg g Nf uJump) K)
    (hrhs : ∀ K : Fin C, rhs K = exactSum K)
    (hcoer : Coercive (fun v w => dotProduct (A *ᵥ v) w) (fun v => ‖v‖) c)
    (hc : 0 < c) (hcard : (C : ℝ) * h ^ 2 ≤ c1) (hhpos : 0 < h)
    (hCface : 0 ≤ 2 * rowAbsSum Λ * M3 + Cj3 * η0 / Lb)
    (hgdef : ∀ K L, ‖gAvg K L - g K L‖ ≤ M3 * h ^ 3)
    (hjump : ∀ K L, |uJump K L| ≤ Cj3 * h ^ 4)
    (hN : ∀ K L, absNormR (Nf K L) ≤ Lb) (hLpos : 0 < Lb) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ M3) (hCj : 0 ≤ Cj3) (hη0 : 0 ≤ η0) (hLb : Lb ≤ h) :
    ‖uExact - u_h‖
      ≤ (c1 * (2 * (M : ℝ) * (2 * rowAbsSum Λ * M3 + Cj3 * η0 / Lb)) / c) * h ^ 2 :=
  fvm_convergence_of_assembly A uExact u_h rhs hsol left right
    (faceDefectOf η Λ gAvg g Nf uJump) exactSum hrowSplit hrhs
    c c1 (2 * rowAbsSum Λ * M3 + Cj3 * η0 / Lb) h 3
    hcoer hc hcard hhpos hCface (by norm_num)
    (hface3_of_faceFluxDefectR (faceDefectOf η Λ gAvg g Nf uJump) Λ gAvg g Nf uJump
      η η0 M3 Cj3 h Lb (fun _ _ => rfl) hgdef hjump hN hLpos hη hηnn hM0 hhpos hCj hη0 hLb)

/-- **P4 条件收敛**：hcell4 + 强制性 + 网格基数 ⇒
`‖uExact − u_h‖ ≤ (c1·2·M·C4/c)·h³`（k−1 = 4−1 阶）。 -/
theorem fvm_convergence_P4 {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hsol : A *ᵥ u_h = rhs)
    (left right : Fin M → Fin C)
    (η : ℝ) (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ)
    (uJump : Fin C → Fin C → ℝ) (exactSum : Fin C → ℝ) (η0 M4 Cj4 c c1 h Lb : ℝ)
    (hrowSplit : ∀ K : Fin C, (A *ᵥ uExact) K
      = exactSum K + directedDefectSum left right (faceDefectOf η Λ gAvg g Nf uJump) K)
    (hrhs : ∀ K : Fin C, rhs K = exactSum K)
    (hcoer : Coercive (fun v w => dotProduct (A *ᵥ v) w) (fun v => ‖v‖) c)
    (hc : 0 < c) (hcard : (C : ℝ) * h ^ 2 ≤ c1) (hhpos : 0 < h)
    (hCface : 0 ≤ 2 * rowAbsSum Λ * M4 + Cj4 * η0 / Lb)
    (hgdef : ∀ K L, ‖gAvg K L - g K L‖ ≤ M4 * h ^ 4)
    (hjump : ∀ K L, |uJump K L| ≤ Cj4 * h ^ 5)
    (hN : ∀ K L, absNormR (Nf K L) ≤ Lb) (hLpos : 0 < Lb) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ M4) (hCj : 0 ≤ Cj4) (hη0 : 0 ≤ η0) (hLb : Lb ≤ h) :
    ‖uExact - u_h‖
      ≤ (c1 * (2 * (M : ℝ) * (2 * rowAbsSum Λ * M4 + Cj4 * η0 / Lb)) / c) * h ^ 3 :=
  fvm_convergence_of_assembly A uExact u_h rhs hsol left right
    (faceDefectOf η Λ gAvg g Nf uJump) exactSum hrowSplit hrhs
    c c1 (2 * rowAbsSum Λ * M4 + Cj4 * η0 / Lb) h 4
    hcoer hc hcard hhpos hCface (by norm_num)
    (hface4_of_faceFluxDefectR (faceDefectOf η Λ gAvg g Nf uJump) Λ gAvg g Nf uJump
      η η0 M4 Cj4 h Lb (fun _ _ => rfl) hgdef hjump hN hLpos hη hηnn hM0 hhpos hCj hη0 hLb)

end AssemblyHighProbe

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms AssemblyHighProbe.faceFluxDefectR_bound_of_parts_pow
#print axioms AssemblyHighProbe.face_defect_total_le_pow
#print axioms AssemblyHighProbe.face_defect_pow_of_L_le
#print axioms AssemblyHighProbe.abs_sub_le_two_of_abs_le
#print axioms AssemblyHighProbe.jump_bound3_of_component_bounds
#print axioms AssemblyHighProbe.fluxDefectJumpR_P3_le_of_component_bounds
#print axioms AssemblyHighProbe.face_defect_P3_of_component_bounds
#print axioms AssemblyHighProbe.jump_bound4_of_component_bounds
#print axioms AssemblyHighProbe.fluxDefectJumpR_P4_le_of_component_bounds
#print axioms AssemblyHighProbe.face_defect_P4_of_component_bounds
#print axioms AssemblyHighProbe.hrow3_of_hrhs
#print axioms AssemblyHighProbe.hrow4_of_hrhs
#print axioms AssemblyHighProbe.hface3_of_faceFluxDefectR
#print axioms AssemblyHighProbe.hcell3_of_faceFluxDefectR
#print axioms AssemblyHighProbe.hface4_of_faceFluxDefectR
#print axioms AssemblyHighProbe.hcell4_of_faceFluxDefectR
#print axioms AssemblyHighProbe.fvm_convergence_P3
#print axioms AssemblyHighProbe.fvm_convergence_P4
