/-
G1 hjump 接线探针（/tmp/g1_hjump.lean）
=====================================

任务：证「LS 恢复精度 ⇒ |uJump| ≤ Cj·h⁴」的**接线定理**（G1 缺口）。
只写 /tmp，不改 HOFVM/。

侦察校正（与任务简报的差异，如实记录）：
* 简报称 `reconR3/4_geom_bound` + `uJump3/4_le_two_bounds`「从未被建出来」——
  实际 **HOFVM/EndToEndHigh.lean §2b（行 313–410）已有抽象标量版**：
  `reconR3/4_geom_bound`（= CellMomHigh `segment_recon_remainder3/4_le_of_geom`
  直接例化）与 `uJump3/4_le_two_bounds`（假设 `hU : uJump = RK - RL` 的三角不等式）。
* 因此 G1 真正的断点是**具体 uJump 定义层**：全库没有任何定理
  ① 把 uJump 定义成两重构多项式在共享面中点之差（`uJumpOf3`）；
  ② 产生 `uJumpOf3 = RK − RL` 这个等式（EndToEndHigh 版只假设它）；
  ③ 把单侧 RK 与 CellMomHigh 分量残余 `reconR3 δ…` 钉死（残余分解）。
  本探针补这三层，然后组装主定理。

内容（namespace HOFVM.JumpBounds；2026-12-09 由探针 /tmp/g1_hjump.lean 入库，G1 接线）：
1. **定义层**：`uJumpOf3`/`uJumpOf4`（共享面中点处两重构多项式之差，ℚ→ℝ cast）、
   `recErr3`/`recErr4`（单侧重构误差 = 重构值 − 参考值 u*）、
   `Comp3R`/`Comp4R`（ℝ 残余分量十/十五元组）+ `eval3`/`eval4`（残余代入
   `reconR3/4`，几何量 = `xiAvg/sigmaAvg/tauAvg` 于面中点，口径对齐
   `reconR3_cast`）+ `ofMomDiff`（矩差残余）+ `Scaled`（分量界束）+ `geom3/4Bound`。
2. **跳桥**：`uJump3_le_two_bounds`（具体版：`|uJumpOf3| ≤ |recErr3 K| + |recErr3 L|`，
   证 uJumpOf3 = recErrK − recErrL，即产生 EndToEndHigh 所假设的 `hU`）；
   `recErr3_eq_reconR3`（残余分解：recErr = reconR3 δ…，经 `reconR3_cast`
   镜像保真 + ring）。
3. **geom 例化**：`reconR3_geom_bound`/`reconR4_geom_bound` —— 分量界 +
   几何界 ⇒ |reconR3| ≤ (Cu+4Cm+6CH+8CT)·h⁴（CellMomHigh 缝合定理一行例化，不重证）。
4. **主定理**：`hjump3_of_component_bounds`（两胞分量界 + 残余分解 + 几何假设
   ⇒ |uJumpOf3| ≤ 2·(Cu+4Cm+6CH+8CT)·h⁴）；`hjump3_of_mom_residuals`（参考矩
   口径推论，hdec 由 cast 机器 discharge，仅剩参考矩面中点一致性 hstar）；
   `hjump3_binder_of_component_bounds`（Fin F 面族，结论形状
   `∀ f, |uJumpOf3 …| ≤ Cj * (hQ:ℝ) ^ 4`，与 `fvm_end_to_end_energy_k3` 的
   `hjump` binder 逐字对齐）。P4 全套同型（h⁵，多 δQ 组，Cj 多 +16CQ）。

红灯断言：`lake env lean /tmp/g1_hjump.lean` 退出 0、0 sorry；
`#print axioms` 对每个定理仅 [propext, Classical.choice, Quot.sound]；
变异测试：主定理常数 8CT→7CT 必须报红（见报告）。

编译：cd /Users/jage/AI/hofvm && lake env lean /tmp/g1_hjump.lean
-/
import HOFVM.CellMomHigh

namespace HOFVM.JumpBounds

open HOFVM CMath

/-! ## 1. 定义层：具体 uJump / 单侧误差 / 残余分量组 -/

/-- **具体值跳（P3）**：共享面中点 `mid` 处两胞重构多项式之差（ℚ→ℝ cast）。
    `fvm_end_to_end_energy_k3` 的 binder 变量 `uJump : Fin F → ℝ` 应当被
    例化为它（对每张面的两邻胞）。 -/
def uJumpOf3 (dK dL : CellMom3) {nK nL : ℕ} (vK : Fin nK → Pt) (vL : Fin nL → Pt)
    (mid : Pt) : ℝ :=
  (reconstructAvg3 dK vK mid : ℝ) - (reconstructAvg3 dL vL mid : ℝ)

/-- **具体值跳（P4）**：同 `uJumpOf3`，用 `reconstructAvg4`。 -/
def uJumpOf4 (dK dL : CellMom4) {nK nL : ℕ} (vK : Fin nK → Pt) (vL : Fin nL → Pt)
    (mid : Pt) : ℝ :=
  (reconstructAvg4 dK vK mid : ℝ) - (reconstructAvg4 dL vL mid : ℝ)

/-- 单侧重构误差（P3）：`mid` 处重构值 − 参考值 `ustar`（ustar = 真解在 mid
    的值，或参考矩重构值——见 `recErr3_eq_reconR3` 与 `hjump3_of_mom_residuals`）。 -/
def recErr3 (d : CellMom3) {n : ℕ} (v : Fin n → Pt) (mid : Pt) (ustar : ℝ) : ℝ :=
  (reconstructAvg3 d v mid : ℝ) - ustar

/-- 单侧重构误差（P4）。 -/
def recErr4 (d : CellMom4) {n : ℕ} (v : Fin n → Pt) (mid : Pt) (ustar : ℝ) : ℝ :=
  (reconstructAvg4 d v mid : ℝ) - ustar

/-- P3 残余分量十元组（ℝ）：δu/δm(2)/δH(3)/δT(4)。 -/
structure Comp3R where
  du : ℝ
  dm0 : ℝ
  dm1 : ℝ
  dhxx : ℝ
  dhxy : ℝ
  dhyy : ℝ
  dt30 : ℝ
  dt21 : ℝ
  dt12 : ℝ
  dt03 : ℝ

/-- P4 残余分量十五元组（ℝ）：P3 + δQ(5)。 -/
structure Comp4R where
  du : ℝ
  dm0 : ℝ
  dm1 : ℝ
  dhxx : ℝ
  dhxy : ℝ
  dhyy : ℝ
  dt30 : ℝ
  dt21 : ℝ
  dt12 : ℝ
  dt03 : ℝ
  dq40 : ℝ
  dq31 : ℝ
  dq22 : ℝ
  dq13 : ℝ
  dq04 : ℝ

/-- 残余分量代入 `reconR3`（几何 = `xiAvg/sigmaAvg/tauAvg` 于面中点；
    参数顺序逐字对齐 `HOFVM.reconR3_cast`）。 -/
noncomputable def Comp3R.eval3 (c : Comp3R) {n : ℕ} (v : Fin n → Pt) (mid : Pt) : ℝ :=
  reconR3 c.du c.dm0 c.dm1 c.dhxx c.dhxy c.dhyy c.dt30 c.dt21 c.dt12 c.dt03
    (xiAvg v mid 0 : ℝ) (xiAvg v mid 1 : ℝ)
    (sigmaAvg v 0 0 : ℝ) (sigmaAvg v 0 1 : ℝ) (sigmaAvg v 1 1 : ℝ)
    (tauAvg v 3 0 : ℝ) (tauAvg v 2 1 : ℝ) (tauAvg v 1 2 : ℝ) (tauAvg v 0 3 : ℝ)

/-- 残余分量代入 `reconR4`（参数顺序对齐 `HOFVM.reconR4_cast`）。 -/
noncomputable def Comp4R.eval4 (c : Comp4R) {n : ℕ} (v : Fin n → Pt) (mid : Pt) : ℝ :=
  reconR4 c.du c.dm0 c.dm1 c.dhxx c.dhxy c.dhyy c.dt30 c.dt21 c.dt12 c.dt03
    c.dq40 c.dq31 c.dq22 c.dq13 c.dq04
    (xiAvg v mid 0 : ℝ) (xiAvg v mid 1 : ℝ)
    (sigmaAvg v 0 0 : ℝ) (sigmaAvg v 0 1 : ℝ) (sigmaAvg v 1 1 : ℝ)
    (tauAvg v 3 0 : ℝ) (tauAvg v 2 1 : ℝ) (tauAvg v 1 2 : ℝ) (tauAvg v 0 3 : ℝ)
    (tauAvg v 4 0 : ℝ) (tauAvg v 3 1 : ℝ) (tauAvg v 2 2 : ℝ) (tauAvg v 1 3 : ℝ)
    (tauAvg v 0 4 : ℝ)

/-- 矩差残余（P3）：恢复矩 − 参考矩（分量差，ℚ 差 cast 到 ℝ）。 -/
def Comp3R.ofMomDiff (d dStar : CellMom3) : Comp3R where
  du := ((d.u - dStar.u : ℚ) : ℝ)
  dm0 := ((d.m 0 - dStar.m 0 : ℚ) : ℝ)
  dm1 := ((d.m 1 - dStar.m 1 : ℚ) : ℝ)
  dhxx := ((d.H.hxx - dStar.H.hxx : ℚ) : ℝ)
  dhxy := ((d.H.hxy - dStar.H.hxy : ℚ) : ℝ)
  dhyy := ((d.H.hyy - dStar.H.hyy : ℚ) : ℝ)
  dt30 := ((d.T.t30 - dStar.T.t30 : ℚ) : ℝ)
  dt21 := ((d.T.t21 - dStar.T.t21 : ℚ) : ℝ)
  dt12 := ((d.T.t12 - dStar.T.t12 : ℚ) : ℝ)
  dt03 := ((d.T.t03 - dStar.T.t03 : ℚ) : ℝ)

/-- 矩差残余（P4）。 -/
def Comp4R.ofMomDiff (d dStar : CellMom4) : Comp4R where
  du := ((d.u - dStar.u : ℚ) : ℝ)
  dm0 := ((d.m 0 - dStar.m 0 : ℚ) : ℝ)
  dm1 := ((d.m 1 - dStar.m 1 : ℚ) : ℝ)
  dhxx := ((d.H.hxx - dStar.H.hxx : ℚ) : ℝ)
  dhxy := ((d.H.hxy - dStar.H.hxy : ℚ) : ℝ)
  dhyy := ((d.H.hyy - dStar.H.hyy : ℚ) : ℝ)
  dt30 := ((d.T.t30 - dStar.T.t30 : ℚ) : ℝ)
  dt21 := ((d.T.t21 - dStar.T.t21 : ℚ) : ℝ)
  dt12 := ((d.T.t12 - dStar.T.t12 : ℚ) : ℝ)
  dt03 := ((d.T.t03 - dStar.T.t03 : ℚ) : ℝ)
  dq40 := ((d.Q.q40 - dStar.Q.q40 : ℚ) : ℝ)
  dq31 := ((d.Q.q31 - dStar.Q.q31 : ℚ) : ℝ)
  dq22 := ((d.Q.q22 - dStar.Q.q22 : ℚ) : ℝ)
  dq13 := ((d.Q.q13 - dStar.Q.q13 : ℚ) : ℝ)
  dq04 := ((d.Q.q04 - dStar.Q.q04 : ℚ) : ℝ)

/-- P3 分量界束（口径 = CellMomHigh `segment_recon_remainder3_le_fixed` 的
    各阶分离界）：|δu|≤Cu·h⁴、|δm|≤Cm·h³、|δH|≤CH·h²、|δT|≤CT·h。 -/
def Comp3R.Scaled (c : Comp3R) (Cu Cm CH CT h : ℝ) : Prop :=
  |c.du| ≤ Cu * h ^ 4
  ∧ |c.dm0| ≤ Cm * h ^ 3 ∧ |c.dm1| ≤ Cm * h ^ 3
  ∧ |c.dhxx| ≤ CH * h ^ 2 ∧ |c.dhxy| ≤ CH * h ^ 2 ∧ |c.dhyy| ≤ CH * h ^ 2
  ∧ |c.dt30| ≤ CT * h ∧ |c.dt21| ≤ CT * h ∧ |c.dt12| ≤ CT * h ∧ |c.dt03| ≤ CT * h

/-- P4 分量界束：|δu|≤Cu·h⁵、|δm|≤Cm·h⁴、|δH|≤CH·h³、|δT|≤CT·h²、|δQ|≤CQ·h。 -/
def Comp4R.Scaled (c : Comp4R) (Cu Cm CH CT CQ h : ℝ) : Prop :=
  |c.du| ≤ Cu * h ^ 5
  ∧ |c.dm0| ≤ Cm * h ^ 4 ∧ |c.dm1| ≤ Cm * h ^ 4
  ∧ |c.dhxx| ≤ CH * h ^ 3 ∧ |c.dhxy| ≤ CH * h ^ 3 ∧ |c.dhyy| ≤ CH * h ^ 3
  ∧ |c.dt30| ≤ CT * h ^ 2 ∧ |c.dt21| ≤ CT * h ^ 2
  ∧ |c.dt12| ≤ CT * h ^ 2 ∧ |c.dt03| ≤ CT * h ^ 2
  ∧ |c.dq40| ≤ CQ * h ∧ |c.dq31| ≤ CQ * h ∧ |c.dq22| ≤ CQ * h
  ∧ |c.dq13| ≤ CQ * h ∧ |c.dq04| ≤ CQ * h

/-- P3 几何界束（面中点口径，逐字对齐 `segment_recon_remainder3_le_of_geom`
    的 hξ/hs/hr）：|ξ|≤h、|Σ|+|ξ|²≤h²、|R|+|ξ|³≤h³。 -/
def geom3Bound {n : ℕ} (v : Fin n → Pt) (mid : Pt) (h : ℝ) : Prop :=
  |(xiAvg v mid 0 : ℝ)| + |(xiAvg v mid 1 : ℝ)| ≤ h
  ∧ (|(sigmaAvg v 0 0 : ℝ)| + |(sigmaAvg v 0 1 : ℝ)| + |(sigmaAvg v 1 1 : ℝ)|
      + (|(xiAvg v mid 0 : ℝ)| + |(xiAvg v mid 1 : ℝ)|)
        * (|(xiAvg v mid 0 : ℝ)| + |(xiAvg v mid 1 : ℝ)|)) ≤ h ^ 2
  ∧ (|(tauAvg v 3 0 : ℝ)| + |(tauAvg v 2 1 : ℝ)| + |(tauAvg v 1 2 : ℝ)|
      + |(tauAvg v 0 3 : ℝ)|
      + (|(xiAvg v mid 0 : ℝ)| + |(xiAvg v mid 1 : ℝ)|) ^ 3) ≤ h ^ 3

/-- P4 几何界束：P3 三条 + |W|+|ξ|⁴≤h⁴（对齐 `segment_recon_remainder4_le_of_geom`
    的 hw）。 -/
def geom4Bound {n : ℕ} (v : Fin n → Pt) (mid : Pt) (h : ℝ) : Prop :=
  geom3Bound v mid h
  ∧ (|(tauAvg v 4 0 : ℝ)| + |(tauAvg v 3 1 : ℝ)| + |(tauAvg v 2 2 : ℝ)|
      + |(tauAvg v 1 3 : ℝ)| + |(tauAvg v 0 4 : ℝ)|
      + (|(xiAvg v mid 0 : ℝ)| + |(xiAvg v mid 1 : ℝ)|) ^ 4) ≤ h ^ 4

/-! ## 2. 跳桥：具体 uJump = 两单侧误差之差 + 残余分解 -/

/-- **具体跳桥（P3）**：`uJumpOf3 = recErr3 K − recErr3 L`（任意公共参考 u*），
    即产生 EndToEndHigh `uJump3_le_two_bounds` 所假设的 `hU : uJump = RK - RL`。 -/
theorem uJump3_eq_recErr3_sub (dK dL : CellMom3) {nK nL : ℕ}
    (vK : Fin nK → Pt) (vL : Fin nL → Pt) (mid : Pt) (ustar : ℝ) :
    uJumpOf3 dK dL vK vL mid
      = recErr3 dK vK mid ustar - recErr3 dL vL mid ustar := by
  unfold uJumpOf3 recErr3
  ring

/-- **三角跳桥（P3）**：`|uJumpOf3| ≤ |reconR3 K| + |reconR3 L|` 的前置形
    `|uJumpOf3| ≤ |recErr3 K| + |recErr3 L|`（|a−b| ≤ |a|+|b|）。 -/
theorem uJump3_le_two_bounds (dK dL : CellMom3) {nK nL : ℕ}
    (vK : Fin nK → Pt) (vL : Fin nL → Pt) (mid : Pt) (ustar : ℝ) :
    |uJumpOf3 dK dL vK vL mid|
      ≤ |recErr3 dK vK mid ustar| + |recErr3 dL vL mid ustar| := by
  have h := uJump3_eq_recErr3_sub dK dL vK vL mid ustar
  rw [h]
  exact abs_sub _ _

/-- **具体跳桥（P4）**。 -/
theorem uJump4_eq_recErr4_sub (dK dL : CellMom4) {nK nL : ℕ}
    (vK : Fin nK → Pt) (vL : Fin nL → Pt) (mid : Pt) (ustar : ℝ) :
    uJumpOf4 dK dL vK vL mid
      = recErr4 dK vK mid ustar - recErr4 dL vL mid ustar := by
  unfold uJumpOf4 recErr4
  ring

/-- **三角跳桥（P4）**。 -/
theorem uJump4_le_two_bounds (dK dL : CellMom4) {nK nL : ℕ}
    (vK : Fin nK → Pt) (vL : Fin nL → Pt) (mid : Pt) (ustar : ℝ) :
    |uJumpOf4 dK dL vK vL mid|
      ≤ |recErr4 dK vK mid ustar| + |recErr4 dL vL mid ustar| := by
  have h := uJump4_eq_recErr4_sub dK dL vK vL mid ustar
  rw [h]
  exact abs_sub _ _

/-- **残余分解（P3）**：单侧误差 = 残余分量代入 `reconR3`（ustar = 参考矩
    在同几何下的重构值）。证法：`reconR3_cast` 镜像保真（两侧）+ ring。
    这是「恢复矩 − 参考矩」的分量残余与重构误差之间的代数恒等式。 -/
theorem recErr3_eq_reconR3 (d dStar : CellMom3) {n : ℕ} (v : Fin n → Pt) (mid : Pt) :
    recErr3 d v mid ((reconstructAvg3 dStar v mid : ℚ) : ℝ)
      = Comp3R.eval3 (Comp3R.ofMomDiff d dStar) v mid := by
  have hk := reconR3_cast d v mid
  have hl := reconR3_cast dStar v mid
  unfold recErr3
  rw [← hk, ← hl]
  simp only [Comp3R.eval3, Comp3R.ofMomDiff]
  unfold reconR3
  push_cast
  ring

/-- **残余分解（P4）**：同型，经 `reconR4_cast`。 -/
theorem recErr4_eq_reconR4 (d dStar : CellMom4) {n : ℕ} (v : Fin n → Pt) (mid : Pt) :
    recErr4 d v mid ((reconstructAvg4 dStar v mid : ℚ) : ℝ)
      = Comp4R.eval4 (Comp4R.ofMomDiff d dStar) v mid := by
  have hk := reconR4_cast d v mid
  have hl := reconR4_cast dStar v mid
  unfold recErr4
  rw [← hk, ← hl]
  simp only [Comp4R.eval4, Comp4R.ofMomDiff]
  unfold reconR4
  push_cast
  ring

/-! ## 3. geom 例化：分量界 + 几何界 ⇒ |reconR3| ≤ (Cu+4Cm+6CH+8CT)·h⁴ -

CellMomHigh 缝合定理的一行例化（不重证；EndToEndHigh §2b 同名定理即此形）。 -/

/-- **单侧 P3 重构残余界**：分量界 |δu|≤Cu·h⁴、|δm|≤Cm·h³、|δH|≤CH·h²、
    |δT|≤CT·h + 几何界 ⇒ |reconR3| ≤ (Cu+4Cm+6CH+8CT)·h⁴。 -/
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

/-- **单侧 P4 重构残余界**：|reconR4| ≤ (Cu+4Cm+6CH+8CT+16CQ)·h⁵。 -/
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

/-! ## 4. 主定理：分量界 ⇒ |uJump| ≤ Cj·h⁴（P3）/ Cj·h⁵（P4） -/

/-- **G1 主定理（P3）**：两胞分量界 + 残余分解 + 面中点几何界
    ⇒ `|uJumpOf3 dK dL vK vL mid| ≤ 2·(Cu+4Cm+6CH+8CT)·h⁴`。
    Cj := 2·(Cu+4Cm+6CH+8CT) 为两胞单侧界之和（设计注释 Cj 公式逐字一致）。
    形状即 `fvm_end_to_end_energy_k3` 的 `hjump : |uJump f| ≤ Cj * (hQ:ℝ) ^ 4`。 -/
theorem hjump3_of_component_bounds
    (dK dL : CellMom3) {nK nL : ℕ} (vK : Fin nK → Pt) (vL : Fin nL → Pt) (mid : Pt)
    (ustar : ℝ) (Cu Cm CH CT h : ℝ) (rK rL : Comp3R)
    (hdecK : recErr3 dK vK mid ustar = Comp3R.eval3 rK vK mid)
    (hdecL : recErr3 dL vL mid ustar = Comp3R.eval3 rL vL mid)
    (hbK : Comp3R.Scaled rK Cu Cm CH CT h)
    (hbL : Comp3R.Scaled rL Cu Cm CH CT h)
    (hgK : geom3Bound vK mid h) (hgL : geom3Bound vL mid h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hh : 0 ≤ h) :
    |uJumpOf3 dK dL vK vL mid| ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by
  rcases hbK with ⟨huK, hm0K, hm1K, hxxK, hxyK, hyyK, ht30K, ht21K, ht12K, ht03K⟩
  rcases hbL with ⟨huL, hm0L, hm1L, hxxL, hxyL, hyyL, ht30L, ht21L, ht12L, ht03L⟩
  rcases hgK with ⟨hξK, hsK, hrK⟩
  rcases hgL with ⟨hξL, hsL, hrL⟩
  have hgbK : |Comp3R.eval3 rK vK mid| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by
    unfold Comp3R.eval3
    exact reconR3_geom_bound rK.du rK.dm0 rK.dm1 rK.dhxx rK.dhxy rK.dhyy
      rK.dt30 rK.dt21 rK.dt12 rK.dt03
      (xiAvg vK mid 0 : ℝ) (xiAvg vK mid 1 : ℝ)
      (sigmaAvg vK 0 0 : ℝ) (sigmaAvg vK 0 1 : ℝ) (sigmaAvg vK 1 1 : ℝ)
      (tauAvg vK 3 0 : ℝ) (tauAvg vK 2 1 : ℝ) (tauAvg vK 1 2 : ℝ) (tauAvg vK 0 3 : ℝ)
      Cu Cm CH CT h huK hm0K hm1K hxxK hxyK hyyK ht30K ht21K ht12K ht03K
      hCu hCm hCH hCT hh hξK hsK hrK
  have hgbL : |Comp3R.eval3 rL vL mid| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by
    unfold Comp3R.eval3
    exact reconR3_geom_bound rL.du rL.dm0 rL.dm1 rL.dhxx rL.dhxy rL.dhyy
      rL.dt30 rL.dt21 rL.dt12 rL.dt03
      (xiAvg vL mid 0 : ℝ) (xiAvg vL mid 1 : ℝ)
      (sigmaAvg vL 0 0 : ℝ) (sigmaAvg vL 0 1 : ℝ) (sigmaAvg vL 1 1 : ℝ)
      (tauAvg vL 3 0 : ℝ) (tauAvg vL 2 1 : ℝ) (tauAvg vL 1 2 : ℝ) (tauAvg vL 0 3 : ℝ)
      Cu Cm CH CT h huL hm0L hm1L hxxL hxyL hyyL ht30L ht21L ht12L ht03L
      hCu hCm hCH hCT hh hξL hsL hrL
  have hrecK : |recErr3 dK vK mid ustar| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by
    rw [hdecK]
    exact hgbK
  have hrecL : |recErr3 dL vL mid ustar| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by
    rw [hdecL]
    exact hgbL
  have htri := uJump3_le_two_bounds dK dL vK vL mid ustar
  have hsum : |recErr3 dK vK mid ustar| + |recErr3 dL vL mid ustar|
      ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 :=
    (add_le_add hrecK hrecL).trans_eq (by ring)
  exact htri.trans hsum

/-- **G1 主定理（P4）**：`|uJumpOf4| ≤ 2·(Cu+4Cm+6CH+8CT+16CQ)·h⁵`。 -/
theorem hjump4_of_component_bounds
    (dK dL : CellMom4) {nK nL : ℕ} (vK : Fin nK → Pt) (vL : Fin nL → Pt) (mid : Pt)
    (ustar : ℝ) (Cu Cm CH CT CQ h : ℝ) (rK rL : Comp4R)
    (hdecK : recErr4 dK vK mid ustar = Comp4R.eval4 rK vK mid)
    (hdecL : recErr4 dL vL mid ustar = Comp4R.eval4 rL vL mid)
    (hbK : Comp4R.Scaled rK Cu Cm CH CT CQ h)
    (hbL : Comp4R.Scaled rL Cu Cm CH CT CQ h)
    (hgK : geom4Bound vK mid h) (hgL : geom4Bound vL mid h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hh : 0 ≤ h) :
    |uJumpOf4 dK dL vK vL mid|
      ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by
  rcases hbK with
    ⟨huK, hm0K, hm1K, hxxK, hxyK, hyyK, ht30K, ht21K, ht12K, ht03K,
      hq40K, hq31K, hq22K, hq13K, hq04K⟩
  rcases hbL with
    ⟨huL, hm0L, hm1L, hxxL, hxyL, hyyL, ht30L, ht21L, ht12L, ht03L,
      hq40L, hq31L, hq22L, hq13L, hq04L⟩
  rcases hgK with ⟨hgK3, hwK⟩
  rcases hgL with ⟨hgL3, hwL⟩
  rcases hgK3 with ⟨hξK, hsK, hrK⟩
  rcases hgL3 with ⟨hξL, hsL, hrL⟩
  have hgbK : |Comp4R.eval4 rK vK mid|
      ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by
    unfold Comp4R.eval4
    exact reconR4_geom_bound rK.du rK.dm0 rK.dm1 rK.dhxx rK.dhxy rK.dhyy
      rK.dt30 rK.dt21 rK.dt12 rK.dt03 rK.dq40 rK.dq31 rK.dq22 rK.dq13 rK.dq04
      (xiAvg vK mid 0 : ℝ) (xiAvg vK mid 1 : ℝ)
      (sigmaAvg vK 0 0 : ℝ) (sigmaAvg vK 0 1 : ℝ) (sigmaAvg vK 1 1 : ℝ)
      (tauAvg vK 3 0 : ℝ) (tauAvg vK 2 1 : ℝ) (tauAvg vK 1 2 : ℝ) (tauAvg vK 0 3 : ℝ)
      (tauAvg vK 4 0 : ℝ) (tauAvg vK 3 1 : ℝ) (tauAvg vK 2 2 : ℝ)
      (tauAvg vK 1 3 : ℝ) (tauAvg vK 0 4 : ℝ)
      Cu Cm CH CT CQ h
      huK hm0K hm1K hxxK hxyK hyyK ht30K ht21K ht12K ht03K
      hq40K hq31K hq22K hq13K hq04K
      hCu hCm hCH hCT hCQ hh hξK hsK hrK hwK
  have hgbL : |Comp4R.eval4 rL vL mid|
      ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by
    unfold Comp4R.eval4
    exact reconR4_geom_bound rL.du rL.dm0 rL.dm1 rL.dhxx rL.dhxy rL.dhyy
      rL.dt30 rL.dt21 rL.dt12 rL.dt03 rL.dq40 rL.dq31 rL.dq22 rL.dq13 rL.dq04
      (xiAvg vL mid 0 : ℝ) (xiAvg vL mid 1 : ℝ)
      (sigmaAvg vL 0 0 : ℝ) (sigmaAvg vL 0 1 : ℝ) (sigmaAvg vL 1 1 : ℝ)
      (tauAvg vL 3 0 : ℝ) (tauAvg vL 2 1 : ℝ) (tauAvg vL 1 2 : ℝ) (tauAvg vL 0 3 : ℝ)
      (tauAvg vL 4 0 : ℝ) (tauAvg vL 3 1 : ℝ) (tauAvg vL 2 2 : ℝ)
      (tauAvg vL 1 3 : ℝ) (tauAvg vL 0 4 : ℝ)
      Cu Cm CH CT CQ h
      huL hm0L hm1L hxxL hxyL hyyL ht30L ht21L ht12L ht03L
      hq40L hq31L hq22L hq13L hq04L
      hCu hCm hCH hCT hCQ hh hξL hsL hrL hwL
  have hrecK : |recErr4 dK vK mid ustar|
      ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by
    rw [hdecK]
    exact hgbK
  have hrecL : |recErr4 dL vL mid ustar|
      ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by
    rw [hdecL]
    exact hgbL
  have htri := uJump4_le_two_bounds dK dL vK vL mid ustar
  have hsum : |recErr4 dK vK mid ustar| + |recErr4 dL vL mid ustar|
      ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 :=
    (add_le_add hrecK hrecL).trans_eq (by ring)
  exact htri.trans hsum

/-! ## 5. 参考矩口径推论：hdec 由 cast 机器 discharge -

只剩「两胞参考矩重构在共享面中点一致」（hstar，LS 恢复/一致性分析的语义部分）
+ 分量界 + 几何界。 -/

/-- **参考矩口径（P3）**：`dK/dL` = LS 恢复矩，`dStarK/dStarL` = 参考（精确）
    矩；分量界施于矩差 `Comp3R.ofMomDiff`，hdec 由 `recErr3_eq_reconR3` 自动
    产生；仅需参考矩重构在共享面中点一致（hstar）。 -/
theorem hjump3_of_mom_residuals
    (dK dL dStarK dStarL : CellMom3) {nK nL : ℕ}
    (vK : Fin nK → Pt) (vL : Fin nL → Pt) (mid : Pt)
    (Cu Cm CH CT h : ℝ)
    (hstar : (reconstructAvg3 dStarK vK mid : ℚ) = (reconstructAvg3 dStarL vL mid : ℚ))
    (hbK : Comp3R.Scaled (Comp3R.ofMomDiff dK dStarK) Cu Cm CH CT h)
    (hbL : Comp3R.Scaled (Comp3R.ofMomDiff dL dStarL) Cu Cm CH CT h)
    (hgK : geom3Bound vK mid h) (hgL : geom3Bound vL mid h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hh : 0 ≤ h) :
    |uJumpOf3 dK dL vK vL mid| ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by
  refine hjump3_of_component_bounds dK dL vK vL mid
    ((reconstructAvg3 dStarK vK mid : ℚ) : ℝ) Cu Cm CH CT h
    (Comp3R.ofMomDiff dK dStarK) (Comp3R.ofMomDiff dL dStarL)
    ?_ ?_ hbK hbL hgK hgL hCu hCm hCH hCT hh
  · exact recErr3_eq_reconR3 dK dStarK vK mid
  · have hs : ((reconstructAvg3 dStarK vK mid : ℚ) : ℝ)
        = ((reconstructAvg3 dStarL vL mid : ℚ) : ℝ) := by
      rw [hstar]
    rw [hs]
    exact recErr3_eq_reconR3 dL dStarL vL mid

/-- **参考矩口径（P4）**。 -/
theorem hjump4_of_mom_residuals
    (dK dL dStarK dStarL : CellMom4) {nK nL : ℕ}
    (vK : Fin nK → Pt) (vL : Fin nL → Pt) (mid : Pt)
    (Cu Cm CH CT CQ h : ℝ)
    (hstar : (reconstructAvg4 dStarK vK mid : ℚ) = (reconstructAvg4 dStarL vL mid : ℚ))
    (hbK : Comp4R.Scaled (Comp4R.ofMomDiff dK dStarK) Cu Cm CH CT CQ h)
    (hbL : Comp4R.Scaled (Comp4R.ofMomDiff dL dStarL) Cu Cm CH CT CQ h)
    (hgK : geom4Bound vK mid h) (hgL : geom4Bound vL mid h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hh : 0 ≤ h) :
    |uJumpOf4 dK dL vK vL mid|
      ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by
  refine hjump4_of_component_bounds dK dL vK vL mid
    ((reconstructAvg4 dStarK vK mid : ℚ) : ℝ) Cu Cm CH CT CQ h
    (Comp4R.ofMomDiff dK dStarK) (Comp4R.ofMomDiff dL dStarL)
    ?_ ?_ hbK hbL hgK hgL hCu hCm hCH hCT hCQ hh
  · exact recErr4_eq_reconR4 dK dStarK vK mid
  · have hs : ((reconstructAvg4 dStarK vK mid : ℚ) : ℝ)
        = ((reconstructAvg4 dStarL vL mid : ℚ) : ℝ) := by
      rw [hstar]
    rw [hs]
    exact recErr4_eq_reconR4 dL dStarL vL mid

/-! ## 6. binder 形状对齐：Fin F 面族 ⇒ `∀ f, |uJump f| ≤ Cj * (hQ:ℝ) ^ 4` -/

/-- **hjump binder 例化（P3）**：面族版。结论形状与
    `HOFVM.fvm_end_to_end_energy_k3` 的
    `(hjump : ∀ f : Fin F, |uJump f| ≤ Cj * (hQ:ℝ) ^ 4)` 逐字一致：
    令 `uJump f := uJumpOf3 (dK f) (dL f) (vK f) (vL f) (mid f)`、
    `Cj := 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT)` 即得该 binder。 -/
theorem hjump3_binder_of_component_bounds
    (F nK nL : ℕ) (dK dL : Fin F → CellMom3)
    (vK : Fin F → (Fin nK → Pt)) (vL : Fin F → (Fin nL → Pt)) (mid : Fin F → Pt)
    (ustar : Fin F → ℝ) (Cu Cm CH CT : ℝ) (hQ : ℚ)
    (rK rL : Fin F → Comp3R)
    (hdecK : ∀ f : Fin F,
      recErr3 (dK f) (vK f) (mid f) (ustar f) = Comp3R.eval3 (rK f) (vK f) (mid f))
    (hdecL : ∀ f : Fin F,
      recErr3 (dL f) (vL f) (mid f) (ustar f) = Comp3R.eval3 (rL f) (vL f) (mid f))
    (hbK : ∀ f : Fin F, Comp3R.Scaled (rK f) Cu Cm CH CT (hQ:ℝ))
    (hbL : ∀ f : Fin F, Comp3R.Scaled (rL f) Cu Cm CH CT (hQ:ℝ))
    (hgK : ∀ f : Fin F, geom3Bound (vK f) (mid f) (hQ:ℝ))
    (hgL : ∀ f : Fin F, geom3Bound (vL f) (mid f) (hQ:ℝ))
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT)
    (hQnn : 0 ≤ (hQ:ℝ)) :
    ∀ f : Fin F,
      |uJumpOf3 (dK f) (dL f) (vK f) (vL f) (mid f)|
        ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * (hQ:ℝ) ^ 4 := by
  intro f
  exact hjump3_of_component_bounds (dK f) (dL f) (vK f) (vL f) (mid f) (ustar f)
    Cu Cm CH CT (hQ:ℝ) (rK f) (rL f)
    (hdecK f) (hdecL f) (hbK f) (hbL f) (hgK f) (hgL f)
    hCu hCm hCH hCT hQnn

/-- **hjump binder 例化（P4）**：结论 `∀ f, |uJumpOf4 …| ≤ Cj4 * (hQ:ℝ) ^ 5`，
    Cj4 := 2·(Cu+4Cm+6CH+8CT+16CQ)，对齐 `fvm_end_to_end_energy_k4` 的 hjump。 -/
theorem hjump4_binder_of_component_bounds
    (F nK nL : ℕ) (dK dL : Fin F → CellMom4)
    (vK : Fin F → (Fin nK → Pt)) (vL : Fin F → (Fin nL → Pt)) (mid : Fin F → Pt)
    (ustar : Fin F → ℝ) (Cu Cm CH CT CQ : ℝ) (hQ : ℚ)
    (rK rL : Fin F → Comp4R)
    (hdecK : ∀ f : Fin F,
      recErr4 (dK f) (vK f) (mid f) (ustar f) = Comp4R.eval4 (rK f) (vK f) (mid f))
    (hdecL : ∀ f : Fin F,
      recErr4 (dL f) (vL f) (mid f) (ustar f) = Comp4R.eval4 (rL f) (vL f) (mid f))
    (hbK : ∀ f : Fin F, Comp4R.Scaled (rK f) Cu Cm CH CT CQ (hQ:ℝ))
    (hbL : ∀ f : Fin F, Comp4R.Scaled (rL f) Cu Cm CH CT CQ (hQ:ℝ))
    (hgK : ∀ f : Fin F, geom4Bound (vK f) (mid f) (hQ:ℝ))
    (hgL : ∀ f : Fin F, geom4Bound (vL f) (mid f) (hQ:ℝ))
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hQnn : 0 ≤ (hQ:ℝ)) :
    ∀ f : Fin F,
      |uJumpOf4 (dK f) (dL f) (vK f) (vL f) (mid f)|
        ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * (hQ:ℝ) ^ 5 := by
  intro f
  exact hjump4_of_component_bounds (dK f) (dL f) (vK f) (vL f) (mid f) (ustar f)
    Cu Cm CH CT CQ (hQ:ℝ) (rK f) (rL f)
    (hdecK f) (hdecL f) (hbK f) (hbL f) (hgK f) (hgL f)
    hCu hCm hCH hCT hCQ hQnn

end HOFVM.JumpBounds

-- 红灯断言：应仅列标准三项公理（propext / Classical.choice / Quot.sound），无 sorryAx
#print axioms HOFVM.JumpBounds.uJump3_eq_recErr3_sub
#print axioms HOFVM.JumpBounds.uJump3_le_two_bounds
#print axioms HOFVM.JumpBounds.uJump4_eq_recErr4_sub
#print axioms HOFVM.JumpBounds.uJump4_le_two_bounds
#print axioms HOFVM.JumpBounds.recErr3_eq_reconR3
#print axioms HOFVM.JumpBounds.recErr4_eq_reconR4
#print axioms HOFVM.JumpBounds.reconR3_geom_bound
#print axioms HOFVM.JumpBounds.reconR4_geom_bound
#print axioms HOFVM.JumpBounds.hjump3_of_component_bounds
#print axioms HOFVM.JumpBounds.hjump4_of_component_bounds
#print axioms HOFVM.JumpBounds.hjump3_of_mom_residuals
#print axioms HOFVM.JumpBounds.hjump4_of_mom_residuals
#print axioms HOFVM.JumpBounds.hjump3_binder_of_component_bounds
#print axioms HOFVM.JumpBounds.hjump4_binder_of_component_bounds
