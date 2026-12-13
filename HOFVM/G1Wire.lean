/-
G1 接线（hjump wiring）：把具体 uJumpOf3/4 与 JumpBounds 的 hjump binder
例化进端到端收敛定理 fvm_end_to_end_energy_k3/k4，替换抽象 hjump binder。

只写 /tmp，不改 HOFVM/。

数据缺口（如实记录）：
* `FaceCtx C n p` 只携带 cell 索引 left/right : Fin C 与两侧几何
  (v : Fin n → Pt, σ) / (w : Fin p → Pt, τ)，以及两侧 CellMom（P2）由
  外部 `uExact u_h : Fin C → CellMom` 提供。
* 具体跳 `uJumpOf3/4` 需要 P3/P4 矩 `CellMom3/4`（10/15 分量），
  FaceCtx **不携带** CellMom3/4。因此按任务选项 (b)：在「抽象带矩面参数」层
  完成接线——新增 `dK dL : Fin F → CellMom3/4`（两侧 P3/P4 恢复矩）与
  `mid : Fin F → Pt`（共享面中点）作为参数；几何 `(faces f).v / (faces f).w`
  由 FaceCtx 提供，中点 `mid f = cellMid (faces f).v (faces f).σ` 为剩余连接点。

本文件四个定理：
* `fvm_end_to_end_energy_k3_wired` / `_k4_wired`：以 `hjump3/4_binder_of_component_bounds`
  discharge 抽象 hjump（分量残余 rK/rL + 分解 hdec + 分量界 hb + 几何界 hg）。
* `fvm_end_to_end_energy_k3_wired_mom` / `_k4_wired_mom`：参考矩口径
  （`hjump3/4_of_mom_residuals`），把 hdec 内化为 `recErr*_eq_reconR*`，
  剩余子义务只剩参考矩面中点一致 hstar + ofMomDiff 分量界 + 几何界。

编译：cd /Users/jage/AI/hofvm && lake env lean /tmp/g1_wire.lean
-/
import HOFVM.EndToEndHigh
import HOFVM.JumpBounds

set_option linter.unusedVariables false

namespace HOFVM.G1Wire

open CMath AssembleProbe Matrix HOFVM.EndToEndProbe HOFVM.L2DualProbe
  HOFVM.EndToEndHighProbe HOFVM.JumpBounds

/-! ## 1. P3 接线（binder 口径：rK/rL + hdec） -/

/-- **G1 接线（P3）**：把抽象 `uJump : Fin F → ℝ` 例化为具体
    `uJumpOf3 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f)`，`Cj` 例化为
    `2 * (Cu + 4*Cm + 6*CH + 8*CT)`，抽象 `hjump` binder 由
    `hjump3_binder_of_component_bounds` discharge（消费与 JumpBounds 相同的
    分量残余分解 hdec、分量界 hb、几何界 hg 假设）。

    结论与 `fvm_end_to_end_energy_k3` 逐字一致，仅把 `Cj` 换成具体常数。 -/
theorem fvm_end_to_end_energy_k3_wired {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (C_grad : ℚ) (hE : 0 < F) (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin F, 0 < ηs f)
    (hbig : ∀ f : Fin F, 4 * C_grad < ηs f)
    (hgradCtrl : FaceGradCtrl)
    (uExact u_h : Fin C → CellMom)
    (Dpair : Fin F → ℝ)
    (ΛR : Fin 2 → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (cs Ns : Fin F → Fin 2 → ℝ) (Ls : Fin F → ℝ)
    (dK dL : Fin F → CellMom3) (mid : Fin F → Pt)
    (M4 η0 ηmin : ℝ) (hQ : ℚ) (Cu Cm CH CT : ℝ)
    (ustar : Fin F → ℝ) (rK rL : Fin F → Comp3R)
    (hf : ContDiff ℝ 4 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 4 u x‖ ≤ M4)
    (hSR : ∀ f : Fin F, ShapeRegular (faces f).v hQ)
    (hQpos : 0 < hQ) (hη0 : 0 ≤ η0)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT)
    (hN : ∀ f : Fin F, absNormR (Ns f) ≤ Ls f)
    (hLh : ∀ f : Fin F, Ls f ≤ (hQ:ℝ))
    (hηle : ∀ f : Fin F, ((ηs f : ℚ) : ℝ) ≤ η0 / (hQ:ℝ))
    (hdecK : ∀ f : Fin F,
      recErr3 (dK f) ((faces f).v) (mid f) (ustar f)
        = Comp3R.eval3 (rK f) ((faces f).v) (mid f))
    (hdecL : ∀ f : Fin F,
      recErr3 (dL f) ((faces f).w) (mid f) (ustar f)
        = Comp3R.eval3 (rL f) ((faces f).w) (mid f))
    (hbK : ∀ f : Fin F, Comp3R.Scaled (rK f) Cu Cm CH CT (hQ:ℝ))
    (hbL : ∀ f : Fin F, Comp3R.Scaled (rL f) Cu Cm CH CT (hQ:ℝ))
    (hgK : ∀ f : Fin F, geom3Bound ((faces f).v) (mid f) (hQ:ℝ))
    (hgL : ∀ f : Fin F, geom3Bound ((faces f).w) (mid f) (hQ:ℝ))
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hηminpos : 0 < ηmin)
    (hrow3 : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hDface3 : ∀ f : Fin F,
      |Dpair f| ≤ |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
        (taylorGAvg3 u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
        (Ns f) (uJumpOf3 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f))|) :
    energyNorm faces ηs (uExact - u_h)
      ≤ ((Real.sqrt (F : ℝ) * faceConst3 ΛR M4 (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT))
            η0 (hQ:ℝ) / Real.sqrt ηmin)
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 3 := by
  have hhpos : 0 < (hQ:ℝ) := by exact_mod_cast hQpos
  have hQnn : 0 ≤ (hQ:ℝ) := le_of_lt hhpos
  have hCj : 0 ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) := by
    nlinarith [hCu, hCm, hCH, hCT]
  have hjump : ∀ f : Fin F,
      |uJumpOf3 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f)|
        ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * (hQ:ℝ) ^ 4 := by
    intro f
    exact hjump3_binder_of_component_bounds F n p dK dL
      (fun f => (faces f).v) (fun f => (faces f).w) mid ustar Cu Cm CH CT hQ rK rL
      hdecK hdecL hbK hbL hgK hgL hCu hCm hCH hCT hQnn f
  exact fvm_end_to_end_energy_k3 Λ ηs faces C_grad hE hC hηs hbig hgradCtrl
    uExact u_h Dpair ΛR u cs Ns Ls
    (fun f => uJumpOf3 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f))
    M4 (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT)) η0 ηmin hQ
    hf hM hSR hQpos hCj hη0 hN hLh hηle hjump hηmin hηminpos hrow3 hDface3

/-! ## 2. P4 接线（binder 口径） -/

/-- **G1 接线（P4）**：同 P3，`uJumpOf4`，`Cj4 := 2*(Cu+4Cm+6CH+8CT+16CQ)`，
    `hjump4_binder_of_component_bounds` discharge，`faceConst4`，h⁴。 -/
theorem fvm_end_to_end_energy_k4_wired {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (C_grad : ℚ) (hE : 0 < F) (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin F, 0 < ηs f)
    (hbig : ∀ f : Fin F, 4 * C_grad < ηs f)
    (hgradCtrl : FaceGradCtrl)
    (uExact u_h : Fin C → CellMom)
    (Dpair : Fin F → ℝ)
    (ΛR : Fin 2 → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (cs Ns : Fin F → Fin 2 → ℝ) (Ls : Fin F → ℝ)
    (dK dL : Fin F → CellMom4) (mid : Fin F → Pt)
    (M5 η0 ηmin : ℝ) (hQ : ℚ) (Cu Cm CH CT CQ : ℝ)
    (ustar : Fin F → ℝ) (rK rL : Fin F → Comp4R)
    (hf : ContDiff ℝ 5 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 5 u x‖ ≤ M5)
    (hSR : ∀ f : Fin F, ShapeRegular (faces f).v hQ)
    (hQpos : 0 < hQ) (hη0 : 0 ≤ η0)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hN : ∀ f : Fin F, absNormR (Ns f) ≤ Ls f)
    (hLh : ∀ f : Fin F, Ls f ≤ (hQ:ℝ))
    (hηle : ∀ f : Fin F, ((ηs f : ℚ) : ℝ) ≤ η0 / (hQ:ℝ))
    (hdecK : ∀ f : Fin F,
      recErr4 (dK f) ((faces f).v) (mid f) (ustar f)
        = Comp4R.eval4 (rK f) ((faces f).v) (mid f))
    (hdecL : ∀ f : Fin F,
      recErr4 (dL f) ((faces f).w) (mid f) (ustar f)
        = Comp4R.eval4 (rL f) ((faces f).w) (mid f))
    (hbK : ∀ f : Fin F, Comp4R.Scaled (rK f) Cu Cm CH CT CQ (hQ:ℝ))
    (hbL : ∀ f : Fin F, Comp4R.Scaled (rL f) Cu Cm CH CT CQ (hQ:ℝ))
    (hgK : ∀ f : Fin F, geom4Bound ((faces f).v) (mid f) (hQ:ℝ))
    (hgL : ∀ f : Fin F, geom4Bound ((faces f).w) (mid f) (hQ:ℝ))
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hηminpos : 0 < ηmin)
    (hrow4 : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hDface4 : ∀ f : Fin F,
      |Dpair f| ≤ |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
        (taylorGAvg4 u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
        (Ns f) (uJumpOf4 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f))|) :
    energyNorm faces ηs (uExact - u_h)
      ≤ ((Real.sqrt (F : ℝ)
            * faceConst4 ΛR M5 (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ))
              η0 (hQ:ℝ) / Real.sqrt ηmin)
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 4 := by
  have hhpos : 0 < (hQ:ℝ) := by exact_mod_cast hQpos
  have hQnn : 0 ≤ (hQ:ℝ) := le_of_lt hhpos
  have hCj : 0 ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) := by
    nlinarith [hCu, hCm, hCH, hCT, hCQ]
  have hjump : ∀ f : Fin F,
      |uJumpOf4 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f)|
        ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * (hQ:ℝ) ^ 5 := by
    intro f
    exact hjump4_binder_of_component_bounds F n p dK dL
      (fun f => (faces f).v) (fun f => (faces f).w) mid ustar Cu Cm CH CT CQ hQ rK rL
      hdecK hdecL hbK hbL hgK hgL hCu hCm hCH hCT hCQ hQnn f
  exact fvm_end_to_end_energy_k4 Λ ηs faces C_grad hE hC hηs hbig hgradCtrl
    uExact u_h Dpair ΛR u cs Ns Ls
    (fun f => uJumpOf4 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f))
    M5 (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ)) η0 ηmin hQ
    hf hM hSR hQpos hCj hη0 hN hLh hηle hjump hηmin hηminpos hrow4 hDface4

/-! ## 3. P3/P4 接线（参考矩口径：hstar + ofMomDiff 分量界） -/

/-- **G1 接线（P3，参考矩口径）**：残余分解 hdec 由 `recErr3_eq_reconR3` 内化，
    剩余子义务 = 参考矩重构在共享面中点一致 `hstar` + `ofMomDiff` 分量界 `hb`
    + 几何界 `hg`（Recovery 侧 δ 分量界与 hstar）。 -/
theorem fvm_end_to_end_energy_k3_wired_mom {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (C_grad : ℚ) (hE : 0 < F) (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin F, 0 < ηs f)
    (hbig : ∀ f : Fin F, 4 * C_grad < ηs f)
    (hgradCtrl : FaceGradCtrl)
    (uExact u_h : Fin C → CellMom)
    (Dpair : Fin F → ℝ)
    (ΛR : Fin 2 → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (cs Ns : Fin F → Fin 2 → ℝ) (Ls : Fin F → ℝ)
    (dK dL dStarK dStarL : Fin F → CellMom3) (mid : Fin F → Pt)
    (M4 η0 ηmin : ℝ) (hQ : ℚ) (Cu Cm CH CT : ℝ)
    (hf : ContDiff ℝ 4 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 4 u x‖ ≤ M4)
    (hSR : ∀ f : Fin F, ShapeRegular (faces f).v hQ)
    (hQpos : 0 < hQ) (hη0 : 0 ≤ η0)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT)
    (hN : ∀ f : Fin F, absNormR (Ns f) ≤ Ls f)
    (hLh : ∀ f : Fin F, Ls f ≤ (hQ:ℝ))
    (hηle : ∀ f : Fin F, ((ηs f : ℚ) : ℝ) ≤ η0 / (hQ:ℝ))
    (hstar : ∀ f : Fin F,
      (reconstructAvg3 (dStarK f) ((faces f).v) (mid f) : ℚ)
        = (reconstructAvg3 (dStarL f) ((faces f).w) (mid f) : ℚ))
    (hbK : ∀ f : Fin F,
      Comp3R.Scaled (Comp3R.ofMomDiff (dK f) (dStarK f)) Cu Cm CH CT (hQ:ℝ))
    (hbL : ∀ f : Fin F,
      Comp3R.Scaled (Comp3R.ofMomDiff (dL f) (dStarL f)) Cu Cm CH CT (hQ:ℝ))
    (hgK : ∀ f : Fin F, geom3Bound ((faces f).v) (mid f) (hQ:ℝ))
    (hgL : ∀ f : Fin F, geom3Bound ((faces f).w) (mid f) (hQ:ℝ))
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hηminpos : 0 < ηmin)
    (hrow3 : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hDface3 : ∀ f : Fin F,
      |Dpair f| ≤ |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
        (taylorGAvg3 u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
        (Ns f) (uJumpOf3 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f))|) :
    energyNorm faces ηs (uExact - u_h)
      ≤ ((Real.sqrt (F : ℝ) * faceConst3 ΛR M4 (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT))
            η0 (hQ:ℝ) / Real.sqrt ηmin)
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 3 := by
  have hhpos : 0 < (hQ:ℝ) := by exact_mod_cast hQpos
  have hQnn : 0 ≤ (hQ:ℝ) := le_of_lt hhpos
  have hCj : 0 ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) := by
    nlinarith [hCu, hCm, hCH, hCT]
  have hjump : ∀ f : Fin F,
      |uJumpOf3 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f)|
        ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT) * (hQ:ℝ) ^ 4 := by
    intro f
    exact hjump3_of_mom_residuals (dK f) (dL f) (dStarK f) (dStarL f)
      ((faces f).v) ((faces f).w) (mid f) Cu Cm CH CT (hQ:ℝ)
      (hstar f) (hbK f) (hbL f) (hgK f) (hgL f) hCu hCm hCH hCT hQnn
  exact fvm_end_to_end_energy_k3 Λ ηs faces C_grad hE hC hηs hbig hgradCtrl
    uExact u_h Dpair ΛR u cs Ns Ls
    (fun f => uJumpOf3 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f))
    M4 (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT)) η0 ηmin hQ
    hf hM hSR hQpos hCj hη0 hN hLh hηle hjump hηmin hηminpos hrow3 hDface3

/-- **G1 接线（P4，参考矩口径）**：`hjump4_of_mom_residuals`，剩余子义务 =
    hstar + ofMomDiff 分量界（含 δQ）+ geom4Bound。 -/
theorem fvm_end_to_end_energy_k4_wired_mom {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (C_grad : ℚ) (hE : 0 < F) (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin F, 0 < ηs f)
    (hbig : ∀ f : Fin F, 4 * C_grad < ηs f)
    (hgradCtrl : FaceGradCtrl)
    (uExact u_h : Fin C → CellMom)
    (Dpair : Fin F → ℝ)
    (ΛR : Fin 2 → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (cs Ns : Fin F → Fin 2 → ℝ) (Ls : Fin F → ℝ)
    (dK dL dStarK dStarL : Fin F → CellMom4) (mid : Fin F → Pt)
    (M5 η0 ηmin : ℝ) (hQ : ℚ) (Cu Cm CH CT CQ : ℝ)
    (hf : ContDiff ℝ 5 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 5 u x‖ ≤ M5)
    (hSR : ∀ f : Fin F, ShapeRegular (faces f).v hQ)
    (hQpos : 0 < hQ) (hη0 : 0 ≤ η0)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hN : ∀ f : Fin F, absNormR (Ns f) ≤ Ls f)
    (hLh : ∀ f : Fin F, Ls f ≤ (hQ:ℝ))
    (hηle : ∀ f : Fin F, ((ηs f : ℚ) : ℝ) ≤ η0 / (hQ:ℝ))
    (hstar : ∀ f : Fin F,
      (reconstructAvg4 (dStarK f) ((faces f).v) (mid f) : ℚ)
        = (reconstructAvg4 (dStarL f) ((faces f).w) (mid f) : ℚ))
    (hbK : ∀ f : Fin F,
      Comp4R.Scaled (Comp4R.ofMomDiff (dK f) (dStarK f)) Cu Cm CH CT CQ (hQ:ℝ))
    (hbL : ∀ f : Fin F,
      Comp4R.Scaled (Comp4R.ofMomDiff (dL f) (dStarL f)) Cu Cm CH CT CQ (hQ:ℝ))
    (hgK : ∀ f : Fin F, geom4Bound ((faces f).v) (mid f) (hQ:ℝ))
    (hgL : ∀ f : Fin F, geom4Bound ((faces f).w) (mid f) (hQ:ℝ))
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hηminpos : 0 < ηmin)
    (hrow4 : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hDface4 : ∀ f : Fin F,
      |Dpair f| ≤ |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
        (taylorGAvg4 u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
        (Ns f) (uJumpOf4 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f))|) :
    energyNorm faces ηs (uExact - u_h)
      ≤ ((Real.sqrt (F : ℝ)
            * faceConst4 ΛR M5 (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ))
              η0 (hQ:ℝ) / Real.sqrt ηmin)
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 4 := by
  have hhpos : 0 < (hQ:ℝ) := by exact_mod_cast hQpos
  have hQnn : 0 ≤ (hQ:ℝ) := le_of_lt hhpos
  have hCj : 0 ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) := by
    nlinarith [hCu, hCm, hCH, hCT, hCQ]
  have hjump : ∀ f : Fin F,
      |uJumpOf4 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f)|
        ≤ 2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * (hQ:ℝ) ^ 5 := by
    intro f
    exact hjump4_of_mom_residuals (dK f) (dL f) (dStarK f) (dStarL f)
      ((faces f).v) ((faces f).w) (mid f) Cu Cm CH CT CQ (hQ:ℝ)
      (hstar f) (hbK f) (hbL f) (hgK f) (hgL f) hCu hCm hCH hCT hCQ hQnn
  exact fvm_end_to_end_energy_k4 Λ ηs faces C_grad hE hC hηs hbig hgradCtrl
    uExact u_h Dpair ΛR u cs Ns Ls
    (fun f => uJumpOf4 (dK f) (dL f) ((faces f).v) ((faces f).w) (mid f))
    M5 (2 * (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ)) η0 ηmin hQ
    hf hM hSR hQpos hCj hη0 hN hLh hηle hjump hηmin hηminpos hrow4 hDface4

/-! ## 红灯断言 -/

#print axioms HOFVM.G1Wire.fvm_end_to_end_energy_k3_wired
#print axioms HOFVM.G1Wire.fvm_end_to_end_energy_k4_wired
#print axioms HOFVM.G1Wire.fvm_end_to_end_energy_k3_wired_mom
#print axioms HOFVM.G1Wire.fvm_end_to_end_energy_k4_wired_mom

end HOFVM.G1Wire
