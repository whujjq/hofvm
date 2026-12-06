/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.AvgReconstruction

/-!
# 使用积分法向的平均保持 SIPG 通量（L1.2）

`integratedNormal = rot90(edgeVector)` 直接由共享边几何构造，因此相邻单元法向反向
不再需要额外假设。通量使用 L1.1 的平均保持重构与梯度。

主结果：
* `integratedSipgFlux_conservation`：共享端点反向时，两侧通量严格抵消；
* `integratedSipgFlux_jump_zero_quadratic`：同一二次场的跨面跳为零；
* `integratedSipgFlux_exact_quadratic`：通量等于二次场真实梯度的物理通量。
-/

namespace HOFVM

open CMath

/-- 平均保持重构的单值积分通量。`η` 在 ℚ 代数层保留为抽象罚参数。 -/
def integratedSipgFlux (η : ℚ) (dK dL : CellMom) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) : ℚ :=
  -dot ((CMath.CellMatrix.matvec Λ (gradAvg dK v (cellMid v σ))
        + CMath.CellMatrix.matvec Λ (gradAvg dL w (cellMid w τ))) / 2)
      (integratedNormal v σ)
    + η * (reconstructAvg dK v (cellMid v σ) - reconstructAvg dL w (cellMid w τ))

/-- 共享端点反向时，中点也相同。 -/
theorem cellMid_shared_of_endpoints {n k : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin k → Pt) (τ : Fin k)
    (hstart : w τ = v (finRotate n σ)) (hend : w (finRotate k τ) = v σ) :
    cellMid w τ = cellMid v σ := by
  unfold cellMid mid
  rw [hstart, hend]
  funext i
  ring

/-- **共享边几何推出守恒**：端点反向 ⇒ 中点相同 + 积分法向反向 ⇒ 通量反对称。 -/
theorem integratedSipgFlux_conservation (η : ℚ) (dK dL : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hstart : w τ = v (finRotate n σ)) (hend : w (finRotate k τ) = v σ) :
    integratedSipgFlux η dK dL Λ v σ w τ + integratedSipgFlux η dL dK Λ w τ v σ = 0 := by
  have hm := cellMid_shared_of_endpoints v σ w τ hstart hend
  have hn := integratedNormal_shared_edge_reversed_of_endpoints v σ w τ hstart hend
  unfold integratedSipgFlux
  rw [hm, hn]
  simp only [dot, Pi.add_apply, Pi.div_apply, Pi.neg_apply]
  ring

/-- 同一二次场在共享边两侧的跳为零（平均保持版本）。 -/
theorem integratedSipgFlux_jump_zero_quadratic (c : ℚ) (g : Pt) (H : HessMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (η : ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hm : cellMid w τ = cellMid v σ) (hAv : area v ≠ 0) (hAw : area w ≠ 0) :
    reconstructAvg (quadDataAvg c g H v) v (cellMid v σ)
      - reconstructAvg (quadDataAvg c g H w) w (cellMid w τ) = 0 := by
  rw [reconstructAvg_exact_quadratic c g H v _ hAv,
    reconstructAvg_exact_quadratic c g H w _ hAw, hm]
  ring

/-- **二次场物理通量精确**：平均梯度精确、跳为零，故只剩真实梯度的积分法向通量。 -/
theorem integratedSipgFlux_exact_quadratic (c : ℚ) (g : Pt) (H : HessMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (η : ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hm : cellMid w τ = cellMid v σ) (hAv : area v ≠ 0) (hAw : area w ≠ 0) :
    integratedSipgFlux η (quadDataAvg c g H v) (quadDataAvg c g H w) Λ v σ w τ =
      -dot (CMath.CellMatrix.matvec Λ (quadGrad g H (cellMid v σ)))
        (integratedNormal v σ) := by
  have hjump := integratedSipgFlux_jump_zero_quadratic c g H Λ η v σ w τ hm hAv hAw
  unfold integratedSipgFlux
  rw [gradAvg_exact_quadratic, gradAvg_exact_quadratic, hjump, hm]
  simp only [dot, Pi.add_apply, Pi.div_apply, Pi.neg_apply, Pi.ofNat_apply]
  ring_nf

end HOFVM

#print axioms HOFVM.integratedSipgFlux_conservation
#print axioms HOFVM.integratedSipgFlux_jump_zero_quadratic
#print axioms HOFVM.integratedSipgFlux_exact_quadratic
