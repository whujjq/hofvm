/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.IntegratedFlux
import HOFVM.EliminatedAssembly

/-!
# 通量缺陷的反对称与望远镜（L1.5 一致性结构）

设 `F` 是离散通量、`F*` 是精确通量，二者各自在内部面反对称。
则缺陷 `D=F-F*` 也反对称。内部面缺陷自动抵消，故一致性分析只需估计
`integratedSipgFlux_exact_quadratic` 所给出的真实通量缺陷及其边界项。
-/

namespace HOFVM

open CMath

variable {C : ℕ}

/-- 两个通量的逐面缺陷。 -/
def fluxDefect (F Fstar : Fin C → Fin C → ℚ) (K L : Fin C) : ℚ :=
  F K L - Fstar K L

/-- 离散通量与精确通量都反对称时，缺陷也反对称。 -/
theorem fluxDefect_antisym (F Fstar : Fin C → Fin C → ℚ)
    (hF : ∀ K L, F K L + F L K = 0) (hS : ∀ K L, Fstar K L + Fstar L K = 0)
    (K L : Fin C) : fluxDefect F Fstar K L + fluxDefect F Fstar L K = 0 := by
  unfold fluxDefect
  have h1 := hF K L
  have h2 := hS K L
  have h3 := hF L K
  have h4 := hS L K
  linarith

/-- 缺陷的内部面望远镜：全局内部缺陷和为零。 -/
theorem global_defect_telescope {M : ℕ}
    (left right : Fin M → Fin C) (F Fstar : Fin C → Fin C → ℚ)
    (hF : ∀ K L, F K L + F L K = 0) (hS : ∀ K L, Fstar K L + Fstar L K = 0)
    (cellSource : Fin C → ℚ) :
    (∑ K : Fin C, (directedCellInternal left right (fluxDefect F Fstar) K - cellSource K)) =
      -(∑ K : Fin C, cellSource K) := by
  apply global_mass_telescope_directed
  intro σ
  exact fluxDefect_antisym F Fstar hF hS (left σ) (right σ)

/-- 精确物理通量：真实梯度与积分法向的配对。 -/
def exactPhysicalFlux (Λ : Matrix (Fin 2) (Fin 2) ℚ) (g : Pt) (N : Pt) : ℚ :=
  -dot (CMath.CellMatrix.matvec Λ g) N

/-- 精确物理通量在共享边反向法向下也反对称。 -/
theorem exactPhysicalFlux_antisym (Λ : Matrix (Fin 2) (Fin 2) ℚ) (g : Pt)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hstart : w τ = v (finRotate n σ)) (hend : w (finRotate k τ) = v σ) :
    exactPhysicalFlux Λ g (integratedNormal v σ) +
      exactPhysicalFlux Λ g (integratedNormal w τ) = 0 := by
  have hn := integratedNormal_shared_edge_reversed_of_endpoints v σ w τ hstart hend
  unfold exactPhysicalFlux
  rw [hn]
  simp only [dot, Pi.neg_apply]
  ring

/-- 二次精确通量的缺陷逐点为零（真正使用 `integratedSipgFlux_exact_quadratic`）。 -/
theorem quadratic_fluxDefect_zero (c : ℚ) (g : Pt) (H : HessMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (η : ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hm : cellMid w τ = cellMid v σ) (hAv : area v ≠ 0) (hAw : area w ≠ 0) :
    integratedSipgFlux η (quadDataAvg c g H v) (quadDataAvg c g H w) Λ v σ w τ
      - exactPhysicalFlux Λ (quadGrad g H (cellMid v σ)) (integratedNormal v σ) = 0 := by
  rw [integratedSipgFlux_exact_quadratic c g H Λ η v σ w τ hm hAv hAw]
  simp [exactPhysicalFlux]

/-- 二次精确通量的缺陷在共享边两端反对称。 -/
theorem quadratic_fluxDefect_antisym (c : ℚ) (g : Pt) (H : HessMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (η : ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hstart : w τ = v (finRotate n σ)) (hend : w (finRotate k τ) = v σ)
    (hAv : area v ≠ 0) (hAw : area w ≠ 0) :
    (integratedSipgFlux η (quadDataAvg c g H v) (quadDataAvg c g H w) Λ v σ w τ
      - exactPhysicalFlux Λ (quadGrad g H (cellMid v σ)) (integratedNormal v σ))
    + (integratedSipgFlux η (quadDataAvg c g H w) (quadDataAvg c g H v) Λ w τ v σ
      - exactPhysicalFlux Λ (quadGrad g H (cellMid v σ)) (integratedNormal w τ)) = 0 := by
  have hanti := integratedSipgFlux_conservation η (quadDataAvg c g H v) (quadDataAvg c g H w)
    Λ v σ w τ hstart hend
  have hstar := exactPhysicalFlux_antisym Λ (quadGrad g H (cellMid v σ)) v σ w τ hstart hend
  have hm := cellMid_shared_of_endpoints v σ w τ hstart hend
  linarith

end HOFVM

#print axioms HOFVM.fluxDefect_antisym
#print axioms HOFVM.global_defect_telescope
#print axioms HOFVM.exactPhysicalFlux_antisym
#print axioms HOFVM.quadratic_fluxDefect_antisym
#print axioms HOFVM.quadratic_fluxDefect_zero
