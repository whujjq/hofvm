/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.EnergyInfSup
import HOFVM.DualNormConsistency

set_option linter.unusedVariables false

/-!
# Theorem 8 端到端能量收敛（inf–sup 路线）：具体实例化

本文件是 NEW 证明框架（离散 **inf–sup**，非 coercivity）的**具体端到端**层：把抽象
Strang 模板 `HOFVM.EnergyInfSup` 的两个定理实例化到 HOFVM 方案的**具体对象**上，
并用 `HOFVM.DualNormConsistency` 的一致性恒等（式 26 = 式 31）把「对偶范数一致性
假设 (A6)」与「面缺陷望远镜」真正接起来——不是凭空断言，而是从
`aH_eq_residual_pairing` / `residualMeans_pairing_jump` 显式推导。

## 具体对象（与 `EnergyInfSup` 的 binder 对齐）

* 离散空间 `V = Fin C → ℚ`（单元平均向量，sup 范数，`NormedAddCommGroup` 实例）。
* 消元双线性型 `a_h v w = aH Λ ηs faces (recon v) (constField w)`：
  状态经重构 `recon` 升为 `CellMom` 场，测试取分片常数场 `constField`（FVM 测试类）。
* 残差泛函 `R_h u w = -Σ_K truncationResidual A (castVec u) rhs K · meansOf (constField w) K`
  （取负以匹配抽象 `ErrorEquation` 的 `a_h(e,w) = -R_h u w` 符号约定）。

## 粘合（genuinely USE 一致性恒等，不是重证）

1. `error_eq_residual_pairing`：直接调用 `DualNormConsistency.aH_eq_residual_pairing`
   证明「误差方程右端 = 残差泛函」，即 `a_h(I_h u - p_h) w = -R_h u w` 在
   `hrow`（矩阵口径：`truncationResidual K = directedDefectSum K`）+ `hmatch`
   （面缺陷 = 面通量反对称化，`faceDefectMatch`）下成立。
2. `R_h_eq_neg_defectPairing`：直接调用 `DualNormConsistency.residualMeans_pairing_jump`
   证明「残差泛函 = 面缺陷望远镜」，即 `R_h u w = -defectPairing (canonical D) faces (constField w)`
   在 `hrow` + 反对称（`hanti`，由 `hmatch` 推出）下成立。

## 主定理

`hofvm_energy_convergence`：给定 (A4) 逼近、(A5) 离散 inf–sup、(A6) 对偶范数一致性、
误差方程（后两者由 `hrow`+`hmatch` 经粘合引理闭合），结论

    `‖u - p_h‖ ≤ (C_app + C_cons / β) · h^k · semi u`。

证明就是 `energy_error_of_infsup` 的一次调用（`herr` 由粘合引理 1 供应）。

诚实口径：这里 `V = Fin C → ℚ` 的范数是**离散 sup 范数**（对单元平均向量），不是
`energyNorm faces ηs` 的跳半范数——后者是**半范数**（常数场在核内，见
`NormBridge.energyNorm_constField_zero`），不能作 `NormedAddCommGroup` 的范数，而抽象
模板在 `discrete_error_of_infsup` 里需要 `norm_pos_iff`（真范数）。因此「能量范数」在
本条件定理里以抽象模板的 `‖·‖`（真范数）呈现；跳/能量部分的稳定性由假设 (A5) inf–sup
（关于 SIPG 型 `a_h`）承载，具体跳范数等价性留待 `hgradCtrl`（G2）与 Poisson 型嵌入。
解析输入 (A4)/(A5)/(A6) 与误差方程均为显式 binder，0 `sorry`/`admit`/`axiom`。

红灯断言：`lake env lean HOFVM/EnergyEndToEnd.lean` 退出 0，`#print axioms` 仅列
`propext` / `Classical.choice` / `Quot.sound`。
-/

namespace HOFVM

open AssembleProbe Matrix HOFVM.EndToEndProbe

/-! ## 0. 具体对象：castVec / a_h / R_h -/

/-- 单元平均向量 `Fin C → ℚ` 到 `Fin C → ℝ` 的 cast。 -/
def castVec {C : ℕ} (u : Fin C → ℚ) : Fin C → ℝ := fun K => (((u K : ℚ) : ℝ))

/-- **消元双线性型**（具体 `a_h`，对应 `EnergyInfSup` 的 `a_h : V → V → ℝ`）：
    状态 `v` 经重构算子 `recon` 升为 `CellMom` 场，测试 `w` 取分片常数场
    `constField w`（FVM 测试类，0 阶矩代表）。 -/
def a_h {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (recon : (Fin C → ℚ) → (Fin C → CellMom))
    (v w : Fin C → ℚ) : ℝ :=
  aH Λ ηs faces (recon v) (constField w)

/-- **残差泛函**（具体 `R_h`，对应 `EnergyInfSup` 的 `R_h : V → V → ℝ`）：
    `truncationResidual A (castVec u) rhs` 与单元均值 `meansOf (constField w)` 的配对，
    取负以匹配抽象 `ErrorEquation` 的符号约定 `a_h(e,w) = -R_h u w`。
    `u` 是真解单元平均（经 cast 进入 ℝ 口径的 `truncationResidual`）。 -/
def R_h {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) (rhs : Fin C → ℝ)
    (u w : Fin C → ℚ) : ℝ :=
  -∑ K : Fin C, truncationResidual A (castVec u) rhs K * meansOf (constField w) K

/-! ## 1. 面缺陷匹配 ⇒ 反对称（`hanti` 的 discharge） -/

/-- `faceDefectMatch`（面缺陷是面通量的反对称化）推出逐面反对称
    `D(r_f, l_f) = -D(l_f, r_f)`，这正是 `residualMeans_pairing_jump` 所需的 `hanti`。 -/
theorem faceDefectMatch_antisym {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e : Fin C → CellMom) (D : Fin C → Fin C → ℝ)
    (hmatch : DualNormConsistency.faceDefectMatch Λ ηs faces e D) :
    ∀ f : Fin F, D (faces f).right (faces f).left = -D (faces f).left (faces f).right := by
  intro f
  rcases hmatch f with ⟨h1, h2⟩
  rw [h2, h1]

/-! ## 2. 粘合引理 1：误差方程右端 = 残差泛函（用 `aH_eq_residual_pairing`） -/

/-- **粘合 1**（式 26 = 式 31 的 constField 实例）：在 `hrow`（矩阵口径：残差行和 =
    逐面有向缺陷和）+ `hmatch`（面缺陷 = 面通量反对称化）下，
    `a_h (I_h u - p_h) w = -R_h u w`。即：抽象的 `ErrorEquation` 对具体 `R_h` 成立，
    且右端正是 `DualNormConsistency.aH_eq_residual_pairing` 给出的残差配对。 -/
theorem error_eq_residual_pairing {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (recon : (Fin C → ℚ) → (Fin C → CellMom))
    (A : Matrix (Fin C) (Fin C) ℝ) (rhs : Fin C → ℝ)
    (I_h : (Fin C → ℚ) → (Fin C → ℚ)) (u p_h : Fin C → ℚ) (w : Fin C → ℚ)
    (D : Fin C → Fin C → ℝ)
    (hrow : ∀ K : Fin C, truncationResidual A (castVec u) rhs K
        = directedDefectSum (leftOf faces) (rightOf faces) D K)
    (hmatch : DualNormConsistency.faceDefectMatch Λ ηs faces (recon (I_h u - p_h)) D) :
    a_h Λ ηs faces recon (I_h u - p_h) w = -R_h A rhs u w := by
  unfold a_h R_h
  rw [DualNormConsistency.aH_eq_residual_pairing Λ ηs faces (recon (I_h u - p_h)) A
    (castVec u) rhs w D hrow hmatch]
  simp

/-! ## 3. 粘合引理 2：残差泛函 = 面缺陷望远镜（用 `residualMeans_pairing_jump`） -/

/-- 常数矩测试场的 `meansOf` 差分等于该面测试跳的 ℝ cast。 -/
theorem meansOf_constField_sub_eq_faceJump {C F n p : ℕ}
    (faces : Fin F → FaceCtx C n p) (w : Fin C → ℚ) (f : Fin F) :
    meansOf (constField w) (leftOf faces f) - meansOf (constField w) (rightOf faces f)
      = (((faceJump faces (constField w) f : ℚ) : ℝ)) := by
  simp [meansOf, leftOf, rightOf, constField, constMom, faceJump_constField faces w f]

/-- **粘合 2**（面缺陷望远镜）：在 `hrow` + `hanti`（逐面反对称，可由 `hmatch` 推出）下，
    残差泛函 `R_h u w` 等于 `-defectPairing (canonical D) faces (constField w)`，其中
    `canonical D` 是 `fun f => D (left f) (right f)`。这使 `DualConsistent R_h`（假设 A6）
    成为一个关于「面缺陷 × 测试跳」望远镜的陈述，而非凭空断言。 -/
theorem R_h_eq_neg_defectPairing {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (A : Matrix (Fin C) (Fin C) ℝ) (rhs : Fin C → ℝ) (u w : Fin C → ℚ)
    (D : Fin C → Fin C → ℝ)
    (hrow : ∀ K : Fin C, truncationResidual A (castVec u) rhs K
        = directedDefectSum (leftOf faces) (rightOf faces) D K)
    (hanti : ∀ f : Fin F, D (rightOf faces f) (leftOf faces f)
        = -D (leftOf faces f) (rightOf faces f)) :
    R_h A rhs u w
      = -defectPairing (fun f : Fin F => D (leftOf faces f) (rightOf faces f))
          faces (constField w) := by
  unfold R_h
  rw [DualNormConsistency.residualMeans_pairing_jump A (castVec u) rhs w
    (leftOf faces) (rightOf faces) D hrow hanti]
  apply congrArg Neg.neg
  unfold defectPairing
  apply Finset.sum_congr rfl
  intro f _
  rw [meansOf_constField_sub_eq_faceJump faces w f]

/-! ## 4. 主定理：具体端到端能量收敛（实例化 `energy_error_of_infsup`） -/

/-- **Theorem 8（端到端，inf–sup 路线，具体实例化）**：

    给定 HOFVM 方案的消元双线性型 `a_h`、残差泛函 `R_h`（= `truncationResidual` 与
    `meansOf` 的配对，取负）、重构 `I_h` 与真解 `u`，若
    * (A4) 逼近：`Approximates I_h semi u C_app h k`；
    * (A5) 离散 inf–sup：`InfSup (a_h Λ ηs faces recon) β`；
    * (A6) 对偶范数一致性：`DualConsistent (R_h A rhs) semi u C_cons h k`；
    * 误差方程闭合：`hrow`（矩阵口径残差 = 逐面缺陷和）+ `hmatch`（面缺陷 = 面通量
      反对称化）——经粘合引理 `error_eq_residual_pairing` 供应 `ErrorEquation`；
    则 `‖u - p_h‖ ≤ (C_app + C_cons / β) · h^k · semi u`。

    证明是 `energy_error_of_infsup` 的一次调用。 -/
theorem hofvm_energy_convergence {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (recon : (Fin C → ℚ) → (Fin C → CellMom))
    (A : Matrix (Fin C) (Fin C) ℝ) (rhs : Fin C → ℝ) (D : Fin C → Fin C → ℝ)
    (I_h : (Fin C → ℚ) → (Fin C → ℚ)) (semi : (Fin C → ℚ) → ℝ)
    (u p_h : Fin C → ℚ) (C_app C_cons β h : ℝ) (k : ℕ)
    (hβ : 0 < β) (hCcons : 0 ≤ C_cons) (hh : 0 ≤ h) (hsemi : 0 ≤ semi u)
    (happrox : Approximates I_h semi u C_app h k)
    (hinf : InfSup (a_h Λ ηs faces recon) β)
    (hcons : DualConsistent (R_h A rhs) semi u C_cons h k)
    (hrow : ∀ K : Fin C, truncationResidual A (castVec u) rhs K
        = directedDefectSum (leftOf faces) (rightOf faces) D K)
    (hmatch : DualNormConsistency.faceDefectMatch Λ ηs faces (recon (I_h u - p_h)) D) :
    ‖u - p_h‖ ≤ (C_app + C_cons / β) * h ^ k * semi u := by
  have herr : ErrorEquation (a_h Λ ηs faces recon) I_h (R_h A rhs) u p_h := by
    intro w
    exact error_eq_residual_pairing Λ ηs faces recon A rhs I_h u p_h w D hrow hmatch
  exact energy_error_of_infsup (a_h Λ ηs faces recon) I_h (R_h A rhs) semi u p_h
    C_app C_cons β h k hβ hCcons hh hsemi happrox hinf hcons herr

end HOFVM

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.faceDefectMatch_antisym
#print axioms HOFVM.error_eq_residual_pairing
#print axioms HOFVM.meansOf_constField_sub_eq_faceJump
#print axioms HOFVM.R_h_eq_neg_defectPairing
#print axioms HOFVM.hofvm_energy_convergence
