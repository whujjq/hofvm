/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
G3 装配义务：行/面识别 `assembledMatrix ↔ sipgFlux`（矩阵口径 → 能量口径）
================================================================================

F1 DualCalMatch 的定义层（`HOFVM/DualCalMatch.lean`）已闭合：给定单值 SIPG 误差面通量
`F̂_f := errFaceFlux Λ ηs faces e f`（`sipgFlux` 在误差矩上的实例，`nstar` 版本），
`dualCalDefect`（反对称化）满足 `DualCalMatch`。本探针闭合**装配层**义务：证明
实际装配算子（`elimIntegratedFlux` = `integratedSipgFlux`，`integratedNormal` 版本）
的逐面有向贡献被识别为 `errFaceFlux`（单值 SIPG 通量），并把 `directedDefectSum` /
`faceContrib`（矩阵口径）接到 `errFaceFlux`（能量口径）。

**诚实结论（关键）**：

1. 字面恒等 `physicalFluxDefect = errFaceFlux` 为假——`physicalFluxDefect =
   integratedSipgFlux − exactPhysicalFlux` 是「通量 − 精确物理通量」的**缺陷**，而
   `errFaceFlux = sipgFlux` 是**通量本身**；二者概念不同对象。
2. 即便在通量层面，`integratedSipgFlux`（真边法向 `integratedNormal` + 平均保持重构
   `gradAvg`/`reconstructAvg`）与 `sipgFlux`（`nstar` + 点重构 `gradP`/`reconstruct`）
   也逐面不同——本文件给出精确反例（`sipgFlux = −1/3` 而 `integratedSipgFlux = 0`）。
3. 因此行/面识别需要**显式对齐前提**（修正前提）：
   (a) 法向对齐 `nstar v σ = integratedNormal v σ`；
   (b) 梯度重构对齐 `gradAvg = gradP`（两侧中点）；
   (c) 重构对齐 `reconstructAvg = reconstruct`（两侧中点）。
   在这三条下，装配逐面通量 = 单值 SIPG 通量 = `errFaceFlux`，且 canonical 有向缺陷
   `dualCalDefect` 是装配通量的反对称化，满足 `DualCalMatch`。

红灯断言：`lake env lean /tmp/g3b_rowface.lean` 退出 0，无 sorry/admit/axiom，
`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。
-/
import HOFVM.DualCalMatch
import HOFVM.AssemblyConsistency

set_option linter.unusedVariables false

namespace HOFVM.RowFaceIdentification

open CMath Matrix HOFVM.HrowBridgeProbe HOFVM.EndToEndProbe AssembleProbe HOFVM.DualCalMatch

/-! ## 1. 通量口径桥（修正前提下的逐面恒等） -/

/-- **通量口径桥**：在「`nstar` = 真边法向 `integratedNormal`」+「平均保持重构 = 点重构」
   的对齐假设下，`integratedSipgFlux`（矩阵口径，装配算子 `elimIntegratedFlux` 的内核）
   与 `sipgFlux`（能量口径，`errFaceFlux` 的内核）逐面相等。 -/
theorem integratedSipgFlux_eq_sipgFlux (η : ℚ) (dK dL : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hn : nstar v σ = integratedNormal v σ)
    (hgradK : gradAvg dK v (cellMid v σ) = gradP dK v (cellMid v σ))
    (hgradL : gradAvg dL w (cellMid w τ) = gradP dL w (cellMid w τ))
    (hreconK : reconstructAvg dK v (cellMid v σ) = reconstruct dK v (cellMid v σ))
    (hreconL : reconstructAvg dL w (cellMid w τ) = reconstruct dL w (cellMid w τ)) :
    integratedSipgFlux η dK dL Λ v σ w τ = sipgFlux η dK dL Λ v σ w τ := by
  unfold integratedSipgFlux
  rw [← hn, hgradK, hgradL, hreconK, hreconL]
  rfl

/-! ## 2. 装配逐面通量 = 单值 SIPG 误差面通量（行/面识别的核心） -/

/-- **行/面识别（核心定理）**：实际装配算子的逐面通量（`elimIntegratedFlux`）在误差场
    `e`（`elimMom R u K = e K`）上的值 = 能量口径单值 SIPG 误差面通量 `errFaceFlux`。
    前提恰是上节三条对齐（法向 + 两侧梯度/重构对齐）。 -/
theorem elimIntegratedFlux_eq_errFaceFlux {C F n p N : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ)
    (e : Fin C → CellMom) (he : ∀ K : Fin C, elimMom R u K = e K)
    (hnormal : ∀ f : Fin F, nstar (faces f).v (faces f).σ
        = integratedNormal (faces f).v (faces f).σ)
    (hgrad : ∀ f : Fin F,
        gradAvg (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ)
          = gradP (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ))
    (hgrad' : ∀ f : Fin F,
        gradAvg (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ)
          = gradP (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ))
    (hrecon : ∀ f : Fin F,
        reconstructAvg (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ)
          = reconstruct (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ))
    (hrecon' : ∀ f : Fin F,
        reconstructAvg (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ)
          = reconstruct (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ))
    (f : Fin F) :
    elimIntegratedFlux (ηs f) Λ (faces f).v (faces f).σ (faces f).w (faces f).τ R u
        (faces f).left (faces f).right
      = errFaceFlux Λ ηs faces e f := by
  unfold elimIntegratedFlux errFaceFlux
  rw [he (faces f).left, he (faces f).right]
  exact integratedSipgFlux_eq_sipgFlux (ηs f) (e (faces f).left) (e (faces f).right) Λ
    (faces f).v (faces f).σ (faces f).w (faces f).τ
    (hnormal f) (hgrad f) (hgrad' f) (hrecon f) (hrecon' f)

/-! ## 3. 装配有向缺陷（反对称化）满足 DualCalMatch -/

/-- 装配逐面通量的 ℝ cast。 -/
def assembledFhat {C F n p N : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ)
    (f : Fin F) : ℝ :=
  ((elimIntegratedFlux (ηs f) Λ (faces f).v (faces f).σ (faces f).w (faces f).τ R u
      (faces f).left (faces f).right : ℚ) : ℝ)

/-- 装配有向面缺陷：装配逐面通量 `assembledFhat` 的反对称化（同 `dualCalDefect` 结构）。 -/
def assembledDualDefect {C F n p N : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ) :
    Fin C → Fin C → ℝ :=
  fun K L =>
    ∑ f : Fin F,
      ((if (faces f).left = K ∧ (faces f).right = L then
          assembledFhat Λ ηs faces R u f else 0)
        - (if (faces f).right = K ∧ (faces f).left = L then
          assembledFhat Λ ηs faces R u f else 0))

/-- 对齐假设下，装配逐面通量 = 误差面通量（ℝ cast）。 -/
theorem assembledFhat_eq_Fhat {C F n p N : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ)
    (e : Fin C → CellMom) (he : ∀ K : Fin C, elimMom R u K = e K)
    (hnormal : ∀ f : Fin F, nstar (faces f).v (faces f).σ
        = integratedNormal (faces f).v (faces f).σ)
    (hgrad : ∀ f : Fin F,
        gradAvg (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ)
          = gradP (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ))
    (hgrad' : ∀ f : Fin F,
        gradAvg (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ)
          = gradP (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ))
    (hrecon : ∀ f : Fin F,
        reconstructAvg (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ)
          = reconstruct (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ))
    (hrecon' : ∀ f : Fin F,
        reconstructAvg (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ)
          = reconstruct (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ))
    (f : Fin F) :
    assembledFhat Λ ηs faces R u f = Fhat Λ ηs faces e f := by
  unfold assembledFhat Fhat
  rw [elimIntegratedFlux_eq_errFaceFlux Λ ηs faces R u e he hnormal hgrad hgrad' hrecon hrecon' f]

/-- 装配有向缺陷 = canonical 有向缺陷（`dualCalDefect`，`errFaceFlux` 的反对称化）。 -/
theorem assembledDualDefect_eq_dualCalDefect {C F n p N : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ)
    (e : Fin C → CellMom) (he : ∀ K : Fin C, elimMom R u K = e K)
    (hnormal : ∀ f : Fin F, nstar (faces f).v (faces f).σ
        = integratedNormal (faces f).v (faces f).σ)
    (hgrad : ∀ f : Fin F,
        gradAvg (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ)
          = gradP (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ))
    (hgrad' : ∀ f : Fin F,
        gradAvg (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ)
          = gradP (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ))
    (hrecon : ∀ f : Fin F,
        reconstructAvg (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ)
          = reconstruct (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ))
    (hrecon' : ∀ f : Fin F,
        reconstructAvg (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ)
          = reconstruct (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ))
    (K L : Fin C) :
    assembledDualDefect Λ ηs faces R u K L = dualCalDefect Λ ηs faces e K L := by
  unfold assembledDualDefect dualCalDefect
  apply Finset.sum_congr rfl
  intro f _
  rw [assembledFhat_eq_Fhat Λ ηs faces R u e he hnormal hgrad hgrad' hrecon hrecon' f]

/-- **G3 闭合（装配层）**：实际装配算子的有向面缺陷 `assembledDualDefect`（装配逐面通量
    的反对称化）在良构面表 + 对齐假设下满足 `DualCalMatch`——即
    `D(l_f,r_f)=errFaceFlux f`、`D(r_f,l_f)=−errFaceFlux f`。
    这是矩阵口径「行/面识别」与能量口径「单值 SIPG 误差通量」的对接定理。 -/
theorem assembled_dualCalMatch {C F n p N : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ)
    (e : Fin C → CellMom) (he : ∀ K : Fin C, elimMom R u K = e K)
    (hWF : FaceWellFormed faces)
    (hnormal : ∀ f : Fin F, nstar (faces f).v (faces f).σ
        = integratedNormal (faces f).v (faces f).σ)
    (hgrad : ∀ f : Fin F,
        gradAvg (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ)
          = gradP (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ))
    (hgrad' : ∀ f : Fin F,
        gradAvg (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ)
          = gradP (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ))
    (hrecon : ∀ f : Fin F,
        reconstructAvg (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ)
          = reconstruct (e (faces f).left) (faces f).v (cellMid (faces f).v (faces f).σ))
    (hrecon' : ∀ f : Fin F,
        reconstructAvg (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ)
          = reconstruct (e (faces f).right) (faces f).w (cellMid (faces f).w (faces f).τ)) :
    DualCalMatch Λ ηs faces e (assembledDualDefect Λ ηs faces R u) := by
  have hext : assembledDualDefect Λ ηs faces R u = dualCalDefect Λ ηs faces e := by
    funext K L
    exact assembledDualDefect_eq_dualCalDefect Λ ηs faces R u e he hnormal hgrad hgrad'
      hrecon hrecon' K L
  rw [hext]
  exact dualCalMatch_of_wellFormed Λ ηs faces e hWF

/-! ## 4. 矩阵口径 `directedDefectSum`/`faceContrib` ↔ 能量口径 `errFaceFlux` -/

/-- **行/面识别（矩阵口径 directedDefectSum = errFaceFlux 逐面定向和）**：
    取 canonical 有向缺陷 `dualCalDefect`（`errFaceFlux` 的反对称化），矩阵口径的逐面
    缺陷和 `directedDefectSum` 精确等于「左胞 +errFaceFlux、右胞 −errFaceFlux」的定向面
    贡献——即装配矩阵行残差被识别为单值 SIPG 误差面通量。前提仅 `FaceWellFormed`。 -/
theorem directedDefectSum_dualCalDefect {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e : Fin C → CellMom) (hWF : FaceWellFormed faces) (K : Fin C) :
    AssembleProbe.directedDefectSum (leftOf faces) (rightOf faces)
        (dualCalDefect Λ ηs faces e) K
      = ∑ f : Fin F, ((if (faces f).left = K then Fhat Λ ηs faces e f else 0)
          + (if (faces f).right = K then -Fhat Λ ηs faces e f else 0)) := by
  unfold AssembleProbe.directedDefectSum AssembleProbe.faceContrib
  simp only [leftOf, rightOf]
  apply Finset.sum_congr rfl
  intro f _
  rw [dualCalDefect_left_right Λ ηs faces e hWF f,
      dualCalDefect_right_left Λ ηs faces e hWF f]
  rfl

/-! ## 5. 反例：无对齐假设时，字面行/面识别为假 -/

/-- `integratedNormal`（真边法向）在参考三角形上的值 = `(0, 2)`。 -/
theorem integratedNormal_tri0 : integratedNormal tri 0 = ![0, 2] := by
  funext i
  fin_cases i <;> norm_num [integratedNormal, rot90, edgeVector, tri, fr0]

/-- `gradAvg linMom`（平均保持重构梯度，H=0 故与 `gradP` 同值）在参考三角形上 = `(1,0)`。 -/
theorem gradAvg_linMom_tri0 : gradAvg linMom tri (cellMid tri 0) = ![1, 0] := by
  funext i
  fin_cases i <;> simp [gradAvg, linMom]

/-- 常数矩的 `gradAvg` 为零。 -/
theorem gradAvg_constMom_zero (c : ℚ) {n : ℕ} (v : Fin n → Pt) (x : Pt) (i : Fin 2) :
    gradAvg (constMom c) v x i = 0 := by
  fin_cases i <;> simp [gradAvg, constMom]

/-- 常数矩平均保持重构梯度在参考三角形上为零向量。 -/
theorem gradAvg_constMom_tri0 : gradAvg (constMom 0) tri (cellMid tri 0) = ![0, 0] := by
  funext i
  fin_cases i <;> simp [gradAvg, constMom]

/-- 参考数据下 `sipgFlux`（能量口径，`nstar`）的精确值 = `−1/3`。 -/
theorem sipgFlux_val :
    sipgFlux 0 linMom (constMom 0) ΛI tri 0 tri 0 = -(1 / 3 : ℚ) := by
  unfold sipgFlux
  rw [gradP_linMom_tri0]
  have hc : gradP (constMom 0) tri (cellMid tri 0) = ![0, 0] := by
    funext i
    fin_cases i <;> simp [gradP, constMom]
  rw [hc, matvec_ΛI, matvec_ΛI, nstar_tri0]
  norm_num [dot, Pi.add_apply, Pi.div_apply, Pi.ofNat_apply]

/-- 参考数据下 `integratedSipgFlux`（矩阵口径，`integratedNormal`）的精确值 = `0`。 -/
theorem integratedSipgFlux_val :
    integratedSipgFlux 0 linMom (constMom 0) ΛI tri 0 tri 0 = 0 := by
  unfold integratedSipgFlux
  rw [gradAvg_linMom_tri0]
  rw [gradAvg_constMom_tri0]
  rw [matvec_ΛI, matvec_ΛI, integratedNormal_tri0]
  norm_num [dot, Pi.add_apply, Pi.div_apply, Pi.ofNat_apply]

/-- **反例（字面行/面识别为假）**：无对齐假设时，
    `sipgFlux`（能量口径，`nstar`）≠ `integratedSipgFlux`（矩阵口径，`integratedNormal`）。
    同数据下 `sipgFlux = −1/3` 而 `integratedSipgFlux = 0`，因为 `nstar tri 0 = (2/3,1/3)`
    与真边法向 `integratedNormal tri 0 = (0,2)` 不共线。故 `elimIntegratedFlux`（装配）
    与 `errFaceFlux`（能量）的**字面**识别无对齐假设时为假。 -/
theorem sipgFlux_ne_integratedSipgFlux :
    sipgFlux 0 linMom (constMom 0) ΛI tri 0 tri 0
      ≠ integratedSipgFlux 0 linMom (constMom 0) ΛI tri 0 tri 0 := by
  rw [sipgFlux_val, integratedSipgFlux_val]
  norm_num

end HOFVM.RowFaceIdentification

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.RowFaceIdentification.integratedSipgFlux_eq_sipgFlux
#print axioms HOFVM.RowFaceIdentification.elimIntegratedFlux_eq_errFaceFlux
#print axioms HOFVM.RowFaceIdentification.assembled_dualCalMatch
#print axioms HOFVM.RowFaceIdentification.directedDefectSum_dualCalDefect
#print axioms HOFVM.RowFaceIdentification.sipgFlux_ne_integratedSipgFlux
