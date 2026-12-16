/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
双口径连接引理探针 /tmp/hrow_bridge.lean
=====================================

目标（hrow 双口径缺口）：
* **矩阵口径 hrowMat**（已证，`AssemblyConsistency.hrow_of_hrhs` / `AssemblyHigh.hrow3/4_of_hrhs`）：
  `∀ K, truncationResidual A uExact rhs K = directedDefectSum left right D K`（ℚ/ℝ 行残差 = 逐面有向缺陷和）。
* **energy 口径 hrow**（EndToEnd 命名 binder）：
  `∀ v : Fin C → CellMom, aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v`。

本探针的结论（0 sorry）：
1. **一般 v 的 hrow 形态为假**（`hrow_general_form_false`）：`aH(e,·)` 不通过跳 `[v]_f` 因子化
   （零跳测试场仍有非零 `aH`），故 `∀ v` 形态对任何 `Dpair` 都不可 discharge。
   精确的一般 v 分解是 `aH_eq_defectPairing_sub_gradPairing`：
   `aH e v = defectPairing(errFaceFlux) faces v − gradPairing e v`，
   hrow 成立 ⇔ `gradPairing e v = 0`（对全部 v）。
2. **精确真形态（FVM 测试类 = 分片常数）**：对 `v = constField c`（0 阶矩代表），
   `gradPairing = 0`（`gradPairing_constField_zero`），主连接引理成立：
   `aH_eq_residual_pairing`：`aH e (constField c) = Σ_K truncationResidual K * meansOf(constField c) K`，
   前提恰是 hrowMat（矩阵口径，hrow_of_hrhs 可 discharge）+ `DualCalMatch`（双口径匹配：有向缺陷 D
   是误差场单值 SIPG 面通量 `errFaceFlux` 的反对称化）——这是**最小缺口 binder**。
3. **hrow binder 的 constField 侧 discharge**：`hrow_constField_canonical`——
   取 `Dpair f = ((errFaceFlux f : ℚ) : ℝ)`（canonical 面缺陷），energy 口径 hrow 在
   constField 测试类上是恒等式；`hDface` 随之化归为 `|errFaceFlux f| ≤ |faceFluxDefectR …|`（分析层）。

cast 链（ℚ → ℝ）：aH 的面和是 ℚ 求和后 `Rat.cast`（aH 定义）；残差侧是 ℝ 求和；
连接用 `Rat.cast_sum/mul/sub`（均 `@[simp, norm_cast]`）交换 cast 与 ∑、*、−。

本探针只写 /tmp，不改 HOFVM/ 正式文件。
编译：cd /Users/jage/AI/hofvm && lake env lean /tmp/hrow_bridge.lean
-/
import HOFVM.EndToEnd

set_option linter.unusedVariables false

namespace HOFVM.HrowBridgeProbe

open CMath AssembleProbe Matrix HOFVM.EndToEndProbe


/-- 误差场 `e` 在面 `f` 的单值 SIPG 面通量 `F̂_f = -{{Λ∇e}}·n + η·[e]`（ℚ 层，
    `sipgFlux` 在误差矩上的实例；物理上即面缺陷载体）。 -/
def errFaceFlux {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) (f : Fin F) : ℚ :=
  sipgFlux (ηs f) (e (faces f).left) (e (faces f).right) Λ
    (faces f).v (faces f).σ (faces f).w (faces f).τ

/-- 测试场梯度-误差跳配对（hrow 形态的**缺口项**）：
    `Σ_f ({{Λ∇v}}·n)_f · [e]_f`。它在 `v` 跳为零时一般**不**为零，故一般 v 的
    `aH e v = defectPairing … v` 因子化为假；对分片常数测试场（`constField`）它恒为零。 -/
noncomputable def gradPairing {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (e v : Fin C → CellMom) : ℝ :=
  Rat.cast (∑ f : Fin F,
    (dot (avgGrad (v (faces f).left) (v (faces f).right) Λ
        (faces f).v (faces f).σ (faces f).w (faces f).τ)
      (nstar (faces f).v (faces f).σ))
      * jump (e (faces f).left) (e (faces f).right)
        (faces f).v (faces f).σ (faces f).w (faces f).τ)

theorem jump_self_zero (d : CellMom) {n : ℕ} (v : Fin n → Pt) (σ : Fin n) :
    jump d d v σ v σ = 0 := by
  simp [jump]

theorem gradP_constMom_zero (c : ℚ) {n : ℕ} (v : Fin n → Pt) (x : Pt) (i : Fin 2) :
    gradP (constMom c) v x i = 0 := by
  fin_cases i <;> simp [gradP, constMom]

/-- 常数矩两侧的平均梯度为零 ⇒ `{{Λ∇const}}·n = 0`。 -/
theorem dot_avgGrad_constMom_zero (cK cL : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) :
    dot (avgGrad (constMom cK) (constMom cL) Λ v σ w τ) (nstar v σ) = 0 := by
  have h1 : gradP (constMom cK) v (cellMid v σ) = fun _ => 0 := by
    funext i
    exact gradP_constMom_zero cK v (cellMid v σ) i
  have h2 : gradP (constMom cL) w (cellMid w τ) = fun _ => 0 := by
    funext i
    exact gradP_constMom_zero cL w (cellMid w τ) i
  unfold avgGrad
  rw [h1, h2]
  unfold dot
  simp [CMath.CellMatrix.matvec, Pi.add_apply, Pi.div_apply, Pi.ofNat_apply]

/-- **一般 v 的面级精确分解**（无假设）：
    `faceTerm(e,v)_f = F̂_f·[v]_f − ({{Λ∇v}}·n)_f·[e]_f`。
    即 SIPG 交叉项拆成「误差通量 × 测试跳」+「测试梯度 × 误差跳」。 -/
theorem faceTerm_general {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (e v : Fin C → CellMom) (f : Fin F) :
    faceTerm Λ ηs faces e v f
      = errFaceFlux Λ ηs faces e f * faceJump faces v f
        - (dot (avgGrad (v (faces f).left) (v (faces f).right) Λ
              (faces f).v (faces f).σ (faces f).w (faces f).τ)
            (nstar (faces f).v (faces f).σ))
          * jump (e (faces f).left) (e (faces f).right)
              (faces f).v (faces f).σ (faces f).w (faces f).τ := by
  simp only [faceTerm, errFaceFlux, sipgA, sipgFlux, faceJump, jump, avgGrad]
  ring

/-- **一般 v 的全局精确分解**（无假设）：
    `aH e v = defectPairing(errFaceFlux) faces v − gradPairing e v`。
    hrow（energy 口径）成立 ⇔ `gradPairing e v = 0`；这是最小缺口的精确 statement。 -/
theorem aH_eq_defectPairing_sub_gradPairing {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e v : Fin C → CellMom) :
    aH Λ ηs faces e v
      = defectPairing (fun f : Fin F => ((errFaceFlux Λ ηs faces e f : ℚ) : ℝ)) faces v
        - gradPairing Λ ηs faces e v := by
  have hsum : (∑ f : Fin F, faceTerm Λ ηs faces e v f)
      = (∑ f : Fin F, errFaceFlux Λ ηs faces e f * faceJump faces v f)
        - (∑ f : Fin F,
            (dot (avgGrad (v (faces f).left) (v (faces f).right) Λ
                (faces f).v (faces f).σ (faces f).w (faces f).τ)
              (nstar (faces f).v (faces f).σ))
              * jump (e (faces f).left) (e (faces f).right)
                (faces f).v (faces f).σ (faces f).w (faces f).τ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => faceTerm_general Λ ηs faces e v f
  have hd : ((∑ f : Fin F, errFaceFlux Λ ηs faces e f * faceJump faces v f : ℚ) : ℝ)
      = defectPairing (fun f : Fin F => ((errFaceFlux Λ ηs faces e f : ℚ) : ℝ)) faces v := by
    unfold defectPairing
    simp only [Rat.cast_sum, Rat.cast_mul]
  have hg : (Rat.cast (∑ f : Fin F,
        (dot (avgGrad (v (faces f).left) (v (faces f).right) Λ
            (faces f).v (faces f).σ (faces f).w (faces f).τ)
          (nstar (faces f).v (faces f).σ))
          * jump (e (faces f).left) (e (faces f).right)
            (faces f).v (faces f).σ (faces f).w (faces f).τ) : ℝ)
      = gradPairing Λ ηs faces e v := rfl
  show ((∑ f : Fin F, faceTerm Λ ηs faces e v f : ℚ) : ℝ) = _
  rw [hsum, Rat.cast_sub, hd, hg]

/-! ## 1. constField 测试类上的面级分解（gradPairing 消失） -/

/-- **面级恒等（FVM 测试类）**：测试场取分片常数 `constField c` 时，
    `faceTerm(e, constField c)_f = F̂_f · (c_{left} − c_{right})`。
    证明：常数矩的 `avgGrad = 0`（交叉梯度项消失）、`[const] = c_l − c_r`。 -/
theorem faceTerm_constField {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) (c : Fin C → ℚ) (f : Fin F) :
    faceTerm Λ ηs faces e (constField c) f
      = errFaceFlux Λ ηs faces e f * (c (faces f).left - c (faces f).right) := by
  have hj : jump (constMom (c (faces f).left)) (constMom (c (faces f).right))
      (faces f).v (faces f).σ (faces f).w (faces f).τ
      = c (faces f).left - c (faces f).right := by
    unfold jump
    rw [reconstruct_constMom, reconstruct_constMom]
  have hd := dot_avgGrad_constMom_zero (c (faces f).left) (c (faces f).right) Λ
    (faces f).v (faces f).σ (faces f).w (faces f).τ
  show sipgA (ηs f) (e (faces f).left) (e (faces f).right)
      (constMom (c (faces f).left)) (constMom (c (faces f).right))
      Λ (faces f).v (faces f).σ (faces f).w (faces f).τ
    = errFaceFlux Λ ηs faces e f * (c (faces f).left - c (faces f).right)
  simp only [sipgA]
  rw [hj, hd]
  simp only [jump, errFaceFlux, sipgFlux, avgGrad]
  ring

/-- **aH 展开（FVM 测试类）**：`aH e (constField c) = ((Σ_f F̂_f·(c_l − c_r) : ℚ) : ℝ)`。 -/
theorem aH_constField {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) (c : Fin C → ℚ) :
    aH Λ ηs faces e (constField c)
      = ((∑ f : Fin F, errFaceFlux Λ ηs faces e f
          * (c (faces f).left - c (faces f).right) : ℚ) : ℝ) := by
  show ((∑ f : Fin F, faceTerm Λ ηs faces e (constField c) f : ℚ) : ℝ) = _
  exact_mod_cast (Finset.sum_congr rfl fun f _ => faceTerm_constField Λ ηs faces e c f)

/-- constField 测试类上 gradPairing 恒为零（`{{Λ∇const}}·n = 0`）。 -/
theorem gradPairing_constField_zero {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) (c : Fin C → ℚ) :
    gradPairing Λ ηs faces e (constField c) = 0 := by
  show (Rat.cast (∑ f : Fin F,
      (dot (avgGrad (constMom (c (faces f).left)) (constMom (c (faces f).right)) Λ
          (faces f).v (faces f).σ (faces f).w (faces f).τ)
        (nstar (faces f).v (faces f).σ))
        * jump (e (faces f).left) (e (faces f).right)
          (faces f).v (faces f).σ (faces f).w (faces f).τ) : ℝ) = 0
  have hq : (∑ f : Fin F,
      (dot (avgGrad (constMom (c (faces f).left)) (constMom (c (faces f).right)) Λ
          (faces f).v (faces f).σ (faces f).w (faces f).τ)
        (nstar (faces f).v (faces f).σ))
        * jump (e (faces f).left) (e (faces f).right)
          (faces f).v (faces f).σ (faces f).w (faces f).τ) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    rw [dot_avgGrad_constMom_zero (c (faces f).left) (c (faces f).right) Λ
      (faces f).v (faces f).σ (faces f).w (faces f).τ]
    ring
  rw [hq]
  simp

/-- **defectPairing 在 constField 测试类上**：`Δ` 与测试跳的配对 = `Δ_f·(c_l − c_r)`。 -/
theorem defectPairing_constField {C F n p : ℕ} (Δ : Fin F → ℝ)
    (faces : Fin F → FaceCtx C n p) (c : Fin C → ℚ) :
    defectPairing Δ faces (constField c)
      = ∑ f : Fin F, Δ f * (((c (faces f).left - c (faces f).right : ℚ) : ℝ)) := by
  unfold defectPairing
  apply Finset.sum_congr rfl
  intro f _
  rw [faceJump_constField]

/-! ## 2. 残差侧：hrow（矩阵口径）⇒ 残差×均值 = 有向缺陷的面重排 -/

/-- `ite` 提取（左端点）：`Σ_K (if l = K then a else 0)·m K = a·m l`。 -/
theorem sum_ite_left {C F : ℕ} (left right : Fin F → Fin C) (D : Fin C → Fin C → ℝ)
    (m : Fin C → ℝ) (σ : Fin F) :
    ∑ K : Fin C, (if left σ = K then D (left σ) (right σ) else 0) * m K
      = D (left σ) (right σ) * m (left σ) := by
  have h : ∀ K : Fin C,
      (if left σ = K then D (left σ) (right σ) else 0) * m K
        = if left σ = K then D (left σ) (right σ) * m K else (0 : ℝ) := by
    intro K
    by_cases hk : left σ = K <;> simp [hk]
  simp_rw [h]
  exact Finset.sum_ite_eq_of_mem (Finset.univ : Finset (Fin C)) (left σ)
    (fun K => D (left σ) (right σ) * m K) (Finset.mem_univ _)

/-- `ite` 提取（右端点）：`Σ_K (if r = K then b else 0)·m K = b·m r`。 -/
theorem sum_ite_right {C F : ℕ} (left right : Fin F → Fin C) (D : Fin C → Fin C → ℝ)
    (m : Fin C → ℝ) (σ : Fin F) :
    ∑ K : Fin C, (if right σ = K then D (right σ) (left σ) else 0) * m K
      = D (right σ) (left σ) * m (right σ) := by
  have h : ∀ K : Fin C,
      (if right σ = K then D (right σ) (left σ) else 0) * m K
        = if right σ = K then D (right σ) (left σ) * m K else (0 : ℝ) := by
    intro K
    by_cases hk : right σ = K <;> simp [hk]
  simp_rw [h]
  exact Finset.sum_ite_eq_of_mem (Finset.univ : Finset (Fin C)) (right σ)
    (fun K => D (right σ) (left σ) * m K) (Finset.mem_univ _)

/-- **求和重排（无假设）**：有向缺陷行和 × 单元测试值 = 按面两侧配对。
    `Σ_K (Σ_σ faceContrib K σ)·m K = Σ_σ [D(l,r)·m l + D(r,l)·m r]`。 -/
theorem directedDefectSum_pairing_regroup {C F : ℕ} (left right : Fin F → Fin C)
    (D : Fin C → Fin C → ℝ) (m : Fin C → ℝ) :
    ∑ K : Fin C, directedDefectSum left right D K * m K
      = ∑ f : Fin F, (D (left f) (right f) * m (left f)
          + D (right f) (left f) * m (right f)) := by
  have h1 : ∀ K : Fin C, directedDefectSum left right D K * m K
      = ∑ σ : Fin F, faceContrib left right D K σ * m K := by
    intro K
    unfold directedDefectSum
    exact Finset.sum_mul _ _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have hexp : ∀ K : Fin C, faceContrib left right D K σ
      = (if left σ = K then D (left σ) (right σ) else 0)
        + (if right σ = K then D (right σ) (left σ) else 0) := by
    intro K
    by_cases h1 : left σ = K
    · by_cases h2 : right σ = K <;> simp [faceContrib, h1, h2]
    · by_cases h2 : right σ = K <;> simp [faceContrib, h1, h2]
  have h3 : ∀ K : Fin C,
      ((if left σ = K then D (left σ) (right σ) else 0)
        + (if right σ = K then D (right σ) (left σ) else 0)) * m K
        = (if left σ = K then D (left σ) (right σ) else 0) * m K
          + (if right σ = K then D (right σ) (left σ) else 0) * m K := by
    intro K
    exact add_mul _ _ _
  simp_rw [hexp, h3]
  rw [Finset.sum_add_distrib, sum_ite_left left right D m σ, sum_ite_right left right D m σ]

/-- **hrow（矩阵口径）⇒ 残差×均值重排**：
    `Σ_K truncationResidual K · meansOf(constField c) K
     = Σ_f [D(l,r)·c̄_l + D(r,l)·c̄_r]`（c̄ = ℚ→ℝ cast）。 -/
theorem residualMeans_pairing {C F : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (c : Fin C → ℚ)
    (left right : Fin F → Fin C) (D : Fin C → Fin C → ℝ)
    (hrow : ∀ K : Fin C, truncationResidual A uExact rhs K
        = directedDefectSum left right D K) :
    ∑ K : Fin C, truncationResidual A uExact rhs K * meansOf (constField c) K
      = ∑ K : Fin C, directedDefectSum left right D K * (((c K : ℚ) : ℝ)) := by
  apply Finset.sum_congr rfl
  intro K _
  rw [hrow K]
  rfl

/-! ## 3. hrow binder（energy 口径）在 constField 测试类上的 discharge -/

/-- **hrow 的 constField 侧 discharge（canonical Dpair）**：
    取 `Dpair f = ((errFaceFlux … f : ℚ) : ℝ)`（误差场单值面通量的 ℝ cast），
    则 `aH e (constField c) = defectPairing Dpair faces (constField c)` 恒成立。
    `hDface`（EndToEnd）随之化归为该 canonical Dpair 的面缺陷界
    `|errFaceFlux f| ≤ |faceFluxDefectR …|`（分析层，仍作 binder）。 -/
theorem hrow_constField_canonical {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) (c : Fin C → ℚ) :
    aH Λ ηs faces e (constField c)
      = defectPairing (fun f : Fin F => ((errFaceFlux Λ ηs faces e f : ℚ) : ℝ))
          faces (constField c) := by
  rw [aH_constField, defectPairing_constField]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]

/-! ## 4. 主连接引理（constField 测试类，双口径对接） -/

/-- **双口径匹配（最小缺口 binder）**：矩阵口径的有向面缺陷 `D` 是能量口径误差场
    单值 SIPG 面通量 `errFaceFlux` 的**反对称化**：
    `D(l_f, r_f) = F̂_f`、`D(r_f, l_f) = −F̂_f`。

    数学来源：`assembledMatrix` 的行通量与 `sipgFlux` 是同一面通量的两种读法
    （`elimIntegratedFlux`/`physicalFlux` 的面反对称在共享边假设下已证，
    `physicalFlux_antisym`；此处 `nstar` 版本的反对称 + 行/面识别仍待装配细节）。
    这是双口径缺口里**唯一**无法由现有引理组合出的部分。 -/
def DualCalMatch {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) (D : Fin C → Fin C → ℝ) : Prop :=
  ∀ f : Fin F,
    D (faces f).left (faces f).right = ((errFaceFlux Λ ηs faces e f : ℚ) : ℝ)
      ∧ D (faces f).right (faces f).left = -((errFaceFlux Λ ηs faces e f : ℚ) : ℝ)

/-- **主连接引理（双口径桥，constField 测试类）**：

    `aH Λ ηs faces e (constField c)
       = Σ_K truncationResidual A uExact rhs K · meansOf (constField c) K`

    前提恰两个：
    * `hrow`（矩阵口径 hrowMat）：`truncationResidual K = directedDefectSum (leftOf faces)
      (rightOf faces) D K`——由 `AssemblyConsProbe.hrow_of_hrhs` / `hrow_of_assembly` discharge；
    * `hmatch`（`DualCalMatch`，最小缺口）：`D` 是误差面通量的反对称化。

    cast 链：aH 的 ℚ 面和经 `Rat.cast_sum/mul/sub` 与 ℝ 侧残差×均值求和逐项对齐。 -/
theorem aH_eq_residual_pairing {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e : Fin C → CellMom) (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (c : Fin C → ℚ) (D : Fin C → Fin C → ℝ)
    (hrow : ∀ K : Fin C, truncationResidual A uExact rhs K
        = directedDefectSum (leftOf faces) (rightOf faces) D K)
    (hmatch : DualCalMatch Λ ηs faces e D) :
    aH Λ ηs faces e (constField c)
      = ∑ K : Fin C, truncationResidual A uExact rhs K * meansOf (constField c) K := by
  have hsum : ∑ K : Fin C, truncationResidual A uExact rhs K * meansOf (constField c) K
      = ∑ f : Fin F, (((errFaceFlux Λ ηs faces e f : ℚ) : ℝ)
          * (((c (faces f).left : ℚ) : ℝ) - ((c (faces f).right : ℚ) : ℝ))) := by
    rw [residualMeans_pairing A uExact rhs c (leftOf faces) (rightOf faces) D hrow,
      directedDefectSum_pairing_regroup (leftOf faces) (rightOf faces) D
        (fun K => ((c K : ℚ) : ℝ))]
    apply Finset.sum_congr rfl
    intro f _
    simp only [leftOf, rightOf]
    rcases hmatch f with ⟨hm1, hm2⟩
    rw [hm1, hm2]
    ring
  rw [aH_constField, hsum]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]

/-- **meansOf 形式（任务目标形态）**：对一般测试场 `v`，其 0 阶矩代表
    `constField (fun K => (v K).u)` 满足连接恒等；`meansOf v = meansOf (constField (u 分量))`。 -/
theorem aH_eq_residual_pairing_means {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e : Fin C → CellMom) (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (v : Fin C → CellMom) (D : Fin C → Fin C → ℝ)
    (hrow : ∀ K : Fin C, truncationResidual A uExact rhs K
        = directedDefectSum (leftOf faces) (rightOf faces) D K)
    (hmatch : DualCalMatch Λ ηs faces e D) :
    aH Λ ηs faces e (constField (fun K => (v K).u))
      = ∑ K : Fin C, truncationResidual A uExact rhs K * meansOf v K := by
  have h := aH_eq_residual_pairing Λ ηs faces e A uExact rhs
    (fun K => (v K).u) D hrow hmatch
  rw [h]
  apply Finset.sum_congr rfl
  intro K _
  rfl

/-- **两口径配对一致**（连接引理 + canonical hrow 的合成）：
    残差×均值配对 = canonical 面缺陷与测试跳的配对。 -/
theorem pairings_agree {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e : Fin C → CellMom) (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (c : Fin C → ℚ) (D : Fin C → Fin C → ℝ)
    (hrow : ∀ K : Fin C, truncationResidual A uExact rhs K
        = directedDefectSum (leftOf faces) (rightOf faces) D K)
    (hmatch : DualCalMatch Λ ηs faces e D) :
    defectPairing (fun f : Fin F => ((errFaceFlux Λ ηs faces e f : ℚ) : ℝ))
        faces (constField c)
      = ∑ K : Fin C, truncationResidual A uExact rhs K * meansOf (constField c) K := by
  rw [← hrow_constField_canonical Λ ηs faces e c]
  exact aH_eq_residual_pairing Λ ηs faces e A uExact rhs c D hrow hmatch

/-! ## 5. 反例：一般 v 的 hrow 形态（∀ v）为假

单面几何：三角形 `tri = [(0,0),(2,0),(0,2)]`，两侧取同一三角形。
误差场 `err1 = [constMom 1, constMom 0]`（跳 [e] = 1、`{{Λ∇e}} = 0`），
测试场 `test1 = [linMom, linMom]`（`linMom = ⟨u=0, m=(1,0), H=0⟩`：
跳 [v] = 0、`{{Λ∇v}} = (1,0)`）。

* `aH ΛI η1 faces1 err1 test1 = −2/3 ≠ 0`（测试梯度 × 误差跳交叉项）；
* `defectPairing Δ faces1 test1 = 0` 对任何 `Δ`（测试跳为 0）。

故 `∀ v, aH e v = defectPairing Δ v` 对任何 Δ 为假；同例也反驳一般 v 的
`aH e v = Σ_K r_K · meanOf v K`（右侧测试均值 u 分量全为 0）。 -/

def tri : Fin 3 → Pt := ![![0, 0], ![2, 0], ![0, 2]]

def linMom : CellMom := ⟨0, ![1, 0], ⟨0, 0, 0⟩⟩

def test1 : Fin 2 → CellMom := ![linMom, linMom]

def err1 : Fin 2 → CellMom := ![constMom 1, constMom 0]

def faces1 : Fin 1 → FaceCtx 2 3 3 := fun _ => ⟨0, 1, tri, 0, tri, 0⟩

def ΛI : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![0, 1]]

def η1 : Fin 1 → ℚ := fun _ => 1

theorem fr0 : finRotate 3 0 = 1 := by decide
theorem fr1 : finRotate 3 1 = 2 := by decide
theorem fr2 : finRotate 3 2 = 0 := by decide

theorem area_tri : CMath.area tri = 2 := by
  norm_num [CMath.area, tri, CMath.cross₂, fr0, fr1, fr2, Fin.sum_univ_three]

theorem barycenter_tri : CMath.barycenter tri = ![2 / 3, 2 / 3] := by
  funext i
  fin_cases i <;>
    norm_num [CMath.barycenter, CMath.area, tri, CMath.cross₂,
      fr0, fr1, fr2, Fin.sum_univ_three]

theorem cellMid_tri0 : CMath.cellMid tri 0 = ![1, 0] := by
  funext i
  fin_cases i <;> norm_num [CMath.cellMid, CMath.mid, tri, fr0, fr1, fr2]

theorem nstar_tri0 : CMath.nstar tri 0 = ![2 / 3, 1 / 3] := by
  funext i
  fin_cases i <;>
    norm_num [CMath.nstar, CMath.rot90, cellMid_tri0, barycenter_tri, Pi.sub_apply]

theorem gradP_linMom_tri0 : gradP linMom tri (cellMid tri 0) = ![1, 0] := by
  funext i
  fin_cases i <;>
    norm_num [gradP, linMom, xi, cellMid_tri0, barycenter_tri, Pi.sub_apply]

theorem matvec_ΛI (b : Pt) : CMath.CellMatrix.matvec ΛI b = b := by
  funext i
  fin_cases i <;> simp [CMath.CellMatrix.matvec, ΛI, Fin.sum_univ_two]

/-- 测试场平均梯度的法向分量 = 2/3（非零）。 -/
theorem hgradTest :
    CMath.dot (avgGrad linMom linMom ΛI tri 0 tri 0) (CMath.nstar tri 0) = 2 / 3 := by
  unfold avgGrad
  rw [gradP_linMom_tri0, matvec_ΛI, nstar_tri0]
  norm_num [CMath.dot, Pi.add_apply, Pi.div_apply, Pi.ofNat_apply]

theorem jump_test1 : jump linMom linMom tri 0 tri 0 = 0 :=
  jump_self_zero linMom tri 0

theorem jump_err1 : jump (constMom 1) (constMom 0) tri 0 tri 0 = 1 := by
  unfold jump
  rw [reconstruct_constMom, reconstruct_constMom]
  ring

/-- 单面 faceTerm 值：`sipgA = −(2/3)·1 = −2/3`（其余两项为 0）。 -/
theorem faceTerm_err1_test1 : faceTerm ΛI η1 faces1 err1 test1 0 = (-(2 / 3 : ℚ)) := by
  have h3 : CMath.dot (avgGrad (constMom 1) (constMom 0) ΛI tri 0 tri 0)
      (CMath.nstar tri 0) = 0 :=
    dot_avgGrad_constMom_zero 1 0 ΛI tri 0 tri 0
  show sipgA 1 (constMom 1) (constMom 0) linMom linMom ΛI tri 0 tri 0 = (-(2 / 3 : ℚ))
  simp only [sipgA]
  rw [h3, jump_test1, jump_err1, hgradTest]
  ring

theorem aH_value : aH ΛI η1 faces1 err1 test1 = ((-(2 / 3 : ℚ)) : ℝ) := by
  show ((∑ f : Fin 1, faceTerm ΛI η1 faces1 err1 test1 f : ℚ) : ℝ) = _
  rw [Fin.sum_univ_one, faceTerm_err1_test1]
  norm_num

theorem faceJump_test1_zero : faceJump faces1 test1 0 = 0 := by
  show jump linMom linMom tri 0 tri 0 = 0
  exact jump_test1

theorem defectPairing_test1_zero (Δ : Fin 1 → ℝ) :
    defectPairing Δ faces1 test1 = 0 := by
  unfold defectPairing
  rw [Fin.sum_univ_one, faceJump_test1_zero]
  simp

/-- **反例（hrow 一般 v 形态为假）**：不存在任何 `Δ : Fin 1 → ℝ` 使
    `∀ v, aH ΛI η1 faces1 err1 v = defectPairing Δ faces1 v`。 -/
theorem hrow_general_form_false :
    ¬ ∃ Δ : Fin 1 → ℝ, ∀ v : Fin 2 → CellMom,
        aH ΛI η1 faces1 err1 v = defectPairing Δ faces1 v := by
  rintro ⟨Δ, h⟩
  have h1 := h test1
  rw [aH_value, defectPairing_test1_zero Δ] at h1
  have h2 : ((-(2 / 3 : ℚ)) : ℝ) ≠ 0 := by norm_num
  exact h2 h1

end HOFVM.HrowBridgeProbe

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.HrowBridgeProbe.faceTerm_general
#print axioms HOFVM.HrowBridgeProbe.aH_eq_defectPairing_sub_gradPairing
#print axioms HOFVM.HrowBridgeProbe.faceTerm_constField
#print axioms HOFVM.HrowBridgeProbe.aH_constField
#print axioms HOFVM.HrowBridgeProbe.gradPairing_constField_zero
#print axioms HOFVM.HrowBridgeProbe.directedDefectSum_pairing_regroup
#print axioms HOFVM.HrowBridgeProbe.residualMeans_pairing
#print axioms HOFVM.HrowBridgeProbe.hrow_constField_canonical
#print axioms HOFVM.HrowBridgeProbe.aH_eq_residual_pairing
#print axioms HOFVM.HrowBridgeProbe.aH_eq_residual_pairing_means
#print axioms HOFVM.HrowBridgeProbe.pairings_agree
#print axioms HOFVM.HrowBridgeProbe.hrow_general_form_false
