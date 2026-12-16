/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Task 1 — 对偶范数一致性：a_h 与残差泛函的**面重求和**代数形态
================================================================

本文件把消元后的双线性型与残差泛函按**面**重排，显式给出 paper (26) 与 (31)
的代数形态。全部是纯代数重排（无 Sobolev / 分析），0 sorry。

记法（paper ↔ 代码）：
  * 单值面通量 `F̂_σ(p) = -{{Λ∇p}}·n_σ + η_σ·[p]` = `HOFVM.sipgFlux`，按面取
    `faceFlux Λ ηs faces p f`。
  * 消元双线性型 `a_h(p, q̄)`：测试函数**只经单元平均** `q̄_K` 起作用。在代码里
    `aH`（对称 SIPG 面双线性型）限制到分片常数测试场 `constField c`（`q̄_K = c_K`）
    正是这一消元形态——常数测试场的梯度项消失，只剩「面通量 × 测试跳」。

本文件证明（0 sorry）：
  * **式 (26)**：`faceTerm_constField` / `aH_constField` ——
    `a_h(p, constField c) = Σ_f F̂_f(p)·(c_l − c_r)`（面级与全局）；
    等价地 `aH_constField_defectPairing` 把右端写成 `defectPairing`（面缺陷 × 测试跳）。
  * **重求和核心**：`directedDefectSum_pairing_regroup`（逐单元和 → 逐面对和，
    无反对称假设）+ `directedDefectSum_pairing_jump`（**反对称望远镜**：
    `F(r,l) = −F(l,r)` ⇒ 逐单元和 = `Σ_f F(l,r)·(m_l − m_r)`）。
  * **式 (31)**：`residualMeans_pairing` / `residualMeans_pairing_jump` ——
    `Σ_K r_K·q̄_K = Σ_f D_σ·(q̄_l − q̄_r)`，前提是 `hrow`（矩阵口径残差 = 逐面缺陷和，
    见 `AssemblyConsistency.hrow_of_hrhs`）+ 缺陷反对称。
  * **式 (26) = (31)**：`aH_eq_residual_pairing` —— 在 `hrow` + `faceDefectMatch`
    （缺陷 D 是面通量的反对称化）下，两式右端逐面相等。

边界面说明：现有 `FaceCtx` 每面都有左右两侧（无边界标记），`directedDefectSum`
/ `directedCellInternal` 的 `if left σ = K … + if right σ = K …` 结构把每个面当作
双侧内面求和。paper (26)/(31) 的边界项 `Σ_boundary F̂·q̄_K` 在本结构里对应「缺一侧
的通量置零」的退化情形（此时反对称又迫使该面通量为零），故本文件如实覆盖**内面
望远镜**部分，边界项作为显式备注，不引入新的面类型。

编译：cd /Users/jage/AI/hofvm && lake env lean HOFVM/DualNormConsistency.lean
-/
import HOFVM.EndToEnd

set_option linter.unusedVariables false

namespace HOFVM.DualNormConsistency

open CMath AssembleProbe Matrix HOFVM.EndToEndProbe


/-! ## 0. 单值面通量与面缺陷匹配 -/

/-- 面 f 的单值 SIPG 面通量 `F̂_f(p) = -{{Λ∇p}}·n + η·[p]`（`HOFVM.sipgFlux`
    在误差/状态场 `p` 两侧矩上的实例）。 -/
def faceFlux {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (p : Fin C → CellMom) (f : Fin F) : ℚ :=
  sipgFlux (ηs f) (p (faces f).left) (p (faces f).right) Λ
    (faces f).v (faces f).σ (faces f).w (faces f).τ

/-- **面缺陷匹配（最小缺口 binder）**：有向面缺陷 `D` 是面通量的**反对称化**：
    `D(l_f, r_f) = F̂_f`、`D(r_f, l_f) = −F̂_f`（ℝ cast）。这是 (26) 与 (31)
    逐面相等所需的唯一假设。 -/
def faceDefectMatch {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (p : Fin C → CellMom) (D : Fin C → Fin C → ℝ) : Prop :=
  ∀ f : Fin F,
    D (faces f).left (faces f).right = ((faceFlux Λ ηs faces p f : ℚ) : ℝ)
      ∧ D (faces f).right (faces f).left = -((faceFlux Λ ηs faces p f : ℚ) : ℝ)


/-! ## 1. 常数测试场的面级消失（`{{Λ∇const}}·n = 0`） -/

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


/-! ## 2. 式 (26)：a_h 限制到分片常数测试 = 面通量 × 测试跳 -/

/-- **式 (26) 面级**：测试场取分片常数 `constField c` 时，
    `faceTerm(p, constField c)_f = F̂_f(p)·(c_l − c_r)`。

    证明：`sipgA` 的两个交叉梯度项中，「测试梯度 × 状态跳」项因 `{{Λ∇const}}=0`
    消失；剩下「状态梯度 × 测试跳」+ 罚项合起来恰是 `sipgFlux` 乘测试跳。 -/
theorem faceTerm_constField {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) (c : Fin C → ℚ) (f : Fin F) :
    faceTerm Λ ηs faces e (constField c) f
      = faceFlux Λ ηs faces e f * (c (faces f).left - c (faces f).right) := by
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
    = faceFlux Λ ηs faces e f * (c (faces f).left - c (faces f).right)
  simp only [sipgA]
  rw [hj, hd]
  simp only [faceFlux, sipgFlux, jump, avgGrad]
  ring

/-- **式 (26) 全局**：`a_h(p, constField c) = ((Σ_f F̂_f(p)·(c_l − c_r) : ℚ) : ℝ)`。 -/
theorem aH_constField {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) (c : Fin C → ℚ) :
    aH Λ ηs faces e (constField c)
      = ((∑ f : Fin F, faceFlux Λ ηs faces e f
          * (c (faces f).left - c (faces f).right) : ℚ) : ℝ) := by
  show ((∑ f : Fin F, faceTerm Λ ηs faces e (constField c) f : ℚ) : ℝ) = _
  exact_mod_cast (Finset.sum_congr rfl fun f _ => faceTerm_constField Λ ηs faces e c f)

/-- `defectPairing` 在分片常数测试场上的展开：
    `Σ_f Δ_f·(c̄_l − c̄_r)`（`c̄ = ℚ→ℝ cast`）。 -/
theorem defectPairing_constField {C F n p : ℕ} (Δ : Fin F → ℝ)
    (faces : Fin F → FaceCtx C n p) (c : Fin C → ℚ) :
    defectPairing Δ faces (constField c)
      = ∑ f : Fin F, Δ f * (((c (faces f).left - c (faces f).right : ℚ) : ℝ)) := by
  unfold defectPairing
  apply Finset.sum_congr rfl
  intro f _
  rw [faceJump_constField]

/-- **式 (26) 的 defectPairing 形态**：`a_h(p, constField c)
    = defectPairing(F̂_f 的 ℝ cast) faces (constField c)`。
    `defectPairing` 即「面缺陷 × 测试跳」的逐面配对，右端正是 `Σ_f F̂_f·(c̄_l − c̄_r)`。 -/
theorem aH_constField_defectPairing {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) (c : Fin C → ℚ) :
    aH Λ ηs faces e (constField c)
      = defectPairing (fun f : Fin F => ((faceFlux Λ ηs faces e f : ℚ) : ℝ))
          faces (constField c) := by
  rw [aH_constField, defectPairing_constField]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]


/-! ## 3. 重求和核心：逐单元和 → 逐面对和，再按反对称望远镜 -/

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

/-- **求和重排（无假设）**：有向面缺陷行和 × 单元测试值 = 按面两侧配对。
    `Σ_K (Σ_σ faceContrib K σ)·m K = Σ_f [D(l,r)·m_l + D(r,l)·m_r]`。 -/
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

/-- **反对称望远镜（重求和核心）**：内面通量/缺陷反对称
    `D(r_f, l_f) = −D(l_f, r_f)` ⇒ 逐单元和收缩为逐面「通量 × 跳」形式：
    `Σ_K directedDefectSum K·m K = Σ_f D(l_f,r_f)·(m_l − m_r)`。

    这是 paper (26)/(31) 里 `Σ_{σ=K|L} F̂_σ·(q̄_K − q̄_L)` 的代数内核。 -/
theorem directedDefectSum_pairing_jump {C F : ℕ} (left right : Fin F → Fin C)
    (D : Fin C → Fin C → ℝ) (m : Fin C → ℝ)
    (hanti : ∀ f : Fin F, D (right f) (left f) = -D (left f) (right f)) :
    ∑ K : Fin C, directedDefectSum left right D K * m K
      = ∑ f : Fin F, D (left f) (right f) * (m (left f) - m (right f)) := by
  rw [directedDefectSum_pairing_regroup]
  apply Finset.sum_congr rfl
  intro f _
  rw [hanti f]
  ring


/-! ## 4. 式 (31)：残差泛函 = 面缺陷 × 测试跳 -/

/-- **hrow（矩阵口径）⇒ 残差×均值重排**：`Σ_K truncationResidual K·q̄_K
    = Σ_K directedDefectSum K·q̄_K`（q̄ = `meansOf (constField c)`）。 -/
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

/-- **式 (31)**：残差泛函 `R_h(u; q̄) = Σ_K r_K·q̄_K` 在 `hrow` + 缺陷反对称下
    重排为逐面「缺陷 × 测试跳」：
    `Σ_K r_K·q̄_K = Σ_f D_σ·(q̄_{l_f} − q̄_{r_f})`，其中 `D_σ = D(l_f, r_f)`、
    `q̄_K = meansOf (constField c) K`。

    边界项：见文件头说明——`FaceCtx` 每面双侧、无边界标记，故覆盖内面望远镜；
    边界贡献需在面枚举里把缺失一侧的有向缺陷置零（退化情形）。 -/
theorem residualMeans_pairing_jump {C F : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (c : Fin C → ℚ)
    (left right : Fin F → Fin C) (D : Fin C → Fin C → ℝ)
    (hrow : ∀ K : Fin C, truncationResidual A uExact rhs K
        = directedDefectSum left right D K)
    (hanti : ∀ f : Fin F, D (right f) (left f) = -D (left f) (right f)) :
    ∑ K : Fin C, truncationResidual A uExact rhs K * meansOf (constField c) K
      = ∑ f : Fin F, D (left f) (right f) * (meansOf (constField c) (left f)
          - meansOf (constField c) (right f)) := by
  rw [residualMeans_pairing A uExact rhs c left right D hrow]
  exact directedDefectSum_pairing_jump left right D (meansOf (constField c)) hanti


/-! ## 5. 式 (26) 与式 (31) 逐面相等 -/

/-- **主连接引理（式 (26) = (31)，constField 测试类）**：

    `aH Λ ηs faces p (constField c)
       = Σ_K truncationResidual A uExact rhs K · meansOf (constField c) K`

    前提恰两个：
    * `hrow`（矩阵口径 hrowMat）：`truncationResidual K = directedDefectSum
      (leftOf faces) (rightOf faces) D K`——由 `AssemblyConsistency.hrow_of_hrhs` /
      `hrow_of_assembly` discharge；
    * `hmatch`（`faceDefectMatch`，最小缺口）：`D` 是面通量的反对称化。

    cast 链：aH 的 ℚ 面和经 `Rat.cast_sum/mul/sub` 与 ℝ 侧残差×均值逐项对齐。 -/
theorem aH_eq_residual_pairing {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e : Fin C → CellMom) (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (c : Fin C → ℚ) (D : Fin C → Fin C → ℝ)
    (hrow : ∀ K : Fin C, truncationResidual A uExact rhs K
        = directedDefectSum (leftOf faces) (rightOf faces) D K)
    (hmatch : faceDefectMatch Λ ηs faces e D) :
    aH Λ ηs faces e (constField c)
      = ∑ K : Fin C, truncationResidual A uExact rhs K * meansOf (constField c) K := by
  have hsum : ∑ K : Fin C, truncationResidual A uExact rhs K * meansOf (constField c) K
      = ∑ f : Fin F, (((faceFlux Λ ηs faces e f : ℚ) : ℝ)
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

end HOFVM.DualNormConsistency

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.DualNormConsistency.faceTerm_constField
#print axioms HOFVM.DualNormConsistency.aH_constField
#print axioms HOFVM.DualNormConsistency.aH_constField_defectPairing
#print axioms HOFVM.DualNormConsistency.directedDefectSum_pairing_regroup
#print axioms HOFVM.DualNormConsistency.directedDefectSum_pairing_jump
#print axioms HOFVM.DualNormConsistency.residualMeans_pairing
#print axioms HOFVM.DualNormConsistency.residualMeans_pairing_jump
#print axioms HOFVM.DualNormConsistency.aH_eq_residual_pairing
