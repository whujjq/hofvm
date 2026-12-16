/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
端到端条件收敛定理 + 假设账本探针（/tmp/end_to_end.lean）—— v2（接口修正）
=====================================================================

接口变更（2026 方向1 反例后）：
* **删除 hnormbridge binder**。方向1 已证 `no_l2_energyNorm_equivalence`：
  energyNorm 是加权跳半范数（常数场在核内，`energyNorm_constField_zero`），
  `l2 ≤ C·energyNorm` 对任何 C 假（`not_l2_le_energyNorm`），故
  `Coercive(aH, energyNorm) → Coercive(vᵀAv, l2)` 不可证。
* **主定理改 energyNorm 口径**（与 `fvm_convergence_energy` 系列接口对齐）：
  `fvm_end_to_end_energy : energyNorm faces ηs (uExact - u_h) ≤ C·h³`，
  强制腿走 `fvm_convergence_energy_eta_large`（hbridge 接线，c = coerConst），
  一致性腿走「hrow + 面界 → Consistent(energyNorm)」（新加权 Cauchy–Schwarz 步）。
* **推论定理（l2 口径，带平均模控制）**：`fvm_convergence_l2_of_mean`，
  binder `hmean`（零均值/离散守恒）+ `hmeanspectral`（跳范数+零均值 ⇒ ℓ2，
  谱隙引理，作命名 binder）+ `hmeanembed`（误差嵌入识别）。
* **残差对偶口径保留为旁支**：hrowMat + 面界 → `DualConsistencyK_l2`（照旧），
  但不再声称 l2 误差界（缺矩阵级 ℓ2 强制性；见 NormBridge 反例）。

两个**命名 binder**（主代理用装配代理的产出替换）：
  ① hrow  : ∀ v : Fin C → CellMom, aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v
            （装配一致性，energy 口径：误差方程 = 逐面缺陷与测试函数跳的配对）
  ② hDface: |Dpair f| ≤ |faceFluxDefectR … f|（面缺陷识别，hrow 接口的一部分）
旁支另有 hrowMat（矩阵行恒等式，残差对偶口径用）。

本探针只写 /tmp，不改 HOFVM/ 正式文件。
编译：cd /Users/jage/AI/hofvm && lake env lean /tmp/end_to_end.lean
-/
import HOFVM.NormBridge
import HOFVM.DefectBoundsR
import HOFVM.GeomBounds
import HOFVM.FluxDefectBound

set_option linter.unusedVariables false

namespace HOFVM.EndToEndProbe

open CMath AssembleProbe Matrix


/-- 面 f 的左单元。 -/
def leftOf {C F n p : ℕ} (faces : Fin F → FaceCtx C n p) : Fin F → Fin C :=
  fun f => (faces f).left

/-- 面 f 的右单元。 -/
def rightOf {C F n p : ℕ} (faces : Fin F → FaceCtx C n p) : Fin F → Fin C :=
  fun f => (faces f).right

/-- 面 f 左单元的面中点局部坐标偏移（ℝ cast），形状正则下 `‖ξ_f‖ ≤ h`。 -/
def faceXi {C F n p : ℕ} (faces : Fin F → FaceCtx C n p) (f : Fin F) : Fin 2 → ℝ :=
  castPtR (xiAvg (faces f).v (cellMid (faces f).v (faces f).σ))

/-- 矩向量的均值分量场（0 阶矩）：`meansOf e K = (e K).u : ℝ`。 -/
def meansOf {C : ℕ} (e : Fin C → CellMom) : Fin C → ℝ :=
  fun K => (((e K).u : ℚ) : ℝ)

/-! ## 1. 分析层（真正消费 hf / hM / hSR） -/

/-- 真梯度在面点 `c + ξ` 的分量向量。 -/
noncomputable def taylorG (u : (Fin 2 → ℝ) → ℝ) (c ξ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => fderiv ℝ u (c + ξ) (Pi.single i (1:ℝ))

/-- 二阶 Taylor 代理平均梯度 `∇u(c) + D²u(c)·ξ` 的分量向量。 -/
noncomputable def taylorGAvg (u : (Fin 2 → ℝ) → ℝ) (c ξ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => fderiv ℝ u c (Pi.single i (1:ℝ))
    + fderiv ℝ (fderiv ℝ u) c ξ (Pi.single i (1:ℝ))

/-- 标准基向量的范数 ≤ 1（sup 范数）。 -/
theorem norm_pi_single_one_le (i : Fin 2) :
    ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2 ?_
  intro j
  have h : ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ) j‖ = |(Pi.single i (1:ℝ) : Fin 2 → ℝ) j| :=
    Real.norm_eq_abs _
  rw [h, Pi.single_apply]
  split_ifs <;> norm_num

/-- **光滑性 → 梯度缺陷界**（消费 `hf : ContDiff ℝ 3 u` 与三阶导界 `hM`）：
    `‖taylorGAvg u c ξ − taylorG u c ξ‖ ≤ M·h²`（`‖ξ‖ ≤ h`）。 -/
theorem taylor_gdef_of_smooth (u : (Fin 2 → ℝ) → ℝ) (c ξ : Fin 2 → ℝ) (M h : ℝ)
    (hf : ContDiff ℝ 3 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M)
    (hξ : ‖ξ‖ ≤ h) (hM0 : 0 ≤ M) (hh : 0 ≤ h) :
    ‖taylorGAvg u c ξ - taylorG u c ξ‖ ≤ M * h ^ 2 := by
  set ℓ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (fderiv ℝ u c + (fderiv ℝ (fderiv ℝ u) c) ξ) - fderiv ℝ u (c + ξ) with hℓ
  have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ 3 u (c + t • ξ)‖ ≤ M := by
    intro t _; exact hM _
  have hℓbound : ‖ℓ‖ ≤ M * ‖ξ‖ ^ 2 := by
    rw [hℓ]
    exact gradient_defect_le u c ξ M hf hseg
  have hMh : 0 ≤ M * h ^ 2 := mul_nonneg hM0 (pow_nonneg hh 2)
  have hξ2 : ‖ξ‖ ^ 2 ≤ h ^ 2 := by
    have := mul_le_mul hξ hξ (norm_nonneg ξ) hh
    simpa [pow_two] using this
  refine (pi_norm_le_iff_of_nonneg hMh).2 ?_
  intro i
  have heq : (taylorGAvg u c ξ - taylorG u c ξ) i = ℓ (Pi.single i (1:ℝ)) := by
    simp only [Pi.sub_apply, taylorGAvg, taylorG, hℓ,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
  have hle : |ℓ (Pi.single i (1:ℝ))| ≤ ‖ℓ‖ * ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ := by
    have h := ContinuousLinearMap.le_opNorm ℓ (Pi.single i (1:ℝ))
    rwa [Real.norm_eq_abs] at h
  have hpe : ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ 1 := norm_pi_single_one_le i
  have hchain : ‖ℓ‖ * ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ M * h ^ 2 := by
    calc ‖ℓ‖ * ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ ‖ℓ‖ * 1 :=
        mul_le_mul_of_nonneg_left hpe (norm_nonneg ℓ)
      _ = ‖ℓ‖ := mul_one _
      _ ≤ M * ‖ξ‖ ^ 2 := hℓbound
      _ ≤ M * h ^ 2 := mul_le_mul_of_nonneg_left hξ2 hM0
  have habs : ‖(taylorGAvg u c ξ - taylorG u c ξ) i‖ = |ℓ (Pi.single i (1:ℝ))| := by
    rw [heq, Real.norm_eq_abs]
  rw [habs]
  exact le_trans hle hchain

/-- **形状正则 → 面中点偏移界**（消费 `hSR : ShapeRegular`）：
    `‖castPtR (xiAvg v (cellMid v σ))‖ ≤ h`。 -/
theorem xi_le_of_shapeRegular {n : ℕ} (v : Fin n → Pt) (σ : Fin n) (h : ℚ)
    (hr : ShapeRegular v h) : ‖castPtR (xiAvg v (cellMid v σ))‖ ≤ (h:ℝ) := by
  have hh : (0:ℝ) ≤ (h:ℝ) :=
    le_trans (abs_nonneg _) (castPtR_xiAvg_cellMid_le v σ h hr 0)
  refine (pi_norm_le_iff_of_nonneg hh).2 ?_
  intro i
  have hi := castPtR_xiAvg_cellMid_le v σ h hr i
  rw [Real.norm_eq_abs]
  exact hi

/-! ## 2. 面缺陷界（显式常数） -/

/-- 面缺陷统一常数 `Cface = 2·rowAbsSum Λ·M3 + Cj·η0/L0`。 -/
noncomputable def faceConst (ΛR : Fin 2 → Fin 2 → ℝ) (M3 Cj η0 L0 : ℝ) : ℝ :=
  2 * rowAbsSum ΛR * M3 + Cj * η0 / L0

theorem faceConst_nonneg (ΛR : Fin 2 → Fin 2 → ℝ) (M3 Cj η0 L0 : ℝ)
    (hM0 : 0 ≤ M3) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) (hL0 : 0 < L0) :
    0 ≤ faceConst ΛR M3 Cj η0 L0 := by
  have h1 : (0:ℝ) ≤ 2 * rowAbsSum ΛR * M3 :=
    mul_nonneg (mul_nonneg (by norm_num) (rowAbsSum_nonneg ΛR)) hM0
  have h2 : (0:ℝ) ≤ Cj * η0 / L0 :=
    div_nonneg (mul_nonneg hCj hη0) (le_of_lt hL0)
  unfold faceConst
  linarith

/-! ## 3. 能量对偶：缺陷-跳配对 + 加权 Cauchy–Schwarz（核心新步） -/

/-- 逐面缺陷与测试函数跳的配对 `Σ_f D_f·[v]_f`（能量口径误差方程的右端）。 -/
noncomputable def defectPairing {C F n p : ℕ} (D : Fin F → ℝ)
    (faces : Fin F → FaceCtx C n p) (v : Fin C → CellMom) : ℝ :=
  ∑ f : Fin F, D f * (((faceJump faces v f : ℚ) : ℝ))

/-- **加权 Cauchy–Schwarz（能量对偶）**：
    `|Σ_f D_f·[v]_f| ≤ ‖D_f/√η_f‖₂·energyNorm v`。 -/
theorem abs_defectPairing_le {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (hηs : ∀ f, 0 < ηs f) (D : Fin F → ℝ) (v : Fin C → CellMom) :
    |defectPairing D faces v|
      ≤ AssembleProbe.l2 (fun f : Fin F => D f / Real.sqrt (((ηs f : ℚ) : ℝ)))
          * energyNorm faces ηs v := by
  have hwp : ∀ f : Fin F, 0 < ((ηs f : ℚ) : ℝ) := fun f => by exact_mod_cast hηs f
  -- 配对 = dotProduct(D/√η, √η·J)
  have hdp : defectPairing D faces v
      = dotProduct (fun f : Fin F => D f / Real.sqrt (((ηs f : ℚ) : ℝ)))
          (fun f : Fin F => Real.sqrt (((ηs f : ℚ) : ℝ)) * (((faceJump faces v f : ℚ) : ℝ))) := by
    unfold defectPairing
    apply Finset.sum_congr rfl
    intro f _
    have hne : Real.sqrt (((ηs f : ℚ) : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hwp f))
    field_simp [hne]
  -- ‖√η·J‖₂ = energyNorm
  have hnonneg : 0 ≤ energyNorm faces ηs v := by
    show 0 ≤ dgNorm _ _ _
    exact dgNorm_nonneg _ _ _
  have hcast : ((∑ f : Fin F, ηs f * faceJump faces v f ^ 2 : ℚ) : ℝ)
      = ∑ f : Fin F, ((ηs f : ℚ) : ℝ) * (((faceJump faces v f : ℚ) : ℝ)) ^ 2 := by
    push_cast; rfl
  have hform : energyNorm faces ηs v
      = Real.sqrt (∑ f : Fin F, ((ηs f : ℚ) : ℝ) * (((faceJump faces v f : ℚ) : ℝ)) ^ 2) := by
    have hroot : energyNorm faces ηs v = Real.sqrt (energyNorm faces ηs v ^ 2) :=
      (Real.sqrt_sq hnonneg).symm
    rw [hroot, energyNorm_sq faces ηs hηs v]
    push_cast; rfl
  have h2 : ∀ f : Fin F,
      (Real.sqrt (((ηs f : ℚ) : ℝ)) * (((faceJump faces v f : ℚ) : ℝ))) ^ 2
        = ((ηs f : ℚ) : ℝ) * (((faceJump faces v f : ℚ) : ℝ)) ^ 2 := by
    intro f
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hwp f))]
  have hlb : AssembleProbe.l2
        (fun f : Fin F => Real.sqrt (((ηs f : ℚ) : ℝ)) * (((faceJump faces v f : ℚ) : ℝ)))
      = energyNorm faces ηs v := by
    show Real.sqrt (∑ f : Fin F,
        (Real.sqrt (((ηs f : ℚ) : ℝ)) * (((faceJump faces v f : ℚ) : ℝ))) ^ 2) = _
    simp_rw [h2]
    exact hform.symm
  have hCS := AssembleProbe.abs_dotProduct_le_l2
    (fun f : Fin F => D f / Real.sqrt (((ηs f : ℚ) : ℝ)))
    (fun f : Fin F => Real.sqrt (((ηs f : ℚ) : ℝ)) * (((faceJump faces v f : ℚ) : ℝ)))
  rw [← hdp, hlb] at hCS
  exact hCS

/-- **统一缺陷界版**：`|D_f| ≤ B`、`η_f ≥ ηmin > 0` ⇒
    `|Σ_f D_f·[v]_f| ≤ (√F·B/√ηmin)·energyNorm v`。 -/
theorem abs_defectPairing_le_uniform {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (hηs : ∀ f, 0 < ηs f) (D : Fin F → ℝ) (v : Fin C → CellMom)
    (B ηmin : ℝ) (hD : ∀ f : Fin F, |D f| ≤ B)
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hB : 0 ≤ B) (hηminpos : 0 < ηmin) :
    |defectPairing D faces v|
      ≤ (Real.sqrt (F : ℝ) * B / Real.sqrt ηmin) * energyNorm faces ηs v := by
  have hwp : ∀ f : Fin F, 0 < ((ηs f : ℚ) : ℝ) := fun f => by exact_mod_cast hηs f
  have h1 := abs_defectPairing_le Λ ηs faces hηs D v
  -- 逐分量 |D_f/√η_f| ≤ B/√ηmin
  have hcomp : ∀ f : Fin F,
      |D f / Real.sqrt (((ηs f : ℚ) : ℝ))| ≤ B / Real.sqrt ηmin := by
    intro f
    have hnn : 0 < Real.sqrt (((ηs f : ℚ) : ℝ)) := Real.sqrt_pos.2 (hwp f)
    have hnn0 : 0 < Real.sqrt ηmin := Real.sqrt_pos.2 hηminpos
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [div_le_div_iff₀ hnn hnn0]
    have hcmp : Real.sqrt ηmin ≤ Real.sqrt (((ηs f : ℚ) : ℝ)) :=
      Real.sqrt_le_sqrt (hηmin f)
    exact mul_le_mul (hD f) hcmp (Real.sqrt_nonneg ηmin)
      (le_trans (abs_nonneg _) (hD f))
  -- ℓ2 单调：‖D/√η‖₂ ≤ √F·(B/√ηmin)
  have hl2 : AssembleProbe.l2 (fun f : Fin F => D f / Real.sqrt (((ηs f : ℚ) : ℝ)))
      ≤ Real.sqrt (F : ℝ) * B / Real.sqrt ηmin := by
    have hterm : ∀ f : Fin F,
        (D f / Real.sqrt (((ηs f : ℚ) : ℝ))) ^ 2 ≤ (B / Real.sqrt ηmin) ^ 2 := by
      intro f
      have h := (sq_le_sq₀ (abs_nonneg (D f / Real.sqrt (((ηs f : ℚ) : ℝ))))
        (div_nonneg hB (Real.sqrt_nonneg _))).2 (hcomp f)
      rwa [sq_abs] at h
    have hsum : ∑ f : Fin F, (D f / Real.sqrt (((ηs f : ℚ) : ℝ))) ^ 2
        ≤ ∑ f : Fin F, (B / Real.sqrt ηmin) ^ 2 :=
      Finset.sum_le_sum fun f _ => hterm f
    have hconst : ∑ f : Fin F, (B / Real.sqrt ηmin) ^ 2
        = (F : ℝ) * (B / Real.sqrt ηmin) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq : Real.sqrt (∑ f : Fin F, (D f / Real.sqrt (((ηs f : ℚ) : ℝ))) ^ 2)
        ≤ Real.sqrt ((F : ℝ) * (B / Real.sqrt ηmin) ^ 2) :=
      Real.sqrt_le_sqrt (hsum.trans_eq hconst)
    have hsplit : Real.sqrt ((F : ℝ) * (B / Real.sqrt ηmin) ^ 2)
        = Real.sqrt (F : ℝ) * B / Real.sqrt ηmin := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (div_nonneg hB (Real.sqrt_nonneg _))]
      ring
    show AssembleProbe.l2 _ ≤ _
    exact hsq.trans_eq hsplit
  refine le_trans h1 (mul_le_mul_of_nonneg_right hl2 ?_)
  show 0 ≤ energyNorm faces ηs v
  show 0 ≤ dgNorm _ _ _
  exact dgNorm_nonneg _ _ _

/-! ## 4. 残差对偶口径（旁支，照旧；不再声称 l2 误差界） -/

/-- **组装环节 1′（σ 变体）**：逐面界 ⇒ `|truncationResidual K| ≤ 2·F·Cface·h^(k+1)`。 -/
theorem cell_residual_le_of_face_bounds_sigma {C F : ℕ}
    (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (left right : Fin F → Fin C) (D : Fin C → Fin C → ℝ)
    (hrowMat : ∀ K : Fin C, truncationResidual A uExact rhs K = directedDefectSum left right D K)
    (Cface h : ℝ) (k : ℕ)
    (hface : ∀ σ : Fin F, |D (left σ) (right σ)| ≤ Cface * h ^ (k + 1))
    (hface' : ∀ σ : Fin F, |D (right σ) (left σ)| ≤ Cface * h ^ (k + 1))
    (K : Fin C) :
    |truncationResidual A uExact rhs K| ≤ 2 * (F : ℝ) * Cface * h ^ (k + 1) := by
  have h1 := cell_residual_le_face_abs_sum A uExact rhs left right D hrowMat K
  have h2 : ∑ σ : Fin F, |faceContrib left right D K σ|
      ≤ ∑ σ : Fin F, (|D (left σ) (right σ)| + |D (right σ) (left σ)|) :=
    Finset.sum_le_sum fun σ _ => abs_faceContrib_le left right D K σ
  have h3 : ∑ σ : Fin F, (|D (left σ) (right σ)| + |D (right σ) (left σ)|)
      = ∑ σ : Fin F, |D (left σ) (right σ)| + ∑ σ : Fin F, |D (right σ) (left σ)| :=
    Finset.sum_add_distrib
  have h4 : ∑ σ : Fin F, |D (left σ) (right σ)| ≤ (F : ℝ) * (Cface * h ^ (k + 1)) := by
    refine (Finset.sum_le_sum fun σ _ => hface σ).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 : ∑ σ : Fin F, |D (right σ) (left σ)| ≤ (F : ℝ) * (Cface * h ^ (k + 1)) := by
    refine (Finset.sum_le_sum fun σ _ => hface' σ).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h6 : |truncationResidual A uExact rhs K|
      ≤ (F : ℝ) * (Cface * h ^ (k + 1)) + F * (Cface * h ^ (k + 1)) :=
    h1.trans (h2.trans ((le_of_eq h3).trans (add_le_add h4 h5)))
  have h7 : (F : ℝ) * (Cface * h ^ (k + 1)) + F * (Cface * h ^ (k + 1))
      = 2 * F * Cface * h ^ (k + 1) := by ring
  exact h6.trans_eq h7

/-- **残差对偶口径（旁支）**：hrowMat + 逐面界 + 网格基数 ⇒
    `DualConsistencyK_l2`（`|⟨r,v⟩| ≤ √c1·(2F·Cface)·h^k·‖v‖₂`）。

    ⚠️ 由此**不**声称 ℓ2 误差界：`fvm_convergence_l2` 还需矩阵级 ℓ2 强制性
    `Coercive (vᵀAv, l2)`，它**不由** energyNorm 强制性推出
    （`no_l2_energyNorm_equivalence`）。ℓ2 误差界走 hmean 线
    （`fvm_convergence_l2_of_mean`）。 -/
theorem residual_dual_l2_of_face_bounds {C F : ℕ}
    (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (left right : Fin F → Fin C) (D : Fin C → Fin C → ℝ)
    (Cface c1 h : ℝ) (k : ℕ)
    (hrowMat : ∀ K : Fin C, truncationResidual A uExact rhs K = directedDefectSum left right D K)
    (hface : ∀ σ : Fin F, |D (left σ) (right σ)| ≤ Cface * h ^ (k + 1))
    (hface' : ∀ σ : Fin F, |D (right σ) (left σ)| ≤ Cface * h ^ (k + 1))
    (hcard : (C : ℝ) * h ^ 2 ≤ c1) (hhpos : 0 < h) (hCface : 0 ≤ Cface) :
    DualConsistencyK_l2 A uExact rhs (Real.sqrt c1 * (2 * (F : ℝ) * Cface)) h k := by
  have hcell : ∀ K : Fin C,
      |truncationResidual A uExact rhs K| ≤ (2 * (F : ℝ) * Cface) * h ^ (k + 1) :=
    fun K => cell_residual_le_of_face_bounds_sigma A uExact rhs left right D hrowMat
      Cface h k hface hface' K
  have hCcell : 0 ≤ 2 * (F : ℝ) * Cface :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg F)) hCface
  exact dualConsistencyK_l2_of_card A uExact rhs c1 (2 * (F : ℝ) * Cface) h k
    hcell hcard hhpos hCcell

/-! ## 5. 主定理：energyNorm 口径的端到端条件收敛 -/

/-- **端到端条件收敛定理（主定理，energyNorm 口径，0 sorry）**：

    `energyNorm faces ηs (uExact - u_h) ≤ (√F·Cface/√ηmin / c)·h³`，
    `Cface = 2·rowAbsSum ΛR·M3 + Cj·η0/L0`，`c = coerConst C_grad ηs`，
    `ηmin` = 罚权重下界。

    证明链：
    * 一致性腿：`hf/hM/hSR/hη` → 逐面 `|Dpair f| ≤ Cface·h³`（分析层，已证）
      →（hrow + hDface，命名 binder）误差方程 = `defectPairing`
      →（加权 Cauchy–Schwarz，已证）`Consistent (aH) (energyNorm) (√F·Cface/√ηmin) h 3`；
    * 强制腿：`fvm_convergence_energy_eta_large`（hbridge 接线，c = coerConst，
      η 大 ⇒ c > 0）；
    * 汇总：`fvm_convergence_energy`。

    一致性阶为 3（面缺陷 h³ 不丢阶）；有效收敛阶受 `√F`、`√ηmin` 的 h-标度影响
    （F ~ h⁻² 时 `√F·h³ ~ h²`，见 `fvm_end_to_end_energy_order2` 与假设账本 B1）。 -/
theorem fvm_end_to_end_energy {C F n p : ℕ}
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
    (M3 Cj η0 L0 ηmin : ℝ) (hQ : ℚ)
    (hf : ContDiff ℝ 3 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M3)
    (hSR : ∀ f : Fin F, ShapeRegular (faces f).v hQ)
    (hQpos : 0 < hQ) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) (hL0pos : 0 < L0)
    (hN : ∀ f : Fin F, absNormR (Ns f) ≤ Ls f)
    (hLpos : ∀ f : Fin F, 0 < Ls f) (hLh : ∀ f : Fin F, Ls f ≤ (hQ:ℝ))
    (hL0 : ∀ f : Fin F, L0 ≤ Ls f)
    (hηle : ∀ f : Fin F, ((ηs f : ℚ) : ℝ) ≤ η0 / (hQ:ℝ))
    (hjump : ∀ f : Fin F, |uJump f| ≤ Cj * (hQ:ℝ) ^ 3)
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hηminpos : 0 < ηmin)
    -- 命名 binder（装配一致性，另一代理在证）
    (hrow : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hDface : ∀ f : Fin F,
      |Dpair f| ≤ |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
        (taylorGAvg u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
        (Ns f) (uJump f)|) :
    energyNorm faces ηs (uExact - u_h)
      ≤ ((Real.sqrt (F : ℝ) * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin)
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 3 := by
  have hhpos : 0 < (hQ:ℝ) := by exact_mod_cast hQpos
  have hM0 : 0 ≤ M3 := le_trans (norm_nonneg _) (hM 0)
  have hηnn : ∀ f : Fin F, 0 ≤ ((ηs f : ℚ) : ℝ) :=
    fun f => le_of_lt (by exact_mod_cast hηs f)
  -- 分析层（真消费 hf / hM / hSR / hη）
  have hξ : ∀ f : Fin F, ‖faceXi faces f‖ ≤ (hQ:ℝ) := by
    intro f
    show ‖castPtR (xiAvg (faces f).v (cellMid (faces f).v (faces f).σ))‖ ≤ (hQ:ℝ)
    exact xi_le_of_shapeRegular (faces f).v (faces f).σ hQ (hSR f)
  have hgdef : ∀ f : Fin F,
      ‖taylorGAvg u (cs f) (faceXi faces f) - taylorG u (cs f) (faceXi faces f)‖
        ≤ M3 * (hQ:ℝ) ^ 2 := by
    intro f
    exact taylor_gdef_of_smooth u (cs f) (faceXi faces f) M3 (hQ:ℝ) hf hM (hξ f) hM0
      (le_of_lt hhpos)
  -- 面界常数单调（L0 ≤ Ls f ⇒ Cj·η0/Ls f ≤ Cj·η0/L0）
  have hconst : ∀ f : Fin F,
      2 * rowAbsSum ΛR * M3 + Cj * η0 / Ls f ≤ faceConst ΛR M3 Cj η0 L0 := by
    intro f
    have hLs : 0 < Ls f := lt_of_lt_of_le hL0pos (hL0 f)
    have hnn : 0 ≤ Cj * η0 := mul_nonneg hCj hη0
    have hdiv : Cj * η0 / Ls f ≤ Cj * η0 / L0 := by
      rw [div_le_div_iff₀ hLs hL0pos]
      exact mul_le_mul_of_nonneg_left (hL0 f) hnn
    unfold faceConst
    linarith
  -- 逐面缺陷界（face_defect_cubic_of_L_le，k=2 口径）
  have hbound : ∀ f : Fin F,
      |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
          (taylorGAvg u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
          (Ns f) (uJump f)| ≤ faceConst ΛR M3 Cj η0 L0 * (hQ:ℝ) ^ 3 := by
    intro f
    have h1 := face_defect_cubic_of_L_le ΛR (Ns f)
      (taylorG u (cs f) (faceXi faces f)) (taylorGAvg u (cs f) (faceXi faces f))
      (uJump f) ((ηs f : ℚ) : ℝ) η0 M3 Cj (hQ:ℝ) (Ls f)
      (hgdef f) (hjump f) (hN f) (hLpos f) (hηle f) (hηnn f) hM0 hhpos hCj hη0 (hLh f)
    have h2 : (2 * rowAbsSum ΛR * M3 + Cj * η0 / Ls f) * (hQ:ℝ) ^ 3
        ≤ faceConst ΛR M3 Cj η0 L0 * (hQ:ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (hconst f) (pow_nonneg (le_of_lt hhpos) 3)
    exact le_trans h1 h2
  -- 面缺陷识别 ⇒ Dpair 统一界
  have hDbound : ∀ f : Fin F,
      |Dpair f| ≤ faceConst ΛR M3 Cj η0 L0 * (hQ:ℝ) ^ 3 :=
    fun f => le_trans (hDface f) (hbound f)
  -- 一致性（energy 口径）：加权 Cauchy–Schwarz
  have hcons : Consistent (aH Λ ηs faces) uExact u_h (energyNorm faces ηs)
      (Real.sqrt (F : ℝ) * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin) (hQ:ℝ) 3 := by
    intro v
    have h1 : |aH Λ ηs faces (uExact - u_h) v| = |defectPairing Dpair faces v| := by
      rw [hrow v]
    rw [h1]
    have h2 : |defectPairing Dpair faces v|
        ≤ (Real.sqrt (F : ℝ) * (faceConst ΛR M3 Cj η0 L0 * (hQ:ℝ) ^ 3) / Real.sqrt ηmin)
            * energyNorm faces ηs v :=
      abs_defectPairing_le_uniform Λ ηs faces hηs Dpair v
        (faceConst ΛR M3 Cj η0 L0 * (hQ:ℝ) ^ 3) ηmin hDbound hηmin
        (mul_nonneg (faceConst_nonneg ΛR M3 Cj η0 L0 hM0 hCj hη0 hL0pos)
          (pow_nonneg (le_of_lt hhpos) 3)) hηminpos
    have h3 : (Real.sqrt (F : ℝ) * (faceConst ΛR M3 Cj η0 L0 * (hQ:ℝ) ^ 3) / Real.sqrt ηmin)
        = (Real.sqrt (F : ℝ) * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin) * (hQ:ℝ) ^ 3 := by
      ring
    rw [h3] at h2
    exact h2
  -- 强制腿 + 汇总（fvm_convergence_energy_eta_large）
  have hCcons : 0 ≤ Real.sqrt (F : ℝ) * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (faceConst_nonneg ΛR M3 Cj η0 L0
      hM0 hCj hη0 hL0pos)) (Real.sqrt_nonneg _)
  exact fvm_convergence_energy_eta_large Λ ηs C_grad faces hE hC hηs hgradCtrl hbig
    uExact u_h (Real.sqrt (F : ℝ) * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin)
    (hQ:ℝ) 3 hCcons (le_of_lt hhpos) hcons

/-! ## 6. 推论一：有效二阶（面基数 h-标度 `F·h² ≤ cF`） -/

/-- **有效二阶推论**：`F·h² ≤ cF`（2D 拟一致面基数）⇒
    `energyNorm(u−u_h) ≤ (√cF·Cface/√ηmin / c)·h²`。
    （`√F·h³ = √(F·h²)·h² ≤ √cF·h²`。） -/
theorem fvm_end_to_end_energy_order2 {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (C_grad : ℚ) (hE : 0 < F) (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin F, 0 < ηs f)
    (hbig : ∀ f : Fin F, 4 * C_grad < ηs f)
    (hgradCtrl : FaceGradCtrl)
    (uExact u_h : Fin C → CellMom)
    (Dpair : Fin F → ℝ)
    (ΛR : Fin 2 → Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (cs Ns : Fin F → Fin 2 → ℝ) (Ls : Fin F → ℝ) (uJump : Fin F → ℝ)
    (M3 Cj η0 L0 ηmin cF : ℝ) (hQ : ℚ)
    (hf : ContDiff ℝ 3 u) (hM : ∀ x : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M3)
    (hSR : ∀ f : Fin F, ShapeRegular (faces f).v hQ)
    (hQpos : 0 < hQ) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) (hL0pos : 0 < L0)
    (hN : ∀ f : Fin F, absNormR (Ns f) ≤ Ls f)
    (hLpos : ∀ f : Fin F, 0 < Ls f) (hLh : ∀ f : Fin F, Ls f ≤ (hQ:ℝ))
    (hL0 : ∀ f : Fin F, L0 ≤ Ls f)
    (hηle : ∀ f : Fin F, ((ηs f : ℚ) : ℝ) ≤ η0 / (hQ:ℝ))
    (hjump : ∀ f : Fin F, |uJump f| ≤ Cj * (hQ:ℝ) ^ 3)
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ)) (hηminpos : 0 < ηmin)
    (hFcard : (F : ℝ) * (hQ:ℝ) ^ 2 ≤ cF) (hcF : 0 ≤ cF)
    (hrow : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hDface : ∀ f : Fin F,
      |Dpair f| ≤ |faceFluxDefectR ((ηs f : ℚ) : ℝ) ΛR
        (taylorGAvg u (cs f) (faceXi faces f)) (taylorG u (cs f) (faceXi faces f))
        (Ns f) (uJump f)|) :
    energyNorm faces ηs (uExact - u_h)
      ≤ ((Real.sqrt cF * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin)
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 2 := by
  have hmain := fvm_end_to_end_energy Λ ηs faces C_grad hE hC hηs hbig hgradCtrl
    uExact u_h Dpair ΛR u cs Ns Ls uJump M3 Cj η0 L0 ηmin hQ
    hf hM hSR hQpos hCj hη0 hL0pos hN hLpos hLh hL0 hηle hjump hηmin hηminpos
    hrow hDface
  have hhpos : 0 < (hQ:ℝ) := by exact_mod_cast hQpos
  have hM0 : 0 ≤ M3 := le_trans (norm_nonneg _) (hM 0)
  have hcf : 0 ≤ faceConst ΛR M3 Cj η0 L0 :=
    faceConst_nonneg ΛR M3 Cj η0 L0 hM0 hCj hη0 hL0pos
  -- √F·h ≤ √cF
  have hFh : Real.sqrt (F : ℝ) * (hQ:ℝ) ≤ Real.sqrt cF := by
    have h1 : Real.sqrt ((F : ℝ) * (hQ:ℝ) ^ 2) ≤ Real.sqrt cF :=
      Real.sqrt_le_sqrt hFcard
    have h2 : Real.sqrt ((F : ℝ) * (hQ:ℝ) ^ 2)
        = Real.sqrt (F : ℝ) * (hQ:ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (le_of_lt hhpos)]
    rw [← h2]
    exact h1
  -- 常数重排：(√F·Cface/√ηmin/c)·h³ = ((√F·h)·Cface/√ηmin/c)·h² ≤ (√cF·Cface/√ηmin/c)·h²
  have hrearr : ((Real.sqrt (F : ℝ) * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin)
        / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 3
      = ((Real.sqrt (F : ℝ) * (hQ:ℝ)) * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 2 := by
    ring
  have hmono : ((Real.sqrt (F : ℝ) * (hQ:ℝ)) * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin
        / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 2
      ≤ ((Real.sqrt cF * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin)
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)) * (hQ:ℝ) ^ 2 := by
    have hcoepos : 0 < ((coerConst C_grad ηs hE : ℚ) : ℝ) :=
      hbridge_eta_large Λ ηs C_grad faces hE hC hηs hbig
    have hpos : 0 ≤ faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin
        / ((coerConst C_grad ηs hE : ℚ) : ℝ) :=
      div_nonneg (div_nonneg hcf (Real.sqrt_nonneg _)) (le_of_lt hcoepos)
    have hmul := mul_le_mul_of_nonneg_right hFh hpos
    -- hmul : (√F·hR) * (faceConst/√ηmin/c) ≤ √cF * (faceConst/√ηmin/c)
    have hlhs : (Real.sqrt (F : ℝ) * (hQ:ℝ)) * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)
        = (Real.sqrt (F : ℝ) * (hQ:ℝ))
            * (faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin
                / ((coerConst C_grad ηs hE : ℚ) : ℝ)) := by
      ring
    have hrhs : Real.sqrt cF * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)
        = Real.sqrt cF
            * (faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin
                / ((coerConst C_grad ηs hE : ℚ) : ℝ)) := by
      ring
    have hfac : (Real.sqrt (F : ℝ) * (hQ:ℝ)) * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin
          / ((coerConst C_grad ηs hE : ℚ) : ℝ)
        ≤ Real.sqrt cF * faceConst ΛR M3 Cj η0 L0 / Real.sqrt ηmin
          / ((coerConst C_grad ηs hE : ℚ) : ℝ) := by
      rw [hlhs, hrhs]
      exact hmul
    exact mul_le_mul_of_nonneg_right hfac (pow_nonneg (le_of_lt hhpos) 2)
  rw [hrearr] at hmain
  exact le_trans hmain hmono

/-! ## 7. 推论二：l2 口径（带平均模控制 hmean + 谱隙 binder hmeanspectral） -/

/-- **l2 推论（平均模控制线）**：能量界 + 零均值 + 谱隙 ⇒ ℓ2 误差界。

    数学依据：energyNorm 是跳半范数（常数场在核内，`no_l2_energyNorm_equivalence`
    证明二者不等价）；商掉常数核后，**零均值**子空间上跳范数控制 ℓ2
    （加权图 Laplacian 谱隙）。三个前提：
    * `hmean`（离散守恒/零均值）：`Σ_K (uExact−u_h)_K.u = 0`；
    * `hmeanspectral`（谱隙，命名 binder）：零均值标量场 `l2 ≤ Csp·energyNorm(constField u)`；
    * `hmeanembed`（误差嵌入识别，命名 binder）：
      `energyNorm(constField meanErr) ≤ Cemb·energyNorm(uExact−u_h)`。
      ⚠️ 该识别是**实质性假设**：全矩空间上 jump 核含全局多项式矩场
      （重构跳为 0 而均值模非零），故 embedding 不能无条件成立；见假设账本 B3。 -/
theorem fvm_convergence_l2_of_mean {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (uExact u_h : Fin C → CellMom) (Ccons c Csp Cemb h : ℝ) (k : ℕ)
    (henergy : energyNorm faces ηs (uExact - u_h) ≤ (Ccons / c) * h ^ k)
    (hmean : ∑ K : Fin C, ((uExact - u_h) K).u = 0)
    (hmeanspectral : ∀ u : Fin C → ℚ, (∑ K : Fin C, u K = 0) →
        AssembleProbe.l2 (fun K : Fin C => ((u K : ℚ) : ℝ))
          ≤ Csp * energyNorm faces ηs (constField u))
    (hmeanembed : energyNorm faces ηs (constField (fun K : Fin C => ((uExact - u_h) K).u))
        ≤ Cemb * energyNorm faces ηs (uExact - u_h))
    (hCsp : 0 ≤ Csp) (hCemb : 0 ≤ Cemb) :
    AssembleProbe.l2 (meansOf (uExact - u_h))
      ≤ (Csp * Cemb * Ccons / c) * h ^ k := by
  set e : Fin C → ℚ := fun K => ((uExact - u_h) K).u with he
  have h1 : AssembleProbe.l2 (meansOf (uExact - u_h))
      = AssembleProbe.l2 (fun K : Fin C => ((e K : ℚ) : ℝ)) := by
    rw [he]
    rfl
  have h2 := hmeanspectral e (by rw [he]; exact hmean)
  have h3 : Csp * energyNorm faces ηs (constField e)
      ≤ Csp * (Cemb * energyNorm faces ηs (uExact - u_h)) := by
    rw [he]
    exact mul_le_mul_of_nonneg_left hmeanembed hCsp
  have h4 : Csp * (Cemb * energyNorm faces ηs (uExact - u_h))
      ≤ Csp * Cemb * ((Ccons / c) * h ^ k) := by
    have := mul_le_mul_of_nonneg_left henergy (mul_nonneg hCsp hCemb)
    -- this : Csp*Cemb * energyNorm ≤ Csp*Cemb * ((Ccons/c) * h^k)
    have ha : Csp * (Cemb * energyNorm faces ηs (uExact - u_h))
        = Csp * Cemb * energyNorm faces ηs (uExact - u_h) := by ring
    rw [ha]
    exact this
  calc AssembleProbe.l2 (meansOf (uExact - u_h))
      = AssembleProbe.l2 (fun K : Fin C => ((e K : ℚ) : ℝ)) := h1
    _ ≤ Csp * energyNorm faces ηs (constField e) := h2
    _ ≤ Csp * (Cemb * energyNorm faces ηs (uExact - u_h)) := h3
    _ ≤ Csp * Cemb * ((Ccons / c) * h ^ k) := h4
    _ = (Csp * Cemb * Ccons / c) * h ^ k := by ring

/-! ## 8. 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx -/

#print axioms HOFVM.EndToEndProbe.norm_pi_single_one_le
#print axioms HOFVM.EndToEndProbe.taylor_gdef_of_smooth
#print axioms HOFVM.EndToEndProbe.xi_le_of_shapeRegular
#print axioms HOFVM.EndToEndProbe.faceConst_nonneg
#print axioms HOFVM.EndToEndProbe.abs_defectPairing_le
#print axioms HOFVM.EndToEndProbe.abs_defectPairing_le_uniform
#print axioms HOFVM.EndToEndProbe.cell_residual_le_of_face_bounds_sigma
#print axioms HOFVM.EndToEndProbe.residual_dual_l2_of_face_bounds
#print axioms HOFVM.EndToEndProbe.fvm_end_to_end_energy
#print axioms HOFVM.EndToEndProbe.fvm_end_to_end_energy_order2
#print axioms HOFVM.EndToEndProbe.fvm_convergence_l2_of_mean

end HOFVM.EndToEndProbe
