/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.ConsistencyAssembly

namespace AssemblyConsProbe

open HOFVM AssembleProbe Matrix CMath


/-- 装配行（`HOFVM.assembledRow` 的环通用镜像）：逐邻通量和。 -/
def assembledRowG {R : Type*} [CommRing R] {C N : ℕ} (F : (Fin N → R) → Fin C → Fin C → R)
    (nbr : Fin C → Finset (Fin C)) (u : Fin N → R) (K : Fin C) : R :=
  ∑ L ∈ nbr K, F u K L

/-- 装配矩阵（`HOFVM.assembledMatrix` 的环通用镜像）：`A_Kj = Σ_L F(e_j)_{K,L}`。 -/
def assembledMatrixG {R : Type*} [CommRing R] {C N : ℕ} (F : (Fin N → R) → Fin C → Fin C → R)
    (nbr : Fin C → Finset (Fin C)) : Matrix (Fin C) (Fin N) R :=
  fun K j => ∑ L ∈ nbr K, F (Pi.single j 1) K L

/-- 通量对全局数据的线性性（`HOFVM.LinearFlux` 的环通用镜像）。 -/
def LinearFluxG {R : Type*} [CommRing R] {C N : ℕ} (F : (Fin N → R) → Fin C → Fin C → R) : Prop :=
  (∀ K L, F 0 K L = 0) ∧
  (∀ u v K L, F (u + v) K L = F u K L + F v K L) ∧
  (∀ c u K L, F (c • u) K L = c * F u K L)

/-- 环通用镜像的忠实性（ℚ 实例 = `HOFVM.assembledMatrix`，定义相等）。 -/
theorem assembledMatrixG_eq {C N : ℕ} (F : (Fin N → ℚ) → Fin C → Fin C → ℚ)
    (nbr : Fin C → Finset (Fin C)) :
    assembledMatrixG F nbr = assembledMatrix F nbr := rfl

theorem assembledRowG_eq {C N : ℕ} (F : (Fin N → ℚ) → Fin C → Fin C → ℚ)
    (nbr : Fin C → Finset (Fin C)) (u : Fin N → ℚ) (K : Fin C) :
    assembledRowG F nbr u K = assembledRow F nbr u K := rfl

/-- **装配恒等式（环通用）**：`(A·u) K = assembledRow = Σ_L F u K L`。
`HOFVM.assembledMatrix_mulVec`（ℚ）的镜像证明，供 ℝ 分析层使用。 -/
theorem assembledMatrixG_mulVec {R : Type*} [CommRing R] {C N : ℕ}
    (F : (Fin N → R) → Fin C → Fin C → R) (nbr : Fin C → Finset (Fin C))
    (hF : LinearFluxG F) (u : Fin N → R) (K : Fin C) :
    (assembledMatrixG F nbr).mulVec u K = assembledRowG F nbr u K := by
  unfold assembledMatrixG assembledRowG Matrix.mulVec dotProduct
  simp only [mul_comm]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  symm
  let T : (Fin N → R) →ₗ[R] R :=
    { toFun := fun u => F u K L
      map_add' := fun x y => hF.2.1 x y K L
      map_smul' := fun c x => hF.2.2 c x K L }
  have hu : u = ∑ j : Fin N, u j • Pi.single j 1 := by
    funext i
    simp [Pi.single_apply]
  calc
    F u K L = T u := rfl
    _ = T (∑ j : Fin N, u j • Pi.single j 1) := congrArg T hu
    _ = ∑ j : Fin N, T (u j • Pi.single j 1) := by rw [map_sum]
    _ = ∑ j : Fin N, u j * F (Pi.single j 1) K L := by
      apply Finset.sum_congr rfl
      intro j _
      exact hF.2.2 (u j) (Pi.single j 1) K L

/-! ## 1. hrow 最小闭合：装配行分解 + hrhs ⇒ 残差 = 面缺陷和 -/

/-- **扰动 hrow（无 hrhs，代数恒等式）**：
`truncationResidual K = (精确通量面和 − 源项) + 面缺陷和`。
`hrowSplit`（装配行分解）：`(A·uExact) K = exactSum K + directedDefectSum left right D K`，
由装配恒等式 + 逐面通量分解 + 面/邻对齐给出（见 `hrowG_of_assembly`）。 -/
theorem residual_eq_quad_add_defect {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (left right : Fin M → Fin C) (D : Fin C → Fin C → ℝ)
    (exactSum : Fin C → ℝ)
    (hrowSplit : ∀ K : Fin C,
      (A *ᵥ uExact) K = exactSum K + directedDefectSum left right D K) :
    ∀ K : Fin C, truncationResidual A uExact rhs K
      = (exactSum K - rhs K) + directedDefectSum left right D K := by
  intro K
  have h1 : truncationResidual A uExact rhs K = (A *ᵥ uExact) K - rhs K := by
    unfold truncationResidual
    rw [Pi.sub_apply]
  rw [h1, hrowSplit K]
  ring

/-- **hrow 最小闭合（`hrow_of_hrhs`）**：装配行分解 `hrowSplit` + 精确平衡 `hrhs`
（`rhs K = exactSum K`，即「精确通量的胞内平衡」显式 binder）
⇒ `truncationResidual K = directedDefectSum left right D K`。
这正是 `AssembleProbe.cell_residual_le_face_abs_sum` 的 `hrow` binder 的 discharge。 -/
theorem hrow_of_hrhs {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (left right : Fin M → Fin C) (D : Fin C → Fin C → ℝ)
    (exactSum : Fin C → ℝ)
    (hrowSplit : ∀ K : Fin C,
      (A *ᵥ uExact) K = exactSum K + directedDefectSum left right D K)
    (hrhs : ∀ K : Fin C, rhs K = exactSum K) :
    ∀ K : Fin C, truncationResidual A uExact rhs K = directedDefectSum left right D K := by
  intro K
  rw [residual_eq_quad_add_defect A uExact rhs left right D exactSum hrowSplit K, hrhs K]
  ring

/-- 面缺陷和的直接界（`cell_residual_le_of_face_bounds` 的中间段独立成引理，
供无 hrhs 的 T4 扰动口径复用）：`|directedDefectSum K| ≤ 2·M·Cface·h^(k+1)`。 -/
theorem defectSum_le_of_face_bounds {C M : ℕ} (left right : Fin M → Fin C)
    (D : Fin C → Fin C → ℝ) (Cface h : ℝ) (k : ℕ)
    (hface : ∀ K L : Fin C, |D K L| ≤ Cface * h ^ (k + 1))
    (K : Fin C) :
    |directedDefectSum left right D K| ≤ 2 * (M : ℝ) * Cface * h ^ (k + 1) := by
  show |∑ σ : Fin M, faceContrib left right D K σ| ≤ _
  have h1 : |∑ σ : Fin M, faceContrib left right D K σ|
      ≤ ∑ σ : Fin M, |faceContrib left right D K σ| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ σ : Fin M, |faceContrib left right D K σ|
      ≤ ∑ σ : Fin M, (|D (left σ) (right σ)| + |D (right σ) (left σ)|) :=
    Finset.sum_le_sum fun σ _ => abs_faceContrib_le left right D K σ
  have h3 : ∑ σ : Fin M, (|D (left σ) (right σ)| + |D (right σ) (left σ)|)
      = ∑ σ : Fin M, |D (left σ) (right σ)| + ∑ σ : Fin M, |D (right σ) (left σ)| :=
    Finset.sum_add_distrib
  have h4 : ∑ σ : Fin M, |D (left σ) (right σ)| ≤ (M : ℝ) * (Cface * h ^ (k + 1)) := by
    refine (Finset.sum_le_sum fun σ _ => hface (left σ) (right σ)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 : ∑ σ : Fin M, |D (right σ) (left σ)| ≤ (M : ℝ) * (Cface * h ^ (k + 1)) := by
    refine (Finset.sum_le_sum fun σ _ => hface (right σ) (left σ)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h6 : |∑ σ : Fin M, faceContrib left right D K σ|
      ≤ (M : ℝ) * (Cface * h ^ (k + 1)) + M * (Cface * h ^ (k + 1)) :=
    h1.trans (h2.trans ((le_of_eq h3).trans (add_le_add h4 h5)))
  have h7 : (M : ℝ) * (Cface * h ^ (k + 1)) + M * (Cface * h ^ (k + 1))
      = 2 * M * Cface * h ^ (k + 1) := by ring
  exact h6.trans_eq h7

/-! ## 2. 装配行分解的推导（镜像结构 + 环通用 hrowG + ℝ 实例） -/

/-- 面贡献（`AssembleProbe.faceContrib` 的环通用镜像）。 -/
def faceContribG {R : Type*} [Add R] [Zero R] {C M : ℕ} (left right : Fin M → Fin C)
    (D : Fin C → Fin C → R) (K : Fin C) (σ : Fin M) : R :=
  (if left σ = K then D (left σ) (right σ) else 0)
    + (if right σ = K then D (right σ) (left σ) else 0)

/-- 单元面缺陷和（`AssembleProbe.directedDefectSum` 的环通用镜像）。 -/
def directedDefectSumG {R : Type*} [AddCommMonoid R] {C M : ℕ} (left right : Fin M → Fin C)
    (D : Fin C → Fin C → R) (K : Fin C) : R := ∑ σ, faceContribG left right D K σ

/-- ℝ 实例回接 `AssembleProbe.directedDefectSum`（hrow binder 的目标结构）。 -/
theorem directedDefectSumG_eq {C M : ℕ} (left right : Fin M → Fin C)
    (D : Fin C → Fin C → ℝ) (K : Fin C) :
    directedDefectSumG left right D K = directedDefectSum left right D K := by
  unfold directedDefectSumG directedDefectSum
  exact Finset.sum_congr rfl fun σ _ => rfl

/-- **环通用组装一致性**：装配恒等式（`assembledMatrixG_mulVec`）+ 逐面通量分解 `hdec`
（ℚ 层由 `physicalFluxDefect := 通量 − 精确通量` 的定义给出，见 `flux_eq_exact_add_defect`）
+ 面/邻对齐 `halign`（网格结构 binder：面枚举与邻胞列表一致，每内面恰一次）
+ 精确平衡 `hrhs` ⇒ 截断残差 = 逐面缺陷和（环通用 hrow）。 -/
theorem hrowG_of_assembly {R : Type*} [CommRing R] {C M : ℕ}
    (F : (Fin C → R) → Fin C → Fin C → R) (nbr : Fin C → Finset (Fin C))
    (hF : LinearFluxG F) (uExact rhs : Fin C → R)
    (left right : Fin M → Fin C) (D exactF : Fin C → Fin C → R)
    (hdec : ∀ K L, F uExact K L = exactF K L + D K L)
    (hrhs : ∀ K, rhs K = ∑ L ∈ nbr K, exactF K L)
    (halign : ∀ K, ∑ L ∈ nbr K, D K L = directedDefectSumG left right D K) :
    ∀ K, truncationResidual (assembledMatrixG F nbr) uExact rhs K
        = directedDefectSumG left right D K := by
  intro K
  have hmv : (assembledMatrixG F nbr).mulVec uExact K = ∑ L ∈ nbr K, F uExact K L :=
    assembledMatrixG_mulVec F nbr hF uExact K
  have hsum : (∑ L ∈ nbr K, F uExact K L)
      = (∑ L ∈ nbr K, exactF K L) + directedDefectSumG left right D K := by
    conv_lhs => rw [Finset.sum_congr rfl (fun L _ => hdec K L)]
    rw [Finset.sum_add_distrib, halign K]
  have h1 : truncationResidual (assembledMatrixG F nbr) uExact rhs K
      = (∑ L ∈ nbr K, F uExact K L) - rhs K := by
    unfold truncationResidual
    rw [Pi.sub_apply, hmv]
  rw [h1, hsum, hrhs K]
  ring

/-- ℝ 层（分析层）组装一致性：`assembledMatrixG` 实例 + `AssembleProbe.directedDefectSum`。 -/
theorem hrow_of_assembly {C M : ℕ} (F : (Fin C → ℝ) → Fin C → Fin C → ℝ)
    (nbr : Fin C → Finset (Fin C)) (hF : LinearFluxG F) (uExact rhs : Fin C → ℝ)
    (left right : Fin M → Fin C) (D exactF : Fin C → Fin C → ℝ)
    (hdec : ∀ K L, F uExact K L = exactF K L + D K L)
    (hrhs : ∀ K, rhs K = ∑ L ∈ nbr K, exactF K L)
    (halign : ∀ K, ∑ L ∈ nbr K, D K L = directedDefectSum left right D K) :
    ∀ K, truncationResidual (assembledMatrixG F nbr) uExact rhs K
        = directedDefectSum left right D K := by
  intro K
  have hg := hrowG_of_assembly F nbr hF uExact rhs left right D exactF hdec hrhs
    (fun K => (halign K).trans (directedDefectSumG_eq left right D K).symm) K
  rwa [directedDefectSumG_eq left right D K] at hg

/-! ## 3. ℚ 层 literal glue：真实装配矩阵与物理通量缺陷（已证零件直接接线） -/

/-- ℚ 层 glue 1（literal）：真实装配矩阵的行作用 = 逐邻通量和。
`HOFVM.assembledMatrix_mulVec` 直接给出（`assembledRow` 是 def，up-to-defeq）。 -/
theorem rowActionQ {C : ℕ} (F : (Fin C → ℚ) → Fin C → Fin C → ℚ)
    (nbr : Fin C → Finset (Fin C)) (hF : LinearFlux F) (u : Fin C → ℚ) (K : Fin C) :
    (assembledMatrix F nbr).mulVec u K = ∑ L ∈ nbr K, F u K L :=
  assembledMatrix_mulVec F nbr hF u K

/-- ℚ 层 glue 2（literal）：物理通量 = 精确物理通量 + 通量缺陷。
这是 `physicalFluxDefect` 定义（`缺陷 := 通量 − 精确通量`）的重排；
缺陷的两部分拆分（梯度部分 + 跳跃部分）由已证 `physicalFluxDefect_eq_parts` 给出，
面级界由 `HOFVM.face_defect_total_le`（ℝ 层 `faceFluxDefectR`）收口。 -/
theorem flux_eq_exact_add_defect (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dL : CellMom) (g : Pt) :
    integratedSipgFlux η dK dL Λ v σ w τ =
      exactPhysicalFlux Λ g (integratedNormal v σ)
        + physicalFluxDefect η Λ v σ w τ dK dL g := by
  have h : integratedSipgFlux η dK dL Λ v σ w τ
        - exactPhysicalFlux Λ g (integratedNormal v σ)
      = physicalFluxDefect η Λ v σ w τ dK dL g := rfl
  exact (sub_eq_iff_eq_add.1 h).trans (add_comm _ _)

/-- ℚ 层组装一致性（literal 链，真用 `HOFVM.assembledMatrix_mulVec`）：
行作用（装配）+ 通量分解 + 平衡 + 面/邻对齐 ⇒ 截断残差 = 逐面缺陷和（ℚ 层 hrow）。 -/
theorem hrowQ_of_parts {C M : ℕ} (F : (Fin C → ℚ) → Fin C → Fin C → ℚ)
    (nbr : Fin C → Finset (Fin C)) (hF : LinearFlux F) (u rhs : Fin C → ℚ)
    (left right : Fin M → Fin C) (D exactF : Fin C → Fin C → ℚ)
    (hdec : ∀ K L, F u K L = exactF K L + D K L)
    (hrhs : ∀ K, rhs K = ∑ L ∈ nbr K, exactF K L)
    (halign : ∀ K, ∑ L ∈ nbr K, D K L = directedDefectSumG left right D K) :
    ∀ K, truncationResidual (assembledMatrix F nbr) u rhs K
        = directedDefectSumG left right D K := by
  intro K
  have h1 : truncationResidual (assembledMatrix F nbr) u rhs K
      = (∑ L ∈ nbr K, F u K L) - rhs K := by
    unfold truncationResidual
    rw [Pi.sub_apply, rowActionQ F nbr hF u K]
  have hsum : (∑ L ∈ nbr K, F u K L)
      = (∑ L ∈ nbr K, exactF K L) + directedDefectSumG left right D K := by
    conv_lhs => rw [Finset.sum_congr rfl (fun L _ => hdec K L)]
    rw [Finset.sum_add_distrib, halign K]
  rw [h1, hsum, hrhs K]
  ring

/-! ## 4. 端到端：hrow + 面界 + 网格基数 ⇒ hcell（及条件收敛界） -/

/-- **端到端 hcell**：装配行分解 + hrhs + 面界 `|D K L| ≤ Cface·h^(k+1)`
⇒ `|truncationResidual K| ≤ 2·M·Cface·h^(k+1)`（M = 面数）。 -/
theorem hcell_of_assembly {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (left right : Fin M → Fin C) (D : Fin C → Fin C → ℝ)
    (exactSum : Fin C → ℝ)
    (hrowSplit : ∀ K : Fin C,
      (A *ᵥ uExact) K = exactSum K + directedDefectSum left right D K)
    (hrhs : ∀ K : Fin C, rhs K = exactSum K)
    (Cface h : ℝ) (k : ℕ) (hface : ∀ K L : Fin C, |D K L| ≤ Cface * h ^ (k + 1))
    (K : Fin C) :
    |truncationResidual A uExact rhs K| ≤ 2 * (M : ℝ) * Cface * h ^ (k + 1) :=
  cell_residual_le_of_face_bounds A uExact rhs left right D
    (hrow_of_hrhs A uExact rhs left right D exactSum hrowSplit hrhs) Cface h k hface K

/-- 面界接入（`face_defect_total_le` 经已证 `face_defect_cubic_of_L_le` → hface 口径，k = 2）：
`|faceFluxDefectR| ≤ (2·rowAbsSum Λ·Mgr + Cj·η0/Lb)·h³` ⇒ `|D K L| ≤ Cface·h³`。 -/
theorem hface_of_faceFluxDefectR {C : ℕ} (D : Fin C → Fin C → ℝ)
    (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ)
    (uJump : Fin C → Fin C → ℝ) (η η0 Mgr Cj h Lb : ℝ)
    (hD : ∀ K L, D K L = faceFluxDefectR η Λ (gAvg K L) (g K L) (Nf K L) (uJump K L))
    (hgdef : ∀ K L, ‖gAvg K L - g K L‖ ≤ Mgr * h ^ 2)
    (hjump : ∀ K L, |uJump K L| ≤ Cj * h ^ 3)
    (hN : ∀ K L, absNormR (Nf K L) ≤ Lb) (hLpos : 0 < Lb) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ Mgr) (hhpos : 0 < h) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) (hLb : Lb ≤ h) :
    ∀ K L : Fin C, |D K L| ≤ (2 * rowAbsSum Λ * Mgr + Cj * η0 / Lb) * h ^ 3 := by
  intro K L
  rw [hD K L]
  exact face_defect_cubic_of_L_le Λ (Nf K L) (g K L) (gAvg K L) (uJump K L) η η0 Mgr Cj h Lb
    (hgdef K L) (hjump K L) (hN K L) hLpos hη hηnn hM0 hhpos hCj hη0 hLb

/-- 端到端 hcell（k = 2 口径，面界来自已证 `face_defect_total_le`）：
`|truncationResidual K| ≤ 2·M·(2·rowAbsSum Λ·Mgr + Cj·η0/Lb)·h³`。 -/
theorem hcell_of_faceFluxDefectR {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (left right : Fin M → Fin C) (D : Fin C → Fin C → ℝ)
    (exactSum : Fin C → ℝ)
    (hrowSplit : ∀ K : Fin C, (A *ᵥ uExact) K = exactSum K + directedDefectSum left right D K)
    (hrhs : ∀ K : Fin C, rhs K = exactSum K)
    (Λ : Fin 2 → Fin 2 → ℝ) (gAvg g Nf : Fin C → Fin C → Fin 2 → ℝ) (uJump : Fin C → Fin C → ℝ)
    (η η0 Mgr Cj h Lb : ℝ)
    (hD : ∀ K L, D K L = faceFluxDefectR η Λ (gAvg K L) (g K L) (Nf K L) (uJump K L))
    (hgdef : ∀ K L, ‖gAvg K L - g K L‖ ≤ Mgr * h ^ 2)
    (hjump : ∀ K L, |uJump K L| ≤ Cj * h ^ 3)
    (hN : ∀ K L, absNormR (Nf K L) ≤ Lb) (hLpos : 0 < Lb) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ Mgr) (hhpos : 0 < h) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) (hLb : Lb ≤ h) :
    ∀ K : Fin C, |truncationResidual A uExact rhs K|
      ≤ 2 * (M : ℝ) * (2 * rowAbsSum Λ * Mgr + Cj * η0 / Lb) * h ^ 3 :=
  fun K => hcell_of_assembly A uExact rhs left right D exactSum hrowSplit hrhs
    (2 * rowAbsSum Λ * Mgr + Cj * η0 / Lb) h 2
    (hface_of_faceFluxDefectR D Λ gAvg g Nf uJump η η0 Mgr Cj h Lb hD hgdef hjump hN hLpos
      hη hηnn hM0 hhpos hCj hη0 hLb) K

/-- **端到端一致性 ⇒ 条件收敛**（sup 口径，k−1 阶）：装配行分解 + hrhs + 面界 + 网格基数
+ 强制性 ⇒ `‖uExact − u_h‖ ≤ (c1·Ccell/c)·h^(k−1)`，Ccell = 2·M·Cface。 -/
theorem fvm_convergence_of_assembly {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hsol : A *ᵥ u_h = rhs)
    (left right : Fin M → Fin C) (D : Fin C → Fin C → ℝ) (exactSum : Fin C → ℝ)
    (hrowSplit : ∀ K : Fin C, (A *ᵥ uExact) K = exactSum K + directedDefectSum left right D K)
    (hrhs : ∀ K : Fin C, rhs K = exactSum K)
    (c c1 Cface h : ℝ) (k : ℕ)
    (hcoer : Coercive (fun v w => dotProduct (A *ᵥ v) w) (fun v => ‖v‖) c)
    (hc : 0 < c) (hcard : (C : ℝ) * h ^ 2 ≤ c1) (hhpos : 0 < h) (hCface : 0 ≤ Cface)
    (hk : 1 ≤ k)
    (hface : ∀ K L : Fin C, |D K L| ≤ Cface * h ^ (k + 1)) :
    ‖uExact - u_h‖ ≤ (c1 * (2 * (M : ℝ) * Cface) / c) * h ^ (k - 1) :=
  fvm_convergence_of_face_bounds A uExact u_h rhs hsol c c1 (2 * (M : ℝ) * Cface) h k
    hcoer hc hcard hhpos
    (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M)) hCface) hk
    (fun K => hcell_of_assembly A uExact rhs left right D exactSum hrowSplit hrhs
      Cface h k hface K)

/-! ## 5. T4 面求积一致性（显式 binder + 扰动口径 + 点态 Taylor 余项起点） -/

/-- **T4（面求积一致性，显式 binder）**：`exactSum K = Σ_σ exactPhysicalFlux Λ (∇u(x_σ)) N_σ`
（3 点 Gauss 面求积），`rhs K = f_K·|K|`（中点源项 × 单元体积）。断言：
`|Σ_σ 精确物理通量求积 − f_K·|K|| ≤ Cq·h²·|K|`。
3 点 Gauss 对 ∇u 的求积误差低于此口径；完整证明需面求积误差公式
（Mathlib 无 Gauss 误差定理）+ 散度定理匹配，故作显式 binder。 -/
def FaceQuadConsistencyK {C : ℕ} (exactSum rhs : Fin C → ℝ) (cellVol : Fin C → ℝ)
    (Cq h : ℝ) : Prop :=
  ∀ K : Fin C, |exactSum K - rhs K| ≤ Cq * h ^ 2 * cellVol K

/-- **T4 扰动单元界**：残差 = 求积失配 + 面缺陷和
⇒ `|truncationResidual K| ≤ Cq·h²·|K| + 2·M·Cface·h^(k+1)`。 -/
theorem hcell_of_T4 {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (left right : Fin M → Fin C) (D : Fin C → Fin C → ℝ)
    (exactSum cellVol : Fin C → ℝ)
    (hrowSplit : ∀ K : Fin C, (A *ᵥ uExact) K = exactSum K + directedDefectSum left right D K)
    (Cq Cface h : ℝ) (k : ℕ)
    (hquad : FaceQuadConsistencyK exactSum rhs cellVol Cq h)
    (hface : ∀ K L : Fin C, |D K L| ≤ Cface * h ^ (k + 1))
    (K : Fin C) :
    |truncationResidual A uExact rhs K|
      ≤ Cq * h ^ 2 * cellVol K + 2 * (M : ℝ) * Cface * h ^ (k + 1) := by
  have hres := residual_eq_quad_add_defect A uExact rhs left right D exactSum hrowSplit K
  have habs := abs_add_le (exactSum K - rhs K) (directedDefectSum left right D K)
  have hq := hquad K
  have hd := defectSum_le_of_face_bounds left right D Cface h k hface K
  rw [hres]
  exact habs.trans (add_le_add hq hd)

/-- T4 分析层起点：一维 Lagrange 点态余项界
（Mathlib `taylor_mean_remainder_bound` 的 n = 1 直接实例）。
面求积的每节点误差由此类点态余项控制；聚合到面/单元为后续腿。 -/
theorem taylor_remainder_n1 (f : ℝ → ℝ) (a b x Cq : ℝ)
    (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (hx : x ∈ Set.Icc a b)
    (hdd : ∀ y ∈ Set.Icc a b, ‖iteratedDerivWithin 2 f (Set.Icc a b) y‖ ≤ Cq) :
    ‖f x - taylorWithinEval f 1 (Set.Icc a b) a x‖ ≤ Cq * (x - a) ^ 2 := by
  have h := taylor_mean_remainder_bound hab hf hx hdd
  simpa using h

end AssemblyConsProbe

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms AssemblyConsProbe.assembledMatrixG_mulVec
#print axioms AssemblyConsProbe.assembledMatrixG_eq
#print axioms AssemblyConsProbe.directedDefectSumG_eq
#print axioms AssemblyConsProbe.residual_eq_quad_add_defect
#print axioms AssemblyConsProbe.hrow_of_hrhs
#print axioms AssemblyConsProbe.defectSum_le_of_face_bounds
#print axioms AssemblyConsProbe.hrowG_of_assembly
#print axioms AssemblyConsProbe.hrow_of_assembly
#print axioms AssemblyConsProbe.rowActionQ
#print axioms AssemblyConsProbe.flux_eq_exact_add_defect
#print axioms AssemblyConsProbe.hrowQ_of_parts
#print axioms AssemblyConsProbe.hcell_of_assembly
#print axioms AssemblyConsProbe.hface_of_faceFluxDefectR
#print axioms AssemblyConsProbe.hcell_of_faceFluxDefectR
#print axioms AssemblyConsProbe.fvm_convergence_of_assembly
#print axioms AssemblyConsProbe.hcell_of_T4
#print axioms AssemblyConsProbe.taylor_remainder_n1
