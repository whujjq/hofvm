/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.CoerciveConvergence
import HOFVM.DefectBoundsR
import HOFVM.FixReview
import HOFVM.RecoveredErrorEquation
import HOFVM.ConsistencyBound
import HOFVM.RouteAAssembly

namespace AssembleProbe

open HOFVM Matrix

/-! ## 0. 记号：ℓ1 / ℓ2 辅助范数 -/

/-- 欧氏（ℓ2）范数：`‖r‖₂ = √(Σ r_i²)`。注意这不是 `Fin C → ℝ` 的实例范数（sup）。 -/
noncomputable def l2 {C : ℕ} (r : Fin C → ℝ) : ℝ := Real.sqrt (∑ i, r i ^ 2)

/-- ℓ1 范数：`‖r‖₁ = Σ |r_i|`。 -/
noncomputable def l1 {C : ℕ} (r : Fin C → ℝ) : ℝ := ∑ i, |r i|

theorem l2_nonneg {C : ℕ} (r : Fin C → ℝ) : 0 ≤ l2 r := Real.sqrt_nonneg _

theorem dotProduct_comm_rev {C : ℕ} (a b : Fin C → ℝ) : dotProduct a b = dotProduct b a := by
  show ∑ i, a i * b i = ∑ i, b i * a i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- 残差分量 = 行作用 − 源项（`truncationResidual = A·uExact − rhs` 的展开）。
    与 `HOFVM.assembledRow`（`∑ L, F u K L`）/ `HOFVM.physicalCellInternal` 同型：
    环节 1 的 `hrow` 就是把这个行和识别为逐面缺陷和的待证命题。 -/
theorem truncationResidual_eq_row {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (K : Fin C) :
    truncationResidual A uExact rhs K = dotProduct (A K) uExact - rhs K := by
  show (A *ᵥ uExact - rhs) K = _
  simp [Matrix.mulVec_apply_eq_sum, dotProduct, Pi.sub_apply]

/-! ## 1. 面缺陷 → 单元残差（对齐 `physicalCellInternal` 的求和结构） -/

/-- 面缺陷 `D`（有向：`D K L` = 面 (K,L) 对单元 K 的通量缺陷）对单元 K 的贡献。
    求和结构与 `HOFVM.physicalCellInternal` / `HOFVM.directedCellInternal` 逐字对应：
    `if left = K then … else 0` + `if right = K then … else 0`。 -/
noncomputable def faceContrib {C M : ℕ} (left right : Fin M → Fin C) (D : Fin C → Fin C → ℝ)
    (K : Fin C) (σ : Fin M) : ℝ :=
  (if left σ = K then D (left σ) (right σ) else 0)
    + (if right σ = K then D (right σ) (left σ) else 0)

/-- 单元 K 的面缺陷和（`physicalCellInternal` 的 ℝ 层同构）。 -/
noncomputable def directedDefectSum {C M : ℕ} (left right : Fin M → Fin C)
    (D : Fin C → Fin C → ℝ) (K : Fin C) : ℝ := ∑ σ : Fin M, faceContrib left right D K σ

theorem abs_ite_zero_le {b : Prop} [Decidable b] (x : ℝ) : |(if b then x else 0)| ≤ |x| := by
  by_cases h : b <;> simp [h]

theorem abs_faceContrib_le {C M : ℕ} (left right : Fin M → Fin C) (D : Fin C → Fin C → ℝ)
    (K : Fin C) (σ : Fin M) :
    |faceContrib left right D K σ| ≤ |D (left σ) (right σ)| + |D (right σ) (left σ)| := by
  unfold faceContrib
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_ite_zero_le _
  · exact abs_ite_zero_le _

/-- **组装环节 1（三角不等式）**：`hrow`（待 discharge：局部截断分析把
`A·uExact − rhs` 的第 K 分量写成面缺陷和，对齐 `physicalCellInternal` 求和结构）
⇒ `|truncationResidual K| ≤ Σ_σ |faceContrib K σ|`。
σ 不与 K 相邻时贡献为 0，故右端即 `Σ_{σ∈∂K}`。 -/
theorem cell_residual_le_face_abs_sum
    {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (left right : Fin M → Fin C) (D : Fin C → Fin C → ℝ)
    (hrow : ∀ K : Fin C, truncationResidual A uExact rhs K = directedDefectSum left right D K)
    (K : Fin C) :
    |truncationResidual A uExact rhs K| ≤ ∑ σ : Fin M, |faceContrib left right D K σ| := by
  rw [hrow K]
  show |∑ σ : Fin M, faceContrib left right D K σ| ≤ ∑ σ : Fin M, |faceContrib left right D K σ|
  exact Finset.abs_sum_le_sum_abs _ _

/-- **组装环节 1'（面界 → 单元界）**：每面 `|D K L| ≤ Cface·h^(k+1)`
（来自 `HOFVM.face_defect_total_le`：`|面缺陷| ≤ C·h²·|σ|`，`|σ| ≤ h` 时为 `O(h³)`，k=2）
⇒ `|truncationResidual K| ≤ 2·M·Cface·h^(k+1)`。

紧的版本只对 σ ∈ ∂K 求和，常数是 `2·#{∂K}·Cface`（四边形网格 `#{∂K} ≤ 4`）；
`2·M` 是把全部面计入的保守版。每单元面数是待 discharge 的网格结构 binder。 -/
theorem cell_residual_le_of_face_bounds
    {C M : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (left right : Fin M → Fin C) (D : Fin C → Fin C → ℝ)
    (hrow : ∀ K : Fin C, truncationResidual A uExact rhs K = directedDefectSum left right D K)
    (Cface h : ℝ) (k : ℕ) (hface : ∀ K L : Fin C, |D K L| ≤ Cface * h ^ (k + 1))
    (K : Fin C) :
    |truncationResidual A uExact rhs K| ≤ 2 * (M : ℝ) * Cface * h ^ (k + 1) := by
  have h1 := cell_residual_le_face_abs_sum A uExact rhs left right D hrow K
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
  have h6 : |truncationResidual A uExact rhs K|
      ≤ (M : ℝ) * (Cface * h ^ (k + 1)) + M * (Cface * h ^ (k + 1)) :=
    h1.trans (h2.trans ((le_of_eq h3).trans (add_le_add h4 h5)))
  have h7 : (M : ℝ) * (Cface * h ^ (k + 1)) + M * (Cface * h ^ (k + 1))
      = 2 * M * Cface * h ^ (k + 1) := by ring
  exact h6.trans_eq h7

/-- 面界接入：`HOFVM.face_defect_total_le` 的 `C·h²·|σ|` 在 `|σ| = L ≤ h` 下为 `O(h³)`，
    即环节 1' 的 `Cface·h^(k+1)` 口径（k = 2）。 -/
theorem face_defect_cubic_of_L_le
    (Λ : Fin 2 → Fin 2 → ℝ) (N g gAvg : Fin 2 → ℝ) (uJump η η0 M Cj h L : ℝ)
    (hgdef : ‖gAvg - g‖ ≤ M * h ^ 2) (hjump : |uJump| ≤ Cj * h ^ 3)
    (hN : absNormR N ≤ L) (hLpos : 0 < L) (hη : η ≤ η0 / h) (hηnn : 0 ≤ η)
    (hM0 : 0 ≤ M) (hhpos : 0 < h) (hCj : 0 ≤ Cj) (hη0 : 0 ≤ η0) (hL : L ≤ h) :
    |faceFluxDefectR η Λ gAvg g N uJump| ≤ (2 * rowAbsSum Λ * M + Cj * η0 / L) * h ^ 3 := by
  have h1 := face_defect_total_le Λ N g gAvg uJump η η0 M Cj h L
    hgdef hjump hN hLpos hη hηnn hM0 hhpos
  have hL2 : h ^ 2 * L ≤ h ^ 3 := by
    have e : h ^ 2 * h = h ^ 3 := by ring
    have := mul_le_mul_of_nonneg_left hL (sq_nonneg h)
    rw [e] at this
    exact this
  have hconst : 0 ≤ 2 * rowAbsSum Λ * M + Cj * η0 / L := by
    have a1 : 0 ≤ rowAbsSum Λ := rowAbsSum_nonneg Λ
    have a2 : 0 ≤ Cj * η0 / L := div_nonneg (mul_nonneg hCj hη0) (le_of_lt hLpos)
    positivity
  have hstep : (2 * rowAbsSum Λ * M + Cj * η0 / L) * h ^ 2 * L
      ≤ (2 * rowAbsSum Λ * M + Cj * η0 / L) * h ^ 3 := by
    have e : (2 * rowAbsSum Λ * M + Cj * η0 / L) * h ^ 2 * L
        = (2 * rowAbsSum Λ * M + Cj * η0 / L) * (h ^ 2 * L) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hL2 hconst
  exact h1.trans hstep

/-! ## 2. 单元残差 → 全局残差（网格基数 `#cells·h² ≤ c1`） -/

/-- **组装环节 2a（ℓ2；"逐面 h³ 求和到 h²"）**：每单元 `|r_K| ≤ Ccell·h^(k+1)`、
网格基数 `#cells·h² ≤ c1`（2D 拟一致：`#cells ~ h⁻²`）⇒ `‖r‖₂ ≤ √c1·Ccell·h^k`。
k = 2 时即 `‖r‖₂ = O(h²)`。 -/
theorem l2_residual_le_sqrt_card
    {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (Ccell c1 h : ℝ) (k : ℕ)
    (hcell : ∀ K : Fin C, |truncationResidual A uExact rhs K| ≤ Ccell * h ^ (k + 1))
    (hcard : (C : ℝ) * h ^ 2 ≤ c1) (hhpos : 0 < h) (hCcell : 0 ≤ Ccell) :
    l2 (truncationResidual A uExact rhs) ≤ Real.sqrt c1 * Ccell * h ^ k := by
  have hc1 : 0 ≤ c1 := le_trans (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg h)) hcard
  have hnn : 0 ≤ Ccell * h ^ (k + 1) := mul_nonneg hCcell (pow_nonneg (le_of_lt hhpos) _)
  have hterm : ∀ i : Fin C, truncationResidual A uExact rhs i ^ 2 ≤ (Ccell * h ^ (k + 1)) ^ 2 := by
    intro i
    have hi := hcell i
    have habs : truncationResidual A uExact rhs i ^ 2
        = |truncationResidual A uExact rhs i| ^ 2 := (sq_abs _).symm
    rw [habs]
    exact (sq_le_sq₀ (abs_nonneg _) hnn).2 hi
  have hsum : ∑ i : Fin C, truncationResidual A uExact rhs i ^ 2
      ≤ ∑ i : Fin C, (Ccell * h ^ (k + 1)) ^ 2 :=
    Finset.sum_le_sum fun i _ => hterm i
  have hconst : ∑ i : Fin C, (Ccell * h ^ (k + 1)) ^ 2
      = (C : ℝ) * (Ccell * h ^ (k + 1)) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle : ∑ i : Fin C, truncationResidual A uExact rhs i ^ 2
      ≤ (C : ℝ) * (Ccell * h ^ (k + 1)) ^ 2 := hsum.trans_eq hconst
  have hpow : (C : ℝ) * (Ccell * h ^ (k + 1)) ^ 2
      = (C * h ^ 2) * (Ccell ^ 2 * h ^ (2 * k)) := by
    have e1 : (Ccell * h ^ (k + 1)) ^ 2 = Ccell ^ 2 * h ^ (2 * k) * h ^ 2 := by
      have a1 : (Ccell * h ^ (k + 1)) ^ 2 = Ccell ^ 2 * (h ^ (k + 1)) ^ 2 := mul_pow _ _ _
      have a2 : (h ^ (k + 1)) ^ 2 = h ^ ((k + 1) * 2) := (pow_mul h (k + 1) 2).symm
      have a3 : (k + 1) * 2 = 2 * k + 2 := by omega
      have a4 : h ^ (2 * k + 2) = h ^ (2 * k) * h ^ 2 := pow_add h (2 * k) 2
      rw [a1, a2, a3, a4]
      ring
    rw [e1]
    ring
  have htarget : (Real.sqrt c1 * Ccell * h ^ k) ^ 2 = c1 * (Ccell ^ 2 * h ^ (2 * k)) := by
    have e1 : (Real.sqrt c1 * Ccell * h ^ k) ^ 2
        = (Real.sqrt c1) ^ 2 * Ccell ^ 2 * (h ^ k) ^ 2 := by ring
    have e2 : (Real.sqrt c1) ^ 2 = c1 := Real.sq_sqrt hc1
    have e3 : (h ^ k) ^ 2 = h ^ (2 * k) := by
      rw [← pow_mul, mul_comm]
    rw [e1, e2, e3]
    ring
  have m1 : (C * h ^ 2) * (Ccell ^ 2 * h ^ (2 * k)) ≤ c1 * (Ccell ^ 2 * h ^ (2 * k)) :=
    mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hhpos) _))
  have hsq : ∑ i : Fin C, truncationResidual A uExact rhs i ^ 2
      ≤ (Real.sqrt c1 * Ccell * h ^ k) ^ 2 := by
    rw [htarget]
    calc ∑ i : Fin C, truncationResidual A uExact rhs i ^ 2
        ≤ (C : ℝ) * (Ccell * h ^ (k + 1)) ^ 2 := hle
      _ = (C * h ^ 2) * (Ccell ^ 2 * h ^ (2 * k)) := hpow
      _ ≤ c1 * (Ccell ^ 2 * h ^ (2 * k)) := m1
  have hnonneg : 0 ≤ Real.sqrt c1 * Ccell * h ^ k :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCcell) (pow_nonneg (le_of_lt hhpos) k)
  exact (Real.sqrt_le_left hnonneg).2 hsq

/-- **组装环节 2b（ℓ1 版，供 sup 范数对偶用）**：`#cells·h² ≤ c1` ⇒
`‖r‖₁ ≤ c1·Ccell·h^(k-1)`（k ≥ 1）。阶数比 2a 低一阶：ℓ1 求和消耗掉 `h⁻²` 基数。 -/
theorem l1_residual_le_of_card
    {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (Ccell c1 h : ℝ) (k : ℕ)
    (hcell : ∀ K : Fin C, |truncationResidual A uExact rhs K| ≤ Ccell * h ^ (k + 1))
    (hcard : (C : ℝ) * h ^ 2 ≤ c1) (hhpos : 0 < h) (hCcell : 0 ≤ Ccell) (hk : 1 ≤ k) :
    l1 (truncationResidual A uExact rhs) ≤ c1 * Ccell * h ^ (k - 1) := by
  have h1 : ∑ i : Fin C, |truncationResidual A uExact rhs i|
      ≤ ∑ i : Fin C, (Ccell * h ^ (k + 1)) := Finset.sum_le_sum fun i _ => hcell i
  have h2 : ∑ i : Fin C, (Ccell * h ^ (k + 1)) = (C : ℝ) * (Ccell * h ^ (k + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : (C : ℝ) * (Ccell * h ^ (k + 1)) = (C * h ^ 2) * (Ccell * h ^ (k - 1)) := by
    have e1 : h ^ (k + 1) = h ^ (k - 1) * h ^ 2 := by
      have hk' : (k - 1) + 2 = k + 1 := by omega
      rw [← hk', pow_add]
    rw [e1]
    ring
  have h3 : (C * h ^ 2) * (Ccell * h ^ (k - 1)) ≤ c1 * (Ccell * h ^ (k - 1)) :=
    mul_le_mul_of_nonneg_right hcard (mul_nonneg hCcell (pow_nonneg (le_of_lt hhpos) _))
  have h4 : c1 * (Ccell * h ^ (k - 1)) = c1 * Ccell * h ^ (k - 1) := by ring
  show l1 (truncationResidual A uExact rhs) ≤ _
  calc l1 (truncationResidual A uExact rhs)
      = ∑ i : Fin C, |truncationResidual A uExact rhs i| := rfl
    _ ≤ (C : ℝ) * (Ccell * h ^ (k + 1)) := h1.trans_eq h2
    _ = (C * h ^ 2) * (Ccell * h ^ (k - 1)) := hpow
    _ ≤ c1 * (Ccell * h ^ (k - 1)) := h3
    _ = c1 * Ccell * h ^ (k - 1) := h4

/-! ## 3. 全局残差 → DualConsistencyK -/

/-- EuclideanSpace 范数与 `l2` 一致（桥）。 -/
theorem euclid_norm_eq_l2 {C : ℕ} (r : Fin C → ℝ) :
    ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin C))‖ = l2 r := by
  have hnn : 0 ≤ ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin C))‖ := norm_nonneg _
  have h : ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin C))‖
      = Real.sqrt (‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin C))‖ ^ 2) :=
    (Real.sqrt_sq hnn).symm
  rw [h, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- **组装环节 3a（Cauchy–Schwarz，ℓ2 口径）**：`|⟨r,v⟩| ≤ ‖r‖₂·‖v‖₂`。 -/
theorem abs_dotProduct_le_l2 {C : ℕ} (r v : Fin C → ℝ) :
    |dotProduct r v| ≤ l2 r * l2 v := by
  have hCS := norm_inner_le_norm (𝕜 := ℝ)
    (WithLp.toLp 2 r : EuclideanSpace ℝ (Fin C)) (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin C))
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, Real.norm_eq_abs] at hCS
  rw [dotProduct_comm_rev v r] at hCS
  rw [euclid_norm_eq_l2, euclid_norm_eq_l2] at hCS
  exact hCS

/-- **组装环节 3b（ℓ2 → sup 桥）**：`‖v‖₂ ≤ √C·‖v‖∞`（实例范数是 sup）。 -/
theorem l2_le_sqrt_card_sup {C : ℕ} (v : Fin C → ℝ) : l2 v ≤ Real.sqrt C * ‖v‖ := by
  have hle : ∀ i : Fin C, v i ^ 2 ≤ ‖v‖ ^ 2 := by
    intro i
    have hi := norm_le_pi_norm v i
    have habs : |v i| ≤ ‖v‖ := by
      have e : |v i| = ‖v i‖ := (Real.norm_eq_abs (v i)).symm
      rw [e]
      exact hi
    exact sq_le_sq.2 (habs.trans_eq (abs_of_nonneg (norm_nonneg v)).symm)
  have hsum : ∑ i : Fin C, v i ^ 2 ≤ ∑ i : Fin C, ‖v‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => hle i
  have hconst : ∑ i : Fin C, ‖v‖ ^ 2 = (C : ℝ) * ‖v‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsqrt : Real.sqrt (∑ i : Fin C, v i ^ 2) ≤ Real.sqrt ((C : ℝ) * ‖v‖ ^ 2) :=
    Real.sqrt_le_sqrt (hsum.trans_eq hconst)
  have hsplit : Real.sqrt ((C : ℝ) * ‖v‖ ^ 2) = Real.sqrt C * ‖v‖ := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact hsqrt.trans_eq hsplit

/-- **组装环节 3c（sup 口径精确对偶步，无 CS 损失）**：
`Σ_i |r_i| ≤ Ccons·h^k` ⇒ `DualConsistencyK A uExact rhs Ccons h k`。
依据 `|v_i| ≤ ‖v‖∞`（`norm_le_pi_norm`）。 -/
theorem dualConsistencyK_of_l1
    {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (Ccons h : ℝ) (k : ℕ)
    (hl1 : ∑ i : Fin C, |truncationResidual A uExact rhs i| ≤ Ccons * h ^ k) :
    DualConsistencyK A uExact rhs Ccons h k := by
  intro v
  have h1 : |dotProduct (truncationResidual A uExact rhs) v|
      ≤ ∑ i : Fin C, |truncationResidual A uExact rhs i * v i| := by
    show |∑ i : Fin C, truncationResidual A uExact rhs i * v i| ≤ _
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i : Fin C, |truncationResidual A uExact rhs i * v i|
      = ∑ i : Fin C, |truncationResidual A uExact rhs i| * |v i| := by
    apply Finset.sum_congr rfl
    intro i _
    exact abs_mul _ _
  have h3 : ∑ i : Fin C, |truncationResidual A uExact rhs i| * |v i|
      ≤ ∑ i : Fin C, |truncationResidual A uExact rhs i| * ‖v‖ := by
    apply Finset.sum_le_sum
    intro i _
    have hv : |v i| ≤ ‖v‖ := by
      have := norm_le_pi_norm v i
      rwa [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have h4 : ∑ i : Fin C, |truncationResidual A uExact rhs i| * ‖v‖
      = (∑ i : Fin C, |truncationResidual A uExact rhs i|) * ‖v‖ :=
    (Finset.sum_mul _ _ _).symm
  have h5 : |dotProduct (truncationResidual A uExact rhs) v|
      ≤ (∑ i : Fin C, |truncationResidual A uExact rhs i|) * ‖v‖ :=
    calc |dotProduct (truncationResidual A uExact rhs) v|
        ≤ ∑ i : Fin C, |truncationResidual A uExact rhs i * v i| := h1
      _ = ∑ i : Fin C, |truncationResidual A uExact rhs i| * |v i| := h2
      _ ≤ ∑ i : Fin C, |truncationResidual A uExact rhs i| * ‖v‖ := h3
      _ = (∑ i : Fin C, |truncationResidual A uExact rhs i|) * ‖v‖ := h4
  have h6 : (∑ i : Fin C, |truncationResidual A uExact rhs i|) * ‖v‖ ≤ Ccons * h ^ k * ‖v‖ :=
    mul_le_mul_of_nonneg_right hl1 (norm_nonneg v)
  exact h5.trans h6

/-- **组装环节 3d（ℓ2 CS + 基数 → sup 口径 DualConsistencyK，阶数 k−1）**：
`|⟨r,v⟩| ≤ ‖r‖₂‖v‖₂ ≤ (√c1·Ccell·h^k)·(√C·‖v‖∞) ≤ c1·Ccell·h^(k-1)·‖v‖∞`。 -/
theorem dualConsistencyK_of_l2_card
    {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ) (uExact rhs : Fin C → ℝ)
    (c1 Ccell h : ℝ) (k : ℕ)
    (hcell : ∀ K : Fin C, |truncationResidual A uExact rhs K| ≤ Ccell * h ^ (k + 1))
    (hcard : (C : ℝ) * h ^ 2 ≤ c1) (hhpos : 0 < h) (hCcell : 0 ≤ Ccell) (hk : 1 ≤ k) :
    DualConsistencyK A uExact rhs (c1 * Ccell) h (k - 1) := by
  intro v
  have hc1 : 0 ≤ c1 := le_trans (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg h)) hcard
  have hr := l2_residual_le_sqrt_card A uExact rhs Ccell c1 h k hcell hcard hhpos hCcell
  have hv := l2_le_sqrt_card_sup (C := C) v
  have hCS := abs_dotProduct_le_l2 (truncationResidual A uExact rhs) v
  have hsC : Real.sqrt C * h ≤ Real.sqrt c1 := by
    have hst : Real.sqrt ((C : ℝ) * h ^ 2) ≤ Real.sqrt c1 := Real.sqrt_le_sqrt hcard
    have e : Real.sqrt ((C : ℝ) * h ^ 2) = Real.sqrt C * h := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (le_of_lt hhpos)]
    rw [e] at hst
    exact hst
  have hprod : l2 (truncationResidual A uExact rhs) * l2 v
      ≤ (Real.sqrt c1 * Ccell * h ^ k) * (Real.sqrt C * ‖v‖) := by
    have hbb : 0 ≤ Real.sqrt c1 * Ccell * h ^ k :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCcell) (pow_nonneg (le_of_lt hhpos) k)
    exact mul_le_mul hr hv (l2_nonneg _) hbb
  have halg : (Real.sqrt c1 * Ccell * h ^ k) * (Real.sqrt C * ‖v‖)
      = Ccell * h ^ (k - 1) * (Real.sqrt c1 * (h * Real.sqrt C)) * ‖v‖ := by
    have e1 : h ^ k = h ^ (k - 1) * h := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      exact pow_succ h (k - 1)
    rw [e1]
    ring
  have hfinal : Real.sqrt c1 * (h * Real.sqrt C) ≤ c1 := by
    rw [mul_comm h]
    have := mul_le_mul_of_nonneg_left hsC (Real.sqrt_nonneg c1)
    rwa [Real.mul_self_sqrt hc1] at this
  have hbound : Ccell * h ^ (k - 1) * (Real.sqrt c1 * (h * Real.sqrt C)) * ‖v‖
      ≤ Ccell * h ^ (k - 1) * c1 * ‖v‖ := by
    have inner : Ccell * h ^ (k - 1) * (Real.sqrt c1 * (h * Real.sqrt C))
        ≤ Ccell * h ^ (k - 1) * c1 :=
      mul_le_mul_of_nonneg_left hfinal (mul_nonneg hCcell (pow_nonneg (le_of_lt hhpos) _))
    exact mul_le_mul_of_nonneg_right inner (norm_nonneg v)
  have hconv : Ccell * h ^ (k - 1) * c1 * ‖v‖ = c1 * Ccell * h ^ (k - 1) * ‖v‖ := by ring
  calc |dotProduct (truncationResidual A uExact rhs) v|
      ≤ l2 (truncationResidual A uExact rhs) * l2 v := hCS
    _ ≤ (Real.sqrt c1 * Ccell * h ^ k) * (Real.sqrt C * ‖v‖) := hprod
    _ = Ccell * h ^ (k - 1) * (Real.sqrt c1 * (h * Real.sqrt C)) * ‖v‖ := halg
    _ ≤ Ccell * h ^ (k - 1) * c1 * ‖v‖ := hbound
    _ = c1 * Ccell * h ^ (k - 1) * ‖v‖ := hconv

/-! ## 4. 最终条件收敛（= `HOFVM.sipg_matrix_convergence` 的直接重述） -/

/-- **最终条件收敛定理**：`sipg_matrix_convergence` 直接给出，无需新证明。
`hconsd` 由环节 1–3 discharge（sup 口径为 k−1 阶；ℓ2 口径为 k 阶）。 -/
theorem fvm_convergence_conditional {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hsol : A *ᵥ u_h = rhs)
    (c Ccons h : ℝ) (k : ℕ)
    (hcoer : Coercive (fun v w => dotProduct (A *ᵥ v) w) (fun v => ‖v‖) c)
    (hc : 0 < c) (hC : 0 ≤ Ccons) (hh : 0 ≤ h)
    (hconsd : DualConsistencyK A uExact rhs Ccons h k) :
    ‖uExact - u_h‖ ≤ (Ccons / c) * h ^ k :=
  sipg_matrix_convergence A uExact u_h rhs hsol c Ccons h k hcoer hc hC hh hconsd

/-- **端到端**（面界 + 网格基数 + 强制性 ⇒ 误差界，sup 范数口径，阶数 k−1）：
面缺陷 `|D| ≤ Cface·h^(k+1)` 逐面求和 → 单元界 `Ccell` → ℓ2 残差 `√c1·Ccell·h^k`
→ ℓ2 CS + `√C·h ≤ √c1` → `DualConsistencyK (c1·Ccell) h (k−1)` → 收敛界。 -/
theorem fvm_convergence_of_face_bounds {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hsol : A *ᵥ u_h = rhs)
    (c c1 Ccell h : ℝ) (k : ℕ)
    (hcoer : Coercive (fun v w => dotProduct (A *ᵥ v) w) (fun v => ‖v‖) c)
    (hc : 0 < c) (hcard : (C : ℝ) * h ^ 2 ≤ c1) (hhpos : 0 < h) (hCcell : 0 ≤ Ccell)
    (hk : 1 ≤ k)
    (hcell : ∀ K : Fin C, |truncationResidual A uExact rhs K| ≤ Ccell * h ^ (k + 1)) :
    ‖uExact - u_h‖ ≤ (c1 * Ccell / c) * h ^ (k - 1) :=
  fvm_convergence_conditional A uExact u_h rhs hsol c (c1 * Ccell) h (k - 1) hcoer hc
    (mul_nonneg (le_trans (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg h)) hcard) hCcell)
    (le_of_lt hhpos)
    (dualConsistencyK_of_l2_card A uExact rhs c1 Ccell h k hcell hcard hhpos hCcell hk)

end AssembleProbe

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms AssembleProbe.truncationResidual_eq_row
#print axioms AssembleProbe.cell_residual_le_face_abs_sum
#print axioms AssembleProbe.cell_residual_le_of_face_bounds
#print axioms AssembleProbe.face_defect_cubic_of_L_le
#print axioms AssembleProbe.l2_residual_le_sqrt_card
#print axioms AssembleProbe.l1_residual_le_of_card
#print axioms AssembleProbe.abs_dotProduct_le_l2
#print axioms AssembleProbe.l2_le_sqrt_card_sup
#print axioms AssembleProbe.dualConsistencyK_of_l1
#print axioms AssembleProbe.dualConsistencyK_of_l2_card
#print axioms AssembleProbe.fvm_convergence_conditional
#print axioms AssembleProbe.fvm_convergence_of_face_bounds
