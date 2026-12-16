/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Scheme.CellMatrix
import CMath.Scheme.Kernel

/-!
# 单元级对称正定（论文 Thm 3.3 的单元版本）

在 `CMath.Scheme.CellMatrix` 的 δ 自变量单元矩阵 `AK` 之上，形式化「单元能量二次型
正定」：δᵀ A_K δ = B(δ,δ) ≥ 0，且取 0 当且仅当 δ = 0。

无根号约定：`|σ|² = lensq`，不定义边长；全部在 ℚ 上。`Λ` 是 `Matrix (Fin 2) (Fin 2) ℚ`，
正定谓词在 ℚ 上自定义（不用实数域的 `Matrix.PosDef`）。

## 主结果

* `Gδ_zero_implies_delta_zero`：`Gδ ≡ 0 ⟹ δ ≡ 0`（Kernel.lean 中 `G_zero_implies_constant`
  的 δ 版，证明结构平行）。
* `quad_form_AK`：`δᵀ A_K δ = B(δ,δ)`。
* `AK_psd`：`S ≥ 0` 且 `Λ` PSD 时 `A_K` 半正定。
* `AK_pd`：`S > 0` 且 `Λ` PD 时 `A_K` 正定（主定理）。
-/

namespace CMath.Positive

open Matrix
open scoped BigOperators

/-- 半正定（ℚ 上）：`∀ z, 0 ≤ zᵀ Λ z`。 -/
def PSD (Λ : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  ∀ z : CMath.Pt, 0 ≤ CMath.dot z (CMath.CellMatrix.matvec Λ z)

/-- 正定（ℚ 上）：半正定，且 `zᵀ Λ z = 0 ⟹ z = 0`。 -/
def PD (Λ : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  PSD Λ ∧ ∀ z : CMath.Pt, CMath.dot z (CMath.CellMatrix.matvec Λ z) = 0 → z = 0

/-! ## 核定理（Lemma 3.2 的 δ 版） -/

/-- **`Gδ ≡ 0 ⟹ δ ≡ 0`**：若逐边重构梯度恒为零，则边差分恒为零。 -/
theorem Gδ_zero_implies_delta_zero {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ)
    (harea : CMath.area v ≠ 0) (hlensq : ∀ σ, CMath.Scheme.lensq v σ ≠ 0)
    (hG : ∀ σ, CMath.CellMatrix.Gδ v δ σ = 0) : δ = 0 := by
  have hgK : CMath.CellMatrix.gKδ v δ = 0 := by
    have hsum : (∑ σ : Fin n, CMath.ringArea v σ • CMath.CellMatrix.Gδ v δ σ) = 0 := by
      rw [Finset.sum_congr rfl (fun σ _ => by rw [hG σ])]
      simp
    have h := CMath.CellMatrix.weighted_mean_scaled_δ v δ harea
    rw [hsum] at h
    ext i
    have hi := congrArg (fun x : CMath.Pt => x i) h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left harea
  have hw : ∀ σ, CMath.CellMatrix.wδ v δ σ = δ σ := by
    intro σ
    unfold CMath.CellMatrix.wδ
    rw [hgK]
    simp [CMath.dot]
  have hGσ : ∀ σ, CMath.CellMatrix.zetaδ v δ =
      (δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ := by
    intro σ
    have h := hG σ
    unfold CMath.CellMatrix.Gδ at h
    rw [hgK, hw σ] at h
    ext i
    have hi := congrArg (fun x : CMath.Pt => x i) h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    set A := (δ σ / CMath.Scheme.lensq v σ) * (CMath.edgeVector v σ) i
    linarith
  by_cases hζ : CMath.CellMatrix.zetaδ v δ = 0
  · -- zeta = 0
    have hedge : ∀ σ, CMath.edgeVector v σ ≠ 0 := by
      intro σ h
      have hl0 : CMath.Scheme.lensq v σ = 0 := by
        rw [CMath.Scheme.lensq, h]
        simp [CMath.dot]
      exact hlensq σ hl0
    have hdelta : ∀ σ, δ σ = 0 := by
      intro σ
      have heq : (δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ = 0 := by
        rw [← (hGσ σ)]
        exact hζ
      have he0 : ∃ i : Fin 2, (CMath.edgeVector v σ) i ≠ 0 := by
        by_contra h
        apply hedge σ
        ext i
        simpa using (not_exists.mp h i)
      rcases he0 with ⟨i0, hi0⟩
      have hq_i := congrArg (fun x : CMath.Pt => x i0) heq
      have hq : δ σ / CMath.Scheme.lensq v σ = 0 := by
        exact (mul_eq_zero.mp (by simpa [Pi.smul_apply, smul_eq_mul] using hq_i)).resolve_right hi0
      have h := congrArg (fun t : ℚ => t * CMath.Scheme.lensq v σ) hq
      rw [div_mul_cancel₀ (δ σ) (hlensq σ)] at h
      simpa using h
    funext σ
    exact hdelta σ
  · -- zeta ≠ 0
    have hδne : ∀ σ, δ σ ≠ 0 := by
      intro σ hd
      have hz0 : CMath.CellMatrix.zetaδ v δ = 0 := by
        rw [hGσ σ, hd]
        simp
      exact hζ hz0
    have hpar : ∀ σ, CMath.Kernel.parallel (CMath.edgeVector v σ) (CMath.CellMatrix.zetaδ v δ) := by
      intro σ
      refine ⟨CMath.Scheme.lensq v σ / δ σ, ?_⟩
      rw [hGσ σ]
      rw [smul_smul]
      have h1 : (CMath.Scheme.lensq v σ / δ σ) *
          (δ σ / CMath.Scheme.lensq v σ) = 1 := by
        field_simp [hlensq σ, hδne σ]
      rw [h1, one_smul]
    have harea0 : CMath.area v = 0 :=
      CMath.Kernel.all_parallel_area_zero v (CMath.CellMatrix.zetaδ v δ) hζ hpar
    exact False.elim (harea harea0)

/-! ## 二次型展开：δᵀ A_K δ = B(δ,δ) -/

/-- `quad_form_AK`：`δᵀ A_K δ = B(δ,δ)`。 -/
theorem quad_form_AK {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (δ : Fin n → ℚ) :
    (∑ σ : Fin n, ∑ τ : Fin n, δ σ * CMath.CellMatrix.AK v Λ σ τ * δ τ)
      = CMath.CellMatrix.B v Λ δ δ := by
  unfold CMath.CellMatrix.B
  have hlin : ∀ σ' : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ')
        (CMath.CellMatrix.matvec Λ (CMath.CellMatrix.Gδ v δ σ'))
      = ∑ σ : Fin n, δ σ * CMath.dot (CMath.CellMatrix.Gδ v (CMath.CellMatrix.basis σ) σ')
          (CMath.CellMatrix.matvec Λ (CMath.CellMatrix.Gδ v δ σ')) := by
    intro σ'
    rw [CMath.CellMatrix.Gδ_basis_sum v δ σ']
    rw [CMath.CellMatrix.dot_sum_left]
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [CMath.CellMatrix.dot_smul_left]
  calc
    (∑ σ : Fin n, ∑ τ : Fin n, δ σ * CMath.CellMatrix.AK v Λ σ τ * δ τ)
        = ∑ σ : Fin n, δ σ * (∑ τ : Fin n, CMath.CellMatrix.AK v Λ σ τ * δ τ) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro τ _
            ring
    _ = ∑ σ : Fin n, δ σ * (∑ σ' : Fin n,
            CMath.ringArea v σ' * CMath.dot (CMath.CellMatrix.Gδ v (CMath.CellMatrix.basis σ) σ')
              (CMath.CellMatrix.matvec Λ (CMath.CellMatrix.Gδ v δ σ'))) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [CMath.CellMatrix.flux_contract v Λ σ δ]
    _ = ∑ σ : Fin n, ∑ σ' : Fin n,
            δ σ * (CMath.ringArea v σ' * CMath.dot (CMath.CellMatrix.Gδ v (CMath.CellMatrix.basis σ) σ')
              (CMath.CellMatrix.matvec Λ (CMath.CellMatrix.Gδ v δ σ'))) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [Finset.mul_sum]
    _ = ∑ σ' : Fin n, CMath.ringArea v σ' * CMath.dot (CMath.CellMatrix.Gδ v δ σ')
            (CMath.CellMatrix.matvec Λ (CMath.CellMatrix.Gδ v δ σ')) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro σ' _
            rw [hlin σ']
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro σ _
            ring

/-! ## 半正定与正定 -/

/-- `AK_psd`：`S ≥ 0` 且 `Λ` PSD 时 `A_K` 半正定。 -/
theorem AK_psd {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (hS : ∀ σ, 0 ≤ CMath.ringArea v σ) (hΛ : PSD Λ) (δ : Fin n → ℚ) :
    0 ≤ (∑ σ : Fin n, ∑ τ : Fin n, δ σ * CMath.CellMatrix.AK v Λ σ τ * δ τ) := by
  rw [quad_form_AK v Λ δ]
  unfold CMath.CellMatrix.B
  refine Finset.sum_nonneg ?_
  intro σ _
  exact mul_nonneg (hS σ) (hΛ (CMath.CellMatrix.Gδ v δ σ))

/-- **`AK_pd`（主定理，Thm 3.3 单元版）**：`S > 0` 且 `Λ` PD 时 `A_K` 正定。 -/
theorem AK_pd {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (harea : CMath.area v ≠ 0) (hlensq : ∀ σ, CMath.Scheme.lensq v σ ≠ 0)
    (hSpos : ∀ σ, 0 < CMath.ringArea v σ) (hΛ : PD Λ) (δ : Fin n → ℚ)
    (h : (∑ σ : Fin n, ∑ τ : Fin n, δ σ * CMath.CellMatrix.AK v Λ σ τ * δ τ) = 0) : δ = 0 := by
  have hB : CMath.CellMatrix.B v Λ δ δ = 0 := by
    rw [← quad_form_AK v Λ δ]
    exact h
  have hsum : (∑ σ : Fin n,
      CMath.ringArea v σ * CMath.dot (CMath.CellMatrix.Gδ v δ σ)
        (CMath.CellMatrix.matvec Λ (CMath.CellMatrix.Gδ v δ σ))) = 0 := by
    unfold CMath.CellMatrix.B at hB
    exact hB
  have hterm : ∀ σ, CMath.ringArea v σ * CMath.dot (CMath.CellMatrix.Gδ v δ σ)
        (CMath.CellMatrix.matvec Λ (CMath.CellMatrix.Gδ v δ σ)) = 0 := by
    have hnn : ∀ σ, 0 ≤ CMath.ringArea v σ * CMath.dot (CMath.CellMatrix.Gδ v δ σ)
        (CMath.CellMatrix.matvec Λ (CMath.CellMatrix.Gδ v δ σ)) := by
      intro σ
      exact mul_nonneg (le_of_lt (hSpos σ)) (hΛ.1 (CMath.CellMatrix.Gδ v δ σ))
    have hiff := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun σ => CMath.ringArea v σ * CMath.dot (CMath.CellMatrix.Gδ v δ σ)
        (CMath.CellMatrix.matvec Λ (CMath.CellMatrix.Gδ v δ σ))) (fun σ _ => hnn σ)
    have hall := hiff.mp hsum
    intro σ
    exact hall σ (Finset.mem_univ σ)
  have hquad : ∀ σ, CMath.dot (CMath.CellMatrix.Gδ v δ σ)
      (CMath.CellMatrix.matvec Λ (CMath.CellMatrix.Gδ v δ σ)) = 0 := by
    intro σ
    exact (mul_eq_zero.mp (hterm σ)).resolve_left (ne_of_gt (hSpos σ))
  have hG : ∀ σ, CMath.CellMatrix.Gδ v δ σ = 0 := by
    intro σ
    exact hΛ.2 (CMath.CellMatrix.Gδ v δ σ) (hquad σ)
  exact Gδ_zero_implies_delta_zero v δ harea hlensq hG

end CMath.Positive

-- 红灯断言：主定理无 sorry，axioms 干净。
#print axioms CMath.Positive.AK_pd

-- 自检：单位正方形、Λ = I、非零 δ = basis 0（δ_0 = 1，其余 0），δᵀA_Kδ 应 > 0。
#eval (∑ σ : Fin 4, ∑ τ : Fin 4,
    (![(1 : ℚ), 0, 0, 0] σ) * CMath.CellMatrix.AK (n := 4)
      ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] (1 : Matrix (Fin 2) (Fin 2) ℚ) σ τ
      * (![(1 : ℚ), 0, 0, 0] τ))
