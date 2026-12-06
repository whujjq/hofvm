/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Scheme.Gradients

/-!
# 有限体积格式的能量核恰为常数（论文 Lemma 3.2）

本文件证明有限体积格式的核心命题：若逐边重构梯度 `G_{K,σ}` 恒为零，则顶点值 `u`
在单元上必为常数。这是论文 Lemma 3.2 的无根号版本。

无根号约定：全程只用边向量 `e_σ = edgeVector v σ` 与边长平方 `|σ|² = lensq v σ`，
不出现 `sqrt`。

## 主结果

* `all_parallel_area_zero`：所有边向量平行于同一非零向量 ⟹ 面积为 0（几何前提）。
* `G_zero_implies_constant`：`G ≡ 0` ⟹ `u` 为常数（Lemma 3.2）。
-/

namespace CMath.Kernel

open scoped BigOperators

/-- 叉积对第一个分量的标量线性。 -/
lemma cross₂_smul_left (c : ℚ) (a b : Pt) : CMath.cross₂ (c • a) b = c * CMath.cross₂ a b := by
  simp only [CMath.cross₂, Pi.smul_apply, smul_eq_mul]
  ring

/-- 叉积对第二个分量的标量线性。 -/
lemma cross₂_smul_right (c : ℚ) (a b : Pt) : CMath.cross₂ a (c • b) = c * CMath.cross₂ a b := by
  simp only [CMath.cross₂, Pi.smul_apply, smul_eq_mul]
  ring

/-- 叉积对第一个分量的加法线性。 -/
lemma cross₂_add_left (a b c : Pt) : CMath.cross₂ (a + b) c = CMath.cross₂ a c + CMath.cross₂ b c := by
  simp only [CMath.cross₂, Pi.add_apply]
  ring

/-- 叉积对第一个分量的减法线性。 -/
lemma cross₂_sub_left (a b c : Pt) : CMath.cross₂ (a - b) c = CMath.cross₂ a c - CMath.cross₂ b c := by
  simp only [CMath.cross₂, Pi.sub_apply]
  ring

/-- 两向量平行：`a` 是 `b` 的标量倍。 -/
def parallel (a b : Pt) : Prop := ∃ c : ℚ, a = c • b

/-- 平行向量叉积为零。 -/
lemma cross₂_parallel {a b : Pt} (h : parallel a b) : CMath.cross₂ a b = 0 := by
  rcases h with ⟨c, hc⟩
  rw [hc, cross₂_smul_left, CMath.cross₂_self]
  ring

/-- `finRotate` 迭代下不变：`f σ = f ((finRotate n)^[m] σ)`。 -/
lemma iterate_finRotate_invariant {n : ℕ} (f : Fin n → ℚ) (h : ∀ σ, f σ = f (finRotate n σ))
    (σ : Fin n) (m : ℕ) : f σ = f ((finRotate n)^[m] σ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ', Function.comp_apply]
      rw [← h ((finRotate n)^[m] σ)]
      exact ih

/-- `(∀ σ, f σ = f (finRotate n σ)) → ∀ σ τ, f σ = f τ`（`finRotate` 是 n-循环）。 -/
lemma finRotate_constant {n : ℕ} (f : Fin n → ℚ) (h : ∀ σ, f σ = f (finRotate n σ)) :
    ∀ σ τ : Fin n, f σ = f τ := by
  cases n with
  | zero => intro σ; exact σ.elim0
  | succ m =>
      intro σ τ
      have hσ : f σ = f (0 : Fin (m + 1)) := by
        have hg : (finRotate (m + 1))^[σ.val] (0 : Fin (m + 1)) = σ := by
          rw [← finCycle_eq_finRotate_iterate]
          simp [finCycle]
        rw [← hg]
        exact (iterate_finRotate_invariant f h (0 : Fin (m + 1)) σ.val).symm
      have hτ : f τ = f (0 : Fin (m + 1)) := by
        have hg : (finRotate (m + 1))^[τ.val] (0 : Fin (m + 1)) = τ := by
          rw [← finCycle_eq_finRotate_iterate]
          simp [finCycle]
        rw [← hg]
        exact (iterate_finRotate_invariant f h (0 : Fin (m + 1)) τ.val).symm
      exact hσ.trans hτ.symm

/-- `cross₂ (v σ) (v (finRotate n σ)) = c σ * cross₂ (v σ) ς`（当 `e_σ = c σ • ς`）。 -/
lemma cross₂_v_next {n : ℕ} (v : Fin n → Pt) (ς : Pt) (c : Fin n → ℚ)
    (hc : ∀ σ, CMath.edgeVector v σ = c σ • ς) (σ : Fin n) :
    CMath.cross₂ (v σ) (v (finRotate n σ)) = c σ * CMath.cross₂ (v σ) ς := by
  have hv : v (finRotate n σ) = v σ + CMath.edgeVector v σ := by
    ext i
    change v (finRotate n σ) i = v σ i + (v (finRotate n σ) i - v σ i)
    ring
  calc
    CMath.cross₂ (v σ) (v (finRotate n σ))
        = CMath.cross₂ (v σ) (v σ + CMath.edgeVector v σ) := by rw [hv]
    _ = CMath.cross₂ (v σ) (CMath.edgeVector v σ) := by
        rw [CMath.cross₂_add_right, CMath.cross₂_self]
        ring
    _ = c σ * CMath.cross₂ (v σ) ς := by rw [hc σ, cross₂_smul_right]

/-- 几何引理（Lemma 3.2 的前提）：所有边向量平行于同一非零向量 ⟹ 面积为 0。 -/
theorem all_parallel_area_zero {n : ℕ} (v : Fin n → Pt) (ς : Pt) (hς : ς ≠ 0)
    (hpar : ∀ σ : Fin n, parallel (CMath.edgeVector v σ) ς) :
    CMath.area v = 0 := by
  cases n with
  | zero => simp [CMath.area]
  | succ m =>
      let c : Fin (m + 1) → ℚ := fun σ => Classical.choose (hpar σ)
      have hc : ∀ σ : Fin (m + 1), CMath.edgeVector v σ = c σ • ς := fun σ => Classical.choose_spec (hpar σ)
      have hζ0 : ∃ i : Fin 2, ς i ≠ 0 := by
        by_contra h
        apply hς
        ext i
        simpa using (not_exists.mp h i)
      rcases hζ0 with ⟨i0, hi0⟩
      have hsumc_smul : (∑ σ : Fin (m + 1), c σ) • ς = 0 := by
        calc
          (∑ σ : Fin (m + 1), c σ) • ς
              = ∑ σ : Fin (m + 1), c σ • ς := by rw [Finset.sum_smul]
          _ = ∑ σ : Fin (m + 1), CMath.edgeVector v σ := by
              rw [Finset.sum_congr rfl (fun σ _ => (hc σ).symm)]
          _ = 0 := CMath.sum_edgeVector_zero v
      have hsumc : (∑ σ : Fin (m + 1), c σ) = 0 := by
        have hmul : (∑ σ : Fin (m + 1), c σ) * ς i0 = 0 := by
          have h0 := congrArg (fun x : Pt => x i0) hsumc_smul
          simpa [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h0
        exact (mul_eq_zero.mp hmul).resolve_right hi0
      have hinv : ∀ σ : Fin (m + 1),
          CMath.cross₂ (v σ) ς = CMath.cross₂ (v (finRotate (m + 1) σ)) ς := by
        intro σ
        have hz : CMath.cross₂ (CMath.edgeVector v σ) ς = 0 := by
          rw [hc σ, cross₂_smul_left, CMath.cross₂_self]
          ring
        calc
          CMath.cross₂ (v σ) ς
              = CMath.cross₂ (v (finRotate (m + 1) σ) - CMath.edgeVector v σ) ς := by
                  apply congrArg (fun x : Pt => CMath.cross₂ x ς)
                  ext i
                  change v σ i = v (finRotate (m + 1) σ) i - (v (finRotate (m + 1) σ) i - v σ i)
                  ring
          _ = CMath.cross₂ (v (finRotate (m + 1) σ)) ς - CMath.cross₂ (CMath.edgeVector v σ) ς := by
                  rw [cross₂_sub_left]
          _ = CMath.cross₂ (v (finRotate (m + 1) σ)) ς := by rw [hz]; ring
      have hconst : ∀ σ τ : Fin (m + 1), CMath.cross₂ (v σ) ς = CMath.cross₂ (v τ) ς :=
        finRotate_constant (fun σ => CMath.cross₂ (v σ) ς) hinv
      have hsum : (∑ σ : Fin (m + 1), CMath.cross₂ (v σ) (v (finRotate (m + 1) σ))) = 0 := by
        calc
          (∑ σ : Fin (m + 1), CMath.cross₂ (v σ) (v (finRotate (m + 1) σ)))
              = ∑ σ : Fin (m + 1), c σ * CMath.cross₂ (v σ) ς := by
                  rw [Finset.sum_congr rfl (fun σ _ => cross₂_v_next v ς c hc σ)]
          _ = ∑ σ : Fin (m + 1), c σ * CMath.cross₂ (v (0 : Fin (m + 1))) ς := by
                  rw [Finset.sum_congr rfl (fun σ _ => congrArg (fun t : ℚ => c σ * t) (hconst σ 0))]
          _ = (∑ σ : Fin (m + 1), c σ) * CMath.cross₂ (v (0 : Fin (m + 1))) ς := by
                  rw [← Finset.sum_mul]
          _ = 0 := by rw [hsumc]; simp
      unfold CMath.area
      rw [hsum]
      norm_num

/-- **Lemma 3.2**：`G ≡ 0` ⟹ `u` 为常数。 -/
theorem G_zero_implies_constant {n : ℕ} (v : Fin n → Pt) (u : Fin n → ℚ)
    (harea : CMath.area v ≠ 0) (hlensq : ∀ σ, CMath.Scheme.lensq v σ ≠ 0)
    (hG : ∀ σ, CMath.Scheme.G v u σ = 0) :
    ∀ σ τ : Fin n, u σ = u τ := by
  have hgK : CMath.Scheme.gK v u = 0 := by
    have hsum : (∑ σ : Fin n, CMath.ringArea v σ • CMath.Scheme.G v u σ) = 0 := by
      rw [Finset.sum_congr rfl (fun σ _ => by rw [hG σ])]
      simp
    have h := CMath.Scheme.weighted_mean v u harea
    rw [hsum] at h
    simpa using h.symm
  have hw : ∀ σ, CMath.Scheme.w v u σ = CMath.Scheme.delta u σ := by
    intro σ
    unfold CMath.Scheme.w
    rw [hgK]
    simp [CMath.dot]
  have hGσ : ∀ σ, CMath.Scheme.zeta v u =
      (CMath.Scheme.delta u σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ := by
    intro σ
    have h := hG σ
    unfold CMath.Scheme.G at h
    rw [hgK, hw σ] at h
    ext i
    have hi := congrArg (fun x : Pt => x i) h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    set A := (CMath.Scheme.delta u σ / CMath.Scheme.lensq v σ) * (CMath.edgeVector v σ) i
    linarith
  by_cases hζ : CMath.Scheme.zeta v u = 0
  · -- zeta = 0
    have hedge : ∀ σ, CMath.edgeVector v σ ≠ 0 := by
      intro σ h
      have hl0 : CMath.Scheme.lensq v σ = 0 := by
        rw [CMath.Scheme.lensq, h]
        simp [CMath.dot]
      exact hlensq σ hl0
    have hdelta : ∀ σ, CMath.Scheme.delta u σ = 0 := by
      intro σ
      have heq : (CMath.Scheme.delta u σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ = 0 := by
        rw [← (hGσ σ)]
        exact hζ
      have he0 : ∃ i : Fin 2, (CMath.edgeVector v σ) i ≠ 0 := by
        by_contra h
        apply hedge σ
        ext i
        simpa using (not_exists.mp h i)
      rcases he0 with ⟨i0, hi0⟩
      have hq_i := congrArg (fun x : Pt => x i0) heq
      have hq : CMath.Scheme.delta u σ / CMath.Scheme.lensq v σ = 0 := by
        exact (mul_eq_zero.mp (by simpa [Pi.smul_apply, smul_eq_mul] using hq_i)).resolve_right hi0
      have h := congrArg (fun t : ℚ => t * CMath.Scheme.lensq v σ) hq
      rw [div_mul_cancel₀ (CMath.Scheme.delta u σ) (hlensq σ)] at h
      simpa using h
    have hinv : ∀ σ, u σ = u (finRotate n σ) := by
      intro σ
      have h := hdelta σ
      unfold CMath.Scheme.delta at h
      exact sub_eq_zero.mp h
    exact finRotate_constant u hinv
  · -- zeta ≠ 0
    intro σ τ
    have hδne : ∀ σ, CMath.Scheme.delta u σ ≠ 0 := by
      intro σ hd
      have hz0 : CMath.Scheme.zeta v u = 0 := by
        rw [hGσ σ, hd]
        simp
      exact hζ hz0
    have hpar : ∀ σ, parallel (CMath.edgeVector v σ) (CMath.Scheme.zeta v u) := by
      intro σ
      refine ⟨CMath.Scheme.lensq v σ / CMath.Scheme.delta u σ, ?_⟩
      rw [hGσ σ]
      rw [smul_smul]
      have h1 : (CMath.Scheme.lensq v σ / CMath.Scheme.delta u σ) *
          (CMath.Scheme.delta u σ / CMath.Scheme.lensq v σ) = 1 := by
        field_simp [hlensq σ, hδne σ]
      rw [h1, one_smul]
    have harea0 : CMath.area v = 0 :=
      all_parallel_area_zero v (CMath.Scheme.zeta v u) hζ hpar
    exact False.elim (harea harea0)

end CMath.Kernel

-- 自检：单位正方形，非仿射顶点值 `u = ![1, 0, 0, 0]`（顶点 0 取 1，其余 0），
-- `G` 应非零（G ≡ 0 只在常数上，本定理的逆否）。
#eval (CMath.Scheme.G (n := 4) ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] ![(1 : ℚ), 0, 0, 0]) 0 0
#eval (CMath.Scheme.G (n := 4) ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] ![(1 : ℚ), 0, 0, 0]) 0 1

#print axioms CMath.Kernel.G_zero_implies_constant
