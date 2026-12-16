/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Mesh.Coercivity
import CMath.Scheme.CellMatrix

/-!
# Lemma 3.4 稳定性引理的代数部分（无根号、ℚ 版）

论文 Lemma 3.4：`|δ_K| ≤ C₀ h max_σ |G_{K,σ}|`，`C₀ = √(N* (1 + 8N*/(3ρ³)))`。
ℚ 上避开 sqrt，证平方形式

  `∑_σ (δ u σ)² ≤ C₀_sq · h² · max_G_sq`，`C₀_sq = N* · (1 + 8N*/(3ρ³))²`。

代数链（论文 Eq 25–26 的无根号版）：

* **Step A** `delta_eq_dot_edelta`：`δ_σ = dot e_σ (ς − G_σ)`（展开 `Gδ` 定义 + 点积）。
* **Step B** `delta_sq_le`：`∑ δ_σ² ≤ 2h² (N*|ς|² + ∑|G_σ|²)`
  （Cauchy–Schwarz on ℚ² + `|ς−G|² ≤ 2|ς|²+2|G|²` + `lensq ≤ h²` + `n ≤ N*`）。
* **Step C** `zeta_equation`：`(I−M) ς = M g − (1/|K|) ∑ (S/|σ|²)(e·G) e`。
* **Step D** `gK_le_maxG`：`|g|² ≤ max_G_sq`（`∑ S G = |K| g` + 加权 Cauchy–Schwarz）。
* **Step E** `rhs_bound`：`|rhs|² ≤ 4 max_G_sq`。
* **Step H** `zeta_bound`：从 Rayleigh 下界 `hlam`（`λ_min(M) ≥ 3ρ³/(4N*)`，由另一代理的
  EigenBound 提供，此处只作假设传入）得 `|ς|² ≤ (8N*/(3ρ³))² max_G_sq`。
* **主定理** `g_controls_delta`：组装 A–E+H 得最终不等式。

无根号约定：`|σ|² = lensq`，全部 ℚ。`Scheme.lensq` 与 `Mesh.lensq` 定义相同
（都是 `dot e e`），用 `lensq_bridge` 互换。
-/

namespace CMath.Stability

open scoped BigOperators

/-! ## 0. 桥与点积辅助 -/

/-- 两个 `lensq` 定义（`Scheme`/`Mesh`）逐字相同：`|σ|² = dot e e`。 -/
lemma lensq_bridge {n : ℕ} (v : Fin n → CMath.Pt) (σ : Fin n) :
    CMath.Scheme.lensq v σ = CMath.Mesh.lensq v σ := rfl

/-- `dot a a ≥ 0`。 -/
lemma dot_self_nonneg (a : CMath.Pt) : 0 ≤ CMath.dot a a := by
  simp only [CMath.dot]
  nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]

/-- 非零向量自点积为正。 -/
lemma dot_self_pos_of_ne_zero {a : CMath.Pt} (ha : a ≠ 0) : 0 < CMath.dot a a := by
  simp only [CMath.dot]
  have h : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply ha
    ext i
    fin_cases i <;> simp [hcon]
  rcases h with h0 | h1
  · nlinarith [mul_self_pos.mpr h0, sq_nonneg (a 1)]
  · nlinarith [mul_self_pos.mpr h1, sq_nonneg (a 0)]

/-- `dot a (b - c) = dot a b - dot a c`。 -/
lemma dot_sub (a b c : CMath.Pt) :
    CMath.dot a (b - c) = CMath.dot a b - CMath.dot a c := by
  simp only [CMath.dot, Pi.sub_apply]
  ring

/-- `dot (c • a) (c • a) = c * c * dot a a`。 -/
lemma dot_smul_self (c : ℚ) (a : CMath.Pt) :
    CMath.dot (c • a) (c • a) = c * c * CMath.dot a a := by
  simp only [CMath.dot, Pi.smul_apply, smul_eq_mul]
  ring

/-- ℚ² 上的 Cauchy–Schwarz：`(a·b)² ≤ |a|² |b|²`（Lagrange 恒等式）。 -/
lemma cauchy_sq (a b : CMath.Pt) :
    CMath.dot a b * CMath.dot a b ≤ CMath.dot a a * CMath.dot b b := by
  simp only [CMath.dot]
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0)]

/-- `|a - b|² ≤ 2|a|² + 2|b|²`。 -/
lemma dot_sub_two (a b : CMath.Pt) :
    CMath.dot (a - b) (a - b) ≤ 2 * CMath.dot a a + 2 * CMath.dot b b := by
  have h : 0 ≤ CMath.dot (a + b) (a + b) := dot_self_nonneg _
  have hexp : CMath.dot (a + b) (a + b)
      = CMath.dot a a + 2 * CMath.dot a b + CMath.dot b b := by
    simp only [CMath.dot, Pi.add_apply]
    ring
  have hexp2 : CMath.dot (a - b) (a - b)
      = CMath.dot a a - 2 * CMath.dot a b + CMath.dot b b := by
    simp only [CMath.dot, Pi.sub_apply]
    ring
  rw [hexp2]
  nlinarith [h]

/-- Young 平方版：`|ς − G|² ≤ (1+θ)|ς|² + (1+θ⁻¹)|G|²`（θ > 0）。 -/
lemma sub_dot_le (ς G : CMath.Pt) (θ : ℚ) (hθ : 0 < θ) :
    CMath.dot (ς - G) (ς - G)
      ≤ (1 + θ) * CMath.dot ς ς + (1 + θ⁻¹) * CMath.dot G G := by
  have h : 0 ≤ CMath.dot (θ • ς + G) (θ • ς + G) := dot_self_nonneg _
  have hexp : CMath.dot (θ • ς + G) (θ • ς + G)
      = θ^2 * CMath.dot ς ς + 2 * θ * CMath.dot ς G + CMath.dot G G := by
    simp only [CMath.dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hexp2 : CMath.dot (ς - G) (ς - G)
      = CMath.dot ς ς - 2 * CMath.dot ς G + CMath.dot G G := by
    simp only [CMath.dot, Pi.sub_apply]
    ring
  rw [hexp2]
  set D := (1 + θ) * CMath.dot ς ς + (1 + θ⁻¹) * CMath.dot G G
      - (CMath.dot ς ς - 2 * CMath.dot ς G + CMath.dot G G) with hD
  have hkey : θ * D = CMath.dot (θ • ς + G) (θ • ς + G) := by
    rw [hD, hexp]
    field_simp [hθ.ne']
    ring
  by_cases hD0 : 0 ≤ D
  · have hgoal : CMath.dot ς ς - 2 * CMath.dot ς G + CMath.dot G G
        ≤ (1 + θ) * CMath.dot ς ς + (1 + θ⁻¹) * CMath.dot G G := by
      linarith
    exact hgoal
  · push_neg at hD0
    have hneg : θ * D < 0 := mul_neg_of_pos_of_neg hθ hD0
    rw [hkey] at hneg
    linarith

/-! ## 1. 加权 Cauchy–Schwarz（ℚ，权非负） -/

/-- 加权 Cauchy–Schwarz：`(∑ w x)² ≤ (∑ w)(∑ w x²)`（`w ≥ 0`，`∑ w > 0`）。 -/
lemma weighted_cauchy {ι : Type*} [Fintype ι] (w x : ι → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hwpos : 0 < ∑ i : ι, w i) :
    (∑ i : ι, w i * x i)^2 ≤ (∑ i : ι, w i) * (∑ i : ι, w i * x i * x i) := by
  set s := ∑ i : ι, w i with hs
  set t := ∑ i : ι, w i * x i with ht
  set q := ∑ i : ι, w i * x i * x i with hq
  have hpos : 0 < s := by rw [hs]; exact hwpos
  have h1 : 0 ≤ ∑ i : ι, w i * (x i * s - t)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have h2 : (∑ i : ι, w i * (x i * s - t)^2) = s^2 * q - s * t^2 := by
    have hterm : ∀ i : ι, w i * (x i * s - t)^2
        = s * s * (w i * x i * x i) - 2 * (s * t) * (w i * x i) + t * t * w i := by
      intro i
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← hs, ← ht, ← hq]
    ring
  have h3 : 0 ≤ s^2 * q - s * t^2 := by linarith [h1, h2]
  have h4 : 0 ≤ s * (s * q - t^2) := by nlinarith [h3]
  have h5 : 0 ≤ s * q - t^2 := by
    by_cases hu : 0 ≤ s * q - t^2
    · exact hu
    · push_neg at hu
      have hneg : s * (s * q - t^2) < 0 := mul_neg_of_pos_of_neg hpos hu
      linarith
  linarith

/-- 向量加权 Cauchy–Schwarz：`|∑ w σ • x σ|² ≤ (∑ w)(∑ w |x σ|²)`。 -/
lemma cauchy_vec {n : ℕ} (w : Fin n → ℚ) (x : Fin n → CMath.Pt)
    (hw : ∀ σ, 0 ≤ w σ) (hwpos : 0 < ∑ σ : Fin n, w σ) :
    CMath.dot (∑ σ : Fin n, w σ • x σ) (∑ σ : Fin n, w σ • x σ)
      ≤ (∑ σ : Fin n, w σ) * (∑ σ : Fin n, w σ * CMath.dot (x σ) (x σ)) := by
  have h0 : (∑ σ : Fin n, w σ • x σ) 0 = ∑ σ : Fin n, w σ * x σ 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ σ : Fin n, w σ • x σ) 1 = ∑ σ : Fin n, w σ * x σ 1 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hdot : CMath.dot (∑ σ : Fin n, w σ • x σ) (∑ σ : Fin n, w σ • x σ)
      = (∑ σ : Fin n, w σ * x σ 0)^2 + (∑ σ : Fin n, w σ * x σ 1)^2 := by
    simp only [CMath.dot]
    rw [h0, h1]
    ring
  have hc0 := weighted_cauchy w (fun σ => x σ 0) hw hwpos
  have hc1 := weighted_cauchy w (fun σ => x σ 1) hw hwpos
  have hsplit : (∑ σ : Fin n, w σ * CMath.dot (x σ) (x σ))
      = (∑ σ : Fin n, w σ * x σ 0 * x σ 0) + (∑ σ : Fin n, w σ * x σ 1 * x σ 1) := by
    have hterm : ∀ σ : Fin n, w σ * CMath.dot (x σ) (x σ)
        = w σ * x σ 0 * x σ 0 + w σ * x σ 1 * x σ 1 := by
      intro σ
      simp only [CMath.dot]
      ring
    rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
    exact Finset.sum_add_distrib
  rw [hdot, hsplit]
  nlinarith [hc0, hc1]

/-! ## 2. Step A：δ_σ = dot e_σ (ς − G_σ) -/

/-- 逐边点积恒等式：`e·G_σ = e·g − w_σ + e·ς`。 -/
lemma dot_edge_G {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (σ : Fin n)
    (hlensq : CMath.Mesh.lensq v σ ≠ 0) :
    CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.Gδ v δ σ)
      = CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ)
        - CMath.CellMatrix.wδ v δ σ
        + CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.zetaδ v δ) := by
  have hG : CMath.CellMatrix.Gδ v δ σ
      = CMath.CellMatrix.gKδ v δ
        - (CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ)
            • CMath.edgeVector v σ
        + CMath.CellMatrix.zetaδ v δ := rfl
  rw [hG]
  have hdot : CMath.dot (CMath.edgeVector v σ)
      (CMath.CellMatrix.gKδ v δ
        - (CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ
        + CMath.CellMatrix.zetaδ v δ)
      = CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ)
        - (CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ) * CMath.Mesh.lensq v σ
        + CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.zetaδ v δ) := by
    simp only [CMath.dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [CMath.Mesh.lensq_eq]
    ring
  rw [hdot, lensq_bridge, div_mul_cancel₀ _ hlensq]

/-- **Step A**：`δ_σ = dot e_σ (ς − G_σ)`（需 `|σ|² ≠ 0`）。 -/
lemma delta_eq_dot_edelta {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (σ : Fin n)
    (hlensq : CMath.Mesh.lensq v σ ≠ 0) :
    δ σ = CMath.dot (CMath.edgeVector v σ)
      (CMath.CellMatrix.zetaδ v δ - CMath.CellMatrix.Gδ v δ σ) := by
  have h1 : CMath.CellMatrix.zetaδ v δ - CMath.CellMatrix.Gδ v δ σ
      = (CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ
        - CMath.CellMatrix.gKδ v δ := by
    simp only [CMath.CellMatrix.Gδ]
    abel
  rw [h1]
  have h2 : CMath.dot (CMath.edgeVector v σ)
      ((CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ
        - CMath.CellMatrix.gKδ v δ)
      = (CMath.CellMatrix.wδ v δ σ / CMath.Scheme.lensq v σ) * CMath.Mesh.lensq v σ
        - CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.gKδ v δ) := by
    simp only [CMath.dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [CMath.Mesh.lensq_eq]
    ring
  rw [h2, lensq_bridge, div_mul_cancel₀ _ hlensq]
  simp only [CMath.CellMatrix.wδ]
  ring

/-! ## 3. Step B：∑ δ_σ² 的上界 -/

/-- **Step B**：`∑_σ δ_σ² ≤ 2h² (N* |ς|² + ∑_σ |G_σ|²)`。 -/
lemma delta_sq_le {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (h Nstar : ℚ)
    (hnstar : (n : ℚ) ≤ Nstar)
    (hlensq_h : ∀ σ, CMath.Mesh.lensq v σ ≤ h^2)
    (hlensq0 : ∀ σ, CMath.Mesh.lensq v σ ≠ 0) :
    (∑ σ : Fin n, (δ σ)^2)
      ≤ 2 * h^2 * (Nstar * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
        + ∑ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) := by
  have hper : ∀ σ : Fin n, (δ σ)^2
      ≤ 2 * h^2 * (CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
          + CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) := by
    intro σ
    have hA := delta_eq_dot_edelta v δ σ (hlensq0 σ)
    rw [hA]
    set e := CMath.edgeVector v σ with he
    set ς := CMath.CellMatrix.zetaδ v δ
    set G := CMath.CellMatrix.Gδ v δ σ
    have hcs : CMath.dot e (ς - G) * CMath.dot e (ς - G)
        ≤ CMath.dot e e * CMath.dot (ς - G) (ς - G) := cauchy_sq e (ς - G)
    have hsub : CMath.dot (ς - G) (ς - G)
        ≤ 2 * CMath.dot ς ς + 2 * CMath.dot G G := dot_sub_two ς G
    have hmul : CMath.dot e e * CMath.dot (ς - G) (ς - G)
        ≤ CMath.dot e e * (2 * CMath.dot ς ς + 2 * CMath.dot G G) :=
      mul_le_mul_of_nonneg_left hsub (dot_self_nonneg e)
    have hls : CMath.dot e e = CMath.Mesh.lensq v σ := by rw [he]; rfl
    have hm2 : CMath.dot e e * (2 * CMath.dot ς ς + 2 * CMath.dot G G)
        ≤ h^2 * (2 * CMath.dot ς ς + 2 * CMath.dot G G) := by
      rw [hls]
      exact mul_le_mul_of_nonneg_right (hlensq_h σ)
        (by nlinarith [dot_self_nonneg ς, dot_self_nonneg G])
    nlinarith [hcs, hmul, hm2]
  have hsum : (∑ σ : Fin n, (δ σ)^2)
      ≤ ∑ σ : Fin n, 2 * h^2 * (CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
          + CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) :=
    Finset.sum_le_sum (fun σ _ => hper σ)
  have hsplit : (∑ σ : Fin n, 2 * h^2 *
        (CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
          + CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)))
      = 2 * h^2 * ((n : ℚ) * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
        + ∑ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsplit] at hsum
  have hnS : (n : ℚ) * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
      ≤ Nstar * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ) :=
    mul_le_mul_of_nonneg_right hnstar
      (dot_self_nonneg (CMath.CellMatrix.zetaδ v δ))
  have hcomp : 2 * h^2 * ((n : ℚ) * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
        + ∑ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
      ≤ 2 * h^2 * (Nstar * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
        + ∑ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hnS]) (by positivity)
  nlinarith [hsum, hcomp]

/-! ## 4. Step C：ς 的方程 (I−M)ς = M g − (1/|K|)∑(S/|σ|²)e(e·G) -/

/-- 修正项 `T = (1/|K|) ∑_σ (S_σ/|σ|²)(e_σ·G_σ) e_σ`。 -/
def corrTerm {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) : CMath.Pt :=
  (CMath.area v)⁻¹ • (∑ σ : Fin n,
    ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
      * CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.Gδ v δ σ))
      • CMath.edgeVector v σ)

/-- Step C/E 的 RHS 向量：`rhs = M g − T`。 -/
def rhsVec {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) : CMath.Pt :=
  CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.gKδ v δ) - corrTerm v δ

/-- `matvec` 加法。 -/
lemma matvec_add (Λ : Matrix (Fin 2) (Fin 2) ℚ) (a b : CMath.Pt) :
    CMath.CellMatrix.matvec Λ (a + b)
      = CMath.CellMatrix.matvec Λ a + CMath.CellMatrix.matvec Λ b := by
  ext i
  simp only [CMath.CellMatrix.matvec, Pi.add_apply]
  have hterm : ∀ j : Fin 2, Λ i j * (a j + b j) = Λ i j * a j + Λ i j * b j := by
    intro j
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]

/-- `M` 的作用：`matvec M z = (1/|K|) ∑_σ (S_σ/|σ|²)(e_σ·z) e_σ`。 -/
lemma matvec_M_eq {n : ℕ} (v : Fin n → CMath.Pt) (z : CMath.Pt) :
    CMath.CellMatrix.matvec (CMath.Mesh.M v) z
      = (CMath.area v)⁻¹ • (∑ σ : Fin n,
          ((CMath.ringArea v σ / CMath.Mesh.lensq v σ) * CMath.dot (CMath.edgeVector v σ) z)
            • CMath.edgeVector v σ) := by
  have hcomp : ∀ i : Fin 2,
      CMath.CellMatrix.matvec (CMath.Mesh.M v) z i
        = (∑ σ : Fin n, (CMath.ringArea v σ / CMath.Mesh.lensq v σ)
            * (CMath.dot (CMath.edgeVector v σ) z * CMath.edgeVector v σ i)) / CMath.area v := by
    intro i
    simp only [CMath.CellMatrix.matvec, CMath.Mesh.M, CMath.Mesh.outer]
    have hj : ∀ j : Fin 2,
        ((∑ σ : Fin n, (CMath.ringArea v σ / CMath.Mesh.lensq v σ)
              * (CMath.edgeVector v σ i * CMath.edgeVector v σ j)) / CMath.area v) * z j
          = (∑ σ : Fin n, (CMath.ringArea v σ / CMath.Mesh.lensq v σ)
              * (CMath.edgeVector v σ i * (CMath.edgeVector v σ j * z j))) / CMath.area v := by
      intro j
      have hmul : (∑ σ : Fin n, (CMath.ringArea v σ / CMath.Mesh.lensq v σ)
            * (CMath.edgeVector v σ i * CMath.edgeVector v σ j)) * z j
          = ∑ σ : Fin n, (CMath.ringArea v σ / CMath.Mesh.lensq v σ)
              * (CMath.edgeVector v σ i * (CMath.edgeVector v σ j * z j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro σ _
        ring
      have hre : ((∑ σ : Fin n, (CMath.ringArea v σ / CMath.Mesh.lensq v σ)
            * (CMath.edgeVector v σ i * CMath.edgeVector v σ j)) / CMath.area v) * z j
          = ((∑ σ : Fin n, (CMath.ringArea v σ / CMath.Mesh.lensq v σ)
              * (CMath.edgeVector v σ i * CMath.edgeVector v σ j)) * z j) / CMath.area v := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [hre, hmul]
    rw [Finset.sum_congr rfl (fun j _ => hj j)]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hdot : (∑ j : Fin 2, CMath.edgeVector v σ j * z j)
        = CMath.dot (CMath.edgeVector v σ) z := by
      simp only [CMath.dot, Fin.sum_univ_two]
    rw [hdot]
    ring
  ext i
  have hR : ((CMath.area v)⁻¹ • (∑ σ : Fin n,
        ((CMath.ringArea v σ / CMath.Mesh.lensq v σ) * CMath.dot (CMath.edgeVector v σ) z)
          • CMath.edgeVector v σ)) i
      = (∑ σ : Fin n, (CMath.ringArea v σ / CMath.Mesh.lensq v σ)
          * (CMath.dot (CMath.edgeVector v σ) z * CMath.edgeVector v σ i)) / CMath.area v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro σ _
    ring
  rw [hcomp, hR]

/-- `area • ς = ∑_σ ((S_σ/|σ|²) w_σ) • e_σ`（CellMatrix 版的整理形式）。 -/
lemma area_smul_zetaδ' {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ)
    (harea : CMath.area v ≠ 0) :
    CMath.area v • CMath.CellMatrix.zetaδ v δ
      = ∑ σ : Fin n, ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
          * CMath.CellMatrix.wδ v δ σ) • CMath.edgeVector v σ := by
  rw [CMath.CellMatrix.area_smul_zetaδ v δ harea]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [lensq_bridge, smul_smul]
  apply congrArg (fun c : ℚ => c • CMath.edgeVector v σ)
  ring

/-- 逐项代数：`∑((S/λ)(e·(g+ς)))•e − ∑((S/λ)(e·G))•e = ∑((S/λ)w)•e`。 -/
lemma sum_corr_split {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ)
    (hlensq : ∀ σ, CMath.Mesh.lensq v σ ≠ 0) :
    (∑ σ : Fin n, ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
        * CMath.dot (CMath.edgeVector v σ)
            (CMath.CellMatrix.gKδ v δ + CMath.CellMatrix.zetaδ v δ))
          • CMath.edgeVector v σ)
      - (∑ σ : Fin n, ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
        * CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.Gδ v δ σ))
          • CMath.edgeVector v σ)
      = ∑ σ : Fin n, ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
          * CMath.CellMatrix.wδ v δ σ) • CMath.edgeVector v σ := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hd : CMath.dot (CMath.edgeVector v σ)
      (CMath.CellMatrix.gKδ v δ + CMath.CellMatrix.zetaδ v δ)
      = CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.Gδ v δ σ)
        + CMath.CellMatrix.wδ v δ σ := by
    rw [CMath.CellMatrix.dot_add, dot_edge_G v δ σ (hlensq σ)]
    ring
  rw [← sub_smul, hd]
  apply congrArg (fun c : ℚ => c • CMath.edgeVector v σ)
  ring

/-- **Step C**：`(I−M) ς = M g − (1/|K|) ∑ (S/|σ|²)(e·G) e`。 -/
lemma zeta_equation {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ)
    (harea : CMath.area v ≠ 0) (hlensq : ∀ σ, CMath.Mesh.lensq v σ ≠ 0) :
    CMath.CellMatrix.zetaδ v δ
      - CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.zetaδ v δ)
      = rhsVec v δ := by
  have hkey : CMath.CellMatrix.matvec (CMath.Mesh.M v)
        (CMath.CellMatrix.gKδ v δ + CMath.CellMatrix.zetaδ v δ)
      = corrTerm v δ + CMath.CellMatrix.zetaδ v δ := by
    rw [matvec_M_eq]
    have hsplit := sum_corr_split v δ hlensq
    have hz := area_smul_zetaδ' v δ harea
    have hX : (∑ σ : Fin n,
          ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
            * CMath.dot (CMath.edgeVector v σ)
                (CMath.CellMatrix.gKδ v δ + CMath.CellMatrix.zetaδ v δ))
            • CMath.edgeVector v σ)
        = (∑ σ : Fin n,
          ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
            * CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.Gδ v δ σ))
            • CMath.edgeVector v σ)
        + (∑ σ : Fin n,
          ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
            * CMath.CellMatrix.wδ v δ σ) • CMath.edgeVector v σ) := by
      rw [← hsplit]
      abel
    rw [hX, smul_add]
    show (CMath.area v)⁻¹ • (∑ σ : Fin n,
          ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
            * CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.Gδ v δ σ))
            • CMath.edgeVector v σ)
        + (CMath.area v)⁻¹ • (∑ σ : Fin n,
          ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
            * CMath.CellMatrix.wδ v δ σ) • CMath.edgeVector v σ)
      = (CMath.area v)⁻¹ • (∑ σ : Fin n,
          ((CMath.ringArea v σ / CMath.Mesh.lensq v σ)
            * CMath.dot (CMath.edgeVector v σ) (CMath.CellMatrix.Gδ v δ σ))
            • CMath.edgeVector v σ)
        + CMath.CellMatrix.zetaδ v δ
    rw [← hz, smul_smul, inv_mul_cancel₀ harea, one_smul]
  have hmadd := matvec_add (CMath.Mesh.M v)
    (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.zetaδ v δ)
  rw [hmadd] at hkey
  have hkey' : CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.gKδ v δ)
      = corrTerm v δ + CMath.CellMatrix.zetaδ v δ
        - CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.zetaδ v δ) :=
    eq_sub_of_add_eq hkey
  show CMath.CellMatrix.zetaδ v δ
      - CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.zetaδ v δ)
    = rhsVec v δ
  simp only [rhsVec, hkey']
  abel

/-! ## 5. Step D：|g|² ≤ max_G_sq -/

/-- **Step D**：`|g_K|² ≤ max_G_sq`（`∑ S G = |K| g` + 加权 Cauchy–Schwarz）。 -/
lemma gK_le_maxG {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (maxG2 : ℚ)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hmaxG : ∀ σ, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ) ≤ maxG2) :
    CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ) ≤ maxG2 := by
  have harea0 : CMath.area v ≠ 0 := ne_of_gt harea
  have hmean := CMath.CellMatrix.weighted_mean_scaled_δ v δ harea0
  have hsumS : (∑ σ : Fin n, CMath.ringArea v σ) = CMath.area v :=
    CMath.sum_ringArea_eq_area v
  have hsumpos : 0 < ∑ σ : Fin n, CMath.ringArea v σ := by
    rw [CMath.sum_ringArea_eq_area v]
    exact harea
  have hcs := cauchy_vec (CMath.ringArea v) (fun σ => CMath.CellMatrix.Gδ v δ σ) hS hsumpos
  have hlhs : CMath.dot (∑ σ : Fin n, CMath.ringArea v σ • CMath.CellMatrix.Gδ v δ σ)
        (∑ σ : Fin n, CMath.ringArea v σ • CMath.CellMatrix.Gδ v δ σ)
      = CMath.area v * CMath.area v
          * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ) := by
    rw [hmean, dot_smul_self]
  have hGsum : (∑ σ : Fin n, CMath.ringArea v σ
        * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
      ≤ CMath.area v * maxG2 := by
    have h2 : (∑ σ : Fin n, CMath.ringArea v σ
          * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
        ≤ ∑ σ : Fin n, CMath.ringArea v σ * maxG2 :=
      Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (hmaxG σ) (hS σ))
    rw [← Finset.sum_mul, hsumS] at h2
    exact h2
  have hfin : CMath.area v * CMath.area v
        * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
      ≤ CMath.area v * CMath.area v * maxG2 := by
    have h1 : CMath.area v * CMath.area v
          * CMath.dot (CMath.CellMatrix.gKδ v δ) (CMath.CellMatrix.gKδ v δ)
        ≤ (∑ σ : Fin n, CMath.ringArea v σ)
          * (∑ σ : Fin n, CMath.ringArea v σ
              * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) := by
      rw [← hlhs]
      exact hcs
    have h2 : (∑ σ : Fin n, CMath.ringArea v σ)
          * (∑ σ : Fin n, CMath.ringArea v σ
              * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
        ≤ CMath.area v * (CMath.area v * maxG2) := by
      rw [hsumS]
      exact mul_le_mul_of_nonneg_left hGsum (le_of_lt harea)
    nlinarith [h1, h2]
  have hA2 : 0 < CMath.area v * CMath.area v := mul_pos harea harea
  exact le_of_mul_le_mul_left hfin hA2

/-! ## 6. Step E：RHS 范数平方 ≤ 4 max_G_sq -/

/-- 形状引理：`A⁻¹ • ∑ ((S/λ)(e·f))•e` 的范数平方 ≤ `max_G_sq`。 -/
lemma corr_term_bound {n : ℕ} (v : Fin n → CMath.Pt) (f : Fin n → CMath.Pt) (maxG2 : ℚ)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < CMath.Mesh.lensq v σ)
    (hf : ∀ σ, CMath.dot (f σ) (f σ) ≤ maxG2) :
    CMath.dot ((CMath.area v)⁻¹ • (∑ σ : Fin n,
        ((CMath.ringArea v σ / CMath.Mesh.lensq v σ) * CMath.dot (CMath.edgeVector v σ) (f σ))
          • CMath.edgeVector v σ))
      ((CMath.area v)⁻¹ • (∑ σ : Fin n,
        ((CMath.ringArea v σ / CMath.Mesh.lensq v σ) * CMath.dot (CMath.edgeVector v σ) (f σ))
          • CMath.edgeVector v σ))
      ≤ maxG2 := by
  have hshape : (∑ σ : Fin n,
        ((CMath.ringArea v σ / CMath.Mesh.lensq v σ) * CMath.dot (CMath.edgeVector v σ) (f σ))
          • CMath.edgeVector v σ)
      = ∑ σ : Fin n, (CMath.ringArea v σ)
          • ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
            • CMath.edgeVector v σ) := by
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [smul_smul]
    apply congrArg (fun c : ℚ => c • CMath.edgeVector v σ)
    ring
  have hsumpos : 0 < ∑ σ : Fin n, CMath.ringArea v σ := by
    rw [CMath.sum_ringArea_eq_area v]
    exact harea
  have hcs := cauchy_vec (CMath.ringArea v)
    (fun σ => (CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
      • CMath.edgeVector v σ) hS hsumpos
  have hsumS : (∑ σ : Fin n, CMath.ringArea v σ) = CMath.area v :=
    CMath.sum_ringArea_eq_area v
  have hsumX : (∑ σ : Fin n, CMath.ringArea v σ
        * CMath.dot ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
            • CMath.edgeVector v σ)
          ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
            • CMath.edgeVector v σ))
      ≤ CMath.area v * maxG2 := by
    have h2 : (∑ σ : Fin n, CMath.ringArea v σ
          * CMath.dot ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
              • CMath.edgeVector v σ)
            ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
              • CMath.edgeVector v σ))
        = ∑ σ : Fin n, CMath.ringArea v σ / CMath.Mesh.lensq v σ
            * (CMath.dot (CMath.edgeVector v σ) (f σ) * CMath.dot (CMath.edgeVector v σ) (f σ)) := by
      refine Finset.sum_congr rfl ?_
      intro σ _
      rw [dot_smul_self]
      have hl : 0 < CMath.Mesh.lensq v σ := hlensq_pos σ
      have hls : CMath.dot (CMath.edgeVector v σ) (CMath.edgeVector v σ)
          = CMath.Mesh.lensq v σ := rfl
      field_simp [hl.ne']
      rw [hls]
    rw [h2]
    have h3 : ∀ σ : Fin n,
        CMath.ringArea v σ / CMath.Mesh.lensq v σ
          * (CMath.dot (CMath.edgeVector v σ) (f σ) * CMath.dot (CMath.edgeVector v σ) (f σ))
        ≤ CMath.ringArea v σ * maxG2 := by
      intro σ
      have hcs2 := cauchy_sq (CMath.edgeVector v σ) (f σ)
      have hls : CMath.Mesh.lensq v σ
          = CMath.dot (CMath.edgeVector v σ) (CMath.edgeVector v σ) := rfl
      rw [← hls] at hcs2
      have hstep1 : CMath.ringArea v σ
            * (CMath.dot (CMath.edgeVector v σ) (f σ) * CMath.dot (CMath.edgeVector v σ) (f σ))
          ≤ CMath.ringArea v σ * (CMath.Mesh.lensq v σ * CMath.dot (f σ) (f σ)) :=
        mul_le_mul_of_nonneg_left hcs2 (hS σ)
      have hstep2 : CMath.ringArea v σ * (CMath.Mesh.lensq v σ * CMath.dot (f σ) (f σ))
          ≤ CMath.ringArea v σ * (CMath.Mesh.lensq v σ * maxG2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hf σ) (le_of_lt (hlensq_pos σ))) (hS σ)
      rw [div_mul_eq_mul_div, div_le_iff₀ (hlensq_pos σ)]
      nlinarith [hstep1, hstep2]
    have h4 : (∑ σ : Fin n, CMath.ringArea v σ / CMath.Mesh.lensq v σ
          * (CMath.dot (CMath.edgeVector v σ) (f σ) * CMath.dot (CMath.edgeVector v σ) (f σ)))
        ≤ ∑ σ : Fin n, CMath.ringArea v σ * maxG2 :=
      Finset.sum_le_sum (fun σ _ => h3 σ)
    rw [← Finset.sum_mul, hsumS] at h4
    exact h4
  have hY : CMath.dot ((CMath.area v)⁻¹ • (∑ σ : Fin n,
        ((CMath.ringArea v σ / CMath.Mesh.lensq v σ) * CMath.dot (CMath.edgeVector v σ) (f σ))
          • CMath.edgeVector v σ))
      ((CMath.area v)⁻¹ • (∑ σ : Fin n,
        ((CMath.ringArea v σ / CMath.Mesh.lensq v σ) * CMath.dot (CMath.edgeVector v σ) (f σ))
          • CMath.edgeVector v σ))
      = (CMath.area v)⁻¹ * (CMath.area v)⁻¹
          * CMath.dot (∑ σ : Fin n,
            ((CMath.ringArea v σ / CMath.Mesh.lensq v σ) * CMath.dot (CMath.edgeVector v σ) (f σ))
              • CMath.edgeVector v σ)
          (∑ σ : Fin n,
            ((CMath.ringArea v σ / CMath.Mesh.lensq v σ) * CMath.dot (CMath.edgeVector v σ) (f σ))
              • CMath.edgeVector v σ) := by
    rw [dot_smul_self]
  rw [hY, hshape]
  have hcs' : CMath.dot (∑ σ : Fin n, (CMath.ringArea v σ)
        • ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
          • CMath.edgeVector v σ))
      (∑ σ : Fin n, (CMath.ringArea v σ)
        • ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
          • CMath.edgeVector v σ))
      ≤ (∑ σ : Fin n, CMath.ringArea v σ)
        * (∑ σ : Fin n, CMath.ringArea v σ
            * CMath.dot ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
                • CMath.edgeVector v σ)
              ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
                • CMath.edgeVector v σ)) := hcs
  have hstep : CMath.dot (∑ σ : Fin n, (CMath.ringArea v σ)
        • ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
          • CMath.edgeVector v σ))
      (∑ σ : Fin n, (CMath.ringArea v σ)
        • ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
          • CMath.edgeVector v σ))
      ≤ CMath.area v * (CMath.area v * maxG2) := by
    refine le_trans hcs' ?_
    rw [hsumS]
    exact mul_le_mul_of_nonneg_left hsumX (le_of_lt harea)
  have hA2 : 0 ≤ (CMath.area v)⁻¹ * (CMath.area v)⁻¹ := by positivity
  have hmul : (CMath.area v)⁻¹ * (CMath.area v)⁻¹
        * CMath.dot (∑ σ : Fin n, (CMath.ringArea v σ)
            • ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
              • CMath.edgeVector v σ))
          (∑ σ : Fin n, (CMath.ringArea v σ)
            • ((CMath.dot (CMath.edgeVector v σ) (f σ) / CMath.Mesh.lensq v σ)
              • CMath.edgeVector v σ))
      ≤ (CMath.area v)⁻¹ * (CMath.area v)⁻¹
          * (CMath.area v * (CMath.area v * maxG2)) :=
    mul_le_mul_of_nonneg_left hstep hA2
  have hcalc : (CMath.area v)⁻¹ * (CMath.area v)⁻¹
      * (CMath.area v * (CMath.area v * maxG2)) = maxG2 := by
    field_simp [ne_of_gt harea]
  nlinarith [hmul, hcalc]

/-- `matvec M z` 的范数不超过 `|z|`（`|M z|² ≤ |z|²`）。 -/
lemma matvec_M_sq_le {n : ℕ} (v : Fin n → CMath.Pt) (z : CMath.Pt)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < CMath.Mesh.lensq v σ) :
    CMath.dot (CMath.CellMatrix.matvec (CMath.Mesh.M v) z)
        (CMath.CellMatrix.matvec (CMath.Mesh.M v) z)
      ≤ CMath.dot z z := by
  have hshape : (∑ σ : Fin n,
        ((CMath.ringArea v σ / CMath.Mesh.lensq v σ) * CMath.dot (CMath.edgeVector v σ) z)
          • CMath.edgeVector v σ)
      = ∑ σ : Fin n, (CMath.ringArea v σ)
          • ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
            • CMath.edgeVector v σ) := by
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [smul_smul]
    apply congrArg (fun c : ℚ => c • CMath.edgeVector v σ)
    ring
  have hsumpos : 0 < ∑ σ : Fin n, CMath.ringArea v σ := by
    rw [CMath.sum_ringArea_eq_area v]
    exact harea
  have hcs := cauchy_vec (CMath.ringArea v)
    (fun σ => (CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
      • CMath.edgeVector v σ) hS hsumpos
  have hsumS : (∑ σ : Fin n, CMath.ringArea v σ) = CMath.area v :=
    CMath.sum_ringArea_eq_area v
  have hsumX : (∑ σ : Fin n, CMath.ringArea v σ
        * CMath.dot ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
            • CMath.edgeVector v σ)
          ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
            • CMath.edgeVector v σ))
      ≤ CMath.area v * CMath.dot z z := by
    have h2 : (∑ σ : Fin n, CMath.ringArea v σ
          * CMath.dot ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
              • CMath.edgeVector v σ)
            ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
              • CMath.edgeVector v σ))
        = ∑ σ : Fin n, CMath.ringArea v σ / CMath.Mesh.lensq v σ
            * (CMath.dot (CMath.edgeVector v σ) z * CMath.dot (CMath.edgeVector v σ) z) := by
      refine Finset.sum_congr rfl ?_
      intro σ _
      rw [dot_smul_self]
      have hl : 0 < CMath.Mesh.lensq v σ := hlensq_pos σ
      have hls : CMath.dot (CMath.edgeVector v σ) (CMath.edgeVector v σ)
          = CMath.Mesh.lensq v σ := rfl
      field_simp [hl.ne']
      rw [hls]
    rw [h2]
    have h3 : ∀ σ : Fin n,
        CMath.ringArea v σ / CMath.Mesh.lensq v σ
          * (CMath.dot (CMath.edgeVector v σ) z * CMath.dot (CMath.edgeVector v σ) z)
        ≤ CMath.ringArea v σ * CMath.dot z z := by
      intro σ
      have hcs2 := cauchy_sq (CMath.edgeVector v σ) z
      have hls : CMath.Mesh.lensq v σ
          = CMath.dot (CMath.edgeVector v σ) (CMath.edgeVector v σ) := rfl
      rw [← hls] at hcs2
      rw [div_mul_eq_mul_div, div_le_iff₀ (hlensq_pos σ)]
      nlinarith [hcs2, hS σ, hlensq_pos σ, dot_self_nonneg z]
    have h4 : (∑ σ : Fin n, CMath.ringArea v σ / CMath.Mesh.lensq v σ
          * (CMath.dot (CMath.edgeVector v σ) z * CMath.dot (CMath.edgeVector v σ) z))
        ≤ ∑ σ : Fin n, CMath.ringArea v σ * CMath.dot z z :=
      Finset.sum_le_sum (fun σ _ => h3 σ)
    rw [← Finset.sum_mul, hsumS] at h4
    exact h4
  rw [matvec_M_eq, dot_smul_self, hshape]
  have hcs' : CMath.dot (∑ σ : Fin n, (CMath.ringArea v σ)
        • ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
          • CMath.edgeVector v σ))
      (∑ σ : Fin n, (CMath.ringArea v σ)
        • ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
          • CMath.edgeVector v σ))
      ≤ (∑ σ : Fin n, CMath.ringArea v σ)
        * (∑ σ : Fin n, CMath.ringArea v σ
            * CMath.dot ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
                • CMath.edgeVector v σ)
              ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
                • CMath.edgeVector v σ)) := hcs
  have hstep : CMath.dot (∑ σ : Fin n, (CMath.ringArea v σ)
        • ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
          • CMath.edgeVector v σ))
      (∑ σ : Fin n, (CMath.ringArea v σ)
        • ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
          • CMath.edgeVector v σ))
      ≤ CMath.area v * (CMath.area v * CMath.dot z z) := by
    refine le_trans hcs' ?_
    rw [hsumS]
    exact mul_le_mul_of_nonneg_left hsumX (le_of_lt harea)
  have hA2 : 0 ≤ (CMath.area v)⁻¹ * (CMath.area v)⁻¹ := by positivity
  have hmul : (CMath.area v)⁻¹ * (CMath.area v)⁻¹
        * CMath.dot (∑ σ : Fin n, (CMath.ringArea v σ)
            • ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
              • CMath.edgeVector v σ))
          (∑ σ : Fin n, (CMath.ringArea v σ)
            • ((CMath.dot (CMath.edgeVector v σ) z / CMath.Mesh.lensq v σ)
              • CMath.edgeVector v σ))
      ≤ (CMath.area v)⁻¹ * (CMath.area v)⁻¹
          * (CMath.area v * (CMath.area v * CMath.dot z z)) :=
    mul_le_mul_of_nonneg_left hstep hA2
  have hcalc : (CMath.area v)⁻¹ * (CMath.area v)⁻¹
      * (CMath.area v * (CMath.area v * CMath.dot z z)) = CMath.dot z z := by
    field_simp [ne_of_gt harea]
  nlinarith [hmul, hcalc]

/-- **Step E**：`|rhs|² ≤ 4 max_G_sq`。 -/
lemma rhs_bound {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (maxG2 : ℚ)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < CMath.Mesh.lensq v σ)
    (hmaxG : ∀ σ, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ) ≤ maxG2) :
    CMath.dot (rhsVec v δ) (rhsVec v δ) ≤ 4 * maxG2 := by
  have hg := gK_le_maxG v δ maxG2 harea hS hmaxG
  have hmg := matvec_M_sq_le v (CMath.CellMatrix.gKδ v δ) harea hS hlensq_pos
  have hcorr : CMath.dot (corrTerm v δ) (corrTerm v δ) ≤ maxG2 :=
    corr_term_bound v (fun σ => CMath.CellMatrix.Gδ v δ σ) maxG2
    harea hS hlensq_pos hmaxG
  have hsub : CMath.dot
      (CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.gKδ v δ) - corrTerm v δ)
      (CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.gKδ v δ) - corrTerm v δ)
      ≤ 2 * CMath.dot (CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.gKδ v δ))
          (CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.gKδ v δ))
        + 2 * CMath.dot (corrTerm v δ) (corrTerm v δ) :=
    dot_sub_two _ _
  simp only [rhsVec]
  nlinarith [hsub, hmg, hg, hcorr]

/-! ## 7. Step H 与主定理 -/

/-- `|rot90 z|² = |z|²`。 -/
lemma rot90_dot_self (z : CMath.Pt) :
    CMath.dot (CMath.rot90 z) (CMath.rot90 z) = CMath.dot z z := by
  simp only [CMath.dot, CMath.rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- 2×2 伴随恒等式：`zᵀ M (rot90 z)` 型二次型满足
  `dot(rot90 z)(M rot90 z) + dot z (M z) = tr(M) · |z|²`。 -/
lemma matvec_quad_rot90 {n : ℕ} (v : Fin n → CMath.Pt) (z : CMath.Pt) :
    CMath.dot (CMath.rot90 z) (CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.rot90 z))
      + CMath.dot z (CMath.CellMatrix.matvec (CMath.Mesh.M v) z)
      = Matrix.trace (CMath.Mesh.M v) * CMath.dot z z := by
  simp only [CMath.dot, CMath.rot90, Matrix.cons_val_zero, Matrix.cons_val_one,
    CMath.CellMatrix.matvec, Fin.sum_univ_two]
  rw [Matrix.trace_fin_two]
  ring

/-- **Step H**：从 Rayleigh 下界 `hlam` 得 `|ς|² ≤ (8N*/(3ρ³))² max_G_sq`。

  `hlam` 即 `λ_min(M) ≥ 3ρ³/(4N*)`（由 EigenBound 提供，此处作假设）。
  关键：由 `tr M = 1`（`trace_M_eq_one`）与 2×2 伴随恒等式（`matvec_quad_rot90`，
  `rot90` 保持范数）得 `ς·(Mς) ≤ (1−c)|ς|²`，于是
  `c|ς|² ≤ |ς|² − ς·(Mς) = ς·rhs`；平方 + Cauchy–Schwarz 得
  `c²|ς|² ≤ |rhs|² ≤ 4 max_G_sq`，即 `|ς|² ≤ 4 max_G_sq/c² = (8N*/(3ρ³))² max_G_sq`。 -/
lemma zeta_bound {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (ρ Nstar maxG2 : ℚ)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < CMath.Mesh.lensq v σ)
    (hmaxG : ∀ σ, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ) ≤ maxG2)
    (hmaxG0 : 0 ≤ maxG2)
    (hρ : 0 < ρ) (hNpos : 0 < Nstar) (hN3 : (3 : ℚ) ≤ Nstar) (hρ1 : ρ ≤ 1)
    (hlam : ∀ z : CMath.Pt,
      (3 * ρ^3 / (4 * Nstar)) * CMath.dot z z
        ≤ CMath.dot z (CMath.CellMatrix.matvec (CMath.Mesh.M v) z)) :
    CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
      ≤ (8 * Nstar / (3 * ρ^3))^2 * maxG2 := by
  have harea0 : CMath.area v ≠ 0 := ne_of_gt harea
  have hlensq0 : ∀ σ, CMath.Mesh.lensq v σ ≠ 0 := fun σ => ne_of_gt (hlensq_pos σ)
  have hcpos : 0 < 3 * ρ^3 / (4 * Nstar) := by positivity
  have htr : Matrix.trace (CMath.Mesh.M v) = 1 :=
    CMath.Mesh.trace_M_eq_one v harea0 hlensq0
  have hrhs := rhs_bound v δ maxG2 harea hS hlensq_pos hmaxG
  have hzeq := zeta_equation v δ harea0 hlensq0
  -- ς·(Mς) ≤ (1−c)|ς|²：trace=1 + rot90 伴随技巧
  have hMle : CMath.dot (CMath.CellMatrix.zetaδ v δ)
        (CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.zetaδ v δ))
      ≤ (1 - 3 * ρ^3 / (4 * Nstar))
          * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ) := by
    have hrot := hlam (CMath.rot90 (CMath.CellMatrix.zetaδ v δ))
    have hrot0 : CMath.dot (CMath.rot90 (CMath.CellMatrix.zetaδ v δ))
          (CMath.rot90 (CMath.CellMatrix.zetaδ v δ))
        = CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ) :=
      rot90_dot_self _
    have hquad := matvec_quad_rot90 v (CMath.CellMatrix.zetaδ v δ)
    rw [htr] at hquad
    simp only [one_mul] at hquad
    nlinarith [hrot, hrot0, hquad]
  have hdots : CMath.dot (CMath.CellMatrix.zetaδ v δ) (rhsVec v δ)
      = CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
        - CMath.dot (CMath.CellMatrix.zetaδ v δ)
            (CMath.CellMatrix.matvec (CMath.Mesh.M v) (CMath.CellMatrix.zetaδ v δ)) := by
    rw [← hzeq, dot_sub]
  have hc1 : 3 * ρ^3 / (4 * Nstar)
      * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
      ≤ CMath.dot (CMath.CellMatrix.zetaδ v δ) (rhsVec v δ) := by
    nlinarith [hMle, hdots]
  by_cases hς : CMath.CellMatrix.zetaδ v δ = 0
  · rw [hς]
    simp only [CMath.dot, Pi.zero_apply]
    nlinarith [hmaxG0, sq_nonneg (8 * Nstar / (3 * ρ^3))]
  · have hςpos : 0 < CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ) :=
      dot_self_pos_of_ne_zero hς
    have hs1 : (3 * ρ^3 / (4 * Nstar)
          * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ))^2
        ≤ CMath.dot (CMath.CellMatrix.zetaδ v δ) (rhsVec v δ)
          * CMath.dot (CMath.CellMatrix.zetaδ v δ) (rhsVec v δ) := by
      have h3 : 0 ≤ 3 * ρ^3 / (4 * Nstar)
          * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ) := by
        nlinarith [hcpos, hςpos]
      have hY0 : 0 ≤ CMath.dot (CMath.CellMatrix.zetaδ v δ) (rhsVec v δ) :=
        le_trans h3 hc1
      rw [← pow_two]
      exact (sq_le_sq₀ h3 hY0).mpr hc1
    have hs2 : CMath.dot (CMath.CellMatrix.zetaδ v δ) (rhsVec v δ)
        * CMath.dot (CMath.CellMatrix.zetaδ v δ) (rhsVec v δ)
        ≤ CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
          * CMath.dot (rhsVec v δ) (rhsVec v δ) :=
      cauchy_sq _ _
    have h3 : CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
        * ((3 * ρ^3 / (4 * Nstar))^2
          * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ))
        ≤ CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
          * CMath.dot (rhsVec v δ) (rhsVec v δ) := by
      have key : (3 * ρ^3 / (4 * Nstar)
          * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ))^2
          = CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
            * ((3 * ρ^3 / (4 * Nstar))^2
              * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)) := by
        ring
      nlinarith [hs1, hs2, key]
    have h4 : (3 * ρ^3 / (4 * Nstar))^2
        * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
        ≤ CMath.dot (rhsVec v δ) (rhsVec v δ) :=
      le_of_mul_le_mul_left h3 hςpos
    have h5 : CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
        ≤ 4 * maxG2 / (3 * ρ^3 / (4 * Nstar))^2 := by
      rw [le_div_iff₀ (by positivity : 0 < (3 * ρ^3 / (4 * Nstar))^2)]
      nlinarith [h4, hrhs]
    have hconv : 4 * maxG2 / (3 * ρ^3 / (4 * Nstar))^2
        = (8 * Nstar / (3 * ρ^3))^2 * maxG2 := by
      field_simp [hρ.ne', hNpos.ne']
      ring
    rw [hconv] at h5
    exact h5

/-- **主定理（Lemma 3.4 代数部分）**：

  `∑_σ (δ u σ)² ≤ N* (1 + 8N*/(3ρ³))² · h² · max_G_sq`。

  假设：`0 < ρ ≤ 1`、`3 ≤ N*`、`n ≤ N*`、`|σ|² ≤ h²`、`0 < |σ|²`、`0 ≤ S_σ`、
  `0 < |K|`、`max_G_sq` 为 `|G_σ|²` 上界，以及 Rayleigh 下界 `hlam`
  （`λ_min(M) ≥ 3ρ³/(4N*)`，由 EigenBound 供给，此处只作假设传入）。 -/
theorem g_controls_delta {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ)
    (h Nstar ρ maxG2 : ℚ)
    (harea : 0 < CMath.area v) (hS : ∀ σ, 0 ≤ CMath.ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < CMath.Mesh.lensq v σ)
    (hlensq_h : ∀ σ, CMath.Mesh.lensq v σ ≤ h^2)
    (hnstar : (n : ℚ) ≤ Nstar)
    (hN3 : (3 : ℚ) ≤ Nstar) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hmaxG : ∀ σ, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ) ≤ maxG2)
    (hmaxG0 : 0 ≤ maxG2)
    (hlam : ∀ z : CMath.Pt,
      (3 * ρ^3 / (4 * Nstar)) * CMath.dot z z
        ≤ CMath.dot z (CMath.CellMatrix.matvec (CMath.Mesh.M v) z)) :
    (∑ σ : Fin n, (δ σ)^2)
      ≤ Nstar * (1 + 8 * Nstar / (3 * ρ^3))^2 * h^2 * maxG2 := by
  have hNpos : 0 < Nstar := lt_of_lt_of_le (by norm_num) hN3
  have hlensq0 : ∀ σ, CMath.Mesh.lensq v σ ≠ 0 := fun σ => ne_of_gt (hlensq_pos σ)
  have hθpos : 0 < 3 * ρ^3 / (8 * Nstar) := by positivity
  have hθinv : (3 * ρ^3 / (8 * Nstar))⁻¹ = 8 * Nstar / (3 * ρ^3) := by
    field_simp [hρ.ne', hNpos.ne']
  -- Step H
  have hzeta := zeta_bound v δ ρ Nstar maxG2 harea hS hlensq_pos hmaxG hmaxG0
    hρ hNpos hN3 hρ1 hlam
  -- 逐边（Young θ-版的 Step A+B）
  have hper : ∀ σ : Fin n, (δ σ)^2
      ≤ h^2 * ((1 + 3 * ρ^3 / (8 * Nstar))
            * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
          + (1 + 8 * Nstar / (3 * ρ^3))
            * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) := by
    intro σ
    have hA := delta_eq_dot_edelta v δ σ (hlensq0 σ)
    rw [hA]
    set e := CMath.edgeVector v σ with he
    set ς := CMath.CellMatrix.zetaδ v δ
    set G := CMath.CellMatrix.Gδ v δ σ
    have hcs : CMath.dot e (ς - G) * CMath.dot e (ς - G)
        ≤ CMath.dot e e * CMath.dot (ς - G) (ς - G) := cauchy_sq e (ς - G)
    have hsub : CMath.dot (ς - G) (ς - G)
        ≤ (1 + 3 * ρ^3 / (8 * Nstar)) * CMath.dot ς ς
          + (1 + (3 * ρ^3 / (8 * Nstar))⁻¹) * CMath.dot G G :=
      sub_dot_le ς G (3 * ρ^3 / (8 * Nstar)) hθpos
    have hmul : CMath.dot e e * CMath.dot (ς - G) (ς - G)
        ≤ CMath.dot e e * ((1 + 3 * ρ^3 / (8 * Nstar)) * CMath.dot ς ς
          + (1 + (3 * ρ^3 / (8 * Nstar))⁻¹) * CMath.dot G G) :=
      mul_le_mul_of_nonneg_left hsub (dot_self_nonneg e)
    have hls : CMath.dot e e = CMath.Mesh.lensq v σ := by rw [he]; rfl
    have hm2 : CMath.dot e e * ((1 + 3 * ρ^3 / (8 * Nstar)) * CMath.dot ς ς
          + (1 + (3 * ρ^3 / (8 * Nstar))⁻¹) * CMath.dot G G)
        ≤ h^2 * ((1 + 3 * ρ^3 / (8 * Nstar)) * CMath.dot ς ς
          + (1 + (3 * ρ^3 / (8 * Nstar))⁻¹) * CMath.dot G G) := by
      rw [hls]
      exact mul_le_mul_of_nonneg_right (hlensq_h σ)
        (by nlinarith [dot_self_nonneg ς, dot_self_nonneg G, hθpos, inv_pos.mpr hθpos])
    rw [hθinv] at hsub hmul hm2
    nlinarith [hcs, hmul, hm2]
  -- 求和
  have hsum : (∑ σ : Fin n, (δ σ)^2)
      ≤ h^2 * ((n : ℚ) * ((1 + 3 * ρ^3 / (8 * Nstar))
            * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ))
          + (1 + 8 * Nstar / (3 * ρ^3))
            * (∑ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))) := by
    have h1 : (∑ σ : Fin n, (δ σ)^2)
        ≤ ∑ σ : Fin n, h^2 * ((1 + 3 * ρ^3 / (8 * Nstar))
            * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
          + (1 + 8 * Nstar / (3 * ρ^3))
            * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)) :=
      Finset.sum_le_sum (fun σ _ => hper σ)
    have h2 : (∑ σ : Fin n, h^2 * ((1 + 3 * ρ^3 / (8 * Nstar))
            * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
          + (1 + 8 * Nstar / (3 * ρ^3))
            * CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)))
        = h^2 * ((n : ℚ) * ((1 + 3 * ρ^3 / (8 * Nstar))
            * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ))
          + (1 + 8 * Nstar / (3 * ρ^3))
            * (∑ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    nlinarith [h1, h2]
  -- G 求和 ≤ N* max_G_sq
  have hGsum : (∑ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
      ≤ Nstar * maxG2 := by
    have h1 : (∑ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
        ≤ ∑ σ : Fin n, maxG2 :=
      Finset.sum_le_sum (fun σ _ => hmaxG σ)
    have h2 : (∑ σ : Fin n, maxG2) = (n : ℚ) * maxG2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (n : ℚ) * maxG2 ≤ Nstar * maxG2 :=
      mul_le_mul_of_nonneg_right hnstar hmaxG0
    nlinarith [h1, h2, h3]
  -- n * (1+θ)|ς|² ≤ N* (1+θ)(a² maxG2)
  have hzeta0 : 0 ≤ CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ) :=
    dot_self_nonneg _
  have hcoef : 0 ≤ 1 + 3 * ρ^3 / (8 * Nstar) := by nlinarith [hθpos]
  have hnS : (n : ℚ) * ((1 + 3 * ρ^3 / (8 * Nstar))
        * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ))
      ≤ Nstar * ((1 + 3 * ρ^3 / (8 * Nstar))
        * ((8 * Nstar / (3 * ρ^3))^2 * maxG2)) := by
    have h1 : (1 + 3 * ρ^3 / (8 * Nstar))
        * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)
      ≤ (1 + 3 * ρ^3 / (8 * Nstar)) * ((8 * Nstar / (3 * ρ^3))^2 * maxG2) :=
      mul_le_mul_of_nonneg_left hzeta hcoef
    have h2 : (n : ℚ) * ((1 + 3 * ρ^3 / (8 * Nstar))
          * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ))
        ≤ Nstar * ((1 + 3 * ρ^3 / (8 * Nstar))
          * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ)) :=
      mul_le_mul_of_nonneg_right hnstar (by nlinarith [hcoef, hzeta0])
    nlinarith [h1, h2]
  -- 常数恒等式
  have hident : (1 + 3 * ρ^3 / (8 * Nstar)) * (8 * Nstar / (3 * ρ^3))^2
      + (1 + 8 * Nstar / (3 * ρ^3)) = (1 + 8 * Nstar / (3 * ρ^3))^2 := by
    field_simp [hρ.ne', hNpos.ne']
    ring
  have hGcoef : (1 + 8 * Nstar / (3 * ρ^3)) * (∑ σ : Fin n,
        CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
      ≤ (1 + 8 * Nstar / (3 * ρ^3)) * (Nstar * maxG2) := by
    have hGcoef0 : 0 ≤ 1 + 8 * Nstar / (3 * ρ^3) := by positivity
    exact mul_le_mul_of_nonneg_left hGsum hGcoef0
  have hfin : h^2 * ((n : ℚ) * ((1 + 3 * ρ^3 / (8 * Nstar))
          * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ))
        + (1 + 8 * Nstar / (3 * ρ^3))
          * (∑ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ)))
      ≤ Nstar * (1 + 8 * Nstar / (3 * ρ^3))^2 * h^2 * maxG2 := by
    have h1 : (n : ℚ) * ((1 + 3 * ρ^3 / (8 * Nstar))
          * CMath.dot (CMath.CellMatrix.zetaδ v δ) (CMath.CellMatrix.zetaδ v δ))
        + (1 + 8 * Nstar / (3 * ρ^3))
          * (∑ σ : Fin n, CMath.dot (CMath.CellMatrix.Gδ v δ σ) (CMath.CellMatrix.Gδ v δ σ))
      ≤ Nstar * ((1 + 3 * ρ^3 / (8 * Nstar)) * ((8 * Nstar / (3 * ρ^3))^2 * maxG2))
        + (1 + 8 * Nstar / (3 * ρ^3)) * (Nstar * maxG2) :=
      add_le_add hnS hGcoef
    have h2 : Nstar * ((1 + 3 * ρ^3 / (8 * Nstar)) * ((8 * Nstar / (3 * ρ^3))^2 * maxG2))
        + (1 + 8 * Nstar / (3 * ρ^3)) * (Nstar * maxG2)
      = Nstar * (1 + 8 * Nstar / (3 * ρ^3))^2 * maxG2 := by
      have h2a : (1 + 3 * ρ^3 / (8 * Nstar)) * ((8 * Nstar / (3 * ρ^3))^2 * maxG2)
          + (1 + 8 * Nstar / (3 * ρ^3)) * maxG2
          = (1 + 8 * Nstar / (3 * ρ^3))^2 * maxG2 := by
        nlinarith [hident, hmaxG0]
      nlinarith [h2a]
    have h3 : h^2 * (Nstar * (1 + 8 * Nstar / (3 * ρ^3))^2 * maxG2)
        = Nstar * (1 + 8 * Nstar / (3 * ρ^3))^2 * h^2 * maxG2 := by
      ring
    have h4 : 0 ≤ h^2 := sq_nonneg h
    nlinarith [h1, h2, h3, h4]
  nlinarith [hsum, hfin]

/-! ## 8. 自检 -/

/-- Step A 恒等式自检：单位正方形、任意 δ，两边逐边相等。 -/
def stepA_pair (σ : Fin 4) : ℚ × ℚ :=
  let v : Fin 4 → CMath.Pt := ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]
  let δ : Fin 4 → ℚ := fun τ => (τ.val : ℚ) + 1
  (δ σ,
    CMath.dot (CMath.edgeVector v σ)
      (CMath.CellMatrix.zetaδ v δ - CMath.CellMatrix.Gδ v δ σ))

-- 期望：每对两个分量完全相等（δ σ 与 dot e (ς − G)）
#eval [stepA_pair 0, stepA_pair 1, stepA_pair 2, stepA_pair 3]

end CMath.Stability

-- 红灯断言：`lake env lean CMath/Stability/Lemma34.lean` 退出 0、主定理无 sorry。
#print axioms CMath.Stability.g_controls_delta
