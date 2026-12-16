/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.PolygonN
import CMath.Geometry.PolygonCell

/-!
# 有限体积格式的梯度构造（无根号约定）

本文件在 `CMath.Geometry.PolygonCell` 的几何地基之上，构造顶点型有限体积格式的
梯度链：单元平均梯度 `g_K`、边修正量 `w_σ`、一致性修正项 `ς_K`，以及逐边重构梯度
`G_{K,σ}`。全部在 ℚ 上进行，遵守本仓的**无根号约定**（不定义边长 `|σ|`，只用
边长平方 `|σ|² = e_σ · e_σ`）。

论文的无根号重写（已数值验证，误差 4.4e-16）：

  `G_{K,σ} = g_K - (w_σ/|σ|²) e_σ + ς_K`，

其中 `w_σ = e_σ · g_K + δ_σ`、`δ_σ = u_σ - u_{σ+1}`、
`ς_K = (1/|K|) ∑_σ (S_σ/|σ|²) w_σ e_σ`、`S_σ = ringArea v σ`。

三个核心命题（均需单元非退化 `area v ≠ 0`）：

* **Prop 2.1** `gK_affine`：仿射函数的重构平均梯度精确等于其梯度 `b`。
* **Eq(11)** `weighted_mean`：`G` 的环面积加权平均回到 `g_K`。
* **Eq(12)** `G_affine`：仿射函数上 `G` 恒等于精确梯度 `b`。
-/

namespace CMath.Scheme

open Matrix
open scoped BigOperators

/-- 边差分 `δ_σ u = u_σ - u_{σ+1}`。 -/
def delta {n : ℕ} (u : Fin n → ℚ) (σ : Fin n) : ℚ := u σ - u (finRotate n σ)

/-- 单元平均梯度 `g_K = -(1/|K|) ∑_σ δ_σ N*_σ`。 -/
def gK {n : ℕ} (v : Fin n → Pt) (u : Fin n → ℚ) : Pt :=
  (CMath.area v)⁻¹ • (-(∑ σ : Fin n, (delta u σ) • CMath.nstar v σ))

/-- 边长平方 `|σ|² = e_σ · e_σ`（无根号）。 -/
def lensq {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : ℚ :=
  CMath.dot (CMath.edgeVector v σ) (CMath.edgeVector v σ)

/-- 辅助量 `w_σ = e_σ · g_K + δ_σ`。 -/
def w {n : ℕ} (v : Fin n → Pt) (u : Fin n → ℚ) (σ : Fin n) : ℚ :=
  CMath.dot (CMath.edgeVector v σ) (gK v u) + delta u σ

/-- 一致性修正项 `ς_K = (1/|K|) ∑_σ (S_σ/|σ|²) w_σ e_σ`。 -/
def zeta {n : ℕ} (v : Fin n → Pt) (u : Fin n → ℚ) : Pt :=
  (CMath.area v)⁻¹ • (∑ σ : Fin n,
    (CMath.ringArea v σ / lensq v σ) • ((w v u σ) • CMath.edgeVector v σ))

/-- 逐边重构梯度 `G_{K,σ} = g_K - (w_σ/|σ|²) e_σ + ς_K`。 -/
def G {n : ℕ} (v : Fin n → Pt) (u : Fin n → ℚ) (σ : Fin n) : Pt :=
  gK v u - (w v u σ / lensq v σ) • CMath.edgeVector v σ + zeta v u

/-- 点积交换。 -/
lemma dot_comm (a b : Pt) : CMath.dot a b = CMath.dot b a := by
  simp only [CMath.dot]
  ring

/-- 仿射函数的边差分 `δ_σ = -b · e_σ`。 -/
lemma delta_affine {n : ℕ} (v : Fin n → Pt) (a : ℚ) (b : Pt) (σ : Fin n) :
    delta (fun τ => a + CMath.dot b (v τ)) σ = -CMath.dot b (CMath.edgeVector v σ) := by
  simp only [delta, CMath.dot, CMath.edgeVector]
  ring

/-- `MmatO_n`（参考点取重心）与 `nstar`/`edgeVector` 逐分量一致。 -/
lemma MmatO_n_bary {n : ℕ} (v : Fin n → Pt) (i j : Fin 2) :
    CMath.MmatO_n v (CMath.barycenter v) i j =
      ∑ σ : Fin n, (CMath.nstar v σ) i * (CMath.edgeVector v σ) j := by
  rfl

/-- 分量恒等式：`∑_σ (N*_σ)_i (e_σ)_j = |K| · (if i = j then 1 else 0)`。 -/
lemma nstar_edge_sum {n : ℕ} (v : Fin n → Pt) (i j : Fin 2) :
    (∑ σ : Fin n, (CMath.nstar v σ) i * (CMath.edgeVector v σ) j)
      = CMath.area v * (if i = j then (1 : ℚ) else 0) := by
  rw [← MmatO_n_bary v i j]
  have h := CMath.fan_weighted_normal_n v (CMath.barycenter v)
  rw [congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M i j) h]
  simp [Matrix.one_apply]
  rfl

/-- 中间引理：`∑_σ (b · e_σ) N*_σ = |K| · b`。 -/
lemma sum_dot_edge_smul_nstar {n : ℕ} (v : Fin n → Pt) (b : Pt) :
    (∑ σ : Fin n, (CMath.dot b (CMath.edgeVector v σ)) • CMath.nstar v σ) = CMath.area v • b := by
  ext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, CMath.dot]
  fin_cases i
  · change (∑ σ : Fin n, (b 0 * (CMath.edgeVector v σ) 0 + b 1 * (CMath.edgeVector v σ) 1)
        * (CMath.nstar v σ) 0) = CMath.area v * b 0
    have hterm : ∀ σ : Fin n, (b 0 * (CMath.edgeVector v σ) 0 + b 1 * (CMath.edgeVector v σ) 1)
        * (CMath.nstar v σ) 0
        = b 0 * ((CMath.nstar v σ) 0 * (CMath.edgeVector v σ) 0)
          + b 1 * ((CMath.nstar v σ) 0 * (CMath.edgeVector v σ) 1) := by
        intro σ
        ring
    rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [nstar_edge_sum v 0 0, nstar_edge_sum v 0 1]
    simp
    ring
  · change (∑ σ : Fin n, (b 0 * (CMath.edgeVector v σ) 0 + b 1 * (CMath.edgeVector v σ) 1)
        * (CMath.nstar v σ) 1) = CMath.area v * b 1
    have hterm : ∀ σ : Fin n, (b 0 * (CMath.edgeVector v σ) 0 + b 1 * (CMath.edgeVector v σ) 1)
        * (CMath.nstar v σ) 1
        = b 0 * ((CMath.nstar v σ) 1 * (CMath.edgeVector v σ) 0)
          + b 1 * ((CMath.nstar v σ) 1 * (CMath.edgeVector v σ) 1) := by
        intro σ
        ring
    rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [nstar_edge_sum v 1 0, nstar_edge_sum v 1 1]
    simp
    ring

/-- 环面积加权 `g_K` 求和：`∑_σ S_σ g_K = |K| g_K`。 -/
lemma sum_ringArea_smul_gK {n : ℕ} (v : Fin n → Pt) (u : Fin n → ℚ) :
    (∑ σ : Fin n, CMath.ringArea v σ • gK v u) = CMath.area v • gK v u := by
  rw [← Finset.sum_smul, CMath.sum_ringArea_eq_area v]

/-- 环面积加权 `ς_K` 求和：`∑_σ S_σ ς_K = |K| ς_K`。 -/
lemma sum_ringArea_smul_zeta {n : ℕ} (v : Fin n → Pt) (u : Fin n → ℚ) :
    (∑ σ : Fin n, CMath.ringArea v σ • zeta v u) = CMath.area v • zeta v u := by
  rw [← Finset.sum_smul, CMath.sum_ringArea_eq_area v]

/-- `|K| ς_K` 展开为 `∑_σ S_σ (w_σ/|σ|²) e_σ`（需 `|K| ≠ 0` 以消去 `|K|⁻¹`）。 -/
lemma area_smul_zeta {n : ℕ} (v : Fin n → Pt) (u : Fin n → ℚ) (harea : CMath.area v ≠ 0) :
    CMath.area v • zeta v u =
      ∑ σ : Fin n, CMath.ringArea v σ • ((w v u σ / lensq v σ) • CMath.edgeVector v σ) := by
  unfold zeta
  rw [smul_smul, mul_inv_cancel₀ harea, one_smul]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [smul_smul, smul_smul]
  apply congrArg (fun c : ℚ => c • CMath.edgeVector v σ)
  ring

/-- **Prop 2.1**：仿射函数的平均梯度精确等于其梯度。 -/
theorem gK_affine {n : ℕ} (v : Fin n → Pt) (a : ℚ) (b : Pt) (harea : CMath.area v ≠ 0) :
    gK v (fun σ => a + CMath.dot b (v σ)) = b := by
  unfold gK
  have hsum : (∑ σ : Fin n, delta (fun τ => a + CMath.dot b (v τ)) σ • CMath.nstar v σ)
      = -((∑ σ : Fin n, (CMath.dot b (CMath.edgeVector v σ)) • CMath.nstar v σ)) := by
    simp_rw [delta_affine v a b]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro σ _
    simp [neg_smul]
  rw [hsum, neg_neg, sum_dot_edge_smul_nstar v b]
  simp [smul_smul, inv_mul_cancel₀ harea]

/-- 仿射函数上 `w_σ = 0`。 -/
lemma w_affine_zero {n : ℕ} (v : Fin n → Pt) (a : ℚ) (b : Pt)
    (harea : CMath.area v ≠ 0) (σ : Fin n) :
    w v (fun τ => a + CMath.dot b (v τ)) σ = 0 := by
  unfold w
  rw [gK_affine v a b harea]
  rw [delta_affine v a b σ]
  rw [dot_comm (CMath.edgeVector v σ) b]
  ring

/-- 仿射函数上 `ς_K = 0`。 -/
lemma zeta_affine_zero {n : ℕ} (v : Fin n → Pt) (a : ℚ) (b : Pt)
    (harea : CMath.area v ≠ 0) :
    zeta v (fun τ => a + CMath.dot b (v τ)) = 0 := by
  unfold zeta
  simp_rw [w_affine_zero v a b harea]
  simp [zero_smul]

/-- 环面积加权恒等式的“乘以 `|K|`”形式：`∑_σ S_σ G_{K,σ} = |K| g_K`。 -/
lemma weighted_mean_scaled {n : ℕ} (v : Fin n → Pt) (u : Fin n → ℚ) (harea : CMath.area v ≠ 0) :
    (∑ σ : Fin n, CMath.ringArea v σ • G v u σ) = CMath.area v • gK v u := by
  have hG : ∀ σ : Fin n, CMath.ringArea v σ • G v u σ
      = CMath.ringArea v σ • gK v u
        - CMath.ringArea v σ • ((w v u σ / lensq v σ) • CMath.edgeVector v σ)
        + CMath.ringArea v σ • zeta v u := by
    intro σ
    simp only [G, smul_add, smul_sub]
  rw [Finset.sum_congr rfl (fun σ _ => hG σ)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_ringArea_smul_gK v u, sum_ringArea_smul_zeta v u]
  rw [area_smul_zeta v u harea]
  abel

/-- **Eq(11)**：`G` 的环面积加权平均回到 `g_K`。 -/
theorem weighted_mean {n : ℕ} (v : Fin n → Pt) (u : Fin n → ℚ) (harea : CMath.area v ≠ 0) :
    (CMath.area v)⁻¹ • (∑ σ : Fin n, CMath.ringArea v σ • G v u σ) = gK v u := by
  rw [weighted_mean_scaled v u harea]
  simp [smul_smul, inv_mul_cancel₀ harea]

/-- **Eq(12)**：仿射函数上 `G_{K,σ}` 恒等于精确梯度 `b`。 -/
theorem G_affine {n : ℕ} (v : Fin n → Pt) (a : ℚ) (b : Pt) (σ : Fin n)
    (harea : CMath.area v ≠ 0) :
    G v (fun τ => a + CMath.dot b (v τ)) σ = b := by
  unfold G
  rw [gK_affine v a b harea]
  rw [w_affine_zero v a b harea σ]
  rw [zeta_affine_zero v a b harea]
  simp [zero_div, zero_smul]

end CMath.Scheme

-- 自检：单位正方形，`u = x` 坐标。
-- `gK` 应为 `![1, 0]`，即分量 0 = 1、分量 1 = 0。
#eval (CMath.Scheme.gK (n := 4) ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]
    (fun σ => (![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] σ) 0)) 0
#eval (CMath.Scheme.gK (n := 4) ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]
    (fun σ => (![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] σ) 0)) 1
