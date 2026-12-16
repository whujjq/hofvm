/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Scheme.Gradients

/-!
# 单元能量、双线性型、单元矩阵与通量精确性（论文 Prop 2.2）

在 `CMath.Scheme.Gradients` 的梯度链之上，构造顶点型有限体积格式的单元能量
（极坐标形式）、双线性型 `B`、单元矩阵 `AK`，并证明对称性 `AK_symm` 与
**Prop 2.2** 的通量精确性 `flux_exact`。

无根号约定：`|σ|² = lensq`，不定义边长；`N*_σ = nstar` 为积分法向。全部在 ℚ 上。

关键设计：`Gδ` 是「以边差分 `δ` 为自变量」的重构梯度（而非 `Gradients.lean` 里以
顶点值 `u` 为自变量的 `G`）。因为 `gK`/`w`/`ζ` 都只依赖 `delta u`，能量作为 `δ` 的
二次型时通量 `F_{K,σ} = ∂E_K/∂δ_σ = -(Λ∇u)·N*_σ` 直接由 `δ` 表达，无需重建顶点值。

主定理 `flux_exact`（Prop 2.2）：仿射 `u`（`δ_σ = -b·e_σ`）与对称 `Λ` 下，
`∑_τ AK[σ][τ] δ_τ = -(Λb)·N*_σ`。
-/

namespace CMath.CellMatrix

open Matrix
open scoped BigOperators

/-- 矩阵-向量乘 `(Λ b)_i = ∑_j Λ_ij b_j`。 -/
def matvec (Λ : Matrix (Fin 2) (Fin 2) ℚ) (b : CMath.Pt) : CMath.Pt :=
  fun i => ∑ j : Fin 2, Λ i j * b j

/-- 标准基向量（δ 空间）：`basis σ τ = if τ = σ then 1 else 0`。 -/
def basis {n : ℕ} (σ : Fin n) : Fin n → ℚ :=
  fun τ => if τ = σ then 1 else 0

/-- δ 自变量下的平均梯度 `g_K = -(1/|K|) ∑_σ δ_σ N*_σ`。 -/
def gKδ {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) : CMath.Pt :=
  (CMath.area v)⁻¹ • (-(∑ σ : Fin n, δ σ • CMath.nstar v σ))

/-- δ 自变量下的辅助量 `w_σ = e_σ · g_K + δ_σ`。 -/
def wδ {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (σ : Fin n) : ℚ :=
  CMath.dot (CMath.edgeVector v σ) (gKδ v δ) + δ σ

/-- δ 自变量下的一致性修正项 `ς_K`。 -/
def zetaδ {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) : CMath.Pt :=
  (CMath.area v)⁻¹ • (∑ σ : Fin n,
    (CMath.ringArea v σ / CMath.Scheme.lensq v σ) • ((wδ v δ σ) • CMath.edgeVector v σ))

/-- δ 自变量下的逐边重构梯度。 -/
def Gδ {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (σ : Fin n) : CMath.Pt :=
  gKδ v δ - (wδ v δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ + zetaδ v δ

/-- 能量双线性型（极坐标）：`B(δ,δ') = ∑_σ S_σ Gδ(δ)ᵀ Λ Gδ(δ')`。 -/
def B {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ) (δ δ' : Fin n → ℚ) : ℚ :=
  ∑ σ : Fin n, CMath.ringArea v σ * CMath.dot (Gδ v δ σ) (matvec Λ (Gδ v δ' σ))

/-- 单元矩阵 `AK[σ][τ] = B(basis σ, basis τ)`。 -/
def AK {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun σ τ => B v Λ (basis σ) (basis τ)

/-! ## 线性性与基底展开 -/

/-- 标量交换：`a • (b • x) = b • (a • x)`（ℚ 标量作用于 Pt）。 -/
lemma smul_comm_scalar (a b : ℚ) (x : CMath.Pt) : a • (b • x) = b • (a • x) := by
  rw [smul_smul, smul_smul, mul_comm]

/-- `∑_σ basis τ σ • f σ = f τ`。 -/
lemma basis_smul_sum {n : ℕ} {α : Type*} [AddCommMonoid α] [Module ℚ α]
    (f : Fin n → α) (τ : Fin n) :
    (∑ σ : Fin n, (basis τ σ) • f σ) = f τ := by
  simp only [basis]
  rw [Finset.sum_eq_single τ (fun b _ hb => by simp [hb]) (fun hnot => (hnot (Finset.mem_univ τ)).elim)]
  simp

/-- 基底在函数空间中的展开（标量逐点）：`∑_τ δ τ * basis τ σ = δ σ`。 -/
lemma basis_sum_apply {n : ℕ} (δ : Fin n → ℚ) (σ : Fin n) :
    δ σ = ∑ τ : Fin n, δ τ * basis τ σ := by
  simp only [basis]
  rw [Finset.sum_eq_single σ (fun b _ hb => by
    rw [ite_eq_right hb.symm]
    simp) (fun hnot => (hnot (Finset.mem_univ σ)).elim)]
  simp

/-- `∑_i (f i) / c = (∑_i f i) / c`（规避 `Finset.sum_div` 的歧义）。 -/
lemma sum_div_const {n : ℕ} (f : Fin n → ℚ) (c : ℚ) :
    (∑ i : Fin n, f i) / c = ∑ i : Fin n, f i / c := by
  rw [div_eq_mul_inv]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [div_eq_mul_inv]

/-- `gKδ` 在基向量上的值：`gKδ v (basis σ) = -(1/|K|) N*_σ`。 -/
lemma gKδ_basis {n : ℕ} (v : Fin n → CMath.Pt) (σ : Fin n) :
    gKδ v (basis σ) = (CMath.area v)⁻¹ • (-(CMath.nstar v σ)) := by
  unfold gKδ
  rw [basis_smul_sum]

/-- `gKδ` 是 δ 的线性函数（基底展开）。 -/
lemma gKδ_basis_sum {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) :
    gKδ v δ = ∑ τ : Fin n, δ τ • gKδ v (basis τ) := by
  simp_rw [gKδ_basis v]
  symm
  calc
    (∑ τ : Fin n, δ τ • ((CMath.area v)⁻¹ • -(CMath.nstar v τ)))
        = ∑ τ : Fin n, (CMath.area v)⁻¹ • (δ τ • -(CMath.nstar v τ)) := by
            refine Finset.sum_congr rfl ?_
            intro τ _
            exact smul_comm_scalar (δ τ) ((CMath.area v)⁻¹) (-(CMath.nstar v τ))
    _ = (CMath.area v)⁻¹ • (∑ τ : Fin n, δ τ • -(CMath.nstar v τ)) := by
            rw [Finset.smul_sum]
    _ = (CMath.area v)⁻¹ • (∑ τ : Fin n, -(δ τ • CMath.nstar v τ)) := by
            rw [Finset.sum_congr rfl (fun τ _ => smul_neg (δ τ) (CMath.nstar v τ))]
    _ = (CMath.area v)⁻¹ • -(∑ τ : Fin n, δ τ • CMath.nstar v τ) := by
            rw [Finset.sum_neg_distrib]
    _ = gKδ v δ := by rfl

/-- 点积对第二个分量的线性。 -/
lemma dot_smul (a : CMath.Pt) (c : ℚ) (b : CMath.Pt) :
    CMath.dot a (c • b) = c * CMath.dot a b := by
  simp only [CMath.dot, Pi.smul_apply, smul_eq_mul]
  ring

lemma dot_add (a b b' : CMath.Pt) : CMath.dot a (b + b') = CMath.dot a b + CMath.dot a b' := by
  simp only [CMath.dot, Pi.add_apply]
  ring

lemma dot_sum {ι : Type*} [Fintype ι] (a : CMath.Pt) (f : ι → CMath.Pt) :
    CMath.dot a (∑ i : ι, f i) = ∑ i : ι, CMath.dot a (f i) := by
  simp only [CMath.dot]
  rw [Finset.sum_apply, Finset.sum_apply]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]

/-- 点积对第一个分量的求和线性。 -/
lemma dot_sum_left {ι : Type*} [Fintype ι] (f : ι → CMath.Pt) (b : CMath.Pt) :
    CMath.dot (∑ i : ι, f i) b = ∑ i : ι, CMath.dot (f i) b := by
  simp only [CMath.dot]
  rw [Finset.sum_apply, Finset.sum_apply]
  rw [Finset.sum_mul, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]

/-- `wδ` 是 δ 的线性函数（基底展开）。 -/
lemma wδ_basis_sum {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (σ' : Fin n) :
    wδ v δ σ' = ∑ τ : Fin n, δ τ • wδ v (basis τ) σ' := by
  unfold wδ
  rw [gKδ_basis_sum v δ]
  rw [dot_sum]
  simp_rw [dot_smul]
  rw [basis_sum_apply δ σ']
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro τ _
  simp only [smul_eq_mul]
  ring

/-- `zetaδ` 是 δ 的线性函数（基底展开）。 -/
lemma zetaδ_basis_sum {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) :
    zetaδ v δ = ∑ τ : Fin n, δ τ • zetaδ v (basis τ) := by
  symm
  unfold zetaδ
  calc
    (∑ τ : Fin n, δ τ • ((CMath.area v)⁻¹ • ((∑ σ : Fin n,
        (CMath.ringArea v σ / CMath.Scheme.lensq v σ) • ((wδ v (basis τ) σ) • CMath.edgeVector v σ)) : CMath.Pt)))
        = (CMath.area v)⁻¹ • (∑ τ : Fin n, δ τ • ((∑ σ : Fin n,
            (CMath.ringArea v σ / CMath.Scheme.lensq v σ) • ((wδ v (basis τ) σ) • CMath.edgeVector v σ)) : CMath.Pt)) := by
            rw [Finset.smul_sum (M := ℚ) (N := CMath.Pt)]
            refine Finset.sum_congr rfl ?_
            intro τ _
            ext i
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
    _ = (CMath.area v)⁻¹ • (∑ τ : Fin n, ∑ σ : Fin n,
            δ τ • ((CMath.ringArea v σ / CMath.Scheme.lensq v σ) • ((wδ v (basis τ) σ) • CMath.edgeVector v σ))) := by
            refine congrArg (fun t => (CMath.area v)⁻¹ • t) ?_
            refine Finset.sum_congr rfl ?_
            intro τ _
            rw [Finset.smul_sum (M := ℚ) (N := CMath.Pt)]
    _ = (CMath.area v)⁻¹ • (∑ σ : Fin n, ∑ τ : Fin n,
            δ τ • ((CMath.ringArea v σ / CMath.Scheme.lensq v σ) • ((wδ v (basis τ) σ) • CMath.edgeVector v σ))) := by
            rw [Finset.sum_comm]
    _ = (CMath.area v)⁻¹ • (∑ σ : Fin n, (CMath.ringArea v σ / CMath.Scheme.lensq v σ) •
            (∑ τ : Fin n, δ τ • (wδ v (basis τ) σ • CMath.edgeVector v σ))) := by
            refine congrArg (fun t => (CMath.area v)⁻¹ • t) ?_
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [Finset.sum_congr rfl (fun τ _ => smul_comm_scalar (δ τ)
              (CMath.ringArea v σ / CMath.Scheme.lensq v σ) (wδ v (basis τ) σ • CMath.edgeVector v σ))]
            rw [Finset.smul_sum]
    _ = (CMath.area v)⁻¹ • (∑ σ : Fin n, (CMath.ringArea v σ / CMath.Scheme.lensq v σ) •
            ((∑ τ : Fin n, δ τ • wδ v (basis τ) σ) • CMath.edgeVector v σ)) := by
            refine congrArg (fun t => (CMath.area v)⁻¹ • t) ?_
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [Finset.sum_smul]
            refine congrArg (fun t => (CMath.ringArea v σ / CMath.Scheme.lensq v σ) • t) ?_
            refine Finset.sum_congr rfl ?_
            intro τ _
            rw [smul_smul]
            simp only [smul_eq_mul]
    _ = (CMath.area v)⁻¹ • (∑ σ : Fin n, (CMath.ringArea v σ / CMath.Scheme.lensq v σ) •
            ((wδ v δ σ) • CMath.edgeVector v σ)) := by
            refine congrArg (fun t => (CMath.area v)⁻¹ • t) ?_
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [wδ_basis_sum v δ σ]

/-- 中间项 `(wδ/lensq) • e` 的基底展开。 -/
lemma wdiv_smul_basis_sum {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (σ' : Fin n) :
    (wδ v δ σ' / CMath.Scheme.lensq v σ') • CMath.edgeVector v σ'
      = ∑ τ : Fin n, δ τ • ((wδ v (basis τ) σ' / CMath.Scheme.lensq v σ') • CMath.edgeVector v σ') := by
  rw [wδ_basis_sum v δ σ']
  rw [sum_div_const (fun τ => δ τ • wδ v (basis τ) σ') (CMath.Scheme.lensq v σ')]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl ?_
  intro τ _
  rw [smul_smul]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- `Gδ` 是 δ 的线性函数（基底展开）。 -/
lemma Gδ_basis_sum {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) (σ' : Fin n) :
    Gδ v δ σ' = ∑ τ : Fin n, δ τ • Gδ v (basis τ) σ' := by
  unfold Gδ
  rw [gKδ_basis_sum v δ, wdiv_smul_basis_sum v δ σ', zetaδ_basis_sum v δ]
  simp_rw [smul_add, smul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-! ## 仿射精确性（δ 版本） -/

/-- 仿射函数的 δ：`δaff σ = -b·e_σ`。 -/
abbrev affineDelta {n : ℕ} (v : Fin n → CMath.Pt) (b : CMath.Pt) : Fin n → ℚ :=
  fun σ => -CMath.dot b (CMath.edgeVector v σ)

/-- 仿射 δ 下 `gKδ = b`。 -/
lemma gKδ_affine {n : ℕ} (v : Fin n → CMath.Pt) (b : CMath.Pt) (harea : CMath.area v ≠ 0) :
    gKδ v (affineDelta v b) = b := by
  unfold gKδ
  have hsum : (∑ σ : Fin n, (affineDelta v b σ) • CMath.nstar v σ)
      = -((∑ σ : Fin n, (CMath.dot b (CMath.edgeVector v σ)) • CMath.nstar v σ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro σ _
    simp only [affineDelta]
    exact neg_smul (CMath.dot b (CMath.edgeVector v σ)) (CMath.nstar v σ)
  rw [hsum]
  rw [neg_neg]
  rw [CMath.Scheme.sum_dot_edge_smul_nstar v b]
  rw [smul_smul, inv_mul_cancel₀ harea, one_smul]

/-- 仿射 δ 下 `wδ = 0`。 -/
lemma wδ_affine_zero {n : ℕ} (v : Fin n → CMath.Pt) (b : CMath.Pt)
    (harea : CMath.area v ≠ 0) (σ : Fin n) :
    wδ v (affineDelta v b) σ = 0 := by
  unfold wδ
  rw [gKδ_affine v b harea]
  simp only [affineDelta]
  rw [CMath.Scheme.dot_comm]
  ring

/-- 仿射 δ 下 `zetaδ = 0`。 -/
lemma zetaδ_affine_zero {n : ℕ} (v : Fin n → CMath.Pt) (b : CMath.Pt)
    (harea : CMath.area v ≠ 0) :
    zetaδ v (affineDelta v b) = 0 := by
  unfold zetaδ
  simp_rw [wδ_affine_zero v b harea]
  simp [zero_smul]

/-- 仿射 δ 下 `Gδ = b`。 -/
lemma Gδ_affine {n : ℕ} (v : Fin n → CMath.Pt) (b : CMath.Pt)
    (harea : CMath.area v ≠ 0) (σ : Fin n) :
    Gδ v (affineDelta v b) σ = b := by
  unfold Gδ
  rw [gKδ_affine v b harea]
  rw [wδ_affine_zero v b harea σ]
  rw [zetaδ_affine_zero v b harea]
  simp [zero_div, zero_smul]

/-! ## 加权平均（δ 版本，Eq 11） -/

lemma sum_ringArea_smul_gKδ {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) :
    (∑ σ : Fin n, CMath.ringArea v σ • gKδ v δ) = CMath.area v • gKδ v δ := by
  rw [← Finset.sum_smul, CMath.sum_ringArea_eq_area v]

lemma sum_ringArea_smul_zetaδ {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ) :
    (∑ σ : Fin n, CMath.ringArea v σ • zetaδ v δ) = CMath.area v • zetaδ v δ := by
  rw [← Finset.sum_smul, CMath.sum_ringArea_eq_area v]

lemma area_smul_zetaδ {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ)
    (harea : CMath.area v ≠ 0) :
    CMath.area v • zetaδ v δ =
      ∑ σ : Fin n, CMath.ringArea v σ • ((wδ v δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ) := by
  unfold zetaδ
  rw [smul_smul, mul_inv_cancel₀ harea, one_smul]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [smul_smul, smul_smul]
  apply congrArg (fun c : ℚ => c • CMath.edgeVector v σ)
  ring

lemma weighted_mean_scaled_δ {n : ℕ} (v : Fin n → CMath.Pt) (δ : Fin n → ℚ)
    (harea : CMath.area v ≠ 0) :
    (∑ σ : Fin n, CMath.ringArea v σ • Gδ v δ σ) = CMath.area v • gKδ v δ := by
  have hG : ∀ σ : Fin n, CMath.ringArea v σ • Gδ v δ σ
      = CMath.ringArea v σ • gKδ v δ
        - CMath.ringArea v σ • ((wδ v δ σ / CMath.Scheme.lensq v σ) • CMath.edgeVector v σ)
        + CMath.ringArea v σ • zetaδ v δ := by
    intro σ
    simp only [Gδ, smul_add, smul_sub]
  rw [Finset.sum_congr rfl (fun σ _ => hG σ)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_ringArea_smul_gKδ v δ, sum_ringArea_smul_zetaδ v δ]
  rw [area_smul_zetaδ v δ harea]
  abel

/-- 关键加权恒等式：`∑_σ' S_σ' Gδ(basis σ) σ' = -N*_σ`。 -/
lemma Gδ_basis_weighted {n : ℕ} (v : Fin n → CMath.Pt) (σ : Fin n)
    (harea : CMath.area v ≠ 0) :
    (∑ σ' : Fin n, CMath.ringArea v σ' • Gδ v (basis σ) σ') = -CMath.nstar v σ := by
  rw [weighted_mean_scaled_δ v (basis σ) harea]
  rw [gKδ_basis v σ]
  rw [smul_smul, mul_inv_cancel₀ harea, one_smul]

/-! ## 点积 / 矩阵线性辅助引理 -/

lemma matvec_smul (Λ : Matrix (Fin 2) (Fin 2) ℚ) (c : ℚ) (b : CMath.Pt) :
    matvec Λ (c • b) = c • matvec Λ b := by
  ext i
  simp only [matvec, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma matvec_sum {ι : Type*} [Fintype ι] (Λ : Matrix (Fin 2) (Fin 2) ℚ) (f : ι → CMath.Pt) :
    matvec Λ (∑ i : ι, f i) = ∑ i : ι, matvec Λ (f i) := by
  ext k
  simp only [matvec, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.mul_sum]

/-- 点积对第一个分量的线性（smul 版本）。 -/
lemma dot_smul_left (c : ℚ) (a b : CMath.Pt) : CMath.dot (c • a) b = c * CMath.dot a b := by
  simp only [CMath.dot, Pi.smul_apply, smul_eq_mul]
  ring

lemma dot_neg_left (a b : CMath.Pt) : CMath.dot (-a) b = -CMath.dot a b := by
  simp only [CMath.dot, Pi.neg_apply]
  ring

/-- `dot a (matvec Λ b) = dot b (matvec Λᵀ a)`（伴随对偶）。 -/
lemma dot_matvec_comm (Λ : Matrix (Fin 2) (Fin 2) ℚ) (a b : CMath.Pt) :
    CMath.dot a (matvec Λ b) = CMath.dot b (matvec Λᵀ a) := by
  simp only [CMath.dot, matvec, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

/-- Λ 对称时 `dot a (matvec Λ b) = dot b (matvec Λ a)`。 -/
lemma dot_matvec_symm (Λ : Matrix (Fin 2) (Fin 2) ℚ) (hΛ : Λ = Λᵀ) (a b : CMath.Pt) :
    CMath.dot a (matvec Λ b) = CMath.dot b (matvec Λ a) := by
  rw [dot_matvec_comm]
  rw [← hΛ]

/-! ## 通量收缩引理与主定理 -/

/-- `AK` 对 δ 的收缩：`∑_τ AK[σ][τ] δ_τ = B(basis σ, δ)`。 -/
lemma flux_contract {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (σ : Fin n) (δ : Fin n → ℚ) :
    (∑ τ : Fin n, AK v Λ σ τ * δ τ)
      = ∑ σ' : Fin n, CMath.ringArea v σ' * CMath.dot (Gδ v (basis σ) σ') (matvec Λ (Gδ v δ σ')) := by
  unfold AK B
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ σ' : Fin n, ∑ τ : Fin n,
        (CMath.ringArea v σ' * CMath.dot (Gδ v (basis σ) σ') (matvec Λ (Gδ v (basis τ) σ'))) * δ τ)
        = ∑ σ' : Fin n, CMath.ringArea v σ' *
            CMath.dot (Gδ v (basis σ) σ') (matvec Λ (∑ τ : Fin n, δ τ • Gδ v (basis τ) σ')) := by
            refine Finset.sum_congr rfl ?_
            intro σ' _
            rw [matvec_sum]
            rw [dot_sum]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro τ _
            rw [matvec_smul, dot_smul]
            ring
    _ = ∑ σ' : Fin n, CMath.ringArea v σ' * CMath.dot (Gδ v (basis σ) σ') (matvec Λ (Gδ v δ σ')) := by
            refine Finset.sum_congr rfl ?_
            intro σ' _
            rw [Gδ_basis_sum v δ σ']

/-- **Prop 2.2**：仿射函数上单元矩阵收缩给出精确通量 `-(Λb)·N*_σ`。 -/
theorem flux_exact {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (a : ℚ) (b : CMath.Pt) (_hΛsym : Λ = Λᵀ) (harea : CMath.area v ≠ 0) (σ : Fin n) :
    (∑ τ : Fin n, AK v Λ σ τ * CMath.Scheme.delta (fun ρ => a + CMath.dot b (v ρ)) τ)
      = -CMath.dot (matvec Λ b) (CMath.nstar v σ) := by
  simp_rw [CMath.Scheme.delta_affine v a b]
  rw [flux_contract v Λ σ (affineDelta v b)]
  calc
    (∑ σ' : Fin n, CMath.ringArea v σ' * CMath.dot (Gδ v (basis σ) σ') (matvec Λ (Gδ v (affineDelta v b) σ')))
        = ∑ σ' : Fin n, CMath.ringArea v σ' * CMath.dot (Gδ v (basis σ) σ') (matvec Λ b) := by
            simp_rw [Gδ_affine v b harea]
    _ = CMath.dot (∑ σ' : Fin n, CMath.ringArea v σ' • Gδ v (basis σ) σ') (matvec Λ b) := by
            rw [dot_sum_left]
            refine Finset.sum_congr rfl ?_
            intro σ' _
            rw [← dot_smul_left]
    _ = CMath.dot (-(CMath.nstar v σ)) (matvec Λ b) := by
            rw [Gδ_basis_weighted v σ harea]
    _ = -CMath.dot (CMath.nstar v σ) (matvec Λ b) := by
            rw [dot_neg_left]
    _ = -CMath.dot (matvec Λ b) (CMath.nstar v σ) := by
            rw [CMath.Scheme.dot_comm]

/-- **单元矩阵对称**（需 Λ 对称）。 -/
theorem AK_symm {n : ℕ} (v : Fin n → CMath.Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (hΛ : Λ = Λᵀ) : AK v Λ = (AK v Λ)ᵀ := by
  ext σ τ
  simp only [AK, B, Matrix.transpose_apply]
  refine Finset.sum_congr rfl ?_
  intro σ' _
  rw [dot_matvec_symm Λ hΛ]

end CMath.CellMatrix

-- 红灯断言：主定理无 sorry，axioms 干净。
#print axioms CMath.CellMatrix.flux_exact
#print axioms CMath.CellMatrix.AK_symm

-- 自检：单位正方形，Λ = I，仿射 u = x 坐标（b = (1,0)）。
-- 面积 = 1；flux σ=0 应 = -(1,0)·N*_0 = -1/2；σ=1 应 = 0。
#eval (CMath.area ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]])
#eval (∑ τ : Fin 4, CMath.CellMatrix.AK (n := 4) ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]
    (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 τ *
    CMath.Scheme.delta (fun ρ => CMath.dot (![(1 : ℚ), 0]) (![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] ρ)) τ)
#eval (-CMath.dot (CMath.CellMatrix.matvec (1 : Matrix (Fin 2) (Fin 2) ℚ) (![(1 : ℚ), 0]))
    (CMath.nstar ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] 0))
#eval (∑ τ : Fin 4, CMath.CellMatrix.AK (n := 4) ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]
    (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 τ *
    CMath.Scheme.delta (fun ρ => CMath.dot (![(1 : ℚ), 0]) (![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] ρ)) τ)
#eval (-CMath.dot (CMath.CellMatrix.matvec (1 : Matrix (Fin 2) (Fin 2) ℚ) (![(1 : ℚ), 0]))
    (CMath.nstar ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] 1))
