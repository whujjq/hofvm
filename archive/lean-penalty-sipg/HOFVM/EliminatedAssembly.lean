/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.IntegratedFlux

/-!
# 恢复消元后的装配、稀疏性与全局守恒（L1.4）

恢复矩阵 `R K : Matrix (Fin 6) (Fin N) ℚ` 把全局单元平均 `u` 映到 K 的六个
Taylor 系数。本文件证明：

* `elimMom` 只读取 `patch K`；
* 消元通量 `F ∘ C` 只读取两侧 patch；
* 装配行只读取 `rowSupport`，支撑集之外的矩阵元素为零；
* 内部面通量望远镜和为零，全局内部质量残差因此消失，边界项单独保留。
-/

namespace HOFVM

open CMath Matrix

variable {C N : ℕ}

/-- 消元恢复：`d_K = C_K u`。 -/
def elimMom (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ) (K : Fin C) : CellMom :=
  let d := R K *ᵥ u
  ⟨d 0, ![d 1, d 2], ⟨d 3, d 4, d 5⟩⟩

/-- 第 K 个恢复块只读取 `patch K`。 -/
def RowLocal (R : Fin C → Matrix (Fin 6) (Fin N) ℚ)
    (patch : Fin C → Finset (Fin N)) (K : Fin C) : Prop :=
  ∀ i j, j ∉ patch K → (R K) i j = 0

/-- 两个全局向量在集合 `S` 上一致。 -/
def AgreeOn (u u' : Fin N → ℚ) (S : Finset (Fin N)) : Prop :=
  ∀ j ∈ S, u j = u' j

/-- 恢复只读取本 patch：patch 外数据可以任意改变而不影响 `d_K`。 -/
theorem elimMom_eq_of_agreeOn (R : Fin C → Matrix (Fin 6) (Fin N) ℚ)
    (patch : Fin C → Finset (Fin N)) (K : Fin C) (hR : RowLocal R patch K)
    (u u' : Fin N → ℚ) (h : AgreeOn u u' (patch K)) :
    elimMom R u K = elimMom R u' K := by
  have hmul : R K *ᵥ u = R K *ᵥ u' := by
    funext i
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ patch K
    · change R K i j * u j = R K i j * u' j
      rw [h j hj]
    · change R K i j * u j = R K i j * u' j
      rw [hR i j hj, zero_mul, zero_mul]
  unfold elimMom
  rw [hmul]

/-- 消元后的积分通量：先恢复两侧矩，再计算真实单值通量。 -/
def elimIntegratedFlux (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ) (K L : Fin C) : ℚ :=
  integratedSipgFlux η (elimMom R u K) (elimMom R u L) Λ v σ w τ

/-- 消元通量只读取两个相关 patch 的并集。 -/
theorem elimIntegratedFlux_eq_of_agreeOn (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (patch : Fin C → Finset (Fin N))
    (K L : Fin C) (hK : RowLocal R patch K) (hL : RowLocal R patch L)
    (u u' : Fin N → ℚ) (hKu : AgreeOn u u' (patch K)) (hLu : AgreeOn u u' (patch L)) :
    elimIntegratedFlux η Λ v σ w τ R u K L = elimIntegratedFlux η Λ v σ w τ R u' K L := by
  unfold elimIntegratedFlux
  rw [elimMom_eq_of_agreeOn R patch K hK u u' hKu,
    elimMom_eq_of_agreeOn R patch L hL u u' hLu]

/-! ## 装配行支撑与稀疏性 -/

/-- 一个只依赖两侧 patch 的抽象面通量接口。 -/
def LocalFlux (R : Fin C → Matrix (Fin 6) (Fin N) ℚ)
    (F : (Fin N → ℚ) → Fin C → Fin C → ℚ) (patch : Fin C → Finset (Fin N)) : Prop :=
  ∀ K L, RowLocal R patch K → RowLocal R patch L →
    ∀ u u', AgreeOn u u' (patch K) → AgreeOn u u' (patch L) → F u K L = F u' K L

/-- 消元积分通量满足局部通量接口。 -/
theorem elimIntegratedFlux_local (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (patch : Fin C → Finset (Fin N)) :
    LocalFlux R (elimIntegratedFlux η Λ v σ w τ R) patch := by
  intro K L hK hL u u' hKu hLu
  exact elimIntegratedFlux_eq_of_agreeOn η Λ v σ w τ R patch K L hK hL u u' hKu hLu

/-- 装配行的支撑：本 patch 加所有邻胞 patch。 -/
def rowSupport (patch : Fin C → Finset (Fin N)) (nbr : Fin C → Finset (Fin C))
    (K : Fin C) : Finset (Fin N) :=
  patch K ∪ (nbr K).biUnion patch

/-- 按单元装配的一行通量和。 -/
def assembledRow (F : (Fin N → ℚ) → Fin C → Fin C → ℚ)
    (nbr : Fin C → Finset (Fin C)) (u : Fin N → ℚ) (K : Fin C) : ℚ :=
  ∑ L ∈ nbr K, F u K L

/-- 装配行只读取 `rowSupport`。 -/
theorem assembledRow_eq_of_agreeOn (R : Fin C → Matrix (Fin 6) (Fin N) ℚ)
    (F : (Fin N → ℚ) → Fin C → Fin C → ℚ) (patch : Fin C → Finset (Fin N))
    (nbr : Fin C → Finset (Fin C)) (hF : LocalFlux R F patch)
    (K : Fin C) (hRK : RowLocal R patch K)
    (hRnbr : ∀ L ∈ nbr K, RowLocal R patch L)
    (u u' : Fin N → ℚ) (h : AgreeOn u u' (rowSupport patch nbr K)) :
    assembledRow F nbr u K = assembledRow F nbr u' K := by
  unfold assembledRow
  apply Finset.sum_congr rfl
  intro L hL
  apply hF K L hRK (hRnbr L hL) u u'
  · intro j hj
    exact h j (Finset.mem_union_left _ hj)
  · intro j hj
    exact h j (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨L, hL, hj⟩))

/-- 装配矩阵元素：用单位向量探测第 `j` 列。 -/
def assemblyCoefficient (F : (Fin N → ℚ) → Fin C → Fin C → ℚ)
    (nbr : Fin C → Finset (Fin C)) (K : Fin C) (j : Fin N) : ℚ :=
  ∑ L ∈ nbr K, F (Pi.single j 1) K L

/-- 支撑集之外的矩阵元素严格为零。 -/
theorem assemblyCoefficient_zero_of_not_mem (R : Fin C → Matrix (Fin 6) (Fin N) ℚ)
    (F : (Fin N → ℚ) → Fin C → Fin C → ℚ) (patch : Fin C → Finset (Fin N))
    (nbr : Fin C → Finset (Fin C)) (hF : LocalFlux R F patch)
    (hzero : ∀ K L, F 0 K L = 0) (K : Fin C) (hRK : RowLocal R patch K)
    (hRnbr : ∀ L ∈ nbr K, RowLocal R patch L) (j : Fin N)
    (hj : j ∉ rowSupport patch nbr K) : assemblyCoefficient F nbr K j = 0 := by
  unfold assemblyCoefficient
  apply Finset.sum_eq_zero
  intro L hL
  have hKpatch : j ∉ patch K := fun hmem => hj (Finset.mem_union_left _ hmem)
  have hLpatch : j ∉ patch L := fun hmem =>
    hj (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨L, hL, hmem⟩))
  have hagreeK : AgreeOn (Pi.single j 1) 0 (patch K) := by
    intro i hi
    have hij : i ≠ j := by
      intro heq
      subst i
      exact hKpatch hi
    simp [Pi.single_apply, hij]
  have hagreeL : AgreeOn (Pi.single j 1) 0 (patch L) := by
    intro i hi
    have hij : i ≠ j := by
      intro heq
      subst i
      exact hLpatch hi
    simp [Pi.single_apply, hij]
  rw [hF K L hRK (hRnbr L hL) (Pi.single j 1) 0 hagreeK hagreeL]
  exact hzero K L

/-! ## 内部面望远镜与全局质量 -/

/-- 无向内部面的成对通量反对称 ⇒ 两侧通量和为零。 -/
theorem face_pair_sum_zero {M : ℕ} (F : Fin M → ℚ × ℚ)
    (h : ∀ σ, (F σ).1 + (F σ).2 = 0) :
    (∑ σ : Fin M, (F σ).1) + (∑ σ : Fin M, (F σ).2) = 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro σ _
  exact h σ

/-- 按单元求和重索引为按无向面求和后，内部面望远镜抵消。
    因而全局质量方程只剩源项和显式边界残差；局部平衡与全局质量没有混为同一式。 -/
theorem global_mass_telescope {C M : ℕ}
    (cellInternal cellSource : Fin C → ℚ) (facePair : Fin M → ℚ)
    (hreindex : (∑ K : Fin C, cellInternal K) = ∑ σ : Fin M, facePair σ)
    (hzero : ∀ σ, facePair σ = 0) :
    (∑ K : Fin C, (cellInternal K - cellSource K)) = -(∑ K : Fin C, cellSource K) := by
  have hint : (∑ K : Fin C, cellInternal K) = 0 := by
    rw [hreindex]
    apply Finset.sum_eq_zero
    intro σ _
    exact hzero σ
  rw [Finset.sum_sub_distrib, hint]
  ring

/-- 通用推论：若内部通量和为零，则全局质量残差等于显式边界残差。 -/
theorem global_mass_eq_boundary {C M : ℕ}
    (cellInternal cellSource : Fin C → ℚ) (facePair : Fin M → ℚ)
    (hreindex : (∑ K : Fin C, cellInternal K) = ∑ σ : Fin M, facePair σ)
    (hzero : ∀ σ, facePair σ = 0) (boundaryResidual : ℚ) :
    (∑ K : Fin C, (cellInternal K - cellSource K)) + boundaryResidual =
      -(∑ K : Fin C, cellSource K) + boundaryResidual := by
  rw [global_mass_telescope cellInternal cellSource facePair hreindex hzero]

/-- 有向面网格中，单元 K 的内部通量和（按面—胞关联显式定义）。 -/
def directedCellInternal {C M : ℕ} (left right : Fin M → Fin C)
    (F : Fin C → Fin C → ℚ) (K : Fin C) : ℚ :=
  ∑ σ : Fin M, ((if left σ = K then F (left σ) (right σ) else 0)
    + (if right σ = K then F (right σ) (left σ) else 0))

/-- 具体网格的求和重索引：按单元求和 = 按无向面成对求和。 -/
theorem directed_reindex {C M : ℕ} (left right : Fin M → Fin C)
    (F : Fin C → Fin C → ℚ) :
    (∑ K : Fin C, directedCellInternal left right F K) =
      ∑ σ : Fin M, (F (left σ) (right σ) + F (right σ) (left σ)) := by
  classical
  simp only [directedCellInternal, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    simp
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    simp

/-- 具体有向面网格上的全局望远镜：内部面严格反对称 ⇒ 内部质量残差消失。 -/
theorem global_mass_telescope_directed {C M : ℕ}
    (left right : Fin M → Fin C) (F : Fin C → Fin C → ℚ)
    (cellSource : Fin C → ℚ)
    (hanti : ∀ σ, F (left σ) (right σ) + F (right σ) (left σ) = 0) :
    (∑ K : Fin C, (directedCellInternal left right F K - cellSource K)) =
      -(∑ K : Fin C, cellSource K) := by
  apply global_mass_telescope
  · exact directed_reindex left right F
  · exact hanti

end HOFVM

#print axioms HOFVM.elimMom_eq_of_agreeOn
#print axioms HOFVM.elimIntegratedFlux_local
#print axioms HOFVM.assembledRow_eq_of_agreeOn
#print axioms HOFVM.assemblyCoefficient_zero_of_not_mem
#print axioms HOFVM.face_pair_sum_zero
#print axioms HOFVM.global_mass_telescope
#print axioms HOFVM.directed_reindex
#print axioms HOFVM.global_mass_telescope_directed
