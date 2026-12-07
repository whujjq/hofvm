/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.EliminatedLinearity
import HOFVM.AverageLeftInverse
import HOFVM.InfSupStability

/-!
# 路线 A 主链实例化（Gemini §8.2）

* `lsRecoveryMatrix`：把每胞最小二乘左逆嵌入全局单元平均向量，直接作为消元恢复块；
* `DirectedFace`：每个物理面携带两侧单元、几何和共享端点反向证明；
* `physicalFlux_antisym`：由 `integratedSipgFlux_conservation` 直接给出面反对称；
* `physical_global_mass_telescope`：具体物理网格上的全局质量望远镜。
-/

namespace HOFVM

open CMath Matrix

variable {C N : ℕ}

/-- patch 坐标到全局 DOF 的嵌入矩阵。 -/
def patchEmbed (p : Fin C → Fin M → Fin N) (K : Fin C) : Matrix (Fin M) (Fin N) ℚ :=
  fun i j => if j = p K i then 1 else 0

/-- patch 嵌入对全局向量的作用就是读取 patch 数据。 -/
theorem patchEmbed_mulVec (p : Fin C → Fin M → Fin N) (K : Fin C) (u : Fin N → ℚ) (i : Fin M) :
    (patchEmbed p K *ᵥ u) i = u (p K i) := by
  classical
  simp [patchEmbed, Matrix.mulVec, dotProduct]

/-- 每胞最小二乘左逆嵌入为全局恢复块。 -/
noncomputable def lsRecoveryMatrix (A : Fin C → Matrix (Fin M) (Fin 6) ℚ)
    (p : Fin C → Fin M → Fin N) (K : Fin C) : Matrix (Fin 6) (Fin N) ℚ :=
  lsLeftInverse (A K) * patchEmbed p K

/-- 全局恢复块作用 = `lsLeftInverse` 作用于该胞 patch 采样。 -/
theorem lsRecoveryMatrix_mulVec (A : Fin C → Matrix (Fin M) (Fin 6) ℚ)
    (p : Fin C → Fin M → Fin N) (K : Fin C) (u : Fin N → ℚ) :
    lsRecoveryMatrix A p K *ᵥ u = lsLeftInverse (A K) *ᵥ (fun i => u (p K i)) := by
  unfold lsRecoveryMatrix
  rw [← Matrix.mulVec_mulVec]
  apply congrArg (fun x => lsLeftInverse (A K) *ᵥ x)
  funext i
  exact patchEmbed_mulVec p K u i

/-- 消元恢复矩就是 `lsLeftInverse` 恢复出的 Taylor 内部矩。 -/
theorem elimMom_lsRecoveryMatrix (A : Fin C → Matrix (Fin M) (Fin 6) ℚ)
    (p : Fin C → Fin M → Fin N) (K : Fin C) (u : Fin N → ℚ) :
    elimMom (lsRecoveryMatrix A p) u K =
      p2CellMom (lsLeftInverse (A K) *ᵥ (fun i => u (p K i))) := by
  rw [elimMom, lsRecoveryMatrix_mulVec]
  rfl

/-! ## 带共享边证明的物理面网格 -/

/-- 每个物理面都携带两侧单元、几何和共享端点反向证明。 -/
structure DirectedFace (C n k : ℕ) where
  left : Fin C
  right : Fin C
  v : Fin n → Pt
  w : Fin k → Pt
  σ : Fin n
  τ : Fin k
  hstart : w τ = v (finRotate n σ)
  hend : w (finRotate k τ) = v σ

/-- 同一物理面的反向视图。 -/
def DirectedFace.reverse {C n k : ℕ} (f : DirectedFace C n k) : DirectedFace C k n where
  left := f.right
  right := f.left
  v := f.w
  w := f.v
  σ := f.τ
  τ := f.σ
  hstart := f.hend.symm
  hend := f.hstart.symm

/-- 物理面的消元通量。 -/
def physicalFlux {C n k : ℕ} (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ)
    (f : DirectedFace C n k) : ℚ :=
  elimIntegratedFlux η Λ f.v f.σ f.w f.τ R u f.left f.right

/-- 面反对称直接由 `integratedSipgFlux_conservation` 给出。 -/
theorem physicalFlux_antisym {C n k : ℕ} (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ) (f : DirectedFace C n k) :
    physicalFlux η Λ R u f + physicalFlux η Λ R u f.reverse = 0 := by
  unfold physicalFlux DirectedFace.reverse elimIntegratedFlux
  exact integratedSipgFlux_conservation η _ _ Λ f.v f.σ f.w f.τ f.hstart f.hend

/-- 按单元聚合的物理面通量。 -/
def physicalCellInternal {C M n k : ℕ} (faces : Fin M → DirectedFace C n k)
    (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ) (K : Fin C) : ℚ :=
  ∑ f : Fin M, ((if (faces f).left = K then physicalFlux η Λ R u (faces f) else 0)
    + (if (faces f).right = K then physicalFlux η Λ R u (faces f).reverse else 0))

/-- 物理网格重索引：按单元求和 = 按面求两侧通量。 -/
theorem physical_reindex {C M n k : ℕ} (faces : Fin M → DirectedFace C n k)
    (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ) :
    (∑ K : Fin C, physicalCellInternal faces η Λ R u K) =
      ∑ f : Fin M, (physicalFlux η Λ R u (faces f) + physicalFlux η Λ R u (faces f).reverse) := by
  classical
  simp only [physicalCellInternal, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    simp
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    simp

/-- **路线 A 的全局质量望远镜**：每个物理面的反对称由共享边证明保证。 -/
theorem physical_global_mass_telescope {C M n k : ℕ} (faces : Fin M → DirectedFace C n k)
    (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ) (u : Fin N → ℚ) (cellSource : Fin C → ℚ) :
    (∑ K : Fin C, (physicalCellInternal faces η Λ R u K - cellSource K)) =
      -(∑ K : Fin C, cellSource K) := by
  have hint : (∑ K : Fin C, physicalCellInternal faces η Λ R u K) = 0 := by
    rw [physical_reindex]
    apply Finset.sum_eq_zero
    intro f _
    exact physicalFlux_antisym η Λ R u (faces f)
  rw [Finset.sum_sub_distrib, hint]
  ring

/-- 路线 A 的实际矩阵—通量一致性：具体 `LinearFlux` 实例，而非抽象假设。 -/
theorem routeA_assembledMatrix_mulVec {C N : ℕ} (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (R : Fin C → Matrix (Fin 6) (Fin N) ℚ)
    (nbr : Fin C → Finset (Fin C)) (u : Fin N → ℚ) (K : Fin C) :
    (assembledMatrix (elimIntegratedFlux η Λ v σ w τ R) nbr).mulVec u K =
      assembledRow (elimIntegratedFlux η Λ v σ w τ R) nbr u K := by
  exact assembledMatrix_mulVec _ _ (elimIntegratedFlux_linear η Λ v σ w τ R) u K

/-- 路线 A 的直接 inf-sup 误差界：实际消元矩阵 + 负范数一致性。 -/
theorem routeA_error_bound_of_inf_sup_inverse {C : ℕ}
    (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : EuclideanSpace ℝ (Fin C)) (hh : A *ᵥ u_h = rhs)
    (hA : IsUnit A.det) (Ccons h : ℝ) (hC : 0 ≤ Ccons) (hh0 : 0 ≤ h)
    (hcons : DualConsistencyBound A uExact rhs Ccons h) :
    ‖uExact - u_h‖ ≤ ‖toEuclideanCLM (A⁻¹ᵀ)‖ * (Ccons * h ^ 2) := by
  exact error_bound_of_inf_sup_inverse A uExact u_h rhs hh hA Ccons h hC hh0 hcons

end HOFVM

#print axioms HOFVM.lsRecoveryMatrix_mulVec
#print axioms HOFVM.elimMom_lsRecoveryMatrix
#print axioms HOFVM.physicalFlux_antisym
#print axioms HOFVM.physical_reindex
#print axioms HOFVM.physical_global_mass_telescope
#print axioms HOFVM.routeA_assembledMatrix_mulVec
#print axioms HOFVM.routeA_error_bound_of_inf_sup_inverse
