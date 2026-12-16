/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.ConsistencyDefect
import Mathlib.Algebra.Order.Group.Abs

/-!
# 通量缺陷的可加分解与一致性收口（L1.5）

把一般数据 `dK/dL` 分解为「二次 Taylor 部分 + 残余部分」。由于
`integratedSipgFlux` 对数据线性、且二次部分缺陷为零
（`quadratic_fluxDefect_zero`），一般缺陷严格等于残余部分的缺陷：

    defect(quad + rem) = defect(quad) + defect(rem) = defect(rem).

这把 `DualConsistencyBound` 的证明收口为**唯一待估目标**：
残余数据（0/1/2 阶 Taylor 矩为零的三次以上部分）的通量缺陷界。
-/

namespace HOFVM

open CMath

/-- `CellMom` 分量加法。 -/
def CellMom.add (a b : CellMom) : CellMom :=
  ⟨a.u + b.u, a.m + b.m, ⟨a.H.hxx + b.H.hxx, a.H.hxy + b.H.hxy, a.H.hyy + b.H.hyy⟩⟩

instance : Add CellMom := ⟨CellMom.add⟩

@[simp] theorem CellMom.add_u (a b : CellMom) : (a + b).u = a.u + b.u := rfl
@[simp] theorem CellMom.add_m (a b : CellMom) : (a + b).m = a.m + b.m := rfl
@[simp] theorem CellMom.add_H (a b : CellMom) :
    (a + b).H = ⟨a.H.hxx + b.H.hxx, a.H.hxy + b.H.hxy, a.H.hyy + b.H.hyy⟩ := rfl

/-- 梯度对数据线性。 -/
theorem gradAvg_add (a b : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    gradAvg (a + b) v x = gradAvg a v x + gradAvg b v x := by
  simp only [gradAvg, CellMom.add_u, CellMom.add_m, CellMom.add_H]
  funext i
  fin_cases i <;>
    simp only [Pi.add_apply, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> ring

/-- 重构对数据线性（平均保持常数项同样线性）。 -/
theorem reconstructAvg_add (a b : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    reconstructAvg (a + b) v x = reconstructAvg a v x + reconstructAvg b v x := by
  simp only [reconstructAvg, CellMom.add_u, CellMom.add_m, CellMom.add_H,
    Pi.add_apply]
  ring

/-- 单值通量对两侧数据联合线性。 -/
theorem integratedSipgFlux_add (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dK' dL dL' : CellMom) :
    integratedSipgFlux η (dK + dK') (dL + dL') Λ v σ w τ =
      integratedSipgFlux η dK dL Λ v σ w τ
        + integratedSipgFlux η dK' dL' Λ v σ w τ := by
  unfold integratedSipgFlux
  rw [gradAvg_add, gradAvg_add, reconstructAvg_add, reconstructAvg_add]
  simp only [dot, Pi.add_apply, Pi.div_apply, Pi.neg_apply,
    CMath.CellMatrix.matvec, Fin.sum_univ_two, Pi.ofNat_apply]
  ring

/-- 一般数据的物理通量缺陷。 -/
def physicalFluxDefect (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dL : CellMom) (g : Pt) : ℚ :=
  integratedSipgFlux η dK dL Λ v σ w τ
    - exactPhysicalFlux Λ g (integratedNormal v σ)

/-- 精确物理通量对真实梯度线性。 -/
theorem exactPhysicalFlux_add (Λ : Matrix (Fin 2) (Fin 2) ℚ) (g g' : Pt) (N : Pt) :
    exactPhysicalFlux Λ (g + g') N =
      exactPhysicalFlux Λ g N + exactPhysicalFlux Λ g' N := by
  unfold exactPhysicalFlux
  simp only [dot, CMath.CellMatrix.matvec, Pi.add_apply,
    Fin.sum_univ_two, Pi.ofNat_apply]
  ring

/-- **缺陷可加**：数据与真实梯度同向分解时，缺陷同步分解。 -/
theorem physicalFluxDefect_add (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dK' dL dL' : CellMom) (g g' : Pt) :
    physicalFluxDefect η Λ v σ w τ (dK + dK') (dL + dL') (g + g') =
      physicalFluxDefect η Λ v σ w τ dK dL g
        + physicalFluxDefect η Λ v σ w τ dK' dL' g' := by
  unfold physicalFluxDefect
  rw [integratedSipgFlux_add, exactPhysicalFlux_add]
  ring

/-- **二次部分缺陷为零 ⇒ 一般缺陷 = 残余缺陷**：一致性分析的收口定理。 -/
theorem defect_eq_remainder (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (c : ℚ) (g : Pt) (H : HessMom)
    (dK dL : CellMom) (gRem : Pt)
    (hAv : area v ≠ 0) (hAw : area w ≠ 0)
    (hm : cellMid w τ = cellMid v σ) :
    physicalFluxDefect η Λ v σ w τ
      (quadDataAvg c g H v + dK) (quadDataAvg c g H w + dL)
      (quadGrad g H (cellMid v σ) + gRem) =
      physicalFluxDefect η Λ v σ w τ dK dL gRem := by
  rw [physicalFluxDefect_add]
  have hzero : physicalFluxDefect η Λ v σ w τ
      (quadDataAvg c g H v) (quadDataAvg c g H w) (quadGrad g H (cellMid v σ)) = 0 := by
    unfold physicalFluxDefect
    rw [quadratic_fluxDefect_zero c g H Λ η v σ w τ hm hAv hAw]
  rw [hzero, zero_add]

/-- **待估目标（分析层）**：残余数据的缺陷界。残余数据对 0/1/2 阶 Taylor 矩为零
    （即 `u/m/H` 均来自三次以上余项），目标是

    |defect(rem)| ≤ C · h² · L，其中 L 为面长尺度（ℝ 层取 L=|σ|）。

    这正是 `DualConsistencyBound` 的逐面来源；其证明需要 Taylor 余项控制
    （Bramble–Hilton 型），属 ℝ 分析层，尚未完成。 -/
def RemainderDefectBound {n k : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin k → Pt) (τ : Fin k) (dK dL : CellMom) (gRem : Pt)
    (C h L : ℚ) : Prop :=
  ∀ η : ℚ, ∀ Λ : Matrix (Fin 2) (Fin 2) ℚ,
    |physicalFluxDefect η Λ v σ w τ dK dL gRem| ≤ C * h ^ 2 * L

/-! ## 缺陷的两部分拆分与收口（梯度部分 + 跳跃部分） -/

/-- ℚ 层绝对值和范数（无根号约定）：`|p_0| + |p_1|`。 -/
def absNorm (p : Pt) : ℚ := |p 0| + |p 1|

/-- 绝对值和范数控制点积。 -/
theorem abs_dot_le (a b : Pt) : |dot a b| ≤ absNorm a * absNorm b := by
  unfold dot
  have h : |a 0 * b 0 + a 1 * b 1| ≤ |a 0 * b 0| + |a 1 * b 1| := abs_add_le _ _
  have h2 : |a 0 * b 0| + |a 1 * b 1| = |a 0| * |b 0| + |a 1| * |b 1| := by
    rw [abs_mul, abs_mul]
  have h3 : |a 0| * |b 0| + |a 1| * |b 1| ≤ absNorm a * absNorm b := by
    unfold absNorm
    have e1 : 0 ≤ |a 1| * |b 0| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have e2 : 0 ≤ |a 0| * |b 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    simp only [add_mul, mul_add]
    nlinarith
  exact le_trans h ((le_of_eq h2).trans h3)

/-- 面型缺陷的**梯度部分**：离散平均梯度通量与真实梯度通量之差。 -/
def fluxDefectGrad (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dL : CellMom) (g : Pt) : ℚ :=
  -dot ((CMath.CellMatrix.matvec Λ (gradAvg dK v (cellMid v σ))
        + CMath.CellMatrix.matvec Λ (gradAvg dL w (cellMid w τ))) / 2)
      (integratedNormal v σ)
    + dot (CMath.CellMatrix.matvec Λ g) (integratedNormal v σ)

/-- 面型缺陷的**跳跃部分**：罚项 × 重构跳跃。 -/
def fluxDefectJump (η : ℚ) {n k : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin k → Pt) (τ : Fin k) (dK dL : CellMom) : ℚ :=
  η * (reconstructAvg dK v (cellMid v σ) - reconstructAvg dL w (cellMid w τ))

/-- 缺陷严格分解为梯度部分 + 跳跃部分。 -/
theorem physicalFluxDefect_eq_parts (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dL : CellMom) (g : Pt) :
    physicalFluxDefect η Λ v σ w τ dK dL g =
      fluxDefectGrad Λ v σ w τ dK dL g + fluxDefectJump η v σ w τ dK dL := by
  unfold physicalFluxDefect integratedSipgFlux exactPhysicalFlux
    fluxDefectGrad fluxDefectJump
  ring

/-- 梯度部分的绝对值界（待估量具名化：只依赖平均梯度偏差与真实梯度）。 -/
theorem abs_fluxDefectGrad_le (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dL : CellMom) (g : Pt) :
    |fluxDefectGrad Λ v σ w τ dK dL g| ≤
      (absNorm ((CMath.CellMatrix.matvec Λ (gradAvg dK v (cellMid v σ))
        + CMath.CellMatrix.matvec Λ (gradAvg dL w (cellMid w τ))) / 2)
        + absNorm (CMath.CellMatrix.matvec Λ g))
        * absNorm (integratedNormal v σ) := by
  unfold fluxDefectGrad
  have h1 := abs_add_le
    (-dot ((CMath.CellMatrix.matvec Λ (gradAvg dK v (cellMid v σ))
      + CMath.CellMatrix.matvec Λ (gradAvg dL w (cellMid w τ))) / 2)
      (integratedNormal v σ))
    (dot (CMath.CellMatrix.matvec Λ g) (integratedNormal v σ))
  have h2 := abs_dot_le
    ((CMath.CellMatrix.matvec Λ (gradAvg dK v (cellMid v σ))
      + CMath.CellMatrix.matvec Λ (gradAvg dL w (cellMid w τ))) / 2)
    (integratedNormal v σ)
  have h3 := abs_dot_le
    (CMath.CellMatrix.matvec Λ g) (integratedNormal v σ)
  have h2' : |-dot ((CMath.CellMatrix.matvec Λ (gradAvg dK v (cellMid v σ))
      + CMath.CellMatrix.matvec Λ (gradAvg dL w (cellMid w τ))) / 2)
      (integratedNormal v σ)| = |dot ((CMath.CellMatrix.matvec Λ (gradAvg dK v (cellMid v σ))
      + CMath.CellMatrix.matvec Λ (gradAvg dL w (cellMid w τ))) / 2)
      (integratedNormal v σ)| := abs_neg _
  rw [add_mul]
  exact le_trans h1 (add_le_add ((le_of_eq h2').trans h2) h3)

/-- 跳跃部分的绝对值界（待估量具名化：只依赖重构跳跃）。 -/
theorem abs_fluxDefectJump_le (η : ℚ) {n k : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin k → Pt) (τ : Fin k) (dK dL : CellMom) :
    |fluxDefectJump η v σ w τ dK dL| =
      |η| * |reconstructAvg dK v (cellMid v σ) - reconstructAvg dL w (cellMid w τ)| := by
  unfold fluxDefectJump
  exact abs_mul η _

/-- **收口定理**：梯度部分与跳跃部分各自受控 ⇒ 总缺陷受控；
    一致性证明只剩这两个具名待估量。 -/
theorem physicalFluxDefect_bound_of_parts (η : ℚ) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dL : CellMom) (g : Pt) (Cg Cj h L : ℚ)
    (hg : |fluxDefectGrad Λ v σ w τ dK dL g| ≤ Cg * h ^ 2 * L)
    (hj : |fluxDefectJump η v σ w τ dK dL| ≤ Cj * h ^ 2 * L) :
    |physicalFluxDefect η Λ v σ w τ dK dL g| ≤ (Cg + Cj) * h ^ 2 * L := by
  rw [physicalFluxDefect_eq_parts]
  have habs := abs_add_le (fluxDefectGrad Λ v σ w τ dK dL g) (fluxDefectJump η v σ w τ dK dL)
  have hkey : Cg * h ^ 2 * L + Cj * h ^ 2 * L = (Cg + Cj) * h ^ 2 * L := by ring
  exact habs.trans ((add_le_add hg hj).trans_eq hkey)

end HOFVM

#print axioms HOFVM.gradAvg_add
#print axioms HOFVM.reconstructAvg_add
#print axioms HOFVM.integratedSipgFlux_add
#print axioms HOFVM.exactPhysicalFlux_add
#print axioms HOFVM.physicalFluxDefect_add
#print axioms HOFVM.defect_eq_remainder
#print axioms HOFVM.abs_dot_le
#print axioms HOFVM.physicalFluxDefect_eq_parts
#print axioms HOFVM.abs_fluxDefectGrad_le
#print axioms HOFVM.abs_fluxDefectJump_le
#print axioms HOFVM.physicalFluxDefect_bound_of_parts
