/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.CoerciveConvergence
import HOFVM.ConsistencyAssembly
import HOFVM.CoercivityAssembly


namespace HOFVM

open Matrix

/-- ℓ2 口径的负范数一致性：`|⟨residual, v⟩| ≤ Ccons·h^k·‖v‖_{ℓ2}`。 -/
def DualConsistencyK_l2 {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (Ccons h : ℝ) (k : ℕ) : Prop :=
  ∀ v : Fin C → ℝ,
    |dotProduct (truncationResidual A uExact rhs) v| ≤ Ccons * h ^ k * AssembleProbe.l2 v

/-- ℓ2 口径：DualConsistencyK_l2 ⇒ 双线性型 Consistent（误差方程接入）。 -/
theorem consistent_of_dual_l2 {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hsol : A *ᵥ u_h = rhs)
    (Ccons h : ℝ) (k : ℕ) (hconsd : DualConsistencyK_l2 A uExact rhs Ccons h k) :
    Consistent (fun v w => dotProduct (A *ᵥ v) w) uExact u_h AssembleProbe.l2 Ccons h k := by
  intro v
  show |dotProduct (A *ᵥ (uExact - u_h)) v| ≤ Ccons * h ^ k * AssembleProbe.l2 v
  rw [recovered_error_equation A uExact u_h rhs hsol]
  exact hconsd v

/-- **完整条件收敛定理**（ℓ2 口径）：强制性（ℓ2 版 Coercive）+ 一致性（ℓ2 版）⇒
    `‖u−u_h‖_{ℓ2} ≤ (Ccons/c)·h^k`。 -/
theorem fvm_convergence_l2 {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hsol : A *ᵥ u_h = rhs)
    (c Ccons h : ℝ) (k : ℕ)
    (hcoer : Coercive (fun v w => dotProduct (A *ᵥ v) w) AssembleProbe.l2 c)
    (hc : 0 < c) (hC : 0 ≤ Ccons) (hh : 0 ≤ h)
    (hconsd : DualConsistencyK_l2 A uExact rhs Ccons h k) :
    AssembleProbe.l2 (uExact - u_h) ≤ (Ccons / c) * h ^ k :=
  coercive_convergence (fun v w => dotProduct (A *ᵥ v) w) AssembleProbe.l2
    uExact u_h c Ccons h k hcoer hc hC hh
    (consistent_of_dual_l2 A uExact u_h rhs hsol Ccons h k hconsd)

/-- **ℓ2 口径、不丢阶**：单元残差 `|r_K|≤Ccell·h^(k+1)` + 基数 ⇒
    `DualConsistencyK_l2`（Ccons = √c1·Ccell，k 阶）。与 `dualConsistencyK_of_l2_card`
    （sup 范数口径、阶数 k−1）不同，此处直接用 ℓ2 Cauchy–Schwarz，不桥接 sup，阶数不丢。 -/
theorem dualConsistencyK_l2_of_card {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (c1 Ccell h : ℝ) (k : ℕ)
    (hcell : ∀ K : Fin C, |truncationResidual A uExact rhs K| ≤ Ccell * h ^ (k + 1))
    (hcard : (C : ℝ) * h ^ 2 ≤ c1) (hhpos : 0 < h) (hCcell : 0 ≤ Ccell) :
    DualConsistencyK_l2 A uExact rhs (Real.sqrt c1 * Ccell) h k := by
  intro v
  have hr := AssembleProbe.l2_residual_le_sqrt_card A uExact rhs Ccell c1 h k hcell hcard hhpos hCcell
  exact le_trans (AssembleProbe.abs_dotProduct_le_l2 (truncationResidual A uExact rhs) v)
    (mul_le_mul_of_nonneg_right hr (AssembleProbe.l2_nonneg v))

/-- **完整条件收敛定理（面界端到端，ℓ2 口径，k 阶）**：
    面缺陷 `|D| ≤ Cface·h^(k+1)` + 网格基数 `#cells·h² ≤ c1` + 强制性（ℓ2 Coercive）
    ⇒ `‖u−u_h‖_{ℓ2} ≤ (c1·Ccell/c)·h^k`。 -/
theorem fvm_convergence_of_face_bounds_l2 {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hsol : A *ᵥ u_h = rhs)
    (c c1 Ccell h : ℝ) (k : ℕ)
    (hcoer : Coercive (fun v w => dotProduct (A *ᵥ v) w) AssembleProbe.l2 c)
    (hc : 0 < c) (hcard : (C : ℝ) * h ^ 2 ≤ c1) (hhpos : 0 < h) (hCcell : 0 ≤ Ccell)
    (hcell : ∀ K : Fin C, |truncationResidual A uExact rhs K| ≤ Ccell * h ^ (k + 1)) :
    AssembleProbe.l2 (uExact - u_h) ≤ (Real.sqrt c1 * Ccell / c) * h ^ k :=
  fvm_convergence_l2 A uExact u_h rhs hsol c (Real.sqrt c1 * Ccell) h k hcoer hc
    (mul_nonneg (Real.sqrt_nonneg c1) hCcell)
    (le_of_lt hhpos)
    (dualConsistencyK_l2_of_card A uExact rhs c1 Ccell h k hcell hcard hhpos hCcell)

end HOFVM

#print axioms HOFVM.consistent_of_dual_l2
#print axioms HOFVM.fvm_convergence_l2
#print axioms HOFVM.fvm_convergence_of_face_bounds_l2
