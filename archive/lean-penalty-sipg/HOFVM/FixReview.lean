/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.RemainderBridge
import HOFVM.ConsistencyBound


namespace HOFVM

open CMath

/-! ## 修正 1：RemainderDefectBound 重述（η、Λ 受控） -/

/-- **修正版待估目标**：η、Λ 受控时的残余缺陷界。
    `hη : |η| ≤ η0 / h`（罚参数 η~1/h）、`hΛ : Σ|Λij| ≤ Λmax`（扩散矩阵受控），
    常数 C 显式依赖 η0、Λmax（见 `RemainderDefectBoundFixed_of_scaled_bounds`：
    `C = A * Λmax + B * η0 / h`）。 -/
def RemainderDefectBoundFixed {n k : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin k → Pt) (τ : Fin k) (dK dL : CellMom) (gRem : Pt)
    (η0 Λmax C h L : ℚ) : Prop :=
  ∀ η : ℚ, ∀ Λ : Matrix (Fin 2) (Fin 2) ℚ,
    |η| ≤ η0 / h →
    (|Λ 0 0| + |Λ 0 1| + |Λ 1 0| + |Λ 1 1|) ≤ Λmax →
    |physicalFluxDefect η Λ v σ w τ dK dL gRem| ≤ C * h ^ 2 * L

/-- 装配：两部分界（常数 Cg、Cj）⇒ 修正版缺陷界，`C = Cg + Cj`。 -/
theorem RemainderDefectBoundFixed_of_part_bounds
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dL : CellMom) (gRem : Pt) (η0 Λmax Cg Cj h L : ℚ)
    (hg : ∀ η : ℚ, ∀ Λ : Matrix (Fin 2) (Fin 2) ℚ,
      |η| ≤ η0 / h → (|Λ 0 0| + |Λ 0 1| + |Λ 1 0| + |Λ 1 1|) ≤ Λmax →
        |fluxDefectGrad Λ v σ w τ dK dL gRem| ≤ Cg * h ^ 2 * L)
    (hj : ∀ η : ℚ, ∀ Λ : Matrix (Fin 2) (Fin 2) ℚ,
      |η| ≤ η0 / h → (|Λ 0 0| + |Λ 0 1| + |Λ 1 0| + |Λ 1 1|) ≤ Λmax →
        |fluxDefectJump η v σ w τ dK dL| ≤ Cj * h ^ 2 * L) :
    RemainderDefectBoundFixed v σ w τ dK dL gRem η0 Λmax (Cg + Cj) h L := by
  intro η Λ hη hΛ
  exact physicalFluxDefect_bound_of_parts η Λ v σ w τ dK dL gRem Cg Cj h L
    (hg η Λ hη hΛ) (hj η Λ hη hΛ)

/-- **C 显式依赖 η0、Λmax**：梯度部分随 Λmax 线性、跳跃部分随 η0/h 线性时，
    `C = A * Λmax + B * η0 / h`。 -/
theorem RemainderDefectBoundFixed_of_scaled_bounds
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dL : CellMom) (gRem : Pt) (η0 Λmax A B h L : ℚ)
    (hg : ∀ η : ℚ, ∀ Λ : Matrix (Fin 2) (Fin 2) ℚ,
      |η| ≤ η0 / h → (|Λ 0 0| + |Λ 0 1| + |Λ 1 0| + |Λ 1 1|) ≤ Λmax →
        |fluxDefectGrad Λ v σ w τ dK dL gRem| ≤ A * Λmax * h ^ 2 * L)
    (hj : ∀ η : ℚ, ∀ Λ : Matrix (Fin 2) (Fin 2) ℚ,
      |η| ≤ η0 / h → (|Λ 0 0| + |Λ 0 1| + |Λ 1 0| + |Λ 1 1|) ≤ Λmax →
        |fluxDefectJump η v σ w τ dK dL| ≤ B * η0 / h * h ^ 2 * L) :
    RemainderDefectBoundFixed v σ w τ dK dL gRem η0 Λmax (A * Λmax + B * η0 / h) h L :=
  RemainderDefectBoundFixed_of_part_bounds v σ w τ dK dL gRem η0 Λmax
    (A * Λmax) (B * η0 / h) h L hg hj

/-- 跳跃部分在 `hη : |η| ≤ η0 / h` 下的显式界：`|跳跃部分| ≤ (η0/h) * J`
    （罚项对 η 线性、η~1/h 的假设显式进结论）。 -/
theorem fluxDefectJump_le_of_eta0 {n k : ℕ} (η η0 h : ℚ)
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) (dK dL : CellMom)
    (J : ℚ) (hη : |η| ≤ η0 / h)
    (hJ : |reconstructAvg dK v (cellMid v σ) - reconstructAvg dL w (cellMid w τ)| ≤ J) :
    |fluxDefectJump η v σ w τ dK dL| ≤ η0 / h * J := by
  have hnn : 0 ≤ η0 / h := le_trans (abs_nonneg η) hη
  rw [abs_fluxDefectJump_le]
  exact mul_le_mul hη hJ (abs_nonneg _) hnn

/-! ### 旧形不可证的必要性证据 -/

/-- 零矩阵代入：梯度部分消失，缺陷退化为跳跃部分。 -/
theorem physicalFluxDefect_zero_matrix {n k : ℕ} (η : ℚ)
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dL : CellMom) (g : Pt) :
    physicalFluxDefect η 0 v σ w τ dK dL g = fluxDefectJump η v σ w τ dK dL := by
  rw [physicalFluxDefect_eq_parts]
  have h0 : fluxDefectGrad 0 v σ w τ dK dL g = 0 := by
    unfold fluxDefectGrad
    rw [show CMath.CellMatrix.matvec (0 : Matrix (Fin 2) (Fin 2) ℚ) (gradAvg dK v (cellMid v σ))
          = 0 from by funext i; simp [CMath.CellMatrix.matvec]]
    rw [show CMath.CellMatrix.matvec (0 : Matrix (Fin 2) (Fin 2) ℚ) (gradAvg dL w (cellMid w τ))
          = 0 from by funext i; simp [CMath.CellMatrix.matvec]]
    rw [show CMath.CellMatrix.matvec (0 : Matrix (Fin 2) (Fin 2) ℚ) g
          = 0 from by funext i; simp [CMath.CellMatrix.matvec]]
    simp only [dot, Pi.add_apply, Pi.div_apply, Pi.ofNat_apply]
    ring
  rw [h0, zero_add]

/-- **必要性**：旧形 `RemainderDefectBound`（`∀η ∀Λ` 无假设）若成立，则重构跳跃必须为零
    （取 Λ=0 得 `∀η, |η·jump| ≤ C h² L`，η 无界迫使 jump=0）。故旧 Prop 一般不可证，
    必须把 `hη`/`hΛ` 写成显式假设。 -/
theorem old_RemainderDefectBound_forces_zero_jump
    {n k : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (dK dL : CellMom) (gRem : Pt) (C h L : ℚ)
    (hold : RemainderDefectBound v σ w τ dK dL gRem C h L) :
    reconstructAvg dK v (cellMid v σ) = reconstructAvg dL w (cellMid w τ) := by
  have hmul : ∀ η : ℚ, |η| * |reconstructAvg dK v (cellMid v σ)
      - reconstructAvg dL w (cellMid w τ)| ≤ C * h ^ 2 * L := by
    intro η
    have h1 := hold η 0
    rw [physicalFluxDefect_zero_matrix, abs_fluxDefectJump_le] at h1
    exact h1
  by_cases heq : reconstructAvg dK v (cellMid v σ) = reconstructAvg dL w (cellMid w τ)
  · exact heq
  · have hj : reconstructAvg dK v (cellMid v σ) - reconstructAvg dL w (cellMid w τ) ≠ 0 :=
      sub_ne_zero.mpr heq
    have hA : 0 ≤ |C * h ^ 2 * L| + 1 := add_nonneg (abs_nonneg _) zero_le_one
    have key : |((|C * h ^ 2 * L| + 1)
          * (reconstructAvg dK v (cellMid v σ) - reconstructAvg dL w (cellMid w τ))⁻¹ : ℚ)|
        * |reconstructAvg dK v (cellMid v σ) - reconstructAvg dL w (cellMid w τ)|
        = |C * h ^ 2 * L| + 1 := by
      rw [abs_mul, mul_assoc, ← abs_mul, inv_mul_cancel₀ hj, abs_one, mul_one,
        abs_of_nonneg hA]
    have hle := hmul ((|C * h ^ 2 * L| + 1)
      * (reconstructAvg dK v (cellMid v σ) - reconstructAvg dL w (cellMid w τ))⁻¹)
    rw [key] at hle
    have hlt : C * h ^ 2 * L < |C * h ^ 2 * L| + 1 :=
      lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
    linarith

/-! ## 修正 2：segment_recon_remainder_le（分量阶分离，不丢阶） -/

/-- **修正版缝合定理**：δu~h³、δm~h²、δH~h 三组分量阶**分离**代入
    `reconR_bound_of_component_bounds`（Au = C·h³/6、Am = C·h²/2、AH = C·h），
    结论按组分解为 `C·(h³/6 + 2h²|ξ| + 6h(|Σ|+|ξ|²))`——
    几何量 |ξ|=O(h)、|Σ|=O(h²) 时三组同为 O(h³)，不再退化为 O(Mh)。 -/
theorem segment_recon_remainder_le_fixed
    (δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11 C h : ℝ)
    (hu : |δu| ≤ C * h ^ 3 / 6) (hm0 : |δm0| ≤ C * h ^ 2 / 2) (hm1 : |δm1| ≤ C * h ^ 2 / 2)
    (hxx : |δhxx| ≤ C * h) (hxy : |δhxy| ≤ C * h) (hyy : |δhyy| ≤ C * h)
    (hC : 0 ≤ C) (hh : 0 ≤ h) :
    |reconR δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11| ≤
      C * (h ^ 3 / 6 + 2 * h ^ 2 * (|ξ0| + |ξ1|)
        + 6 * h * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by
  have hrb := reconR_bound_of_component_bounds δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11
    (C * h ^ 3 / 6) (C * h ^ 2 / 2) (C * h)
    hu hm0 hm1 hxx hxy hyy (by positivity) (by positivity) (by positivity)
  have hexp : C * h ^ 3 / 6 + 2 * (2 * (C * h ^ 2 / 2)) * (|ξ0| + |ξ1|)
      + 2 * (3 * (C * h)) * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      = C * (h ^ 3 / 6 + 2 * h ^ 2 * (|ξ0| + |ξ1|)
        + 6 * h * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by ring
  exact hrb.trans_eq hexp

/-- 几何缩放（|ξ| ≤ h、|Σ|+|ξ|² ≤ h²，即面中点到重心 O(h)、二阶矩 O(h²)）下
    恢复 **O(h³)**：`|残余重构值| ≤ (1/6 + 2 + 6)·C·h³`。 -/
theorem segment_recon_remainder_le_of_geom
    (δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11 C h : ℝ)
    (hu : |δu| ≤ C * h ^ 3 / 6) (hm0 : |δm0| ≤ C * h ^ 2 / 2) (hm1 : |δm1| ≤ C * h ^ 2 / 2)
    (hxx : |δhxx| ≤ C * h) (hxy : |δhxy| ≤ C * h) (hyy : |δhyy| ≤ C * h)
    (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2) :
    |reconR δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11| ≤
      C * h ^ 3 * (1 / 6 + 2 + 6) := by
  have hmain := segment_recon_remainder_le_fixed δu δm0 δm1 δhxx δhxy δhyy ξ0 ξ1 s00 s01 s11 C h
    hu hm0 hm1 hxx hxy hyy hC hh
  have nn : 0 ≤ 2 * C * h ^ 2 := by positivity
  have nn2 : 0 ≤ 6 * C * h := by positivity
  have e1 : 2 * C * h ^ 2 * (|ξ0| + |ξ1|) ≤ 2 * C * h ^ 3 :=
    calc 2 * C * h ^ 2 * (|ξ0| + |ξ1|) ≤ 2 * C * h ^ 2 * h :=
          mul_le_mul_of_nonneg_left hξ nn
      _ = 2 * C * h ^ 3 := by ring
  have e2 : 6 * C * h * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      ≤ 6 * C * h ^ 3 :=
    calc 6 * C * h * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        ≤ 6 * C * h * h ^ 2 := mul_le_mul_of_nonneg_left hs nn2
      _ = 6 * C * h ^ 3 := by ring
  have hsum : C * (h ^ 3 / 6 + 2 * h ^ 2 * (|ξ0| + |ξ1|)
      + 6 * h * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)))
      ≤ C * h ^ 3 / 6 + 2 * C * h ^ 3 + 6 * C * h ^ 3 := by
    have k1 : C * (2 * h ^ 2 * (|ξ0| + |ξ1|)) = 2 * C * h ^ 2 * (|ξ0| + |ξ1|) := by ring
    have k2 : C * (6 * h * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)))
        = 6 * C * h * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) := by ring
    have k3 : C * (h ^ 3 / 6) = C * h ^ 3 / 6 := by ring
    rw [mul_add, mul_add, k3, k1, k2]
    linarith [e1, e2]
  have hgoal : C * h ^ 3 / 6 + 2 * C * h ^ 3 + 6 * C * h ^ 3
      = C * h ^ 3 * (1 / 6 + 2 + 6) := by ring
  exact hmain.trans (hsum.trans_eq hgoal)

/-! ## 修正 3：gradR_cast（单分量镜像保真） -/

/-- **镜像保真（单分量）**：ℚ `gradAvg` 的第 `i` 分量 cast 到 ℝ 与 `gradR` 一致，
    与 `reconR_cast` 同类的变异测试钉。 -/
theorem gradR_cast (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) (i : Fin 2) :
    gradR (d.m i : ℝ) (![d.H.hxx, d.H.hxy] i : ℝ) (![d.H.hxy, d.H.hyy] i : ℝ)
        (xiAvg v x 0 : ℝ) (xiAvg v x 1 : ℝ)
      = ((gradAvg d v x) i : ℝ) := by
  fin_cases i <;> unfold gradR gradAvg <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> push_cast <;> ring

#print axioms HOFVM.RemainderDefectBoundFixed_of_part_bounds
#print axioms HOFVM.RemainderDefectBoundFixed_of_scaled_bounds
#print axioms HOFVM.fluxDefectJump_le_of_eta0
#print axioms HOFVM.physicalFluxDefect_zero_matrix
#print axioms HOFVM.old_RemainderDefectBound_forces_zero_jump
#print axioms HOFVM.segment_recon_remainder_le_fixed
#print axioms HOFVM.segment_recon_remainder_le_of_geom
#print axioms HOFVM.gradR_cast

end HOFVM
