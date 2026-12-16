/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
探针：强制性 + 一致性 ⇒ 收敛 —— 汇总定理编排（ℝ 层）。

正确框架（替换旧 inf-sup 框架）：
  稳定性 = 离散能量范数下的强制性 `c·‖v‖² ≤ a_h(v,v)`（c 与 h 无关）；
  一致性 = 缺陷界 `|a_h(u-u_h, v)| ≤ Ccons·h^k·‖v‖`；
  两者 ⇒ `‖u-u_h‖ ≤ (Ccons/c)·h^k`。

`hcoer`（强制性）与 `hgrad_ctrl`（离散 Poincaré）是 FVM 文献常见假设，
作为显式 binder 前提（axiom-free），不必从头证明。

编译：cd /Users/jage/AI/hofvm && lake env lean /tmp/coercive_conv.lean
-/
import HOFVM.Coercivity
import HOFVM.InfSupStability
import HOFVM.RecoveredErrorEquation


/-- **离散能量范数**（ℝ 层简化）：

    `dgNorm grad jump η = sqrt(∑_K ‖grad_K‖² + ∑_σ η_σ·jump_σ²)`

    **尺度与 h 无关的加权**（已折叠进数据）：
    * 每单元梯度传入的是 `√|K|·∇u_K`（2D 下 `|K| ~ h²`），故
      `∑_K |K|·|∇u_K|² ≈ ∫_Ω |∇u|²` 是 h 一致有界的量；
    * 每面跳传入的是 `√η_σ·[u]_σ`，其中 SIPG 罚权重
      `η_σ = η·|σ|/h_σ`（`|σ| ~ h`、`h_σ ~ h`）恰是 O(1) 尺度。

    于是 dgNorm 的每一项都不显含 h，稳定性常数才能与 h 无关。
    （2D 向量梯度逐分量调用本定义求和即可。） -/
noncomputable def dgNorm {C E : ℕ} (grad : Fin C → ℝ) (jump : Fin E → ℝ) (η : Fin E → ℝ) : ℝ :=
  Real.sqrt ((∑ K : Fin C, grad K ^ 2) + ∑ σ : Fin E, η σ * jump σ ^ 2)

theorem dgNorm_nonneg {C E : ℕ} (grad : Fin C → ℝ) (jump : Fin E → ℝ) (η : Fin E → ℝ) :
    0 ≤ dgNorm grad jump η :=
  Real.sqrt_nonneg _

theorem dgNorm_zero {C E : ℕ} (η : Fin E → ℝ) :
    dgNorm (0 : Fin C → ℝ) 0 η = 0 := by
  simp [dgNorm]

/-- **尺度不变性 sanity check**（为什么权重让范数与 h 无关）：

    2D 均匀网格 `C` 个单元、每胞权重 `|K| = h²`、`C·h² = |Ω|` 固定。
    常值梯度场 `grad_K = √|K|·g = h·g`、跳为零，则

      `dgNorm = |g|·√(C·h²) = |g|·√|Ω|`，**与 h 无关**。 -/
theorem dgNorm_uniform_field {C E : ℕ} (g h : ℝ) (η : Fin E → ℝ)
    (grad : Fin C → ℝ) (hgrad : ∀ K, grad K = h * g)
    (jump : Fin E → ℝ) (hjump : ∀ σ, jump σ = 0) :
    dgNorm grad jump η = |g| * Real.sqrt (C * h ^ 2) := by
  have hsum : (∑ K : Fin C, grad K ^ 2) = C * (h * g) ^ 2 := by
    simp_rw [hgrad]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hjs : (∑ σ : Fin E, η σ * jump σ ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    rw [hjump σ]
    ring
  have hC : (0:ℝ) ≤ C := Nat.cast_nonneg _
  have hpos : 0 ≤ C * h ^ 2 := mul_nonneg hC (sq_nonneg h)
  unfold dgNorm
  rw [hsum, hjs, add_zero]
  calc
    Real.sqrt (C * (h * g) ^ 2) = Real.sqrt ((C * h ^ 2) * g ^ 2) := by congr 1; ring
    _ = Real.sqrt (C * h ^ 2) * Real.sqrt (g ^ 2) := Real.sqrt_mul hpos _
    _ = Real.sqrt (C * h ^ 2) * |g| := by rw [Real.sqrt_sq_eq_abs]
    _ = |g| * Real.sqrt (C * h ^ 2) := by ring

/-! ## 2. 强制性与一致性假设（显式 binder 前提） -/

/-- **强制性**（离散能量范数下，c 与 h 无关）：`c·norm(v)² ≤ a_h(v,v)`。 -/
def Coercive {V : Type*} (a_h : V → V → ℝ) (norm : V → ℝ) (c : ℝ) : Prop :=
  ∀ v : V, c * norm v ^ 2 ≤ a_h v v

/-- **一致性**（缺陷界）：`|a_h(u_exact - u_h, v)| ≤ Ccons·h^k·norm(v)`（v 任意）。 -/
def Consistent {V : Type*} [Sub V] (a_h : V → V → ℝ) (uExact u_h : V) (norm : V → ℝ)
    (Ccons h : ℝ) (k : ℕ) : Prop :=
  ∀ v : V, |a_h (uExact - u_h) v| ≤ Ccons * h ^ k * norm v

/-! ## 3. 汇总定理：强制性 + 一致性 ⇒ 收敛 -/

/-- **汇总定理**：`c·‖e‖² ≤ a_h(e,e) = a_h(u-u_h,e) ≤ |a_h(u-u_h,e)| ≤ Ccons·h^k·‖e‖`，
    除以 `‖e‖`（`‖e‖ > 0` 分支）+ `‖e‖ = 0` 分支，得 `‖u-u_h‖ ≤ (Ccons/c)·h^k`。

    注意 `norm ≥ 0` 无需单独假设：若 `norm e < 0`，则
    `0 ≤ c·norm e² ≤ Ccons·h^k·norm e ≤ 0` 且 `c·norm e² > 0`，矛盾。 -/
theorem coercive_convergence {V : Type*} [AddCommGroup V]
    (a_h : V → V → ℝ) (norm : V → ℝ)
    (uExact u_h : V) (c Ccons h : ℝ) (k : ℕ)
    (hcoer : Coercive a_h norm c) (hc : 0 < c) (hC : 0 ≤ Ccons) (hh : 0 ≤ h)
    (hcons : Consistent a_h uExact u_h norm Ccons h k) :
    norm (uExact - u_h) ≤ (Ccons / c) * h ^ k := by
  have hkey : c * norm (uExact - u_h) ^ 2 ≤ Ccons * h ^ k * norm (uExact - u_h) := by
    calc
      c * norm (uExact - u_h) ^ 2 ≤ a_h (uExact - u_h) (uExact - u_h) := hcoer _
      _ ≤ |a_h (uExact - u_h) (uExact - u_h)| := le_abs_self _
      _ ≤ Ccons * h ^ k * norm (uExact - u_h) := hcons _
  have hpow : 0 ≤ h ^ k := pow_nonneg hh k
  have hnn : 0 ≤ norm (uExact - u_h) := by
    by_contra hnot
    have hneg : norm (uExact - u_h) < 0 := not_le.mp hnot
    have h1 : Ccons * h ^ k * norm (uExact - u_h) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC hpow) (le_of_lt hneg)
    have h2 : 0 < c * norm (uExact - u_h) ^ 2 :=
      mul_pos hc (sq_pos_of_ne_zero (ne_of_lt hneg))
    linarith
  by_cases he : norm (uExact - u_h) = 0
  · rw [he]
    exact mul_nonneg (div_nonneg hC (le_of_lt hc)) hpow
  · have hpos : 0 < norm (uExact - u_h) := lt_of_le_of_ne hnn (Ne.symm he)
    have hkey' : c * norm (uExact - u_h) ≤ Ccons * h ^ k := by
      have h := hkey
      rw [sq, ← mul_assoc] at h
      exact (mul_le_mul_iff_left₀ hpos).mp h
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).2
    linarith [hkey']

/-- SIPG 二阶特例：`k = 2`。 -/
theorem coercive_convergence_order2 {V : Type*} [AddCommGroup V]
    (a_h : V → V → ℝ) (norm : V → ℝ)
    (uExact u_h : V) (c Ccons h : ℝ)
    (hcoer : Coercive a_h norm c) (hc : 0 < c) (hC : 0 ≤ Ccons) (hh : 0 ≤ h)
    (hcons : Consistent a_h uExact u_h norm Ccons h 2) :
    norm (uExact - u_h) ≤ (Ccons / c) * h ^ 2 :=
  coercive_convergence a_h norm uExact u_h c Ccons h 2 hcoer hc hC hh hcons

/-! ## 4. 连回真实 SIPG（statement 级）

真实链路（三层，逐层待 discharge 的部分已具名）：
1. **面级**（已证）：`HOFVM.sipgA_coercivity_reduction` ——
   `hgrad_ctrl` ⇒ `a_σ(d,d) ≥ (η/2 - 2C_grad)·[p]² - (2/η)C_grad`；
2. **组装**（待 discharge）：面级下界逐面求和 + η 足够大 ⇒ 全局 `Coercive`
   （还需面梯度项吸收进体梯度能量：范数等价 + 离散 Poincaré）；
3. **一致性**（待 discharge 的求和 + 已证的误差方程）：
   `recovered_error_equation` 给 `A(u-u_h) = truncationResidual`，
   `fluxDefectGrad`/`fluxDefectJump` 的逐面界 ⇒ 全局 `Consistent`。 -/

namespace HOFVM

open CMath

/-- **面级梯度控制**（`hgrad_ctrl`）：与 `sipgA_coercivity_reduction` 的假设同型。
    来源是范数等价 + 离散 Poincaré（层 5 离散分析，待证）。 -/
def FaceGradCtrl : Prop :=
  ∀ (η C_grad : ℚ) (dK dL : CellMom) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (n m : ℕ) (v : Fin n → Pt) (σ : Fin n) (w : Fin m → Pt) (τ : Fin m),
    0 < η → 0 ≤ C_grad →
    (dot (avgGrad dK dL Λ v σ w τ) (nstar v σ)) ^ 2
      ≤ C_grad * (η * jump dK dL v σ w τ ^ 2 + 1)

/-- 面级归约（已证部分的重述，真实数据）：`hgrad_ctrl` ⇒ 面自配对下界。
    逐面求和到全局 `Coercive` 的组装仍待 discharge。 -/
theorem face_lower_bound_of_gradCtrl (hctrl : FaceGradCtrl)
    (η C_grad : ℚ) (dK dL : CellMom) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    {n m : ℕ} (v : Fin n → Pt) (σ : Fin n) (w : Fin m → Pt) (τ : Fin m)
    (hη : 0 < η) (hC : 0 ≤ C_grad) :
    (η / 2 - 2 * C_grad) * jump dK dL v σ w τ ^ 2 - (2 / η) * C_grad
      ≤ sipgA η dK dL dK dL Λ v σ w τ :=
  sipgA_coercivity_reduction η C_grad dK dL Λ v σ w τ hη hC
    (hctrl η C_grad dK dL Λ n m v σ w τ hη hC)

/-- **条件收敛定理（连回真实 SIPG，statement 级）**：

    若 ① 面级 `hgrad_ctrl` 成立（层 5 待证），
    ② 组装桥：`hgrad_ctrl` 经 `sipgA_coercivity_reduction` 逐面求和
       ⇒ 全局强制性 `Coercive a_h norm c`（待 discharge：范数等价 + 离散 Poincaré），
    ③ 一致性 `Consistent` 由缺陷界逐面求和给出（待 discharge），
    则 `norm (u - u_h) ≤ (Ccons/c)·h^k`。

    本定理**无 sorry**：待证内容全部显式化为 binder（`hgradCtrl`、`hbridge`、`hcons`）。 -/
theorem sipg_conditional_convergence {V : Type*} [AddCommGroup V]
    (a_h : V → V → ℝ) (norm : V → ℝ) (uExact u_h : V) (c Ccons h : ℝ) (k : ℕ)
    (hc : 0 < c) (hC : 0 ≤ Ccons) (hh : 0 ≤ h)
    (hgradCtrl : FaceGradCtrl)
    (hbridge : FaceGradCtrl → Coercive a_h norm c)
    (hcons : Consistent a_h uExact u_h norm Ccons h k) :
    norm (uExact - u_h) ≤ (Ccons / c) * h ^ k :=
  coercive_convergence a_h norm uExact u_h c Ccons h k (hbridge hgradCtrl) hc hC hh hcons

/-! ## 5. 矩阵层实例：负范数一致性 ⇒ 双线性型一致性（误差方程真实接入） -/

open Matrix

/-- k 阶负范数一致性：`|⟨truncationResidual, v⟩| ≤ Ccons·h^k·‖v‖`
    （空间取 `Fin C → ℝ`，范数实例取该类型的标准实例；范数选择本身是假设的一部分）。 -/
def DualConsistencyK {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact rhs : Fin C → ℝ) (Ccons h : ℝ) (k : ℕ) : Prop :=
  ∀ v : Fin C → ℝ,
    |dotProduct (truncationResidual A uExact rhs) v| ≤ Ccons * h ^ k * ‖v‖

/-- 用真实误差方程 `recovered_error_equation` 把负范数一致性
    换到双线性型语言（`a_h v w = vᵀAv`）：一致性假设来源 statement 级连通。 -/
theorem consistent_of_dual {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hh : A *ᵥ u_h = rhs)
    (Ccons h : ℝ) (k : ℕ) (hconsd : DualConsistencyK A uExact rhs Ccons h k) :
    Consistent (fun v w => dotProduct (A *ᵥ v) w) uExact u_h (fun v => ‖v‖) Ccons h k := by
  intro v
  show |dotProduct (A *ᵥ (uExact - u_h)) v| ≤ Ccons * h ^ k * ‖v‖
  rw [recovered_error_equation A uExact u_h rhs hh]
  exact hconsd v

/-- **矩阵层条件收敛**：强制性作 binder（经 FaceGradCtrl + 组装桥待 discharge），
    一致性经 `recovered_error_equation` 从负范数缺陷界真实接入。 -/
theorem sipg_matrix_convergence {C : ℕ} (A : Matrix (Fin C) (Fin C) ℝ)
    (uExact u_h rhs : Fin C → ℝ) (hh : A *ᵥ u_h = rhs)
    (c Ccons h : ℝ) (k : ℕ)
    (hcoer : Coercive (fun v w => dotProduct (A *ᵥ v) w) (fun v => ‖v‖) c)
    (hc : 0 < c) (hC : 0 ≤ Ccons) (hh0 : 0 ≤ h)
    (hconsd : DualConsistencyK A uExact rhs Ccons h k) :
    ‖uExact - u_h‖ ≤ (Ccons / c) * h ^ k :=
  coercive_convergence (fun v w => dotProduct (A *ᵥ v) w) (fun v => ‖v‖)
    uExact u_h c Ccons h k hcoer hc hC hh0
    (consistent_of_dual A uExact u_h rhs hh Ccons h k hconsd)

end HOFVM

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms coercive_convergence
#print axioms coercive_convergence_order2
#print axioms dgNorm_uniform_field
#print axioms HOFVM.sipg_conditional_convergence
#print axioms HOFVM.face_lower_bound_of_gradCtrl
#print axioms HOFVM.consistent_of_dual
#print axioms HOFVM.sipg_matrix_convergence
