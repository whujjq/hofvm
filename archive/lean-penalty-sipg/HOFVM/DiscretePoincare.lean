/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
离散 Poincaré 引理编排（ℝ 层）—— statement 优先，证明作假设（binder）。
探针：只写 /tmp，不改 HOFVM/ 正式文件。
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Calculus.Gradient.Basic


open MeasureTheory Real

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {α : Type*} [NormedAddCommGroup α] [InnerProductSpace ℝ α] [CompleteSpace α]
  [MeasureSpace α]

/-! ## 0. ℝ 层 L² 基础设施（单元平均 / 振荡 / 梯度范数） -/

/-- `f` 在 `K` 上的 L² 范数 `‖f‖_{L²(K)} = (∫_K ‖f‖²)^{1/2}`（实值，lintegral 版）。 -/
noncomputable def L2NormOn (f : α → ℝ) (K : Set α) : ℝ :=
  Real.sqrt ((∫⁻ x in K, ENNReal.ofReal (f x ^ 2) ∂volume).toReal)

/-- 单元平均 `v̄_K = ⨍_K v`。 -/
noncomputable def cellAvg (v : α → ℝ) (K : Set α) : ℝ :=
  MeasureTheory.average (volume.restrict K) v

/-- 单元振荡 `‖v - v̄_K‖_{L²(K)}`。 -/
noncomputable def oscL2 (v : α → ℝ) (K : Set α) : ℝ :=
  L2NormOn (fun x => v x - cellAvg v K) K

/-- 梯度 L² 范数 `‖∇v‖_{L²(K)}`（`v` 光滑，`∇v = gradient v`）。 -/
noncomputable def gradL2 (v : α → ℝ) (K : Set α) : ℝ :=
  L2NormOn (fun x => ‖gradient v x‖) K

theorem L2NormOn_nonneg (f : α → ℝ) (K : Set α) : 0 ≤ L2NormOn f K :=
  Real.sqrt_nonneg _

theorem oscL2_nonneg (v : α → ℝ) (K : Set α) : 0 ≤ oscL2 v K :=
  L2NormOn_nonneg _ _

theorem gradL2_nonneg (v : α → ℝ) (K : Set α) : 0 ≤ gradL2 v K :=
  L2NormOn_nonneg _ _

/-! ## 1. 单元平均离散 Poincaré（ℝ 层，作假设） -/

/-- **离散 Poincaré**（单元平均版）：对光滑 `v`、形状正则单元 `K`（直径 `h`），
    `‖v - v̄_K‖_{L²(K)} ≤ C_p · h · ‖∇v‖_{L²(K)}`，常数 `C_p = C_p(形状正则比)`。

    这是 FVM 文献的标准引理。此处**只声明**（作归约的 binder），不从零证明。 -/
noncomputable def DiscretePoincare (C_p h : ℝ) (K : Set α) (v : α → ℝ) : Prop :=
  oscL2 v K ≤ C_p * h * gradL2 v K

/-! ## 2. 面值控制（面中点值 − 单元平均 受梯度 × h 控制） -/

/-- **面值控制**：面中点值 `v(x_σ)` 与单元平均 `v̄_K` 之差受 `C_f · h · ‖∇v‖` 控制。
    （面平均版同型：把 `v(x_σ)` 换成 `⨍_face v`。）这是 `hgrad_ctrl` 需要的
    「面值 ↔ 单元平均」桥，由 Trace 不等式 + 离散 Poincaré 得到。 -/
noncomputable def FaceValueControl (C_f h : ℝ) (K : Set α) (v : α → ℝ) (xσ : α) : Prop :=
  |v xσ - cellAvg v K| ≤ C_f * h * gradL2 v K

/-- **Trace 型不等式**（假设）：面中点值与平均之差受振荡 `‖v - v̄‖_{L²}` 控制。
    `C_t = C_t(形状正则)`。证明属 Trace 不等式，留后续。 -/
def TraceIneq (C_t : ℝ) (K : Set α) (v : α → ℝ) (xσ : α) : Prop :=
  |v xσ - cellAvg v K| ≤ C_t * oscL2 v K

/-- **面值控制 ← 离散 Poincaré + Trace**（statement 级，`hpoincare` 真正参与）：
    `|v(x_σ) - v̄_K| ≤ (C_t·C_p)·h·‖∇v‖`。 -/
theorem face_value_bound_of_poincare
    (C_p C_t h : ℝ) (K : Set α) (v : α → ℝ) (xσ : α)
    (hCt : 0 ≤ C_t) (hCp : 0 ≤ C_p) (hpos : 0 ≤ h)
    (hpoincare : DiscretePoincare C_p h K v)
    (htrace : TraceIneq C_t K v xσ) :
    FaceValueControl (C_t * C_p) h K v xσ := by
  have hp : oscL2 v K ≤ C_p * h * gradL2 v K := hpoincare
  have hgr : 0 ≤ gradL2 v K := gradL2_nonneg v K
  calc |v xσ - cellAvg v K| ≤ C_t * oscL2 v K := htrace
    _ ≤ C_t * (C_p * h * gradL2 v K) := mul_le_mul_of_nonneg_left hp hCt
    _ = (C_t * C_p) * h * gradL2 v K := by ring

/-! ## 3. 归约到 `hgrad_ctrl`（离散 Poincaré 作 binder，真参与） -/

/-- **`hgrad_ctrl`（ℝ 层同型）**：`X² ≤ C_grad·(η·J² + 1)`，
    `X = {{Λ∇p}}·n_σ`（面法向平均梯度）、`J = [p]`（跳）。

    与 `HOFVM/Coercivity.lean` 的 `hgrad_ctrl` 逐项对应：
    `X ↔ dot (avgGrad dK dL Λ v σ w τ) (nstar v σ)`、`J ↔ jump dK dL v σ w τ`，
    形状同为 `X² ≤ C_grad·(η·J² + 1)`。 -/
noncomputable def HgradCtrl (C_grad η X J : ℝ) : Prop :=
  X ^ 2 ≤ C_grad * (η * J ^ 2 + 1)

/-- **归约定理**（statement 级）：`hgrad_ctrl` 由
    *离散 Poincaré* + *形状正则（细网格小性）* + *范数等价* + *离散正则性* 推出。

    各 binder 的角色（证明均属层 5 离散分析，作假设，留后续）：
    * `hpoincare`：离散 Poincaré `‖v - v̄‖ ≤ C_p·h·‖∇v‖`——**吸收振荡**，本定理真用它。
    * `hsmall`：形状正则 + 细网格小性 `c_i·C_p²·h² ≤ 1/2`——保证可吸收。
    * `hnorm`：范数等价（面法向重构梯度 `X` ≤ `C_n·‖∇v‖`）。
    * `hinv`：离散正则性 `‖∇v‖² ≤ c_i·‖v - v̄‖² + c_j·(η·[p]² + 1)`（重构稳定性 / Bramble–Hilbert）。

    归约链（吸收正是离散 Poincaré 的强制性用武之地）：
    `‖∇v‖² ≤ c_i·(C_p h)²·‖∇v‖² + c_j·(η J²+1) --(Poincaré 把 ‖v-v̄‖² 换成 (C_p h)²‖∇v‖²)
           ≤ (1/2)·‖∇v‖² + c_j·(η J²+1)        --(小性吸收)
    ⟹ ‖∇v‖² ≤ 2 c_j·(η J²+1)
    ⟹ X² ≤ C_n²·‖∇v‖² ≤ (2 C_n² c_j)·(η J²+1) = hgrad_ctrl`（`C_grad := 2·C_n²·c_j`）。 -/
theorem hgrad_ctrl_of_poincare
    (C_p C_n c_i c_j η h X J : ℝ) (K : Set α) (v : α → ℝ)
    (hη : 0 < η) (hCp : 0 ≤ C_p) (hpos : 0 < h) (hCn : 0 ≤ C_n)
    (hCi : 0 ≤ c_i) (hCj : 0 ≤ c_j)
    (hpoincare : DiscretePoincare C_p h K v)
    (hsmall : c_i * C_p ^ 2 * h ^ 2 ≤ 1 / 2)
    (hnorm : X ^ 2 ≤ C_n ^ 2 * (gradL2 v K) ^ 2)
    (hinv : (gradL2 v K) ^ 2 ≤ c_i * (oscL2 v K) ^ 2 + c_j * (η * J ^ 2 + 1)) :
    HgradCtrl (2 * C_n ^ 2 * c_j) η X J := by
  have hG : 0 ≤ gradL2 v K := gradL2_nonneg v K
  have hD : 0 ≤ oscL2 v K := oscL2_nonneg v K
  have hp : oscL2 v K ≤ C_p * h * gradL2 v K := hpoincare
  -- (i) 离散 Poincaré 平方：‖v-v̄‖² ≤ (C_p h)²·‖∇v‖²
  have hD2 : oscL2 v K ^ 2 ≤ C_p ^ 2 * h ^ 2 * gradL2 v K ^ 2 := by
    have h1 : oscL2 v K ^ 2 ≤ (C_p * h * gradL2 v K) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg hD,
        abs_of_nonneg (mul_nonneg (mul_nonneg hCp (le_of_lt hpos)) hG)]
      exact hp)
    have h2 : (C_p * h * gradL2 v K) ^ 2 = C_p ^ 2 * h ^ 2 * gradL2 v K ^ 2 := by ring
    rw [← h2]; exact h1
  -- (ii) 吸收：c_i·‖v-v̄‖² ≤ (1/2)·‖∇v‖²
  have hcd : c_i * oscL2 v K ^ 2 ≤ c_i * (C_p ^ 2 * h ^ 2 * gradL2 v K ^ 2) :=
    mul_le_mul_of_nonneg_left hD2 hCi
  have hMG : c_i * (C_p ^ 2 * h ^ 2 * gradL2 v K ^ 2) ≤ (1 / 2 : ℝ) * gradL2 v K ^ 2 := by
    have h' : (c_i * C_p ^ 2 * h ^ 2) * gradL2 v K ^ 2 ≤ (1 / 2 : ℝ) * gradL2 v K ^ 2 :=
      mul_le_mul_of_nonneg_right hsmall (sq_nonneg (gradL2 v K))
    nlinarith [h']
  have hcd2 : c_i * oscL2 v K ^ 2 ≤ (1 / 2 : ℝ) * gradL2 v K ^ 2 := le_trans hcd hMG
  -- (iii) ‖∇v‖² ≤ (1/2)‖∇v‖² + c_j(ηJ²+1) ⟹ ‖∇v‖² ≤ 2 c_j(ηJ²+1)
  have hcomb : gradL2 v K ^ 2 ≤ (1 / 2 : ℝ) * gradL2 v K ^ 2 + c_j * (η * J ^ 2 + 1) := by
    nlinarith [hinv, hcd2]
  have hG2 : gradL2 v K ^ 2 ≤ 2 * c_j * (η * J ^ 2 + 1) := by
    nlinarith [hcomb]
  -- (iv) 面法向梯度 X² ≤ C_n²‖∇v‖² ≤ (2 C_n² c_j)(ηJ²+1)
  have hfin : C_n ^ 2 * gradL2 v K ^ 2 ≤ C_n ^ 2 * (2 * c_j * (η * J ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left hG2 (sq_nonneg C_n)
  have hX : X ^ 2 ≤ C_n ^ 2 * (2 * c_j * (η * J ^ 2 + 1)) := le_trans hnorm hfin
  show X ^ 2 ≤ (2 * C_n ^ 2 * c_j) * (η * J ^ 2 + 1)
  nlinarith [hX]

-- 红灯断言：应仅列标准三项公理，无 sorryAx、无自定义公理
#print axioms face_value_bound_of_poincare
#print axioms hgrad_ctrl_of_poincare
#print axioms DiscretePoincare
#print axioms HgradCtrl
