/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
全局 L² 收敛的对偶腿（Aubin–Nitsche）—— statement 优先探针
=========================================================

目标（第三层收敛）：全局 L² 误差界 `‖u−u_h‖_{L²} ≤ C·h^(k+1)`，
由能量范数界（第二层，`HOFVM/EndToEnd.lean` 的 `fvm_end_to_end_energy`
`‖e‖_{1,h} ≤ C_E·h^k`）经对偶论证提升一阶。数值证据：P3 实测 L² ≈ 4.3 阶
（k = 3 ⇒ k+1 = 4），正对应这条对偶提升，而非能量范数的 k 阶。

数学链（两条互补路线）：
* **路线 A（Aubin–Nitsche 提升，主定理 `l2_error_of_dual`）**：
  `‖e‖²_{L²} = a_h(e,φ) = a_h(e,φ−w₀) + a_h(e,w₀) = a_h(e,φ−w₀)`
  `≤ M·‖e‖_{1,h}·‖φ−w₀‖_{1,h} ≤ M·C_app·C_reg·h·‖e‖_{L²}·‖e‖_{1,h}`
  ⇒ `‖e‖_{L²} ≤ M·C_reg·C_app·h·‖e‖_{1,h} ≤ C·h^(k+1)`。
  非平凡输入（全部命名 binder，如实标注）：
  ① `hdual`：对偶问题可解 `DualProblem`（离散椭圆问题）；
  ② `hdualreg`：对偶正则性 `DualRegularity`，`‖φ‖_{1,h} ≤ C_reg·‖e‖_{L²}`
     （**假设**：椭圆 H² 正则 + Bramble–Hilbert / DG-FVM 对偶标准引理）；
  ③ `happrox`：对偶插值 `DualInterp`，`‖φ−w₀‖_{1,h} ≤ C_app·h·‖φ‖_{1,h}`
     （**假设**，`‖φ−I_hφ‖_{H¹} ≤ C·h·‖φ‖_{H²}` 的离散版）；
  ④ `horth`：离散正交 `a_h(e,w₀)=0`（FEM 为 Galerkin 正交；FVM 中对应
     残差正交缺陷——见路线 B 的无正交替代）；
  ⑤ `hB`（a_h 有界性）+ `ha_sub`（双线性；对 aH **可证**，§5）。
* **路线 B（残差对偶，FVM 自然形式，无需正交/插值，`l2_error_of_dual_residual`）**：
  `‖e‖²_{L²} = a_h(e,φ) = Σ_f D_f·[φ]_f ≤ ‖D/√η‖₂·‖φ‖_{1,h}
   ≤ C_reg·‖D/√η‖₂·‖e‖_{L²}` ⇒ `‖e‖_{L²} ≤ C_reg·‖D/√η‖₂`
  （hrow + 加权 Cauchy–Schwarz（EndToEnd 已证）+ 对偶正则性；全可证）。

诚实边界：L² 提升依赖对偶正则性假设（FVM/DG 误差分析标准）；
无条件 L² 收敛不声称。路线 A 的离散正交在 FVM 中不是恒等式，
路线 B 是它的无正交替代（代价：常数含 `‖D/√η‖₂` 的网格标度）。

只写 /tmp，不改 HOFVM/ 正式文件。
编译：cd /Users/jage/AI/hofvm && lake env lean /tmp/l2_duality.lean
-/
import HOFVM.EndToEnd

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HOFVM.L2DualProbe

open CMath AssembleProbe Matrix HOFVM.EndToEndProbe


/-- 离散 L² 内积（均值场，单位权重）：`(e, w)_{L²,h} = Σ_K e̅_K·w̅_K`。
    `meansOf` 取 0 阶矩，与 `fvm_convergence_l2_of_mean` 的 ℓ² 口径一致。 -/
def l2Inner {C : ℕ} (e w : Fin C → CellMom) : ℝ :=
  ∑ K : Fin C, meansOf e K * meansOf w K

/-- 均值场的离散 L² 范数 `‖e‖_{L²,h} = l2 (meansOf e)`。 -/
noncomputable def l2Of {C : ℕ} (e : Fin C → CellMom) : ℝ :=
  AssembleProbe.l2 (meansOf e)

theorem l2Of_nonneg {C : ℕ} (e : Fin C → CellMom) : 0 ≤ l2Of e :=
  AssembleProbe.l2_nonneg _

/-- **内积-范数恒等**（可证）：`(e, e)_{L²,h} = ‖e‖_{L²,h}²`。 -/
theorem l2Inner_self {C : ℕ} (e : Fin C → CellMom) :
    l2Inner e e = l2Of e ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin C, (meansOf e i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsum : (∑ K : Fin C, meansOf e K * meansOf e K)
      = ∑ i : Fin C, (meansOf e i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq (meansOf e i)).symm
  simp only [l2Inner]
  rw [hsum]
  show (∑ i : Fin C, (meansOf e i) ^ 2)
    = (Real.sqrt (∑ i : Fin C, (meansOf e i) ^ 2)) ^ 2
  exact (Real.sq_sqrt hnn).symm

/-! ## 2. 对偶问题（定义 + 对偶恒等式，可证） -/

/-- **对偶问题（离散形式）**：给定误差 `e`，求 `φ` 使
    `a_h(w, φ) = (e, w)_{L²,h}` 对所有离散测试量 `w` 成立。 -/
def DualProblem {V : Type*} (a : V → V → ℝ) (ip : V → V → ℝ) (e φ : V) : Prop :=
  ∀ w : V, a w φ = ip e w

/-- 对偶问题（HOFVM 实例）：`a_h = aH Λ ηs faces`、`(·,·)_{L²,h} = l2Inner`。 -/
def DualProblemH {C E n k : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ)
    (faces : Fin E → FaceCtx C n k) (e φ : Fin C → CellMom) : Prop :=
  DualProblem (aH Λ ηs faces) l2Inner e φ

/-- **对偶恒等式**（可证）：对偶解在 `w := e` 处实例化得 `(e, e)_{L²} = a_h(e, φ)`。 -/
theorem dual_identity {V : Type*} (a : V → V → ℝ) (ip : V → V → ℝ)
    (e φ : V) (hdual : DualProblem a ip e φ) : ip e e = a e φ :=
  (hdual e).symm

/-! ## 3. 对偶正则性与对偶插值（命名假设，如实标注） -/

/-- **对偶正则性（假设 A-DualReg，命名 binder `hdualreg`）**：
    `‖φ‖_{1,h} ≤ C_reg·‖e‖_{L²}`。

    数学依据：对偶问题 `a_h(w,φ)=(e,w)` 是以 `e` 为数据的椭圆问题；凸域/光滑
    系数下 `‖φ‖_{H²} ≤ C·‖e‖_{L²}`（椭圆 H² 正则），其离散版即本假设——
    FVM/DG 误差分析的标准对偶引理（Bramble–Hilbert 框架；非协调元对偶论证
    Chen & Luskin 1981；FVM 对偶 Ewing–Russell–Wheeler 1983）。
    此处**只声明**（作命名 binder），不从零证明。 -/
def DualRegularity {V : Type*} (a : V → V → ℝ) (ip : V → V → ℝ)
    (nrm l2n : V → ℝ) (C_reg : ℝ) : Prop :=
  ∀ e : V, ∃ φ : V, DualProblem a ip e φ ∧ nrm φ ≤ C_reg * l2n e

/-- **对偶插值（假设 A-DualInterp，Bramble–Hilbert 型，命名 binder `happrox`）**：
    `‖φ − w₀‖_{1,h} ≤ C_app·h·‖φ‖_{1,h}`（存在离散 `w₀` 以 `O(h)` 逼近对偶解）。

    经典来源：`‖φ − I_hφ‖_{H¹} ≤ C·h·‖φ‖_{H²}` 与对偶正则性 `‖φ‖_{H²} ≤ C_reg·‖e‖`
    的合成/离散化。此处作独立命名假设。 -/
def DualInterp {V : Type*} [Sub V] (a : V → V → ℝ) (ip : V → V → ℝ)
    (nrm l2n : V → ℝ) (C_app h : ℝ) : Prop :=
  ∀ e φ : V, DualProblem a ip e φ → ∃ w₀ : V, nrm (φ - w₀) ≤ C_app * h * nrm φ

/-! ## 4. 抽象 Aubin–Nitsche 骨架（可证，0 sorry） -/

/-- **保阶对偶界**（无 h 增益的诚实版本）：对偶恒等式 + 有界性 + 对偶正则性
    ⇒ `‖e‖_{L²} ≤ M·C_reg·‖e‖_{1,h}`。 -
    （不含阶提升；阶提升见 `l2_error_of_dual_abstract` 的正交+插值路线。） -/
theorem l2_le_energy_of_dual {V : Type*} {a : V → V → ℝ} {ip : V → V → ℝ}
    {nrm l2n : V → ℝ} {e φ : V} {M C_reg : ℝ}
    (hipe : ip e e = l2n e ^ 2)
    (hdual : DualProblem a ip e φ)
    (hreg : nrm φ ≤ C_reg * l2n e)
    (hB : ∀ v w : V, |a v w| ≤ M * nrm v * nrm w)
    (hM : 0 ≤ M) (hC : 0 ≤ C_reg) (hn : 0 ≤ nrm e) (hl : 0 ≤ l2n e) :
    l2n e ≤ (M * C_reg) * nrm e := by
  have h1 : l2n e ^ 2 = a e φ := by
    rw [← hipe]; exact dual_identity a ip e φ hdual
  have hkey : l2n e ^ 2 ≤ (M * C_reg) * nrm e * l2n e := by
    have hle : l2n e ^ 2 ≤ |a e φ| := by rw [h1]; exact le_abs_self _
    have h2 : |a e φ| ≤ M * nrm e * nrm φ := hB e φ
    have h3 : M * nrm e * nrm φ ≤ M * nrm e * (C_reg * l2n e) :=
      mul_le_mul_of_nonneg_left hreg (mul_nonneg hM hn)
    have h4 := le_trans hle (le_trans h2 h3)
    have hre : M * nrm e * (C_reg * l2n e) = (M * C_reg) * nrm e * l2n e := by ring
    rw [hre] at h4; exact h4
  by_cases he : l2n e = 0
  · rw [he]
    exact mul_nonneg (mul_nonneg hM hC) hn
  · have hpos : 0 < l2n e := lt_of_le_of_ne hl (Ne.symm he)
    rw [sq] at hkey
    exact (mul_le_mul_iff_left₀ hpos).mp hkey

/-- **Aubin–Nitsche 对偶提升（抽象骨架，0 sorry）**：
    `‖e‖_{L²} ≤ (M·C_reg·C_app)·h·‖e‖_{1,h}`。

    证明链（全为初等步）：
    `‖e‖² = a(e,φ)                    -- 对偶恒等式（w := e）
         = a(e,φ−w₀) + a(e,w₀)        -- 双线性（ha_sub）
         = a(e,φ−w₀)                  -- 离散正交（horth）
         ≤ M·‖e‖₁·‖φ−w₀‖₁            -- 有界性（hB）
         ≤ M·C_app·h·‖φ‖₁·‖e‖₁       -- 对偶插值（happrox）
         ≤ M·C_app·C_reg·h·‖e‖·‖e‖₁  -- 对偶正则性（hreg）
    ⟹ ‖e‖ ≤ M·C_reg·C_app·h·‖e‖₁`（两边除 ‖e‖，‖e‖=0 时平凡）。

    ⚠️ 三个非平凡输入（hB / happrox / horth）是**命名假设**（见 §3 与文件头）；
    ha_sub 对 aH 已证（§5）。`horth` 在 FEM 是 Galerkin 正交；FVM 非协调
    格式中对应残差正交缺陷，见无正交的 `l2_error_of_dual_residual`。 -/
theorem l2_error_of_dual_abstract {V : Type*} [Sub V] {a : V → V → ℝ} {ip : V → V → ℝ}
    {nrm l2n : V → ℝ} {e φ w₀ : V} {M C_reg C_app h : ℝ}
    (hipe : ip e e = l2n e ^ 2)
    (hdual : DualProblem a ip e φ)
    (hreg : nrm φ ≤ C_reg * l2n e)
    (happrox : nrm (φ - w₀) ≤ C_app * h * nrm φ)
    (horth : a e w₀ = 0)
    (hB : ∀ v w : V, |a v w| ≤ M * nrm v * nrm w)
    (ha_sub : ∀ v x y : V, a v (x - y) = a v x - a v y)
    (hM : 0 ≤ M) (hC : 0 ≤ C_reg) (hCa : 0 ≤ C_app) (hh : 0 ≤ h)
    (hn : 0 ≤ nrm e) (hl : 0 ≤ l2n e) :
    l2n e ≤ (M * C_reg * C_app) * h * nrm e := by
  have h1 : l2n e ^ 2 = a e φ := by
    rw [← hipe]; exact dual_identity a ip e φ hdual
  have hsplit : a e φ = a e (φ - w₀) + a e w₀ := by
    have := ha_sub e φ w₀
    linarith
  have h2 : l2n e ^ 2 = a e (φ - w₀) := by
    rw [h1, hsplit, horth, add_zero]
  have happ' : nrm (φ - w₀) ≤ (C_app * h * C_reg) * l2n e := by
    have hCa_h : 0 ≤ C_app * h := mul_nonneg hCa hh
    have hstep : C_app * h * nrm φ ≤ C_app * h * (C_reg * l2n e) :=
      mul_le_mul_of_nonneg_left hreg hCa_h
    have hre : C_app * h * (C_reg * l2n e) = (C_app * h * C_reg) * l2n e := by ring
    exact le_trans happrox (le_trans hstep (le_of_eq hre))
  have hkey : l2n e ^ 2 ≤ ((M * C_reg * C_app) * h * nrm e) * l2n e := by
    have hle : l2n e ^ 2 ≤ |a e (φ - w₀)| := by rw [h2]; exact le_abs_self _
    have h3 : |a e (φ - w₀)| ≤ M * nrm e * nrm (φ - w₀) := hB e (φ - w₀)
    have h4 : M * nrm e * nrm (φ - w₀) ≤ M * nrm e * ((C_app * h * C_reg) * l2n e) :=
      mul_le_mul_of_nonneg_left happ' (mul_nonneg hM hn)
    have h5 := le_trans hle (le_trans h3 h4)
    have hre : M * nrm e * ((C_app * h * C_reg) * l2n e)
        = ((M * C_reg * C_app) * h * nrm e) * l2n e := by ring
    rw [hre] at h5; exact h5
  by_cases he : l2n e = 0
  · rw [he]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM hC) hCa) hh) hn
  · have hpos : 0 < l2n e := lt_of_le_of_ne hl (Ne.symm he)
    rw [sq] at hkey
    exact (mul_le_mul_iff_left₀ hpos).mp hkey

/-- **阶提升推论**：`‖e‖_{L²} ≤ K·h·‖e‖_{1,h}` 且 `‖e‖_{1,h} ≤ C_E·h^k`
    ⇒ `‖e‖_{L²} ≤ (K·C_E)·h^(k+1)`（k+1 阶）。 -/
theorem l2_lift_of_energy_bound {l2nE nrmE K C_E h : ℝ} {k : ℕ}
    (hlift : l2nE ≤ K * h * nrmE)
    (henergy : nrmE ≤ C_E * h ^ k)
    (hK : 0 ≤ K) (hh : 0 ≤ h) :
    l2nE ≤ (K * C_E) * h ^ (k + 1) := by
  have h1 : K * h * nrmE ≤ K * h * (C_E * h ^ k) :=
    mul_le_mul_of_nonneg_left henergy (mul_nonneg hK hh)
  have h2 : K * h * (C_E * h ^ k) = (K * C_E) * h ^ (k + 1) := by
    rw [pow_succ']
    ring
  calc l2nE ≤ K * h * nrmE := hlift
    _ ≤ K * h * (C_E * h ^ k) := h1
    _ = (K * C_E) * h ^ (k + 1) := h2

/-! ## 5. aH 对第二宗量的减法线性（可证；对偶拆项用） -/

theorem cellMom_sub_u (a b : CellMom) : (a - b).u = a.u - b.u := rfl
theorem cellMom_sub_m0 (a b : CellMom) : (a - b).m 0 = a.m 0 - b.m 0 := rfl
theorem cellMom_sub_m1 (a b : CellMom) : (a - b).m 1 = a.m 1 - b.m 1 := rfl
theorem cellMom_sub_Hxx (a b : CellMom) : (a - b).H.hxx = a.H.hxx - b.H.hxx := rfl
theorem cellMom_sub_Hxy (a b : CellMom) : (a - b).H.hxy = a.H.hxy - b.H.hxy := rfl
theorem cellMom_sub_Hyy (a b : CellMom) : (a - b).H.hyy = a.H.hyy - b.H.hyy := rfl

/-- 重构对数据差线性。 -/
theorem reconstruct_sub (a b : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    reconstruct (a - b) v x = reconstruct a v x - reconstruct b v x := by
  simp only [reconstruct, cellMom_sub_u, cellMom_sub_m0, cellMom_sub_m1,
    cellMom_sub_Hxx, cellMom_sub_Hxy, cellMom_sub_Hyy]
  ring

/-- 重构梯度对数据差线性。 -/
theorem gradP_sub (a b : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    gradP (a - b) v x = gradP a v x - gradP b v x := by
  simp only [gradP, cellMom_sub_m0, cellMom_sub_m1,
    cellMom_sub_Hxx, cellMom_sub_Hxy, cellMom_sub_Hyy]
  funext i
  fin_cases i <;>
    simp only [Pi.sub_apply, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> ring

/-- 矩阵-向量作用对向量差线性。 -/
theorem matvec_sub (Λ : Matrix (Fin 2) (Fin 2) ℚ) (b b' : Pt) :
    CMath.CellMatrix.matvec Λ (b - b')
      = CMath.CellMatrix.matvec Λ b - CMath.CellMatrix.matvec Λ b' := by
  funext i
  simp only [CMath.CellMatrix.matvec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- 点积对第一宗量差线性。 -/
theorem dot_sub (x y z : Pt) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply]
  ring

/-- 跳对两侧数据差联合线性。 -/
theorem jump_sub (a a' b b' : CellMom) {n k : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin k → Pt) (τ : Fin k) :
    jump (a - a') (b - b') v σ w τ
      = jump a b v σ w τ - jump a' b' v σ w τ := by
  simp only [jump, reconstruct_sub]
  ring

/-- 平均梯度对两侧数据差联合线性。 -/
theorem avgGrad_sub (a a' b b' : CellMom) (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) :
    avgGrad (a - a') (b - b') Λ v σ w τ
      = avgGrad a b Λ v σ w τ - avgGrad a' b' Λ v σ w τ := by
  simp only [avgGrad, gradP_sub, matvec_sub]
  funext i
  fin_cases i <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.div_apply,
      Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> ring

/-- 单面面型对测试侧（eK, eL）差联合线性。 -/
theorem sipgA_sub (η : ℚ) (dK dL eK eK' eL eL' : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) :
    sipgA η dK dL (eK - eK') (eL - eL') Λ v σ w τ
      = sipgA η dK dL eK eL Λ v σ w τ - sipgA η dK dL eK' eL' Λ v σ w τ := by
  simp only [sipgA, jump_sub, avgGrad_sub, dot_sub]
  ring

/-- 面型对测试场差线性。 -/
theorem faceTerm_sub {C E n k : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ)
    (faces : Fin E → FaceCtx C n k) (v x y : Fin C → CellMom) (f : Fin E) :
    faceTerm Λ ηs faces v (x - y) f
      = faceTerm Λ ηs faces v x f - faceTerm Λ ηs faces v y f := by
  simp only [faceTerm, Pi.sub_apply]
  exact sipgA_sub (ηs f) (v (faces f).left) (v (faces f).right)
    (x (faces f).left) (y (faces f).left) (x (faces f).right) (y (faces f).right)
    Λ (faces f).v (faces f).σ (faces f).w (faces f).τ

/-- **aH 对第二宗量差线性**（AN 拆项的代数内核）：
    `a_h(v, x − y) = a_h(v, x) − a_h(v, y)`。 -/
theorem aH_sub {C E n k : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ)
    (faces : Fin E → FaceCtx C n k) (v x y : Fin C → CellMom) :
    aH Λ ηs faces v (x - y) = aH Λ ηs faces v x - aH Λ ηs faces v y := by
  have hterm : ∀ f : Fin E,
      faceTerm Λ ηs faces v (x - y) f
        = faceTerm Λ ηs faces v x f - faceTerm Λ ηs faces v y f :=
    fun f => faceTerm_sub Λ ηs faces v x y f
  have hq : (∑ f : Fin E, faceTerm Λ ηs faces v (x - y) f)
      = (∑ f : Fin E, faceTerm Λ ηs faces v x f) - (∑ f : Fin E, faceTerm Λ ηs faces v y f) := by
    rw [Finset.sum_congr rfl (fun f _ => hterm f), Finset.sum_sub_distrib]
  simp only [aH, hq, Rat.cast_sub]

/-! ## 6. HOFVM 实例化：主定理与残差对偶副线 -/

/-- **主定理（HOFVM 实例，Aubin–Nitsche 对偶提升）**：
    `‖u−u_h‖_{L²,h} ≤ (M·C_reg·C_app)·h·‖u−u_h‖_{1,h}`。

    命名 binder（假设，如实标注）：
    * `hdual`：对偶问题解（`DualProblemH`，离散椭圆可解性）；
    * `hdualreg`：**对偶正则性** `‖φ‖_{1,h} ≤ C_reg·‖e‖_{L²}`（假设 A-DualReg，
      椭圆 H² 正则 / Bramble–Hilbert / DG-FVM 对偶标准引理）；
    * `happrox`：对偶插值 `‖φ−w₀‖_{1,h} ≤ C_app·h·‖φ‖_{1,h}`（假设 A-DualInterp）；
    * `horth`：离散正交 `a_h(e, w₀) = 0`（FEM Galerkin 正交的离散类比；
      FVM 非协调情形用 `l2_error_of_dual_residual`）；
    * `hB`：a_h 在能量范数下的有界性（假设；注意 energyNorm 是跳半范数，
      全局多项式矩场在其核中而 avgGrad ≠ 0，故对 aH 该界只可能在商空间/
      零均值子空间口径成立，见 `no_l2_energyNorm_equivalence` 一节的同型障碍）。 -/
theorem l2_error_of_dual {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (uExact u_h φ w₀ : Fin C → CellMom) (M C_reg C_app h : ℝ)
    (hdual : DualProblem (aH Λ ηs faces) l2Inner (uExact - u_h) φ)
    (hdualreg : energyNorm faces ηs φ ≤ C_reg * l2Of (uExact - u_h))
    (happrox : energyNorm faces ηs (φ - w₀) ≤ C_app * h * energyNorm faces ηs φ)
    (horth : aH Λ ηs faces (uExact - u_h) w₀ = 0)
    (hB : ∀ v w : Fin C → CellMom,
      |aH Λ ηs faces v w| ≤ M * energyNorm faces ηs v * energyNorm faces ηs w)
    (hM : 0 ≤ M) (hC : 0 ≤ C_reg) (hCa : 0 ≤ C_app) (hh : 0 ≤ h) :
    l2Of (uExact - u_h)
      ≤ (M * C_reg * C_app) * h * energyNorm faces ηs (uExact - u_h) := by
  have hipe : l2Inner (uExact - u_h) (uExact - u_h)
      = l2Of (uExact - u_h) ^ 2 := l2Inner_self (uExact - u_h)
  have hsub : ∀ v x y : Fin C → CellMom,
      aH Λ ηs faces v (x - y) = aH Λ ηs faces v x - aH Λ ηs faces v y :=
    fun v x y => aH_sub Λ ηs faces v x y
  have hnn : 0 ≤ energyNorm faces ηs (uExact - u_h) := by
    show 0 ≤ dgNorm _ _ _
    exact dgNorm_nonneg _ _ _
  exact l2_error_of_dual_abstract hipe hdual hdualreg happrox horth hB hsub
    hM hC hCa hh hnn (l2Of_nonneg _)

/-- **主定理·阶形式（k+1 阶 L² 收敛）**：能量范数界 `‖e‖_{1,h} ≤ C_E·h^k`
    + 对偶提升 ⇒ `‖e‖_{L²,h} ≤ ((M·C_reg·C_app)·C_E)·h^(k+1)`。

    与 `HOFVM/EndToEnd.lean` 的 `fvm_end_to_end_energy`
    （`C_E = √F·Cface/√ηmin / c`，`k = 3`）接线即得 raw `h^4` 口径；
    有效阶受面基数 `√F` 的 h-标度影响（假设账本 B1），与能量腿同源。 -/
theorem l2_error_of_dual_k1 {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (uExact u_h φ w₀ : Fin C → CellMom) (M C_reg C_app h C_E : ℝ) (k : ℕ)
    (hdual : DualProblem (aH Λ ηs faces) l2Inner (uExact - u_h) φ)
    (hdualreg : energyNorm faces ηs φ ≤ C_reg * l2Of (uExact - u_h))
    (happrox : energyNorm faces ηs (φ - w₀) ≤ C_app * h * energyNorm faces ηs φ)
    (horth : aH Λ ηs faces (uExact - u_h) w₀ = 0)
    (hB : ∀ v w : Fin C → CellMom,
      |aH Λ ηs faces v w| ≤ M * energyNorm faces ηs v * energyNorm faces ηs w)
    (henergy : energyNorm faces ηs (uExact - u_h) ≤ C_E * h ^ k)
    (hM : 0 ≤ M) (hC : 0 ≤ C_reg) (hCa : 0 ≤ C_app) (hh : 0 ≤ h) (hCE : 0 ≤ C_E) :
    l2Of (uExact - u_h) ≤ ((M * C_reg * C_app) * C_E) * h ^ (k + 1) := by
  have hlift := l2_error_of_dual Λ ηs faces uExact u_h φ w₀ M C_reg C_app h
    hdual hdualreg happrox horth hB hM hC hCa hh
  have hK : 0 ≤ M * C_reg * C_app :=
    mul_nonneg (mul_nonneg hM hC) hCa
  exact l2_lift_of_energy_bound hlift henergy hK hh

/-! ## 6b. 残差对偶副线（FVM 自然形式，无需正交/插值） -/

/-- 分量界 ⇒ `‖D/√η‖₂ ≤ √F·B/√ηmin`（`abs_defectPairing_le_uniform` 内部步的独立版）。 -/
theorem l2_defect_weighted_le_uniform {F : ℕ} (D : Fin F → ℝ) (ηs : Fin F → ℚ)
    (B ηmin : ℝ) (hD : ∀ f : Fin F, |D f| ≤ B)
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ))
    (hB : 0 ≤ B) (hηminpos : 0 < ηmin) :
    AssembleProbe.l2 (fun f : Fin F => D f / Real.sqrt (((ηs f : ℚ) : ℝ)))
      ≤ Real.sqrt (F : ℝ) * B / Real.sqrt ηmin := by
  have hwp : ∀ f : Fin F, 0 < ((ηs f : ℚ) : ℝ) := fun f => lt_of_lt_of_le hηminpos (hηmin f)
  have hcomp : ∀ f : Fin F,
      |D f / Real.sqrt (((ηs f : ℚ) : ℝ))| ≤ B / Real.sqrt ηmin := by
    intro f
    have hnn : 0 < Real.sqrt (((ηs f : ℚ) : ℝ)) := Real.sqrt_pos.2 (hwp f)
    have hnn0 : 0 < Real.sqrt ηmin := Real.sqrt_pos.2 hηminpos
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [div_le_div_iff₀ hnn hnn0]
    have hcmp : Real.sqrt ηmin ≤ Real.sqrt (((ηs f : ℚ) : ℝ)) :=
      Real.sqrt_le_sqrt (hηmin f)
    exact mul_le_mul (hD f) hcmp (Real.sqrt_nonneg ηmin)
      (le_trans (abs_nonneg _) (hD f))
  have hterm : ∀ f : Fin F,
      (D f / Real.sqrt (((ηs f : ℚ) : ℝ))) ^ 2 ≤ (B / Real.sqrt ηmin) ^ 2 := by
    intro f
    have h := (sq_le_sq₀ (abs_nonneg (D f / Real.sqrt (((ηs f : ℚ) : ℝ))))
      (div_nonneg hB (Real.sqrt_nonneg _))).2 (hcomp f)
    rwa [sq_abs] at h
  have hsum : ∑ f : Fin F, (D f / Real.sqrt (((ηs f : ℚ) : ℝ))) ^ 2
      ≤ ∑ f : Fin F, (B / Real.sqrt ηmin) ^ 2 :=
    Finset.sum_le_sum fun f _ => hterm f
  have hconst : ∑ f : Fin F, (B / Real.sqrt ηmin) ^ 2
      = (F : ℝ) * (B / Real.sqrt ηmin) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : Real.sqrt (∑ f : Fin F, (D f / Real.sqrt (((ηs f : ℚ) : ℝ))) ^ 2)
      ≤ Real.sqrt ((F : ℝ) * (B / Real.sqrt ηmin) ^ 2) :=
    Real.sqrt_le_sqrt (hsum.trans_eq hconst)
  have hsplit : Real.sqrt ((F : ℝ) * (B / Real.sqrt ηmin) ^ 2)
      = Real.sqrt (F : ℝ) * B / Real.sqrt ηmin := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (div_nonneg hB (Real.sqrt_nonneg _))]
    ring
  show AssembleProbe.l2 _ ≤ _
  exact hsq.trans_eq hsplit

/-- **残差对偶（FVM 自然形式，无需正交/插值）**：
    `‖e‖_{L²,h} ≤ C_reg·‖D/√η‖₂`，其中 `a_h(e,·) = defectPairing D ·`（hrow）。

    证明：`‖e‖² = a_h(e,φ) = Σ_f D_f·[φ]_f ≤ ‖D/√η‖₂·‖φ‖_{1,h}
    ≤ C_reg·‖D/√η‖₂·‖e‖`（对偶恒等式 + 加权 Cauchy–Schwarz
    `abs_defectPairing_le` + 对偶正则性）。 -/
theorem l2_error_of_dual_residual {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (hηs : ∀ f : Fin F, 0 < ηs f)
    (uExact u_h φ : Fin C → CellMom) (Dpair : Fin F → ℝ) (C_reg : ℝ)
    (hrow : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hdual : DualProblem (aH Λ ηs faces) l2Inner (uExact - u_h) φ)
    (hdualreg : energyNorm faces ηs φ ≤ C_reg * l2Of (uExact - u_h))
    (hCreg : 0 ≤ C_reg) :
    l2Of (uExact - u_h)
      ≤ C_reg * AssembleProbe.l2 (fun f : Fin F => Dpair f / Real.sqrt (((ηs f : ℚ) : ℝ))) := by
  have hself := l2Inner_self (uExact - u_h)
  have h1 := dual_identity (aH Λ ηs faces) l2Inner (uExact - u_h) φ hdual
  have h2 : aH Λ ηs faces (uExact - u_h) φ = defectPairing Dpair faces φ := hrow φ
  have h3 : l2Of (uExact - u_h) ^ 2 = defectPairing Dpair faces φ := by
    rw [← hself, h1, h2]
  have hCS : |defectPairing Dpair faces φ|
      ≤ AssembleProbe.l2 (fun f : Fin F => Dpair f / Real.sqrt (((ηs f : ℚ) : ℝ)))
          * energyNorm faces ηs φ :=
    abs_defectPairing_le Λ ηs faces hηs Dpair φ
  have hregmul : AssembleProbe.l2 (fun f : Fin F => Dpair f / Real.sqrt (((ηs f : ℚ) : ℝ)))
          * energyNorm faces ηs φ
      ≤ AssembleProbe.l2 (fun f : Fin F => Dpair f / Real.sqrt (((ηs f : ℚ) : ℝ)))
          * (C_reg * l2Of (uExact - u_h)) :=
    mul_le_mul_of_nonneg_left hdualreg (AssembleProbe.l2_nonneg _)
  have hkey : l2Of (uExact - u_h) ^ 2
      ≤ (C_reg * AssembleProbe.l2 (fun f : Fin F => Dpair f / Real.sqrt (((ηs f : ℚ) : ℝ))))
          * l2Of (uExact - u_h) := by
    have hle : l2Of (uExact - u_h) ^ 2 ≤ |defectPairing Dpair faces φ| := by
      rw [h3]; exact le_abs_self _
    have h5 := le_trans hle (le_trans hCS hregmul)
    have hre : AssembleProbe.l2 (fun f : Fin F => Dpair f / Real.sqrt (((ηs f : ℚ) : ℝ)))
            * (C_reg * l2Of (uExact - u_h))
        = (C_reg * AssembleProbe.l2 (fun f : Fin F => Dpair f / Real.sqrt (((ηs f : ℚ) : ℝ))))
            * l2Of (uExact - u_h) := by ring
    rw [hre] at h5; exact h5
  by_cases he0 : l2Of (uExact - u_h) = 0
  · rw [he0]
    exact mul_nonneg hCreg (AssembleProbe.l2_nonneg _)
  · have hpos : 0 < l2Of (uExact - u_h) :=
      lt_of_le_of_ne (l2Of_nonneg _) (Ne.symm he0)
    rw [sq] at hkey
    exact (mul_le_mul_iff_left₀ hpos).mp hkey

/-- **残差对偶·统一缺陷界版**：`|D_f| ≤ B`、`η_f ≥ ηmin > 0` ⇒
    `‖e‖_{L²,h} ≤ C_reg·(√F·B/√ηmin)`（h^(k+1) 口径见 `hD : |D_f| ≤ B·h^(k+1)` 的实例）。 -/
theorem l2_error_of_dual_residual_uniform {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (hηs : ∀ f : Fin F, 0 < ηs f)
    (uExact u_h φ : Fin C → CellMom) (Dpair : Fin F → ℝ) (C_reg B ηmin : ℝ)
    (hrow : ∀ v : Fin C → CellMom,
      aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v)
    (hdual : DualProblem (aH Λ ηs faces) l2Inner (uExact - u_h) φ)
    (hdualreg : energyNorm faces ηs φ ≤ C_reg * l2Of (uExact - u_h))
    (hCreg : 0 ≤ C_reg)
    (hD : ∀ f : Fin F, |Dpair f| ≤ B)
    (hηmin : ∀ f : Fin F, ηmin ≤ ((ηs f : ℚ) : ℝ))
    (hB : 0 ≤ B) (hηminpos : 0 < ηmin) :
    l2Of (uExact - u_h) ≤ C_reg * (Real.sqrt (F : ℝ) * B / Real.sqrt ηmin) := by
  have h1 := l2_error_of_dual_residual Λ ηs faces hηs uExact u_h φ Dpair C_reg
    hrow hdual hdualreg hCreg
  have h2 := l2_defect_weighted_le_uniform Dpair ηs B ηmin hD hηmin hB hηminpos
  have hnn : 0 ≤ C_reg := hCreg
  have hmul := mul_le_mul_of_nonneg_left h2 hnn
  exact le_trans h1 hmul

/-! ## 7. 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx -/

#print axioms l2Inner_self
#print axioms dual_identity
#print axioms l2_le_energy_of_dual
#print axioms l2_error_of_dual_abstract
#print axioms l2_lift_of_energy_bound
#print axioms reconstruct_sub
#print axioms gradP_sub
#print axioms matvec_sub
#print axioms dot_sub
#print axioms jump_sub
#print axioms avgGrad_sub
#print axioms sipgA_sub
#print axioms faceTerm_sub
#print axioms aH_sub
#print axioms l2_error_of_dual
#print axioms l2_error_of_dual_k1
#print axioms l2_defect_weighted_le_uniform
#print axioms l2_error_of_dual_residual
#print axioms l2_error_of_dual_residual_uniform

end HOFVM.L2DualProbe
