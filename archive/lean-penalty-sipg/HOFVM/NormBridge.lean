/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
探针：范数接线 —— energyNorm（跳范数）口径的统一收敛定理 + 与 ℓ2 的确切关系

编译：cd /Users/jage/AI/hofvm && lake env lean /tmp/norm_bridge.lean

问题：强制性腿 `hbridge : Coercive (aH Λ ηs faces) (energyNorm faces ηs) c`
给的 norm 是 energyNorm（跳加权 ℓ2），一致性腿（`DualConsistencyK_l2` /
`FVMConvergence.fvm_convergence_l2`）给的 norm 是 `AssembleProbe.l2`（裸 ℓ2）。

结论（本探针）：
1. `coercive_convergence` 的 norm 是抽象参数，最干净的接线是**最终定理直接取
   energyNorm**（第 2 节）：`fvm_convergence_energy` + 与 `hbridge` 的组合定理。
2. energyNorm 与 l2 **不可等价**（第 3 节，定理级证据）：energyNorm 是跳半范数，
   常数场在其核内（`energyNorm_constField_zero`），故 `l2 ≤ C·energyNorm` 对任何 C
   都假（`not_l2_le_energyNorm` / `no_l2_energyNorm_equivalence`）；
   反向 `energyNorm ≤ 2√(Ση)·l2` 成立（`energyNorm_constField_le_l2`）。
3. energyNorm 口径的一致性强于 l2 口径：它蕴含缺陷消没于核（离散守恒，
   `aH_consistent_kills_constants`）。
-/
import HOFVM.FVMConvergence


/-- **免实例汇总核心**：`c·nrm(err)² ≤ a_h(err,err)` 且 `|a_h(err,v)| ≤ Ccons·h^k·nrm(v)`
    ⇒ `nrm(err) ≤ (Ccons/c)·h^k`。对任意 `V` 成立，无需 `AddCommGroup`。 -/
theorem coercive_convergence_err {V : Type*} (a_h : V → V → ℝ) (nrm : V → ℝ)
    (err : V) (c Ccons h : ℝ) (k : ℕ)
    (hcoer : Coercive a_h nrm c) (hc : 0 < c) (hC : 0 ≤ Ccons) (hh : 0 ≤ h)
    (hcons : ∀ v : V, |a_h err v| ≤ Ccons * h ^ k * nrm v) :
    nrm err ≤ (Ccons / c) * h ^ k := by
  have hkey : c * nrm err ^ 2 ≤ Ccons * h ^ k * nrm err := by
    calc
      c * nrm err ^ 2 ≤ a_h err err := hcoer err
      _ ≤ |a_h err err| := le_abs_self _
      _ ≤ Ccons * h ^ k * nrm err := hcons err
  have hpow : 0 ≤ h ^ k := pow_nonneg hh k
  have hnn : 0 ≤ nrm err := by
    by_contra hnot
    have hneg : nrm err < 0 := not_le.mp hnot
    have h1 : Ccons * h ^ k * nrm err ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC hpow) (le_of_lt hneg)
    have h2 : 0 < c * nrm err ^ 2 :=
      mul_pos hc (sq_pos_of_ne_zero (ne_of_lt hneg))
    linarith
  by_cases he : nrm err = 0
  · rw [he]
    exact mul_nonneg (div_nonneg hC (le_of_lt hc)) hpow
  · have hpos : 0 < nrm err := lt_of_le_of_ne hnn (Ne.symm he)
    have hkey' : c * nrm err ≤ Ccons * h ^ k := by
      have h := hkey
      rw [sq, ← mul_assoc] at h
      exact (mul_le_mul_iff_left₀ hpos).mp h
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).2
    linarith [hkey']

/-- **汇总定理（免 AddCommGroup 版）**：`Consistent` 口径与 `coercive_convergence`
    完全一致，但只要求 `[Sub V]`（`Consistent` 本身的实例需求）。 -/
theorem convergence_of_coercive_consistent {V : Type*} [Sub V]
    (a_h : V → V → ℝ) (nrm : V → ℝ) (uExact u_h : V) (c Ccons h : ℝ) (k : ℕ)
    (hcoer : Coercive a_h nrm c) (hc : 0 < c) (hC : 0 ≤ Ccons) (hh : 0 ≤ h)
    (hcons : Consistent a_h uExact u_h nrm Ccons h k) :
    nrm (uExact - u_h) ≤ (Ccons / c) * h ^ k :=
  coercive_convergence_err a_h nrm (uExact - u_h) c Ccons h k hcoer hc hC hh hcons

/-! ## 1. CellMom 的减法实例

`Consistent` 需要 `[Sub V]`；`CellMom` 目前只有 `Add`（ConsistencyBound）。
逐分量减法使 `Consistent (aH Λ ηs faces) uExact u_h (energyNorm faces ηs) …`
在 `V := Fin C → CellMom` 上可陈述。 -/

namespace HOFVM

open CMath

/-- `CellMom` 逐分量减法。 -/
def CellMom.sub (a b : CellMom) : CellMom :=
  ⟨a.u - b.u, a.m - b.m, ⟨a.H.hxx - b.H.hxx, a.H.hxy - b.H.hxy, a.H.hyy - b.H.hyy⟩⟩

instance : Sub CellMom := ⟨CellMom.sub⟩

/-! ## 2. 主定理：energyNorm 口径的统一收敛定理

**范数接线**：强制性腿（`hbridge : Coercive (aH Λ ηs faces) (energyNorm faces ηs) …`）
与一致性腿在**同一范数** `energyNorm faces ηs` 下组合，直接代入
`coercive_convergence` 的抽象 norm 参数。 -/

/-- **主定理**（energyNorm 口径）：强制性 + 一致性（energyNorm 口径）
    ⇒ `energyNorm(u−u_h) ≤ (Ccons/c)·h^k`。 -/
theorem fvm_convergence_energy {C E n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (ηs : Fin E → ℚ) (faces : Fin E → FaceCtx C n p)
    (uExact u_h : Fin C → CellMom) (c Ccons h : ℝ) (k : ℕ)
    (hcoer : Coercive (aH Λ ηs faces) (energyNorm faces ηs) c)
    (hc : 0 < c) (hC : 0 ≤ Ccons) (hh : 0 ≤ h)
    (hcons : Consistent (aH Λ ηs faces) uExact u_h (energyNorm faces ηs) Ccons h k) :
    energyNorm faces ηs (uExact - u_h) ≤ (Ccons / c) * h ^ k :=
  convergence_of_coercive_consistent (aH Λ ηs faces) (energyNorm faces ηs)
    uExact u_h c Ccons h k hcoer hc hC hh hcons

/-- **两腿接线**：`FaceGradCtrl`（经 `hbridge` 给出强制性，norm = energyNorm）
    + energyNorm 口径一致性 ⇒ 收敛界，显式常数 `c = coerConst C_grad ηs hE`。 -/
theorem fvm_convergence_energy_of_gradCtrl {C E n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ) (C_grad : ℚ)
    (faces : Fin E → FaceCtx C n p) (hE : 0 < E) (hC : 0 ≤ C_grad)
    (hηs : ∀ f, 0 < ηs f) (hctrl : FaceGradCtrl)
    (uExact u_h : Fin C → CellMom) (Ccons h : ℝ) (k : ℕ)
    (hc : 0 < (coerConst C_grad ηs hE : ℝ)) (hC2 : 0 ≤ Ccons) (hh : 0 ≤ h)
    (hcons : Consistent (aH Λ ηs faces) uExact u_h (energyNorm faces ηs) Ccons h k) :
    energyNorm faces ηs (uExact - u_h)
      ≤ (Ccons / (coerConst C_grad ηs hE : ℝ)) * h ^ k :=
  fvm_convergence_energy Λ ηs faces uExact u_h (coerConst C_grad ηs hE) Ccons h k
    (hbridge Λ ηs C_grad faces hE hC hηs hctrl) hc hC2 hh hcons

/-- **两腿接线（η 足够大）**：`∀σ, 4·C_grad < η_σ` 经 `hbridge_eta_large`
    给出正强制常数，无需单独假设 `0 < coerConst`。 -/
theorem fvm_convergence_energy_eta_large {C E n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ) (C_grad : ℚ)
    (faces : Fin E → FaceCtx C n p) (hE : 0 < E) (hC : 0 ≤ C_grad)
    (hηs : ∀ f, 0 < ηs f) (hctrl : FaceGradCtrl)
    (hbig : ∀ f : Fin E, 4 * C_grad < ηs f)
    (uExact u_h : Fin C → CellMom) (Ccons h : ℝ) (k : ℕ)
    (hC2 : 0 ≤ Ccons) (hh : 0 ≤ h)
    (hcons : Consistent (aH Λ ηs faces) uExact u_h (energyNorm faces ηs) Ccons h k) :
    energyNorm faces ηs (uExact - u_h)
      ≤ (Ccons / (coerConst C_grad ηs hE : ℝ)) * h ^ k :=
  fvm_convergence_energy_of_gradCtrl Λ ηs C_grad faces hE hC hηs hctrl
    uExact u_h Ccons h k (hbridge_eta_large Λ ηs C_grad faces hE hC hηs hbig) hC2 hh hcons

/-! ## 3. energyNorm 与 l2 的确切关系

**数学事实**：`energyNorm² = Σ_σ η_σ·[p]_σ²`，跳 `[p]_σ = p_K(mid) − p_L(mid)` 是
**两胞重构值之差**，故 energyNorm 是（加权）跳半范数：常数场（每胞同一常数矩）
跳全为零，落在核内。`AssembleProbe.l2` 是全范数（含平均模）。故：

* 前向控制 `energyNorm ≤ C·l2` 成立（定理 `energyNorm_constField_le_l2`）；
* 反向 `l2 ≤ C·energyNorm` 对任何常数 C 都**假**（常数场反例，定理
  `not_l2_le_energyNorm` / `no_l2_energyNorm_equivalence`）；
* 等价需商掉常数核 + Poincaré 型平均模控制（平均模在跳范数里根本不可见）。

常数矩场嵌入标量场：`constField u = (每胞 ⟨u_K, 0, 0⟩)`，其重构是常值 `u_K`，
故跳恰是标量差 `u_K − u_L`。 -/

/-- 常数矩（0 阶矩 = c，梯度/Hessian 矩为零）。 -/
def constMom (c : ℚ) : CellMom := ⟨c, fun _ => 0, ⟨0, 0, 0⟩⟩

/-- 常数矩的重构就是该常数。 -/
theorem reconstruct_constMom (c : ℚ) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    reconstruct (constMom c) v x = c := by
  simp [constMom, reconstruct]

/-- 标量场到常数矩场的嵌入。 -/
def constField {C : ℕ} (u : Fin C → ℚ) : Fin C → CellMom := fun K => constMom (u K)

/-- 嵌入场的跳 = 标量差。 -/
theorem faceJump_constField {C E n p : ℕ} (faces : Fin E → FaceCtx C n p)
    (u : Fin C → ℚ) (f : Fin E) :
    faceJump faces (constField u) f = u (faces f).left - u (faces f).right := by
  simp only [faceJump, jump, constField, reconstruct_constMom]

/-- **energyNorm 的核非常数场**（半范数证据）：任意常数矩场的 energyNorm 为 0。 -
    （与 `AssembleProbe.l2 (fun _ => 1) = √C > 0` 对照，即得不可等价。） -/
theorem energyNorm_constField_zero {C E n p : ℕ} (faces : Fin E → FaceCtx C n p)
    (ηs : Fin E → ℚ) (hηs : ∀ f, 0 < ηs f) (c : ℚ) :
    energyNorm faces ηs (constField (fun _ => c)) = 0 := by
  have hsq := energyNorm_sq faces ηs hηs (constField (fun _ => c))
  have hj : ∀ f : Fin E, faceJump faces (constField (fun _ => c)) f = 0 := by
    intro f
    rw [faceJump_constField]
    simp
  have hz : ((∑ f : Fin E, ηs f * faceJump faces (constField (fun _ => c)) f ^ 2 : ℚ) : ℝ)
      = 0 := by
    simp_rw [hj]
    push_cast
    simp
  rw [hz] at hsq
  exact sq_eq_zero_iff.1 hsq

/-- 全 1 标量场的 ℓ2 范数：`l2 1 = √C`。 -/
theorem l2_const_one {C : ℕ} :
    AssembleProbe.l2 (fun _ : Fin C => (1:ℝ)) = Real.sqrt (C : ℝ) := by
  show Real.sqrt (∑ i : Fin C, (1:ℝ) ^ 2) = _
  simp [Finset.sum_const, nsmul_eq_mul]

/-- **反向控制不成立**（常数场反例）：`l2(1) = √C > 0 = K·energyNorm(1)`，
    故 `l2 ≤ K·energyNorm` 对任何 `K` 都假。 -/
theorem not_l2_le_energyNorm {C E n p : ℕ} (hCpos : 0 < C)
    (faces : Fin E → FaceCtx C n p) (ηs : Fin E → ℚ) (hηs : ∀ f, 0 < ηs f) (K : ℝ) :
    ¬ AssembleProbe.l2 (fun _ : Fin C => (1:ℝ))
        ≤ K * energyNorm faces ηs (constField (fun _ => (1:ℚ))) := by
  rw [energyNorm_constField_zero faces ηs hηs 1, l2_const_one, mul_zero]
  exact not_le.mpr (Real.sqrt_pos.2 (Nat.cast_pos.2 hCpos))

/-- **l2 与 energyNorm 不可等价**（主反例）：不存在常数 K 使
    `l2 u ≤ K·energyNorm(constField u)` 对一切标量场成立。 -/
theorem no_l2_energyNorm_equivalence {C E n p : ℕ} (hCpos : 0 < C)
    (faces : Fin E → FaceCtx C n p) (ηs : Fin E → ℚ) (hηs : ∀ f, 0 < ηs f) :
    ¬ ∃ K : ℝ, ∀ u : Fin C → ℚ,
        AssembleProbe.l2 (fun i => ((u i : ℚ) : ℝ))
          ≤ K * energyNorm faces ηs (constField u) := by
  rintro ⟨K, hK⟩
  exact not_l2_le_energyNorm hCpos faces ηs hηs K (by simpa using hK (fun _ => (1:ℚ)))

/-- 嵌入场的 ℓ2 平方 = 标量平方和的强制转换。 -/
theorem l2_cast_sq {C : ℕ} (u : Fin C → ℚ) :
    AssembleProbe.l2 (fun K : Fin C => ((u K : ℚ) : ℝ)) ^ 2
      = ((∑ K : Fin C, u K ^ 2 : ℚ) : ℝ) := by
  have hnn : (0:ℝ) ≤ ∑ i : Fin C, (((u i : ℚ) : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  show (Real.sqrt (∑ i : Fin C, (((u i : ℚ) : ℝ)) ^ 2)) ^ 2 = _
  rw [Real.sq_sqrt hnn]
  push_cast
  rfl

/-- **前向控制**（energyNorm ≤ C·l2）：嵌入场满足
    `energyNorm(constField u) ≤ 2·√(Σ_σ η_σ)·l2(u)`（η_σ > 0）。
    证明链：`(u_K−u_L)² ≤ 4Σ_K u_K²` ⇒ `Ση·[p]² ≤ 4·(Σu²)·(Ση)` ⇒ 开方。 -/
theorem energyNorm_constField_le_l2 {C E n p : ℕ} (faces : Fin E → FaceCtx C n p)
    (ηs : Fin E → ℚ) (hηs : ∀ f, 0 < ηs f) (u : Fin C → ℚ) :
    energyNorm faces ηs (constField u)
      ≤ 2 * Real.sqrt ((∑ f : Fin E, ηs f : ℚ) : ℝ)
          * AssembleProbe.l2 (fun K : Fin C => ((u K : ℚ) : ℝ)) := by
  have hq : (∑ f : Fin E, ηs f * (u (faces f).left - u (faces f).right) ^ 2)
      ≤ 4 * (∑ K : Fin C, u K ^ 2) * (∑ f : Fin E, ηs f) := by
    have hface : ∀ f : Fin E, (u (faces f).left - u (faces f).right) ^ 2
        ≤ 4 * ∑ K : Fin C, u K ^ 2 := by
      intro f
      have hl : u (faces f).left ^ 2 ≤ ∑ K : Fin C, u K ^ 2 :=
        Finset.single_le_sum (fun K _ => sq_nonneg _) (Finset.mem_univ _)
      have hr : u (faces f).right ^ 2 ≤ ∑ K : Fin C, u K ^ 2 :=
        Finset.single_le_sum (fun K _ => sq_nonneg _) (Finset.mem_univ _)
      nlinarith [sq_nonneg (u (faces f).left + u (faces f).right)]
    calc (∑ f : Fin E, ηs f * (u (faces f).left - u (faces f).right) ^ 2)
        ≤ ∑ f : Fin E, ηs f * (4 * ∑ K : Fin C, u K ^ 2) :=
          Finset.sum_le_sum fun f _ =>
            mul_le_mul_of_nonneg_left (hface f) (le_of_lt (hηs f))
      _ = (∑ f : Fin E, ηs f) * (4 * ∑ K : Fin C, u K ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = 4 * (∑ K : Fin C, u K ^ 2) * (∑ f : Fin E, ηs f) := by ring
  have hsqE : energyNorm faces ηs (constField u) ^ 2
      = ((∑ f : Fin E, ηs f * (u (faces f).left - u (faces f).right) ^ 2 : ℚ) : ℝ) := by
    have h := energyNorm_sq faces ηs hηs (constField u)
    simp_rw [faceJump_constField] at h
    exact h
  have hcast : ((∑ f : Fin E, ηs f * (u (faces f).left - u (faces f).right) ^ 2 : ℚ) : ℝ)
      ≤ ((4 * (∑ K : Fin C, u K ^ 2) * (∑ f : Fin E, ηs f) : ℚ) : ℝ) :=
    Rat.cast_le.mpr hq
  have hEta : (0:ℝ) ≤ ((∑ f : Fin E, ηs f : ℚ) : ℝ) :=
    Rat.cast_nonneg.mpr (Finset.sum_nonneg fun f _ => le_of_lt (hηs f))
  have hnn1 : 0 ≤ energyNorm faces ηs (constField u) := by
    show 0 ≤ dgNorm _ _ _
    exact dgNorm_nonneg _ _ _
  have hnn2 : 0 ≤ 2 * Real.sqrt ((∑ f : Fin E, ηs f : ℚ) : ℝ)
      * AssembleProbe.l2 (fun K : Fin C => ((u K : ℚ) : ℝ)) := by
    have := AssembleProbe.l2_nonneg (fun K : Fin C => ((u K : ℚ) : ℝ))
    positivity
  refine (sq_le_sq₀ hnn1 hnn2).mp ?_
  calc energyNorm faces ηs (constField u) ^ 2
      = ((∑ f : Fin E, ηs f * (u (faces f).left - u (faces f).right) ^ 2 : ℚ) : ℝ) := hsqE
    _ ≤ ((4 * (∑ K : Fin C, u K ^ 2) * (∑ f : Fin E, ηs f) : ℚ) : ℝ) := hcast
    _ = 4 * ((∑ K : Fin C, u K ^ 2 : ℚ) : ℝ) * ((∑ f : Fin E, ηs f : ℚ) : ℝ) := by
        push_cast
        ring
    _ = 4 * ((∑ f : Fin E, ηs f : ℚ) : ℝ)
          * AssembleProbe.l2 (fun K : Fin C => ((u K : ℚ) : ℝ)) ^ 2 := by
        rw [l2_cast_sq]
        ring
    _ = (2 * Real.sqrt ((∑ f : Fin E, ηs f : ℚ) : ℝ)
          * AssembleProbe.l2 (fun K : Fin C => ((u K : ℚ) : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hEta]
        ring

/-! ## 4. 一致性在核上的消没（离散守恒）

energyNorm 口径的一致性 `|a_h(e,v)| ≤ Ccons·h^k·energyNorm(v)` 取 v 在核内
（常数场）⇒ 右端为 0 ⇒ `a_h(e, 常数) = 0`：**缺陷正交于常数 = 离散守恒**。
这正是 energyNorm 口径比 l2 口径强的地方，也是 FVM 守恒性的代数痕迹。 -/

/-- 一致性缺陷消没于半范数核。 -
    （对任意 `nrm` 成立；代入 energyNorm + 常数场即得守恒。） -/
theorem consistent_vanish_on_kernel {V : Type*} [Sub V]
    (a_h : V → V → ℝ) (nrm : V → ℝ) (uExact u_h : V) (Ccons h : ℝ) (k : ℕ)
    (hcons : Consistent a_h uExact u_h nrm Ccons h k) {v : V} (hv : nrm v = 0) :
    a_h (uExact - u_h) v = 0 := by
  have h := hcons v
  rw [hv, mul_zero] at h
  exact abs_nonpos_iff.1 h

/-- **离散守恒（energyNorm 口径）**：energyNorm 一致性 ⇒
    `aH(u−u_h, 常数场) = 0`。 -/
theorem aH_consistent_kills_constants {C E n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (ηs : Fin E → ℚ) (faces : Fin E → FaceCtx C n p) (hηs : ∀ f, 0 < ηs f)
    (uExact u_h : Fin C → CellMom) (Ccons h : ℝ) (k : ℕ)
    (hcons : Consistent (aH Λ ηs faces) uExact u_h (energyNorm faces ηs) Ccons h k) :
    aH Λ ηs faces (uExact - u_h) (constField (fun _ => (1:ℚ))) = 0 :=
  consistent_vanish_on_kernel (aH Λ ηs faces) (energyNorm faces ηs)
    uExact u_h Ccons h k hcons
    (energyNorm_constField_zero faces ηs hηs 1)

end HOFVM

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms coercive_convergence_err
#print axioms convergence_of_coercive_consistent
#print axioms HOFVM.fvm_convergence_energy
#print axioms HOFVM.fvm_convergence_energy_of_gradCtrl
#print axioms HOFVM.fvm_convergence_energy_eta_large
#print axioms HOFVM.reconstruct_constMom
#print axioms HOFVM.faceJump_constField
#print axioms HOFVM.energyNorm_constField_zero
#print axioms HOFVM.l2_const_one
#print axioms HOFVM.not_l2_le_energyNorm
#print axioms HOFVM.no_l2_energyNorm_equivalence
#print axioms HOFVM.l2_cast_sq
#print axioms HOFVM.energyNorm_constField_le_l2
#print axioms HOFVM.consistent_vanish_on_kernel
#print axioms HOFVM.aH_consistent_kills_constants
