/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
P3/P4 矩结构与分量界例化探针（/tmp/cellmom_high.lean）
=====================================================

任务：ℚ 代数层的结构泛化 + 分量界例化（收敛第①层「局部重构余项」的代数侧）。
只写本探针，不改 HOFVM/ 正式文件；0 error 0 sorry 后由主代理审后入库。

内容：
1. **矩结构**：`CellMom3`（P3，10 分量 = u + m(2) + H(3) + T(4)）与
   `CellMom4`（P4，15 分量 = 再加 Q(5)），分量数 (k+1)(k+2)/2；
   高阶中心矩 `tauAvg v a b = cellAverage v (ξ₀^a ξ₁^b)`。
2. **平均保持重构**：`reconstructAvg3` / `reconstructAvg4` —— Pk Taylor 多项式
   （阶乘因子 a!b! 与 Python `recovery._moments` 同口径）+ |α|≥2 项减形心
   中心矩 M_α，主定理 `cellAverage_reconstructAvg3/4` 证胞平均恰为 `d.u`；
   `reconstructAvg3_ofP2` / `reconstructAvg4_ofP3` 证与现有 P2 `reconstructAvg`
   兼容（并列新结构、不动 P2）。
3. **分量界**（局部层，与 RemainderBridge 同型）：ℝ 镜像 `reconR3`/`reconR4`
   + 镜像保真 `reconR3_cast`/`reconR4_cast` + 分量界三件套：
   `abs_reconR3_le`（分组形）→ `reconR3_bound_of_component_bounds`
   （Au/Am/AH/AT 分离）→ `segment_recon_remainder3_le_fixed`
   （δu≤Cu·h⁴、δm≤Cm·h³、δH≤CH·h²、δT≤CT·h ⇒ 各阶分离、不丢阶）
   → `segment_recon_remainder3_le_of_geom`（几何缩放下 O(h⁴)）；P4 同理 O(h⁵)。

红灯断言：`lake env lean /tmp/cellmom_high.lean` 退出 0 且无 sorry；
`#print axioms` 仅列标准三项公理。
-/
import HOFVM.RemainderBridge
import HOFVM.AvgReconstruction
import Mathlib.Data.Rat.Cast.Order

namespace HOFVM

open CMath


/-- 三阶导矩（4 分量）：`t30 = ∂³u/∂x³`、`t21 = ∂³u/∂x²∂y`、`t12`、`t03`
    （与 `py/cim_fvm/recovery.py` 的矩 = Taylor 系数 ∂^αu(c) 同口径；
    重构中带阶乘因子 1/(a!b!)）。 -/
structure ThirdMom where
  t30 : ℚ
  t21 : ℚ
  t12 : ℚ
  t03 : ℚ

/-- 四阶导矩（5 分量）：`q40`、`q31`、`q22`、`q13`、`q04`。 -/
structure FourthMom where
  q40 : ℚ
  q31 : ℚ
  q22 : ℚ
  q13 : ℚ
  q04 : ℚ

/-- P3 单元矩：`u`（0 阶）+ `m`（1 阶，2 分量）+ `H`（2 阶，3 分量）
    + `T`（3 阶，4 分量）= **10 分量** = (3+1)(3+2)/2。 -/
structure CellMom3 where
  u : ℚ
  m : Pt
  H : HessMom
  T : ThirdMom

/-- P4 单元矩：P3 + `Q`（4 阶，5 分量）= **15 分量** = (4+1)(4+2)/2。 -/
structure CellMom4 where
  u : ℚ
  m : Pt
  H : HessMom
  T : ThirdMom
  Q : FourthMom

/-- 分量数公式（k+1)(k+2)/2 的 P3 例化 = 10。 -/
theorem cellMom3_count : (3 + 1) * (3 + 2) / 2 = 10 := by norm_num

/-- 分量数公式 (k+1)(k+2)/2 的 P4 例化 = 15。 -/
theorem cellMom4_count : (4 + 1) * (4 + 2) / 2 = 15 := by norm_num

/-! ## 2. 高阶中心矩与 cellAverage 线性分解 -/

/-- 高阶中心矩 `M_{a,b} = |K|⁻¹ ∫_K ξ₀^a ξ₁^b`（同 `cellAverage` 求积口径）。 -/
def tauAvg {n : ℕ} (v : Fin n → Pt) (a b : ℕ) : ℚ :=
  cellAverage v (fun x => xiAvg v x 0 ^ a * xiAvg v x 1 ^ b)

/-! ### triAvg 线性（三边中点求积） -/

theorem triAvg_add (a b c : Pt) (p q : Pt → ℚ) :
    triAvg a b c (fun x => p x + q x) = triAvg a b c p + triAvg a b c q := by
  simp only [triAvg]
  ring

theorem triAvg_sub (a b c : Pt) (p q : Pt → ℚ) :
    triAvg a b c (fun x => p x - q x) = triAvg a b c p - triAvg a b c q := by
  simp only [triAvg]
  ring

theorem triAvg_mul_const (k : ℚ) (p : Pt → ℚ) (a b c : Pt) :
    triAvg a b c (fun x => k * p x) = k * triAvg a b c p := by
  simp only [triAvg]
  ring

theorem triAvg_div_const (p : Pt → ℚ) (k : ℚ) (a b c : Pt) :
    triAvg a b c (fun x => p x / k) = triAvg a b c p / k := by
  simp only [triAvg]
  ring

theorem triAvg_const (q : ℚ) (a b c : Pt) :
    triAvg a b c (fun _ => q) = q := by
  simp only [triAvg]
  field_simp
  ring

/-! ### cellAverage 线性（平均保持的代数内核） -/

theorem cellAverage_add {n : ℕ} (v : Fin n → Pt) (p q : Pt → ℚ) :
    cellAverage v (fun x => p x + q x) = cellAverage v p + cellAverage v q := by
  have hterm : ∀ σ : Fin n,
      ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) (fun x => p x + q x)
        = ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) p
          + ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) q := by
    intro σ
    rw [triAvg_add]
    ring
  simp only [cellAverage]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, add_div]

theorem cellAverage_sub {n : ℕ} (v : Fin n → Pt) (p q : Pt → ℚ) :
    cellAverage v (fun x => p x - q x) = cellAverage v p - cellAverage v q := by
  have hterm : ∀ σ : Fin n,
      ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) (fun x => p x - q x)
        = ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) p
          - ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) q := by
    intro σ
    rw [triAvg_sub]
    ring
  simp only [cellAverage]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, sub_div]

theorem cellAverage_mul_const_left {n : ℕ} (v : Fin n → Pt) (k : ℚ) (p : Pt → ℚ) :
    cellAverage v (fun x => k * p x) = k * cellAverage v p := by
  have hterm : ∀ σ : Fin n,
      ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) (fun x => k * p x)
        = k * (ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) p) := by
    intro σ
    rw [triAvg_mul_const]
    ring
  simp only [cellAverage]
  simp_rw [hterm]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem cellAverage_div_const {n : ℕ} (v : Fin n → Pt) (p : Pt → ℚ) (k : ℚ) :
    cellAverage v (fun x => p x / k) = cellAverage v p / k := by
  have hterm : ∀ σ : Fin n,
      ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) (fun x => p x / k)
        = (ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) p) / k := by
    intro σ
    rw [triAvg_div_const, ← mul_div_assoc]
  simp only [cellAverage]
  simp_rw [hterm]
  rw [← Finset.sum_div]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem cellAverage_const {n : ℕ} {v : Fin n → Pt} (hA : area v ≠ 0) (q : ℚ) :
    cellAverage v (fun _ => q) = q := by
  have hterm : ∀ σ : Fin n,
      ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) (fun _ => q)
        = ringArea v σ * q := by
    intro σ
    rw [triAvg_const]
  simp only [cellAverage]
  simp_rw [hterm]
  rw [sum_ringArea_const, mul_div_cancel_left₀ _ hA]

/-! ### 单项式平均（定义性回代） -/

theorem cellAverage_xi_zero {n : ℕ} (v : Fin n → Pt) (i : Fin 2) (hA : area v ≠ 0) :
    cellAverage v (fun x => xiAvg v x i) = 0 := by
  have h := cellAverage_centered_coord v i hA
  simp only [xiAvg, Pi.sub_apply] at h ⊢
  exact h

theorem cellAverage_xi_mul {n : ℕ} (v : Fin n → Pt) (i j : Fin 2) :
    cellAverage v (fun x => xiAvg v x i * xiAvg v x j) = sigmaAvg v i j := rfl

theorem cellAverage_xi30 {n : ℕ} (v : Fin n → Pt) :
    cellAverage v (fun x => xiAvg v x 0 ^ 3) = tauAvg v 3 0 := by
  simp only [tauAvg, pow_zero, mul_one]

theorem cellAverage_xi21 {n : ℕ} (v : Fin n → Pt) :
    cellAverage v (fun x => xiAvg v x 0 ^ 2 * xiAvg v x 1) = tauAvg v 2 1 := by
  simp only [tauAvg, pow_one]

theorem cellAverage_xi12 {n : ℕ} (v : Fin n → Pt) :
    cellAverage v (fun x => xiAvg v x 0 * xiAvg v x 1 ^ 2) = tauAvg v 1 2 := by
  simp only [tauAvg, pow_one]

theorem cellAverage_xi03 {n : ℕ} (v : Fin n → Pt) :
    cellAverage v (fun x => xiAvg v x 1 ^ 3) = tauAvg v 0 3 := by
  simp only [tauAvg, pow_zero, one_mul]

theorem cellAverage_xi40 {n : ℕ} (v : Fin n → Pt) :
    cellAverage v (fun x => xiAvg v x 0 ^ 4) = tauAvg v 4 0 := by
  simp only [tauAvg, pow_zero, mul_one]

theorem cellAverage_xi31 {n : ℕ} (v : Fin n → Pt) :
    cellAverage v (fun x => xiAvg v x 0 ^ 3 * xiAvg v x 1) = tauAvg v 3 1 := by
  simp only [tauAvg, pow_one]

theorem cellAverage_xi22 {n : ℕ} (v : Fin n → Pt) :
    cellAverage v (fun x => xiAvg v x 0 ^ 2 * xiAvg v x 1 ^ 2) = tauAvg v 2 2 := rfl

theorem cellAverage_xi13 {n : ℕ} (v : Fin n → Pt) :
    cellAverage v (fun x => xiAvg v x 0 * xiAvg v x 1 ^ 3) = tauAvg v 1 3 := by
  simp only [tauAvg, pow_one]

theorem cellAverage_xi04 {n : ℕ} (v : Fin n → Pt) :
    cellAverage v (fun x => xiAvg v x 1 ^ 4) = tauAvg v 0 4 := by
  simp only [tauAvg, pow_zero, one_mul]

/-! ## 3. 平均保持的 P3/P4 重构（Pk Taylor + 中心矩修正） -/

/-- P3 平均保持重构：
    `u − tr(HΣ)/2 − T·τ/6 + m·ξ + (H:ξξ)/2 + (T:ξξξ)/6`——
    Taylor 多项式（三阶项带阶乘因子 1/6、1/2、1/2、1/6）+ |α|≥2 各项减
    形心中心矩 `sigmaAvg`/`tauAvg`，保证胞平均不变。 -/
def reconstructAvg3 (d : CellMom3) {n : ℕ} (v : Fin n → Pt) (x : Pt) : ℚ :=
  d.u
    - (d.H.hxx * sigmaAvg v 0 0 + 2 * d.H.hxy * sigmaAvg v 0 1
        + d.H.hyy * sigmaAvg v 1 1) / 2
    - (d.T.t30 * tauAvg v 3 0 + 3 * d.T.t21 * tauAvg v 2 1
        + 3 * d.T.t12 * tauAvg v 1 2 + d.T.t03 * tauAvg v 0 3) / 6
    + d.m 0 * xiAvg v x 0 + d.m 1 * xiAvg v x 1
    + (d.H.hxx * (xiAvg v x 0 * xiAvg v x 0)
        + 2 * d.H.hxy * (xiAvg v x 0 * xiAvg v x 1)
        + d.H.hyy * (xiAvg v x 1 * xiAvg v x 1)) / 2
    + (d.T.t30 * (xiAvg v x 0 ^ 3)
        + 3 * d.T.t21 * (xiAvg v x 0 ^ 2 * xiAvg v x 1)
        + 3 * d.T.t12 * (xiAvg v x 0 * xiAvg v x 1 ^ 2)
        + d.T.t03 * (xiAvg v x 1 ^ 3)) / 6

/-- P4 平均保持重构：P3 基础上加四阶 Taylor 项（系数 1,4,6,4,1 / 24）
    及其中心矩修正。 -/
def reconstructAvg4 (d : CellMom4) {n : ℕ} (v : Fin n → Pt) (x : Pt) : ℚ :=
  d.u
    - (d.H.hxx * sigmaAvg v 0 0 + 2 * d.H.hxy * sigmaAvg v 0 1
        + d.H.hyy * sigmaAvg v 1 1) / 2
    - (d.T.t30 * tauAvg v 3 0 + 3 * d.T.t21 * tauAvg v 2 1
        + 3 * d.T.t12 * tauAvg v 1 2 + d.T.t03 * tauAvg v 0 3) / 6
    - (d.Q.q40 * tauAvg v 4 0 + 4 * d.Q.q31 * tauAvg v 3 1
        + 6 * d.Q.q22 * tauAvg v 2 2 + 4 * d.Q.q13 * tauAvg v 1 3
        + d.Q.q04 * tauAvg v 0 4) / 24
    + d.m 0 * xiAvg v x 0 + d.m 1 * xiAvg v x 1
    + (d.H.hxx * (xiAvg v x 0 * xiAvg v x 0)
        + 2 * d.H.hxy * (xiAvg v x 0 * xiAvg v x 1)
        + d.H.hyy * (xiAvg v x 1 * xiAvg v x 1)) / 2
    + (d.T.t30 * (xiAvg v x 0 ^ 3)
        + 3 * d.T.t21 * (xiAvg v x 0 ^ 2 * xiAvg v x 1)
        + 3 * d.T.t12 * (xiAvg v x 0 * xiAvg v x 1 ^ 2)
        + d.T.t03 * (xiAvg v x 1 ^ 3)) / 6
    + (d.Q.q40 * (xiAvg v x 0 ^ 4)
        + 4 * d.Q.q31 * (xiAvg v x 0 ^ 3 * xiAvg v x 1)
        + 6 * d.Q.q22 * (xiAvg v x 0 ^ 2 * xiAvg v x 1 ^ 2)
        + 4 * d.Q.q13 * (xiAvg v x 0 * xiAvg v x 1 ^ 3)
        + d.Q.q04 * (xiAvg v x 1 ^ 4)) / 24

/-! ## 4. 平均保持主定理（P3/P4） -/

/-- **P3 平均保持**：`cellAverage v (reconstructAvg3 d v) = d.u`。
    证法：cellAverage 线性分解（add/sub/mul/div/const）→ 一阶中心矩为零
    （`cellAverage_xi_zero`）+ 单项式平均回代 sigmaAvg/tauAvg → ring 对消。 -/
theorem cellAverage_reconstructAvg3 (d : CellMom3) {n : ℕ} (v : Fin n → Pt)
    (hA : area v ≠ 0) :
    cellAverage v (reconstructAvg3 d v) = d.u := by
  have hz0 := cellAverage_xi_zero v 0 hA
  have hz1 := cellAverage_xi_zero v 1 hA
  show cellAverage v (fun x => reconstructAvg3 d v x) = d.u
  simp only [reconstructAvg3]
  simp only [cellAverage_add, cellAverage_div_const,
    cellAverage_mul_const_left, cellAverage_const hA,
    cellAverage_xi_mul, cellAverage_xi30, cellAverage_xi21, cellAverage_xi12,
    cellAverage_xi03, hz0, hz1, mul_zero]
  ring

/-- **P4 平均保持**：`cellAverage v (reconstructAvg4 d v) = d.u`。 -/
theorem cellAverage_reconstructAvg4 (d : CellMom4) {n : ℕ} (v : Fin n → Pt)
    (hA : area v ≠ 0) :
    cellAverage v (reconstructAvg4 d v) = d.u := by
  have hz0 := cellAverage_xi_zero v 0 hA
  have hz1 := cellAverage_xi_zero v 1 hA
  show cellAverage v (fun x => reconstructAvg4 d v x) = d.u
  simp only [reconstructAvg4]
  simp only [cellAverage_add, cellAverage_div_const,
    cellAverage_mul_const_left, cellAverage_const hA,
    cellAverage_xi_mul, cellAverage_xi30, cellAverage_xi21, cellAverage_xi12,
    cellAverage_xi03, cellAverage_xi40, cellAverage_xi31, cellAverage_xi22,
    cellAverage_xi13, cellAverage_xi04, hz0, hz1, mul_zero]
  ring

/-! ## 5. 与现有 P2 `CellMom` 的关系（并列新结构，不动 P2） -/

/-- P2 数据嵌入 P3：三阶矩取零。 -/
def CellMom3.ofP2 (d : CellMom) : CellMom3 :=
  ⟨d.u, d.m, d.H, ⟨0, 0, 0, 0⟩⟩

/-- P3 数据嵌入 P4：四阶矩取零。 -/
def CellMom4.ofP3 (d : CellMom3) : CellMom4 :=
  ⟨d.u, d.m, d.H, d.T, ⟨0, 0, 0, 0, 0⟩⟩

/-- **P2 兼容**：零三阶矩代入 `reconstructAvg3` = 现有 `reconstructAvg`。 -/
theorem reconstructAvg3_ofP2 (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    reconstructAvg3 (CellMom3.ofP2 d) v x = reconstructAvg d v x := by
  simp only [reconstructAvg3, CellMom3.ofP2, reconstructAvg,
    zero_mul, mul_zero, zero_div, add_zero, sub_zero, mul_assoc]

/-- **P3 兼容**：零四阶矩代入 `reconstructAvg4` = `reconstructAvg3`。 -/
theorem reconstructAvg4_ofP3 (d : CellMom3) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    reconstructAvg4 (CellMom4.ofP3 d) v x = reconstructAvg3 d v x := by
  simp only [reconstructAvg4, CellMom4.ofP3, reconstructAvg3,
    zero_mul, mul_zero, zero_div, add_zero, sub_zero]

/-! ## 6. ℝ 标量镜像（与 RemainderBridge 同型） -/

/-- ℝ 值 P3 残余重构镜像（`reconstructAvg3` 同形，δ = 残余分量误差，
    s/r = 二/三阶中心矩几何量）。 -/
noncomputable def reconR3 (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 : ℝ) : ℝ :=
  δu
    - (δhxx * s00 + 2 * δhxy * s01 + δhyy * s11) / 2
    - (δt30 * r30 + 3 * δt21 * r21 + 3 * δt12 * r12 + δt03 * r03) / 6
    + δm0 * ξ0 + δm1 * ξ1
    + (δhxx * ξ0 * ξ0 + 2 * δhxy * ξ0 * ξ1 + δhyy * ξ1 * ξ1) / 2
    + (δt30 * ξ0 ^ 3 + 3 * δt21 * ξ0 ^ 2 * ξ1 + 3 * δt12 * ξ0 * ξ1 ^ 2
        + δt03 * ξ1 ^ 3) / 6

/-- ℝ 值 P4 残余重构镜像。 -/
noncomputable def reconR4 (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    δq40 δq31 δq22 δq13 δq04
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04 : ℝ) : ℝ :=
  δu
    - (δhxx * s00 + 2 * δhxy * s01 + δhyy * s11) / 2
    - (δt30 * r30 + 3 * δt21 * r21 + 3 * δt12 * r12 + δt03 * r03) / 6
    - (δq40 * w40 + 4 * δq31 * w31 + 6 * δq22 * w22 + 4 * δq13 * w13
        + δq04 * w04) / 24
    + δm0 * ξ0 + δm1 * ξ1
    + (δhxx * ξ0 * ξ0 + 2 * δhxy * ξ0 * ξ1 + δhyy * ξ1 * ξ1) / 2
    + (δt30 * ξ0 ^ 3 + 3 * δt21 * ξ0 ^ 2 * ξ1 + 3 * δt12 * ξ0 * ξ1 ^ 2
        + δt03 * ξ1 ^ 3) / 6
    + (δq40 * ξ0 ^ 4 + 4 * δq31 * ξ0 ^ 3 * ξ1 + 6 * δq22 * ξ0 ^ 2 * ξ1 ^ 2
        + 4 * δq13 * ξ0 * ξ1 ^ 3 + δq04 * ξ1 ^ 4) / 24

/-- 镜像保真 P3：ℚ 数据 `reconstructAvg3` cast 到 ℝ = `reconR3`（变异测试护栏）。 -/
theorem reconR3_cast (d : CellMom3) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    reconR3 (d.u : ℝ) (d.m 0 : ℝ) (d.m 1 : ℝ) (d.H.hxx : ℝ) (d.H.hxy : ℝ) (d.H.hyy : ℝ)
      (d.T.t30 : ℝ) (d.T.t21 : ℝ) (d.T.t12 : ℝ) (d.T.t03 : ℝ)
      (xiAvg v x 0 : ℝ) (xiAvg v x 1 : ℝ)
      (sigmaAvg v 0 0 : ℝ) (sigmaAvg v 0 1 : ℝ) (sigmaAvg v 1 1 : ℝ)
      (tauAvg v 3 0 : ℝ) (tauAvg v 2 1 : ℝ) (tauAvg v 1 2 : ℝ) (tauAvg v 0 3 : ℝ)
      = (reconstructAvg3 d v x : ℝ) := by
  unfold reconR3 reconstructAvg3
  push_cast
  ring

/-- 镜像保真 P4。 -/
theorem reconR4_cast (d : CellMom4) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    reconR4 (d.u : ℝ) (d.m 0 : ℝ) (d.m 1 : ℝ) (d.H.hxx : ℝ) (d.H.hxy : ℝ) (d.H.hyy : ℝ)
      (d.T.t30 : ℝ) (d.T.t21 : ℝ) (d.T.t12 : ℝ) (d.T.t03 : ℝ)
      (d.Q.q40 : ℝ) (d.Q.q31 : ℝ) (d.Q.q22 : ℝ) (d.Q.q13 : ℝ) (d.Q.q04 : ℝ)
      (xiAvg v x 0 : ℝ) (xiAvg v x 1 : ℝ)
      (sigmaAvg v 0 0 : ℝ) (sigmaAvg v 0 1 : ℝ) (sigmaAvg v 1 1 : ℝ)
      (tauAvg v 3 0 : ℝ) (tauAvg v 2 1 : ℝ) (tauAvg v 1 2 : ℝ) (tauAvg v 0 3 : ℝ)
      (tauAvg v 4 0 : ℝ) (tauAvg v 3 1 : ℝ) (tauAvg v 2 2 : ℝ) (tauAvg v 1 3 : ℝ)
      (tauAvg v 0 4 : ℝ)
      = (reconstructAvg4 d v x : ℝ) := by
  unfold reconR4 reconstructAvg4
  push_cast
  ring

/-! ## 7. ℝ 标量引理：三角拆解与高阶单项式界 -/

theorem abs_sub_add_le7 (a b c d e f g : ℝ) :
    |a - b - c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  have h1 : |a - b - c + d + e + f + g| ≤ |a - b - c + d + e + f| + |g| := abs_add_le _ _
  have h2 : |a - b - c + d + e + f| ≤ |a - b - c + d + e| + |f| := abs_add_le _ _
  have h3 : |a - b - c + d + e| ≤ |a - b - c + d| + |e| := abs_add_le _ _
  have h4 : |a - b - c + d| ≤ |a - b - c| + |d| := abs_add_le _ _
  have h5 : |a - b - c| ≤ |a - b| + |c| := abs_sub _ _
  have h6 : |a - b| ≤ |a| + |b| := abs_sub _ _
  linarith [h1, h2, h3, h4, h5, h6]

theorem abs_sub_add_le9 (a b c d e f g h k : ℝ) :
    |a - b - c - d + e + f + g + h + k|
      ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| + |k| := by
  have h1 : |a - b - c - d + e + f + g + h + k|
      ≤ |a - b - c - d + e + f + g + h| + |k| := abs_add_le _ _
  have h2 : |a - b - c - d + e + f + g + h|
      ≤ |a - b - c - d + e + f + g| + |h| := abs_add_le _ _
  have h3 : |a - b - c - d + e + f + g|
      ≤ |a - b - c - d + e + f| + |g| := abs_add_le _ _
  have h4 : |a - b - c - d + e + f| ≤ |a - b - c - d + e| + |f| := abs_add_le _ _
  have h5 : |a - b - c - d + e| ≤ |a - b - c - d| + |e| := abs_add_le _ _
  have h6 : |a - b - c - d| ≤ |a - b - c| + |d| := abs_sub _ _
  have h7 : |a - b - c| ≤ |a - b| + |c| := abs_sub _ _
  have h8 : |a - b| ≤ |a| + |b| := abs_sub _ _
  linarith [h1, h2, h3, h4, h5, h6, h7, h8]

theorem abs_add4_le (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 : |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
  have h2 : |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
  have h3 : |a + b| ≤ |a| + |b| := abs_add_le _ _
  linarith [h1, h2, h3]

theorem abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 : |a + b + c + d + e| ≤ |a + b + c + d| + |e| := abs_add_le _ _
  have h2 : |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
  have h3 : |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
  have h4 : |a + b| ≤ |a| + |b| := abs_add_le _ _
  linarith [h1, h2, h3, h4]

/-- 一般高阶单项式界：`|x₀|^a |x₁|^b ≤ (|x₀|+|x₁|)^{a+b}`。 -/
theorem abs_pow_mul_le (x0 x1 : ℝ) (a b : ℕ) :
    |x0| ^ a * |x1| ^ b ≤ (|x0| + |x1|) ^ (a + b) := by
  have ha : |x0| ^ a ≤ (|x0| + |x1|) ^ a :=
    pow_le_pow_left₀ (abs_nonneg x0) (le_add_of_nonneg_right (abs_nonneg x1)) a
  have hb : |x1| ^ b ≤ (|x0| + |x1|) ^ b :=
    pow_le_pow_left₀ (abs_nonneg x1) (le_add_of_nonneg_left (abs_nonneg x0)) b
  have h1 : |x0| ^ a * |x1| ^ b ≤ (|x0| + |x1|) ^ a * (|x0| + |x1|) ^ b :=
    mul_le_mul ha hb (pow_nonneg (abs_nonneg x1) b)
      (pow_nonneg (add_nonneg (abs_nonneg x0) (abs_nonneg x1)) a)
  have h2 : (|x0| + |x1|) ^ a * (|x0| + |x1|) ^ b = (|x0| + |x1|) ^ (a + b) :=
    (pow_add _ a b).symm
  exact h1.trans (le_of_eq h2)

theorem abs_monomial3_le (x0 x1 : ℝ) (a b : ℕ) (hab : a + b = 3) :
    |x0| ^ a * |x1| ^ b ≤ (|x0| + |x1|) ^ 3 := by
  have h := abs_pow_mul_le x0 x1 a b
  rw [hab] at h
  exact h

theorem abs_monomial4_le (x0 x1 : ℝ) (a b : ℕ) (hab : a + b = 4) :
    |x0| ^ a * |x1| ^ b ≤ (|x0| + |x1|) ^ 4 := by
  have h := abs_pow_mul_le x0 x1 a b
  rw [hab] at h
  exact h

/-! ## 8. 高阶矩组界（P3 三阶 / P4 四阶，各阶分离） -/

/-- 三阶中心矩修正项界。 -/
theorem abs_cubic_moment_le (δt30 δt21 δt12 δt03 r30 r21 r12 r03 : ℝ) :
    |(δt30 * r30 + 3 * δt21 * r21 + 3 * δt12 * r12 + δt03 * r03) / 6|
      ≤ ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
          * (|r30| + |r21| + |r12| + |r03|)) / 6 := by
  have hdiv : |(δt30 * r30 + 3 * δt21 * r21 + 3 * δt12 * r12 + δt03 * r03) / 6|
      ≤ |δt30 * r30 + 3 * δt21 * r21 + 3 * δt12 * r12 + δt03 * r03| := by
    rw [abs_div]
    exact div_le_self (abs_nonneg _) (by norm_num)
  have htri : |δt30 * r30 + 3 * δt21 * r21 + 3 * δt12 * r12 + δt03 * r03|
      ≤ |δt30 * r30| + |3 * δt21 * r21| + |3 * δt12 * r12| + |δt03 * r03| :=
    abs_add4_le _ _ _ _
  have k0 : |δt30 * r30| = |δt30| * |r30| := abs_mul _ _
  have k1 : |3 * δt21 * r21| = 3 * |δt21| * |r21| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  have k2 : |3 * δt12 * r12| = 3 * |δt12| * |r12| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  have k3 : |δt03 * r03| = |δt03| * |r03| := abs_mul _ _
  have m0 : |δt30| * |r30| ≤ |δt30| * (|r30| + |r21| + |r12| + |r03|) := by
    have : |r30| ≤ |r30| + |r21| + |r12| + |r03| :=
      by nlinarith [abs_nonneg r21, abs_nonneg r12, abs_nonneg r03]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg δt30)
  have m1 : 3 * |δt21| * |r21| ≤ 3 * |δt21| * (|r30| + |r21| + |r12| + |r03|) := by
    have : |r21| ≤ |r30| + |r21| + |r12| + |r03| :=
      by nlinarith [abs_nonneg r30, abs_nonneg r12, abs_nonneg r03]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have m2 : 3 * |δt12| * |r12| ≤ 3 * |δt12| * (|r30| + |r21| + |r12| + |r03|) := by
    have : |r12| ≤ |r30| + |r21| + |r12| + |r03| :=
      by nlinarith [abs_nonneg r30, abs_nonneg r21, abs_nonneg r03]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have m3 : |δt03| * |r03| ≤ |δt03| * (|r30| + |r21| + |r12| + |r03|) := by
    have : |r03| ≤ |r30| + |r21| + |r12| + |r03| :=
      by nlinarith [abs_nonneg r30, abs_nonneg r21, abs_nonneg r12]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg δt03)
  have key : |δt30| * (|r30| + |r21| + |r12| + |r03|)
        + 3 * |δt21| * (|r30| + |r21| + |r12| + |r03|)
        + 3 * |δt12| * (|r30| + |r21| + |r12| + |r03|)
        + |δt03| * (|r30| + |r21| + |r12| + |r03|)
      = (|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
          * (|r30| + |r21| + |r12| + |r03|) := by ring
  have hkey : |δt30| * |r30| + 3 * |δt21| * |r21| + 3 * |δt12| * |r12|
        + |δt03| * |r03|
      ≤ (|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
          * (|r30| + |r21| + |r12| + |r03|) := by
    linarith [m0, m1, m2, m3, key]
  have hsum : |δt30 * r30 + 3 * δt21 * r21 + 3 * δt12 * r12 + δt03 * r03|
      ≤ (|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
          * (|r30| + |r21| + |r12| + |r03|) := by
    rw [k0, k1, k2, k3] at htri
    linarith [htri, hkey]
  have e : |(6:ℝ)| = 6 := abs_of_nonneg (by norm_num)
  rw [abs_div, e]
  exact div_le_div_of_nonneg_right hsum (by norm_num)

/-- 三阶 Taylor 项界。 -/
theorem abs_cubic_term_le (δt30 δt21 δt12 δt03 x0 x1 : ℝ) :
    |(δt30 * x0 ^ 3 + 3 * δt21 * x0 ^ 2 * x1 + 3 * δt12 * x0 * x1 ^ 2
        + δt03 * x1 ^ 3) / 6|
      ≤ ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
          * (|x0| + |x1|) ^ 3) / 6 := by
  have hdiv : |(δt30 * x0 ^ 3 + 3 * δt21 * x0 ^ 2 * x1 + 3 * δt12 * x0 * x1 ^ 2
        + δt03 * x1 ^ 3) / 6|
      ≤ |δt30 * x0 ^ 3 + 3 * δt21 * x0 ^ 2 * x1 + 3 * δt12 * x0 * x1 ^ 2
        + δt03 * x1 ^ 3| := by
    rw [abs_div]
    exact div_le_self (abs_nonneg _) (by norm_num)
  have htri : |δt30 * x0 ^ 3 + 3 * δt21 * x0 ^ 2 * x1 + 3 * δt12 * x0 * x1 ^ 2
        + δt03 * x1 ^ 3|
      ≤ |δt30 * x0 ^ 3| + |3 * δt21 * x0 ^ 2 * x1| + |3 * δt12 * x0 * x1 ^ 2|
        + |δt03 * x1 ^ 3| := abs_add4_le _ _ _ _
  have k0 : |δt30 * x0 ^ 3| = |δt30| * |x0| ^ 3 := by rw [abs_mul, abs_pow]
  have k1 : |3 * δt21 * x0 ^ 2 * x1| = 3 * |δt21| * (|x0| ^ 2 * |x1|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have k2 : |3 * δt12 * x0 * x1 ^ 2| = 3 * |δt12| * (|x0| * |x1| ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have k3 : |δt03 * x1 ^ 3| = |δt03| * |x1| ^ 3 := by rw [abs_mul, abs_pow]
  have n0 : |δt30| * |x0| ^ 3 ≤ |δt30| * (|x0| + |x1|) ^ 3 :=
    mul_le_mul_of_nonneg_left
      (by simpa [pow_zero, mul_one] using abs_monomial3_le x0 x1 3 0 rfl)
      (abs_nonneg δt30)
  have n1 : 3 * |δt21| * (|x0| ^ 2 * |x1|)
      ≤ 3 * |δt21| * (|x0| + |x1|) ^ 3 := by
    have : |x0| ^ 2 * |x1| ≤ (|x0| + |x1|) ^ 3 :=
      by simpa [pow_one] using abs_monomial3_le x0 x1 2 1 rfl
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have n2 : 3 * |δt12| * (|x0| * |x1| ^ 2)
      ≤ 3 * |δt12| * (|x0| + |x1|) ^ 3 := by
    have : |x0| * |x1| ^ 2 ≤ (|x0| + |x1|) ^ 3 :=
      by simpa [pow_one] using abs_monomial3_le x0 x1 1 2 rfl
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have n3 : |δt03| * |x1| ^ 3 ≤ |δt03| * (|x0| + |x1|) ^ 3 :=
    mul_le_mul_of_nonneg_left
      (by simpa [pow_zero, one_mul] using abs_monomial3_le x0 x1 0 3 rfl)
      (abs_nonneg δt03)
  have key : |δt30| * (|x0| + |x1|) ^ 3 + 3 * |δt21| * (|x0| + |x1|) ^ 3
        + 3 * |δt12| * (|x0| + |x1|) ^ 3 + |δt03| * (|x0| + |x1|) ^ 3
      = (|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|) * (|x0| + |x1|) ^ 3 := by ring
  have hkey : |δt30| * |x0| ^ 3 + 3 * |δt21| * (|x0| ^ 2 * |x1|)
        + 3 * |δt12| * (|x0| * |x1| ^ 2) + |δt03| * |x1| ^ 3
      ≤ (|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|) * (|x0| + |x1|) ^ 3 := by
    linarith [n0, n1, n2, n3, key]
  have hsum : |δt30 * x0 ^ 3 + 3 * δt21 * x0 ^ 2 * x1 + 3 * δt12 * x0 * x1 ^ 2
        + δt03 * x1 ^ 3|
      ≤ (|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|) * (|x0| + |x1|) ^ 3 := by
    rw [k0, k1, k2, k3] at htri
    linarith [htri, hkey]
  have e : |(6:ℝ)| = 6 := abs_of_nonneg (by norm_num)
  rw [abs_div, e]
  exact div_le_div_of_nonneg_right hsum (by norm_num)

/-- 四阶中心矩修正项界。 -/
theorem abs_quartic_moment_le (δq40 δq31 δq22 δq13 δq04 w40 w31 w22 w13 w04 : ℝ) :
    |(δq40 * w40 + 4 * δq31 * w31 + 6 * δq22 * w22 + 4 * δq13 * w13
        + δq04 * w04) / 24|
      ≤ ((|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
          * (|w40| + |w31| + |w22| + |w13| + |w04|)) / 24 := by
  have hdiv : |(δq40 * w40 + 4 * δq31 * w31 + 6 * δq22 * w22 + 4 * δq13 * w13
        + δq04 * w04) / 24|
      ≤ |δq40 * w40 + 4 * δq31 * w31 + 6 * δq22 * w22 + 4 * δq13 * w13
        + δq04 * w04| := by
    rw [abs_div]
    exact div_le_self (abs_nonneg _) (by norm_num)
  have htri : |δq40 * w40 + 4 * δq31 * w31 + 6 * δq22 * w22 + 4 * δq13 * w13
        + δq04 * w04|
      ≤ |δq40 * w40| + |4 * δq31 * w31| + |6 * δq22 * w22| + |4 * δq13 * w13|
        + |δq04 * w04| := abs_add5_le _ _ _ _ _
  have k0 : |δq40 * w40| = |δq40| * |w40| := abs_mul _ _
  have k1 : |4 * δq31 * w31| = 4 * |δq31| * |w31| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have k2 : |6 * δq22 * w22| = 6 * |δq22| * |w22| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  have k3 : |4 * δq13 * w13| = 4 * |δq13| * |w13| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have k4 : |δq04 * w04| = |δq04| * |w04| := abs_mul _ _
  have m0 : |δq40| * |w40| ≤ |δq40| * (|w40| + |w31| + |w22| + |w13| + |w04|) := by
    have : |w40| ≤ |w40| + |w31| + |w22| + |w13| + |w04| :=
      by nlinarith [abs_nonneg w31, abs_nonneg w22, abs_nonneg w13, abs_nonneg w04]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg δq40)
  have m1 : 4 * |δq31| * |w31|
      ≤ 4 * |δq31| * (|w40| + |w31| + |w22| + |w13| + |w04|) := by
    have : |w31| ≤ |w40| + |w31| + |w22| + |w13| + |w04| :=
      by nlinarith [abs_nonneg w40, abs_nonneg w22, abs_nonneg w13, abs_nonneg w04]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have m2 : 6 * |δq22| * |w22|
      ≤ 6 * |δq22| * (|w40| + |w31| + |w22| + |w13| + |w04|) := by
    have : |w22| ≤ |w40| + |w31| + |w22| + |w13| + |w04| :=
      by nlinarith [abs_nonneg w40, abs_nonneg w31, abs_nonneg w13, abs_nonneg w04]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have m3 : 4 * |δq13| * |w13|
      ≤ 4 * |δq13| * (|w40| + |w31| + |w22| + |w13| + |w04|) := by
    have : |w13| ≤ |w40| + |w31| + |w22| + |w13| + |w04| :=
      by nlinarith [abs_nonneg w40, abs_nonneg w31, abs_nonneg w22, abs_nonneg w04]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have m4 : |δq04| * |w04| ≤ |δq04| * (|w40| + |w31| + |w22| + |w13| + |w04|) := by
    have : |w04| ≤ |w40| + |w31| + |w22| + |w13| + |w04| :=
      by nlinarith [abs_nonneg w40, abs_nonneg w31, abs_nonneg w22, abs_nonneg w13]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg δq04)
  have key : |δq40| * (|w40| + |w31| + |w22| + |w13| + |w04|)
        + 4 * |δq31| * (|w40| + |w31| + |w22| + |w13| + |w04|)
        + 6 * |δq22| * (|w40| + |w31| + |w22| + |w13| + |w04|)
        + 4 * |δq13| * (|w40| + |w31| + |w22| + |w13| + |w04|)
        + |δq04| * (|w40| + |w31| + |w22| + |w13| + |w04|)
      = (|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
          * (|w40| + |w31| + |w22| + |w13| + |w04|) := by ring
  have hkey : |δq40| * |w40| + 4 * |δq31| * |w31| + 6 * |δq22| * |w22|
        + 4 * |δq13| * |w13| + |δq04| * |w04|
      ≤ (|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
          * (|w40| + |w31| + |w22| + |w13| + |w04|) := by
    linarith [m0, m1, m2, m3, m4, key]
  have hsum : |δq40 * w40 + 4 * δq31 * w31 + 6 * δq22 * w22 + 4 * δq13 * w13
        + δq04 * w04|
      ≤ (|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
          * (|w40| + |w31| + |w22| + |w13| + |w04|) := by
    rw [k0, k1, k2, k3, k4] at htri
    linarith [htri, hkey]
  have e : |(24:ℝ)| = 24 := abs_of_nonneg (by norm_num)
  rw [abs_div, e]
  exact div_le_div_of_nonneg_right hsum (by norm_num)

/-- 四阶 Taylor 项界。 -/
theorem abs_quartic_term_le (δq40 δq31 δq22 δq13 δq04 x0 x1 : ℝ) :
    |(δq40 * x0 ^ 4 + 4 * δq31 * x0 ^ 3 * x1 + 6 * δq22 * x0 ^ 2 * x1 ^ 2
        + 4 * δq13 * x0 * x1 ^ 3 + δq04 * x1 ^ 4) / 24|
      ≤ ((|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
          * (|x0| + |x1|) ^ 4) / 24 := by
  have hdiv : |(δq40 * x0 ^ 4 + 4 * δq31 * x0 ^ 3 * x1 + 6 * δq22 * x0 ^ 2 * x1 ^ 2
        + 4 * δq13 * x0 * x1 ^ 3 + δq04 * x1 ^ 4) / 24|
      ≤ |δq40 * x0 ^ 4 + 4 * δq31 * x0 ^ 3 * x1 + 6 * δq22 * x0 ^ 2 * x1 ^ 2
        + 4 * δq13 * x0 * x1 ^ 3 + δq04 * x1 ^ 4| := by
    rw [abs_div]
    exact div_le_self (abs_nonneg _) (by norm_num)
  have htri : |δq40 * x0 ^ 4 + 4 * δq31 * x0 ^ 3 * x1 + 6 * δq22 * x0 ^ 2 * x1 ^ 2
        + 4 * δq13 * x0 * x1 ^ 3 + δq04 * x1 ^ 4|
      ≤ |δq40 * x0 ^ 4| + |4 * δq31 * x0 ^ 3 * x1| + |6 * δq22 * x0 ^ 2 * x1 ^ 2|
        + |4 * δq13 * x0 * x1 ^ 3| + |δq04 * x1 ^ 4| := abs_add5_le _ _ _ _ _
  have k0 : |δq40 * x0 ^ 4| = |δq40| * |x0| ^ 4 := by rw [abs_mul, abs_pow]
  have k1 : |4 * δq31 * x0 ^ 3 * x1| = 4 * |δq31| * (|x0| ^ 3 * |x1|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    ring
  have k2 : |6 * δq22 * x0 ^ 2 * x1 ^ 2| = 6 * |δq22| * (|x0| ^ 2 * |x1| ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    ring
  have k3 : |4 * δq13 * x0 * x1 ^ 3| = 4 * |δq13| * (|x0| * |x1| ^ 3) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    ring
  have k4 : |δq04 * x1 ^ 4| = |δq04| * |x1| ^ 4 := by rw [abs_mul, abs_pow]
  have n0 : |δq40| * |x0| ^ 4 ≤ |δq40| * (|x0| + |x1|) ^ 4 :=
    mul_le_mul_of_nonneg_left
      (by simpa [pow_zero, mul_one] using abs_monomial4_le x0 x1 4 0 rfl)
      (abs_nonneg δq40)
  have n1 : 4 * |δq31| * (|x0| ^ 3 * |x1|)
      ≤ 4 * |δq31| * (|x0| + |x1|) ^ 4 := by
    have : |x0| ^ 3 * |x1| ≤ (|x0| + |x1|) ^ 4 :=
      by simpa [pow_one] using abs_monomial4_le x0 x1 3 1 rfl
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have n2 : 6 * |δq22| * (|x0| ^ 2 * |x1| ^ 2)
      ≤ 6 * |δq22| * (|x0| + |x1|) ^ 4 := by
    have : |x0| ^ 2 * |x1| ^ 2 ≤ (|x0| + |x1|) ^ 4 := abs_monomial4_le x0 x1 2 2 rfl
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have n3 : 4 * |δq13| * (|x0| * |x1| ^ 3)
      ≤ 4 * |δq13| * (|x0| + |x1|) ^ 4 := by
    have : |x0| * |x1| ^ 3 ≤ (|x0| + |x1|) ^ 4 :=
      by simpa [pow_one] using abs_monomial4_le x0 x1 1 3 rfl
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have n4 : |δq04| * |x1| ^ 4 ≤ |δq04| * (|x0| + |x1|) ^ 4 :=
    mul_le_mul_of_nonneg_left
      (by simpa [pow_zero, one_mul] using abs_monomial4_le x0 x1 0 4 rfl)
      (abs_nonneg δq04)
  have key : |δq40| * (|x0| + |x1|) ^ 4 + 4 * |δq31| * (|x0| + |x1|) ^ 4
        + 6 * |δq22| * (|x0| + |x1|) ^ 4 + 4 * |δq13| * (|x0| + |x1|) ^ 4
        + |δq04| * (|x0| + |x1|) ^ 4
      = (|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
          * (|x0| + |x1|) ^ 4 := by ring
  have hkey : |δq40| * |x0| ^ 4 + 4 * |δq31| * (|x0| ^ 3 * |x1|)
        + 6 * |δq22| * (|x0| ^ 2 * |x1| ^ 2) + 4 * |δq13| * (|x0| * |x1| ^ 3)
        + |δq04| * |x1| ^ 4
      ≤ (|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
          * (|x0| + |x1|) ^ 4 := by
    linarith [n0, n1, n2, n3, n4, key]
  have hsum : |δq40 * x0 ^ 4 + 4 * δq31 * x0 ^ 3 * x1 + 6 * δq22 * x0 ^ 2 * x1 ^ 2
        + 4 * δq13 * x0 * x1 ^ 3 + δq04 * x1 ^ 4|
      ≤ (|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
          * (|x0| + |x1|) ^ 4 := by
    rw [k0, k1, k2, k3, k4] at htri
    linarith [htri, hkey]
  have e : |(24:ℝ)| = 24 := abs_of_nonneg (by norm_num)
  rw [abs_div, e]
  exact div_le_div_of_nonneg_right hsum (by norm_num)

/-! ## 9. P3 分量界三件套 -/

/-- **P3 分组分量界**：|δu| + 2|m|·|ξ| + 2|H|·(|Σ|+|ξ|²)
    + (|T|带二项系数)/6·(|R|+|ξ|³)（各阶分离，不丢阶）。 -/
theorem abs_reconR3_le (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 : ℝ) :
    |reconR3 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 ξ0 ξ1 s00 s01 s11
      r30 r21 r12 r03| ≤
      |δu|
        + 2 * (|δm0| + |δm1|) * (|ξ0| + |ξ1|)
        + 2 * (|δhxx| + |δhxy| + |δhyy|)
            * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        + ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
            * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6 := by
  have hsplit := abs_sub_add_le7 δu
    ((δhxx * s00 + 2 * δhxy * s01 + δhyy * s11) / 2)
    ((δt30 * r30 + 3 * δt21 * r21 + 3 * δt12 * r12 + δt03 * r03) / 6)
    (δm0 * ξ0) (δm1 * ξ1)
    ((δhxx * ξ0 * ξ0 + 2 * δhxy * ξ0 * ξ1 + δhyy * ξ1 * ξ1) / 2)
    ((δt30 * ξ0 ^ 3 + 3 * δt21 * ξ0 ^ 2 * ξ1 + 3 * δt12 * ξ0 * ξ1 ^ 2
        + δt03 * ξ1 ^ 3) / 6)
  unfold reconR3
  have hlin : |δm0 * ξ0| + |δm1 * ξ1| ≤ (|δm0| + |δm1|) * (|ξ0| + |ξ1|) :=
    abs_linear_term_le_real δm0 δm1 ξ0 ξ1
  have hH1 := abs_second_moment_le_real δhxx δhxy δhyy s00 s01 s11
  have hH2 := abs_quad_term_le_real δhxx δhxy δhyy ξ0 ξ1
  have hT1 := abs_cubic_moment_le δt30 δt21 δt12 δt03 r30 r21 r12 r03
  have hT2 := abs_cubic_term_le δt30 δt21 δt12 δt03 ξ0 ξ1
  have pM : 0 ≤ (|δm0| + |δm1|) * (|ξ0| + |ξ1|) := by positivity
  have eM : 2 * (|δm0| + |δm1|) * (|ξ0| + |ξ1|)
      = 2 * ((|δm0| + |δm1|) * (|ξ0| + |ξ1|)) := by ring
  have eH : 2 * (|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      = 2 * (|δhxx| + |δhxy| + |δhyy|) * (|s00| + |s01| + |s11|)
        + 2 * (|δhxx| + |δhxy| + |δhyy|)
            * ((|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) := by ring
  have eT : ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
        * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
      = ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
          * (|r30| + |r21| + |r12| + |r03|)) / 6
        + ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
            * ((|ξ0| + |ξ1|) ^ 3)) / 6 := by ring
  linarith [hsplit, hlin, hH1, hH2, hT1, hT2, pM, eM, eH, eT]

/-- **P3 分量上界传播**（与 `reconR_bound_of_component_bounds` 同型）：
    `|δu|≤Au`、`|δm|≤Am`、`|δH|≤AH`、`|δT|≤AT` ⇒ 残余重构值受
    `Au + 4Am|ξ| + 6AH(|Σ|+|ξ|²) + (8AT/6)(|R|+|ξ|³)` 控制。 -/
theorem reconR3_bound_of_component_bounds
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 Au Am AH AT : ℝ)
    (hu : |δu| ≤ Au) (hm0 : |δm0| ≤ Am) (hm1 : |δm1| ≤ Am)
    (hxx : |δhxx| ≤ AH) (hxy : |δhxy| ≤ AH) (hyy : |δhyy| ≤ AH)
    (ht30 : |δt30| ≤ AT) (ht21 : |δt21| ≤ AT) (ht12 : |δt12| ≤ AT)
    (ht03 : |δt03| ≤ AT)
    (_hAu : 0 ≤ Au) (_hAm : 0 ≤ Am) (_hAH : 0 ≤ AH) (_hAT : 0 ≤ AT) :
    |reconR3 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 ξ0 ξ1 s00 s01 s11
      r30 r21 r12 r03| ≤
      Au + 2 * (2 * Am) * (|ξ0| + |ξ1|)
        + 2 * (3 * AH)
            * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        + ((8 * AT)
            * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6 := by
  have hbase := abs_reconR3_le δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03
  have gm : |δm0| + |δm1| ≤ 2 * Am := by linarith
  have gH : |δhxx| + |δhxy| + |δhyy| ≤ 3 * AH := by linarith
  have gT : |δt30| + 3 * |δt21| + 3 * |δt12| + |δt03| ≤ 8 * AT := by linarith
  have pX : 0 ≤ (|ξ0| + |ξ1|) := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have pY : 0 ≤ (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) := by
    have : 0 ≤ (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) := mul_nonneg pX pX
    have s : 0 ≤ |s00| + |s01| + |s11| :=
      add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    linarith
  have pZ : 0 ≤ (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3) := by
    have e1 : 0 ≤ |r30| + |r21| + |r12| + |r03| :=
      add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _)) (abs_nonneg _)
    have e2 : 0 ≤ (|ξ0| + |ξ1|) ^ 3 := pow_nonneg pX 3
    linarith
  -- m 组：M·X ≤ 2Am·X，再 ×2
  have pm : (|δm0| + |δm1|) * (|ξ0| + |ξ1|) ≤ (2 * Am) * (|ξ0| + |ξ1|) :=
    mul_le_mul_of_nonneg_right gm pX
  have eM1 : 2 * (|δm0| + |δm1|) * (|ξ0| + |ξ1|)
      = 2 * ((|δm0| + |δm1|) * (|ξ0| + |ξ1|)) := by ring
  have eM2 : 2 * (2 * Am) * (|ξ0| + |ξ1|)
      = 2 * ((2 * Am) * (|ξ0| + |ξ1|)) := by ring
  have stepM : 2 * (|δm0| + |δm1|) * (|ξ0| + |ξ1|)
      ≤ 2 * (2 * Am) * (|ξ0| + |ξ1|) := by
    have : 2 * ((|δm0| + |δm1|) * (|ξ0| + |ξ1|))
        ≤ 2 * ((2 * Am) * (|ξ0| + |ξ1|)) :=
      mul_le_mul_of_nonneg_left pm (by norm_num)
    linarith [eM1, eM2, this]
  -- H 组
  have ph : (|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      ≤ (3 * AH) * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) :=
    mul_le_mul_of_nonneg_right gH pY
  have eH1 : 2 * (|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      = 2 * ((|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by ring
  have eH2 : 2 * (3 * AH)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      = 2 * ((3 * AH)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by ring
  have stepH : 2 * (|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      ≤ 2 * (3 * AH)
          * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) := by
    have : 2 * ((|δhxx| + |δhxy| + |δhyy|)
          * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)))
        ≤ 2 * ((3 * AH)
          * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) :=
      mul_le_mul_of_nonneg_left ph (by norm_num)
    linarith [eH1, eH2, this]
  -- T 组（/6 外置，div 引理保形）
  have pt : (|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
        * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)
      ≤ (8 * AT) * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3) :=
    mul_le_mul_of_nonneg_right gT pZ
  have stepT : ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
        * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
      ≤ ((8 * AT) * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6 :=
    div_le_div_of_nonneg_right pt (by norm_num)
  linarith [hbase, hu, stepM, stepH, stepT]

/-- **P3 各阶分离界（不丢阶）**：给定 |δu|≤Cu·h⁴、|δm|≤Cm·h³、|δH|≤CH·h²、
    |δT|≤CT·h，得 |残余重构值| ≤ Cu·h⁴ + 4Cm·h³|ξ| + 6CH·h²(|Σ|+|ξ|²)
    + (8CT·h/6)(|R|+|ξ|³)——每组保持自己的 h 幂（FixReview
    `segment_recon_remainder_le_fixed` 的 P3 推广）。 -/
theorem segment_recon_remainder3_le_fixed
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 Cu Cm CH CT h : ℝ)
    (hu : |δu| ≤ Cu * h ^ 4) (hm0 : |δm0| ≤ Cm * h ^ 3) (hm1 : |δm1| ≤ Cm * h ^ 3)
    (hxx : |δhxx| ≤ CH * h ^ 2) (hxy : |δhxy| ≤ CH * h ^ 2) (hyy : |δhyy| ≤ CH * h ^ 2)
    (ht30 : |δt30| ≤ CT * h) (ht21 : |δt21| ≤ CT * h) (ht12 : |δt12| ≤ CT * h)
    (ht03 : |δt03| ≤ CT * h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hh : 0 ≤ h) :
    |reconR3 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 ξ0 ξ1 s00 s01 s11
      r30 r21 r12 r03| ≤
      Cu * h ^ 4 + 4 * Cm * h ^ 3 * (|ξ0| + |ξ1|)
        + 6 * CH * h ^ 2
            * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        + ((8 * CT * h)
            * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6 := by
  have hrb := reconR3_bound_of_component_bounds δu δm0 δm1 δhxx δhxy δhyy δt30 δt21
    δt12 δt03 ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03
    (Cu * h ^ 4) (Cm * h ^ 3) (CH * h ^ 2) (CT * h)
    hu hm0 hm1 hxx hxy hyy ht30 ht21 ht12 ht03
    (by positivity) (by positivity) (by positivity) (by positivity)
  exact hrb.trans_eq (by ring)

/-- **P3 几何缩放 O(h⁴)**：|ξ|≤h、|Σ|+|ξ|²≤h²、|R|+|ξ|³≤h³ 时
    |残余重构值| ≤ (Cu + 4Cm + 6CH + 8CT)·h⁴（常数宽松，不影响阶）。 -/
theorem segment_recon_remainder3_le_of_geom
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 Cu Cm CH CT h : ℝ)
    (hu : |δu| ≤ Cu * h ^ 4) (hm0 : |δm0| ≤ Cm * h ^ 3) (hm1 : |δm1| ≤ Cm * h ^ 3)
    (hxx : |δhxx| ≤ CH * h ^ 2) (hxy : |δhxy| ≤ CH * h ^ 2) (hyy : |δhyy| ≤ CH * h ^ 2)
    (ht30 : |δt30| ≤ CT * h) (ht21 : |δt21| ≤ CT * h) (ht12 : |δt12| ≤ CT * h)
    (ht03 : |δt03| ≤ CT * h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2)
    (hr : |r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3 ≤ h ^ 3) :
    |reconR3 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 ξ0 ξ1 s00 s01 s11
      r30 r21 r12 r03| ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by
  have hmain := segment_recon_remainder3_le_fixed δu δm0 δm1 δhxx δhxy δhyy δt30
    δt21 δt12 δt03 ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 Cu Cm CH CT h
    hu hm0 hm1 hxx hxy hyy ht30 ht21 ht12 ht03 hCu hCm hCH hCT hh
  have t2 : 4 * Cm * h ^ 3 * (|ξ0| + |ξ1|) ≤ 4 * Cm * h ^ 4 := by
    have e1 : 4 * Cm * h ^ 3 * (|ξ0| + |ξ1|)
        = 4 * Cm * (h ^ 3 * (|ξ0| + |ξ1|)) := by ring
    have e2 : 4 * Cm * h ^ 4 = 4 * Cm * (h ^ 3 * h) := by ring
    have hle : h ^ 3 * (|ξ0| + |ξ1|) ≤ h ^ 3 * h :=
      mul_le_mul_of_nonneg_left hξ (pow_nonneg hh 3)
    have hm : 0 ≤ 4 * Cm := by positivity
    have h2 : 4 * Cm * (h ^ 3 * (|ξ0| + |ξ1|)) ≤ 4 * Cm * (h ^ 3 * h) :=
      mul_le_mul_of_nonneg_left hle hm
    linarith [e1, e2, h2]
  have t3 : 6 * CH * h ^ 2
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      ≤ 6 * CH * h ^ 4 := by
    have e1 : 6 * CH * h ^ 2
          * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        = 6 * CH * (h ^ 2 * (|s00| + |s01| + |s11|
          + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by ring
    have e2 : 6 * CH * h ^ 4 = 6 * CH * (h ^ 2 * h ^ 2) := by ring
    have hle : h ^ 2 * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        ≤ h ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_left hs (pow_nonneg hh 2)
    have hm : 0 ≤ 6 * CH := by positivity
    have h2 : 6 * CH * (h ^ 2 * (|s00| + |s01| + |s11|
          + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)))
        ≤ 6 * CH * (h ^ 2 * h ^ 2) := mul_le_mul_of_nonneg_left hle hm
    linarith [e1, e2, h2]
  have t4 : ((8 * CT * h)
        * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
      ≤ 8 * CT * h ^ 4 := by
    have e1 : ((8 * CT * h)
          * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
        = (8 * CT * (h * (|r30| + |r21| + |r12| + |r03|
          + (|ξ0| + |ξ1|) ^ 3))) / 6 := by ring
    have hle : h * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)
        ≤ h * h ^ 3 := mul_le_mul_of_nonneg_left hr hh
    have hm : 0 ≤ 8 * CT := by positivity
    have h2 : 8 * CT * (h * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3))
        ≤ 8 * CT * (h * h ^ 3) := mul_le_mul_of_nonneg_left hle hm
    have h3 : (8 * CT * (h * (|r30| + |r21| + |r12| + |r03|
          + (|ξ0| + |ξ1|) ^ 3))) / 6 ≤ (8 * CT * (h * h ^ 3)) / 6 :=
      div_le_div_of_nonneg_right h2 (by norm_num)
    have e2 : (8 * CT * (h * h ^ 3)) / 6 = (8 * CT * h ^ 4) / 6 := by ring
    have p4 : 0 ≤ 8 * CT * h ^ 4 := by positivity
    have h4 : (8 * CT * h ^ 4) / 6 ≤ 8 * CT * h ^ 4 :=
      div_le_self p4 (by norm_num)
    linarith [e1, h3, e2, h4]
  have t1 : Cu * h ^ 4 ≤ Cu * h ^ 4 := le_rfl
  have key : Cu * h ^ 4 + 4 * Cm * h ^ 4 + 6 * CH * h ^ 4 + 8 * CT * h ^ 4
      = (Cu + 4 * Cm + 6 * CH + 8 * CT) * h ^ 4 := by ring
  linarith [hmain, t1, t2, t3, t4, key]

/-! ## 10. P4 分量界三件套 -/

/-- **P4 分组分量界**：P3 各组 + 四阶组 (|Q|带二项系数)/24·(|W|+|ξ|⁴)。 -/
theorem abs_reconR4_le (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    δq40 δq31 δq22 δq13 δq04
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04 : ℝ) :
    |reconR4 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13
      δq04 ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04| ≤
      |δu|
        + 2 * (|δm0| + |δm1|) * (|ξ0| + |ξ1|)
        + 2 * (|δhxx| + |δhxy| + |δhyy|)
            * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        + ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
            * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
        + ((|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
            * (|w40| + |w31| + |w22| + |w13| + |w04|
              + (|ξ0| + |ξ1|) ^ 4)) / 24 := by
  have hsplit := abs_sub_add_le9 δu
    ((δhxx * s00 + 2 * δhxy * s01 + δhyy * s11) / 2)
    ((δt30 * r30 + 3 * δt21 * r21 + 3 * δt12 * r12 + δt03 * r03) / 6)
    ((δq40 * w40 + 4 * δq31 * w31 + 6 * δq22 * w22 + 4 * δq13 * w13
      + δq04 * w04) / 24)
    (δm0 * ξ0) (δm1 * ξ1)
    ((δhxx * ξ0 * ξ0 + 2 * δhxy * ξ0 * ξ1 + δhyy * ξ1 * ξ1) / 2)
    ((δt30 * ξ0 ^ 3 + 3 * δt21 * ξ0 ^ 2 * ξ1 + 3 * δt12 * ξ0 * ξ1 ^ 2
      + δt03 * ξ1 ^ 3) / 6)
    ((δq40 * ξ0 ^ 4 + 4 * δq31 * ξ0 ^ 3 * ξ1 + 6 * δq22 * ξ0 ^ 2 * ξ1 ^ 2
      + 4 * δq13 * ξ0 * ξ1 ^ 3 + δq04 * ξ1 ^ 4) / 24)
  unfold reconR4
  have hlin : |δm0 * ξ0| + |δm1 * ξ1| ≤ (|δm0| + |δm1|) * (|ξ0| + |ξ1|) :=
    abs_linear_term_le_real δm0 δm1 ξ0 ξ1
  have hH1 := abs_second_moment_le_real δhxx δhxy δhyy s00 s01 s11
  have hH2 := abs_quad_term_le_real δhxx δhxy δhyy ξ0 ξ1
  have hT1 := abs_cubic_moment_le δt30 δt21 δt12 δt03 r30 r21 r12 r03
  have hT2 := abs_cubic_term_le δt30 δt21 δt12 δt03 ξ0 ξ1
  have hQ1 := abs_quartic_moment_le δq40 δq31 δq22 δq13 δq04 w40 w31 w22 w13 w04
  have hQ2 := abs_quartic_term_le δq40 δq31 δq22 δq13 δq04 ξ0 ξ1
  have pM : 0 ≤ (|δm0| + |δm1|) * (|ξ0| + |ξ1|) := by positivity
  have eM : 2 * (|δm0| + |δm1|) * (|ξ0| + |ξ1|)
      = 2 * ((|δm0| + |δm1|) * (|ξ0| + |ξ1|)) := by ring
  have eH : 2 * (|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      = 2 * (|δhxx| + |δhxy| + |δhyy|) * (|s00| + |s01| + |s11|)
        + 2 * (|δhxx| + |δhxy| + |δhyy|)
            * ((|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) := by ring
  have eT : ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
        * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
      = ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
          * (|r30| + |r21| + |r12| + |r03|)) / 6
        + ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
            * ((|ξ0| + |ξ1|) ^ 3)) / 6 := by ring
  have eQ : ((|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
        * (|w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4)) / 24
      = ((|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
          * (|w40| + |w31| + |w22| + |w13| + |w04|)) / 24
        + ((|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
            * ((|ξ0| + |ξ1|) ^ 4)) / 24 := by ring
  linarith [hsplit, hlin, hH1, hH2, hT1, hT2, hQ1, hQ2, pM, eM, eH, eT, eQ]

/-- **P4 分量上界传播**：|δu|≤Au、|δm|≤Am、|δH|≤AH、|δT|≤AT、|δQ|≤AQ
    ⇒ 残余重构值受 `Au + 4Am|ξ| + 6AH(|Σ|+|ξ|²) + (8AT/6)(|R|+|ξ|³)
    + (16AQ/24)(|W|+|ξ|⁴)` 控制。 -/
theorem reconR4_bound_of_component_bounds
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13 δq04
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04
     Au Am AH AT AQ : ℝ)
    (hu : |δu| ≤ Au) (hm0 : |δm0| ≤ Am) (hm1 : |δm1| ≤ Am)
    (hxx : |δhxx| ≤ AH) (hxy : |δhxy| ≤ AH) (hyy : |δhyy| ≤ AH)
    (ht30 : |δt30| ≤ AT) (ht21 : |δt21| ≤ AT) (ht12 : |δt12| ≤ AT)
    (ht03 : |δt03| ≤ AT)
    (hq40 : |δq40| ≤ AQ) (hq31 : |δq31| ≤ AQ) (hq22 : |δq22| ≤ AQ)
    (hq13 : |δq13| ≤ AQ) (hq04 : |δq04| ≤ AQ)
    (_hAu : 0 ≤ Au) (_hAm : 0 ≤ Am) (_hAH : 0 ≤ AH) (_hAT : 0 ≤ AT) (_hAQ : 0 ≤ AQ) :
    |reconR4 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13
      δq04 ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04| ≤
      Au + 2 * (2 * Am) * (|ξ0| + |ξ1|)
        + 2 * (3 * AH)
            * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        + ((8 * AT)
            * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
        + ((16 * AQ)
            * (|w40| + |w31| + |w22| + |w13| + |w04|
              + (|ξ0| + |ξ1|) ^ 4)) / 24 := by
  have hbase := abs_reconR4_le δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03
    δq40 δq31 δq22 δq13 δq04
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04
  have gm : |δm0| + |δm1| ≤ 2 * Am := by linarith
  have gH : |δhxx| + |δhxy| + |δhyy| ≤ 3 * AH := by linarith
  have gT : |δt30| + 3 * |δt21| + 3 * |δt12| + |δt03| ≤ 8 * AT := by linarith
  have gQ : |δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04| ≤ 16 * AQ := by
    linarith
  have pX : 0 ≤ |ξ0| + |ξ1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have pY : 0 ≤ |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) := by
    have e1 : 0 ≤ |s00| + |s01| + |s11| :=
      add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have e2 : 0 ≤ (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) := mul_nonneg pX pX
    linarith
  have pZ : 0 ≤ |r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3 := by
    have e1 : 0 ≤ |r30| + |r21| + |r12| + |r03| :=
      add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _)) (abs_nonneg _)
    have e2 : 0 ≤ (|ξ0| + |ξ1|) ^ 3 := pow_nonneg pX 3
    linarith
  have pW : 0 ≤ |w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4 := by
    have e1 : 0 ≤ |w40| + |w31| + |w22| + |w13| + |w04| :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
    have e2 : 0 ≤ (|ξ0| + |ξ1|) ^ 4 := pow_nonneg pX 4
    linarith
  have pm : (|δm0| + |δm1|) * (|ξ0| + |ξ1|) ≤ (2 * Am) * (|ξ0| + |ξ1|) :=
    mul_le_mul_of_nonneg_right gm pX
  have eM1 : 2 * (|δm0| + |δm1|) * (|ξ0| + |ξ1|)
      = 2 * ((|δm0| + |δm1|) * (|ξ0| + |ξ1|)) := by ring
  have eM2 : 2 * (2 * Am) * (|ξ0| + |ξ1|)
      = 2 * ((2 * Am) * (|ξ0| + |ξ1|)) := by ring
  have stepM : 2 * (|δm0| + |δm1|) * (|ξ0| + |ξ1|)
      ≤ 2 * (2 * Am) * (|ξ0| + |ξ1|) := by
    have : 2 * ((|δm0| + |δm1|) * (|ξ0| + |ξ1|))
        ≤ 2 * ((2 * Am) * (|ξ0| + |ξ1|)) :=
      mul_le_mul_of_nonneg_left pm (by norm_num)
    linarith [eM1, eM2, this]
  have ph : (|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      ≤ (3 * AH) * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) :=
    mul_le_mul_of_nonneg_right gH pY
  have eH1 : 2 * (|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      = 2 * ((|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by ring
  have eH2 : 2 * (3 * AH)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      = 2 * ((3 * AH)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by ring
  have stepH : 2 * (|δhxx| + |δhxy| + |δhyy|)
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      ≤ 2 * (3 * AH)
          * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)) := by
    have : 2 * ((|δhxx| + |δhxy| + |δhyy|)
          * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)))
        ≤ 2 * ((3 * AH)
          * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) :=
      mul_le_mul_of_nonneg_left ph (by norm_num)
    linarith [eH1, eH2, this]
  have pt : (|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
        * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)
      ≤ (8 * AT) * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3) :=
    mul_le_mul_of_nonneg_right gT pZ
  have stepT : ((|δt30| + 3 * |δt21| + 3 * |δt12| + |δt03|)
        * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
      ≤ ((8 * AT) * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6 :=
    div_le_div_of_nonneg_right pt (by norm_num)
  have pq : (|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
        * (|w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4)
      ≤ (16 * AQ) * (|w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4) :=
    mul_le_mul_of_nonneg_right gQ pW
  have stepQ : ((|δq40| + 4 * |δq31| + 6 * |δq22| + 4 * |δq13| + |δq04|)
        * (|w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4)) / 24
      ≤ ((16 * AQ)
          * (|w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4)) / 24 :=
    div_le_div_of_nonneg_right pq (by norm_num)
  linarith [hbase, hu, stepM, stepH, stepT, stepQ]

/-- **P4 各阶分离界（不丢阶）**：|δu|≤Cu·h⁵、|δm|≤Cm·h⁴、|δH|≤CH·h³、
    |δT|≤CT·h²、|δQ|≤CQ·h ⇒ 各组保持自己的 h 幂。 -/
theorem segment_recon_remainder4_le_fixed
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13 δq04
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04 Cu Cm CH CT CQ h : ℝ)
    (hu : |δu| ≤ Cu * h ^ 5) (hm0 : |δm0| ≤ Cm * h ^ 4) (hm1 : |δm1| ≤ Cm * h ^ 4)
    (hxx : |δhxx| ≤ CH * h ^ 3) (hxy : |δhxy| ≤ CH * h ^ 3) (hyy : |δhyy| ≤ CH * h ^ 3)
    (ht30 : |δt30| ≤ CT * h ^ 2) (ht21 : |δt21| ≤ CT * h ^ 2)
    (ht12 : |δt12| ≤ CT * h ^ 2) (ht03 : |δt03| ≤ CT * h ^ 2)
    (hq40 : |δq40| ≤ CQ * h) (hq31 : |δq31| ≤ CQ * h) (hq22 : |δq22| ≤ CQ * h)
    (hq13 : |δq13| ≤ CQ * h) (hq04 : |δq04| ≤ CQ * h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hh : 0 ≤ h) :
    |reconR4 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13
      δq04 ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04| ≤
      Cu * h ^ 5 + 4 * Cm * h ^ 4 * (|ξ0| + |ξ1|)
        + 6 * CH * h ^ 3
            * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        + ((8 * CT * h ^ 2)
            * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
        + ((16 * CQ * h)
            * (|w40| + |w31| + |w22| + |w13| + |w04|
              + (|ξ0| + |ξ1|) ^ 4)) / 24 := by
  have hrb := reconR4_bound_of_component_bounds δu δm0 δm1 δhxx δhxy δhyy δt30 δt21
    δt12 δt03 δq40 δq31 δq22 δq13 δq04
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04
    (Cu * h ^ 5) (Cm * h ^ 4) (CH * h ^ 3) (CT * h ^ 2) (CQ * h)
    hu hm0 hm1 hxx hxy hyy ht30 ht21 ht12 ht03 hq40 hq31 hq22 hq13 hq04
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  exact hrb.trans_eq (by ring)

/-- **P4 几何缩放 O(h⁵)**：|ξ|≤h、|Σ|+|ξ|²≤h²、|R|+|ξ|³≤h³、|W|+|ξ|⁴≤h⁴ 时
    |残余重构值| ≤ (Cu + 4Cm + 6CH + 8CT + 16CQ)·h⁵（常数宽松，不影响阶）。 -/
theorem segment_recon_remainder4_le_of_geom
    (δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13 δq04
     ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04 Cu Cm CH CT CQ h : ℝ)
    (hu : |δu| ≤ Cu * h ^ 5) (hm0 : |δm0| ≤ Cm * h ^ 4) (hm1 : |δm1| ≤ Cm * h ^ 4)
    (hxx : |δhxx| ≤ CH * h ^ 3) (hxy : |δhxy| ≤ CH * h ^ 3) (hyy : |δhyy| ≤ CH * h ^ 3)
    (ht30 : |δt30| ≤ CT * h ^ 2) (ht21 : |δt21| ≤ CT * h ^ 2)
    (ht12 : |δt12| ≤ CT * h ^ 2) (ht03 : |δt03| ≤ CT * h ^ 2)
    (hq40 : |δq40| ≤ CQ * h) (hq31 : |δq31| ≤ CQ * h) (hq22 : |δq22| ≤ CQ * h)
    (hq13 : |δq13| ≤ CQ * h) (hq04 : |δq04| ≤ CQ * h)
    (hCu : 0 ≤ Cu) (hCm : 0 ≤ Cm) (hCH : 0 ≤ CH) (hCT : 0 ≤ CT) (hCQ : 0 ≤ CQ)
    (hh : 0 ≤ h)
    (hξ : |ξ0| + |ξ1| ≤ h)
    (hs : |s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|) ≤ h ^ 2)
    (hr : |r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3 ≤ h ^ 3)
    (hw : |w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4 ≤ h ^ 4) :
    |reconR4 δu δm0 δm1 δhxx δhxy δhyy δt30 δt21 δt12 δt03 δq40 δq31 δq22 δq13
      δq04 ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04|
      ≤ (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by
  have hmain := segment_recon_remainder4_le_fixed δu δm0 δm1 δhxx δhxy δhyy δt30
    δt21 δt12 δt03 δq40 δq31 δq22 δq13 δq04
    ξ0 ξ1 s00 s01 s11 r30 r21 r12 r03 w40 w31 w22 w13 w04 Cu Cm CH CT CQ h
    hu hm0 hm1 hxx hxy hyy ht30 ht21 ht12 ht03 hq40 hq31 hq22 hq13 hq04
    hCu hCm hCH hCT hCQ hh
  have t2 : 4 * Cm * h ^ 4 * (|ξ0| + |ξ1|) ≤ 4 * Cm * h ^ 5 := by
    have e1 : 4 * Cm * h ^ 4 * (|ξ0| + |ξ1|)
        = 4 * Cm * (h ^ 4 * (|ξ0| + |ξ1|)) := by ring
    have e2 : 4 * Cm * h ^ 5 = 4 * Cm * (h ^ 4 * h) := by ring
    have hle : h ^ 4 * (|ξ0| + |ξ1|) ≤ h ^ 4 * h :=
      mul_le_mul_of_nonneg_left hξ (pow_nonneg hh 4)
    have hm : 0 ≤ 4 * Cm := by positivity
    have h2 : 4 * Cm * (h ^ 4 * (|ξ0| + |ξ1|)) ≤ 4 * Cm * (h ^ 4 * h) :=
      mul_le_mul_of_nonneg_left hle hm
    linarith [e1, e2, h2]
  have t3 : 6 * CH * h ^ 3
        * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
      ≤ 6 * CH * h ^ 5 := by
    have e1 : 6 * CH * h ^ 3
          * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        = 6 * CH * (h ^ 3 * (|s00| + |s01| + |s11|
          + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))) := by ring
    have e2 : 6 * CH * h ^ 5 = 6 * CH * (h ^ 3 * h ^ 2) := by ring
    have hle : h ^ 3 * (|s00| + |s01| + |s11| + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|))
        ≤ h ^ 3 * h ^ 2 := mul_le_mul_of_nonneg_left hs (pow_nonneg hh 3)
    have hm : 0 ≤ 6 * CH := by positivity
    have h2 : 6 * CH * (h ^ 3 * (|s00| + |s01| + |s11|
          + (|ξ0| + |ξ1|) * (|ξ0| + |ξ1|)))
        ≤ 6 * CH * (h ^ 3 * h ^ 2) := mul_le_mul_of_nonneg_left hle hm
    linarith [e1, e2, h2]
  have t4 : ((8 * CT * h ^ 2)
        * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
      ≤ 8 * CT * h ^ 5 := by
    have e1 : ((8 * CT * h ^ 2)
          * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)) / 6
        = (8 * CT * (h ^ 2 * (|r30| + |r21| + |r12| + |r03|
          + (|ξ0| + |ξ1|) ^ 3))) / 6 := by ring
    have hle : h ^ 2 * (|r30| + |r21| + |r12| + |r03| + (|ξ0| + |ξ1|) ^ 3)
        ≤ h ^ 2 * h ^ 3 := mul_le_mul_of_nonneg_left hr (pow_nonneg hh 2)
    have hm : 0 ≤ 8 * CT := by positivity
    have h2 : 8 * CT * (h ^ 2 * (|r30| + |r21| + |r12| + |r03|
          + (|ξ0| + |ξ1|) ^ 3))
        ≤ 8 * CT * (h ^ 2 * h ^ 3) := mul_le_mul_of_nonneg_left hle hm
    have h3 : (8 * CT * (h ^ 2 * (|r30| + |r21| + |r12| + |r03|
          + (|ξ0| + |ξ1|) ^ 3))) / 6 ≤ (8 * CT * (h ^ 2 * h ^ 3)) / 6 :=
      div_le_div_of_nonneg_right h2 (by norm_num)
    have e2 : (8 * CT * (h ^ 2 * h ^ 3)) / 6 = (8 * CT * h ^ 5) / 6 := by ring
    have p5 : 0 ≤ 8 * CT * h ^ 5 := by positivity
    have h4 : (8 * CT * h ^ 5) / 6 ≤ 8 * CT * h ^ 5 :=
      div_le_self p5 (by norm_num)
    linarith [e1, h3, e2, h4]
  have t5 : ((16 * CQ * h)
        * (|w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4)) / 24
      ≤ 16 * CQ * h ^ 5 := by
    have e1 : ((16 * CQ * h)
          * (|w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4)) / 24
        = (16 * CQ * (h * (|w40| + |w31| + |w22| + |w13| + |w04|
          + (|ξ0| + |ξ1|) ^ 4))) / 24 := by ring
    have hle : h * (|w40| + |w31| + |w22| + |w13| + |w04| + (|ξ0| + |ξ1|) ^ 4)
        ≤ h * h ^ 4 := mul_le_mul_of_nonneg_left hw hh
    have hm : 0 ≤ 16 * CQ := by positivity
    have h2 : 16 * CQ * (h * (|w40| + |w31| + |w22| + |w13| + |w04|
          + (|ξ0| + |ξ1|) ^ 4))
        ≤ 16 * CQ * (h * h ^ 4) := mul_le_mul_of_nonneg_left hle hm
    have h3 : (16 * CQ * (h * (|w40| + |w31| + |w22| + |w13| + |w04|
          + (|ξ0| + |ξ1|) ^ 4))) / 24 ≤ (16 * CQ * (h * h ^ 4)) / 24 :=
      div_le_div_of_nonneg_right h2 (by norm_num)
    have e2 : (16 * CQ * (h * h ^ 4)) / 24 = (16 * CQ * h ^ 5) / 24 := by ring
    have p5 : 0 ≤ 16 * CQ * h ^ 5 := by positivity
    have h4 : (16 * CQ * h ^ 5) / 24 ≤ 16 * CQ * h ^ 5 :=
      div_le_self p5 (by norm_num)
    linarith [e1, h3, e2, h4]
  have t1 : Cu * h ^ 5 ≤ Cu * h ^ 5 := le_rfl
  have key : Cu * h ^ 5 + 4 * Cm * h ^ 5 + 6 * CH * h ^ 5 + 8 * CT * h ^ 5
      + 16 * CQ * h ^ 5
      = (Cu + 4 * Cm + 6 * CH + 8 * CT + 16 * CQ) * h ^ 5 := by ring
  linarith [hmain, t1, t2, t3, t4, t5, key]

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.cellAverage_reconstructAvg3
#print axioms HOFVM.cellAverage_reconstructAvg4
#print axioms HOFVM.reconstructAvg3_ofP2
#print axioms HOFVM.reconstructAvg4_ofP3
#print axioms HOFVM.reconR3_cast
#print axioms HOFVM.reconR4_cast
#print axioms HOFVM.abs_reconR3_le
#print axioms HOFVM.reconR3_bound_of_component_bounds
#print axioms HOFVM.segment_recon_remainder3_le_fixed
#print axioms HOFVM.segment_recon_remainder3_le_of_geom
#print axioms HOFVM.abs_reconR4_le
#print axioms HOFVM.reconR4_bound_of_component_bounds
#print axioms HOFVM.segment_recon_remainder4_le_fixed
#print axioms HOFVM.segment_recon_remainder4_le_of_geom
