/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# refute.lean — 候选 `aug-cond` 的机器可查反例（证反裁决 REFUTE）

**判死对象**：spec.md §6 的 P3 复现主张（可证伪陈述 3 的前半）——
「若 `(u,v)` 来自全局 `p ∈ P_r`，则 `p|_K ∈ A_K(u,v)` **且是最小元** ⇒ 重构精确；
$r=2$ ⇒ 名义 3 阶」。其中「`p|_K` 是最小元」一步为假（本文件证否），
「名义 3 阶」随之崩塌（数值侧 `probe.py` P3-rates 末段斜率 1.98–2.00 < 2.85 已红）。

**最小反例（单胞 patch，ℚ 显式数据，Λ = I，r = 2）**：
胞 K = 单位直角三角形 conv{(0,0),(1,0),(0,1)}（|K| = 1/2），基 `1, x, y, x², xy, y²`。
取全局场 `p* = x²`（系数 `(0,0,0,1,0,0)`）。约束 = spec §1 的
胞均值 + 3 个面均值（本文件的 `sameData` 恰是这四个泛函：|K| = 1/2、面参数化
`(t,0)/(0,t)/(t,1−t)` 均单位速率且面均值恰等于参数积分，见证文件注释）。
令 `q* = (x−y)/3 + (x²+y²)/2`（系数 `(0, 1/3, −1/3, 1/2, 0, 1/2)`）。则**精确有理数**：

* `sameData q* p*`：胞均值 1/6 = 1/6；面均值 (1/3, 0, 1/3) 两侧全同；
* `energy q* = 5/36 < 1/6 = energy p*`（`energy a = ½∫_T |∇p_a|²`，
  与 `deriv` 定义由 `energy_eq_deriv` 机器联结）。

⇒ `p*` 不是其数据类 `A_K(u,v)` 的极小元——spec §6 的「最小元 ⇒ 重构精确」链条
在第一步就断。数值独立通道：`results.csv: recon-tri-x2 = 4.75e-4 ≫ 1e-9`（红）。

**附带判死（P1 字面规格，非机制）**：spec §2 通量定标 `F̂ = −λ_σ/|K|` 量纲不自洽，
不等面积两胞上违反两胞反号（`aug_cond_p1_flux_scaling_false`；数值侧
`results.csv: sympy-patch-neq-area` = −2/3 红）。自洽修复 `F̂ = −λ_σ/|σ|` 下
P1 机制（`probe.lean: p1b_fluxAntisym`）保持存活——属规格笔误，可救。

**存活部分**（P1 修正版 / P2 / P4）见证据清单；P3 可救方向见裁决 `salvageable`。

红灯纪律：本文件即反例的红侧；`lake env lean probe/energy/aug-cond/refute.lean`
退出 0 且 `#print axioms` 仅列标准三项公理；数值红灯回归 `probe.py` 保持报红。
-/

namespace HOFVM.AugCondRefute

open intervalIntegral MeasureTheory
open scoped Interval

noncomputable section

/-! ## 0. 三角形胞、P₂ 空间与能量（语义层，全部由精确积分定义） -/

/-- 单位直角三角形 `T = conv{(0,0),(1,0),(0,1)}` 上的精确积分（Fubini：
`x ∈ [0,1]`、`y ∈ [0, 1−x]`，`intervalIntegral` 全精确、无求积误差）。 -/
def triInt (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1 - x), f x y

/-- P₂ 胞内场（基序 `1, x, y, x², xy, y²`）：
`pfun a x y = a₀ + a₁x + a₂y + a₃x² + a₄xy + a₅y²`。 -/
def pfun (a : Fin 6 → ℝ) (x y : ℝ) : ℝ :=
  a 0 + a 1 * x + a 2 * y + a 3 * x ^ 2 + a 4 * (x * y) + a 5 * y ^ 2

/-- 闭式 x 偏导（与 `deriv` 的机器联结见 `deriv_pfun_x`）。 -/
def dx (a : Fin 6 → ℝ) (x y : ℝ) : ℝ := a 1 + 2 * a 3 * x + a 4 * y

/-- 闭式 y 偏导（联结见 `deriv_pfun_y`）。 -/
def dy (a : Fin 6 → ℝ) (x y : ℝ) : ℝ := a 2 + a 4 * x + 2 * a 5 * y

/-- `pfun` 的多项式归组形（deriv 链用）。 -/
lemma pfun_as_poly (a : Fin 6 → ℝ) (x y : ℝ) :
    pfun a x y = (a 0 + a 2 * y + a 5 * y ^ 2) + (a 1 + a 4 * y) * x + a 3 * x ^ 2 := by
  simp only [pfun]
  ring

/-- 语义联结：`dx` 就是 `pfun` 对第一个变量的 `deriv`。 -/
lemma deriv_pfun_x (a : Fin 6 → ℝ) (x y : ℝ) :
    deriv (fun t : ℝ => pfun a t y) x = dx a x y := by
  have key : (fun t : ℝ => pfun a t y)
      = fun t : ℝ => (a 0 + a 2 * y + a 5 * y ^ 2) + (a 1 + a 4 * y) * t + a 3 * t ^ 2 := by
    funext t
    exact pfun_as_poly a t y
  have d0 : HasDerivAt (fun _ : ℝ => a 0 + a 2 * y + a 5 * y ^ 2) (0:ℝ) x :=
    hasDerivAt_const x _
  have d1 : HasDerivAt (fun t : ℝ => (a 1 + a 4 * y) * t) (a 1 + a 4 * y) x :=
    hasDerivAt_const_mul (a 1 + a 4 * y)
  have d2 : HasDerivAt (fun t : ℝ => a 3 * t ^ 2) (a 3 * (2 * x)) x := by
    simpa using HasDerivAt.const_mul (a 3) (hasDerivAt_pow 2 x)
  have hsum : HasDerivAt
      (fun t : ℝ => (a 0 + a 2 * y + a 5 * y ^ 2) + (a 1 + a 4 * y) * t + a 3 * t ^ 2)
      ((0 + (a 1 + a 4 * y)) + a 3 * (2 * x)) x := (d0.add d1).add d2
  rw [key, hsum.deriv]
  simp only [dx]
  ring

/-- 语义联结：`dy` 就是 `pfun` 对第二个变量的 `deriv`。 -/
lemma deriv_pfun_y (a : Fin 6 → ℝ) (x y : ℝ) :
    deriv (fun t : ℝ => pfun a x t) y = dy a x y := by
  have key : (fun t : ℝ => pfun a x t)
      = fun t : ℝ => (a 0 + a 1 * x + a 3 * x ^ 2) + (a 2 + a 4 * x) * t + a 5 * t ^ 2 := by
    funext t
    simp only [pfun]
    ring
  have d0 : HasDerivAt (fun _ : ℝ => a 0 + a 1 * x + a 3 * x ^ 2) (0:ℝ) y :=
    hasDerivAt_const y _
  have d1 : HasDerivAt (fun t : ℝ => (a 2 + a 4 * x) * t) (a 2 + a 4 * x) y :=
    hasDerivAt_const_mul (a 2 + a 4 * x)
  have d2 : HasDerivAt (fun t : ℝ => a 5 * t ^ 2) (a 5 * (2 * y)) y := by
    simpa using HasDerivAt.const_mul (a 5) (hasDerivAt_pow 2 y)
  have hsum : HasDerivAt
      (fun t : ℝ => (a 0 + a 1 * x + a 3 * x ^ 2) + (a 2 + a 4 * x) * t + a 5 * t ^ 2)
      ((0 + (a 2 + a 4 * x)) + a 5 * (2 * y)) y := (d0.add d1).add d2
  rw [key, hsum.deriv]
  simp only [dy]
  ring

/-- 胞内能量（spec §1 的 `E_K`，Λ = I）：`E(a) = ½∫_T |∇p|²`（闭式梯度定义）。 -/
def energy (a : Fin 6 → ℝ) : ℝ :=
  (2:ℝ)⁻¹ * triInt (fun x y => dx a x y ^ 2 + dy a x y ^ 2)

/-- 语义联结：闭式梯度能量 = `deriv` 形式 `½∫_T ((∂ₓp)² + (∂_y p)²)`。 -/
theorem energy_eq_deriv (a : Fin 6 → ℝ) :
    energy a = (2:ℝ)⁻¹ *
      triInt (fun x y =>
        (deriv (fun t : ℝ => pfun a t y) x) ^ 2 + (deriv (fun t : ℝ => pfun a x t) y) ^ 2) := by
  simp only [energy, deriv_pfun_x, deriv_pfun_y]

/-! ### spec §1 约束泛函（恰好四个：胞均值 + 3 面均值）

`|T| = 1/2`，故胞均值 = `2·triInt`；三条边取单位速率参数化 `(t,0)/(0,t)/(t,1−t)`
（长度 `1/1/√2`，弧长元与 `|σ|` 抵消），面均值恰等于参数积分。因此下面的
`sameData` 与 spec §1 的 `A_K(u,v)` 约束泛函逐字相同。 -/

def cellMean (a : Fin 6 → ℝ) : ℝ := 2 * triInt (pfun a)

def faceMean0 (a : Fin 6 → ℝ) : ℝ := ∫ t in (0:ℝ)..1, pfun a t 0

def faceMean1 (a : Fin 6 → ℝ) : ℝ := ∫ t in (0:ℝ)..1, pfun a 0 t

def faceMean2 (a : Fin 6 → ℝ) : ℝ := ∫ t in (0:ℝ)..1, pfun a t (1 - t)

/-- 数据类同一：两个场的胞均值与三条面均值全同（= 属于同一 `A_K(u,v)`）。 -/
def sameData (a b : Fin 6 → ℝ) : Prop :=
  cellMean a = cellMean b ∧ faceMean0 a = faceMean0 b
    ∧ faceMean1 a = faceMean1 b ∧ faceMean2 a = faceMean2 b

/-! ## 1. 计算工具（三件套：内层二次、外层三次、triInt 同余） -/

/-- 内层积分（y 方向二次多项式，系数依赖 x）。 -/
lemma inner_quad (A B C : ℝ → ℝ) (x : ℝ) :
    ∫ y in (0:ℝ)..(1 - x), (A x + B x * y + C x * y ^ 2)
      = A x * (1 - x) + B x * ((1 - x) ^ 2 / 2) + C x * ((1 - x) ^ 3 / 3) := by
  have hA : IntervalIntegrable (fun y : ℝ => A x) MeasureTheory.volume 0 (1 - x) :=
    continuous_const.intervalIntegrable 0 (1 - x)
  have hB : IntervalIntegrable (fun y : ℝ => B x * y) MeasureTheory.volume 0 (1 - x) :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 (1 - x)
  have hC : IntervalIntegrable (fun y : ℝ => C x * y ^ 2) MeasureTheory.volume 0 (1 - x) :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 (1 - x)
  rw [intervalIntegral.integral_add (hA.add hB) hC,
      intervalIntegral.integral_add hA hB]
  have hconst : ∫ y in (0:ℝ)..(1 - x), A x = A x * (1 - x) := by
    rw [intervalIntegral.integral_const]; simp [smul_eq_mul]; ring
  have hlin : ∫ y in (0:ℝ)..(1 - x), B x * y = B x * ((1 - x) ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hquad : ∫ y in (0:ℝ)..(1 - x), C x * y ^ 2 = C x * ((1 - x) ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [hconst, hlin, hquad]

/-- 外层积分（x 方向三次多项式）。 -/
lemma integral_poly3 (a b c d : ℝ) :
    ∫ x in (0:ℝ)..1, (a + b * x + c * x ^ 2 + d * x ^ 3) = a + b / 2 + c / 3 + d / 4 := by
  have ia : IntervalIntegrable (fun _ : ℝ => a) MeasureTheory.volume (0:ℝ) 1 :=
    continuous_const.intervalIntegrable 0 1
  have ib : IntervalIntegrable (fun x : ℝ => b * x) MeasureTheory.volume (0:ℝ) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have ic : IntervalIntegrable (fun x : ℝ => c * x ^ 2) MeasureTheory.volume (0:ℝ) 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  have id' : IntervalIntegrable (fun x : ℝ => d * x ^ 3) MeasureTheory.volume (0:ℝ) 1 :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (ia.add ib |>.add ic) id',
      intervalIntegral.integral_add (ia.add ib) ic,
      intervalIntegral.integral_add ia ib]
  have h0 : ∫ x in (0:ℝ)..1, a = a := by
    rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
  have h1 : ∫ x in (0:ℝ)..1, b * x = b / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have h2 : ∫ x in (0:ℝ)..1, c * x ^ 2 = c / 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  have h3 : ∫ x in (0:ℝ)..1, d * x ^ 3 = d / 4 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [h0, h1, h2, h3]

/-- `triInt` 逐点同余。 -/
lemma triInt_congr {f g : ℝ → ℝ → ℝ} (h : ∀ x y, f x y = g x y) : triInt f = triInt g := by
  unfold triInt
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  exact intervalIntegral.integral_congr (fun y _ => h x y)

/-! ## 2. 反例数据（ℚ 显式） -/

/-- `p* = x²`（系数 `(0,0,0,1,0,0)`）。 -/
def pstar : Fin 6 → ℝ := ![0, 0, 0, 1, 0, 0]

/-- `q* = (x−y)/3 + (x²+y²)/2`（系数 `(0, 1/3, −1/3, 1/2, 0, 1/2)`）。 -/
def qstar : Fin 6 → ℝ := ![0, 1/3, -1/3, 1/2, 0, 1/2]

lemma pfun_pstar_eq : ∀ x y : ℝ, pfun pstar x y = x ^ 2 := by
  intro x y
  simp [pfun, pstar]

lemma pfun_qstar_eq : ∀ x y : ℝ, pfun qstar x y = (x ^ 2 + y ^ 2) / 2 + (x - y) / 3 := by
  intro x y
  simp [pfun, qstar]
  try ring

lemma dx_pstar_eq : ∀ x y : ℝ, dx pstar x y = 2 * x := by
  intro x y
  simp [dx, pstar]
  try ring

lemma dy_pstar_eq : ∀ x y : ℝ, dy pstar x y = 0 := by
  intro x y
  simp [dy, pstar]

lemma dx_qstar_eq : ∀ x y : ℝ, dx qstar x y = x + 1 / 3 := by
  intro x y
  simp [dx, qstar]
  try ring

lemma dy_qstar_eq : ∀ x y : ℝ, dy qstar x y = y - 1 / 3 := by
  intro x y
  simp [dy, qstar]
  try ring

/-! ## 3. 精确值（全 ℚ 算术，norm_num 收口） -/

/-- `∫_T x² = 1/12`。 -/
theorem triInt_pfun_pstar : triInt (pfun pstar) = 1 / 12 := by
  have hform : ∀ x y : ℝ, pfun pstar x y = x ^ 2 + (0:ℝ) * y + 0 * y ^ 2 := by
    intro x y
    rw [pfun_pstar_eq]
    ring
  have hval : triInt (fun x y : ℝ => x ^ 2 + (0:ℝ) * y + 0 * y ^ 2) = 1 / 12 := by
    unfold triInt
    have houter : Set.EqOn (fun x : ℝ => ∫ y in (0:ℝ)..(1 - x), x ^ 2 + (0:ℝ) * y + 0 * y ^ 2)
        (fun x : ℝ => x ^ 2 * (1 - x) + 0 * ((1 - x) ^ 2 / 2) + 0 * ((1 - x) ^ 3 / 3)) [[0, 1]] :=
      fun x _ => inner_quad (fun x => x ^ 2) (fun _ => (0:ℝ)) (fun _ => 0) x
    rw [intervalIntegral.integral_congr houter]
    have hpoly : Set.EqOn
        (fun x : ℝ => x ^ 2 * (1 - x) + 0 * ((1 - x) ^ 2 / 2) + 0 * ((1 - x) ^ 3 / 3))
        (fun x : ℝ => (0:ℝ) + 0 * x + 1 * x ^ 2 + (-1) * x ^ 3) [[0, 1]] :=
      fun x _ => (by ring :
        x ^ 2 * (1 - x) + 0 * ((1 - x) ^ 2 / 2) + 0 * ((1 - x) ^ 3 / 3)
          = (0:ℝ) + 0 * x + 1 * x ^ 2 + (-1) * x ^ 3)
    rw [intervalIntegral.integral_congr hpoly, integral_poly3]
    norm_num
  exact (triInt_congr hform).trans hval

/-- `∫_T q* = 1/12`（与 `∫_T p*` 同 → 胞均值相同）。 -/
theorem triInt_pfun_qstar : triInt (pfun qstar) = 1 / 12 := by
  have hform : ∀ x y : ℝ, pfun qstar x y
      = ((1 / 2) * x ^ 2 + (1 / 3) * x) + (-(1 / 3)) * y + (1 / 2) * y ^ 2 := by
    intro x y
    rw [pfun_qstar_eq]
    ring
  have hval : triInt (fun x y : ℝ =>
      ((1 / 2) * x ^ 2 + (1 / 3) * x) + (-(1 / 3)) * y + (1 / 2) * y ^ 2) = 1 / 12 := by
    unfold triInt
    have houter : Set.EqOn
        (fun x : ℝ => ∫ y in (0:ℝ)..(1 - x),
          ((1 / 2) * x ^ 2 + (1 / 3) * x) + (-(1 / 3)) * y + (1 / 2) * y ^ 2)
        (fun x : ℝ => ((1 / 2) * x ^ 2 + (1 / 3) * x) * (1 - x)
          + (-(1 / 3)) * ((1 - x) ^ 2 / 2) + (1 / 2) * ((1 - x) ^ 3 / 3)) [[0, 1]] :=
      fun x _ => inner_quad (fun x => (1 / 2) * x ^ 2 + (1 / 3) * x)
        (fun _ => -(1 / 3)) (fun _ => (1 / 2) : ℝ → ℝ) x
    rw [intervalIntegral.integral_congr houter]
    have hpoly : Set.EqOn
        (fun x : ℝ => ((1 / 2) * x ^ 2 + (1 / 3) * x) * (1 - x)
          + (-(1 / 3)) * ((1 - x) ^ 2 / 2) + (1 / 2) * ((1 - x) ^ 3 / 3))
        (fun x : ℝ => (0:ℝ) + (1 / 6) * x + (1 / 2) * x ^ 2 + (-(2 / 3)) * x ^ 3) [[0, 1]] :=
      fun x _ => (by ring :
        ((1 / 2) * x ^ 2 + (1 / 3) * x) * (1 - x)
          + (-(1 / 3)) * ((1 - x) ^ 2 / 2) + (1 / 2) * ((1 - x) ^ 3 / 3)
          = (0:ℝ) + (1 / 6) * x + (1 / 2) * x ^ 2 + (-(2 / 3)) * x ^ 3)
    rw [intervalIntegral.integral_congr hpoly, integral_poly3]
    norm_num
  exact (triInt_congr hform).trans hval

/-- `∫_T |∇p*|² = 4∫_T x² = 1/3`。 -/
theorem triInt_grad_pstar :
    triInt (fun x y => dx pstar x y ^ 2 + dy pstar x y ^ 2) = 1 / 3 := by
  have hform : ∀ x y : ℝ, dx pstar x y ^ 2 + dy pstar x y ^ 2
      = (4 * x ^ 2 : ℝ) + 0 * y + 0 * y ^ 2 := by
    intro x y
    rw [dx_pstar_eq, dy_pstar_eq]
    ring
  have hval : triInt (fun x y : ℝ => (4 * x ^ 2 : ℝ) + 0 * y + 0 * y ^ 2) = 1 / 3 := by
    unfold triInt
    have houter : Set.EqOn (fun x : ℝ => ∫ y in (0:ℝ)..(1 - x), (4 * x ^ 2 : ℝ) + 0 * y + 0 * y ^ 2)
        (fun x : ℝ => 4 * x ^ 2 * (1 - x) + 0 * ((1 - x) ^ 2 / 2) + 0 * ((1 - x) ^ 3 / 3)) [[0, 1]] :=
      fun x _ => inner_quad (fun x => 4 * x ^ 2) (fun _ => (0:ℝ)) (fun _ => 0) x
    rw [intervalIntegral.integral_congr houter]
    have hpoly : Set.EqOn
        (fun x : ℝ => 4 * x ^ 2 * (1 - x) + 0 * ((1 - x) ^ 2 / 2) + 0 * ((1 - x) ^ 3 / 3))
        (fun x : ℝ => (0:ℝ) + 0 * x + 4 * x ^ 2 + (-4) * x ^ 3) [[0, 1]] :=
      fun x _ => (by ring :
        4 * x ^ 2 * (1 - x) + 0 * ((1 - x) ^ 2 / 2) + 0 * ((1 - x) ^ 3 / 3)
          = (0:ℝ) + 0 * x + 4 * x ^ 2 + (-4) * x ^ 3)
    rw [intervalIntegral.integral_congr hpoly, integral_poly3]
    norm_num
  exact (triInt_congr hform).trans hval

/-- `∫_T |∇q*|² = 5/18`（与上式差 `−1/18` ⇒ 能量差 `−1/36`）。 -/
theorem triInt_grad_qstar :
    triInt (fun x y => dx qstar x y ^ 2 + dy qstar x y ^ 2) = 5 / 18 := by
  have hform : ∀ x y : ℝ, dx qstar x y ^ 2 + dy qstar x y ^ 2
      = (x ^ 2 + (2 / 3) * x + 2 / 9) + (-(2 / 3)) * y + 1 * y ^ 2 := by
    intro x y
    rw [dx_qstar_eq, dy_qstar_eq]
    ring
  have hval : triInt (fun x y : ℝ =>
      (x ^ 2 + (2 / 3) * x + 2 / 9) + (-(2 / 3)) * y + 1 * y ^ 2) = 5 / 18 := by
    unfold triInt
    have houter : Set.EqOn
        (fun x : ℝ => ∫ y in (0:ℝ)..(1 - x),
          (x ^ 2 + (2 / 3) * x + 2 / 9) + (-(2 / 3)) * y + 1 * y ^ 2)
        (fun x : ℝ => (x ^ 2 + (2 / 3) * x + 2 / 9) * (1 - x)
          + (-(2 / 3)) * ((1 - x) ^ 2 / 2) + 1 * ((1 - x) ^ 3 / 3)) [[0, 1]] :=
      fun x _ => inner_quad (fun x => x ^ 2 + (2 / 3) * x + 2 / 9)
        (fun _ => -(2 / 3)) (fun _ => 1) x
    rw [intervalIntegral.integral_congr houter]
    have hpoly : Set.EqOn
        (fun x : ℝ => (x ^ 2 + (2 / 3) * x + 2 / 9) * (1 - x)
          + (-(2 / 3)) * ((1 - x) ^ 2 / 2) + 1 * ((1 - x) ^ 3 / 3))
        (fun x : ℝ => (2 / 9) + (1 / 9) * x + 1 * x ^ 2 + (-(4 / 3)) * x ^ 3) [[0, 1]] :=
      fun x _ => (by ring :
        (x ^ 2 + (2 / 3) * x + 2 / 9) * (1 - x)
          + (-(2 / 3)) * ((1 - x) ^ 2 / 2) + 1 * ((1 - x) ^ 3 / 3)
          = (2 / 9) + (1 / 9) * x + 1 * x ^ 2 + (-(4 / 3)) * x ^ 3)
    rw [intervalIntegral.integral_congr hpoly, integral_poly3]
    norm_num
  exact (triInt_congr hform).trans hval

/-! ### 面均值六项（1D，poly3 直读） -/

theorem faceMean0_pstar : faceMean0 pstar = 1 / 3 := by
  unfold faceMean0
  have h : Set.EqOn (fun t : ℝ => pfun pstar t 0)
      (fun t : ℝ => (0:ℝ) + 0 * t + 1 * t ^ 2 + 0 * t ^ 3) [[0, 1]] :=
    fun t _ => (pfun_pstar_eq t 0).trans (by ring)
  rw [intervalIntegral.integral_congr h, integral_poly3]
  norm_num

theorem faceMean0_qstar : faceMean0 qstar = 1 / 3 := by
  unfold faceMean0
  have h : Set.EqOn (fun t : ℝ => pfun qstar t 0)
      (fun t : ℝ => (0:ℝ) + (1 / 3) * t + (1 / 2) * t ^ 2 + 0 * t ^ 3) [[0, 1]] :=
    fun t _ => (pfun_qstar_eq t 0).trans (by ring)
  rw [intervalIntegral.integral_congr h, integral_poly3]
  norm_num

theorem faceMean1_pstar : faceMean1 pstar = 0 := by
  unfold faceMean1
  have h : Set.EqOn (fun t : ℝ => pfun pstar 0 t)
      (fun t : ℝ => (0:ℝ) + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) [[0, 1]] :=
    fun t _ => (pfun_pstar_eq 0 t).trans (by ring)
  rw [intervalIntegral.integral_congr h, integral_poly3]
  norm_num

theorem faceMean1_qstar : faceMean1 qstar = 0 := by
  unfold faceMean1
  have h : Set.EqOn (fun t : ℝ => pfun qstar 0 t)
      (fun t : ℝ => (0:ℝ) + (-(1 / 3)) * t + (1 / 2) * t ^ 2 + 0 * t ^ 3) [[0, 1]] :=
    fun t _ => (pfun_qstar_eq 0 t).trans (by ring)
  rw [intervalIntegral.integral_congr h, integral_poly3]
  norm_num

theorem faceMean2_pstar : faceMean2 pstar = 1 / 3 := by
  unfold faceMean2
  have h : Set.EqOn (fun t : ℝ => pfun pstar t (1 - t))
      (fun t : ℝ => (0:ℝ) + 0 * t + 1 * t ^ 2 + 0 * t ^ 3) [[0, 1]] :=
    fun t _ => (pfun_pstar_eq t (1 - t)).trans (by ring)
  rw [intervalIntegral.integral_congr h, integral_poly3]
  norm_num

theorem faceMean2_qstar : faceMean2 qstar = 1 / 3 := by
  unfold faceMean2
  have h : Set.EqOn (fun t : ℝ => pfun qstar t (1 - t))
      (fun t : ℝ => (1 / 6) + (-(1 / 3)) * t + 1 * t ^ 2 + 0 * t ^ 3) [[0, 1]] :=
    fun t _ => (pfun_qstar_eq t (1 - t)).trans (by ring)
  rw [intervalIntegral.integral_congr h, integral_poly3]
  norm_num

/-! ### 胞均值与能量 -/

theorem cellMean_pstar : cellMean pstar = 1 / 6 := by
  unfold cellMean
  rw [triInt_pfun_pstar]
  norm_num

theorem cellMean_qstar : cellMean qstar = 1 / 6 := by
  unfold cellMean
  rw [triInt_pfun_qstar]
  norm_num

theorem energy_pstar : energy pstar = 1 / 6 := by
  unfold energy
  rw [triInt_grad_pstar]
  norm_num

theorem energy_qstar : energy qstar = 5 / 36 := by
  unfold energy
  rw [triInt_grad_qstar]
  norm_num

/-! ## 4. 判死（P3：「p|_K 是最小元 ⇒ 重构精确」） -/

/-- `q*` 与 `p*` 数据全同（同一 `A_K(u,v)`）。 -/
theorem sameData_qstar_pstar : sameData qstar pstar :=
  ⟨cellMean_qstar.trans cellMean_pstar.symm,
    faceMean0_qstar.trans faceMean0_pstar.symm,
    faceMean1_qstar.trans faceMean1_pstar.symm,
    faceMean2_qstar.trans faceMean2_pstar.symm⟩

/-- 严格更优：`E(q*) = 5/36 < 1/6 = E(p*)`。 -/
theorem energy_qstar_lt_pstar : energy qstar < energy pstar := by
  rw [energy_qstar, energy_pstar]
  norm_num

/-- 反例本体：`p* = x²` 不是其数据类的能量极小元。 -/
theorem pstar_not_minimizer :
    ∃ q : Fin 6 → ℝ, sameData q pstar ∧ energy q < energy pstar :=
  ⟨qstar, sameData_qstar_pstar, energy_qstar_lt_pstar⟩

/-- `q* ≠ p*`：数据类极小元（KKT 解，见 blocker）不是 `p*` 本身 ⇒ 重构不精确。 -/
theorem qstar_ne_pstar : qstar ≠ pstar := by
  intro h
  have h1 : qstar 1 ≠ pstar 1 := by norm_num [pstar, qstar]
  exact h1 (congrFun h 1)

/-- spec §6 可证伪陈述（P3 复现，字面口径）：任一 P₂ 场都是其数据类
`A_K(u,v) = {q : sameData q p}` 中的能量最小元（⇒ 重构精确、名义 3 阶）。 -/
def SpecP3Claim : Prop :=
  ∀ p q : Fin 6 → ℝ, sameData q p → energy p ≤ energy q

/-- **判死定理（反例 A）**：spec §6 的「最小元」主张为假。
最小 patch（单胞）、显式 ℚ 数据：`p* = x²` 被同数据的 `q* = (x−y)/3 + (x²+y²)/2`
严格压低能量。P3 门死；名义 3 阶主张一并死（数值 `P3-rates` 红）。 -/
theorem aug_cond_p3_reproduction_false : ¬ SpecP3Claim := by
  intro h
  have hle := h pstar qstar sameData_qstar_pstar
  exact (not_le.mpr energy_qstar_lt_pstar) hle

/-! ## 5. 附带判死（P1 字面规格：spec §2 通量定标 `F̂ = −λ_σ/|K|`）

共享面变量驻值给 `λ^K_σ + λ^L_σ = 0`；字面定标下
`F̂_K + F̂_L = −λ^K/|K| + λ^K/|L|`，不等面积两胞上不为零——量纲不自洽
（仅 `|σ| ≡ 1` 相容）。自洽修复 `F̂ = −λ_σ/|σ|`（`probe.lean: p1a_fvBalance` 定标）下
P1 机制存活；本条判死的是规格字面，属可修笔误。 -/

theorem aug_cond_p1_flux_scaling_false :
    ¬ ∀ (KArea LArea lam : ℝ), 0 < KArea → 0 < LArea →
      -(lam / KArea) + -(-lam / LArea) = 0 := by
  intro h
  have h2 := h (1 / 2) 1 1 (by norm_num) (by norm_num)
  norm_num at h2

/-! ## 6. 公理审计（仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms HOFVM.AugCondRefute.deriv_pfun_x
#print axioms HOFVM.AugCondRefute.energy_eq_deriv
#print axioms HOFVM.AugCondRefute.triInt_grad_qstar
#print axioms HOFVM.AugCondRefute.sameData_qstar_pstar
#print axioms HOFVM.AugCondRefute.energy_qstar_lt_pstar
#print axioms HOFVM.AugCondRefute.pstar_not_minimizer
#print axioms HOFVM.AugCondRefute.aug_cond_p3_reproduction_false
#print axioms HOFVM.AugCondRefute.aug_cond_p1_flux_scaling_false

end

end HOFVM.AugCondRefute
