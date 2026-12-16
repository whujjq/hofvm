/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.PolygonCell
import CMath.Consistency.BrambleHilbert

/-!
# L2.1 多项式逼近定义（任务树：去公理化 Bramble-Hilbert）

本文件建立 L2（逼近论）的多项式侧基础设施：

* **多项式空间 P₂**：二维二次多项式（次数 ≤ 2），系数结构 `Poly2`；
  函数空间版本 `P2 : Set (Pt → ℚ)` 是 `Poly2.eval` 的像。
* **逼近算子 I_h**：以插值点 `xK` 为基点的一阶 Taylor 插值
  `I_h u(x) = u(xK) + ∇u(xK) · (x − xK)`，值域落在 P₁ ⊂ P₂（`ihPoly` 是它的 P₂ 载体）。
* **逼近误差**：`interpError u gu xK x = u x − I_h u(x)`；
  对二次函数有精确恒等式 `interpError_quadratic`（= 二次余项，对接 L1 `quad_taylor`）。

## 与 L1（代数基础）的对接点

* **D1（系数序）**：`Poly2` 字段序 `(a, h00, h01, h11, b)` 与 L1
  `CMath.Consistency.BrambleHilbert.QuadFun (a h00 h01 h11 : ℚ) (b : Pt)` 的参数序逐字一致；
  直接 import L1 并**统一使用规范定义**（镜像副本 `quadFun` 已删除），
  `eval_quadFun` 断言 `Poly2.eval` 与规范 `QuadFun` 逐点相等（`rfl`）。
* **D2（插值点）**：标准插值点统一用规范定义 `CMath.Consistency.BrambleHilbert.centroid3`
  （顶点平均；镜像副本已删除）。
* **D3（余项）**：`interpError_quadratic` 就是 L1 `quad_taylor` 的误差侧形式；
  L1 的 `QuadGrad` 对应本文件 `Poly2.grad`。

无根号约定：全部在 ℚ 上，范数一律用平方量表达。

## 状态

本文件**无 sorry**：P₂ 空间、I_h 算子、误差恒等式均已证明。
误差界的估计在 `CMath.Approximation.Interpolation`（`interp_error_bound` 已证）。
-/

namespace CMath.Approximation

open scoped BigOperators

/-! ## 1. 二次多项式空间 P₂ -/

/-- 二维二次多项式的系数（对应 L1 `QuadFun a h00 h01 h11 b` 的参数序）：

    p(x) = a + b₀ x₀ + b₁ x₁ + ½ (h₀₀ x₀² + 2 h₀₁ x₀ x₁ + h₁₁ x₁²)。 -/
structure Poly2 where
  /-- 常数项 -/
  a : ℚ
  /-- Hessian 对角元 h₀₀（对应 L1 `QuadFun` 的第 2 个参数） -/
  h00 : ℚ
  /-- Hessian 混合元 h₀₁（对应 L1 `QuadFun` 的第 3 个参数） -/
  h01 : ℚ
  /-- Hessian 对角元 h₁₁（对应 L1 `QuadFun` 的第 4 个参数） -/
  h11 : ℚ
  /-- 一次项系数 b = (b₀, b₁)（对应 L1 `QuadFun` 的第 5 个参数） -/
  b : Pt

namespace Poly2

/-- 多项式求值：`p(x) = a + b·x + ½ xᵀ H x`。 -/
def eval (p : Poly2) (x : Pt) : ℚ :=
  p.a + p.b 0 * x 0 + p.b 1 * x 1
    + (p.h00 * x 0 * x 0 + 2 * p.h01 * x 0 * x 1 + p.h11 * x 1 * x 1) / 2

/-- 梯度：`∇p(x) = b + H x`（对应 L1 `QuadGrad h00 h01 h11 b x`）。 -/
def grad (p : Poly2) (x : Pt) : Pt :=
  ![p.b 0 + p.h00 * x 0 + p.h01 * x 1, p.b 1 + p.h01 * x 0 + p.h11 * x 1]

/-- 二次余项：`rem p d = ½ dᵀ H d = ½ (h₀₀ d₀² + 2 h₀₁ d₀ d₁ + h₁₁ d₁²)`。 -/
def rem (p : Poly2) (d : Pt) : ℚ :=
  (p.h00 * d 0 * d 0 + 2 * p.h01 * d 0 * d 1 + p.h11 * d 1 * d 1) / 2

/-- 线性多项式（Hessian = 0）是 P₂ 的元素：P₁ ⊂ P₂。 -/
def linear (a : ℚ) (b : Pt) : Poly2 := ⟨a, 0, 0, 0, b⟩

@[simp] theorem eval_linear (a : ℚ) (b x : Pt) :
    (linear a b).eval x = a + b 0 * x 0 + b 1 * x 1 := by
  simp [linear, eval]

@[simp] theorem grad_zero (p : Poly2) (x : Pt) :
    p.grad x 0 = p.b 0 + p.h00 * x 0 + p.h01 * x 1 := by
  simp [grad]

@[simp] theorem grad_one (p : Poly2) (x : Pt) :
    p.grad x 1 = p.b 1 + p.h01 * x 0 + p.h11 * x 1 := by
  simp [grad]

end Poly2

/-! ## 2. 与 L1 `QuadFun` 的桥（对接点 D1） -/

/-- **对接点 D1**：`Poly2.eval` 与 L1 规范定义
`CMath.Consistency.BrambleHilbert.QuadFun` 逐点相等（系数序一一对应；
两侧公式逐字同式，故仍是 `rfl`）。 -/
theorem eval_quadFun (a h00 h01 h11 : ℚ) (b x : Pt) :
    (Poly2.mk a h00 h01 h11 b).eval x
      = CMath.Consistency.BrambleHilbert.QuadFun a h00 h01 h11 b x :=
  rfl

/-- 多项式空间 P₂（次数 ≤ 2 的多项式函数全体）：`Poly2.eval` 的像。 -/
def P2 : Set (Pt → ℚ) := {f | ∃ p : Poly2, ∀ x, f x = p.eval x}

/-- 每个 `Poly2` 的求值函数都属于 P₂。 -/
theorem eval_mem_P2 (p : Poly2) : (fun x => p.eval x) ∈ P2 :=
  ⟨p, fun _ => rfl⟩

/-! ## 3. 逼近算子 I_h 与逼近误差 -/

/-! 标准插值点（对接点 D2）统一用规范定义 `CMath.Consistency.BrambleHilbert.centroid3`
（三角形 `v` 的顶点平均；镜像副本已删除，本命名空间不再定义同义结构）。
三角形上与 `CMath.barycenter`（面积形心，`CMath.Geometry.PolygonCell`）重合。 -/

/-- **逼近算子 I_h**（以 `xK` 为插值点的一阶 Taylor 插值）：

    I_h u(x) = u₀ + g · (x − xK)。

ℚ 上没有微分结构，因此 u 在 `xK` 处的 jet 数据（值 `u₀ = u(xK)` 与梯度 `g = ∇u(xK)`）
显式输入；`g` 的形状与 L1 `QuadGrad` 一致（对接点 D3）。值域落在 P₁ ⊂ P₂。 -/
def Ih (xK : Pt) (u0 : ℚ) (g : Pt) (x : Pt) : ℚ :=
  u0 + CMath.dot g (x - xK)

/-- I_h 的 P₂ 载体：把插值多项式写成 `Poly2` 系数（常数项 `u₀ − g·xK`，Hessian = 0）。 -/
def ihPoly (xK : Pt) (u0 : ℚ) (g : Pt) : Poly2 :=
  ⟨u0 - (g 0 * xK 0 + g 1 * xK 1), 0, 0, 0, g⟩

/-- I_h 的值域确实落在 P₂ 里：`(ihPoly xK u0 g).eval = I_h u`。 -/
theorem eval_ihPoly (xK : Pt) (u0 : ℚ) (g x : Pt) :
    (ihPoly xK u0 g).eval x = Ih xK u0 g x := by
  simp only [ihPoly, Poly2.eval, Ih, CMath.dot, Pi.sub_apply]
  ring

/-- 函数版逼近算子：`I_h u(x) = u(xK) + ∇u(xK) · (x − xK)`。 -/
def IhFun (xK : Pt) (u : Pt → ℚ) (gu : Pt → Pt) : Pt → ℚ :=
  Ih xK (u xK) (gu xK)

/-- **逼近误差** `u − I_h u`（逐点）。 -/
def interpError (u : Pt → ℚ) (gu : Pt → Pt) (xK x : Pt) : ℚ :=
  u x - Ih xK (u xK) (gu xK) x

@[simp] theorem ih_at_center (xK : Pt) (u0 : ℚ) (g : Pt) :
    Ih xK u0 g xK = u0 := by
  simp [Ih, CMath.dot]

/-- 插值在插值点处精确：`(u − I_h u)(xK) = 0`。 -/
@[simp] theorem interpError_at_center (u : Pt → ℚ) (gu : Pt → Pt) (xK : Pt) :
    interpError u gu xK xK = 0 := by
  simp [interpError, Ih, CMath.dot]

/-- I_h 重现常数。 -/
@[simp] theorem ih_const (xK x : Pt) (c : ℚ) :
    Ih xK c 0 x = c := by
  simp [Ih, CMath.dot]

/-- **二次函数的插值误差恒等式**（对接点 D3，误差侧的 L1 `quad_taylor`）：

    q(x) − I_h q(x) = ½ (x − xK)ᵀ H (x − xK) = q.rem (x − xK)。 -/
theorem interpError_quadratic (p : Poly2) (xK x : Pt) :
    interpError p.eval p.grad xK x = p.rem (x - xK) := by
  simp only [interpError, Ih, Poly2.rem, Poly2.eval, CMath.dot, Pi.sub_apply,
    Poly2.grad_zero, Poly2.grad_one]
  ring

end CMath.Approximation

-- 红灯断言：`lake env lean CMath/Approximation/Polynomial.lean` 退出 0，且本文件无 sorry。
