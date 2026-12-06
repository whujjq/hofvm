/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.PolygonCell

/-!
# 简化版 Bramble-Hilbert：三角形上的二次函数

本文件形式化 Bramble-Hilbert 不等式的最简版本（二次函数部分）。

## 状态

**已完成**：二次 Taylor 展开（`quad_taylor`）与二次型界（`quad_bh_bound`）均已证明，
证明完整，仅依赖标准三项公理。

## 数学内容

对于三角形 $K$ 上的二次函数 $q$，质心插值误差满足：
$$|q(\mathbf{x}) - q(x_K) - \nabla q(x_K) \cdot (\mathbf{x} - x_K)|
\le \frac{1}{2}(|h_{00}| + 2|h_{01}| + |h_{11}|) \cdot \max(|x_0 - x_{K,0}|^2, |x_1 - x_{K,1}|^2)$$

## 与公理化假设的关系

`hBH` 假设：$r_{BH}^2 \le (C_{BH} \cdot h^2)^2 \cdot |w|^2$

本文件证明：对于二次函数，$r_{BH} = O(h^2)$（常数显式）。
对于一般函数，需要 Taylor 展开（连续分析），仍作 binder 假设。

## 失败记录

见 `docs/FAILURES.md` 第六波（Bramble-Hilbert 尝试）与第八波（L1.2/L1.3 收尾）。

无根号约定：全部在 ℚ 上。
-/

namespace CMath.Consistency.BrambleHilbert

open scoped BigOperators

/-! ## 1. 二次函数的定义 -/

/-- 二维二次函数：$q(\mathbf{x}) = a + b_0 x_0 + b_1 x_1 + \frac{1}{2}(h_{00} x_0^2 + 2h_{01} x_0 x_1 + h_{11} x_1^2)$。 -/
def QuadFun (a h00 h01 h11 : ℚ) (b : CMath.Pt) (x : CMath.Pt) : ℚ :=
  a + b 0 * x 0 + b 1 * x 1
    + (h00 * x 0 * x 0 + 2 * h01 * x 0 * x 1 + h11 * x 1 * x 1) / 2

/-- 二次函数的梯度：$\nabla q(\mathbf{x}) = \mathbf{b} + Q \mathbf{x}$。 -/
def QuadGrad (h00 h01 h11 : ℚ) (b : CMath.Pt) (x : CMath.Pt) : CMath.Pt :=
  ![b 0 + h00 * x 0 + h01 * x 1, b 1 + h01 * x 0 + h11 * x 1]

/-! ## 2. 三角形重心 -/

/-- 三角形重心：$x_K = (v_0 + v_1 + v_2) / 3$。 -/
def centroid3 (v : Fin 3 → CMath.Pt) : CMath.Pt :=
  ![((v 0) 0 + (v 1) 0 + (v 2) 0) / 3, ((v 0) 1 + (v 1) 1 + (v 2) 1) / 3]

/-! ## 3. 定理 -/

/-- **二次 Taylor 展开**：
$q(\mathbf{x}) = q(\mathbf{y}) + \nabla q(\mathbf{y}) \cdot (\mathbf{x} - \mathbf{y}) + \frac{1}{2} (\mathbf{x} - \mathbf{y})^{\mathsf T} Q (\mathbf{x} - \mathbf{y})$。 -/
theorem quad_taylor (a h00 h01 h11 : ℚ) (b x y : CMath.Pt) :
    QuadFun a h00 h01 h11 b x
      = QuadFun a h00 h01 h11 b y
        + CMath.dot (QuadGrad h00 h01 h11 b y) (x - y)
        + (h00 * (x 0 - y 0) * (x 0 - y 0)
            + 2 * h01 * (x 0 - y 0) * (x 1 - y 1)
            + h11 * (x 1 - y 1) * (x 1 - y 1)) / 2 := by
  -- 展开定义，把点运算（函数应用）化为标量运算
  simp only [QuadFun, QuadGrad, CMath.dot, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  -- 两边同乘分母清掉 /2，再做多项式展开
  field_simp
  ring

/-- **二次型界**：对任意基点 $\mathbf{x}_K$，
$|q(\mathbf{x}) - q(\mathbf{x}_K) - \nabla q(\mathbf{x}_K) \cdot (\mathbf{x} - \mathbf{x}_K)|
\le \frac{1}{2}(|h_{00}| + 2|h_{01}| + |h_{11}|) \cdot \max(|x_0 - x_{K,0}|^2, |x_1 - x_{K,1}|^2)$。

注：$|d|^2 = d^2$，故右端的平方项写作 $(x_i - x_{K,i})^2$；任何更大的常数 $C$ 亦可。 -/
theorem quad_bh_bound (a h00 h01 h11 : ℚ) (b x xK : CMath.Pt) :
    |QuadFun a h00 h01 h11 b x - QuadFun a h00 h01 h11 b xK
      - CMath.dot (QuadGrad h00 h01 h11 b xK) (x - xK)|
    ≤ (|h00| + 2 * |h01| + |h11|) / 2
        * max ((x 0 - xK 0) ^ 2) ((x 1 - xK 1) ^ 2) := by
  -- 第一步：quad_taylor 把主值化为二次型 / 2
  have key : QuadFun a h00 h01 h11 b x - QuadFun a h00 h01 h11 b xK
      - CMath.dot (QuadGrad h00 h01 h11 b xK) (x - xK)
      = (h00 * (x 0 - xK 0) ^ 2 + 2 * h01 * ((x 0 - xK 0) * (x 1 - xK 1))
          + h11 * (x 1 - xK 1) ^ 2) / 2 := by
    rw [quad_taylor a h00 h01 h11 b x xK]
    ring
  rw [key]
  -- 记号：d0, d1；M 记 max(d0², d1²)（写全，避免 set 引入不透明变量）
  set d0 := x 0 - xK 0
  set d1 := x 1 - xK 1
  have hd0M : d0 ^ 2 ≤ max (d0 ^ 2) (d1 ^ 2) := le_max_left _ _
  have hd1M : d1 ^ 2 ≤ max (d0 ^ 2) (d1 ^ 2) := le_max_right _ _
  -- 交叉项界：|d0 d1| ≤ max(d0², d1²)（平方差配方）
  have hcross : |d0 * d1| ≤ max (d0 ^ 2) (d1 ^ 2) := by
    have hl : d0 * d1 ≤ max (d0 ^ 2) (d1 ^ 2) := by
      nlinarith [sq_nonneg (d0 - d1), hd0M, hd1M]
    have hr : -(d0 * d1) ≤ max (d0 ^ 2) (d1 ^ 2) := by
      nlinarith [sq_nonneg (d0 + d1), hd0M, hd1M]
    exact abs_le.mpr ⟨by linarith, hl⟩
  -- 分项绝对值
  have e1 : |h00 * d0 ^ 2| = |h00| * d0 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg d0)]
  have e2 : |2 * h01 * (d0 * d1)| = 2 * |h01| * |d0 * d1| := by
    rw [abs_mul, abs_mul, abs_two]
  have e3 : |h11 * d1 ^ 2| = |h11| * d1 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg d1)]
  -- 三角不等式
  have htri : |h00 * d0 ^ 2 + 2 * h01 * (d0 * d1) + h11 * d1 ^ 2|
      ≤ |h00| * d0 ^ 2 + 2 * |h01| * |d0 * d1| + |h11| * d1 ^ 2 := by
    calc |h00 * d0 ^ 2 + 2 * h01 * (d0 * d1) + h11 * d1 ^ 2|
        ≤ |h00 * d0 ^ 2| + |2 * h01 * (d0 * d1)| + |h11 * d1 ^ 2| := abs_add_three _ _ _
      _ = |h00| * d0 ^ 2 + 2 * |h01| * |d0 * d1| + |h11| * d1 ^ 2 := by rw [e1, e2, e3]
  -- 逐项放大到 max(d0², d1²)
  have m1 : |h00| * d0 ^ 2 ≤ |h00| * max (d0 ^ 2) (d1 ^ 2) :=
    mul_le_mul_of_nonneg_left hd0M (abs_nonneg h00)
  have m2 : 2 * |h01| * |d0 * d1| ≤ 2 * |h01| * max (d0 ^ 2) (d1 ^ 2) :=
    mul_le_mul_of_nonneg_left hcross (by positivity)
  have m3 : |h11| * d1 ^ 2 ≤ |h11| * max (d0 ^ 2) (d1 ^ 2) :=
    mul_le_mul_of_nonneg_left hd1M (abs_nonneg h11)
  have hbig : |h00| * d0 ^ 2 + 2 * |h01| * |d0 * d1| + |h11| * d1 ^ 2
      ≤ |h00| * max (d0 ^ 2) (d1 ^ 2) + 2 * |h01| * max (d0 ^ 2) (d1 ^ 2)
          + |h11| * max (d0 ^ 2) (d1 ^ 2) := add_le_add (add_le_add m1 m2) m3
  -- 合并：|·/2| = |·|/2 ≤ …，最后提取公因子
  calc |(h00 * d0 ^ 2 + 2 * h01 * (d0 * d1) + h11 * d1 ^ 2) / 2|
      = |h00 * d0 ^ 2 + 2 * h01 * (d0 * d1) + h11 * d1 ^ 2| / 2 := by rw [abs_div, abs_two]
    _ ≤ (|h00| * d0 ^ 2 + 2 * |h01| * |d0 * d1| + |h11| * d1 ^ 2) / 2 :=
      div_le_div_of_nonneg_right htri two_pos.le
    _ ≤ (|h00| * max (d0 ^ 2) (d1 ^ 2) + 2 * |h01| * max (d0 ^ 2) (d1 ^ 2)
          + |h11| * max (d0 ^ 2) (d1 ^ 2)) / 2 :=
      div_le_div_of_nonneg_right hbig two_pos.le
    _ = (|h00| + 2 * |h01| + |h11|) / 2 * max (d0 ^ 2) (d1 ^ 2) := by ring

end CMath.Consistency.BrambleHilbert

-- 红灯断言：主定理证明完整，axioms 干净（grep 检查无占位符）。
-- #print axioms CMath.Consistency.BrambleHilbert.quad_taylor
-- #print axioms CMath.Consistency.BrambleHilbert.quad_bh_bound

-- 红灯断言：主定理无 sorry，axioms 干净。
#print axioms CMath.Consistency.BrambleHilbert.quad_taylor
#print axioms CMath.Consistency.BrambleHilbert.quad_bh_bound
