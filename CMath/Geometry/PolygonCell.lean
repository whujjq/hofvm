/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.Polygon

/-!
# 多边形单元 + 对偶几何 + "环三角形铺满单元"

本文件为有限体积格式建立一般 `Fin n` 边形单元的几何地基：面积、面积形心、边向量、
边中点、积分法向，以及"以形心为公共顶点把单元剖成 n 个环三角形"的铺满恒等式。

无根号约定（本仓核心约定）：ℚ 没有 `sqrt`，因此**不**定义边长 `|σ|`。一切几何量只用
边向量 `e_σ = v(σ+1) - v σ` 与积分法向 `N*_σ = rot90(mid σ - barycenter)` 表达，
都不需要长度。

循环后继用 `finRotate n`（`Mathlib.Logic.Equiv.Fin.Rotate`，等价于 `σ ↦ σ + 1` 的
模 `n` 环绕；`finRotate_apply` 断言 `finRotate n σ = σ + 1`）。它是全函数（含 `n = 0`），
故定义不需要 `NeZero n` 类型类实例。

## 主结果

* `sum_edgeVector_zero`：`∑_σ e_σ = 0`（循环移位）
* `sum_ringArea_eq_area`：`∑_σ S_{K,σ} = |K|`（论文 Eq(11) 的 Lean 版）
-/

namespace CMath

/-- 多边形有向面积（shoelace / 2） -/
def area {n : ℕ} (v : Fin n → Pt) : ℚ :=
  (∑ σ : Fin n, cross₂ (v σ) (v (finRotate n σ))) / 2

/-- 面积形心（标准多边形形心公式；点态除法，避免 `•` 与标量除法的类型类） -/
def barycenter {n : ℕ} (v : Fin n → Pt) : Pt :=
  fun i =>
    (∑ σ : Fin n, (cross₂ (v σ) (v (finRotate n σ))) * (v σ i + v (finRotate n σ) i)) /
      (6 * area v)

/-- 有向边向量 `e_σ = v(σ+1) - v σ` -/
def edgeVector {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : Pt :=
  fun i => v (finRotate n σ) i - v σ i

/-- 边中点 `x_σ = mid(v σ, v(σ+1))` -/
def cellMid {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : Pt :=
  mid (v σ) (v (finRotate n σ))

/-- 积分法向 `N*_σ = rot90(x_σ - barycenter)` -/
def nstar {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : Pt :=
  rot90 (cellMid v σ - barycenter v)

/-- 积分法向 `N*_σ = rot90(e_σ)`（P0.2）：直接由边向量旋转得到，垂直于边、不依赖形心。

与 `nstar` 的区别（重要）：`nstar = rot90(mid σ - barycenter)` **不是**一般意义上的
边法向（不垂直于边），也**不**保证相邻单元取反（见 `HOFVM/NstarCounterexample.lean`
的精确反例）。共享边反向请用 `integratedNormal_shared_edge_reversed`。 -/
def integratedNormal {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : Pt :=
  rot90 (edgeVector v σ)

/-- 环三角形有向面积 `S_{K,σ} = cross₂(v σ - x, v(σ+1) - x) / 2` -/
def ringArea {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : ℚ :=
  cross₂ (v σ - barycenter v) (v (finRotate n σ) - barycenter v) / 2

/-- 环三角形形心 `(x + v σ + v(σ+1)) / 3` -/
def ringCentroid {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : Pt :=
  fun i => (barycenter v i + v σ i + v (finRotate n σ) i) / 3

-- 叉积双线性 / 反对称（纯 `ring` 展开）
theorem cross₂_add_right (a b c : Pt) : cross₂ a (b + c) = cross₂ a b + cross₂ a c := by
  simp [cross₂]; ring

theorem cross₂_zero_right (a : Pt) : cross₂ a 0 = 0 := by
  simp [cross₂]

/-- 关键恒等式：`cross₂(a - x, b - x) = cross₂ a b + cross₂ x (a - b)` -/
theorem cross₂_sub_sub (a b x : Pt) :
    cross₂ (a - x) (b - x) = cross₂ a b + cross₂ x (a - b) := by
  simp [cross₂]; ring

/-- 叉积对第二个分量的有限和线性 -/
theorem cross₂_sum_right (a : Pt) {n : ℕ} (f : Fin n → Pt) :
    (∑ σ : Fin n, cross₂ a (f σ)) = cross₂ a (∑ σ : Fin n, f σ) := by
  simp only [cross₂]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_apply]

/-- 循环移位：`∑_σ f(σ+1) = ∑_σ f σ`（`finRotate n` 是置换） -/
theorem sum_cyclic_shift_pt {n : ℕ} (f : Fin n → Pt) :
    (∑ σ : Fin n, f (finRotate n σ)) = ∑ σ : Fin n, f σ :=
  Equiv.sum_comp (finRotate n) f

/-- `∑_σ e_σ = 0`：边向量之和为零（循环移位） -/
theorem sum_edgeVector_zero {n : ℕ} (v : Fin n → Pt) :
    (∑ σ : Fin n, edgeVector v σ) = 0 := by
  change (∑ σ : Fin n, (v (finRotate n σ) - v σ)) = 0
  rw [Finset.sum_sub_distrib, sum_cyclic_shift_pt v]
  exact sub_self _

/-- 旋转对取负交换（本层需要的最小线性性；与 `PolygonN.rot90_sub` 同族）。 -/
@[simp] theorem rot90_neg (a : Pt) : rot90 (-a) = -rot90 a := by
  funext i; fin_cases i <;> simp [rot90]

/-- 积分法向垂直于边向量：`dot (N*_σ) e_σ = 0`（无需平方根）。 -/
theorem integratedNormal_dot_edge {n : ℕ} (v : Fin n → Pt) (σ : Fin n) :
    dot (integratedNormal v σ) (edgeVector v σ) = 0 := by
  unfold integratedNormal
  rw [dot_rot90_left, cross₂_self]

/-- 共享端点反向 ⇒ 边向量反向：若同一物理边在两胞中行进方向相反
（`w τ = v(σ+1)` 且 `w(τ+1) = v σ`），则 `edgeVector w τ = - edgeVector v σ`。 -/
theorem edgeVector_shared_edge_reversed {n k : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin k → Pt) (τ : Fin k)
    (hstart : w τ = v (finRotate n σ)) (hend : w (finRotate k τ) = v σ) :
    edgeVector w τ = - edgeVector v σ := by
  unfold edgeVector
  rw [hend, hstart]
  funext i
  simp only [Pi.neg_apply]
  ring

/-- 共享边反向 ⇒ 积分法向反向：`edgeVector w τ = - edgeVector v σ` 时
`integratedNormal w τ = - integratedNormal v σ`（由 `rot90` 线性性）。 -/
theorem integratedNormal_shared_edge_reversed {n k : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin k → Pt) (τ : Fin k)
    (h : edgeVector w τ = - edgeVector v σ) :
    integratedNormal w τ = - integratedNormal v σ := by
  unfold integratedNormal
  rw [h, rot90_neg]

/-- 同上，但前提显式写成共享端点反向（不隐藏几何假设）。 -/
theorem integratedNormal_shared_edge_reversed_of_endpoints {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k)
    (hstart : w τ = v (finRotate n σ)) (hend : w (finRotate k τ) = v σ) :
    integratedNormal w τ = - integratedNormal v σ :=
  integratedNormal_shared_edge_reversed v σ w τ
    (edgeVector_shared_edge_reversed v σ w τ hstart hend)

/-- 环三角形铺满单元：`∑_σ S_{K,σ} = |K|`（论文 Eq(11)） -/
theorem sum_ringArea_eq_area {n : ℕ} (v : Fin n → Pt) :
    (∑ σ : Fin n, ringArea v σ) = area v := by
  let x : Pt := barycenter v
  have hsum0 : (∑ σ : Fin n, (v σ - v (finRotate n σ))) = 0 := by
    rw [Finset.sum_sub_distrib, sum_cyclic_shift_pt v]
    exact sub_self _
  have hring : (∑ σ : Fin n, cross₂ (v σ - x) (v (finRotate n σ) - x))
      = ∑ σ : Fin n, cross₂ (v σ) (v (finRotate n σ)) := by
    rw [Finset.sum_congr rfl (fun σ _ => cross₂_sub_sub (v σ) (v (finRotate n σ)) x)]
    rw [Finset.sum_add_distrib, cross₂_sum_right x, hsum0, cross₂_zero_right x]
    simp
  change (∑ σ : Fin n, (cross₂ (v σ - x) (v (finRotate n σ) - x)) / 2) = area v
  rw [← Finset.sum_div, hring]
  rfl

-- 自检：单位三角形
#eval area ![![(0 : ℚ), 0], ![1, 0], ![0, 1]]
#eval (∑ σ : Fin 3, ringArea ![![(0 : ℚ), 0], ![1, 0], ![0, 1]] σ)

-- 自检：单位正方形
#eval area ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]]
#eval ringArea ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] 0
#eval ringArea ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] 1
#eval ringArea ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] 2
#eval ringArea ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![0, 1]] 3

end CMath
