/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.Planar

/-!
# 多边形几何：面积、边中点、离散散度恒等式

这一文件提供有限体积（FV）离散里最常用的一条纯几何恒等式：

  `∑_σ J(x_σ - o) ⊗ (x_{σ+1} - x_σ) = |K| • 1`

其中 `x_σ` 是边中点、`J = rot90`、`o` 是任意参考点、`|K|` 是 shoelace 面积。
它是论文式 (7)（`∑ |σ| N*_σ ⊗ t_σ = |K| I`）的无根号形式，因为 `|σ| t_σ = x_{σ+1} - x_σ`。

值得注意的两点（都由下面的定理保证，而不是观察）：

* 恒等式**与参考点 `o` 无关**（因为 `∑_σ (x_{σ+1} - x_σ) = 0`）；
* 因此取面积形心还是顶点平均都成立，取哪个只是书写方便。

## 主结果

* `areaQ_shoelace`：四边形面积为 `½ ∑ cross₂ v_i v_{i+1}`（定义即此）
* `fan_weighted_normal`：上述离散散度恒等式（任意参考点）
* `fan_weighted_normal_centroid`：取顶点平均的推论

## 待做（对 Mathlib 有独立价值）

* 推广到 `Fin n`：`∑ i, rot90 (mid v i - o) ⊗ (v (i+1) - v i) = area v • 1`，
  `area v := (∑ i, cross₂ (v i) (v (i+1))) / 2`。证明需要一次下标平移
  （`Finset.sum_bij` + `ring`），本仓尚未完成，见 ROADMAP.md。
-/

namespace CMath

open Matrix

/-- 两点中点 -/
def mid (a b : Pt) : Pt := fun i => (a i + b i) / 2

/-- 四边形面积（逆时针顶点序，shoelace / 2） -/
def areaQ (v : Fin 4 → Pt) : ℚ :=
  (cross₂ (v 0) (v 1) + cross₂ (v 1) (v 2) + cross₂ (v 2) (v 3) + cross₂ (v 3) (v 0)) / 2

/-- 顶点平均（在平行四边形上等于面积形心） -/
def vmean (v : Fin 4 → Pt) : Pt :=
  fun i => (v 0 i + v 1 i + v 2 i + v 3 i) / 4

/-- 以任意参考点 `o` 的边中点位移 `y_σ = x_σ - o` -/
def yr (v : Fin 4 → Pt) (o : Pt) (σ : Fin 4) : Pt :=
  fun i => mid (v σ) (v (σ + 1)) i - o i

/-- 有向边向量 `e_σ = v_{σ+1} - v_σ = |σ| t_σ` -/
def er (v : Fin 4 → Pt) (σ : Fin 4) : Pt :=
  fun i => v (σ + 1) i - v σ i

/-- 加权矩矩阵 `M(o) = ∑_σ J(x_σ - o) ⊗ e_σ` -/
def MmatO (v : Fin 4 → Pt) (o : Pt) : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => ∑ σ : Fin 4, rot90 (yr v o σ) i * er v σ j

/-- `∑_σ J x_σ ⊗ e_σ = |K| • 1`：离散散度恒等式，任意参考点 -/
theorem fan_weighted_normal (v : Fin 4 → Pt) (o : Pt) :
    MmatO v o = areaQ v • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MmatO, rot90, yr, er, mid, areaQ, cross₂, Fin.sum_univ_four] <;> ring

/-- 推论：取参考点为顶点平均。 -/
theorem fan_weighted_normal_centroid (v : Fin 4 → Pt) :
    MmatO v (vmean v) = areaQ v • (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
  fan_weighted_normal v (vmean v)

end CMath
