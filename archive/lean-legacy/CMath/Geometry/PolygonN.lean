/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.Polygon

/-!
# 多边形几何（Fin n 版）：离散散度恒等式

把 `Polygon.lean` 里的四边形结果推广到任意 `Fin n` 顶点多边形。

主结果：

* `fan_weighted_normal_n`：`∑_σ J(x_σ - o) ⊗ (x_{σ+1} - x_σ) = area v • 1`

其中 `area v = (∑_σ cross₂ (v σ) (v (σ+1))) / 2`。

**循环后继：** 用 Mathlib 的 `finRotate n : Equiv.Perm (Fin n)`（循环 `(1, …, n)`）
表示 `σ ↦ σ+1`，它对**任意** `n`（含 `n = 0`）都有定义，签名无需 `[NeZero n]`——
`finRotate_apply` 保证在 `n ≠ 0` 时 `finRotate n σ = σ + 1`。
-/

namespace CMath

open Matrix

/-- 循环移位重排：`∑_σ f (finRotate n σ) = ∑_σ f σ`。 -/
lemma sum_cyclic_shift {n : ℕ} (f : Fin n → ℚ) :
    (∑ σ : Fin n, f (finRotate n σ)) = ∑ σ : Fin n, f σ := by
  exact Equiv.sum_comp (finRotate n) f

/-- `n` 顶点多边形面积（逆时针顶点序，shoelace / 2）。 -/
def areaN {n : ℕ} (v : Fin n → Pt) : ℚ :=
  (∑ σ : Fin n, cross₂ (v σ) (v (finRotate n σ))) / 2

/-- 有向边向量 `e_σ = v_{σ+1} - v_σ`。 -/
def ern {n : ℕ} (v : Fin n → Pt) (σ : Fin n) : Pt :=
  fun i => v (finRotate n σ) i - v σ i

/-- 以参考点 `o` 的边中点位移 `y_σ = x_σ - o`。 -/
def yrn {n : ℕ} (v : Fin n → Pt) (o : Pt) (σ : Fin n) : Pt :=
  fun i => mid (v σ) (v (finRotate n σ)) i - o i

/-- 加权矩矩阵 `M(o) = ∑_σ J(x_σ - o) ⊗ e_σ`。 -/
def MmatO_n {n : ℕ} (v : Fin n → Pt) (o : Pt) : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => ∑ σ : Fin n, rot90 (yrn v o σ) i * ern v σ j

@[simp] theorem rot90_sub (a b : Pt) : rot90 (a - b) = rot90 a - rot90 b := by
  funext i
  fin_cases i
  · simp [rot90]; ring
  · simp [rot90]

/-- `∑_σ (v_{σ+1} - v_σ) = 0`：望远镜求和 + 循环移位。 -/
theorem sum_ern_zero {n : ℕ} (v : Fin n → Pt) :
    ∑ σ : Fin n, ern v σ = 0 := by
  ext i
  simp only [ern, Finset.sum_apply, Pi.zero_apply]
  rw [Finset.sum_sub_distrib]
  rw [sum_cyclic_shift (fun σ => v σ i)]
  ring

/-- 平方望远镜：`∑_σ (f_{σ+1} - f_σ)(f_{σ+1} + f_σ) = 0`。 -/
lemma sum_sq_telescope {n : ℕ} (f : Fin n → ℚ) :
    ∑ σ : Fin n, (f (finRotate n σ) - f σ) * (f (finRotate n σ) + f σ) = 0 := by
  calc
    ∑ σ : Fin n, (f (finRotate n σ) - f σ) * (f (finRotate n σ) + f σ)
        = ∑ σ : Fin n, (f (finRotate n σ) * f (finRotate n σ) - f σ * f σ) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            ring
    _ = (∑ σ : Fin n, f (finRotate n σ) * f (finRotate n σ)) - ∑ σ : Fin n, f σ * f σ := by
            rw [Finset.sum_sub_distrib]
    _ = 0 := by
            rw [sum_cyclic_shift (fun σ => f σ * f σ)]
            ring

/-- 分部求和配对：`∑_σ (x_σ + x_{σ+1})(y_{σ+1} - y_σ) = ∑_σ (x_σ y_{σ+1} - y_σ x_{σ+1})`。 -/
lemma sum_pair_cross {n : ℕ} (x y : Fin n → ℚ) :
    (∑ σ : Fin n, (x σ + x (finRotate n σ)) * (y (finRotate n σ) - y σ))
      = ∑ σ : Fin n, (x σ * y (finRotate n σ) - y σ * x (finRotate n σ)) := by
  calc
    (∑ σ : Fin n, (x σ + x (finRotate n σ)) * (y (finRotate n σ) - y σ))
        = ∑ σ : Fin n, (x σ * y (finRotate n σ) - x σ * y σ + x (finRotate n σ) * y (finRotate n σ)
            - x (finRotate n σ) * y σ) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            ring
    _ = ∑ σ : Fin n, (x σ * y (finRotate n σ) - y σ * x (finRotate n σ)) := by
            have hshift : (∑ σ : Fin n, x (finRotate n σ) * y (finRotate n σ)) = ∑ σ : Fin n, x σ * y σ := by
              exact sum_cyclic_shift (fun σ => x σ * y σ)
            have hcomm : (∑ σ : Fin n, x (finRotate n σ) * y σ) = ∑ σ : Fin n, y σ * x (finRotate n σ) := by
              refine Finset.sum_congr rfl ?_
              intro σ _
              ring
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            rw [hshift, hcomm]
            ring_nf
            rw [← Finset.sum_sub_distrib]

/-- 把 `/2` 提出求和：`∑_σ (f_σ / 2) * g_σ = (∑_σ f_σ * g_σ) / 2`。 -/
lemma sum_mul_half {n : ℕ} (f g : Fin n → ℚ) :
    (∑ σ : Fin n, f σ / 2 * g σ) = (∑ σ : Fin n, f σ * g σ) / 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro σ _
  ring

/-- (0,0) 对角项的负号配对：`-∑_σ (y_σ + y_{σ+1})(x_{σ+1} - x_σ) = ∑_σ (x_σ y_{σ+1} - y_σ x_{σ+1})`。 -/
lemma cross_sum_p00 {n : ℕ} (v : Fin n → Pt) :
    - (∑ σ : Fin n, (v σ 1 + v (finRotate n σ) 1) * (v (finRotate n σ) 0 - v σ 0))
      = ∑ σ : Fin n, (v σ 0 * v (finRotate n σ) 1 - v σ 1 * v (finRotate n σ) 0) := by
  rw [sum_pair_cross (fun σ => v σ 1) (fun σ => v σ 0)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _
  ring

/-- 参考点 `o = 0` 时的离散散度恒等式。 -/
theorem fan_weighted_normal_n_zero {n : ℕ} (v : Fin n → Pt) :
    MmatO_n v 0 = areaN v • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MmatO_n, yrn, ern, mid, rot90, areaN, cross₂] <;>
    simp only [← finRotate_apply]
  · calc
      -∑ σ : Fin n, (v σ 1 + v (finRotate n σ) 1) / 2 * (v (finRotate n σ) 0 - v σ 0)
          = -((∑ σ : Fin n, (v σ 1 + v (finRotate n σ) 1) * (v (finRotate n σ) 0 - v σ 0)) / 2) := by
              congr 1
              exact sum_mul_half (fun σ => v σ 1 + v (finRotate n σ) 1)
                (fun σ => v (finRotate n σ) 0 - v σ 0)
      _ = (∑ σ : Fin n, (v σ 0 * v (finRotate n σ) 1 - v σ 1 * v (finRotate n σ) 0)) / 2 := by
              rw [← neg_div, cross_sum_p00]
      _ = (∑ x : Fin n, v x 0 * v (finRotate n x) 1 - ∑ x : Fin n, v x 1 * v (finRotate n x) 0) / 2 := by
              rw [Finset.sum_sub_distrib]
  · calc
      ∑ σ : Fin n, (v σ 1 + v (finRotate n σ) 1) / 2 * (v (finRotate n σ) 1 - v σ 1)
          = (∑ σ : Fin n, (v σ 1 + v (finRotate n σ) 1) * (v (finRotate n σ) 1 - v σ 1)) / 2 := by
              exact sum_mul_half (fun σ => v σ 1 + v (finRotate n σ) 1)
                (fun σ => v (finRotate n σ) 1 - v σ 1)
      _ = (∑ σ : Fin n, (v (finRotate n σ) 1 - v σ 1) * (v (finRotate n σ) 1 + v σ 1)) / 2 := by
              apply congrArg (fun t => t / 2)
              refine Finset.sum_congr rfl ?_
              intro σ _
              ring
      _ = 0 := by
              rw [sum_sq_telescope (fun σ => v σ 1)]
              norm_num
  · calc
      ∑ σ : Fin n, (v σ 0 + v (finRotate n σ) 0) / 2 * (v (finRotate n σ) 0 - v σ 0)
          = (∑ σ : Fin n, (v σ 0 + v (finRotate n σ) 0) * (v (finRotate n σ) 0 - v σ 0)) / 2 := by
              exact sum_mul_half (fun σ => v σ 0 + v (finRotate n σ) 0)
                (fun σ => v (finRotate n σ) 0 - v σ 0)
      _ = (∑ σ : Fin n, (v (finRotate n σ) 0 - v σ 0) * (v (finRotate n σ) 0 + v σ 0)) / 2 := by
              apply congrArg (fun t => t / 2)
              refine Finset.sum_congr rfl ?_
              intro σ _
              ring
      _ = 0 := by
              rw [sum_sq_telescope (fun σ => v σ 0)]
              norm_num
  · calc
      ∑ σ : Fin n, (v σ 0 + v (finRotate n σ) 0) / 2 * (v (finRotate n σ) 1 - v σ 1)
          = (∑ σ : Fin n, (v σ 0 + v (finRotate n σ) 0) * (v (finRotate n σ) 1 - v σ 1)) / 2 := by
              exact sum_mul_half (fun σ => v σ 0 + v (finRotate n σ) 0)
                (fun σ => v (finRotate n σ) 1 - v σ 1)
      _ = (∑ σ : Fin n, (v σ 0 * v (finRotate n σ) 1 - v σ 1 * v (finRotate n σ) 0)) / 2 := by
              rw [sum_pair_cross (fun σ => v σ 0) (fun σ => v σ 1)]
      _ = (∑ x : Fin n, v x 0 * v (finRotate n x) 1 - ∑ x : Fin n, v x 1 * v (finRotate n x) 0) / 2 := by
              rw [Finset.sum_sub_distrib]

/-- 恒等式与参考点 `o` 无关。 -/
lemma MmatO_n_indep_o {n : ℕ} (v : Fin n → Pt) (o : Pt) :
    MmatO_n v o = MmatO_n v 0 := by
  ext i j
  simp only [MmatO_n]
  calc
    (∑ σ : Fin n, rot90 (yrn v o σ) i * ern v σ j)
        = ∑ σ : Fin n, (rot90 (yrn v 0 σ) i - rot90 o i) * ern v σ j := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [show yrn v o σ = yrn v 0 σ - o by
              ext k; simp [yrn]]
            rw [rot90_sub]
            rfl
    _ = ∑ σ : Fin n, (rot90 (yrn v 0 σ) i * ern v σ j - rot90 o i * ern v σ j) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            ring
    _ = (∑ σ : Fin n, rot90 (yrn v 0 σ) i * ern v σ j) - rot90 o i * (∑ σ : Fin n, ern v σ j) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ σ : Fin n, rot90 (yrn v 0 σ) i * ern v σ j := by
            have h : (∑ σ : Fin n, ern v σ j) = 0 := by
              simpa [Finset.sum_apply, Pi.zero_apply] using congrArg (fun f : Pt => f j) (sum_ern_zero v)
            rw [h]
            ring

/-- `∑_σ J(x_σ - o) ⊗ e_σ = area v • 1`：离散散度恒等式，任意 `Fin n` 顶点。 -/
theorem fan_weighted_normal_n {n : ℕ} (v : Fin n → Pt) (o : Pt) :
    MmatO_n v o = areaN v • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [MmatO_n_indep_o, fan_weighted_normal_n_zero]

end CMath
