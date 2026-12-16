/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.Polygon

/-!
# 有限体积单元的几何不对称张量

顶点型有限体积格式在单元 `K` 上的通量由局部能量给出；误差分析里"离平行四边形有多远"
这件事，被下面这个三阶张量精确捕捉：

  `E_K = ∑_σ J(y_σ) ⊗ e_σ ⊗ y_σ`,   `y_σ = x_σ - x_K`,  `e_σ = v_{σ+1} - v_σ`.

它有两个性质（本文件均给出机器检查的证明）：

* **平行四边形上 `E_K = 0`**（`E_zero_of_parallelogram`）——这解释了为什么平行四边形网格上
  FV 格式会多出一阶：误差展开里的一阶项正比于 `E_K`。
* **假设去不掉**：给出一个非平行四边形单元，其 `E_K` 的一个分量等于 `-1/32`
  （`E_ne_zero_not_parallelogram`）。

## 与论文的关系

论文 *A parameter-free SPD vertex-centred FV scheme…* 的定理 4.5 只给一阶 `H¹` 估计；
数值上在正弦/Kershaw 网格上观察到近二阶。`E_K = 0` 是那条超收敛路线的代数核心，
但把"`E_K` 小"变成"`H¹` 阶高"属于渐近分析，不在本文件范围内（见 ROADMAP.md）。
-/

namespace CMath

/-- 几何不对称张量（三阶，2×2×2） -/
def Etens (v : Fin 4 → Pt) : Fin 2 → Fin 2 → Fin 2 → ℚ :=
  fun i j k => ∑ σ : Fin 4, rot90 (yr v (vmean v) σ) i * er v σ j * yr v (vmean v) σ k

/-- 平行四边形 `(a, a+u, a+u+w, a+w)` 的 `E_K` 恒为零。 -/
theorem E_zero_of_parallelogram (a u w : Pt) :
    Etens ![a, a + u, a + u + w, a + w] = 0 := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Etens, rot90, yr, er, mid, vmean, Fin.sum_univ_four] <;> ring

/-- 反例：把第四个顶点挪离平行四边形位置后，`E_K` 不再为零（第 (0,0,0) 分量 `= -1/32`）。 -/
theorem E_ne_zero_not_parallelogram :
    Etens ![![0, 0], ![1, 0], ![1, 1], ![(1 / 2 : ℚ), 1]] 0 0 0 = -(1 / 32) := by
  norm_num [Etens, rot90, yr, er, mid, vmean, Fin.sum_univ_four]

/-- 由 `Etens` 非零可知平行四边形假设不能从 `E_zero_of_parallelogram` 中去掉。 -/
theorem parallelogram_hypothesis_needed :
    Etens ![![0, 0], ![1, 0], ![1, 1], ![(1 / 2 : ℚ), 1]] ≠ 0 := by
  intro h
  have h0 : Etens ![![0, 0], ![1, 0], ![1, 1], ![(1 / 2 : ℚ), 1]] 0 0 0 = 0 := by
    rw [h]; rfl
  rw [E_ne_zero_not_parallelogram] at h0
  norm_num at h0

end CMath
