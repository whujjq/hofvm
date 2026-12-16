/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.FiniteVolume.CellGeometry
import CMath.Scheme.Gradients

/-!
# 超收敛的代数核心：HP(α) 网格假设 + `g_K` 缺陷展开

论文在正弦/Kershaw 网格上观察到 `H¹` 近二阶（理论只保证一阶），机制是：
**曲率项在单元内成对抵消**，残差由几何不对称张量

  `E_K = ∑_σ rot90(y_σ) ⊗ e_σ ⊗ y_σ`（`CMath.Etens`）

度量。本文件在 ℚ 上形式化这条路线的**代数形式**（无根号约定、
`finRotate` 后继约定照旧）：

* **`HP_alpha`**：HP(α) 网格假设 `|E_K|` 每分量 `≤ c₁ h^{3+α}`。
  ℚ 上没有有理指数幂，超收敛余量 `α` 取自然数，指数写成字面 `3 + α`。
* **`EK_parallelogram_zero`**：平行四边形上 `E_K = 0`（复用
  `E_zero_of_parallelogram`），故平行四边形网格自动满足任意 HP(α)。
* **`gK_defect_eq_EK`**（精确恒等式，无 `O(h²)` 余项）：二次场
  `u(x) = a + b·x + ½ Q(x)`（`Q` 为对称 Hessian 的二次型）的离散平均梯度
  满足

    `g_K(u) = b + H·x̄ + (1/|K|) (E_K : H)`，`x̄ = vmean v`，

  即 `g_K` 缺陷**恰好**是 `E_K` 与 Hessian 的缩并除以面积——
  这就是论文 `g_K(I_h u) - ∇u(x_K) = (1/|K|) E_K : ∇²u + O(h²)` 的
  ℚ 代数核心（二次场上 `O(h²)` 余项为零）。
* **`gK_defect_le`**：由 HP(α) 得缺陷界
  `|defect| · |K| ≤ c₁ h^{3+α} (|h₀₀| + 2|h₀₁| + |h₁₁|)`。
* **`gK_defect_zero_of_parallelogram`**：平行四边形上二次场无缺陷
  （超收敛机制的精确表述）。

渐近分析（把 `E_K` 小变成 `H¹` 阶高）不在本文件范围，见 ROADMAP.md。
-/

namespace CMath.Super

open CMath.Scheme (gK delta nstar_edge_sum sum_dot_edge_smul_nstar)

set_option maxHeartbeats 400000

/-! ## 1. HP(α) 网格假设 -/

/-- **HP(α) 网格假设**（ℚ 版）：几何不对称张量 `E_K` 的每个分量被
`c₁ h^{3+α}` 控制。ℚ 上没有 `h^α`（无根号约定），故 `α : ℕ` 记整数阶超收敛余量，
指数写成字面 `3 + α`。 -/
def HP_alpha (v : Fin 4 → Pt) (h c₁ : ℚ) (α : ℕ) : Prop :=
  ∀ i j k : Fin 2, |Etens v i j k| ≤ c₁ * h^(3 + α)

/-- 平行四边形 `(a, a+u, a+u+w, a+w)` 上 `E_K = 0`（重新导出既有结果）。 -/
theorem EK_parallelogram_zero (a u w : Pt) :
    Etens ![a, a + u, a + u + w, a + w] = 0 :=
  E_zero_of_parallelogram a u w

/-- 平行四边形单元自动满足任意 HP(α)（`E_K = 0 ≤ c₁ h^{3+α}`）。 -/
theorem HP_alpha_parallelogram (a u w : Pt) (h c₁ : ℚ) (α : ℕ)
    (hc : 0 ≤ c₁) (hh : 0 ≤ h) :
    HP_alpha ![a, a + u, a + u + w, a + w] h c₁ α := by
  intro i j k
  have hE : Etens ![a, a + u, a + u + w, a + w] i j k = 0 := by
    simp only [EK_parallelogram_zero a u w, Pi.zero_apply]
  rw [hE, abs_zero]
  exact mul_nonneg hc (pow_nonneg hh (3 + α))

/-! ## 2. 二次场、Hessian 缩并与边差分密度 -/

/-- 对称 Hessian 的二次型 `Q(x) = h₀₀ x₀² + 2 h₀₁ x₀ x₁ + h₁₁ x₁²`
（离散 Hessian `[[h₀₀,h₀₁],[h₀₁,h₁₁]]` 的无根号替身）。 -/
def qd (h00 h01 h11 : ℚ) (x : Pt) : ℚ :=
  h00 * x 0 * x 0 + 2 * h01 * x 0 * x 1 + h11 * x 1 * x 1

/-- 二次场 `u(x) = a + b·x + ½ Q(x)`。 -/
def qf (a : ℚ) (b : Pt) (h00 h01 h11 : ℚ) (x : Pt) : ℚ :=
  a + dot b x + (1 / 2) * qd h00 h01 h11 x

/-- 二次场的精确梯度 `∇u(x) = b + H x`。 -/
def Hvec (h00 h01 h11 : ℚ) (x : Pt) : Pt :=
  ![h00 * x 0 + h01 * x 1, h01 * x 0 + h11 * x 1]

/-- `E_K : ∇²u` 的缩并：`(E_K : H)_i = h₀₀ Eᵢ₀₀ + h₀₁ (Eᵢ₀₁ + Eᵢ₁₀) + h₁₁ Eᵢ₁₁`。 -/
def EK_contract (v : Fin 4 → Pt) (h00 h01 h11 : ℚ) : Pt :=
  fun i => h00 * Etens v i 0 0 + h01 * (Etens v i 0 1 + Etens v i 1 0) + h11 * Etens v i 1 1

/-- 二次项沿边的差分密度 `qm σ = x_σᵀ H e_σ`（`x_σ` 边中点、`e_σ` 边向量）。 -/
def qm (v : Fin 4 → Pt) (h00 h01 h11 : ℚ) (σ : Fin 4) : ℚ :=
  h00 * cellMid v σ 0 * edgeVector v σ 0
    + h01 * (cellMid v σ 0 * edgeVector v σ 1 + cellMid v σ 1 * edgeVector v σ 0)
    + h11 * cellMid v σ 1 * edgeVector v σ 1

/-! ## 3. 桥接：`er`/`yr`（Polygon，`σ+1`）↔ `edgeVector`/`cellMid`（`finRotate`） -/

/-- 有向边向量两种写法一致。 -/
theorem er_eq_edgeVector (v : Fin 4 → Pt) (σ : Fin 4) : er v σ = edgeVector v σ := by
  funext i
  show v (σ + 1) i - v σ i = v (finRotate 4 σ) i - v σ i
  rw [finRotate_apply]

/-- `yr`（参考点取顶点平均）就是 `cellMid - vmean`。 -/
theorem yr_eq_cellMid_sub_vmean (v : Fin 4 → Pt) (σ : Fin 4) :
    yr v (vmean v) σ = cellMid v σ - vmean v := by
  funext i
  show mid (v σ) (v (σ + 1)) i - vmean v i = (cellMid v σ - vmean v) i
  simp only [Pi.sub_apply, cellMid]
  rw [finRotate_apply]

/-- `nstar` 按参考点分解：`N*_σ = rot90(y_σ) + rot90(x̄ - barycenter)`。 -/
theorem nstar_eq (v : Fin 4 → Pt) (σ : Fin 4) :
    nstar v σ = rot90 (yr v (vmean v) σ) + rot90 (vmean v - barycenter v) := by
  have hsub : cellMid v σ - barycenter v
      = (cellMid v σ - vmean v) + (vmean v - barycenter v) := by
    rw [← sub_add_sub_cancel (cellMid v σ) (vmean v) (barycenter v)]
  show rot90 (cellMid v σ - barycenter v) = _
  rw [hsub, rot90_add, ← yr_eq_cellMid_sub_vmean v σ]

/-- 边中点 = `yr + vmean`。 -/
theorem cellMid_eq_yr_add_vmean (v : Fin 4 → Pt) (σ : Fin 4) :
    cellMid v σ = yr v (vmean v) σ + vmean v := by
  rw [← sub_add_cancel (cellMid v σ) (vmean v)]
  rw [← yr_eq_cellMid_sub_vmean v σ]

/-! ## 4. 二次场的边差分代数 -/

/-- `qm` 是二次型边差分的一半：`qm σ = ½ (Q(v_{σ+1}) - Q(v_σ))`（对称性自动满足）。 -/
theorem qm_eq_half_qd (v : Fin 4 → Pt) (h00 h01 h11 : ℚ) (σ : Fin 4) :
    qm v h00 h01 h11 σ
      = (1 / 2) * (qd h00 h01 h11 (v (finRotate 4 σ)) - qd h00 h01 h11 (v σ)) := by
  have h2 : 2 * qm v h00 h01 h11 σ
      = qd h00 h01 h11 (v (finRotate 4 σ)) - qd h00 h01 h11 (v σ) := by
    simp only [qm, qd, cellMid, edgeVector, mid]
    ring
  calc qm v h00 h01 h11 σ = (1 / 2) * (2 * qm v h00 h01 h11 σ) := by ring
    _ = (1 / 2) * (qd h00 h01 h11 (v (finRotate 4 σ)) - qd h00 h01 h11 (v σ)) := by rw [h2]

/-- 望远镜求和：`∑_σ qm σ = 0`。 -/
theorem sum_qm_zero (v : Fin 4 → Pt) (h00 h01 h11 : ℚ) :
    (∑ σ : Fin 4, qm v h00 h01 h11 σ) = 0 := by
  have hcongr : (∑ σ : Fin 4, qm v h00 h01 h11 σ)
      = (∑ σ : Fin 4, (1 / 2) * (qd h00 h01 h11 (v (finRotate 4 σ)) - qd h00 h01 h11 (v σ))) :=
    Finset.sum_congr rfl (fun σ _ => qm_eq_half_qd v h00 h01 h11 σ)
  have hshift : (∑ σ : Fin 4, qd h00 h01 h11 (v (finRotate 4 σ)))
      = ∑ σ : Fin 4, qd h00 h01 h11 (v σ) :=
    sum_cyclic_shift (fun σ => qd h00 h01 h11 (v σ))
  rw [hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib, hshift]
  ring

/-- 二次场的边差分：`δ_σ u = -(b·e_σ + qm σ)`。 -/
theorem delta_qf (v : Fin 4 → Pt) (a : ℚ) (b : Pt) (h00 h01 h11 : ℚ) (σ : Fin 4) :
    delta (fun τ => qf a b h00 h01 h11 (v τ)) σ
      = -(dot b (edgeVector v σ) + qm v h00 h01 h11 σ) := by
  simp only [delta, qf, dot, edgeVector]
  have hqm : qm v h00 h01 h11 σ
      = (1 / 2) * (qd h00 h01 h11 (v (finRotate 4 σ)) - qd h00 h01 h11 (v σ)) :=
    qm_eq_half_qd v h00 h01 h11 σ
  rw [hqm]
  ring

/-! ## 5. 矩恒等式：`∑_σ (e_σ)_j · rot90(y_σ)_i = |K| δ_ij` -/

/-- `MmatO` 恒等式（`fan_weighted_normal_n`）在 `yr` 参考点下的形式。 -/
theorem sum_er_rot90_yr (v : Fin 4 → Pt) (i j : Fin 2) :
    (∑ σ : Fin 4, edgeVector v σ j * rot90 (yr v (vmean v) σ) i)
      = area v * (if i = j then 1 else 0) := by
  have hrot : ∀ σ : Fin 4, rot90 (yr v (vmean v) σ) i
      = nstar v σ i - rot90 (vmean v - barycenter v) i := by
    intro σ
    have h := congrArg (fun z : Pt => z i) (nstar_eq v σ)
    simp only [Pi.add_apply] at h
    linarith
  have hterm1 : ∀ σ : Fin 4,
      edgeVector v σ j * rot90 (yr v (vmean v) σ) i
        = edgeVector v σ j * (nstar v σ i - rot90 (vmean v - barycenter v) i) := by
    intro σ
    rw [hrot σ]
  have hterm2 : ∀ σ : Fin 4,
      edgeVector v σ j * (nstar v σ i - rot90 (vmean v - barycenter v) i)
        = nstar v σ i * edgeVector v σ j
          - rot90 (vmean v - barycenter v) i * edgeVector v σ j := by
    intro σ
    ring
  have hstep1 : (∑ σ : Fin 4, edgeVector v σ j * rot90 (yr v (vmean v) σ) i)
      = (∑ σ : Fin 4, edgeVector v σ j * (nstar v σ i - rot90 (vmean v - barycenter v) i)) :=
    Finset.sum_congr rfl (fun σ _ => hterm1 σ)
  have hstep2 : (∑ σ : Fin 4,
        edgeVector v σ j * (nstar v σ i - rot90 (vmean v - barycenter v) i))
      = (∑ σ : Fin 4,
          (nstar v σ i * edgeVector v σ j
            - rot90 (vmean v - barycenter v) i * edgeVector v σ j)) :=
    Finset.sum_congr rfl (fun σ _ => hterm2 σ)
  rw [hstep1, hstep2, Finset.sum_sub_distrib, nstar_edge_sum v i j]
  have hmul : (∑ σ : Fin 4, rot90 (vmean v - barycenter v) i * edgeVector v σ j)
      = rot90 (vmean v - barycenter v) i * (∑ σ : Fin 4, edgeVector v σ j) := by
    rw [← Finset.mul_sum]
  have hz : (∑ σ : Fin 4, edgeVector v σ j) = 0 := by
    simpa [Finset.sum_apply, Pi.zero_apply] using
      congrArg (fun f : Pt => f j) (sum_edgeVector_zero v)
  rw [hmul, hz, mul_zero, sub_zero]

/-! ## 6. 核心恒等式：`∑_σ qm σ · N*_σ = (E_K : H) + |K| · H x̄` -/

theorem sum_qm_smul_nstar_apply (v : Fin 4 → Pt) (h00 h01 h11 : ℚ) (i : Fin 2) :
    (∑ σ : Fin 4, qm v h00 h01 h11 σ * nstar v σ i)
      = EK_contract v h00 h01 h11 i + area v * Hvec h00 h01 h11 (vmean v) i := by
  -- nstar 按参考点分解（分量形式）
  have hn : ∀ σ : Fin 4, nstar v σ i
      = rot90 (yr v (vmean v) σ) i + rot90 (vmean v - barycenter v) i := by
    intro σ
    have h := congrArg (fun z : Pt => z i) (nstar_eq v σ)
    simp only [Pi.add_apply] at h
    exact h
  -- 边中点 = yr + vmean（分量形式）
  have hcell : ∀ σ : Fin 4, ∀ j : Fin 2,
      cellMid v σ j = yr v (vmean v) σ j + vmean v j := by
    intro σ j
    have h := congrArg (fun z : Pt => z j) (cellMid_eq_yr_add_vmean v σ)
    simp only [Pi.add_apply] at h
    exact h
  -- 把 nstar 代入求和；常数项 `rot90(vmean - barycenter)` 由 `∑ qm = 0` 杀掉
  have hnsub : (∑ σ : Fin 4, qm v h00 h01 h11 σ * nstar v σ i)
      = (∑ σ : Fin 4, qm v h00 h01 h11 σ
          * (rot90 (yr v (vmean v) σ) i + rot90 (vmean v - barycenter v) i)) :=
    Finset.sum_congr rfl (fun σ _ => by rw [hn σ])
  rw [hnsub]
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  have hmul2 : (∑ σ : Fin 4, qm v h00 h01 h11 σ * rot90 (vmean v - barycenter v) i)
      = (∑ σ : Fin 4, qm v h00 h01 h11 σ) * rot90 (vmean v - barycenter v) i := by
    rw [← Finset.sum_mul]
  rw [hmul2, sum_qm_zero v h00 h01 h11, zero_mul, add_zero]
  -- 目标：∑_σ qm σ · rot90(y_σ)_i = (E_K : H)_i + |K| · (H x̄)_i
  -- 把 qm 拆成 y 部分 + o 部分（o = vmean）
  have hqmdec : ∀ σ : Fin 4,
      qm v h00 h01 h11 σ
        = (h00 * yr v (vmean v) σ 0 * edgeVector v σ 0
            + h01 * (yr v (vmean v) σ 0 * edgeVector v σ 1
                     + yr v (vmean v) σ 1 * edgeVector v σ 0)
            + h11 * yr v (vmean v) σ 1 * edgeVector v σ 1)
          + (h00 * vmean v 0 * edgeVector v σ 0
            + h01 * (vmean v 0 * edgeVector v σ 1 + vmean v 1 * edgeVector v σ 0)
            + h11 * vmean v 1 * edgeVector v σ 1) := by
    intro σ
    simp only [qm]
    rw [hcell σ 0, hcell σ 1]
    ring
  have hqmsub : (∑ σ : Fin 4, qm v h00 h01 h11 σ * rot90 (yr v (vmean v) σ) i)
      = (∑ σ : Fin 4,
          ((h00 * yr v (vmean v) σ 0 * edgeVector v σ 0
            + h01 * (yr v (vmean v) σ 0 * edgeVector v σ 1
                     + yr v (vmean v) σ 1 * edgeVector v σ 0)
            + h11 * yr v (vmean v) σ 1 * edgeVector v σ 1)
            * rot90 (yr v (vmean v) σ) i
          + (h00 * vmean v 0 * edgeVector v σ 0
            + h01 * (vmean v 0 * edgeVector v σ 1 + vmean v 1 * edgeVector v σ 0)
            + h11 * vmean v 1 * edgeVector v σ 1)
            * rot90 (yr v (vmean v) σ) i)) :=
    Finset.sum_congr rfl (fun σ _ => by
      rw [hqmdec σ]
      exact add_mul _ _ _)
  rw [hqmsub]
  rw [Finset.sum_add_distrib]
  -- y 部分 = E_K : H
  have hyPart : (∑ σ : Fin 4,
        (h00 * yr v (vmean v) σ 0 * edgeVector v σ 0
          + h01 * (yr v (vmean v) σ 0 * edgeVector v σ 1
                   + yr v (vmean v) σ 1 * edgeVector v σ 0)
          + h11 * yr v (vmean v) σ 1 * edgeVector v σ 1)
          * rot90 (yr v (vmean v) σ) i)
      = EK_contract v h00 h01 h11 i := by
    have hterm : ∀ σ : Fin 4,
        (h00 * yr v (vmean v) σ 0 * edgeVector v σ 0
          + h01 * (yr v (vmean v) σ 0 * edgeVector v σ 1
                   + yr v (vmean v) σ 1 * edgeVector v σ 0)
          + h11 * yr v (vmean v) σ 1 * edgeVector v σ 1)
          * rot90 (yr v (vmean v) σ) i
        = h00 * (rot90 (yr v (vmean v) σ) i * er v σ 0 * yr v (vmean v) σ 0)
          + h01 * (rot90 (yr v (vmean v) σ) i * er v σ 1 * yr v (vmean v) σ 0)
          + h01 * (rot90 (yr v (vmean v) σ) i * er v σ 0 * yr v (vmean v) σ 1)
          + h11 * (rot90 (yr v (vmean v) σ) i * er v σ 1 * yr v (vmean v) σ 1) := by
      intro σ
      rw [er_eq_edgeVector v σ]
      ring
    have hysub : (∑ σ : Fin 4, (_ : ℚ) * rot90 (yr v (vmean v) σ) i)
        = (∑ σ : Fin 4,
            (h00 * (rot90 (yr v (vmean v) σ) i * er v σ 0 * yr v (vmean v) σ 0)
            + h01 * (rot90 (yr v (vmean v) σ) i * er v σ 1 * yr v (vmean v) σ 0)
            + h01 * (rot90 (yr v (vmean v) σ) i * er v σ 0 * yr v (vmean v) σ 1)
            + h11 * (rot90 (yr v (vmean v) σ) i * er v σ 1 * yr v (vmean v) σ 1))) :=
      Finset.sum_congr rfl (fun σ _ => hterm σ)
    rw [hysub]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    have e00 : (∑ σ : Fin 4, rot90 (yr v (vmean v) σ) i * er v σ 0 * yr v (vmean v) σ 0)
        = Etens v i 0 0 := rfl
    have e10 : (∑ σ : Fin 4, rot90 (yr v (vmean v) σ) i * er v σ 1 * yr v (vmean v) σ 0)
        = Etens v i 1 0 := rfl
    have e01 : (∑ σ : Fin 4, rot90 (yr v (vmean v) σ) i * er v σ 0 * yr v (vmean v) σ 1)
        = Etens v i 0 1 := rfl
    have e11 : (∑ σ : Fin 4, rot90 (yr v (vmean v) σ) i * er v σ 1 * yr v (vmean v) σ 1)
        = Etens v i 1 1 := rfl
    rw [e00, e10, e01, e11]
    simp only [EK_contract]
    ring
  -- o 部分 = |K| · H x̄
  have hoPart : (∑ σ : Fin 4,
        (h00 * vmean v 0 * edgeVector v σ 0
          + h01 * (vmean v 0 * edgeVector v σ 1 + vmean v 1 * edgeVector v σ 0)
          + h11 * vmean v 1 * edgeVector v σ 1)
          * rot90 (yr v (vmean v) σ) i)
      = area v * Hvec h00 h01 h11 (vmean v) i := by
    have hterm : ∀ σ : Fin 4,
        (h00 * vmean v 0 * edgeVector v σ 0
          + h01 * (vmean v 0 * edgeVector v σ 1 + vmean v 1 * edgeVector v σ 0)
          + h11 * vmean v 1 * edgeVector v σ 1)
          * rot90 (yr v (vmean v) σ) i
        = h00 * vmean v 0 * (edgeVector v σ 0 * rot90 (yr v (vmean v) σ) i)
          + h01 * vmean v 0 * (edgeVector v σ 1 * rot90 (yr v (vmean v) σ) i)
          + h01 * vmean v 1 * (edgeVector v σ 0 * rot90 (yr v (vmean v) σ) i)
          + h11 * vmean v 1 * (edgeVector v σ 1 * rot90 (yr v (vmean v) σ) i) := by
      intro σ
      ring
    have hosub : (∑ σ : Fin 4, (_ : ℚ) * rot90 (yr v (vmean v) σ) i)
        = (∑ σ : Fin 4,
            (h00 * vmean v 0 * (edgeVector v σ 0 * rot90 (yr v (vmean v) σ) i)
            + h01 * vmean v 0 * (edgeVector v σ 1 * rot90 (yr v (vmean v) σ) i)
            + h01 * vmean v 1 * (edgeVector v σ 0 * rot90 (yr v (vmean v) σ) i)
            + h11 * vmean v 1 * (edgeVector v σ 1 * rot90 (yr v (vmean v) σ) i))) :=
      Finset.sum_congr rfl (fun σ _ => hterm σ)
    rw [hosub]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    rw [sum_er_rot90_yr v i 0, sum_er_rot90_yr v i 1]
    fin_cases i
    · simp [Hvec]
      ring
    · simp [Hvec]
      ring
  rw [hyPart, hoPart]

theorem sum_qm_smul_nstar (v : Fin 4 → Pt) (h00 h01 h11 : ℚ) :
    (∑ σ : Fin 4, qm v h00 h01 h11 σ • nstar v σ)
      = EK_contract v h00 h01 h11 + area v • Hvec h00 h01 h11 (vmean v) := by
  ext i
  rw [Finset.sum_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_qm_smul_nstar_apply v h00 h01 h11 i

/-! ## 7. 主定理：`g_K` 缺陷 = `E_K : H / |K|`（二次场上精确） -/

/-- **`g_K` 缺陷展开（二次场，精确）**：
`g_K(u) = b + H·x̄ + (1/|K|) (E_K : H)`，`u(x) = a + b·x + ½ Q(x)`、`x̄ = vmean v`。

即 `g_K(u) - ∇u(x̄) = (1/|K|) E_K : ∇²u`——论文 `O(h²)` 余项在二次场上恰为零。 -/
theorem gK_defect_eq_EK (v : Fin 4 → Pt) (a : ℚ) (b : Pt) (h00 h01 h11 : ℚ)
    (harea : area v ≠ 0) :
    gK v (fun σ => qf a b h00 h01 h11 (v σ))
      = b + Hvec h00 h01 h11 (vmean v) + (area v)⁻¹ • EK_contract v h00 h01 h11 := by
  have h1 : (∑ σ : Fin 4, delta (fun τ => qf a b h00 h01 h11 (v τ)) σ • nstar v σ)
      = -(area v • b + EK_contract v h00 h01 h11 + area v • Hvec h00 h01 h11 (vmean v)) := by
    have hdelta : ∀ σ : Fin 4,
        delta (fun τ => qf a b h00 h01 h11 (v τ)) σ • nstar v σ
          = (-(dot b (edgeVector v σ) + qm v h00 h01 h11 σ)) • nstar v σ := by
      intro σ
      rw [delta_qf v a b h00 h01 h11 σ]
    have hneg : ∀ σ : Fin 4,
        (-(dot b (edgeVector v σ) + qm v h00 h01 h11 σ)) • nstar v σ
          = -((dot b (edgeVector v σ)) • nstar v σ + (qm v h00 h01 h11 σ) • nstar v σ) := by
      intro σ
      rw [neg_smul, add_smul]
    have hsum1 : (∑ σ : Fin 4, delta (fun τ => qf a b h00 h01 h11 (v τ)) σ • nstar v σ)
        = (∑ σ : Fin 4, (-(dot b (edgeVector v σ) + qm v h00 h01 h11 σ)) • nstar v σ) :=
      Finset.sum_congr rfl (fun σ _ => hdelta σ)
    have hsum2 : (∑ σ : Fin 4, (-(dot b (edgeVector v σ) + qm v h00 h01 h11 σ)) • nstar v σ)
        = (∑ σ : Fin 4,
            (-((dot b (edgeVector v σ)) • nstar v σ
              + (qm v h00 h01 h11 σ) • nstar v σ))) :=
      Finset.sum_congr rfl (fun σ _ => hneg σ)
    rw [hsum1, hsum2, Finset.sum_neg_distrib, Finset.sum_add_distrib,
        sum_dot_edge_smul_nstar v b, sum_qm_smul_nstar v h00 h01 h11]
    abel
  have h2 : gK v (fun σ => qf a b h00 h01 h11 (v σ))
      = (area v)⁻¹ • (area v • b + EK_contract v h00 h01 h11
          + area v • Hvec h00 h01 h11 (vmean v)) := by
    show (area v)⁻¹ • (-((∑ σ : Fin 4,
      delta (fun τ => qf a b h00 h01 h11 (v τ)) σ • nstar v σ))) = _
    rw [h1]
    simp only [neg_neg]
  funext i
  rw [h2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ harea, one_mul]
  ring

/-! ## 8. HP(α) ⇒ `g_K` 缺陷界 -/

/-- **`g_K` 缺陷界**：HP(α) 下二次场的 `g_K` 缺陷满足
`|defect| · |K| ≤ c₁ h^{3+α} (|h₀₀| + 2|h₀₁| + |h₁₁|)`（`E_K : H` 逐分量三角不等式）。 -/
theorem gK_defect_le (v : Fin 4 → Pt) (a : ℚ) (b : Pt) (h00 h01 h11 : ℚ)
    (h c₁ : ℚ) (α : ℕ) (harea : area v ≠ 0) (hHP : HP_alpha v h c₁ α) :
    ∀ i : Fin 2,
      |gK v (fun σ => qf a b h00 h01 h11 (v σ)) i - (b + Hvec h00 h01 h11 (vmean v)) i|
        * |area v|
        ≤ c₁ * h^(3 + α) * (|h00| + 2 * |h01| + |h11|) := by
  intro i
  have hdef : gK v (fun σ => qf a b h00 h01 h11 (v σ)) i
        - (b + Hvec h00 h01 h11 (vmean v)) i
      = (area v)⁻¹ * EK_contract v h00 h01 h11 i := by
    rw [gK_defect_eq_EK v a b h00 h01 h11 harea]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have habs : |(area v)⁻¹ * EK_contract v h00 h01 h11 i| * |area v|
      = |EK_contract v h00 h01 h11 i| := by
    rw [abs_mul]
    have h1 : |(area v)⁻¹| * |area v| = 1 := by
      rw [← abs_mul, inv_mul_cancel₀ harea, abs_one]
    calc (|(area v)⁻¹| * |EK_contract v h00 h01 h11 i|) * |area v|
        = |EK_contract v h00 h01 h11 i| * (|(area v)⁻¹| * |area v|) := by ring
      _ = |EK_contract v h00 h01 h11 i| * 1 := by rw [h1]
      _ = |EK_contract v h00 h01 h11 i| := by ring
  have hEK : |EK_contract v h00 h01 h11 i|
      ≤ c₁ * h^(3 + α) * (|h00| + 2 * |h01| + |h11|) := by
    have e1 := hHP i 0 0
    have e2 := hHP i 0 1
    have e3 := hHP i 1 0
    have e4 := hHP i 1 1
    calc |EK_contract v h00 h01 h11 i|
        = |h00 * Etens v i 0 0
            + h01 * (Etens v i 0 1 + Etens v i 1 0)
            + h11 * Etens v i 1 1| := rfl
      _ ≤ |h00 * Etens v i 0 0 + h01 * (Etens v i 0 1 + Etens v i 1 0)|
            + |h11 * Etens v i 1 1| :=
        abs_add_le (h00 * Etens v i 0 0 + h01 * (Etens v i 0 1 + Etens v i 1 0))
          (h11 * Etens v i 1 1)
      _ ≤ (|h00 * Etens v i 0 0| + |h01 * (Etens v i 0 1 + Etens v i 1 0)|)
            + |h11 * Etens v i 1 1| :=
        add_le_add_left
          (abs_add_le (h00 * Etens v i 0 0) (h01 * (Etens v i 0 1 + Etens v i 1 0)))
          (|h11 * Etens v i 1 1|)
      _ = |h00| * |Etens v i 0 0| + |h01| * |Etens v i 0 1 + Etens v i 1 0|
            + |h11| * |Etens v i 1 1| := by
        rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |h00| * |Etens v i 0 0| + |h01| * (|Etens v i 0 1| + |Etens v i 1 0|)
            + |h11| * |Etens v i 1 1| :=
        add_le_add_left
          (add_le_add_right
            (mul_le_mul_of_nonneg_left (abs_add_le (Etens v i 0 1) (Etens v i 1 0))
              (abs_nonneg h01))
            (|h00| * |Etens v i 0 0|))
          (|h11| * |Etens v i 1 1|)
      _ ≤ |h00| * (c₁ * h^(3 + α)) + |h01| * (c₁ * h^(3 + α) + c₁ * h^(3 + α))
            + |h11| * (c₁ * h^(3 + α)) :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left e1 (abs_nonneg h00))
            (mul_le_mul_of_nonneg_left (add_le_add e2 e3) (abs_nonneg h01)))
          (mul_le_mul_of_nonneg_left e4 (abs_nonneg h11))
      _ = c₁ * h^(3 + α) * (|h00| + 2 * |h01| + |h11|) := by ring
  rw [hdef, habs]
  exact hEK

/-- 除以面积的形式（单元面积为正时）。 -/
theorem gK_defect_le_div (v : Fin 4 → Pt) (a : ℚ) (b : Pt) (h00 h01 h11 : ℚ)
    (h c₁ : ℚ) (α : ℕ) (hpos : 0 < area v) (hHP : HP_alpha v h c₁ α) :
    ∀ i : Fin 2,
      |gK v (fun σ => qf a b h00 h01 h11 (v σ)) i - (b + Hvec h00 h01 h11 (vmean v)) i|
        ≤ c₁ * h^(3 + α) * (|h00| + 2 * |h01| + |h11|) / area v := by
  intro i
  have harea : area v ≠ 0 := ne_of_gt hpos
  have h := gK_defect_le v a b h00 h01 h11 h c₁ α harea hHP i
  rw [abs_of_pos hpos] at h
  exact (le_div_iff₀ hpos).mpr h

/-! ## 9. 推论：平行四边形上二次场无缺陷（超收敛机制） -/

/-- 平行四边形单元上二次场的 `g_K` 缺陷**恰为零**：
`g_K(u) = b + H·x̄ = ∇u(x̄)`（`E_K = 0`）。 -/
theorem gK_defect_zero_of_parallelogram (a u w : Pt) (b : Pt) (h00 h01 h11 : ℚ)
    (harea : area ![a, a + u, a + u + w, a + w] ≠ 0) :
    gK ![a, a + u, a + u + w, a + w]
        (fun σ => qf 0 b h00 h01 h11 (![a, a + u, a + u + w, a + w] σ))
      = b + Hvec h00 h01 h11 (vmean ![a, a + u, a + u + w, a + w]) := by
  rw [gK_defect_eq_EK ![a, a + u, a + u + w, a + w] 0 b h00 h01 h11 harea]
  have hE : EK_contract ![a, a + u, a + u + w, a + w] h00 h01 h11 = 0 := by
    funext i
    simp [EK_contract, EK_parallelogram_zero a u w]
  rw [hE, smul_zero, add_zero]

end CMath.Super

-- 自检：非平行四边形四边形 (0,0),(1,0),(1,1),(1/2,1) 的 E_K 非零
-- （第 (0,0,0) 分量 = -1/32）。
#eval CMath.Etens ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![(1 / 2 : ℚ), 1]] 0 0 0
#eval CMath.Super.EK_contract ![![(0 : ℚ), 0], ![1, 0], ![1, 1], ![(1 / 2 : ℚ), 1]] 2 3 5

#print axioms CMath.Super.gK_defect_eq_EK
#print axioms CMath.Super.gK_defect_le
#print axioms CMath.Super.EK_parallelogram_zero
#print axioms CMath.Super.gK_defect_zero_of_parallelogram
