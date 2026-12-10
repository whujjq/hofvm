/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
全局一致性：残差配对恒等式（含边界项）+ 单元平均差估计
=========================================================

本文件在 `BoundaryFace` 的边界感知面模型上，证明带边界项的**全定义域残差恒等式**：

  ℛ_h(u; w̄) = Σ_{σ=K|L 内面} D_σ·(w̄_K − w̄_L) + Σ_{σ 边界面} D_σ·w̄_K

以及单元平均差估计（抽象，Sobolev 迹/Poincaré 输入为显式 binder）：

  |w̄_K − w̄_L| ≤ C·(‖∇w‖_{L²(K)} + ‖∇w‖_{L²(L)} + h^{-1/2}·‖[w]‖_{L²(σ)})   （内面）
  |w̄_K|      ≤ C·(‖∇w‖_{L²(K)} + h^{-1/2}·‖[w]‖_{L²(σ)})                   （边界面）

结构：
  * `faceDefectContrib`：把面缺陷 `D_σ` 变成有号贡献——内面 `interior K L` 给 K 侧
    `+D_σ`、L 侧 `−D_σ`（反对称内建）；边界面 `boundary K` 只给 K 侧 `+D_σ`（单侧）。
  * `residual`：单元残差 = 逐面有号缺陷贡献之和（`=∑_σ faceDefectContrib`）。
    这正实现 `BoundaryFace.cellBalance`，且满足 `BoundaryFace.InteriorAntisym` /
    `BoundaryFace.FaceSupport`（见连接引理），故是 BoundaryFace 面模型的一个实例。
  * `residual_pairing_identity`：主恒等式，逐面坍缩 + 求和重排（含边界项）。
  * `cell_average_difference_decomp` / `cell_average_decomp`：平均差/平均的代数分解。
  * `cell_average_difference_le` / `cell_average_le_boundary`：在抽象迹界/Poincaré 界
    binder 下由上述代数分解推出的估计（**不**证 Sobolev 迹/Poincaré 引理本身）。

`h^{-1/2}` 写作 `1 / Real.sqrt h`（`h > 0` 时良定）。

编译：cd /Users/jage/AI/hofvm && lake env lean HOFVM/GlobalConsistency.lean
-/
import HOFVM.BoundaryFace

set_option linter.unusedVariables false

namespace HOFVM.GlobalConsistency

open HOFVM.BoundaryFace


/-! ## 0. 面缺陷贡献与单元残差 -/

/-- 面缺陷 `D σ` 对单元 `J` 的有号贡献：内面 `interior K L` 给 `K` 侧 `+D σ`、`L` 侧
    `−D σ`（反对称内建）；边界面 `boundary K` 只给 `K` 侧 `+D σ`（单侧内建）。 -/
def faceDefectContrib {C M : ℕ} (ftype : Fin M → FaceType C) (D : Fin M → ℝ)
    (σ : Fin M) (J : Fin C) : ℝ :=
  match ftype σ with
  | .interior K L => (if J = K then D σ else 0) + (if J = L then -D σ else 0)
  | .boundary K => if J = K then D σ else 0

/-- 单元残差：单元 `K` 的残差 = 全部面的有号缺陷贡献之和 `∑_σ faceDefectContrib σ K`。 -/
def residual {C M : ℕ} (ftype : Fin M → FaceType C) (D : Fin M → ℝ) (K : Fin C) : ℝ :=
  ∑ σ : Fin M, faceDefectContrib ftype D σ K


/-! ## 1. 连接到 BoundaryFace 面模型 -/

/-- `faceDefectContrib` 实现了 BoundaryFace 的 `InteriorAntisym`：
    内面两侧贡献反对称 `F_{L,σ} = −F_{K,σ}`（内建于定义，无需额外假设）。 -/
theorem faceDefectContrib_antisym {C M : ℕ} (ftype : Fin M → FaceType C) (D : Fin M → ℝ) :
    InteriorAntisym ftype (faceDefectContrib ftype D) := by
  intro σ K L hσ
  unfold faceDefectContrib
  rw [hσ]
  by_cases hKL : K = L
  · subst hKL
    simp
  · have hLK : L ≠ K := Ne.symm hKL
    simp [hKL, hLK]

/-- `faceDefectContrib` 实现了 BoundaryFace 的 `FaceSupport`：
    面只对相邻单元沉积贡献，非邻接单元为 0。 -/
theorem faceDefectContrib_support {C M : ℕ} (ftype : Fin M → FaceType C) (D : Fin M → ℝ) :
    FaceSupport ftype (faceDefectContrib ftype D) := by
  intro σ J hnot
  cases hσ : ftype σ with
  | interior K L =>
      have hnot' : ¬ (J = K ∨ J = L) := by
        intro h
        exact hnot (by rw [hσ]; simpa [FaceType.incident] using h)
      have hJK : J ≠ K := fun h => hnot' (Or.inl h)
      have hJL : J ≠ L := fun h => hnot' (Or.inr h)
      unfold faceDefectContrib
      rw [hσ]
      simp [hJK, hJL]
  | boundary K =>
      have hJK : J ≠ K := by
        intro h
        exact hnot (by rw [hσ]; simpa [FaceType.incident] using h)
      unfold faceDefectContrib
      rw [hσ]
      simp [hJK]

/-- `residual` 正是 `cellBalance` 在 `faceDefectContrib` 上的实例。 -/
theorem residual_eq_cellBalance {C M : ℕ} (ftype : Fin M → FaceType C) (D : Fin M → ℝ) :
    residual ftype D = cellBalance (faceDefectContrib ftype D) := by
  rfl


/-! ## 2. 逐面坍缩：∑_J 贡献·w̄_J -/

/-- **逐面配对坍缩**：把面 σ 的有号缺陷贡献与单元平均 `w̄` 配对求和。
    * 内面 `interior K L`：`D σ·w̄_K + (−D σ)·w̄_L = D σ·(w̄_K − w̄_L)`；
    * 边界面 `boundary K`：`D σ·w̄_K`。 -/
theorem sum_faceDefectContrib_mul {C M : ℕ} (ftype : Fin M → FaceType C)
    (D : Fin M → ℝ) (wbar : Fin C → ℝ) (σ : Fin M) :
    ∑ J : Fin C, faceDefectContrib ftype D σ J * wbar J
      = match ftype σ with
        | .interior K L => D σ * (wbar K - wbar L)
        | .boundary K => D σ * wbar K := by
  cases hσ : ftype σ with
  | interior K L =>
      have hmain : ∑ J : Fin C, faceDefectContrib ftype D σ J * wbar J
          = D σ * (wbar K - wbar L) := by
        calc
          ∑ J : Fin C, faceDefectContrib ftype D σ J * wbar J
            = ∑ J : Fin C, (((if J = K then D σ else 0) + (if J = L then -D σ else 0)) * wbar J) := by
                apply Finset.sum_congr rfl
                intro J _
                simp [faceDefectContrib, hσ]
          _ = (∑ J : Fin C, (if J = K then D σ else 0) * wbar J)
              + (∑ J : Fin C, (if J = L then -D σ else 0) * wbar J) := by
                simp only [add_mul, Finset.sum_add_distrib]
          _ = D σ * wbar K + (-D σ) * wbar L := by
                simp
          _ = D σ * (wbar K - wbar L) := by ring
      simpa [hσ] using hmain
  | boundary K =>
      have hmain : ∑ J : Fin C, faceDefectContrib ftype D σ J * wbar J
          = D σ * wbar K := by
        calc
          ∑ J : Fin C, faceDefectContrib ftype D σ J * wbar J
            = ∑ J : Fin C, ((if J = K then D σ else 0) * wbar J) := by
                apply Finset.sum_congr rfl
                intro J _
                simp [faceDefectContrib, hσ]
          _ = D σ * wbar K := by
                simp
      simpa [hσ] using hmain


/-! ## 3. 主恒等式：残差配对（含边界项） -/

/-- **残差配对恒等式（含边界项）**：

    `∑_K residual ftype D K · w̄_K
      = Σ_{σ 内面 K|L} D_σ·(w̄_K − w̄_L) + Σ_{σ 边界面} D_σ·w̄_K`。

    求和重排：`∑_K (∑_σ contrib σ K)·w̄_K = ∑_σ (∑_K contrib σ K·w̄_K)`，
    再逐面坍缩（`sum_faceDefectContrib_mul`）。内面两侧反对称抵消、边界面单侧留存，
    即 (26)/(31) 的带边界项形式。 -/
theorem residual_pairing_identity {C M : ℕ} (ftype : Fin M → FaceType C)
    (D : Fin M → ℝ) (wbar : Fin C → ℝ) :
    ∑ K : Fin C, residual ftype D K * wbar K
      = ∑ σ : Fin M, match ftype σ with
          | .interior K L => D σ * (wbar K - wbar L)
          | .boundary K => D σ * wbar K := by
  unfold residual
  have h1 : ∀ K : Fin C, (∑ σ : Fin M, faceDefectContrib ftype D σ K) * wbar K
      = ∑ σ : Fin M, faceDefectContrib ftype D σ K * wbar K := by
    intro K
    exact Finset.sum_mul _ _ _
  rw [Finset.sum_congr rfl (fun K _ => h1 K)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  exact sum_faceDefectContrib_mul ftype D wbar σ


/-! ## 4. 单元平均差的代数分解（迹/Poincaré 抽象 binder） -/

/-- **内面平均差分解**（纯代数，`ring`）：

    `w̄_K − w̄_L = (w̄_K − ⨍_σ w_K) + (⨍_σ w_K − ⨍_σ w_L) + (⨍_σ w_L − w̄_L)`。

    中间项 `⨍_σ w_K − ⨍_σ w_L` 即面跳 `[w]_σ`；两侧项由 Poincaré 控（`gradNorm`）。 -/
theorem cell_average_difference_decomp {C M : ℕ} (wbar : Fin C → ℝ) (traceAvg : Fin C → Fin M → ℝ)
    (σ : Fin M) (K L : Fin C) :
    wbar K - wbar L = (wbar K - traceAvg K σ) + (traceAvg K σ - traceAvg L σ)
      + (traceAvg L σ - wbar L) := by
  ring

/-- **边界面平均分解**（纯代数）：`w̄_K = (w̄_K − ⨍_σ w_K) + ⨍_σ w_K`。

    首项由 Poincaré 控，末项 `⨍_σ w_K` 即边界迹、由迹界控（`jumpNorm`）。 -/
theorem cell_average_decomp {C M : ℕ} (wbar : Fin C → ℝ) (traceAvg : Fin C → Fin M → ℝ)
    (σ : Fin M) (K : Fin C) :
    wbar K = (wbar K - traceAvg K σ) + traceAvg K σ := by
  ring


/-! ## 5. 单元平均差估计（抽象，不证 Sobolev 迹/Poincaré） -/

/-- **内面单元平均差估计**（抽象）：

    `|w̄_K − w̄_L| ≤ C·(gradNorm K + gradNorm L + (1/√h)·jumpNorm σ)`。

    抽象 binder：`gradNorm K` = `‖∇w‖_{L²(K)}`、`jumpNorm σ` = `‖[w]‖_{L²(σ)}`、
    `traceAvg K σ` = `⨍_σ w_K`（面迹平均）、`h` 网格尺寸（`h > 0`）、`C ≥ 1`。
    `hpoincare`：`|w̄_K − ⨍_σ w_K| ≤ gradNorm K`（Poincaré，已并入常数）；
    `htrace`：`|⨍_σ w_K − ⨍_σ w_L| ≤ (1/√h)·jumpNorm σ`（迹界）。

    本定理**不**证明 Poincaré/迹引理，只证代数分解 + 三角不等式 + 常数吸收。 -/
theorem cell_average_difference_le {C M : ℕ} (ftype : Fin M → FaceType C)
    (wbar : Fin C → ℝ) (traceAvg : Fin C → Fin M → ℝ)
    (gradNorm : Fin C → ℝ) (jumpNorm : Fin M → ℝ) (h Cest : ℝ)
    (σ : Fin M) (K L : Fin C) (hσ : ftype σ = .interior K L)
    (hh : 0 < h) (hC : 1 ≤ Cest)
    (hgrad : ∀ K, 0 ≤ gradNorm K) (hjump : ∀ σ, 0 ≤ jumpNorm σ)
    (hpoincare : ∀ K σ, |wbar K - traceAvg K σ| ≤ gradNorm K)
    (htrace : ∀ σ K L, ftype σ = .interior K L →
      |traceAvg K σ - traceAvg L σ| ≤ (1 / Real.sqrt h) * jumpNorm σ) :
    |wbar K - wbar L| ≤ Cest * (gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ) := by
  have hdecomp : wbar K - wbar L = (wbar K - traceAvg K σ) + (traceAvg K σ - traceAvg L σ)
      + (traceAvg L σ - wbar L) :=
    cell_average_difference_decomp wbar traceAvg σ K L
  rw [hdecomp]
  have htri : |(wbar K - traceAvg K σ) + (traceAvg K σ - traceAvg L σ) + (traceAvg L σ - wbar L)|
      ≤ |wbar K - traceAvg K σ| + |traceAvg K σ - traceAvg L σ| + |traceAvg L σ - wbar L| := by
    calc
      |(wbar K - traceAvg K σ) + (traceAvg K σ - traceAvg L σ) + (traceAvg L σ - wbar L)|
        = |((wbar K - traceAvg K σ) + (traceAvg K σ - traceAvg L σ)) + (traceAvg L σ - wbar L)| := by
            ring_nf
      _ ≤ |(wbar K - traceAvg K σ) + (traceAvg K σ - traceAvg L σ)| + |traceAvg L σ - wbar L| :=
            abs_add_le _ _
      _ ≤ (|wbar K - traceAvg K σ| + |traceAvg K σ - traceAvg L σ|) + |traceAvg L σ - wbar L| := by
            linarith [abs_add_le (wbar K - traceAvg K σ) (traceAvg K σ - traceAvg L σ)]
      _ = |wbar K - traceAvg K σ| + |traceAvg K σ - traceAvg L σ| + |traceAvg L σ - wbar L| := by
            ring
  have hp1 : |wbar K - traceAvg K σ| ≤ gradNorm K := hpoincare K σ
  have hj : |traceAvg K σ - traceAvg L σ| ≤ (1 / Real.sqrt h) * jumpNorm σ := htrace σ K L hσ
  have hp2 : |traceAvg L σ - wbar L| ≤ gradNorm L := by
    have h := hpoincare L σ
    simpa [abs_sub_comm] using h
  have hS : 0 ≤ gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ := by
    have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
    have hdiv : 0 ≤ (1 / Real.sqrt h) := div_nonneg (by norm_num) (le_of_lt hsqrt)
    have hterm : 0 ≤ (1 / Real.sqrt h) * jumpNorm σ := mul_nonneg hdiv (hjump σ)
    exact add_nonneg (add_nonneg (hgrad K) (hgrad L)) hterm
  have hleC : gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ
      ≤ Cest * (gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ) := by
    calc
      gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ
        = (gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ) * 1 := by ring
      _ ≤ (gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ) * Cest :=
          mul_le_mul_of_nonneg_left hC hS
      _ = Cest * (gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ) := by ring
  have hchain : |wbar K - traceAvg K σ| + |traceAvg K σ - traceAvg L σ| + |traceAvg L σ - wbar L|
      ≤ Cest * (gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ) := by
    calc
      |wbar K - traceAvg K σ| + |traceAvg K σ - traceAvg L σ| + |traceAvg L σ - wbar L|
        ≤ gradNorm K + (1 / Real.sqrt h) * jumpNorm σ + gradNorm L :=
            add_le_add (add_le_add hp1 hj) hp2
      _ = gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ := by ring
      _ ≤ Cest * (gradNorm K + gradNorm L + (1 / Real.sqrt h) * jumpNorm σ) := hleC
  exact htri.trans hchain

/-- **边界面单元平均估计**（抽象）：

    `|w̄_K| ≤ C·(gradNorm K + (1/√h)·jumpNorm σ)`。

    抽象 binder 同 `cell_average_difference_le`；`hbdy`：
    `|⨍_σ w_K| ≤ (1/√h)·jumpNorm σ`（边界迹界，`jumpNorm` 在边界面即迹范数）。 -/
theorem cell_average_le_boundary {C M : ℕ} (ftype : Fin M → FaceType C)
    (wbar : Fin C → ℝ) (traceAvg : Fin C → Fin M → ℝ)
    (gradNorm : Fin C → ℝ) (jumpNorm : Fin M → ℝ) (h Cest : ℝ)
    (σ : Fin M) (K : Fin C) (hσ : ftype σ = .boundary K)
    (hh : 0 < h) (hC : 1 ≤ Cest)
    (hgrad : ∀ K, 0 ≤ gradNorm K) (hjump : ∀ σ, 0 ≤ jumpNorm σ)
    (hpoincare : ∀ K σ, |wbar K - traceAvg K σ| ≤ gradNorm K)
    (hbdy : ∀ σ K, ftype σ = .boundary K → |traceAvg K σ| ≤ (1 / Real.sqrt h) * jumpNorm σ) :
    |wbar K| ≤ Cest * (gradNorm K + (1 / Real.sqrt h) * jumpNorm σ) := by
  have hdecomp : wbar K = (wbar K - traceAvg K σ) + traceAvg K σ :=
    cell_average_decomp wbar traceAvg σ K
  rw [hdecomp]
  have htri : |(wbar K - traceAvg K σ) + traceAvg K σ| ≤ |wbar K - traceAvg K σ| + |traceAvg K σ| :=
    abs_add_le _ _
  have hp1 : |wbar K - traceAvg K σ| ≤ gradNorm K := hpoincare K σ
  have hb : |traceAvg K σ| ≤ (1 / Real.sqrt h) * jumpNorm σ := hbdy σ K hσ
  have hS : 0 ≤ gradNorm K + (1 / Real.sqrt h) * jumpNorm σ := by
    have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
    have hdiv : 0 ≤ (1 / Real.sqrt h) := div_nonneg (by norm_num) (le_of_lt hsqrt)
    exact add_nonneg (hgrad K) (mul_nonneg hdiv (hjump σ))
  have hleC : gradNorm K + (1 / Real.sqrt h) * jumpNorm σ
      ≤ Cest * (gradNorm K + (1 / Real.sqrt h) * jumpNorm σ) := by
    calc
      gradNorm K + (1 / Real.sqrt h) * jumpNorm σ
        = (gradNorm K + (1 / Real.sqrt h) * jumpNorm σ) * 1 := by ring
      _ ≤ (gradNorm K + (1 / Real.sqrt h) * jumpNorm σ) * Cest :=
          mul_le_mul_of_nonneg_left hC hS
      _ = Cest * (gradNorm K + (1 / Real.sqrt h) * jumpNorm σ) := by ring
  have hchain : |wbar K - traceAvg K σ| + |traceAvg K σ|
      ≤ Cest * (gradNorm K + (1 / Real.sqrt h) * jumpNorm σ) := by
    calc
      |wbar K - traceAvg K σ| + |traceAvg K σ|
        ≤ gradNorm K + (1 / Real.sqrt h) * jumpNorm σ := add_le_add hp1 hb
      _ ≤ Cest * (gradNorm K + (1 / Real.sqrt h) * jumpNorm σ) := hleC
  exact htri.trans hchain

end HOFVM.GlobalConsistency

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.GlobalConsistency.faceDefectContrib_antisym
#print axioms HOFVM.GlobalConsistency.faceDefectContrib_support
#print axioms HOFVM.GlobalConsistency.residual_pairing_identity
#print axioms HOFVM.GlobalConsistency.cell_average_difference_le
#print axioms HOFVM.GlobalConsistency.cell_average_le_boundary
