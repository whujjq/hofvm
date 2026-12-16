/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
边界感知面模型（BoundaryFace）：内面/边界面 + 守恒望远镜
=========================================================

本文件引入一个**真实单侧边界面**的面模型，补齐 `DualNormConsistency.lean` 里
`FaceCtx` 每面双侧、无边界标记的缺口。

面 `σ` 是两种之一（`FaceType`）：
  * `interior K L` —— 内面，分隔两个相邻单元 K、L；两侧法向相反，因此两侧通量
    反对称 `F_{K,σ} + F_{L,σ} = 0`（即 `F_{L,σ} = -F_{K,σ}`）；
  * `boundary K` —— 边界面，落在 `∂Ω` 上、只与单元 K 相邻，单侧通量 `F_{K,σ}`。

全部几何输入（法向朝向、面-单元邻接、相邻单元相异）都是显式假设/参数：
  * 邻接关系 `ftype : Fin M → FaceType C`（每个面属于哪一类、相邻哪些单元）；
  * 相异性 `hdistinct`：内面两侧单元相异 `K ≠ L`；
  * 支撑性 `FaceSupport`：面只对相邻单元沉积通量，`J` 非邻接 ⇒ `F_{σ,J} = 0`；
  * 内面反对称 `InteriorAntisym`：`F_{L,σ} = -F_{K,σ}`（两侧法向相反的直接代数后果）。

主结果 **`conservation_telescoping`**（守恒望远镜）：把所有单元平衡逐单元求和，
每个内面的两侧贡献相互抵消，恰好剩下边界面通量之和：
`∑_K cellBalance F K = ∑_σ boundaryFlux ftype F σ`（即 `Σ_{σ⊂∂Ω} F_{K,σ}`）。

自包含：只 `import Mathlib`，不依赖 HOFVM 其它文件（尤其不 import 本任务的
姊妹文件 GlobalConsistency / DualNormConsistency）。

编译：cd /Users/jage/AI/hofvm && lake env lean HOFVM/BoundaryFace.lean
-/
import Mathlib

set_option linter.unusedVariables false

namespace HOFVM.BoundaryFace


/-! ## 0. 面类型与邻接 -/

/-- 面类型：内面 `interior K L`（分隔单元 K、L）或边界面 `boundary K`（落在 `∂Ω` 上、
    只与单元 K 相邻）。 -/
inductive FaceType (C : ℕ) where
  | interior : Fin C → Fin C → FaceType C
  | boundary : Fin C → FaceType C
  deriving DecidableEq

namespace FaceType

/-- 面-单元邻接：面与哪些单元相邻。内面与 K、L 都相邻，边界面只与 K 相邻。 -/
def incident {C : ℕ} : FaceType C → Fin C → Prop
  | .interior K L, J => J = K ∨ J = L
  | .boundary K, J => J = K

end FaceType


/-! ## 1. 通量与显式几何假设 -/

/-- 内面通量反对称：两侧法向相反 ⇒ `F_{L,σ} = -F_{K,σ}`。
    （`F : Fin M → Fin C → ℝ`，`F σ K` = 面 σ 在单元 K 一侧的通量 `F_{K,σ}`。） -/
def InteriorAntisym {C M : ℕ} (ftype : Fin M → FaceType C) (F : Fin M → Fin C → ℝ) : Prop :=
  ∀ σ K L, ftype σ = .interior K L → F σ L = - F σ K

/-- 面-单元邻接支撑：面只对相邻单元沉积通量，非邻接单元的贡献为 0。 -/
def FaceSupport {C M : ℕ} (ftype : Fin M → FaceType C) (F : Fin M → Fin C → ℝ) : Prop :=
  ∀ σ J, ¬ (ftype σ).incident J → F σ J = 0

/-- 单元平衡（残差）：单元 K 在全部面上的通量之和。 -/
def cellBalance {C M : ℕ} (F : Fin M → Fin C → ℝ) (K : Fin C) : ℝ :=
  ∑ σ : Fin M, F σ K

/-- 单侧边界通量：边界面 `boundary K` 取 `F σ K`（该面唯一的单侧通量）；内面取 0。
    因此对全部面求和 `∑_σ boundaryFlux` 恰好只留下边界面贡献。 -/
def boundaryFlux {C M : ℕ} (ftype : Fin M → FaceType C) (F : Fin M → Fin C → ℝ)
    (σ : Fin M) : ℝ :=
  match ftype σ with
  | .interior _ _ => 0
  | .boundary K => F σ K


/-! ## 2. 逐面坍缩：∑_J F_{σ,J} = 边界单侧通量 -/

/-- **逐面坍缩引理**：把面 σ 对全部单元的通量求和。
    * 内面 `interior K L`：`F_{σ,K} + F_{σ,L} = F_{σ,K} - F_{σ,K} = 0`（反对称），
      非邻接单元通量为 0（支撑），故总和为 0；
    * 边界面 `boundary K`：只有 `F_{σ,K}` 非零（单侧），总和为 `F_{σ,K}`。

    即 `∑_J F_{σ,J} = boundaryFlux ftype F σ`。 -/
theorem sum_flux_eq_boundaryFlux {C M : ℕ} (ftype : Fin M → FaceType C)
    (F : Fin M → Fin C → ℝ)
    (hdistinct : ∀ σ K L, ftype σ = .interior K L → K ≠ L)
    (hsupp : FaceSupport ftype F) (hanti : InteriorAntisym ftype F)
    (σ : Fin M) :
    ∑ J : Fin C, F σ J = boundaryFlux ftype F σ := by
  cases hσ : ftype σ with
  | interior K L =>
      have hKL : K ≠ L := hdistinct σ K L hσ
      have hLK : L ≠ K := hKL.symm
      have hanti' : F σ L = - F σ K := hanti σ K L hσ
      have hpt : ∀ J : Fin C,
          F σ J = (if J = K then F σ K else 0) + (if J = L then F σ L else 0) := by
        intro J
        by_cases hJK : J = K
        · subst hJK
          simp [hKL]
        · by_cases hJL : J = L
          · subst hJL
            simp [hLK]
          · have hnot : ¬ (ftype σ).incident J := by
              rw [hσ]
              simp [FaceType.incident, hJK, hJL]
            have hz := hsupp σ J hnot
            rw [hz]
            simp [hJK, hJL]
      have hzero : ∑ J : Fin C, F σ J = 0 := by
        calc
          ∑ J : Fin C, F σ J
            = ∑ J : Fin C, ((if J = K then F σ K else 0) + (if J = L then F σ L else 0)) := by
                apply Finset.sum_congr rfl
                intro J _
                exact hpt J
          _ = (∑ J : Fin C, if J = K then F σ K else 0)
              + (∑ J : Fin C, if J = L then F σ L else 0) := Finset.sum_add_distrib
          _ = F σ K + F σ L := by simp
          _ = F σ K + - F σ K := by rw [hanti']
          _ = 0 := by ring
      have hb : boundaryFlux ftype F σ = 0 := by
        simp [boundaryFlux, hσ]
      rw [hb]
      exact hzero
  | boundary K =>
      have hpt : ∀ J : Fin C, F σ J = if J = K then F σ K else 0 := by
        intro J
        by_cases hJK : J = K
        · subst hJK
          simp
        · have hnot : ¬ (ftype σ).incident J := by
            rw [hσ]
            simp [FaceType.incident, hJK]
          have hz := hsupp σ J hnot
          rw [hz]
          simp [hJK]
      have hsum : ∑ J : Fin C, F σ J = F σ K := by
        calc
          ∑ J : Fin C, F σ J = ∑ J : Fin C, (if J = K then F σ K else 0) := by
              apply Finset.sum_congr rfl
              intro J _
              exact hpt J
          _ = F σ K := by simp
      have hb : boundaryFlux ftype F σ = F σ K := by
        simp [boundaryFlux, hσ]
      rw [hb]
      exact hsum


/-! ## 3. 守恒望远镜 -/

/-- **守恒望远镜**：`∑_K cellBalance F K = ∑_σ boundaryFlux ftype F σ`。

    把所有单元平衡求和，每个内面在两侧单元上各出现一次、反对称抵消（`sum_flux_eq_boundaryFlux`），
    最终恰好剩下边界面单侧通量之和 `Σ_{σ⊂∂Ω} F_{K,σ}`。 -/
theorem conservation_telescoping {C M : ℕ} (ftype : Fin M → FaceType C)
    (F : Fin M → Fin C → ℝ)
    (hdistinct : ∀ σ K L, ftype σ = .interior K L → K ≠ L)
    (hsupp : FaceSupport ftype F) (hanti : InteriorAntisym ftype F) :
    ∑ K : Fin C, cellBalance F K = ∑ σ : Fin M, boundaryFlux ftype F σ := by
  unfold cellBalance
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  exact sum_flux_eq_boundaryFlux ftype F hdistinct hsupp hanti σ

end HOFVM.BoundaryFace

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.BoundaryFace.sum_flux_eq_boundaryFlux
#print axioms HOFVM.BoundaryFace.conservation_telescoping
