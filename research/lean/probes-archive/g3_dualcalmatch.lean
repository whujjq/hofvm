import HOFVM.HrowBridge

/-!
# F1 DualCalMatch 闭合：有向面缺陷 = 单值 SIPG 误差通量的反对称化

任务：证明「矩阵口径的有向面缺陷 `D`」与「能量口径的单值 SIPG 误差面通量 `F̂`」
之间的面级反对称化恒等式（`HOFVM.HrowBridgeProbe.DualCalMatch`）：

    D(l_f, r_f) = F̂_f    且    D(r_f, l_f) = −F̂_f

本探针证明的**精确 statement**（含朝向/符号约定）：

* `F̂_f := errFaceFlux Λ ηs faces e f` 是**单值** SIPG 误差面通量
  （`sipgFlux`，用左胞几何 `(faces f).v (faces f).σ` 的外法向 `nstar` 作为面法向，
  即 `F̂_f` 是「左 → 右」朝向的通量）。
* 有向面缺陷 `D : Fin C → Fin C → ℝ` 取**反对称化**：
  `D K L = Σ_f [ (left f = K ∧ right f = L) · F̂_f − (right f = K ∧ left f = L) · F̂_f ]`。
* 在面表**良构**（`FaceWellFormed`：有序对 (left,right) 决定唯一面、且无反向重复面，
  故无自环）的朝向约定下，恒等式逐点成立：

    `dualCalDefect Λ ηs faces e (l_f) (r_f) = F̂_f`
    `dualCalDefect Λ ηs faces e (r_f) (l_f) = −F̂_f`

主定理 `dualCalMatch_of_wellFormed` 即把这些逐点恒等式组装成
`DualCalMatch Λ ηs faces e (dualCalDefect Λ ηs faces e)`。

**诚实边界**：这闭合了 F1 的「存在/定义层」——给定单值通量 `F̂`，存在（显式构造）
满足 `DualCalMatch` 的有向缺陷 `D`。它**没有**证明「由 `assembledMatrix` /
`assemblyCoefficient` 装配出的真实矩阵行缺陷」等于这里的 `dualCalDefect`
（即行/面识别 `assembledMatrix` ↔ `sipgFlux`），那仍是独立、未闭合的装配义务
（见 `HOFVM/HrowBridge.lean` 中 `DualCalMatch` 定义前的注释）。

只写 /tmp，不改 HOFVM/ 正式文件。
编译：cd /Users/jage/AI/hofvm && lake env lean /tmp/g3_dualcalmatch.lean
-/

namespace HOFVM.DualCalMatchProbe

open CMath Matrix HOFVM.HrowBridgeProbe

/-! ## 1. 面表良构性（朝向约定） -/

/-- **面表良构**（朝向约定）：
    (A) 有序对 `(left f, right f)` 唯一决定面 `f`（有序注入）；
    (B) 无反向重复：不存在 `g` 使 `(left g, right g) = (right f, left f)`，
        特例 `f = g` 时即排除自环 `left f ≠ right f`。 -/
def FaceWellFormed {C F n p : ℕ} (faces : Fin F → FaceCtx C n p) : Prop :=
  (∀ f g : Fin F, (faces f).left = (faces g).left → (faces f).right = (faces g).right → f = g)
    ∧ (∀ f g : Fin F, (faces f).left = (faces g).right → (faces f).right = (faces g).left → False)

/-! ## 2. 单值 SIPG 误差面通量 F̂（ℝ cast）与有向缺陷 D -/

/-- 单值 SIPG 误差面通量 `F̂_f` 的 ℝ cast。 -/
def Fhat {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) (f : Fin F) : ℝ :=
  ((errFaceFlux Λ ηs faces e f : ℚ) : ℝ)

/-- **有向面缺陷**：单值通量 `F̂` 的反对称化。

    `D K L = Σ_f [ (left f = K ∧ right f = L) · F̂_f − (right f = K ∧ left f = L) · F̂_f ]`。

    即给 `(l_f → r_f)` 方向赋 `+F̂_f`、给 `(r_f → l_f)` 方向赋 `−F̂_f`，其余序对赋 0。
    这是「矩阵口径有向缺陷」与「能量口径单值通量」之间的标准桥。 -/
def dualCalDefect {C F n p : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ)
    (faces : Fin F → FaceCtx C n p) (e : Fin C → CellMom) : Fin C → Fin C → ℝ :=
  fun K L =>
    ∑ f : Fin F,
      ((if (faces f).left = K ∧ (faces f).right = L then Fhat Λ ηs faces e f else 0)
        - (if (faces f).right = K ∧ (faces f).left = L then Fhat Λ ηs faces e f else 0))

/-! ## 3. 面级反对称化恒等式（逐点） -/

/-- **正向面恒等**：`D(l_f, r_f) = F̂_f`。

    第一项和（有序对指标）由注入性塌缩到唯一面 `f`；第二项和（反向指标）由良构性
    （无反向重复）为 0。 -/
theorem dualCalDefect_left_right {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e : Fin C → CellMom) (hWF : FaceWellFormed faces) (f : Fin F) :
    dualCalDefect Λ ηs faces e (faces f).left (faces f).right = Fhat Λ ηs faces e f := by
  unfold dualCalDefect
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ g : Fin F,
      (if (faces g).left = (faces f).left ∧ (faces g).right = (faces f).right
        then Fhat Λ ηs faces e g else 0)) = Fhat Λ ηs faces e f := by
    calc
      (∑ g : Fin F,
          (if (faces g).left = (faces f).left ∧ (faces g).right = (faces f).right
            then Fhat Λ ηs faces e g else 0))
          = (∑ g : Fin F, (if g = f then Fhat Λ ηs faces e g else 0)) := by
            apply Finset.sum_congr rfl
            intro g _
            by_cases hgf : g = f
            · subst hgf
              simp
            · have hnc : ¬ ((faces g).left = (faces f).left
                  ∧ (faces g).right = (faces f).right) := by
                intro hc
                exact hgf (hWF.1 g f hc.1 hc.2)
              simp [hgf, hnc]
      _ = Fhat Λ ηs faces e f := Fintype.sum_ite_eq' f (fun g : Fin F => Fhat Λ ηs faces e g)
  have h2 : (∑ g : Fin F,
      (if (faces g).right = (faces f).left ∧ (faces g).left = (faces f).right
        then Fhat Λ ηs faces e g else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    by_cases hc : (faces g).right = (faces f).left ∧ (faces g).left = (faces f).right
    · exfalso
      exact hWF.2 g f hc.2 hc.1
    · simp [hc]
  rw [h1, h2]
  simp

/-- **反向面恒等**：`D(r_f, l_f) = −F̂_f`。

    第一项和（反向指标）由良构性为 0；第二项和（有序对指标，重排后）由注入性
    塌缩到 `f`，故整体为 `0 − F̂_f = −F̂_f`。 -/
theorem dualCalDefect_right_left {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e : Fin C → CellMom) (hWF : FaceWellFormed faces) (f : Fin F) :
    dualCalDefect Λ ηs faces e (faces f).right (faces f).left = -Fhat Λ ηs faces e f := by
  unfold dualCalDefect
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ g : Fin F,
      (if (faces g).left = (faces f).right ∧ (faces g).right = (faces f).left
        then Fhat Λ ηs faces e g else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    by_cases hc : (faces g).left = (faces f).right ∧ (faces g).right = (faces f).left
    · exfalso
      exact hWF.2 g f hc.1 hc.2
    · simp [hc]
  have h2 : (∑ g : Fin F,
      (if (faces g).right = (faces f).right ∧ (faces g).left = (faces f).left
        then Fhat Λ ηs faces e g else 0)) = Fhat Λ ηs faces e f := by
    calc
      (∑ g : Fin F,
          (if (faces g).right = (faces f).right ∧ (faces g).left = (faces f).left
            then Fhat Λ ηs faces e g else 0))
          = (∑ g : Fin F, (if g = f then Fhat Λ ηs faces e g else 0)) := by
            apply Finset.sum_congr rfl
            intro g _
            by_cases hgf : g = f
            · subst hgf
              simp
            · have hnc : ¬ ((faces g).right = (faces f).right
                  ∧ (faces g).left = (faces f).left) := by
                intro hc
                exact hgf (hWF.1 g f hc.2 hc.1)
              simp [hgf, hnc]
      _ = Fhat Λ ηs faces e f := Fintype.sum_ite_eq' f (fun g : Fin F => Fhat Λ ηs faces e g)
  rw [h1, h2]
  simp

/-! ## 4. 主定理：DualCalMatch 的构造性闭合 -/

/-- **F1 DualCalMatch 主定理**（良构朝向约定下）：显式构造的有向面缺陷
    `dualCalDefect`（单值 SIPG 误差通量 `F̂` 的反对称化）满足 `DualCalMatch`：

    `D(l_f, r_f) = F̂_f` 且 `D(r_f, l_f) = −F̂_f`。 -/
theorem dualCalMatch_of_wellFormed {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e : Fin C → CellMom) (hWF : FaceWellFormed faces) :
    DualCalMatch Λ ηs faces e (dualCalDefect Λ ηs faces e) := by
  intro f
  constructor
  · exact dualCalDefect_left_right Λ ηs faces e hWF f
  · exact dualCalDefect_right_left Λ ηs faces e hWF f

/-- **存在性**：良构面表下，存在满足 `DualCalMatch` 的有向面缺陷（即 `dualCalDefect`）。 -/
theorem dualCalMatch_exists {C F n p : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin F → ℚ) (faces : Fin F → FaceCtx C n p)
    (e : Fin C → CellMom) (hWF : FaceWellFormed faces) :
    ∃ D : Fin C → Fin C → ℝ, DualCalMatch Λ ηs faces e D :=
  ⟨dualCalDefect Λ ηs faces e, dualCalMatch_of_wellFormed Λ ηs faces e hWF⟩

end HOFVM.DualCalMatchProbe

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.DualCalMatchProbe.dualCalDefect_left_right
#print axioms HOFVM.DualCalMatchProbe.dualCalDefect_right_left
#print axioms HOFVM.DualCalMatchProbe.dualCalMatch_of_wellFormed
