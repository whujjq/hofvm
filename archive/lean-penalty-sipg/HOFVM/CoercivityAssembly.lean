/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.CoerciveConvergence

namespace HOFVM

open CMath

/-! ## 1. 矩的标量倍：CellMom ≅ ℚ⁶ 上的纯量乘与线性引理

`FaceGradCtrl` 对**所有**矩数据成立，故对倍缩数据 `s·d` 也成立；
把倍缩代入并令 `s` 走大，即得齐次控制（吸收 hgrad_ctrl 里的 +1 常数项）。 -/

/-- 矩的标量倍（u、m、H 各分量同乘 s）。 -/
def momSmul (s : ℚ) (d : CellMom) : CellMom :=
  ⟨s * d.u, (fun i => s * d.m i), ⟨s * d.H.hxx, s * d.H.hxy, s * d.H.hyy⟩⟩

/-- 重构对矩是线性的。 -/
theorem reconstruct_momSmul (s : ℚ) (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    reconstruct (momSmul s d) v x = s * reconstruct d v x := by
  unfold momSmul reconstruct
  ring

/-- 重构梯度对矩是线性的（逐分量）。 -/
theorem gradP_momSmul (s : ℚ) (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) (i : Fin 2) :
    gradP (momSmul s d) v x i = s * gradP d v x i := by
  fin_cases i <;> unfold momSmul gradP <;> simp <;> ring

/-- 矩阵-向量乘对向量是线性的。 -/
theorem matvec_smul (Λ : Matrix (Fin 2) (Fin 2) ℚ) (s : ℚ) (g : Pt) (i : Fin 2) :
    CMath.CellMatrix.matvec Λ (fun j => s * g j) i = s * CMath.CellMatrix.matvec Λ g i := by
  unfold CMath.CellMatrix.matvec
  calc ∑ j : Fin 2, Λ i j * (fun j => s * g j) j
      = ∑ j : Fin 2, s * (Λ i j * g j) :=
        Finset.sum_congr rfl fun j _ => by
          show Λ i j * (s * g j) = s * (Λ i j * g j)
          ring
    _ = s * ∑ j : Fin 2, Λ i j * g j := (Finset.mul_sum _ _ s).symm

/-- 点积对左向量是线性的。 -/
theorem dot_smul_left (s : ℚ) (a b : Pt) : dot (s • a) b = s * dot a b := by
  unfold dot
  simp [Pi.smul_apply]
  ring

/-- 平均梯度对矩是线性的。 -/
theorem avgGrad_momSmul (s : ℚ) (dK dL : CellMom) (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) :
    avgGrad (momSmul s dK) (momSmul s dL) Λ v σ w τ = s • avgGrad dK dL Λ v σ w τ := by
  have hK : CMath.CellMatrix.matvec Λ (gradP (momSmul s dK) v (cellMid v σ))
      = fun i => s * CMath.CellMatrix.matvec Λ (gradP dK v (cellMid v σ)) i := by
    have hg : gradP (momSmul s dK) v (cellMid v σ)
        = fun j => s * gradP dK v (cellMid v σ) j :=
      funext fun j => gradP_momSmul s dK v (cellMid v σ) j
    rw [hg]
    funext i
    exact matvec_smul Λ s (gradP dK v (cellMid v σ)) i
  have hL : CMath.CellMatrix.matvec Λ (gradP (momSmul s dL) w (cellMid w τ))
      = fun i => s * CMath.CellMatrix.matvec Λ (gradP dL w (cellMid w τ)) i := by
    have hg : gradP (momSmul s dL) w (cellMid w τ)
        = fun j => s * gradP dL w (cellMid w τ) j :=
      funext fun j => gradP_momSmul s dL w (cellMid w τ) j
    rw [hg]
    funext i
    exact matvec_smul Λ s (gradP dL w (cellMid w τ)) i
  simp only [avgGrad, hK, hL]
  funext i
  show (s * CMath.CellMatrix.matvec Λ (gradP dK v (cellMid v σ)) i
        + s * CMath.CellMatrix.matvec Λ (gradP dL w (cellMid w τ)) i) / 2
      = s * ((CMath.CellMatrix.matvec Λ (gradP dK v (cellMid v σ)) i
        + CMath.CellMatrix.matvec Λ (gradP dL w (cellMid w τ)) i) / 2)
  ring

/-- 跳对矩是线性的。 -/
theorem jump_momSmul (s : ℚ) (dK dL : CellMom) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) :
    jump (momSmul s dK) (momSmul s dL) v σ w τ = s * jump dK dL v σ w τ := by
  unfold jump
  rw [reconstruct_momSmul, reconstruct_momSmul]
  ring

/-- 面梯度量 `{{Λ∇p}}·n_σ` 对矩是线性的。 -/
theorem dot_avgGrad_momSmul (s : ℚ) (dK dL : CellMom) (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n k : ℕ}
    (v : Fin n → Pt) (σ : Fin n) (w : Fin k → Pt) (τ : Fin k) :
    dot (avgGrad (momSmul s dK) (momSmul s dL) Λ v σ w τ) (nstar v σ)
      = s * dot (avgGrad dK dL Λ v σ w τ) (nstar v σ) := by
  rw [avgGrad_momSmul, dot_smul_left]

/-! ## 2. 齐次面梯度控制：FaceGradCtrl ⇒ X² ≤ C_grad·η·[p]²

`hgrad_ctrl` 形状是 `X² ≤ C_grad·(η·[p]² + 1)`；常数 1 在 [p] → 0 时无法被 η 吸收。
但 hgrad_ctrl 对**所有**矩数据成立，取倍缩数据 `s·d` 得
`s²·X² ≤ C_grad·(η·s²·[p]² + 1)`，即 `s²·δ ≤ C_grad`（δ = X² − C_grad·η·[p]²）；
ℚ 阿基米德取 `s = C_grad/δ + 1` 即得 δ ≤ 0。 -/

theorem faceGradCtrl_homog (hctrl : FaceGradCtrl) (ηf C_grad : ℚ) (dK dL : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n m : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin m → Pt) (τ : Fin m) (hη : 0 < ηf) (hC : 0 ≤ C_grad) :
    (dot (avgGrad dK dL Λ v σ w τ) (nstar v σ)) ^ 2
      ≤ C_grad * ηf * jump dK dL v σ w τ ^ 2 := by
  set X := dot (avgGrad dK dL Λ v σ w τ) (nstar v σ) with hX
  set J := jump dK dL v σ w τ with hJ
  by_contra hnot
  have hδ : 0 < X ^ 2 - C_grad * ηf * J ^ 2 := by
    have hgt : C_grad * ηf * J ^ 2 < X ^ 2 := lt_of_not_ge hnot
    linarith
  -- ℚ 上的阿基米德见证：s := C_grad/δ + 1
  set s := C_grad / (X ^ 2 - C_grad * ηf * J ^ 2) + 1 with hs
  have hs1 : 1 ≤ s := by
    rw [hs]
    have hnn : 0 ≤ C_grad / (X ^ 2 - C_grad * ηf * J ^ 2) :=
      div_nonneg hC (le_of_lt hδ)
    linarith
  have hsd : s * (X ^ 2 - C_grad * ηf * J ^ 2)
      = C_grad + (X ^ 2 - C_grad * ηf * J ^ 2) := by
    rw [hs]
    field_simp [ne_of_gt hδ]
  -- hctrl 在倍缩数据上实例化
  have hctrl_s := hctrl ηf C_grad (momSmul s dK) (momSmul s dL) Λ n m v σ w τ hη hC
  rw [dot_avgGrad_momSmul, jump_momSmul, ← hX, ← hJ] at hctrl_s
  have h1 : (s * X) ^ 2 = s ^ 2 * X ^ 2 := by ring
  have h2 : C_grad * (ηf * (s * J) ^ 2 + 1)
      = C_grad * ηf * s ^ 2 * J ^ 2 + C_grad := by ring
  rw [h1, h2] at hctrl_s
  have hcalc : s ^ 2 * (X ^ 2 - C_grad * ηf * J ^ 2) ≤ C_grad := by
    have hsm : s ^ 2 * (X ^ 2 - C_grad * ηf * J ^ 2)
        = s ^ 2 * X ^ 2 - C_grad * ηf * s ^ 2 * J ^ 2 := by ring
    rw [hsm]
    linarith
  have hfinal : C_grad < s ^ 2 * (X ^ 2 - C_grad * ηf * J ^ 2) := by
    have hsq : s ^ 2 * (X ^ 2 - C_grad * ηf * J ^ 2)
        = s * (s * (X ^ 2 - C_grad * ηf * J ^ 2)) := by ring
    rw [hsq, hsd]
    have hpos : 0 < C_grad + (X ^ 2 - C_grad * ηf * J ^ 2) := by nlinarith [hC]
    have hle : C_grad + (X ^ 2 - C_grad * ηf * J ^ 2)
        ≤ s * (C_grad + (X ^ 2 - C_grad * ηf * J ^ 2)) := by nlinarith [hs1]
    linarith
  linarith

/-! ## 3. 齐次面级下界（真定理，无额外前提） -/

/-- 齐次面级下界：`(η/2 − 2·C_grad)·[p]² ≤ a_σ(d,d)`。

    由罚项完美平方下界 `sipgA_self_lower` + 齐次梯度控制合成：
    `(2/η)·X² ≤ (2/η)·C_grad·η·[p]² = 2·C_grad·[p]²`。 -/
theorem face_lower_homog (hctrl : FaceGradCtrl) (ηf C_grad : ℚ) (dK dL : CellMom)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) {n m : ℕ} (v : Fin n → Pt) (σ : Fin n)
    (w : Fin m → Pt) (τ : Fin m) (hη : 0 < ηf) (hC : 0 ≤ C_grad) :
    (ηf / 2 - 2 * C_grad) * jump dK dL v σ w τ ^ 2
      ≤ sipgA ηf dK dL dK dL Λ v σ w τ := by
  set X := dot (avgGrad dK dL Λ v σ w τ) (nstar v σ) with hX
  set J := jump dK dL v σ w τ with hJ
  have h1 := sipgA_self_lower ηf dK dL Λ v σ w τ hη
  rw [← hX, ← hJ] at h1
  -- h1 : (ηf / 2) * J ^ 2 - (2 / ηf) * X ^ 2 ≤ sipgA …
  have h2 : X ^ 2 ≤ C_grad * ηf * J ^ 2 :=
    faceGradCtrl_homog hctrl ηf C_grad dK dL Λ v σ w τ hη hC
  have h3 : (2 / ηf) * X ^ 2 ≤ 2 * C_grad * J ^ 2 := by
    have hnn : 0 ≤ 2 / ηf := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2 hnn
    have heq : (2 / ηf) * (C_grad * ηf * J ^ 2) = 2 * C_grad * J ^ 2 := by
      field_simp [ne_of_gt hη]
    rw [heq] at hmul
    exact hmul
  nlinarith [h1, h3]

/-! ## 4. 面网格数据与全局双线性型（对齐 RouteAAssembly 的按面聚合）

具体面/单元索引结构用抽象 `Fin E` 面集合 + `Fin C` 单元矩向量；
每面携带两侧单元与几何（`FaceCtx`，同 `DirectedFace` 的面级数据）。 -/

/-- 面上下文：两侧单元 + 两侧单元几何（`DirectedFace C n k` 的面级数据）。 -/
structure FaceCtx (C n k : ℕ) where
  left : Fin C
  right : Fin C
  v : Fin n → Pt
  σ : Fin n
  w : Fin k → Pt
  τ : Fin k

/-- 单面面型（一般双线性对 x, y）：`sipgA` 在该面两侧矩上的实例。 -/
def faceTerm {C E n k : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ)
    (faces : Fin E → FaceCtx C n k) (x y : Fin C → CellMom) (f : Fin E) : ℚ :=
  sipgA (ηs f) (x (faces f).left) (x (faces f).right)
    (y (faces f).left) (y (faces f).right)
    Λ (faces f).v (faces f).σ (faces f).w (faces f).τ

/-- **全局双线性型** `a_h(x,y) = Σ_faces sipgA_face(x,y)`（逐面求和，
    与 `physicalCellInternal` 的按面聚合同型）。 -/
def aH {C E n k : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ)
    (faces : Fin E → FaceCtx C n k) (x y : Fin C → CellMom) : ℝ :=
  ((∑ f : Fin E, faceTerm Λ ηs faces x y f : ℚ) : ℝ)

/-- 单面跳 `[p]_σ`。 -/
def faceJump {C E n k : ℕ} (faces : Fin E → FaceCtx C n k)
    (x : Fin C → CellMom) (f : Fin E) : ℚ :=
  jump (x (faces f).left) (x (faces f).right)
    (faces f).v (faces f).σ (faces f).w (faces f).τ

/-- **离散能量范数**（跳加权和）：`‖x‖ = dgNorm 0 [p] η = √(Σ_σ η_σ·[p]_σ²)`。

    即 `dgNorm` 的纯跳部分（梯度部分取 0）；权重 η_σ 是 SIPG 罚权重，
    与 `dgNorm_uniform_field` 的 h 无关尺度约定一致。 -/
noncomputable def energyNorm {C E n k : ℕ} (faces : Fin E → FaceCtx C n k)
    (ηs : Fin E → ℚ) (x : Fin C → CellMom) : ℝ :=
  dgNorm (0 : Fin C → ℝ)
    (fun f : Fin E => ((faceJump faces x f : ℚ) : ℝ))
    (fun f : Fin E => ((ηs f : ℚ) : ℝ))

/-- 能量范数平方 = 跳加权和（与 `Coercive` 左端的对应）。 -/
theorem energyNorm_sq {C E n k : ℕ} (faces : Fin E → FaceCtx C n k)
    (ηs : Fin E → ℚ) (hηs : ∀ f, 0 < ηs f) (x : Fin C → CellMom) :
    energyNorm faces ηs x ^ 2 = ((∑ f : Fin E, ηs f * faceJump faces x f ^ 2 : ℚ) : ℝ) := by
  have hsum : (0 : ℝ) ≤ ∑ f : Fin E,
      ((ηs f : ℚ) : ℝ) * (((faceJump faces x f : ℚ) : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun f _ =>
      mul_nonneg (by exact_mod_cast le_of_lt (hηs f)) (sq_nonneg _)
  have hs : energyNorm faces ηs x
      = Real.sqrt ((∑ f : Fin E, ((ηs f : ℚ) : ℝ)
          * (((faceJump faces x f : ℚ) : ℝ)) ^ 2)) := by
    unfold energyNorm dgNorm
    simp
  rw [hs, Real.sq_sqrt hsum]
  push_cast
  rfl

/-! ## 5. 逐面求和

5a. **忠实版**：直接逐面用 `face_lower_bound_of_gradCtrl` 求和，
    显式暴露常数偏移 `Σ_σ (2/η_σ)·C_grad`（全跳为 0 时该项无法由 η 吸收）。
5b. **主不等式**：用齐次面级下界逐面求和，常数项经齐次化已消失。 -/

/-- 5a. 忠实逐面求和：`Σ_σ ((η_σ/2 − 2C_grad)·[p]_σ² − (2/η_σ)·C_grad) ≤ Σ_σ a_σ`。 -/
theorem sum_face_lower_bound_of_gradCtrl {C E n k : ℕ}
    (hctrl : FaceGradCtrl) (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ)
    (C_grad : ℚ) (faces : Fin E → FaceCtx C n k)
    (hC : 0 ≤ C_grad) (hηs : ∀ f, 0 < ηs f) (x : Fin C → CellMom) :
    (∑ f : Fin E, ((ηs f / 2 - 2 * C_grad) * faceJump faces x f ^ 2
        - (2 / ηs f) * C_grad))
      ≤ ((∑ f : Fin E, faceTerm Λ ηs faces x x f : ℚ)) := by
  exact Finset.sum_le_sum
    (fun (f : Fin E) (_ : f ∈ (Finset.univ : Finset (Fin E))) =>
      face_lower_bound_of_gradCtrl hctrl (ηs f) C_grad
        (x (faces f).left) (x (faces f).right) Λ
        (faces f).v (faces f).σ (faces f).w (faces f).τ (hηs f) hC)

/-- 5a'. 偏移显式化：`Σ c_σ·[p]_σ² − Σ (2/η_σ)·C_grad ≤ a_h`。

    这就是「η 大」单独无法吸收的负常数项；主定理用齐次化消除它。 -/
theorem sum_with_offset {C E n k : ℕ}
    (hctrl : FaceGradCtrl) (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ)
    (C_grad : ℚ) (faces : Fin E → FaceCtx C n k)
    (hC : 0 ≤ C_grad) (hηs : ∀ f, 0 < ηs f) (x : Fin C → CellMom) :
    (∑ f : Fin E, (ηs f / 2 - 2 * C_grad) * faceJump faces x f ^ 2)
      - (∑ f : Fin E, (2 / ηs f) * C_grad)
      ≤ ((∑ f : Fin E, faceTerm Λ ηs faces x x f : ℚ)) := by
  have h := sum_face_lower_bound_of_gradCtrl hctrl Λ ηs C_grad faces hC hηs x
  rw [Finset.sum_sub_distrib] at h
  exact h

/-! ## 6. 全局强制常数 `c = min_σ c_σ` 与 η 足够大的显式化 -/

/-- 面级强制裕度 `c_σ = (η_σ/2 − 2·C_grad)/η_σ`（正 ⇔ η_σ > 4·C_grad）。 -/
def faceMargin (C_grad : ℚ) (ηf : ℚ) : ℚ :=
  (ηf / 2 - 2 * C_grad) / ηf

/-- 全局常数 `c = min_σ c_σ`（在 ℚ 上取，最后强制到 ℝ）。 -/
def coerConst {E : ℕ} (C_grad : ℚ) (ηs : Fin E → ℚ) (hE : 0 < E) : ℚ :=
  (Finset.univ.image (fun f : Fin E => faceMargin C_grad (ηs f))).min'
    (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hE⟩⟩))

theorem coerConst_le {E : ℕ} (C_grad : ℚ) (ηs : Fin E → ℚ) (hE : 0 < E) (f : Fin E) :
    coerConst C_grad ηs hE ≤ faceMargin C_grad (ηs f) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))

/-- **η 足够大的显式化**：`∀σ, 4·C_grad < η_σ` ⇒ `0 < c`。

    均匀 η 特例即「η > 4·C_grad」⇔ `η/2 − 2C_grad > 0`。 -/
theorem coerConst_pos {E : ℕ} (C_grad : ℚ) (ηs : Fin E → ℚ) (hE : 0 < E)
    (hC : 0 ≤ C_grad) (hbig : ∀ f : Fin E, 4 * C_grad < ηs f) :
    0 < coerConst C_grad ηs hE := by
  have hmem : coerConst C_grad ηs hE
      ∈ Finset.univ.image (fun f : Fin E => faceMargin C_grad (ηs f)) :=
    Finset.min'_mem _
      (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hE⟩⟩))
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hmem
  rw [← hf]
  have hη : 0 < ηs f := lt_of_le_of_lt (by nlinarith [hC]) (hbig f)
  have hnum : 0 < ηs f / 2 - 2 * C_grad := by
    have h : 0 < ηs f - 4 * C_grad := by linarith [hbig f]
    have h2 : ηs f / 2 - 2 * C_grad = (ηs f - 4 * C_grad) / 2 := by field_simp; ring
    rw [h2]
    exact div_pos h (by norm_num)
  exact div_pos hnum hη

/-! ## 7. 主不等式（ℚ 层）与组装桥 hbridge -/

/-- 主不等式（ℚ 层）：`c·Σ_σ η_σ·[p]_σ² ≤ Σ_σ a_σ`。

    逐面：`c·η_σ·[p]² ≤ c_σ·η_σ·[p]² = (η_σ/2 − 2C_grad)·[p]² ≤ a_σ`，再求和。 -/
theorem sum_lower_master {C E n k : ℕ} (hctrl : FaceGradCtrl)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ) (C_grad : ℚ)
    (faces : Fin E → FaceCtx C n k) (hE : 0 < E)
    (hC : 0 ≤ C_grad) (hηs : ∀ f, 0 < ηs f) (x : Fin C → CellMom) :
    coerConst C_grad ηs hE * (∑ f : Fin E, ηs f * faceJump faces x f ^ 2)
      ≤ ((∑ f : Fin E, faceTerm Λ ηs faces x x f : ℚ)) := by
  calc coerConst C_grad ηs hE * (∑ f : Fin E, ηs f * faceJump faces x f ^ 2)
      = ∑ f : Fin E, coerConst C_grad ηs hE * (ηs f * faceJump faces x f ^ 2) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ f : Fin E, faceMargin C_grad (ηs f) * (ηs f * faceJump faces x f ^ 2) :=
        Finset.sum_le_sum (fun (f : Fin E) (_ : f ∈ (Finset.univ : Finset (Fin E))) =>
          mul_le_mul_of_nonneg_right (coerConst_le C_grad ηs hE f)
            (mul_nonneg (le_of_lt (hηs f)) (sq_nonneg _)))
    _ = ∑ f : Fin E, (ηs f / 2 - 2 * C_grad) * faceJump faces x f ^ 2 :=
        Finset.sum_congr rfl (fun (f : Fin E) (_ : f ∈ (Finset.univ : Finset (Fin E))) => by
          show faceMargin C_grad (ηs f) * (ηs f * faceJump faces x f ^ 2)
              = (ηs f / 2 - 2 * C_grad) * faceJump faces x f ^ 2
          unfold faceMargin
          field_simp [ne_of_gt (hηs f)])
    _ ≤ ∑ f : Fin E, faceTerm Λ ηs faces x x f :=
        Finset.sum_le_sum (fun (f : Fin E) (_ : f ∈ (Finset.univ : Finset (Fin E))) =>
          face_lower_homog hctrl (ηs f) C_grad
            (x (faces f).left) (x (faces f).right) Λ
            (faces f).v (faces f).σ (faces f).w (faces f).τ (hηs f) hC)

/-- **组装桥（主定理）**：`FaceGradCtrl` ⇒ 全局强制性 `Coercive a_h norm c`。

    `a_h = Σ_faces sipgA_face`（`aH`），`norm = √(Σ_σ η_σ·[p]_σ²)`（`energyNorm`，
    跳加权和 = `dgNorm` 纯跳部分），`c = min_σ (η_σ/2 − 2C_grad)/η_σ`（`coerConst`）。

    负常数 `(2/η_σ)·C_grad` 的吸收：**不靠「η 大」**（全跳为 0 时 η 大也救不了），
    而是把 `hgrad_ctrl` 对倍缩数据实例化 + ℚ 阿基米德（`faceGradCtrl_homog`）
    得齐次控制 `X² ≤ C_grad·η_σ·[p]²`，常数项在齐次化中消失。 -/
theorem hbridge {C E n k : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ)
    (C_grad : ℚ) (faces : Fin E → FaceCtx C n k) (hE : 0 < E)
    (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin E, 0 < ηs f)
    (hctrl : FaceGradCtrl) :
    Coercive (aH Λ ηs faces) (energyNorm faces ηs) (coerConst C_grad ηs hE) := by
  intro x
  show ((coerConst C_grad ηs hE : ℚ) : ℝ) * energyNorm faces ηs x ^ 2
      ≤ aH Λ ηs faces x x
  rw [energyNorm_sq faces ηs hηs x]
  have hq := sum_lower_master hctrl Λ ηs C_grad faces hE hC hηs x
  rw [← Rat.cast_mul]
  exact Rat.cast_le.mpr hq

/-- hbridge 与 `sipg_conditional_convergence` 的 `hbridge : FaceGradCtrl → Coercive a_h norm c`
    binder **同型**（statement 级接口检查：可直接代入该 binder）。 -/
example {C E n k : ℕ} (Λ : Matrix (Fin 2) (Fin 2) ℚ) (ηs : Fin E → ℚ)
    (C_grad : ℚ) (faces : Fin E → FaceCtx C n k) (hE : 0 < E)
    (hC : 0 ≤ C_grad) (hηs : ∀ f : Fin E, 0 < ηs f) :
    FaceGradCtrl → Coercive (aH Λ ηs faces) (energyNorm faces ηs)
      (coerConst C_grad ηs hE) :=
  fun hctrl => hbridge Λ ηs C_grad faces hE hC hηs hctrl

/-- **η 足够大 ⇒ 正强制常数**：`∀σ, 4·C_grad < η_σ` ⇒ `0 < c`（喂给
    `sipg_conditional_convergence` 的 `hc` binder）。 -/
theorem hbridge_eta_large {C E n k : ℕ} (_Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (ηs : Fin E → ℚ) (C_grad : ℚ) (_faces : Fin E → FaceCtx C n k) (hE : 0 < E)
    (hC : 0 ≤ C_grad) (_hηs : ∀ f : Fin E, 0 < ηs f)
    (hbig : ∀ f : Fin E, 4 * C_grad < ηs f) :
    0 < (coerConst C_grad ηs hE : ℝ) := by
  have h := coerConst_pos C_grad ηs hE hC hbig
  exact_mod_cast h

end HOFVM

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.faceGradCtrl_homog
#print axioms HOFVM.face_lower_homog
#print axioms HOFVM.sum_face_lower_bound_of_gradCtrl
#print axioms HOFVM.sum_with_offset
#print axioms HOFVM.energyNorm_sq
#print axioms HOFVM.sum_lower_master
#print axioms HOFVM.hbridge
#print axioms HOFVM.coerConst_pos
#print axioms HOFVM.hbridge_eta_large
