/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.Basic

/-!
# 平均保持的二次重构（L1.1）

`u_K` 是守恒的**单元平均**，不是形心点值。为避免把二者混同，本文件用
重心扇三角剖分和三边中点求积定义精确的二次单元平均 `cellAverage`，并定义

`p_K = u_K - tr(H Σ_K)/2 + m·ξ + ξᵀHξ/2`

其中 `Σ_K` 是真实二阶中心矩。面积重心 `meanCenter` 直接定义为扇三角形心的
面积加权平均，因而一阶中心矩为零是定理而非假设。

主结果：
* `cellAverage_reconstructAvg`：重构的单元平均恰为 `d.u`；
* `reconstructAvg_exact_quadratic`：真实单元平均与真实导数矩下二次场逐点精确；
* `gradAvg_exact_quadratic`：常数修正不影响梯度精确性。
-/

namespace HOFVM

open CMath

/-- 三角形三边中点求积（对二次多项式精确）。 -/
def triAvg (a b c : Pt) (p : Pt → ℚ) : ℚ :=
  (p (mid a b) + p (mid b c) + p (mid c a)) / 3

/-- 三角形形心。 -/
def triCentroid (a b c : Pt) : Pt := fun i => (a i + b i + c i) / 3

/-- 多边形单元平均：对重心扇三角形逐个使用二次精确的三边中点求积。
    有向面积用于允许统一的代数陈述；非退化要求在使用处以 `area v ≠ 0` 给出。 -/
def cellAverage {n : ℕ} (v : Fin n → Pt) (p : Pt → ℚ) : ℚ :=
  (∑ σ : Fin n, ringArea v σ *
    triAvg (barycenter v) (v σ) (v (finRotate n σ)) p) / area v

/-- 面积重心：扇三角形心的面积加权平均。 -/
def meanCenter {n : ℕ} (v : Fin n → Pt) : Pt :=
  fun i => (∑ σ : Fin n, ringArea v σ * ringCentroid v σ i) / area v

/-- 以面积重心为原点的局部坐标。 -/
def xiAvg {n : ℕ} (v : Fin n → Pt) (x : Pt) : Pt := x - meanCenter v

/-- 真实二阶中心矩 `Σ_K = |K|⁻¹ ∫_K ξ_i ξ_j`。 -/
def sigmaAvg {n : ℕ} (v : Fin n → Pt) (i j : Fin 2) : ℚ :=
  cellAverage v (fun x => xiAvg v x i * xiAvg v x j)

/-- 平均保持的二次重构。 -/
def reconstructAvg (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) : ℚ :=
  d.u - (d.H.hxx * sigmaAvg v 0 0 + 2 * d.H.hxy * sigmaAvg v 0 1
      + d.H.hyy * sigmaAvg v 1 1) / 2
    + d.m 0 * xiAvg v x 0 + d.m 1 * xiAvg v x 1
    + (d.H.hxx * xiAvg v x 0 * xiAvg v x 0
      + 2 * d.H.hxy * xiAvg v x 0 * xiAvg v x 1
      + d.H.hyy * xiAvg v x 1 * xiAvg v x 1) / 2

/-- 重构梯度；常数平均保持修正不进入梯度。 -/
def gradAvg (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) : Pt :=
  ![d.m 0 + d.H.hxx * xiAvg v x 0 + d.H.hxy * xiAvg v x 1,
    d.m 1 + d.H.hxy * xiAvg v x 0 + d.H.hyy * xiAvg v x 1]

/-- 真实二次数据的平均保持版本：`u = cellAverage q`、`m = ∇q(x_K)`、`H = ∇²q`。 -/
def quadDataAvg (c : ℚ) (g : Pt) (H : HessMom) {n : ℕ} (v : Fin n → Pt) : CellMom :=
  ⟨cellAverage v (quad c g H), quadGrad g H (meanCenter v), H⟩

/-! ## 一阶中心矩为零 -/

theorem triAvg_sub_const (a b c z : Pt) (i : Fin 2) :
    triAvg a b c (fun x => x i - z i) = triCentroid a b c i - z i := by
  simp [triAvg, triCentroid, mid]
  ring

theorem sum_ringArea_ringCentroid {n : ℕ} (v : Fin n → Pt) (i : Fin 2)
    (hA : area v ≠ 0) :
    (∑ σ : Fin n, ringArea v σ * ringCentroid v σ i) = area v * meanCenter v i := by
  simp only [meanCenter]
  field_simp

theorem sum_ringArea_centered_centroid {n : ℕ} (v : Fin n → Pt) (i : Fin 2)
    (hA : area v ≠ 0) :
    (∑ σ : Fin n, ringArea v σ * (ringCentroid v σ i - meanCenter v i)) = 0 := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, sum_ringArea_ringCentroid v i hA]
  have h : (∑ σ : Fin n, ringArea v σ * meanCenter v i) = meanCenter v i * area v := by
    rw [← Finset.sum_mul, sum_ringArea_eq_area]
    ring
  rw [h]
  ring

/-- 面积重心的一阶中心矩逐坐标为零。 -/
theorem cellAverage_centered_coord {n : ℕ} (v : Fin n → Pt) (i : Fin 2)
    (hA : area v ≠ 0) : cellAverage v (fun x => x i - meanCenter v i) = 0 := by
  unfold cellAverage
  have hterm : ∀ σ : Fin n,
      triAvg (barycenter v) (v σ) (v (finRotate n σ))
          (fun x => x i - meanCenter v i)
        = ringCentroid v σ i - meanCenter v i := by
    intro σ
    rw [triAvg_sub_const]
    rfl
  simp_rw [hterm]
  rw [sum_ringArea_centered_centroid v i hA]
  simp

/-! ## 二次精确求积的代数内核 -/

/-- 三边中点求积对二次场的 Taylor 展开精确（关于任意参考点 `z`）。 -/
theorem triAvg_quad_about (a b c z : Pt) (c0 : ℚ) (g : Pt) (H : HessMom) :
    triAvg a b c (quad c0 g H) =
      quad c0 g H z
      + quadGrad g H z 0 * (triCentroid a b c 0 - z 0)
      + quadGrad g H z 1 * (triCentroid a b c 1 - z 1)
      + (H.hxx * triAvg a b c (fun x => (x 0 - z 0) * (x 0 - z 0))
        + 2 * H.hxy * triAvg a b c (fun x => (x 0 - z 0) * (x 1 - z 1))
        + H.hyy * triAvg a b c (fun x => (x 1 - z 1) * (x 1 - z 1))) / 2 := by
  simp only [triAvg, triCentroid, quad, quadGrad, mid,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- 常数的面积加权和。 -/
theorem sum_ringArea_const {n : ℕ} (v : Fin n → Pt) (q : ℚ) :
    (∑ σ : Fin n, ringArea v σ * q) = area v * q := by
  rw [← Finset.sum_mul, sum_ringArea_eq_area]

/-- 常数乘以零一阶中心矩后仍为零。 -/
theorem sum_ringArea_mul_centered {n : ℕ} (v : Fin n → Pt) (q : ℚ) (i : Fin 2)
    (hA : area v ≠ 0) :
    (∑ σ : Fin n, ringArea v σ * (q * (ringCentroid v σ i - meanCenter v i))) = 0 := by
  calc
    _ = q * (∑ σ : Fin n, ringArea v σ * (ringCentroid v σ i - meanCenter v i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = 0 := by rw [sum_ringArea_centered_centroid v i hA, mul_zero]

/-- 二阶中心矩的未归一化形式。 -/
theorem sum_ringArea_second {n : ℕ} (v : Fin n → Pt) (i j : Fin 2)
    (hA : area v ≠ 0) :
    (∑ σ : Fin n, ringArea v σ *
      triAvg (barycenter v) (v σ) (v (finRotate n σ))
        (fun x => xiAvg v x i * xiAvg v x j)) = area v * sigmaAvg v i j := by
  unfold sigmaAvg cellAverage
  field_simp

/-- 二次场的真实单元平均 = 面积重心点值 + 二阶中心矩修正。 -/
theorem cellAverage_quad {n : ℕ} (v : Fin n → Pt) (c : ℚ) (g : Pt) (H : HessMom)
    (hA : area v ≠ 0) :
    cellAverage v (quad c g H) =
      quad c g H (meanCenter v)
      + (H.hxx * sigmaAvg v 0 0 + 2 * H.hxy * sigmaAvg v 0 1
        + H.hyy * sigmaAvg v 1 1) / 2 := by
  let z := meanCenter v
  have hterm : ∀ σ : Fin n,
      ringArea v σ * triAvg (barycenter v) (v σ) (v (finRotate n σ)) (quad c g H) =
        ringArea v σ * quad c g H z
        + (ringArea v σ * quadGrad g H z 0) * (ringCentroid v σ 0 - z 0)
        + (ringArea v σ * quadGrad g H z 1) * (ringCentroid v σ 1 - z 1)
        + (ringArea v σ * H.hxx *
            triAvg (barycenter v) (v σ) (v (finRotate n σ))
              (fun x => (x 0 - z 0) * (x 0 - z 0))) / 2
        + ringArea v σ * H.hxy *
            triAvg (barycenter v) (v σ) (v (finRotate n σ))
              (fun x => (x 0 - z 0) * (x 1 - z 1))
        + (ringArea v σ * H.hyy *
            triAvg (barycenter v) (v σ) (v (finRotate n σ))
              (fun x => (x 1 - z 1) * (x 1 - z 1))) / 2 := by
    intro σ
    rw [triAvg_quad_about _ _ _ z]
    simp only [triCentroid, ringCentroid]
    ring
  have hc : (∑ σ : Fin n, ringArea v σ * quad c g H z) = area v * quad c g H z :=
    sum_ringArea_const v _
  have hg0 : (∑ σ : Fin n,
      (ringArea v σ * quadGrad g H z 0) * (ringCentroid v σ 0 - z 0)) = 0 := by
    simpa only [← mul_assoc] using sum_ringArea_mul_centered v (quadGrad g H z 0) 0 hA
  have hg1 : (∑ σ : Fin n,
      (ringArea v σ * quadGrad g H z 1) * (ringCentroid v σ 1 - z 1)) = 0 := by
    simpa only [← mul_assoc] using sum_ringArea_mul_centered v (quadGrad g H z 1) 1 hA
  have h00 := sum_ringArea_second v 0 0 hA
  have h01 := sum_ringArea_second v 0 1 hA
  have h11 := sum_ringArea_second v 1 1 hA
  dsimp [z] at *
  simp only [xiAvg, Pi.sub_apply] at h00 h01 h11
  have h00' : (∑ σ : Fin n, (ringArea v σ * H.hxx *
      triAvg (barycenter v) (v σ) (v (finRotate n σ))
        (fun x => (x 0 - z 0) * (x 0 - z 0))) / 2)
      = H.hxx / 2 * (area v * sigmaAvg v 0 0) := by
    calc
      _ = H.hxx / 2 * (∑ σ : Fin n, ringArea v σ *
          triAvg (barycenter v) (v σ) (v (finRotate n σ))
            (fun x => (x 0 - z 0) * (x 0 - z 0))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        ring
      _ = _ := by rw [h00]
  have h01' : (∑ σ : Fin n, ringArea v σ * H.hxy *
      triAvg (barycenter v) (v σ) (v (finRotate n σ))
        (fun x => (x 0 - z 0) * (x 1 - z 1)))
      = H.hxy * (area v * sigmaAvg v 0 1) := by
    calc
      _ = H.hxy * (∑ σ : Fin n, ringArea v σ *
          triAvg (barycenter v) (v σ) (v (finRotate n σ))
            (fun x => (x 0 - z 0) * (x 1 - z 1))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        ring
      _ = _ := by rw [h01]
  have h11' : (∑ σ : Fin n, (ringArea v σ * H.hyy *
      triAvg (barycenter v) (v σ) (v (finRotate n σ))
        (fun x => (x 1 - z 1) * (x 1 - z 1))) / 2)
      = H.hyy / 2 * (area v * sigmaAvg v 1 1) := by
    calc
      _ = H.hyy / 2 * (∑ σ : Fin n, ringArea v σ *
          triAvg (barycenter v) (v σ) (v (finRotate n σ))
            (fun x => (x 1 - z 1) * (x 1 - z 1))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        ring
      _ = _ := by rw [h11]
  unfold cellAverage
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib]
  rw [hc, hg0, hg1, h00', h01', h11']
  field_simp [hA]
  ring

/-- 把局部 Taylor 形式改写成全局 `quad` 时的常数系数。 -/
def avgConst (d : CellMom) {n : ℕ} (v : Fin n → Pt) : ℚ :=
  d.u - (d.H.hxx * sigmaAvg v 0 0 + 2 * d.H.hxy * sigmaAvg v 0 1
      + d.H.hyy * sigmaAvg v 1 1) / 2
    - d.m 0 * meanCenter v 0 - d.m 1 * meanCenter v 1
    + (d.H.hxx * meanCenter v 0 * meanCenter v 0
      + 2 * d.H.hxy * meanCenter v 0 * meanCenter v 1
      + d.H.hyy * meanCenter v 1 * meanCenter v 1) / 2

/-- 把局部 Taylor 形式改写成全局 `quad` 时的梯度系数。 -/
def avgGradCoeff (d : CellMom) {n : ℕ} (v : Fin n → Pt) : Pt :=
  ![d.m 0 - d.H.hxx * meanCenter v 0 - d.H.hxy * meanCenter v 1,
    d.m 1 - d.H.hxy * meanCenter v 0 - d.H.hyy * meanCenter v 1]

/-- 局部 Taylor 形式与全局 `quad` 的逐点恒等式。 -/
theorem reconstructAvg_as_quad (d : CellMom) {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    reconstructAvg d v x = quad (avgConst d v) (avgGradCoeff d v) d.H x := by
  simp only [reconstructAvg, avgConst, avgGradCoeff, quad, xiAvg, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **L1.1（1）平均保持**：重构的单元平均恰为守恒量 `d.u`。 -/
theorem cellAverage_reconstructAvg (d : CellMom) {n : ℕ} (v : Fin n → Pt)
    (hA : area v ≠ 0) : cellAverage v (reconstructAvg d v) = d.u := by
  have hfun : reconstructAvg d v = quad (avgConst d v) (avgGradCoeff d v) d.H := by
    funext x
    exact reconstructAvg_as_quad d v x
  rw [hfun, cellAverage_quad v _ _ _ hA]
  simp only [avgConst, avgGradCoeff, quad, quadGrad,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **L1.1（2）二次场逐点精确**：输入为真实单元平均、真实重心梯度和真实 Hessian。 -/
theorem reconstructAvg_exact_quadratic (c : ℚ) (g : Pt) (H : HessMom)
    {n : ℕ} (v : Fin n → Pt) (x : Pt) (hA : area v ≠ 0) :
    reconstructAvg (quadDataAvg c g H v) v x = quad c g H x := by
  have hgrad : avgGradCoeff (quadDataAvg c g H v) v = g := by
    apply Pt.ext_iff.2
    constructor <;>
      simp only [avgGradCoeff, quadDataAvg, quadGrad,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hconst : avgConst (quadDataAvg c g H v) v = c := by
    simp only [avgConst, quadDataAvg]
    rw [cellAverage_quad v c g H hA]
    simp only [quad, quadGrad, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [reconstructAvg_as_quad, hconst, hgrad]
  rfl

/-- **L1.1（3）梯度精确**：平均保持的常数修正不影响真实二次场的梯度。 -/
theorem gradAvg_exact_quadratic (c : ℚ) (g : Pt) (H : HessMom)
    {n : ℕ} (v : Fin n → Pt) (x : Pt) :
    gradAvg (quadDataAvg c g H v) v x = quadGrad g H x := by
  funext i
  fin_cases i <;>
    simp only [gradAvg, quadDataAvg, quadGrad, xiAvg, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- 单位正方形自检：非调和场 `q=x²+2xy+3y²`，平均应为 `11/6`。 -/
def sq4 : Fin 4 → Pt := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

#eval meanCenter sq4
#eval sigmaAvg sq4 0 0
#eval cellAverage sq4 (quad 0 ![0, 0] ⟨2, 2, 6⟩)
#eval cellAverage sq4 (reconstructAvg (quadDataAvg 0 ![0, 0] ⟨2, 2, 6⟩ sq4) sq4)

end HOFVM

-- 红灯断言：主定理只能依赖标准三项公理，不得有 sorryAx
#print axioms HOFVM.cellAverage_quad
#print axioms HOFVM.cellAverage_reconstructAvg
#print axioms HOFVM.reconstructAvg_exact_quadratic
#print axioms HOFVM.gradAvg_exact_quadratic
