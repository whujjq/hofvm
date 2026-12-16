/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.FiniteVolume.CellGeometry
import CMath.Consistency.ErrorEstimate

/-!
# 超收敛关键命题：曲率项成对抵消 + thm-super 组装

论文观察到 H¹ 近二阶（理论只保证一阶，`CMath.Consistency.thm45`）。
本文件形式化超收敛的代数机制：**曲率项在单元内成对抵消**，
残差由离平行四边形的缺陷度量（HP(α) 网格上只剩 O(h^{1+α})），
并组装出改进常数的主定理 `thm_super`。

## 数学内容（论文式 (13) 的无根号 ℚ 版）

对四边形（`Fin 4`），对面两条边 `(σ, σ')` 满足 `e_{σ'} = -e_σ`（平行四边形上）。
曲率项取为 `B_{K,σ} = S_σ (e_σ · t)`（`curvTerm`，`t` 为局部曲率向量；
无根号约定下不出现边长 `|σ|`，切向信息全部由边向量 `e_σ = |σ| t_σ` 携带）：

* **平行四边形上**：`S_{σ'} = S_σ`、`e_{σ'} = -e_σ` ⟹ `B_{K,σ'} = -B_{K,σ}`（`curvTerm_opposite`），
  两项恰好抵消（`curvPair_cancel`），整个单元的曲率和为零（`curvSum_parallelogram`）。
  这与 `CMath.E_zero_of_parallelogram`（`E_K = 0`）互为表里。
* **一般网格上**：精确恒等式（`pairwise_cancel_eq`）
  `B_{K,σ} + B_{K,σ'} = (S_σ - S_{σ'}) (e_σ · t) + S_{σ'} ((e_σ + e_{σ'}) · t)`
  把对和完全归因于两个几何缺陷——环三角形面积缺陷 `S_σ - S_{σ'}`
  与边向量缺陷 `e_σ + e_{σ'}`（平行四边形上均为零）；
  `pairwise_cancel_bound` 是它的绝对值三角不等式版。

## 渐近装配（ℚ 上的策略与公理化边界）

HP(α) 网格上两缺陷为 O(h^{1+α}) 量级，对和除以 `|K| ~ h²` 后只剩 O(h^α)。
该渐近步无法在 ℚ 纯代数内证明（与 thm45 的 `hresid` 同性质），
故按仓库惯例**公理化为 binder 假设** `hpair`（平方形式，`hpow` 为 h^α 的 ℚ 代理），
`thm_super` = thm45 + hpair 的推论：
残差拆分 `l(w) - a_h(I_h u, w) = r_base w + r_curv w`，
基础部分界 `C_base`、曲率部分界 `C_pair · hpow`（`hpair`），
代数组合（`add_sq_le`，ℚ 上无根号的 Cauchy 技巧）得
`|e_h|²_{1,h} ≤ ((C_base + C_pair · hpow) / (c_coef Nstar ρ · α))²`。

关键约定：无根号；`Fin n` 后继用 `finRotate n`；全部 ℚ。
对面边 `opposite_edge σ = finRotate 4 (finRotate 4 σ) = σ + 2`。
-/

namespace CMath.Super

open scoped BigOperators

/-! ## 1. 对面边（四边形：σ 与 σ+2 mod 4） -/

/-- 四边形对面边：`σ` 的对边为 `σ + 2 (mod 4)`；循环后继按约定用 `finRotate 4`。 -/
def opposite_edge (σ : Fin 4) : Fin 4 := finRotate 4 (finRotate 4 σ)

/-- 对面边即 `σ + 2`（模 4 环绕）。 -/
theorem opposite_edge_eq (σ : Fin 4) : opposite_edge σ = σ + 2 := by
  simp only [opposite_edge, finRotate_apply]
  fin_cases σ <;> decide

/-- 对面关系是对合。 -/
theorem opposite_edge_involutive (σ : Fin 4) : opposite_edge (opposite_edge σ) = σ := by
  simp only [opposite_edge, finRotate_apply]
  fin_cases σ <;> rfl

/-- 对面边不等于自身。 -/
theorem opposite_edge_ne (σ : Fin 4) : opposite_edge σ ≠ σ := by
  simp only [opposite_edge, finRotate_apply]
  fin_cases σ <;> decide

/-! ## 2. 平行四边形的几何对称 -/

/-- 平行四边形 `(a, a+u, a+u+w, a+w)`（与 `E_zero_of_parallelogram` 同参数化）。 -/
abbrev para (a u w : Pt) : Fin 4 → Pt := ![a, a + u, a + u + w, a + w]

/-- 平行四边形的 shoelace 面积 `= cross₂ u w`。 -/
theorem area_parallelogram (a u w : Pt) : area (para a u w) = cross₂ u w := by
  simp [area, para, Fin.sum_univ_four, finRotate_apply, cross₂]
  ring

/-- 平行四边形的面积形心 `= a + (u+w)/2`（需非退化 `cross₂ u w ≠ 0`）。 -/
theorem barycenter_parallelogram (a u w : Pt) (hne : cross₂ u w ≠ 0) :
    barycenter (para a u w) = fun i => a i + (u i + w i) / 2 := by
  have harea : area (para a u w) = cross₂ u w := area_parallelogram a u w
  have hnum : ∀ i : Fin 2,
      (∑ σ : Fin 4, cross₂ (para a u w σ) (para a u w (finRotate 4 σ))
        * (para a u w σ i + para a u w (finRotate 4 σ) i))
        = 6 * cross₂ u w * a i + 3 * cross₂ u w * (u i + w i) := by
    intro i
    fin_cases i <;>
      simp [para, Fin.sum_univ_four, finRotate_apply, cross₂, Pi.add_apply] <;> ring
  funext i
  change (∑ σ : Fin 4, cross₂ (para a u w σ) (para a u w (finRotate 4 σ))
      * (para a u w σ i + para a u w (finRotate 4 σ) i)) / (6 * area (para a u w))
      = a i + (u i + w i) / 2
  rw [harea, hnum i]
  have h6 : (6 : ℚ) * cross₂ u w ≠ 0 := mul_ne_zero (by norm_num) hne
  field_simp [hne, h6]
  ring

/-- 平行四边形的环三角形面积恒等式：`S_σ = cross₂ u w / 4`（非退化下）。 -/
theorem ringArea_parallelogram (a u w : Pt) (hne : cross₂ u w ≠ 0) (σ : Fin 4) :
    ringArea (para a u w) σ = cross₂ u w / 4 := by
  have hb := barycenter_parallelogram a u w hne
  fin_cases σ <;>
    simp only [ringArea] <;>
    rw [hb] <;>
    simp [para, finRotate_apply, cross₂, Pi.sub_apply, Pi.add_apply] <;> ring

/-- 平行四边形对面边向量反号：`e_{σ'} = -e_σ`（不需要非退化）。 -/
theorem edgeVector_opposite (a u w : Pt) (σ : Fin 4) :
    edgeVector (para a u w) (opposite_edge σ) = - edgeVector (para a u w) σ := by
  fin_cases σ <;>
    unfold edgeVector <;>
    simp only [opposite_edge, finRotate_apply] <;>
    simp [para, Pi.add_apply, Pi.neg_apply]

/-! ## 3. 曲率项与成对抵消 -/

/-- **曲率项** `B_{K,σ} = S_σ (e_σ · t)`（论文式 (13) 的无根号 ℚ 代理；
`t` 为局部曲率向量，切向 `t_σ` 的信息由边向量 `e_σ = |σ| t_σ` 携带，
故不需要 `|σ|` 也不需要根号）。对面边在平行四边形上等值反号。 -/
def curvTerm (v : Fin 4 → Pt) (t : Pt) (σ : Fin 4) : ℚ :=
  ringArea v σ * dot (edgeVector v σ) t

/-- `curvTerm` 的展开式（`rw` 用）。 -/
theorem curvTerm_eq (v : Fin 4 → Pt) (t : Pt) (σ : Fin 4) :
    curvTerm v t σ = ringArea v σ * dot (edgeVector v σ) t := rfl

/-- 平行四边形上对面曲率项反号：`B_{K,σ'} = -B_{K,σ}`。 -/
theorem curvTerm_opposite (a u w : Pt) (hne : cross₂ u w ≠ 0) (t : Pt) (σ : Fin 4) :
    curvTerm (para a u w) t (opposite_edge σ) = - curvTerm (para a u w) t σ := by
  simp only [curvTerm_eq, ringArea_parallelogram a u w hne,
    edgeVector_opposite a u w σ, CellMatrix.dot_neg_left]
  ring

/-- **成对抵消（平行四边形）**：`B_{K,σ} + B_{K,σ'} = 0`。 -/
theorem curvPair_cancel (a u w : Pt) (hne : cross₂ u w ≠ 0) (t : Pt) (σ : Fin 4) :
    curvTerm (para a u w) t σ + curvTerm (para a u w) t (opposite_edge σ) = 0 := by
  rw [curvTerm_opposite a u w hne t σ]
  ring

/-- 点积对第一个分量的加法（`CellMatrix.dot_add` 的镜像）。 -/
theorem dot_add_left (b b' t : Pt) : dot (b + b') t = dot b t + dot b' t := by
  simp only [dot, Pi.add_apply]
  ring

/-- **精确缺陷恒等式（一般网格）**：
`B_{K,σ} + B_{K,σ'} = (S_σ - S_{σ'}) (e_σ · t) + S_{σ'} ((e_σ + e_{σ'}) · t)`。
对和完全由两个几何缺陷决定：环三角形面积缺陷与边向量缺陷（平行四边形上均为零）。 -/
theorem pairwise_cancel_eq (v : Fin 4 → Pt) (t : Pt) (σ : Fin 4) :
    curvTerm v t σ + curvTerm v t (opposite_edge σ)
      = (ringArea v σ - ringArea v (opposite_edge σ)) * dot (edgeVector v σ) t
        + ringArea v (opposite_edge σ)
            * dot (edgeVector v σ + edgeVector v (opposite_edge σ)) t := by
  simp only [curvTerm_eq, dot_add_left]
  ring

/-- **对面边曲率项之和的界**（`pairwise_cancel_eq` 的绝对值三角不等式版）：
对和受控于两缺陷的加权和；HP(α) 网格上两缺陷为 O(h^{1+α})，即得公理化假设 `hpair`。 -/
theorem pairwise_cancel_bound (v : Fin 4 → Pt) (t : Pt) (σ : Fin 4) :
    |curvTerm v t σ + curvTerm v t (opposite_edge σ)|
      ≤ |ringArea v σ - ringArea v (opposite_edge σ)| * |dot (edgeVector v σ) t|
        + |ringArea v (opposite_edge σ)|
            * |dot (edgeVector v σ + edgeVector v (opposite_edge σ)) t| := by
  calc |curvTerm v t σ + curvTerm v t (opposite_edge σ)|
      = |(ringArea v σ - ringArea v (opposite_edge σ)) * dot (edgeVector v σ) t
          + ringArea v (opposite_edge σ)
              * dot (edgeVector v σ + edgeVector v (opposite_edge σ)) t| := by
          rw [pairwise_cancel_eq]
    _ ≤ |(ringArea v σ - ringArea v (opposite_edge σ)) * dot (edgeVector v σ) t|
        + |ringArea v (opposite_edge σ)
              * dot (edgeVector v σ + edgeVector v (opposite_edge σ)) t| :=
        abs_add_le _ _
    _ = |ringArea v σ - ringArea v (opposite_edge σ)| * |dot (edgeVector v σ) t|
        + |ringArea v (opposite_edge σ)|
            * |dot (edgeVector v σ + edgeVector v (opposite_edge σ)) t| := by
          rw [abs_mul, abs_mul]

/-! ## 4. 单元曲率总和 -/

/-- 单元曲率总和 `∑_σ B_{K,σ}`。 -/
def curvSum (v : Fin 4 → Pt) (t : Pt) : ℚ := ∑ σ : Fin 4, curvTerm v t σ

/-- 总和按两个对面对分组。 -/
theorem curvSum_eq_pairs (v : Fin 4 → Pt) (t : Pt) :
    curvSum v t
      = (curvTerm v t 0 + curvTerm v t (opposite_edge 0))
        + (curvTerm v t 1 + curvTerm v t (opposite_edge 1)) := by
  change (∑ σ : Fin 4, curvTerm v t σ) = _
  rw [Fin.sum_univ_four]
  have e0 : opposite_edge (0 : Fin 4) = 2 := by decide
  have e1 : opposite_edge (1 : Fin 4) = 3 := by decide
  rw [e0, e1]
  ring

/-- 总和的界：两个对面对的界相加（三角不等式）。 -/
theorem curvSum_bound (v : Fin 4 → Pt) (t : Pt) :
    |curvSum v t|
      ≤ |curvTerm v t 0 + curvTerm v t (opposite_edge 0)|
        + |curvTerm v t 1 + curvTerm v t (opposite_edge 1)| := by
  rw [curvSum_eq_pairs]
  exact abs_add_le _ _

/-- **平行四边形上曲率总和为零**（成对抵消的单元级结论）。 -/
theorem curvSum_parallelogram (a u w : Pt) (hne : cross₂ u w ≠ 0) (t : Pt) :
    curvSum (para a u w) t = 0 := by
  rw [curvSum_eq_pairs, curvPair_cancel a u w hne t 0, curvPair_cancel a u w hne t 1]
  ring

/-! ## 5. 代数组合：无根号的 (x+y)² ≤ (A+B)² D -/

/-- ℚ 上无根号的 Cauchy 技巧：`x² ≤ A² D`、`y² ≤ B² D` ⟹ `(x+y)² ≤ (A+B)² D`
（`A, B ≥ 0`、`D ≥ 0`）。用于把残差两部分的界合成为总残差界。 -/
theorem add_sq_le {x y A B D : ℚ} (hA : 0 ≤ A) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hx : x ^ 2 ≤ A ^ 2 * D) (hy : y ^ 2 ≤ B ^ 2 * D) :
    (x + y) ^ 2 ≤ (A + B) ^ 2 * D := by
  rcases eq_or_ne A 0 with hA0 | hAn
  · subst hA0
    have hz : (0 : ℚ) ^ 2 * D = 0 := by ring
    rw [hz] at hx
    have h1 : x ^ 2 = 0 := by linarith [sq_nonneg x]
    have hx0 : x = 0 := sq_eq_zero_iff.mp h1
    subst hx0
    simp only [zero_add]
    exact hy
  · rcases eq_or_ne B 0 with hB0 | hBn
    · subst hB0
      have hz : (0 : ℚ) ^ 2 * D = 0 := by ring
      rw [hz] at hy
      have h1 : y ^ 2 = 0 := by linarith [sq_nonneg y]
      have hy0 : y = 0 := sq_eq_zero_iff.mp h1
      subst hy0
      simp only [add_zero]
      exact hx
    · have hApos : 0 < A := lt_of_le_of_ne hA hAn.symm
      have hBpos : 0 < B := lt_of_le_of_ne hB hBn.symm
      have hABpos : 0 < 2 * A * B := by positivity
      have h1 : A ^ 2 * y ^ 2 ≤ A ^ 2 * (B ^ 2 * D) :=
        mul_le_mul_of_nonneg_left hy (sq_nonneg A)
      have h2 : B ^ 2 * x ^ 2 ≤ B ^ 2 * (A ^ 2 * D) :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg B)
      have hsum : A ^ 2 * y ^ 2 + B ^ 2 * x ^ 2
          ≤ A ^ 2 * (B ^ 2 * D) + B ^ 2 * (A ^ 2 * D) := add_le_add h1 h2
      have hnorm : A ^ 2 * (B ^ 2 * D) + B ^ 2 * (A ^ 2 * D)
          = 2 * A * B * (A * B * D) := by ring
      rw [hnorm] at hsum
      have hsq : 0 ≤ (A * y - B * x) ^ 2 := sq_nonneg _
      have hexp : (A * y - B * x) ^ 2
          = A ^ 2 * y ^ 2 - 2 * A * B * (x * y) + B ^ 2 * x ^ 2 := by ring
      rw [hexp] at hsq
      have hkey : 2 * A * B * (x * y) ≤ 2 * A * B * (A * B * D) := by linarith
      have hxy0 : x * y ≤ A * B * D := (mul_le_mul_iff_of_pos_left hABpos).mp hkey
      have h2xy : 2 * (x * y) ≤ 2 * A * B * D := by nlinarith [hxy0]
      have hxy : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      have hab : (A + B) ^ 2 * D = A ^ 2 * D + 2 * A * B * D + B ^ 2 * D := by ring
      rw [hxy, hab]
      linarith [hx, hy, h2xy]

/-! ## 6. thm-super：thm45 + 成对抵消假设（hpair）的组装 -/

/-- **thm-super（超收敛主定理，ℚ 平方形式）**：

`|e_h|²_{1,h} ≤ ((C_base + C_pair · hpow) / (c_coef Nstar ρ · α))²`。

与 `CMath.Consistency.thm45` 相比，残差常数 `C_res` 被拆成两部分：
* `r_base`：非曲率部分，界 `C_base`（原 thm45 的一致性残差）；
* `r_curv`：曲率部分，界 `C_pair · hpow`（`hpair`）——
  **公理化的成对抵消假设**：`pairwise_cancel_eq`/`pairwise_cancel_bound` 把对和
  归因于两几何缺陷，HP(α) 网格上对和 `O(h^{2+α})`，
  除以 `|K| ~ h²` 后残差只剩 `O(h^α)`；`hpow` 即 `h^α` 的 ℚ 代理
  （ℚ 上无 `rpow`，渐近步无法纯代数化，仿 thm45 的 `hresid` 作 binder 假设，
  见 `#print axioms CMath.Super.thm_super`：三项标准公理之外无泄漏）。

证明链：`hsplit` 残差拆分 → `add_sq_le` 代数组合（`(C_base + C_pair·hpow)²` 型）
→ `CMath.Consistency.thm45`（误差方程 + 强制性 + 组合）。 -/
theorem thm_super {n : ℕ} (v : Fin n → Pt) (Λ : Matrix (Fin 2) (Fin 2) ℚ)
    (u_h Iu : Fin n → ℚ) (l : (Fin n → ℚ) → ℚ)
    (r_base r_curv : (Fin n → ℚ) → ℚ) (C_base C_pair hpow : ℚ)
    (hC_base : 0 ≤ C_base) (hC_pair : 0 ≤ C_pair) (hhpow : 0 ≤ hpow)
    (hscheme : ∀ w : Fin n → ℚ, Consistency.a_h v Λ u_h w = l w)
    (hsplit : ∀ w : Fin n → ℚ,
      l w - Consistency.a_h v Λ Iu w = r_base w + r_curv w)
    (hresid_base : ∀ w : Fin n → ℚ,
      (r_base w) ^ 2 ≤ C_base ^ 2 * Stability.discrete_H1_sq w)
    (hpair : ∀ w : Fin n → ℚ,
      (r_curv w) ^ 2 ≤ (C_pair * hpow) ^ 2 * Stability.discrete_H1_sq w)
    (h Nstar ρ α β : ℚ)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (hn : 3 ≤ n) (hnstar : (n : ℚ) ≤ Nstar)
    (harea : 0 < area v) (hS : ∀ σ, 0 ≤ ringArea v σ)
    (hlensq_pos : ∀ σ, 0 < Mesh.lensq v σ)
    (hlensq_h : ∀ σ, Mesh.lensq v σ ≤ h^2)
    (hnstar_h : ∀ σ, dot (nstar v σ) (nstar v σ) ≤ h^2)
    (hsr : Coercivity.shapeRegular v h ρ)
    (hK : area v ≤ Nstar * h^2 / 2)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hΛα : ∀ z : Pt, α * dot z z ≤ dot z (CellMatrix.matvec Λ z))
    (hΛβ : ∀ z : Pt, dot z (CellMatrix.matvec Λ z) ≤ β * dot z z)
    (hlam : ∀ z : Pt, (3 * ρ^3 / (4 * Nstar)) * dot z z
      ≤ dot z (CellMatrix.matvec (Mesh.M v) z)) :
    Stability.discrete_H1_sq (Consistency.error_vector u_h Iu)
      ≤ ((C_base + C_pair * hpow) / (Consistency.c_coef Nstar ρ * α)) ^ 2 := by
  -- 组合两部分残差界：(r_base w + r_curv w)² ≤ (C_base + C_pair·hpow)² |w|²_{1,h}
  have hresid : ∀ w : Fin n → ℚ,
      (l w - Consistency.a_h v Λ Iu w) ^ 2
        ≤ (C_base + C_pair * hpow) ^ 2 * Stability.discrete_H1_sq w := by
    intro w
    rw [hsplit w]
    exact add_sq_le hC_base (mul_nonneg hC_pair hhpow)
      (Consistency.discrete_H1_sq_nonneg w) (hresid_base w) (hpair w)
  -- 代入 thm45
  exact Consistency.thm45 v Λ u_h Iu l (C_base + C_pair * hpow)
    hscheme hresid
    h Nstar ρ α β
    hpos hρ hρ1 hN3 hn hnstar harea hS hlensq_pos hlensq_h hnstar_h hsr hK
    hα hβ hΛα hΛβ hlam

end CMath.Super

/-! ## 收尾自检 -/

-- 自检 1：平行四边形（斜的）上四对曲率项成对抵消，单元曲率为零。
#eval
  let a : CMath.Pt := ![0, 0]
  let u : CMath.Pt := ![2, 1]
  let w : CMath.Pt := ![1, 3]
  let t : CMath.Pt := ![1, 2]
  (CMath.Super.curvTerm (CMath.Super.para a u w) t 0
      + CMath.Super.curvTerm (CMath.Super.para a u w) t (CMath.Super.opposite_edge 0),
    CMath.Super.curvTerm (CMath.Super.para a u w) t 1
      + CMath.Super.curvTerm (CMath.Super.para a u w) t (CMath.Super.opposite_edge 1),
    CMath.Super.curvSum (CMath.Super.para a u w) t)

-- 自检 2：非平行四边形（CellGeometry 反例）上缺陷恒等式成立、对和非零。
#eval
  let v : Fin 4 → CMath.Pt := ![![0, 0], ![1, 0], ![1, 1], ![(1 / 2 : ℚ), 1]]
  let t : CMath.Pt := ![1, 2]
  let lhs := CMath.Super.curvTerm v t 0 + CMath.Super.curvTerm v t (CMath.Super.opposite_edge 0)
  let rhs := (CMath.ringArea v 0 - CMath.ringArea v (CMath.Super.opposite_edge 0))
      * CMath.dot (CMath.edgeVector v 0) t
    + CMath.ringArea v (CMath.Super.opposite_edge 0)
      * CMath.dot (CMath.edgeVector v 0 + CMath.edgeVector v (CMath.Super.opposite_edge 0)) t
  (lhs, lhs == rhs)

-- 红灯断言：主定理与关键命题无 sorry，axioms 干净。
#print axioms CMath.Super.curvPair_cancel
#print axioms CMath.Super.pairwise_cancel_bound
#print axioms CMath.Super.curvSum_parallelogram
#print axioms CMath.Super.thm_super
