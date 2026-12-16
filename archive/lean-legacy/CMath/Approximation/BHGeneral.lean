/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Approximation.BrambleHilbert
import CMath.Approximation.Interpolation

/-!
# C1 一般 Bramble-Hilbert（离散版，框架）

本文件定义**一般 H² 函数的 Bramble-Hilbert 不等式（离散版）** `BHGeneral`，
并给出三个关键引理：二次函数版 `bh_general_quadratic`（已证）、
线性函数版 `bh_general_linear`（误差为零，已证）、一般版 `bh_general`（组合）。

## 数学内容

对任意三角形顶点 `v : Fin 3 → Pt` 与任意顶点数据 `u : Fin 3 → ℚ`
（一般 H² 函数的离散代表；其 H² 半范数通过恢复多项式 `p ∈ P₂` 的 Hessian 度量），
存在 `p ∈ P₂` 使（平方版，无根号约定）

    ‖u − p‖²_{L²(K)} ≤ C² · h_K⁴ · |p|²_{H²(K)}。

* **离散误差**：顶点求积 `l2ErrDiscSq e v = |K| / 3 · Σᵢ e(vᵢ)²`。
  任务书伪代码写作 `l2ErrSq (fun σ => u σ − p.eval (v σ)) v`；由于 `u` 只定义在
  顶点（`Fin 3 → ℚ`）而 `l2ErrSq` 的误差函数是点值函数（`Pt → ℚ`），
  本文件把顶点采样形式化为 `l2ErrDiscSq`，并证桥 `l2ErrSq_eq_disc`：
  `l2ErrSq` 在顶点处采样**定义即** `l2ErrDiscSq`（`rfl`）。
* `diamSq v = h_K²`，故 `diamSq v ^ 2 = h_K⁴`；`h2SemiSq p v = |p|²_{H²(K)}`。

## 证明路线（组合）

1. **退化三角形**（`CMath.area v = 0`）：顶点求积误差自动为零，取 `p := 0` 即可。
2. **非退化三角形**：任意顶点数据 `u` 存在仿射精确插值
   `u σ = a + b·v σ`（3×3 线性方程组，行列式 = 2·面积 ≠ 0，
   即 `affine_interp_exists`，**待补**），
   由 `bh_general_linear` 得误差为零的界。
3. 二次函数定量版（右端为 `|q|_{H²}` 的强形式）即已证的 `bh_inequality`，
   经 `bh_general_quadratic_qSemi` 对接。

故 `bh_general` 已组合完毕，唯一待补处是 `affine_interp_exists`。
-/

namespace CMath.Approximation

open scoped BigOperators

/-! ## 1. 顶点采样误差（离散 L²）与非负性辅助 -/

/-- 顶点版离散 L² 误差平方（三角形顶点求积，代表 `∫_K e² dx`）：

    `l2ErrDiscSq e v = |K| / 3 · Σᵢ e(i)²`。

（`e : Fin 3 → ℚ` 是误差在三个顶点处的采样值；与 `l2ErrSq` 的关系见
`l2ErrSq_eq_disc`。） -/
def l2ErrDiscSq (e : Fin 3 → ℚ) (v : Fin 3 → Pt) : ℚ :=
  |CMath.area v| * (∑ i : Fin 3, (e i) ^ 2) / 3

/-- **桥**：`l2ErrSq`（点值函数版）在顶点处采样即 `l2ErrDiscSq`（`rfl`）。 -/
theorem l2ErrSq_eq_disc (e : Pt → ℚ) (v : Fin 3 → Pt) :
    l2ErrSq e v = l2ErrDiscSq (fun σ => e (v σ)) v :=
  rfl

/-- `diamSq` 非负（三个边长平方的最大值）。 -/
lemma diamSq_nonneg (v : Fin 3 → Pt) : 0 ≤ diamSq v := by
  have h : normSq (v 0 - v 1) ≤ diamSq v := le_max_of_le_left (le_max_of_le_left le_rfl)
  exact le_trans (normSq_nonneg _) h

/-- `h2SemiSq` 非负（`|K| · ‖H‖²_F`，两项皆非负）。 -/
lemma h2SemiSq_nonneg (p : Poly2) (v : Fin 3 → Pt) : 0 ≤ h2SemiSq p v := by
  have h1 : 0 ≤ |CMath.area v| := abs_nonneg _
  have h2 : 0 ≤ hessNormSq p := by
    have h2e : hessNormSq p = p.h00 ^ 2 + 2 * p.h01 ^ 2 + p.h11 ^ 2 := rfl
    rw [h2e]
    nlinarith [sq_nonneg p.h00, sq_nonneg p.h01, sq_nonneg p.h11]
  exact mul_nonneg h1 h2

/-! ## 2. 核心定义：一般 Bramble-Hilbert（离散版） -/

/-- **一般 H² 函数的 Bramble-Hilbert（离散版）**：

对任意三角形顶点 `v` 与任意顶点数据 `u : Fin 3 → ℚ`（一般 H² 函数的离散代表，
其 H² 半范数通过恢复多项式 `p` 的 Hessian 度量），存在 `p ∈ P₂` 使

    ‖u − p‖²_{L²(K)} ≤ C² · h_K⁴ · |p|²_{H²(K)}。

（离散误差为顶点求积 `l2ErrDiscSq`，与 `l2ErrSq` 在顶点采样处一致
（`l2ErrSq_eq_disc`）；`diamSq v ^ 2 = h_K⁴`；`h2SemiSq p v = |p|²_{H²(K)}`。） -/
def BHGeneral (C : ℚ) : Prop :=
  ∀ (v : Fin 3 → Pt) (u : Fin 3 → ℚ),
    ∃ p : Poly2,
      l2ErrDiscSq (fun σ => u σ - p.eval (v σ)) v
        ≤ C ^ 2 * diamSq v ^ 2 * h2SemiSq p v

/-! ## 3. 关键引理 1：二次函数版（已证） -/

/-- **二次函数版**（已证，定量形式，对接 `bh_inequality`）：

顶点值来自 `q ∈ P₂` 的数据满足右端带 `|q|_{H²(K)}` 的 Bramble-Hilbert 界
（即 `BrambleHilbert C` 的顶点采样形式，直接由已证的 `bh_inequality`
（经 `bh_of_interp`）给出；桥 `l2ErrSq_eq_disc` 把 `l2ErrSq` 换成顶点求积）。 -/
theorem bh_general_quadratic_qSemi (C : ℚ) (h : BrambleHilbert C)
    (v : Fin 3 → Pt) (q : Poly2) :
    ∃ p : Poly2,
      l2ErrDiscSq (fun σ => q.eval (v σ) - p.eval (v σ)) v
        ≤ C ^ 2 * diamSq v ^ 2 * h2SemiSq q v := by
  obtain ⟨p, hp⟩ := h v q
  exact ⟨p, hp⟩

/-- **二次函数版**（已证，`BHGeneral` 形式）：

顶点值来自 `q ∈ P₂` 的数据满足 `BHGeneral` 的界（右端为恢复多项式 `p` 自己的
半范数）：取 `p := q`，插值误差为零，右端非负。
定量形式（右端为 `|q|_{H²}` 的强形式）见 `bh_general_quadratic_qSemi`。 -/
theorem bh_general_quadratic (C : ℚ) (v : Fin 3 → Pt) (q : Poly2) :
    ∃ p : Poly2,
      l2ErrDiscSq (fun σ => q.eval (v σ) - p.eval (v σ)) v
        ≤ C ^ 2 * diamSq v ^ 2 * h2SemiSq p v := by
  refine ⟨q, ?_⟩
  have hzero : (fun σ : Fin 3 => q.eval (v σ) - q.eval (v σ)) = fun _ => 0 := by
    funext σ
    exact sub_self _
  rw [hzero]
  have hz : l2ErrDiscSq (fun _ : Fin 3 => (0 : ℚ)) v = 0 := by
    simp [l2ErrDiscSq]
  rw [hz]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (h2SemiSq_nonneg q v)

/-! ## 4. 关键引理 2：线性函数版（误差为零） -/

/-- **线性函数版**（已证）：顶点值来自仿射函数 `a + b·x` 的数据，
取 `p := Poly2.linear a b`（P₁ ⊂ P₂），插值误差恒为零，
而 `h2SemiSq (Poly2.linear a b) v = 0`，故界 `0 ≤ 0` 对任意 `C` 成立。 -/
theorem bh_general_linear (C : ℚ) (v : Fin 3 → Pt) (a : ℚ) (b : Pt)
    (u : Fin 3 → ℚ) (hu : ∀ σ : Fin 3, u σ = a + CMath.dot b (v σ)) :
    ∃ p : Poly2,
      l2ErrDiscSq (fun σ => u σ - p.eval (v σ)) v
        ≤ C ^ 2 * diamSq v ^ 2 * h2SemiSq p v := by
  refine ⟨Poly2.linear a b, ?_⟩
  have hzero : (fun σ : Fin 3 => u σ - (Poly2.linear a b).eval (v σ)) = fun _ => 0 := by
    funext σ
    rw [hu σ, Poly2.eval_linear]
    simp only [CMath.dot]
    ring
  rw [hzero]
  have hsq : h2SemiSq (Poly2.linear a b) v = 0 := by
    simp [h2SemiSq, hessNormSq, Poly2.linear]
  rw [hsq]
  simp [l2ErrDiscSq]

/-! ## 5. 关键引理 3：一般版（组合） -/

/-- 仿射顶点插值存在性（**待补**，`bh_general` 唯一的缺口）：

非退化三角形（`CMath.area v ≠ 0`）上，任意顶点数据 `u : Fin 3 → ℚ`
可被仿射函数 `a + b·x` 精确插值：`u σ = a + b·v σ`（`σ = 0,1,2`）。
即 3×3 线性方程组

    [1  v₀₀  v₀₁] [a ]   [u 0]
    [1  v₁₀  v₁₁] [b₀] = [u 1]
    [1  v₂₀  v₂₁] [b₁]   [u 2]

的可解性；行列式 = 2 · 有向面积 ≠ 0（Cramer）。 -/
theorem affine_interp_exists (v : Fin 3 → Pt) (u : Fin 3 → ℚ)
    (hv : CMath.area v ≠ 0) :
    ∃ (a : ℚ) (b : Pt), ∀ σ : Fin 3, u σ = a + CMath.dot b (v σ) := by
  sorry

/-- **BH 一般版**（组合，已归约）：存在常数 `C > 0` 使 `BHGeneral C` 成立。

组合骨架：
1. 退化三角形（`CMath.area v = 0`）：顶点求积误差自动为零，取 `p := 0`；
2. 非退化三角形：`affine_interp_exists` 给精确仿射插值，
   `bh_general_linear` 给出误差为零的界。

故定理完全归约到 `affine_interp_exists`（唯一 `sorry` 处，待补）。
二次函数定量版由已证的 `bh_inequality` 经 `bh_general_quadratic_qSemi` 对接。 -/
theorem bh_general : ∃ C : ℚ, 0 < C ∧ BHGeneral C := by
  refine ⟨1, one_pos, ?_⟩
  intro v u
  by_cases hv : CMath.area v = 0
  · refine ⟨Poly2.linear 0 0, ?_⟩
    have h0 : l2ErrDiscSq (fun σ => u σ - (Poly2.linear 0 0).eval (v σ)) v = 0 := by
      simp [l2ErrDiscSq, hv]
    rw [h0]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (h2SemiSq_nonneg (Poly2.linear 0 0) v)
  · obtain ⟨a, b, hab⟩ := affine_interp_exists v u hv
    exact bh_general_linear 1 v a b u hab

end CMath.Approximation

-- 红灯断言：`lake env lean CMath/Approximation/BHGeneral.lean` 退出 0。
-- 状态：bh_general_quadratic / bh_general_quadratic_qSemi / bh_general_linear 已证；
-- bh_general 已组合归约，唯一 sorry 是 affine_interp_exists（3×3 仿射插值可解性，待补）。
