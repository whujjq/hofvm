/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Superconvergence.SuperOrder
import CMath.Approximation.Interpolation
import CMath.Approximation.DiscretePoincare

/-!
# r_BH 具体化：二次解的残差 BH 部分（hBH 去公理化，目标 B 第 3 步）

`thm_super_proven` 的残差侧留有 binder `hBH`：

    (r_BH w)² ≤ (C_BH · h²)² · |w|²_{1,h}

其中 `r_BH : (Fin n → ℚ) → ℚ` 是抽象残差函数。本文件把二次解情形下的
`r_BH` **具体化**为「插值误差 × 测试函数」配对，并用机器证明填充 `hBH`。

## 采样与插值（任务书第 3 步）

* `uVerts p v σ = p.eval (v σ)`：二次解 `u = p` 在顶点处的采样；
* `IhVerts p v σ = p.eval (centroid3 v) + ∇p(centroid3 v)·(v σ − centroid3 v)`：
  一阶 Taylor 插值 `I_h u` 的顶点值（三角形，插值点取顶点平均 `centroid3 v`，对接 L2.2）；
* 采样恒等式 `uVerts p v σ − IhVerts p v σ = interpError p.eval p.grad (centroid3 v) (v σ)`。

## r_BH 具体化与**必要的**常数平移

    rBH_concrete p v w = ∑σ (u(vσ) − I_h u(vσ)) · (w σ − w(0))

即插值误差与 **去常数平移** 测试函数 `w − w(0)` 的内积。平移不是可选项而是必要条件：
hBH 对**一切** `w` 量化，取常值 `w ≡ c` 时 `discrete_H1_sq w = 0`，右端为 0，
而不动平移的原始配对 `∑σ e σ·w σ = c·∑σ e σ ≠ 0`（一般 ∑σ e σ ≠ 0：
对二次函数 `q`，`∑σ q(vσ) − 3q(c) = ∑σ ½ dσᵀH dσ ≠ 0`，`dσ = vσ − c`）。
故 hBH 以 `rBH_pair`（原始配对）为左端是**假**的；`rBH_concrete` 平移掉常数模态后
`δ(w − w(0)) = δ w`（`discrete_H1_sq_shift`），H¹ 半范数不变，且 `w − w(0)` 满足
离散 Poincaré 的 Dirichlet 条件 `u 0 = 0`（`shift_zero`）。对满足 `w 0 = 0` 的 w
（边界条件测试函数），两者重合（`rBH_concrete_eq_pair`）。

## hBH 机器证明（三角形单元，二次解）

证明链（全部 ℚ 代数，无根号、无公理）：

1. 逐点余项界（L2.2 `interpError_pointwise` + `normSq_centroid_le_diamSq`）：
   `|e σ| ≤ ½|p|_{H²}·diamSq v`；
2. 直径桥（本文件 `diamSq_le_h_sq`）：三角形的循环边即全部顶点对，故
   `diamSq v = max_σ lensq v σ ≤ h²`（来自 `thm_super_proven` 的几何假设 `hlensq_h`）；
3. 代数核（本文件 `pairing_sq_le`，一般 n）：`|e σ| ≤ M` 时
   `(∑σ e σ(w σ − w 0))² ≤ M²·n³·|w|²_{1,h}`
   （`|∑| ≤ M∑|w̃|` → Cauchy–Schwarz `sq_sum_le_card_mul_sum_sq` →
   离散 Poincaré `discrete_poincare`）；
4. 系数比较（n = 3，`M = ½|p|_{H²}h²`）：`27·M² ≤ (3·|p|_{H²}·h²)²`。

于是 `hBH` 的 `C_BH` 取**显式** `3·|p|_{H²}`（不再是自由常数），
`hCBH` 由 `h2Semi_nonneg` 证出——二次解的 Bramble–Hilbert 部分完全去公理化。

## 诚实边界

* 机器证明在**三角形单元**（n = 3）层面：L2.2 的 `centroid3`/`diamSq` 机器是三角形的，
  一般 n 的多边形单元插值理论（L3）尚不存在。`pairing_sq_le` 等代数核是一般 n 的，
  将来补上多边形版逐点余项界即可复用。
* `hsplit`（残差拆分）与 `hEK`（E_K 装配）仍是 binder：仓库内没有 `a_h ↔ gK`
  的全局装配机器（与 `thm_super_proven` 注释同性质）。
* 二次解 `u = p ∈ P₂` 时 `u − I_h u` 就是精确二次余项，不需要 L2.3 `bh_inequality`
  （那是给非多项式 `u ∈ H²` 折减到 P₂ 用的）；本文件用 L2.2 的逐点余项界直接闭合。
-/

namespace CMath.Super

open scoped BigOperators
open CMath.Approximation
open CMath.Consistency.BrambleHilbert (centroid3)

/-! ## 1. 二次解采样与一阶 Taylor 插值（任务书第 3 步 1–2） -/

/-- 二次解 `u = p` 在网格顶点处的采样：`uVerts p v σ = p.eval (v σ)`。 -/
def uVerts {n : ℕ} (p : Poly2) (v : Fin n → Pt) : Fin n → ℚ := fun σ => p.eval (v σ)

/-- 一阶 Taylor 插值的顶点值（一般插值点 `xK`）：
`IhVertsAt p xK v σ = p.eval xK + ∇p(xK)·(v σ − xK)`（即 `Approximation.Ih` 的顶点采样）。 -/
def IhVertsAt {n : ℕ} (p : Poly2) (xK : Pt) (v : Fin n → Pt) : Fin n → ℚ :=
  fun σ => p.eval xK + CMath.dot (p.grad xK) (v σ - xK)

/-- 一阶 Taylor 插值 `I_h u` 的顶点值（三角形，插值点取 `centroid3 v`，对接 L2.2）：

    IhVerts p v σ = p.eval (centroid3 v) + ∇p(centroid3 v)·(v σ − centroid3 v)。 -/
def IhVerts (p : Poly2) (v : Fin 3 → Pt) : Fin 3 → ℚ := IhVertsAt p (centroid3 v) v

/-- 采样恒等式：顶点采样差恰是逐点插值误差 `u − I_h u`。 -/
theorem uVerts_sub_IhVertsAt {n : ℕ} (p : Poly2) (xK : Pt) (v : Fin n → Pt) (σ : Fin n) :
    uVerts p v σ - IhVertsAt p xK v σ = interpError p.eval p.grad xK (v σ) := rfl

/-- 三角形版采样恒等式（`IhVerts` 用 `centroid3 v` 作插值点）。 -/
theorem uVerts_sub_IhVerts (p : Poly2) (v : Fin 3 → Pt) (σ : Fin 3) :
    uVerts p v σ - IhVerts p v σ = interpError p.eval p.grad (centroid3 v) (v σ) :=
  uVerts_sub_IhVertsAt p (centroid3 v) v σ

/-! ## 2. r_BH 具体化（任务书第 3 步 3） -/

/-- 「插值误差 × 测试函数」内积的原始形态（不动 `w`）：`∑σ e σ · w σ`。

**不可能**满足 hBH：对常值 `w ≡ c` 有 `discrete_H1_sq w = 0`，而此量为
`c · ∑σ e σ ≠ 0`。仅当 `w 0 = 0` 时它与 `rBH_concrete` 重合。 -/
def rBH_pair (p : Poly2) (v : Fin 3 → Pt) (w : Fin 3 → ℚ) : ℚ :=
  ∑ σ : Fin 3, interpError p.eval p.grad (centroid3 v) (v σ) * w σ

/-- **r_BH 具体化（hBH 可证形态）**：插值误差与去常数平移测试函数的内积

    rBH_concrete p v w = ∑σ (u(vσ) − I_h u(vσ)) · (w σ − w(0))。

平移 `w − w(0)` 消掉常数模态（hBH 对一切 `w` 量化，常值 `w` 的
`discrete_H1_sq = 0`，必须让左端同时消失），且不改变边差分
（`discrete_H1_sq_shift`），使 `w − w(0)` 满足离散 Poincaré 的 Dirichlet 条件。 -/
def rBH_concrete (p : Poly2) (v : Fin 3 → Pt) (w : Fin 3 → ℚ) : ℚ :=
  ∑ σ : Fin 3, interpError p.eval p.grad (centroid3 v) (v σ) * (w σ - w 0)

/-- 零值条件：`w 0 = 0` 时具体形态与原始配对重合。 -/
theorem rBH_concrete_eq_pair (p : Poly2) (v : Fin 3 → Pt) (w : Fin 3 → ℚ) (hw : w 0 = 0) :
    rBH_concrete p v w = rBH_pair p v w := by
  unfold rBH_concrete rBH_pair
  exact Finset.sum_congr rfl fun σ _ => by rw [hw]; ring

/-- 采样形态：`rBH_concrete` 是采样差 `uVerts − IhVerts` 与 `w − w(0)` 的内积。 -/
theorem rBH_concrete_eq_uVerts (p : Poly2) (v : Fin 3 → Pt) (w : Fin 3 → ℚ) :
    rBH_concrete p v w
      = ∑ σ : Fin 3, (uVerts p v σ - IhVerts p v σ) * (w σ - w 0) := by
  unfold rBH_concrete
  exact Finset.sum_congr rfl fun σ _ => by rw [uVerts_sub_IhVerts]

/-! ## 3. 常数平移不变性与离散 Poincaré 桥 -/

/-- 边差分对常数平移不变：`δ(w − c) = δ w`，故 `discrete_H1_sq (w − c) = discrete_H1_sq w`。 -/
theorem discrete_H1_sq_shift {n : ℕ} (w : Fin n → ℚ) (c : ℚ) :
    Stability.discrete_H1_sq (fun σ => w σ - c) = Stability.discrete_H1_sq w := by
  have hδ : ∀ σ : Fin n, Scheme.delta (fun τ : Fin n => w τ - c) σ = Scheme.delta w σ := by
    intro σ
    show (w σ - c) - (w (finRotate n σ) - c) = w σ - w (finRotate n σ)
    ring
  unfold Stability.discrete_H1_sq
  exact Finset.sum_congr rfl fun σ _ => by rw [hδ σ]

/-- 平移后 Dirichlet 条件自动满足：`(w − w(0)) 0 = 0`。 -/
theorem shift_zero {n : ℕ} [NeZero n] (w : Fin n → ℚ) :
    (fun σ : Fin n => w σ - w 0) 0 = 0 := by
  show w 0 - w 0 = 0
  exact sub_self _

/-! ## 4. 配对残差的代数核（一般 n） -/

/-- **配对残差界（一般 n）**：`e` 一致有界 `|e σ| ≤ M` 时，

    (∑σ e σ·(w σ − w(0)))² ≤ M² · n³ · |w|²_{1,h}。

证明链：`|∑ e σ w̃ σ| ≤ M ∑|w̃ σ|`（逐项 + 三角不等式）
→ `(∑|w̃|)² ≤ n·∑w̃²`（Cauchy–Schwarz，`sq_sum_le_card_mul_sum_sq`）
→ `∑w̃² ≤ n²·|w|²_{1,h}`（离散 Poincaré，`w̃ = w − w(0)` 满足 `w̃ 0 = 0`
且 `|w̃|_{1,h} = |w|_{1,h}`）
→ 合成 `M²·n·n² = M²·n³`。 -/
theorem pairing_sq_le {n : ℕ} [NeZero n] (e w : Fin n → ℚ) (M : ℚ)
    (hM : ∀ σ : Fin n, |e σ| ≤ M) :
    (∑ σ : Fin n, e σ * (w σ - w 0)) ^ 2
      ≤ M ^ 2 * (n : ℚ) ^ 3 * Stability.discrete_H1_sq w := by
  -- 平移不变量与 Dirichlet 条件
  have h0 : (fun σ : Fin n => w σ - w 0) 0 = 0 := by
    show w 0 - w 0 = 0
    exact sub_self _
  have hinvar : Stability.discrete_H1_sq (fun σ => w σ - w 0)
      = Stability.discrete_H1_sq w := discrete_H1_sq_shift w (w 0)
  -- ① 绝对值求和：|∑ e σ w̃ σ| ≤ M · ∑|w̃ σ|
  have hsum : |∑ σ : Fin n, e σ * (w σ - w 0)| ≤ M * ∑ σ : Fin n, |w σ - w 0| := by
    have h1 : |∑ σ : Fin n, e σ * (w σ - w 0)| ≤ ∑ σ : Fin n, |e σ * (w σ - w 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ σ : Fin n, |e σ * (w σ - w 0)| = ∑ σ : Fin n, |e σ| * |w σ - w 0| :=
      Finset.sum_congr rfl fun σ _ => abs_mul _ _
    have h3 : ∑ σ : Fin n, |e σ| * |w σ - w 0| ≤ ∑ σ : Fin n, M * |w σ - w 0| :=
      Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (hM σ) (abs_nonneg _)
    have h4 : ∑ σ : Fin n, M * |w σ - w 0| = M * ∑ σ : Fin n, |w σ - w 0| :=
      (Finset.mul_sum _ _ _).symm
    linarith
  -- ② Cauchy–Schwarz：(∑|w̃|)² ≤ n · ∑w̃²
  have hcs : (∑ σ : Fin n, |w σ - w 0|) ^ 2
      ≤ (n : ℚ) * ∑ σ : Fin n, (w σ - w 0) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun σ : Fin n => |w σ - w 0|)
    have hcard : (((Finset.univ : Finset (Fin n)).card) : ℚ) = (n : ℚ) := by
      simp
    rw [hcard] at h
    have heq : (∑ σ : Fin n, |w σ - w 0| ^ 2) = ∑ σ : Fin n, (w σ - w 0) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => sq_abs _
    rw [heq] at h
    exact h
  -- ③ 离散 Poincaré：∑w̃² ≤ n² · |w̃|²_{1,h} = n² · |w|²_{1,h}
  have hpoin : (∑ σ : Fin n, (w σ - w 0) ^ 2)
      ≤ (n : ℚ) ^ 2 * Stability.discrete_H1_sq w := by
    have h := CMath.Approximation.discrete_poincare (fun σ : Fin n => w σ - w 0) h0
    rw [hinvar] at h
    exact h
  -- ④ 合成：|∑|² ≤ (M·∑|w̃|)² = M²·(∑|w̃|)² ≤ M²·(n·∑w̃²) ≤ M²·(n·(n²·|w|²))
  calc (∑ σ : Fin n, e σ * (w σ - w 0)) ^ 2
      = |∑ σ : Fin n, e σ * (w σ - w 0)| ^ 2 := (sq_abs _).symm
    _ ≤ (M * ∑ σ : Fin n, |w σ - w 0|) ^ 2 := by
        rw [pow_two, pow_two]
        exact mul_self_le_mul_self (abs_nonneg _) hsum
    _ = M ^ 2 * (∑ σ : Fin n, |w σ - w 0|) ^ 2 := by ring
    _ ≤ M ^ 2 * ((n : ℚ) * ∑ σ : Fin n, (w σ - w 0) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
    _ ≤ M ^ 2 * ((n : ℚ) * ((n : ℚ) ^ 2 * Stability.discrete_H1_sq w)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpoin (Nat.cast_nonneg n)) (sq_nonneg M)
    _ = M ^ 2 * (n : ℚ) ^ 3 * Stability.discrete_H1_sq w := by ring

/-! ## 5. hBH 的机器证明（三角形，二次解） -/

/-- 边长平方的展开：`lensq v σ = normSq (v (σ+1) − v σ)`（`edgeVector` 定义即此）。 -/
theorem lensq_eq_normSq {n : ℕ} (v : Fin n → Pt) (σ : Fin n) :
    Mesh.lensq v σ = normSq (v (finRotate n σ) - v σ) := rfl

/-- **直径桥（三角形）**：三角形的三条循环边即全部顶点对，故

    diamSq v = max_σ lensq v σ ≤ h²

（`h²` 来自 `thm_super_proven` 的几何假设 `hlensq_h : ∀ σ, lensq v σ ≤ h²`）。 -/
theorem diamSq_le_h_sq (v : Fin 3 → Pt) (h : ℚ)
    (hlensq_h : ∀ σ : Fin 3, Mesh.lensq v σ ≤ h ^ 2) :
    diamSq v ≤ h ^ 2 := by
  have f0 : finRotate 3 0 = (1 : Fin 3) := by decide
  have f1 : finRotate 3 1 = (2 : Fin 3) := by decide
  have f2 : finRotate 3 2 = (0 : Fin 3) := by decide
  have l0 : Mesh.lensq v 0 = normSq (v 0 - v 1) := by
    rw [lensq_eq_normSq, f0]
    exact normSq_sub_eq_sub (v 1) (v 0)
  have l1 : Mesh.lensq v 1 = normSq (v 1 - v 2) := by
    rw [lensq_eq_normSq, f1]
    exact normSq_sub_eq_sub (v 2) (v 1)
  have l2 : Mesh.lensq v 2 = normSq (v 2 - v 0) := by
    rw [lensq_eq_normSq, f2]
    exact normSq_sub_eq_sub (v 0) (v 2)
  have h01 : normSq (v 0 - v 1) ≤ h ^ 2 := by rw [← l0]; exact hlensq_h 0
  have h12 : normSq (v 1 - v 2) ≤ h ^ 2 := by rw [← l1]; exact hlensq_h 1
  have h20 : normSq (v 2 - v 0) ≤ h ^ 2 := by rw [← l2]; exact hlensq_h 2
  exact max_le (max_le h01 h12) h20

/-- **hBH 的机器证明（三角形，二次解）**：

    (rBH_concrete p v w)² ≤ (3·|p|_{H²}·h²)² · |w|²_{1,h}。

链条：逐点余项界（L2.2）→ 直径桥 `diamSq v ≤ h²` → 配对代数核（n = 3，
`M = ½|p|_{H²}h²`）→ 系数比较 `27·M² ≤ (3·|p|_{H²}h²)²`。`C_BH := 3·|p|_{H²}`
是显式常数（`h2Semi_nonneg` 保证非负），不再是自由公理量。 -/
theorem rBH_sq_le (p : Poly2) (v : Fin 3 → Pt) (h : ℚ)
    (hlensq_h : ∀ σ : Fin 3, Mesh.lensq v σ ≤ h ^ 2) :
    ∀ w : Fin 3 → ℚ,
      (rBH_concrete p v w) ^ 2 ≤ (3 * h2Semi p * h ^ 2) ^ 2 * Stability.discrete_H1_sq w := by
  intro w
  have : NeZero (3 : ℕ) := ⟨by norm_num⟩
  -- 逐点界：|e σ| ≤ ½|p|_{H²}·diamSq v ≤ ½|p|_{H²}·h²
  have hd : diamSq v ≤ h ^ 2 := diamSq_le_h_sq v h hlensq_h
  have hh : 0 ≤ h2Semi p / 2 := div_nonneg (h2Semi_nonneg p) (by norm_num)
  have hep : ∀ σ : Fin 3,
      |interpError p.eval p.grad (centroid3 v) (v σ)| ≤ h2Semi p / 2 * h ^ 2 := by
    intro σ
    have hpt := interpError_pointwise p (centroid3 v) (v σ)
    have hns := normSq_centroid_le_diamSq v σ
    calc
      |interpError p.eval p.grad (centroid3 v) (v σ)|
          ≤ h2Semi p / 2 * normSq (v σ - centroid3 v) := hpt
      _ ≤ h2Semi p / 2 * diamSq v := mul_le_mul_of_nonneg_left hns hh
      _ ≤ h2Semi p / 2 * h ^ 2 := mul_le_mul_of_nonneg_left hd hh
  -- 代数核（n = 3）
  have hkey : (rBH_concrete p v w) ^ 2
      ≤ (h2Semi p / 2 * h ^ 2) ^ 2 * (((3 : ℕ) : ℚ)) ^ 3 * Stability.discrete_H1_sq w := by
    unfold rBH_concrete
    exact pairing_sq_le (fun σ : Fin 3 => interpError p.eval p.grad (centroid3 v) (v σ))
      w (h2Semi p / 2 * h ^ 2) hep
  -- 系数比较：27·(½|p|_{H²}h²)² ≤ (3·|p|_{H²}h²)²（即 27 ≤ 36 乘同一非负平方）
  have hcoef : (h2Semi p / 2 * h ^ 2) ^ 2 * (((3 : ℕ) : ℚ)) ^ 3
      ≤ (3 * h2Semi p * h ^ 2) ^ 2 := by
    have h27 : (((3 : ℕ) : ℚ)) ^ 3 = 27 := by norm_num
    have h6 : 3 * h2Semi p * h ^ 2 = 6 * (h2Semi p / 2 * h ^ 2) := by ring
    have hs : (6 * (h2Semi p / 2 * h ^ 2)) ^ 2
        = 36 * (h2Semi p / 2 * h ^ 2) ^ 2 := by ring
    rw [h27, h6, hs]
    nlinarith [sq_nonneg (h2Semi p / 2 * h ^ 2)]
  exact le_trans hkey
    (mul_le_mul_of_nonneg_right hcoef (Consistency.discrete_H1_sq_nonneg w))

/-! ## 6. thm_super_proven_quadratic：hBH 去公理化后的超收敛主定理 -/

/-- **超收敛主定理（二次解，hBH 已去公理化）**：

    |e_h|²_{1,h} ≤ (resid_order_const c₁ ρ h00 h01 h11 (3·|p|_{H²}) · h^{1+αs}
                     / (c_coef Nstar ρ · α))²

与 `thm_super_proven` 相比：

* `r_BH` 不再是自由函数，而是二次解 `p` 的具体化 `rBH_concrete p v`；
* `hBH` 不再是 binder，而是 `rBH_sq_le` 的机器证明；
* `C_BH` 不再自由，取显式 `3·|p|_{H²}`；`hCBH` 由 `h2Semi_nonneg` 证出。

残差侧仅剩 `hsplit`（装配拆分）与 `hEK`（E_K 装配，常数已证）两条 binder——
它们属于全局装配层（仓库内无 `a_h ↔ gK` 装配机器，与 `thm_super_proven`
注释同性质的诚实边界）。几何/Λ 假设与 `thm_super_proven` 逐字相同
（在 n = 3 三角形单元上实例化）。 -/
theorem thm_super_proven_quadratic (v : Fin 3 → Pt)
    (Λ : Matrix (Fin 2) (Fin 2) ℚ) (u_h Iu : Fin 3 → ℚ) (l : (Fin 3 → ℚ) → ℚ)
    (r_EK : (Fin 3 → ℚ) → ℚ) (p : Poly2)
    (h c₁ ρ Nstar α β : ℚ) (αs : ℕ) (h00 h01 h11 : ℚ)
    (hscheme : ∀ w : Fin 3 → ℚ, Consistency.a_h v Λ u_h w = l w)
    (hsplit : ∀ w : Fin 3 → ℚ,
      l w - Consistency.a_h v Λ Iu w = r_EK w + rBH_concrete p v w)
    (hEK : ∀ w : Fin 3 → ℚ,
      (r_EK w) ^ 2 ≤ gK_defect_const h c₁ ρ αs h00 h01 h11 ^ 2
        * Stability.discrete_H1_sq w)
    (hc₁ : 0 ≤ c₁) (hαs : αs ≤ 1) (hh1 : h ≤ 1)
    (hpos : 0 < h) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN3 : (3 : ℚ) ≤ Nstar)
    (hnstar : (3 : ℚ) ≤ Nstar)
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
      ≤ (resid_order_const c₁ ρ h00 h01 h11 (3 * h2Semi p) * h^(1 + αs)
          / (Consistency.c_coef Nstar ρ * α)) ^ 2 := by
  -- 调用 thm_super_proven：r_BH := rBH_concrete p v，C_BH := 3 · |p|_{H²}
  -- hBH 参数由 rBH_sq_le 机器填充，hCBH 由 h2Semi_nonneg 证出。
  exact thm_super_proven v Λ u_h Iu l r_EK (rBH_concrete p v)
    h c₁ ρ Nstar α β αs h00 h01 h11 (3 * h2Semi p)
    hscheme hsplit hEK
    (rBH_sq_le p v h hlensq_h)
    hc₁ (mul_nonneg (by norm_num) (h2Semi_nonneg p)) hαs hh1
    hpos hρ hρ1 hN3 (le_refl 3) (by simpa using hnstar)
    harea hS hlensq_pos hlensq_h hnstar_h hsr hK hα hβ hΛα hΛβ hlam

end CMath.Super

/-! ## 收尾自检：红灯断言（退出码 0 ∧ 无占位符 ∧ #print axioms ⊆ 三项标准公理） -/

-- 数值自检：零多项式时 rBH ≡ 0（hBH 平凡成立）。
example (v : Fin 3 → CMath.Pt) (w : Fin 3 → ℚ) :
    CMath.Super.rBH_concrete ⟨0, 0, 0, 0, 0⟩ v w = 0 := by
  unfold CMath.Super.rBH_concrete
  simp [CMath.Approximation.interpError, CMath.Approximation.Ih,
    CMath.Approximation.Poly2.eval, CMath.Approximation.Poly2.grad,
    CMath.dot, Pi.sub_apply]

#print axioms CMath.Super.discrete_H1_sq_shift
#print axioms CMath.Super.pairing_sq_le
#print axioms CMath.Super.diamSq_le_h_sq
#print axioms CMath.Super.rBH_sq_le
#print axioms CMath.Super.thm_super_proven_quadratic
