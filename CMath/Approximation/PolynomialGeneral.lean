/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Approximation.Polynomial
import Mathlib.Algebra.BigOperators.Fin

/-!
# S5.1 一般多项式空间 P_k（任务树：目标 C → Bramble-Hilbert 一般版）

本文件把 L2.1 的 `Poly2`（二次）推广到任意次数 k（C2「多项式逼近」第一步）：

* **`PolyK k`**：二维 k 次多项式系数矩阵 `coeffs : Fin (k+1) → Fin (k+1) → ℚ`，
  `coeffs i j` 是单项 `x₀^i x₁^j` 的系数；求值只累加三角区 `i + j ≤ k`（总次数 ≤ k）。
* **`polyKEval`**：求值 `∑_{i+j ≤ k} c_{ij} x₀^i x₁^j`。
* **`polyKGrad`**：梯度（k ≥ 1，逐项微分；`i = 0` 项被系数 `i` 消掉）。
* **`PK k : Set (Pt → ℚ)`**：函数空间版本（`polyKEval` 的像），与 `P2` 同式。

## 关键引理

* `polyKEval_linear`：k = 1 闭式 `c₀₀ + c₁₀ x₀ + c₀₁ x₁`。
* `polyKEval_k2`：k = 2 闭式（六项，i + j ≤ 2 三角区）。
* `polyKEval_quadratic`：**与 `Poly2.eval` 一致**——`polyKOfPoly2 : Poly2 → PolyK 2` 桥
  （Hessian 约定 ½(·) → 单项系数约定：c₂₀ = h₀₀/2，c₁₁ = h₀₁，c₀₂ = h₁₁/2）。
* `polyK_sub_mem`：P_k 对减法封闭（载体 `polyKSub`，逐点引理 `polyKEval_sub`）。
* `polyKGrad_linear` / `polyKGrad_k2` / `polyKGrad_quadratic`：梯度闭式与 `Poly2.grad` 一致。

## 设计注记

* **死槽**：`PolyK 2` 有 9 个系数槽，但 `i + j > 2` 的 3 个是死槽（不参与求值与梯度）；
  `polyK_sub_mem` 因此对任意逐点系数相减都成立。
* **枚举展开**：闭式证明用与 `1+1`/`2+1` 同型的局部引理 `sum_fin_1p1`/`sum_fin_2p1`
  （`Fin.sum_univ_two/three` 的套子），避免 `Fin 2` 与 `Fin (1+1)` 的 OfNat 语法差把
  `p.coeffs` 的参数变成 `ring` 不认识的不同原子。
* 无根号约定：全部在 ℚ 上。

## 状态

本文件**零占位符**：P_k 空间、求值/梯度、三条关键引理均已机器证明。
-/

namespace CMath.Approximation

open scoped BigOperators

/-! ## 0. 局部枚举工具

`Fin.sum_univ_two : ∑ i : Fin 2, f i = f 0 + f 1` 里的 `0/1 : Fin 2` 与
`PolyK 1` 求值里 `Fin (1 + 1)` 的 `0/1` 是不同 OfNat 语法项，直接 rewrite 会让
`ring` 把 `p.coeffs` 的参数当不同原子。下面的套子把枚举陈述成与定义同型。 -/

private theorem sum_fin_1p1 (f : Fin (1 + 1) → ℚ) : ∑ i, f i = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem sum_fin_2p1 (f : Fin (2 + 1) → ℚ) : ∑ i, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- `((2 : Fin (2+1)) : ℕ) = 2`（本 Mathlib 版本无 `Fin.val_two`，自备）。 -/
private theorem val_two_2p1 : ((2 : Fin (2 + 1)) : ℕ) = 2 := rfl

private theorem two_sub_one : (2 - 1 : ℕ) = 1 := rfl

/-! ## 1. 一般 k 次多项式空间 P_k -/

/-- 二维 k 次多项式系数矩阵（`coeffs i j` = 单项 `x₀^i x₁^j` 的系数）。
求值只用三角区 `i + j ≤ k`（总次数 ≤ k）；`k = 2` 时经 `polyKOfPoly2` 与 `Poly2` 对接。 -/
structure PolyK (k : ℕ) where
  /-- 系数矩阵：`coeffs i j` 是单项 `x₀^i x₁^j` 的系数 -/
  coeffs : Fin (k + 1) → Fin (k + 1) → ℚ

/-- 求值：`p(x) = ∑_{i+j ≤ k} c_{ij} x₀^i x₁^j`（只累加总次数 ≤ k 的三角区）。 -/
def polyKEval {k : ℕ} (p : PolyK k) (x : Pt) : ℚ :=
  ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
    if (i : ℕ) + (j : ℕ) ≤ k then p.coeffs i j * x 0 ^ (i : ℕ) * x 1 ^ (j : ℕ) else 0

/-- 两个 P_k 多项式系数逐点相减（P_k 对减法封闭的载体）。 -/
def polyKSub {k : ℕ} (p q : PolyK k) : PolyK k where
  coeffs := fun i j => p.coeffs i j - q.coeffs i j

set_option linter.unusedVariables false in
/-- 梯度（k ≥ 1）：`∂₀ p = ∑_{i+j≤k} i·c_{ij}·x₀^{i-1}·x₁^j`，`∂₁` 对称。
`i = 0`（或 `j = 0`）项被系数 `i`（或 `j`）消掉，ℕ 截断减法 `0 - 1 = 0` 无害。
`k_pos` 是接口门槛（k = 0 无梯度）；公式本身对 k = 0 也退化为 0。 -/
def polyKGrad {k : ℕ} (k_pos : 0 < k) (p : PolyK k) (x : Pt) : Pt :=
  ![∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      if (i : ℕ) + (j : ℕ) ≤ k then
        ((i : ℕ) : ℚ) * p.coeffs i j * x 0 ^ ((i : ℕ) - 1) * x 1 ^ (j : ℕ) else 0,
    ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      if (i : ℕ) + (j : ℕ) ≤ k then
        ((j : ℕ) : ℚ) * p.coeffs i j * x 0 ^ (i : ℕ) * x 1 ^ ((j : ℕ) - 1) else 0]

/-- 函数空间版本：P_k = `polyKEval` 的像（与 `P2` 同式）。 -/
def PK (k : ℕ) : Set (Pt → ℚ) := {f | ∃ p : PolyK k, ∀ x, f x = polyKEval p x}

/-- 每个 `PolyK k` 的求值函数都属于 P_k。 -/
theorem polyKEval_mem_PK {k : ℕ} (p : PolyK k) : (fun x => polyKEval p x) ∈ PK k :=
  ⟨p, fun _ => rfl⟩

/-! ## 2. 闭式：k = 1 与 k = 2 -/

/-- **k = 1 闭式**：`p(x) = c₀₀ + c₁₀ x₀ + c₀₁ x₁`。 -/
theorem polyKEval_linear (p : PolyK 1) (x : Pt) :
    polyKEval p x = p.coeffs 0 0 + p.coeffs 1 0 * x 0 + p.coeffs 0 1 * x 1 := by
  simp only [polyKEval, sum_fin_1p1, Fin.val_zero, Fin.val_one]
  split_ifs <;> first | omega | ring

/-- **k = 2 闭式**：`p(x) = c₀₀ + c₁₀ x₀ + c₀₁ x₁ + c₂₀ x₀² + c₁₁ x₀ x₁ + c₀₂ x₁²`
（i + j ≤ 2 三角区六项）。 -/
theorem polyKEval_k2 (p : PolyK 2) (x : Pt) :
    polyKEval p x = p.coeffs 0 0 + p.coeffs 1 0 * x 0 + p.coeffs 0 1 * x 1
      + p.coeffs 2 0 * x 0 ^ 2 + p.coeffs 1 1 * x 0 * x 1 + p.coeffs 0 2 * x 1 ^ 2 := by
  simp only [polyKEval, sum_fin_2p1, Fin.val_zero, Fin.val_one, val_two_2p1]
  split_ifs <;> first | omega | ring

/-! ## 3. 与 Poly2 对接（k = 2 退化） -/

/-- `Poly2 → PolyK 2` 桥：Hessian 约定 `½(·)` 换成单项系数约定
（c₀₀ = a，c₁₀ = b₀，c₀₁ = b₁，c₂₀ = h₀₀/2，c₁₁ = h₀₁，c₀₂ = h₁₁/2）；
`i + j > 2` 的死槽置 0。 -/
def polyKOfPoly2 (q : Poly2) : PolyK 2 where
  coeffs := ![![q.a, q.b 1, q.h11 / 2], ![q.b 0, q.h01, 0], ![q.h00 / 2, 0, 0]]

private theorem coeffs_polyKOfPoly2 (q : Poly2) :
    (polyKOfPoly2 q).coeffs =
      ![![q.a, q.b 1, q.h11 / 2], ![q.b 0, q.h01, 0], ![q.h00 / 2, 0, 0]] :=
  rfl

/-- **对接点（k = 2）**：`polyKOfPoly2 q` 的求值与 `Poly2.eval` 逐点相等。 -/
theorem polyKEval_quadratic (q : Poly2) (x : Pt) :
    polyKEval (polyKOfPoly2 q) x = q.eval x := by
  rw [polyKEval_k2, coeffs_polyKOfPoly2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Poly2.eval]
  ring

/-! ## 4. P_k 对减法封闭 -/

theorem polyKEval_sub {k : ℕ} (p q : PolyK k) (x : Pt) :
    polyKEval (polyKSub p q) x = polyKEval p x - polyKEval q x := by
  have key : ∀ i : Fin (k + 1), ∀ j : Fin (k + 1),
      (if (i : ℕ) + (j : ℕ) ≤ k then
        (p.coeffs i j - q.coeffs i j) * x 0 ^ (i : ℕ) * x 1 ^ (j : ℕ) else 0)
        = (if (i : ℕ) + (j : ℕ) ≤ k then p.coeffs i j * x 0 ^ (i : ℕ) * x 1 ^ (j : ℕ) else 0)
          - (if (i : ℕ) + (j : ℕ) ≤ k then q.coeffs i j * x 0 ^ (i : ℕ) * x 1 ^ (j : ℕ) else 0) := by
    intro i j
    split_ifs <;> ring
  simp only [polyKEval, polyKSub, key, Finset.sum_sub_distrib]

/-- **P_k 对减法封闭**：`f, g ∈ P_k ⟹ f − g ∈ P_k`。 -/
theorem polyK_sub_mem {k : ℕ} {f g : Pt → ℚ} (hf : f ∈ PK k) (hg : g ∈ PK k) :
    f - g ∈ PK k := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨polyKSub p q, fun x => ?_⟩
  rw [Pi.sub_apply, hp x, hq x]
  exact (polyKEval_sub p q x).symm

/-! ## 5. 梯度闭式与 Poly2.grad 对接 -/

/-- k = 1 梯度：常向量 `(c₁₀, c₀₁)`。 -/
theorem polyKGrad_linear (p : PolyK 1) (x : Pt) :
    polyKGrad (by omega) p x = ![p.coeffs 1 0, p.coeffs 0 1] := by
  simp only [Pt.ext_iff]
  constructor
  · simp only [polyKGrad, Matrix.cons_val_zero, sum_fin_1p1,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.zero_sub, Nat.sub_self]
    split_ifs <;> first | omega | ring
  · simp only [polyKGrad, Matrix.cons_val_one, Matrix.cons_val_zero, sum_fin_1p1,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.zero_sub, Nat.sub_self]
    split_ifs <;> first | omega | ring

/-- k = 2 梯度闭式：
`∂₀ p = c₁₀ + 2 c₂₀ x₀ + c₁₁ x₁`，`∂₁ p = c₀₁ + c₁₁ x₀ + 2 c₀₂ x₁`。 -/
theorem polyKGrad_k2 (p : PolyK 2) (x : Pt) :
    polyKGrad (by omega) p x =
      ![p.coeffs 1 0 + 2 * p.coeffs 2 0 * x 0 + p.coeffs 1 1 * x 1,
        p.coeffs 0 1 + p.coeffs 1 1 * x 0 + 2 * p.coeffs 0 2 * x 1] := by
  simp only [Pt.ext_iff]
  constructor
  · simp only [polyKGrad, Matrix.cons_val_zero, sum_fin_2p1,
      Fin.val_zero, Fin.val_one, val_two_2p1, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Nat.zero_sub, Nat.sub_self, two_sub_one]
    split_ifs <;> first | omega | ring
  · simp only [polyKGrad, Matrix.cons_val_one, Matrix.cons_val_zero, sum_fin_2p1,
      Fin.val_zero, Fin.val_one, val_two_2p1, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Nat.zero_sub, Nat.sub_self, two_sub_one]
    split_ifs <;> first | omega | ring

/-- **对接点（梯度）**：`polyKOfPoly2 q` 的梯度与 `Poly2.grad` 逐点相等。 -/
theorem polyKGrad_quadratic (q : Poly2) (x : Pt) :
    polyKGrad (by omega) (polyKOfPoly2 q) x = q.grad x := by
  rw [polyKGrad_k2, coeffs_polyKOfPoly2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Poly2.grad]
  simp only [Pt.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

end CMath.Approximation

-- 自检：k = 1，c₀₀ = 1, c₁₀ = 2, c₀₁ = 3：p(4, 5) = 1 + 2·4 + 3·5 = 24。
#eval CMath.Approximation.polyKEval (k := 1) (CMath.Approximation.PolyK.mk ![![1, 3], ![2, 0]]) ![4, 5]

-- 自检：Poly2 桥：q = (a=1, h00=2, h01=0, h11=0, b=(3,4))：
-- q(5, 6) = 1 + 3·5 + 4·6 + ½·2·5² = 65。
#eval CMath.Approximation.polyKEval (CMath.Approximation.polyKOfPoly2 (CMath.Approximation.Poly2.mk 1 2 0 0 ![3, 4])) ![5, 6]

-- 红灯断言：`lake env lean CMath/Approximation/PolynomialGeneral.lean` 退出 0 且零占位符；
-- 以下 #print axioms 输出只列标准三项（propext / Quot.sound / Classical.choice）。
#print axioms CMath.Approximation.polyKEval_linear
#print axioms CMath.Approximation.polyKEval_quadratic
#print axioms CMath.Approximation.polyK_sub_mem
#print axioms CMath.Approximation.polyKGrad_quadratic
