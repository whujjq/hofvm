/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# 阶段 1：任意阶 P_k 重构 + reproduction（Lean 机器验证）

路线图 `docs/ROADMAP.md` 阶段 1（核心可行目标）。把格式从 k=2 推到**任意 P_k**，
机器验证**定义性性质** reproduction，纯代数、0 公理。

## 任意阶载体

P_k 多项式（2 变元）= `MvPolynomial (Fin 2) ℚ`，任意次数。**内部矩**（internal moments）
= 形心平移坐标 `ξ = x − x_K` 下的单项式系数 `q.coeff : (Fin 2 →₀ ℕ) → ℚ`——这是 k=2
`CellMom = (u, m, H)`（1, ξ₁, ξ₂, ξ₁², ξ₁ξ₂, ξ₂² 系数）的任意阶推广。

## 主结果（系数合成恒等式）

> **⚠ 诚实注（2026-12-03 对抗审查）**：`reconPk_eq_eval` **不是** FVM reproduction。
> `reconPk` 的输入 `q.coeff` 就是多项式 `q` 自己的单项式系数，故 `reconPk q ξ = q.eval ξ` 是
> 「求值=求值」的**展开恒等式**（`as_sum`+`eval_monomial`），零信息量。真 FVM reproduction =
> 从单元平均/点值等**物理数据**恢复 DOF（unisolvency/最小二乘），该步**未做**；`reconPk` 在任何
> 通量/装配中**零引用**。“任意阶”是类型（`MvPolynomial` 无次数截断）给的，不是证的。
> 保留此文件作为代数外壳；真 reproduction 见路线图子目标 1.1。

`reconPk q ξ` = 由内部矩系数 `q.coeff` 合成的 P_k 多项式在 `ξ` 处的值。
**`reconPk_eq_eval`**：`reconPk q ξ = q.eval ξ`——由精确内部矩合成 = 多项式本身，
即重构对 P_k **精确**（reproduction），**任意阶**、**纯代数、0 公理**。

论证：`as_sum`（多项式 = 单项式之和）+ `eval_monomial`（单项式求值）。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/PkReconstruction.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

open MvPolynomial

/-! ## 1. 单项式求值（形心平移坐标 ξ，任意阶） -/

/-- 单项式 `ξ^v = ∏ᵢ ξᵢ^{vᵢ}` 在点 `ξ` 处的值（`v : Fin 2 →₀ ℕ` 指数，Finsupp）。 -/
def monomEval (v : Fin 2 →₀ ℕ) (ξ : Fin 2 → ℚ) : ℚ :=
  v.prod fun i e => ξ i ^ e

/-! ## 2. 任意阶 P_k 重构（由内部矩系数合成） -/

/-- **任意阶重构**：由内部矩系数 `q.coeff` 合成 P_k 多项式在 `ξ` 处的值。

    `reconPk q ξ = ∑ v ∈ q.support, q.coeff v · ξ^v`。这是 k=2 `reconstruct`（`u + m·ξ + ½ξᵀHξ`）
    的任意阶推广——`q.coeff v` 是单项式 `ξ^v` 的系数（内部矩）。 -/
def reconPk (q : MvPolynomial (Fin 2) ℚ) (ξ : Fin 2 → ℚ) : ℚ :=
  ∑ v ∈ q.support, q.coeff v * monomEval v ξ

/-! ## 3. reproduction（对 P_k 精确，任意阶） -/

/-- **reproduction（任意阶）**：由精确内部矩系数合成 = 多项式本身，`reconPk q ξ = q.eval ξ`。

    论证：`q = ∑ v ∈ q.support, monomial v (q.coeff v)`（`as_sum`），两边 `eval`，
    `eval ξ (monomial v a) = a · ∏ᵢ ξᵢ^{vᵢ}`（`eval_monomial`）即 `= a · monomEval v ξ`，
    故 `q.eval ξ = ∑ v ∈ q.support, q.coeff v · monomEval v ξ = reconPk q ξ`。

    **任意阶**：`MvPolynomial` 统一处理任意次数，故对任意 k 成立。**纯代数、0 公理**。 -/
theorem reconPk_eq_eval (q : MvPolynomial (Fin 2) ℚ) (ξ : Fin 2 → ℚ) :
    reconPk q ξ = q.eval ξ := by
  unfold reconPk
  conv_rhs => rw [q.as_sum, eval_sum]
  refine Finset.sum_congr rfl ?_
  intro v hv
  rw [eval_monomial]
  simp only [monomEval]

/-- **常数 reproduction**（衔接 k=2 低阶）：常数多项式重构 = 常数。 -/
theorem reconPk_const (c : ℚ) (ξ : Fin 2 → ℚ) :
    reconPk (C c) ξ = c := by
  rw [reconPk_eq_eval, eval_C]

/-- **线性 reproduction**（衔接 k=2）：`C a * X 0` 形式重构 = `a·ξ₀`。 -/
theorem reconPk_linear (a : ℚ) (ξ : Fin 2 → ℚ) :
    reconPk (C a * X 0) ξ = a * ξ 0 := by
  rw [reconPk_eq_eval, eval_mul, eval_C, eval_X]

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.reconPk_eq_eval
#print axioms HOFVM.reconPk_const
#print axioms HOFVM.reconPk_linear
