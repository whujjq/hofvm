/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.GradientRemainder

/-!
# 梯度 / Hessian 缺陷界（L1.5 缺口 1 组装 · ℝ 层核心）

把 `GradientRemainder` 的梯度 / Hessian 余项范数界打包成**缺陷界**（重构 − 真实）：

* `gradient_defect_le`：梯度缺陷（δm 型）`‖∇p(x) − ∇u(x)‖ ≤ M·‖ξ‖²`；
* `hessian_defect_le`：Hessian 缺陷（δH 型）`‖Hp(x) − Hu(x)‖ ≤ M·‖ξ‖`。

其中 ∇p(x) = ∇u(c) + H(c)ξ（平均保持重构的梯度），Hu(x) = ∇²u(x)。
`M` 为三阶 Fréchet 导 `iteratedFDeriv 3 f` 的算子范数上界。

（值三阶余项 δu = O(h³) 由 `RemainderBridge.segment_recon_remainder_le` +
`DirDerivNorm.dirDeriv3_line_bound_of_smooth` + `GeomBounds` 覆盖，不在此重复。）
全部 0 sorry。
-/

namespace HOFVM

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **梯度缺陷界**（δm 型）：`‖∇p(x) − ∇u(x)‖ ≤ M·‖ξ‖²`，其中 ∇p(x) = ∇u(c) + H(c)ξ。 -/
theorem gradient_defect_le (f : E → ℝ) (c ξ : E) (M : ℝ) (hf : ContDiff ℝ 3 f)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (c + t • ξ)‖ ≤ M) :
    ‖(fderiv ℝ f c + (fderiv ℝ (fderiv ℝ f) c) ξ) - fderiv ℝ f (c + ξ)‖ ≤ M * ‖ξ‖ ^ 2 := by
  have h := gradient_remainder_le f c ξ M hf hM
  have hneg : (fderiv ℝ f c + (fderiv ℝ (fderiv ℝ f) c) ξ) - fderiv ℝ f (c + ξ)
      = - (fderiv ℝ f (c + ξ) - (fderiv ℝ f c + (fderiv ℝ (fderiv ℝ f) c) ξ)) := by abel
  rw [hneg, norm_neg]
  exact h

/-- **Hessian 缺陷界**（δH 型）：`‖Hp(x) − Hu(x)‖ ≤ M·‖ξ‖`。 -/
theorem hessian_defect_le (f : E → ℝ) (c ξ : E) (M : ℝ) (hf : ContDiff ℝ 3 f)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (c + t • ξ)‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ f) c - fderiv ℝ (fderiv ℝ f) (c + ξ)‖ ≤ M * ‖ξ‖ := by
  have h := hessian_remainder_le f c ξ M hf hM
  have h' : ‖fderiv ℝ (fderiv ℝ f) c - fderiv ℝ (fderiv ℝ f) (c + ξ)‖
      = ‖fderiv ℝ (fderiv ℝ f) (c + ξ) - fderiv ℝ (fderiv ℝ f) c‖ :=
      norm_sub_rev (fderiv ℝ (fderiv ℝ f) c) (fderiv ℝ (fderiv ℝ f) (c + ξ))
  rw [h']
  exact h

end HOFVM

#print axioms HOFVM.gradient_defect_le
#print axioms HOFVM.hessian_defect_le
