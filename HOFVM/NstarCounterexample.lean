/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.PolygonCell

/-!
# 红灯回归测试：`nstar` 不是一般共享边法向（P0.1）

本文件把 README §4.3 的精确反例**固化为 Lean 回归测试**，防止任何人（包括未来的
我们）再次把 `nstar = rot90(mid - barycenter)` 当作一般边法向使用：

* K = [(0,0), (2,0), (0,1)]，L = [(2,0), (3,2), (0,1)]；
* 共享物理边 (2,0)–(0,1)：`cellMid L 2 = cellMid K 1`，且边向量严格反向
  （`edgeVector L 2 = - edgeVector K 1`）——这是一个**真共享边**；
* 但 `nstar K 1 + nstar L 2 ≠ 0`（不反向），且 `dot (nstar K 1) (edgeVector K 1) ≠ 0`
  （不垂直于边）。

因此：

1. `sipgFlux_conservation` 等定理中的 `nstar w τ = -nstar v σ` 是**额外法向假设**，
   不是一般网格几何的推论；只能称"额外法向假设下的面级恒等式"。
2. 共享边反向的正确构造是 `integratedNormal = rot90 (edgeVector ·)`，见文件末尾的
   **绿灯正对照**（同一批陈述换成 `integratedNormal` 全部成立，由
   `CMath.integratedNormal_*` 通版定理实例化）。

## 红灯纪律（变异测试）

本文件就是变异测试证据的红侧：`nstar_not_reversed` 与 `nstar_not_perpendicular`
正是把 `integratedNormal` 换回 `nstar` 后正对照陈述的**否定**，且已被精确证明为真——
即断言在错误用法下**能变红**；末尾三条正对照在正确构造下**报绿**。

证明方式：ℚ 坐标用 `norm_num` 精确求值（`decide` 不归约 `Rat` 算术），`Fin` 下标
环绕用 `decide`（`fr0/fr1/fr2`）。红灯断言：`lake build` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM.RedLight

open CMath

/-! ## 反例数据 -/

/-- `K = [(0,0), (2,0), (0,1)]`（逆时针，面积 1） -/
def K : Fin 3 → Pt := ![![0, 0], ![2, 0], ![0, 1]]

/-- `L = [(2,0), (3,2), (0,1)]`（逆时针，面积 5/2） -/
def L : Fin 3 → Pt := ![![2, 0], ![3, 2], ![0, 1]]

-- 人可读的精确求值（ℚ，无浮点）
#eval nstar K 1                       -- (-1/6, 1/3)
#eval nstar L 2                       -- (1/2, -2/3)
#eval nstar K 1 + nstar L 2           -- (1/3, -1/3) ≠ 0
#eval dot (nstar K 1) (edgeVector K 1)  -- 2/3 ≠ 0

-- `finRotate 3` 的三条下标环绕（kernel 可判定）
theorem fr0 : finRotate 3 0 = (1 : Fin 3) := by decide
theorem fr1 : finRotate 3 1 = (2 : Fin 3) := by decide
theorem fr2 : finRotate 3 2 = (0 : Fin 3) := by decide

/-- ℚ 坐标精确求值（`norm_num` 全展开；`decide` 不归约 `Rat` 算术，故不用 `decide`） -/
macro "nstar_eval" : tactic =>
  `(tactic| norm_num [nstar, cellMid, mid, barycenter, area, cross₂, rot90, edgeVector, dot,
      K, L, fr0, fr1, fr2, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Pi.sub_apply, Pi.neg_apply])

/-! ## 这确实是一条共享边（几何前提成立） -/

/-- 共享边中点重合：K 的边 1 与 L 的边 2 是同一物理边 (2,0)–(0,1)。 -/
theorem cellMid_shared : cellMid L 2 = cellMid K 1 := by
  apply Pt.ext_iff.2; constructor <;> nstar_eval

/-- 共享边边向量严格反向（P0.2 意义下的真共享边）。 -/
theorem edgeVector_shared : edgeVector L 2 = -edgeVector K 1 := by
  apply Pt.ext_iff.2; constructor <;> nstar_eval

/-! ## 红灯：`nstar` 不满足共享边法向的两条性质 -/

/-- 反例 1：共享边中点相同、边向量反向，但 `nstar` 两侧不反向。 -/
theorem nstar_not_reversed : nstar K 1 + nstar L 2 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [Pi.add_apply, Pi.zero_apply] at h0
  norm_num [nstar, cellMid, mid, barycenter, area, cross₂, rot90, edgeVector, dot,
    K, L, fr0, fr1, fr2, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Pi.sub_apply, Pi.neg_apply] at h0

/-- 反例 2：`nstar` 不垂直于自己的边向量，故不是边法向。 -/
theorem nstar_not_perpendicular : dot (nstar K 1) (edgeVector K 1) ≠ 0 := by
  nstar_eval

/-! ## 绿灯正对照：`integratedNormal` 满足全部三条性质 -/

/-- 正对照 1：垂直性 `dot (N*_σ) e_σ = 0`（K 侧；通版定理实例化）。 -/
theorem integratedNormal_perp_K :
    dot (integratedNormal K 1) (edgeVector K 1) = 0 :=
  integratedNormal_dot_edge K 1

/-- 正对照 1'：垂直性（L 侧）。 -/
theorem integratedNormal_perp_L :
    dot (integratedNormal L 2) (edgeVector L 2) = 0 :=
  integratedNormal_dot_edge L 2

/-- 正对照 2：共享边反向 `N*_L = -N*_K`（正是 `nstar` 失败的那条）。 -/
theorem integratedNormal_reversed :
    integratedNormal L 2 = -integratedNormal K 1 :=
  integratedNormal_shared_edge_reversed K 1 L 2 edgeVector_shared

end HOFVM.RedLight

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.RedLight.nstar_not_reversed
#print axioms HOFVM.RedLight.nstar_not_perpendicular
#print axioms HOFVM.RedLight.integratedNormal_reversed
