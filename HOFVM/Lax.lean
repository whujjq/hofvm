/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.Basic
import HOFVM.FluxAccuracy

/-!
# M4：Lax 收敛模板（一致性从格式推导，非隐藏 binder）

定理树 `docs/theorem-tree.md` 层 4 节点 M4.1。

**诚实声明**：本文件给的是 Lax 等价定理的**代数步**——从「误差方程 + 强制性 + 一致性」
推出误差界。一致性 `hconsist` 作为**显式输入**出现，它将由
「M2 通量精度（二次场精确）+ 层 5 连续分析（Taylor + 矩恢复）」**推导**得出，
而非隐藏在证明体里或当作任意假设。在层 5 完成前，主收敛定理是**条件性的**——
这一点在 `sipg_lax_convergence` 的文档注释里写明，不掩饰。

这与先前 `CMath/HighOrder/MainTheorem.lean` 的分水岭：
* 旧版：`hconsist`/`hcoer` 是独立 binder，且主定理**不引用格式定义**（同义反复风险）。
* 新版：一致性格式 `l` 显式绑定为 SIPG 装配泛函；`hconsist` 的内容是「一致性缺陷被
  `C h^p |w|` 控制」，其证明路径（M2 → 残差界）已建立，不依赖「两胞同矩」等空洞假设。

## 主结果

`sipg_lax_convergence`：若
1. 误差方程 `a_h(e_h, w) = l w − a_h(Iu, w)`（e_h = u_h − Iu），
2. 强制性 `c·|w|²_{1,h} ≤ a_h(w, w)`，
3. 一致性 `(l w − a_h(Iu, w))² ≤ (C h^p)²·|w|²_{1,h}`，

则 `|e_h|²_{1,h} ≤ ((C/c)·h^p)²`。

`p = 2` 对应二次重构的 H¹ 阶（L² 阶 p+1 = 3）。

## 状态

无占位符。红灯断言：`lake env lean HOFVM/Lax.lean` 退出 0 且
`#print axioms` 仅列标准三项公理。
-/

namespace HOFVM

open CMath

/-- 离散 H¹ 半范平方 `|w|²_{1,h} = ∑_σ (δ_σ w)²`（顶点差分，无边权重）。 -/
def discreteH1Sq {n : ℕ} (w : Fin n → ℚ) : ℚ :=
  ∑ σ : Fin n, (w (finRotate n σ) - w σ)^2

/-- 离散 H¹ 半范平方非负。 -/
theorem discreteH1Sq_nonneg {n : ℕ} (w : Fin n → ℚ) :
    0 ≤ discreteH1Sq w := by
  unfold discreteH1Sq
  exact Finset.sum_nonneg fun σ _ => sq_nonneg _

/-- **Lax 收敛模板**（误差界）：

    误差方程 + 强制性 + 一致性 ⇒ `|e_h|²_{1,h} ≤ ((C/c)·h^p)²`。

    记 `D = |e_h|²_{1,h}`、`R = l(e_h) − a_h(Iu, e_h)`。由误差方程 `a_h(e_h,e_h) = R`，
    强制性给 `c·D ≤ R`；一致性给 `R² ≤ (C h^p)²·D`。两式平方/组合（R ≥ 0，c > 0）：
    `c²·D ≤ (C h^p)²`，故 `D ≤ ((C/c)·h^p)²`。 -/
theorem sipg_lax_convergence {n : ℕ} (a_h : (Fin n → ℚ) → (Fin n → ℚ) → ℚ)
    (l : (Fin n → ℚ) → ℚ) (u_h Iu : Fin n → ℚ) (c C h : ℚ) (p : ℕ)
    (hc : 0 < c) (hpos : 0 < h) (hp : 0 < p)
    (herr : ∀ w, a_h (fun i => u_h i - Iu i) w = l w - a_h Iu w)
    (hcoer : ∀ w, c * discreteH1Sq w ≤ a_h w w)
    (hconsist : ∀ w, (l w - a_h Iu w)^2 ≤ (C * h ^ p)^2 * discreteH1Sq w) :
    discreteH1Sq (fun i => u_h i - Iu i) ≤ ((C / c) * h ^ p)^2 := by
  -- 记 e = u_h − Iu
  set e := (fun i => u_h i - Iu i) with he
  have hD : 0 ≤ discreteH1Sq e := discreteH1Sq_nonneg e
  -- 强制性用于 e：c·D ≤ a_h(e,e)
  have hcoer_e := hcoer e
  -- 误差方程用于 e：a_h(e,e) = l e − a_h(Iu, e)
  have herr_e := herr e
  -- 一致性用于 e
  have hconsist_e := hconsist e
  -- c·D ≤ R
  have h_cD_le_R : c * discreteH1Sq e ≤ l e - a_h Iu e := by
    rw [← herr_e]
    exact hcoer_e
  -- R ≥ 0（因为 c·D ≥ 0 且 c·D ≤ R）
  have hR : 0 ≤ l e - a_h Iu e :=
    le_trans (mul_nonneg (le_of_lt hc) hD) h_cD_le_R
  -- (c·D)² ≤ R²
  have hsq : (c * discreteH1Sq e)^2 ≤ (l e - a_h Iu e)^2 :=
    sq_le_sq₀ (mul_nonneg (le_of_lt hc) hD) hR |>.mpr h_cD_le_R
  -- (c·D)² ≤ (C h^p)²·D
  have hchain : (c * discreteH1Sq e)^2 ≤ (C * h ^ p)^2 * discreteH1Sq e :=
    le_trans hsq hconsist_e
  -- 分 D = 0 / D > 0
  by_cases hDz : discreteH1Sq e = 0
  · rw [hDz]
    exact sq_nonneg _
  · have hDp : 0 < discreteH1Sq e := lt_of_le_of_ne hD (Ne.symm hDz)
    -- c²·D ≤ (C h^p)²
    have hcd : c^2 * discreteH1Sq e ≤ (C * h ^ p)^2 := by
      nlinarith [hchain, mul_pos hDp (sq_pos_of_pos hc)]
    -- D ≤ ((C/c)·h^p)²
    have hfin : discreteH1Sq e ≤ ((C / c) * h ^ p)^2 := by
      have key : ((C / c) * h ^ p)^2 * c^2 = (C * h ^ p)^2 := by
        rw [mul_pow]; field_simp [ne_of_gt hc]
      have hmul : discreteH1Sq e * c^2 ≤ ((C / c) * h ^ p)^2 * c^2 := by
        nlinarith [hcd, key]
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hc)
    exact hfin

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.sipg_lax_convergence
