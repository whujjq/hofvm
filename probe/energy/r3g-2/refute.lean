import Mathlib

/-!
# refute.lean — r3g-2 P3b（F4 判死线）最小反例：对称 Gram W 的强制残差行组不可行

候选规格 `probe/energy/r3g-2/spec.md`。契约口径（全程一致）：
z = G_h u（有向面变量）· φ = ∂E/∂z · r = ∇_u E = G_hᵀφ。
候选的强制行组 R_b（P3b：均值残差行 R_b1 + 矩行 R_b2）要求存在**对称** Gram 矩阵
W = Wᵀ 使九行同时精确。本文件把数值通道（`probe.py diag`）发现的最小反例
**固化为 Lean 回归测试**：1D 1 胞 [0,1]、k=2、Dirichlet 双端、λ=1、h=1、x_K=1/2，
z 向量逐字来自 `z_of_mono`（ℚ 精确）。

## Farkas 证书（4 行，与 probe.lean 无关、独立手验）

```
2·Rb1(K0,p0) + (1/10)·Rb2(K0,m1,p0) − Rb2(K0,m1,p1) + Rb2(K0,m1,p2)
```

对任意**对称** W，LHS 各 W 元系数逐项消去（W[f0,m1]、W[f1,m1]、W[m1,m0]、W[m1,m1]），
而 RHS 组合 = −1/6 ≠ 0 ⇒ 恒等式级矛盾，与支撑、求解器无关。

* 死门：**P3（P3b/F4）**——R_b 是候选的强制行组，1D 1 胞（声明适用域内、域内最小）即死。
* 死因：对称 Gram Wᵀ=W 与「均值行 + 矩行」荷载配对的非自伴性不相容
  （5/3 反例的荷载版）；破对称（W 非对称）即活——恰说明死在对称性。
* 与 P3c-b（边界通量行）分开记账（5/3 纪律）：R_c^∂ 行组单独可行（数值 S_ac 绿），
  联立 gap=1/144 与 F10 承重证伪是数值证据，不在本文件形式化范围。

红灯纪律（变异测试）：把组合系数 1/10 改 1/9、或把 RHS −1/6 改 0，本文件编译必须失败
（`combo_zero` 或主定理的矛盾消失）；`lake env lean` 退出 0 且 `#print axioms`
仅列标准三项公理。
-/

namespace R3g2.Refute

/-! ## 数据：1D 1 胞 [0,1]，k=2，Dirichlet 双端（z 索引 0=f0, 1=f1, 2=m0(α=1), 3=m1(α=2)） -/

/-- z(1) = [Dū; m](p=1)：面行 ĝ−ū = 1−1 = 0；m(α=1)=0，m(α=2)=∫(x−1/2)² = 1/12。 -/
def z0 : Fin 4 → ℚ := ![0, 0, 0, 1/12]

/-- z(x)：面行 (−1/2, 1/2)；m(α=1)=∫x(x−1/2)=1/12，m(α=2)=∫x(x−1/2)²=1/24。 -/
def z1 : Fin 4 → ℚ := ![-1/2, 1/2, 1/12, 1/24]

/-- z(x²)：面行 (−1/3, 2/3)；m(α=1)=∫x²(x−1/2)=1/12，m(α=2)=∫x²(x−1/2)²=1/30。 -/
def z2 : Fin 4 → ℚ := ![-1/3, 2/3, 1/12, 1/30]

/-- (W z)_j 的 Fin 4 点积展开（等价 `∑ a : Fin 4, W j a * z a`，见 `wApp_eq_sum`）。 -/
def wApp (W : Fin 4 → Fin 4 → ℚ) (z : Fin 4 → ℚ) (j : Fin 4) : ℚ :=
  W j 0 * z 0 + W j 1 * z 1 + W j 2 * z 2 + W j 3 * z 3

lemma wApp_eq_sum (W : Fin 4 → Fin 4 → ℚ) (z : Fin 4 → ℚ) (j : Fin 4) :
    wApp W z j = ∑ a : Fin 4, W j a * z a := by
  rw [Fin.sum_univ_four]
  rfl

/-! ## 强制行组 R_b（R_b1 均值残差行 + R_b2 矩行），逐行显式

R_b1(K0,p)：∑_f Df[f][0]·(W z_p)_f = −λ h Δp；本 patch 两面皆边界面、Df[f][0] = −1
（面法向指出胞），故 LHS = −(W z_p)_0 − (W z_p)_1；RHS = (0, 0, −2)。
R_b2(K0,m_j,p)：(W z_p)_{2+j} = ℓ_{m_j}(p) = (−λΔp)·h^{-j}∫(x−x_K)^j dx；
RHS 矩 m0 行全 0、m1 行 = (0, 0, −1/6)。 -/

structure RowSys (W : Fin 4 → Fin 4 → ℚ) : Prop where
  /-- Rb1(K0,p0) -/
  rb1_p0 : -(wApp W z0 0) - (wApp W z0 1) = 0
  /-- Rb1(K0,p1) -/
  rb1_p1 : -(wApp W z1 0) - (wApp W z1 1) = 0
  /-- Rb1(K0,p2) -/
  rb1_p2 : -(wApp W z2 0) - (wApp W z2 1) = -2
  /-- Rb2(K0,m0,p0) -/
  rb2_m0_p0 : wApp W z0 2 = 0
  /-- Rb2(K0,m0,p1) -/
  rb2_m0_p1 : wApp W z1 2 = 0
  /-- Rb2(K0,m0,p2) -/
  rb2_m0_p2 : wApp W z2 2 = 0
  /-- Rb2(K0,m1,p0) -/
  rb2_m1_p0 : wApp W z0 3 = 0
  /-- Rb2(K0,m1,p1) -/
  rb2_m1_p1 : wApp W z1 3 = 0
  /-- Rb2(K0,m1,p2) -/
  rb2_m1_p2 : wApp W z2 3 = -1/6

/-! ## Farkas 组合恒等式（对称 W 下 LHS ≡ 0） -/

/-- 2·Rb1(p0) + 1/10·Rb2(m1,p0) − Rb2(m1,p1) + Rb2(m1,p2) 的 LHS 在 W = Wᵀ 下恒为 0。
逐系数消去：W[f0,m1] −1/6+1/2−1/3、W[f1,m1] −1/6−1/2+2/3、W[m1,m0] −1/12+1/12、
W[m1,m1] 1/120−5/120+4/120。 -/
lemma combo_zero (W : Fin 4 → Fin 4 → ℚ) (hsym : ∀ a b : Fin 4, W a b = W b a) :
    (2:ℚ) * (-(wApp W z0 0) - (wApp W z0 1))
      + (1/10) * wApp W z0 3 - wApp W z1 3 + wApp W z2 3 = 0 := by
  simp only [wApp, z0, z1, z2]
  rw [hsym 3 0, hsym 3 1]
  norm_num
  ring

/-- Farkas 组合的 RHS = 2·0 + 1/10·0 − 0 + (−1/6) = −1/6 ≠ 0。 -/
lemma combo_rhs : (2:ℚ) * (0:ℚ) + (1/10) * 0 - 0 + (-1/6) = -1/6 := by norm_num

/-! ## 主定理：P3b 强制行组对对称 W 不可行（1D 1 胞，k=2，Dirichlet 双端） -/

/-- **r3g-2 P3b（F4）判死线的机器可查反例**：不存在对称 Gram 矩阵
W : Fin 4 → Fin 4 → ℚ 同时满足九行强制残差/矩行方程。
即「对称 Gram 能量 + 均值行/矩行荷载配对」在声明适用域内（1D 1 胞即域内最小）
不可行；候选的强制行组 R_b Farkas 判死 ⇒ P3 死。 -/
theorem r3g2_p3b_false :
    ¬ ∃ W : Fin 4 → Fin 4 → ℚ, (∀ a b : Fin 4, W a b = W b a) ∧ RowSys W := by
  rintro ⟨W, hsym, h⟩
  have hcombo : (2:ℚ) * (-(wApp W z0 0) - (wApp W z0 1))
      + (1/10) * wApp W z0 3 - wApp W z1 3 + wApp W z2 3
      = (2:ℚ) * (0:ℚ) + (1/10) * 0 - 0 + (-1/6) := by
    linear_combination 2 * h.rb1_p0 + (1/10) * h.rb2_m1_p0 - h.rb2_m1_p1 + h.rb2_m1_p2
  rw [combo_zero W hsym, combo_rhs] at hcombo
  norm_num at hcombo

#print axioms r3g2_p3b_false

end R3g2.Refute
