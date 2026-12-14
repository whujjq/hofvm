/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# refute.lean — 候选 `hdg-schur` 证反：spec 字面包络恒等式（fluxRule M2）最小反例

被证否的 spec 字面命题（spec.md `energy` + `fluxRule`，逐字口径）：

> 精确静态凝聚 `Ê(λ) = ∑_K min_{(q_K,w_K) s.t. 局部块} E_K(q_K,w_K;λ)`（凸二次的精确最小
> （闭式局部解），不是投影）……由包络定理，`∂Ê/∂λ_σ = ∑_{K∋σ} τ_σ(w_K−λ_σ)` 的面矩。

即 spec 的字面配对：**局部块 = 混 saddle 型 eq1-eq2**（`q_K = Λ∇w_K` 弱式 + div 匹配，
**不含任何 τ 项**）配 **增广能量 E_K（显示式凸二次）**（含罚项 `½∑τ∫(w−λ)²`、
**缺 `(w,div q)` 耦合**）。该配对下局部块解不是 E_K 的驻值点（∇ₓE ≠ 0），
包络恒等式必带缺陷项 `∇ₓEᵀδ`（probe.lean `p1_expansion_general` 已显式给出该缺陷项，
并预告「包络恒等式 ⟺ 局部点是 E 的驻值点」）——本文件把这个死点做成机器可查反例。

**反例（最小网格 = 单胞，显式 ℚ）**：1D 影子 `K = [0,1]`，`d = 1`、`Λ = f = 1`、
`τ = 1`（恰是 spec parameters 自己的几何定标 `(n̂·Λn̂)/|σ|`，影子中 `|σ| = 1`，无自由倍数）、
面迹 `λ = (l0, l1)`（x = 0 / x = 1 两面）、局部空间 = 最低阶 RT 配对（雾区 M1 实现分支）：
`q ∈ P_1 = RT_0(K)`、`w ∈ P_0(K)`、div 测试 `v ∈ P_0`（`div P_1 = P_0` 精确匹配）。
在 `λ⁰ = (0,0)` 上：

* 块闭式解（唯一）：`q*(x) = x − 1/2`、`w* ≡ 1/12`；
* ∇ₓE 在块解 ≠ 0（`δq = x` 方向一次系数 = 1/12；`δw` 方向 = −5/6）——
  块解甚至不是 E_K 的局部极小（把 w0 移到 1/2 严格降能量）；
* spec 字面 `τ(w*−λ_σ)` = **1/12**，而 `∂Ê/∂λ_σ` 的真值 = **−1/2**（差 −7/12 = 缺陷项）；
  主定理证：不存在对称 S 使字面包络展开 `Ê(λ⁰+d) = Ê(λ⁰) + (Στ(w*−λ⁰))ᵀd + ½dᵀSd` 成立。

**门禁判定**：P1 死（M2 面方程/包络恒等式位，「F = ∂E/∂u」链条断）；P2 字面「对称/半正定
白送」随之死（方案矩阵 ≠ 能量 Hessian，数值侧已实测非对称 5.3e-3）；P3-rates 另死于
τ 几何定标损阶（数值红灯，probe.py 保持报红）；复现（P3 前半）与 P4 活。
失败分类 = A（命题假：块解 ≠ E 驻值点，min ≠ 投影 ≠ 驻值点的配对错误）。
修补方向见文件尾注。
-/

namespace ProbeHdgSchurRefute

/-! ## 0. 最小反例数据（1D 单胞影子 K = [0,1]，显式 ℚ）

记 `q(x) = q0 + q1 x`、`r(x) = r0 + r1 x`（P_1）、`w ≡ w0`（P_0）、`λ = (l0, l1)`。
影子口径积分：`(q,r)_K = q0 r0 + (q0 r1 + q1 r0)/2 + q1 r1/3`，
`(w, div r)_K = w0 · r1`（div r = r1），`⟨λ, r·n⟩_∂K = l1·r(1) − l0·r(0)`（n(1)=+1、n(0)=−1）。 -/

/-- 局部块第一方程残差（spec 字面 eq1：`(Λ⁻¹q,r)_K = (w,div r)_K − ⟨λ,r·n⟩_∂K`）。 -/
noncomputable def eq1Res (q0 q1 w0 l0 l1 r0 r1 : ℝ) : ℝ :=
  (q0 * r0 + (q0 * r1 + q1 * r0) / 2 + q1 * r1 / 3)
    - (w0 * r1 - (l1 * (r0 + r1) - l0 * r0))

/-- div 匹配方程残差（spec 字面 eq2：`(div q,v)_K = (f,v)_K`，v ≡ v0 ∈ P_0，f ≡ 1）。 -/
def eq2Res (q1 v0 : ℝ) : ℝ := q1 * v0 - v0

/-- 块闭式解的 q0 系数：`q0 = l0 − l1 − 1/2`。 -/
noncomputable def q0sol (l0 l1 : ℝ) : ℝ := l0 - l1 - 1 / 2

/-- 块闭式解的 w 值：`w0 = (l0+l1)/2 + 1/12`。 -/
noncomputable def w0sol (l0 l1 : ℝ) : ℝ := (l0 + l1) / 2 + 1 / 12

/-- 增广能量 E_K（spec 显示式；Λ = f = τ = 1，w 常数 ⇒ 两面 w|σ = w0）：
`½∫_K q² + ½[(w0−l0)² + (w0−l1)²] − ∫_K w`，其中 `∫_K q² = q0² + q0 q1 + q1²/3`、`∫_K w = w0`。 -/
noncomputable def energy (q0 q1 w0 l0 l1 : ℝ) : ℝ :=
  (2:ℝ)⁻¹ * (q0 ^ 2 + q0 * q1 + q1 ^ 2 / 3)
    + (2:ℝ)⁻¹ * ((w0 - l0) ^ 2 + (w0 - l1) ^ 2) - w0

/-- 凝聚能量 Ê（字面「min s.t. 局部块」；块唯一解 ⇒ 值函数 = 能量在闭式局部解取值）。 -/
noncomputable def ehat (l0 l1 : ℝ) : ℝ := energy (q0sol l0 l1) 1 (w0sol l0 l1) l0 l1

/-- 罚权重 τ = (n̂·Λn̂)/|σ| = 1（影子中 |σ| = 1、Λ = 1；spec parameters 的几何定标本身，
无自由倍数——P4 在本实例合法）。 -/
def tau : ℝ := 1

/-- 单项式矩：`∫₀¹ x^m dx = 1/(m+1)`。 -/
lemma int_pow_moment (m : ℕ) : ∫ x in (0:ℝ)..1, x ^ m = (((m + 1 : ℕ) : ℝ)⁻¹) := by
  rw [integral_pow]
  have hz : (0:ℝ) ^ (m + 1) = 0 := zero_pow (by positivity)
  rw [one_pow, hz, sub_zero, one_div, Nat.cast_succ]

/-- 一阶矩：`∫₀¹ x dx = 1/2`。 -/
lemma int_id : ∫ x in (0:ℝ)..1, x = (2:ℝ)⁻¹ := by
  have h : (fun x : ℝ => x) = fun x => x ^ 1 := by
    funext x
    exact (pow_one x).symm
  rw [h, int_pow_moment 1]
  norm_num

/-! ## 1. 积分口径接地（真实区间积分 = 影子闭式） -/

/-- `∫_0^1 (a + b x + c x²) dx = a + b/2 + c/3`。 -/
lemma integral_poly2 (a b c : ℝ) :
    ∫ x in (0:ℝ)..1, (a + b * x + c * x ^ 2) = a + b / 2 + c / 3 := by
  have ha : IntervalIntegrable (fun _ : ℝ => a) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hb : IntervalIntegrable (fun x : ℝ => b * x) MeasureTheory.volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hc : IntervalIntegrable (fun x : ℝ => c * x ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  have hab : IntervalIntegrable (fun x : ℝ => a + b * x) MeasureTheory.volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hab hc, intervalIntegral.integral_add ha hb]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_id, int_pow_moment 2]
  norm_num
  ring

/-- `∫_K q²` 的精确值（接地）。 -/
lemma integral_q2 (q0 q1 : ℝ) :
    ∫ x in (0:ℝ)..1, (q0 + q1 * x) ^ 2 = q0 ^ 2 + q0 * q1 + q1 ^ 2 / 3 := by
  have heq : ∀ x : ℝ, (q0 + q1 * x) ^ 2
      = q0 ^ 2 + (2 * q0 * q1) * x + (q1 ^ 2) * x ^ 2 := by
    intro x
    ring
  simp_rw [heq]
  rw [integral_poly2]
  ring

/-- `(q,r)_K` 的精确值（接地）。 -/
lemma integral_qr (q0 q1 r0 r1 : ℝ) :
    ∫ x in (0:ℝ)..1, (q0 + q1 * x) * (r0 + r1 * x)
      = q0 * r0 + (q0 * r1 + q1 * r0) / 2 + q1 * r1 / 3 := by
  have heq : ∀ x : ℝ, (q0 + q1 * x) * (r0 + r1 * x)
      = q0 * r0 + (q0 * r1 + q1 * r0) * x + (q1 * r1) * x ^ 2 := by
    intro x
    ring
  simp_rw [heq]
  rw [integral_poly2]

/-- `eq1Res` 就是 `(q,r)_K − [(w,div r)_K − ⟨λ,r·n⟩_∂K]`（与真实积分一致）。 -/
lemma eq1Res_eq_integral (q0 q1 w0 l0 l1 r0 r1 : ℝ) :
    eq1Res q0 q1 w0 l0 l1 r0 r1
      = (∫ x in (0:ℝ)..1, (q0 + q1 * x) * (r0 + r1 * x))
          - (w0 * r1 - (l1 * (r0 + r1) - l0 * r0)) := by
  rw [integral_qr]
  simp only [eq1Res]

/-! ## 2. 局部块：残差 = 0 且唯一解（字面「闭式局部解」well-defined） -/

/-- 字面 eq1 在闭式局部解上恒满足（任意测试 r0 r1、任意面迹 l0 l1）。 -/
theorem eq1Res_sol_zero (l0 l1 r0 r1 : ℝ) :
    eq1Res (q0sol l0 l1) 1 (w0sol l0 l1) l0 l1 r0 r1 = 0 := by
  simp only [eq1Res, q0sol, w0sol]
  ring

/-- 字面 eq2（div 匹配，v = 1）在闭式局部解上恒满足。 -/
theorem eq2Res_sol_zero (v0 : ℝ) : eq2Res 1 v0 = 0 := by
  simp only [eq2Res]
  ring

/-- 局部块唯一解：字面 eq1（r = 1、r = x 两组测试）+ eq2（v = 1）唯一确定 (q0, q1, w0)。 -/
theorem block_unique (q0 q1 w0 l0 l1 : ℝ)
    (h1 : eq1Res q0 q1 w0 l0 l1 1 0 = 0)
    (h2 : eq1Res q0 q1 w0 l0 l1 0 1 = 0)
    (h3 : eq2Res q1 1 = 0) :
    q0 = q0sol l0 l1 ∧ q1 = 1 ∧ w0 = w0sol l0 l1 := by
  simp only [eq1Res, eq2Res] at h1 h2 h3
  have hq1 : q1 = 1 := by linarith
  have hq0 : q0 = q0sol l0 l1 := by
    have key : q0sol l0 l1 = l0 - l1 - 1 / 2 := rfl
    linarith
  have hw0 : w0 = w0sol l0 l1 := by
    have key : w0sol l0 l1 = (l0 + l1) / 2 + 1 / 12 := rfl
    linarith
  exact ⟨hq0, hq1, hw0⟩

/-! ## 3. 死点一：块解不是 E_K 的驻值点（「min s.t. 局部块」≠ 能量最小） -/

/-- ∇ₓE 在块解的显式值：δq1 方向一次系数 = 1/12、δw0 方向一次系数 = −5/6（均 ≠ 0）。
（δq0 方向一次系数 = 0，故缺陷经 δq1、δw0 两通道外泄。） -/
theorem energy_inc (t : ℝ) :
    energy (q0sol 0 0) (1 + t) (w0sol 0 0) 0 0
        - energy (q0sol 0 0) 1 (w0sol 0 0) 0 0 = (1 / 12:ℝ) * t + (1 / 6:ℝ) * t ^ 2 ∧
    energy (q0sol 0 0) 1 (w0sol 0 0 + t) 0 0
        - energy (q0sol 0 0) 1 (w0sol 0 0) 0 0 = (-(5 / 6:ℝ)) * t + t ^ 2 := by
  simp only [energy, q0sol, w0sol]
  constructor <;> ring

/-- 块解甚至不是 E_K 的局部极小：w0 从 1/12 移到 1/2 严格降能量（−5/144 → −5/24）。 -/
theorem «hdg-schur_p1_not_localmin» :
    energy (q0sol 0 0) 1 (1 / 2) 0 0 < energy (q0sol 0 0) 1 (w0sol 0 0) 0 0 := by
  norm_num [energy, q0sol, w0sol]

/-! ## 4. 死点二（主定理）：spec 字面包络恒等式为假 -/

/-- spec 字面通量矩（fluxRule M2）在 λ⁰ = (0,0) 的值：`τ(w*−λ_σ)`（两面同值）。 -/
noncomputable def claimedGrad : ℝ := tau * (w0sol 0 0 - 0)

theorem claimedGrad_val : claimedGrad = 1 / 12 := by
  norm_num [claimedGrad, tau, w0sol]

/-- 真斜率：`ehat` 沿 e0 的中心差商（二次函数的精确方向斜率）= −t，即 ∂Ê/∂λ₀ = −1/2。 -/
theorem ehat_slope0 (t : ℝ) : ehat t 0 - ehat (-t) 0 = -(t:ℝ) := by
  simp only [ehat, energy, q0sol, w0sol]
  ring

/-- **包络梯度错位（P1，M2）**：spec 字面 `τ(w*−λ)` = 1/12，真斜率 = −1/2（差 −7/12）。
对二次 Ê，中心差商恒等式 ⟺ 梯度恒等式，故字面 `∂Ê/∂λ = Στ(w−λ)` 不成立
（把符号约定反过来（−Στ(w−λ) = −1/12）同样 ≠ −1/2，缺口不是符号问题）。 -/
theorem «hdg-schur_p1_grad_mismatch» :
    ¬ ∀ t : ℝ, ehat t 0 - ehat (-t) 0 = 2 * claimedGrad * t := by
  intro h
  have h1 := h 1
  rw [ehat_slope0, claimedGrad_val] at h1
  norm_num at h1

/-- **主定理（P1 死）——spec 字面包络恒等式最小反例**：
spec 字面配对（saddle 型块 eq1-eq2 + 显示式凸能量 E_K）下，不存在对称 2×2 矩阵 `S`
使字面包络展开 `Ê(λ⁰+d) = Ê(λ⁰) + (Στ(w*−λ⁰))ᵀ d + ½ dᵀ S d` 成立——
即 `Στ(w*−λ)` 不是 `Ê` 在 λ⁰ 的梯度（真梯度 = (−1/2, −1/2)），包络恒等式带缺陷项
`∇ₓEᵀδ`，「由包络定理，∂Ê/∂λ_σ = Στ(w_K−λ_σ)」为假（P1，失败分类 A）。 -/
theorem «hdg-schur_p1_false» :
    ¬ ∃ s00 s01 s10 s11 : ℝ, s01 = s10 ∧
      ∀ d0 d1 : ℝ,
        ehat d0 d1 = ehat 0 0 + (claimedGrad * d0 + claimedGrad * d1)
          + (2:ℝ)⁻¹ * (s00 * d0 ^ 2 + s01 * d0 * d1 + s10 * d1 * d0 + s11 * d1 ^ 2) := by
  rintro ⟨s00, s01, s10, s11, hsym, h⟩
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have h1m := h 1 (-1)
  norm_num [ehat, energy, q0sol, w0sol, claimedGrad, tau] at h10 h01 h11 h1m
  linarith

/-! ## 5. 结构层：n = m = 1 显式 2×2 配对缺陷（verdict 预告形态；不依赖胞几何）

一般单自由度影子：eq1 `μ·q = c·w − b·l`（saddle 交叉项 `(w,div r)`）、eq2 `d·q = f`；
`E(q,w;l) = ½μ q² + ½τ(w−l)² − f w`（显示式）。取 μ = c = b = d = f = τ = 1：
块解 `q* = 1`、`w* = 1+l`，`Ê(l) = ½ + ½·1 − (1+l) = −l`（真斜率 −1），
而字面 `τ(w*−l)` = +1。缺陷结构对任意 (μ,c,b,d,f,τ>0) 同型：只要 eq1 的 `(w,div r)`
耦合非零且 f ≠ 0，块解的 `∂E/∂q = μ q* = μ f/d ≠ 0`，块解即非 E 驻值点——
**任何维、任何胞、任何 k 的实例化都逃不掉**（P_k 全族同死该字面恒等式）。 -/

/-- 2×2 能量。 -/
noncomputable def energy2 (q w l : ℝ) : ℝ := (2:ℝ)⁻¹ * q ^ 2 + (2:ℝ)⁻¹ * (w - l) ^ 2 - w

/-- 2×2 块解的 w 分量：`w* = 1 + l`。 -/
def wstar2 (l : ℝ) : ℝ := 1 + l

/-- 2×2 凝聚能量：`Ê(l) = −l`。 -/
noncomputable def ehat2 (l : ℝ) : ℝ := energy2 1 (wstar2 l) l

theorem ehat2_eq (l : ℝ) : ehat2 l = -l := by
  simp only [ehat2, energy2, wstar2]
  ring

/-- 2×2 块解非 E 驻值点：`∂E/∂q = q* = 1 ≠ 0`（一次系数 = 1）。 -/
theorem energy2_inc_q (t : ℝ) :
    energy2 (1 + t) (wstar2 0) 0 - energy2 1 (wstar2 0) 0 = t + (1 / 2:ℝ) * t ^ 2 := by
  simp only [energy2, wstar2]
  ring

/-- 2×2 包络一次式为假：真斜率 −1，spec 字面 `τ(w*−l)` = +1。 -/
theorem «hdg-schur_p1_false_2x2» :
    ¬ ∀ d : ℝ, ehat2 (0 + d) - ehat2 0 = tau * (wstar2 0 - 0) * d := by
  intro h
  have h1 := h 1
  simp only [ehat2_eq, wstar2, tau] at h1
  norm_num at h1

/-! ## 6. 修补方向（给构造者；不在本文件证）

1. **M2 配对订正（P1/P2 的救法）**：把局部块取为增广能量的**驻值系统**——div 匹配方程补
   面项 `⟨τ(w−λ), v⟩`（即 eq2 变 `(div q,v)_K + Σσ τσ⟨w−λ,v⟩σ = (f,v)_K`）。精确多项式对
   `w*−λ = 0` 使该项消失 ⇒ P3 复现不受影响；该读法下 probe.lean 已证的
   `p1_envelope_exact`/`p1_grad_is_flux`/`p1_schur_symm` 全部成立。
2. **τ 定标（P3-rates 的救法，数值侧）**：`τ_σ = (n̂·Λn̂)/|σ| ∼ Λ/h` 损阶已被 probe.py 实测
   （六配置 L² 斜率≈2 封顶）；τ = |σ| 或 τ = 0 恢复名义阶 k+1。需从一致性（截断）重推
   τ 尺度（罚权不得随 h 发散），再跑 n=8..64 红灯回归。
3. P2 核论证（τ 无关、核=常数）已证且不受影响；「对称白送」措辞须限定在
   能量 Hessian = Schur 补（修正配对后成立），不得直接套用到方案装配矩阵。
-/

end ProbeHdgSchurRefute

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms ProbeHdgSchurRefute.eq1Res_sol_zero
#print axioms ProbeHdgSchurRefute.block_unique
#print axioms ProbeHdgSchurRefute.energy_inc
#print axioms ProbeHdgSchurRefute.«hdg-schur_p1_not_localmin»
#print axioms ProbeHdgSchurRefute.«hdg-schur_p1_grad_mismatch»
#print axioms ProbeHdgSchurRefute.«hdg-schur_p1_false»
#print axioms ProbeHdgSchurRefute.ehat2_eq
#print axioms ProbeHdgSchurRefute.energy2_inc_q
#print axioms ProbeHdgSchurRefute.«hdg-schur_p1_false_2x2»
