import Mathlib

set_option maxHeartbeats 800000

/-!
# ring-hi1 证反：均值约束反解退化（P3-reproduction 门死亡条件触发）

**被证否的候选主张**（`probe/energy/ring-hi1/spec.md` §1 与 §8.2 死亡条件的反面）：

> 「均值约束 u_K = (1/|K|)∫_K p_K 对 (b_K, 其余 dof) 是仿射的且 **∂u_K/∂b_K ≠ 0**
> ⇒ 可反解 b_K = affine(u_K, …)，全局未知换为 u_K」。

**最小反例（patch = 1 个环三角形，全部 ℚ 数据）**：
T̂ = △(a, b, c)，a=(0,0)（扮演胞心 x_K），b=(1,0)，c=(0,1)。
6 个 P2 点值 (b_K, u_b, u_c, m_ab, m_ac, m_bc)。取「胞心角形模」
p = N_a = λ_a(2λ_a−1)（λ_a = 1−x−y）：b_K = 1，其余 5 个自由度全 0。

精确计算（ℚ 有理算术，无浮点）：

* 三角形单项式矩：∫∫_T̂ 1 = 1/2，∫∫ x = ∫∫ y = 1/6，∫∫ x² = ∫∫ y² = 1/12，∫∫ xy = 1/24；
* ∫∫_T̂ N_a = 1/2 − 3/6 − 3/6 + 2/12 + 4/24 + 2/12 = **0** ⇒ u_K(b_K=1) = 0 = u_K(b_K=0)；
* 一般地（`meanP2_eq_midpoints`）：均值 = (m_ab+m_ac+m_bc)/3 **只依赖三个棱中点值**，
  三个角形（含胞心 b_K）系数恒为 0。

⇒ **∂u_K/∂b_K ≡ 0**（`dmean_db_zero`），均值约束解不出 b_K
（`ring_hi1_p3_mean_backsolve_false`）；spec §8.2 的死亡条件
「∂u_K/∂b_K=0 ⇒ 该胞族死」触发：quad/tri/kerhaw（一切环劈分胞族）死。
（角形函数 ∫_T N_corner = 0 对任意非退化三角形成立——仿射不变；probe.py 已对
quad/tri/五边形胞数值复核 ∂u_K/∂b_K ≈ 1e-16 ≡ 0，见 probe.py P3-reproduction 行。）

**哪门死**：P3-reproduction（spec §8.2 均值反解退化 ⇒ 该胞族死；u_K 变量替换不可执行）。
另 P2-lambda-min 门由数值红灯判死（λ2 ~ h^{+1.9}，与「λ_min ~ h^{-2}」主张相反；
h^{-2} 标度只出现在 λ_max 端）——该结论是数值裁决，固化在 probe.py 红灯回归中（保持报红），
本文件不重复。spec §1「6 点值 ↔ (δ,κ)₆ 仿射双射」的反例另见 probe.lean 的
`spec_affine_bijection_false`（面基量平移不变 ⇒ 非单射），与本反例独立。

**口径**：`triInt` = 参考三角形上的迭代积分（Fubini：= 三角形上的二重积分）；被积函数全为
多项式，逐项精确（无求积误差）。0 `sorry` / `admit` / 自定义 `axiom`；文末 `#print axioms`
仅标准三公理。
-/

namespace RingHi1.Refute

open MeasureTheory

/-! ## 0. 最小反例 patch：参考环三角形（ℚ 顶点）与其精确积分 -/

/-- T̂ = {(x,y) | 0 ≤ x ≤ 1, 0 ≤ y ≤ 1−x} 上的精确积分（迭代积分；Fubini = ∫∫_T̂）。
顶点 a=(0,0)、b=(1,0)、c=(0,1)（ℚ），|T̂| = 1/2。 -/
noncomputable def triInt (f : ℝ → ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1 - x), f x y

/-- 单元平均 u = (1/|T̂|)∫_T̂，|T̂| = 1/2 ⇒ 平均 = 2 × 积分 -/
noncomputable def meanT (f : ℝ → ℝ → ℝ) : ℝ := 2 * triInt f

/-! ## 1. 积分引擎：内层 y-积分（二次）与外层 x-积分（三次） -/

/-- 内层：∫_0^{1−x} (c0 + c1·y + c2·y²) dy（c0,c1,c2 可含 x） -/
theorem inner_quad (x c0 c1 c2 : ℝ) :
    ∫ y in (0:ℝ)..(1 - x), c0 + c1 * y + c2 * y ^ 2
      = c0 * (1 - x) + c1 * (1 - x) ^ 2 / 2 + c2 * (1 - x) ^ 3 / 3 := by
  have hs : ∀ y : ℝ, c0 + c1 * y + c2 * y ^ 2 = c0 + (c1 * y ^ 1 + c2 * y ^ 2) := by
    intro y; ring
  simp only [hs]
  have hf : IntervalIntegrable (fun _ : ℝ => c0) volume 0 (1 - x) := intervalIntegrable_const
  have hg : IntervalIntegrable (fun y : ℝ => c1 * y ^ 1 + c2 * y ^ 2) volume 0 (1 - x) := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [intervalIntegral.integral_add hf hg]
  have hm : IntervalIntegrable (fun y : ℝ => c1 * y ^ 1) volume 0 (1 - x) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hq : IntervalIntegrable (fun y : ℝ => c2 * y ^ 2) volume 0 (1 - x) := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [intervalIntegral.integral_add hm hq, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow, sub_zero, smul_eq_mul]
  ring

/-- 外层：∫_0^1 (a0 + a1·x + a2·x² + a3·x³) dx -/
theorem outer_cubic (a0 a1 a2 a3 : ℝ) :
    ∫ x in (0:ℝ)..1, a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3
      = a0 + a1 / 2 + a2 / 3 + a3 / 4 := by
  have hs : ∀ x : ℝ, a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3
      = a0 + (a1 * x ^ 1 + (a2 * x ^ 2 + a3 * x ^ 3)) := by
    intro x; ring
  simp only [hs]
  have hf : IntervalIntegrable (fun x : ℝ => a0) volume 0 1 := intervalIntegrable_const
  have hg : IntervalIntegrable (fun x : ℝ => a1 * x ^ 1 + (a2 * x ^ 2 + a3 * x ^ 3)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [intervalIntegral.integral_add hf hg]
  have hm : IntervalIntegrable (fun x : ℝ => a1 * x ^ 1) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hq : IntervalIntegrable (fun x : ℝ => a2 * x ^ 2 + a3 * x ^ 3) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [intervalIntegral.integral_add hm hq]
  have hm2 : IntervalIntegrable (fun x : ℝ => a2 * x ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hq2 : IntervalIntegrable (fun x : ℝ => a3 * x ^ 3) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [intervalIntegral.integral_add hm2 hq2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow, sub_zero, smul_eq_mul]
  ring

/-- 参考三角形上一般二次多项式的精确积分（6 个单项式矩的统一来源）：
∫∫_T̂ (c + lx·x + ly·y + qx·x² + qxy·xy + qy·y²)
  = c/2 + (lx+ly)/6 + (qx+qy)/12 + qxy/24。 -/
theorem triInt_quad (c lx ly qx qxy qy : ℝ) :
    triInt (fun x y => c + lx * x + ly * y + qx * x ^ 2 + qxy * (x * y) + qy * y ^ 2)
      = c / 2 + (lx + ly) / 6 + (qx + qy) / 12 + qxy / 24 := by
  unfold triInt
  have hp : ∀ x y : ℝ,
      c + lx * x + ly * y + qx * x ^ 2 + qxy * (x * y) + qy * y ^ 2
        = (c + lx * x + qx * x ^ 2) + (ly + qxy * x) * y + qy * y ^ 2 := by
    intro x y; ring
  simp only [hp]
  simp only [inner_quad]
  have hq : ∀ x : ℝ,
      (c + lx * x + qx * x ^ 2) * (1 - x) + (ly + qxy * x) * (1 - x) ^ 2 / 2
          + qy * (1 - x) ^ 3 / 3
        = (c + ly / 2 + qy / 3)
            + (lx - c - ly + qxy / 2 - qy) * x
            + (qx - lx + ly / 2 - qxy + qy) * x ^ 2
            + (-qx + qxy / 2 - qy / 3) * x ^ 3 := by
    intro x; ring
  simp only [hq]
  simp only [outer_cubic]
  ring

/-! ## 2. 六个 P2 形函数（ℚ 顶点 a=(0,0), b=(1,0), c=(0,1)；λ_a = 1−x−y, λ_b = x, λ_c = y） -/

/-- 胞心角形函数 N_a = λ_a(2λ_a−1)；a=(0,0) 扮演胞心 x_K，b_K = p(a) -/
def corner_a (x y : ℝ) : ℝ := (1 - x - y) * (2 * (1 - x - y) - 1)
def corner_b (x y : ℝ) : ℝ := x * (2 * x - 1)
def corner_c (x y : ℝ) : ℝ := y * (2 * y - 1)
/-- 棱 ab 中点角形函数 4λ_aλ_b -/
def mid_ab (x y : ℝ) : ℝ := 4 * x * (1 - x - y)
/-- 棱 ac 中点角形函数 4λ_aλ_c -/
def mid_ac (x y : ℝ) : ℝ := 4 * y * (1 - x - y)
/-- 棱 bc 中点角形函数 4λ_bλ_c -/
def mid_bc (x y : ℝ) : ℝ := 4 * x * y

/-! ### 节点值自检（确系 P2 形函数；norm_num 精确求值） -/

example : corner_a 0 0 = 1 := by norm_num [corner_a]
example : corner_a 1 0 = 0 := by norm_num [corner_a]
example : corner_a (1 / 2 : ℝ) 0 = 0 := by norm_num [corner_a]
example : corner_b 1 0 = 1 := by norm_num [corner_b]
example : corner_c 0 1 = 1 := by norm_num [corner_c]
example : mid_ab (1 / 2 : ℝ) 0 = 1 := by norm_num [mid_ab]
example : mid_ab 0 0 = 0 := by norm_num [mid_ab]
example : mid_ac 0 (1 / 2 : ℝ) = 1 := by norm_num [mid_ac]
example : mid_bc (1 / 2 : ℝ) (1 / 2 : ℝ) = 1 := by norm_num [mid_bc]

/-! ## 3. 形函数均值：三个角形全 0（含胞心 b_K），三个棱中点全 1/3 -/

theorem meanT_corner_a : meanT (fun x y => corner_a x y) = 0 := by
  have hp : ∀ x y : ℝ, corner_a x y
      = 1 + (-3) * x + (-3) * y + 2 * x ^ 2 + 4 * (x * y) + 2 * y ^ 2 := by
    intro x y; simp only [corner_a]; ring
  unfold meanT
  simp only [hp, triInt_quad]
  norm_num

theorem meanT_corner_b : meanT (fun x y => corner_b x y) = 0 := by
  have hp : ∀ x y : ℝ, corner_b x y
      = 0 + (-1) * x + 0 * y + 2 * x ^ 2 + 0 * (x * y) + 0 * y ^ 2 := by
    intro x y; simp only [corner_b]; ring
  unfold meanT
  simp only [hp, triInt_quad]
  norm_num

theorem meanT_corner_c : meanT (fun x y => corner_c x y) = 0 := by
  have hp : ∀ x y : ℝ, corner_c x y
      = 0 + 0 * x + (-1) * y + 0 * x ^ 2 + 0 * (x * y) + 2 * y ^ 2 := by
    intro x y; simp only [corner_c]; ring
  unfold meanT
  simp only [hp, triInt_quad]
  norm_num

theorem meanT_mid_ab : meanT (fun x y => mid_ab x y) = 1 / 3 := by
  have hp : ∀ x y : ℝ, mid_ab x y
      = 0 + 4 * x + 0 * y + (-4) * x ^ 2 + (-4) * (x * y) + 0 * y ^ 2 := by
    intro x y; simp only [mid_ab]; ring
  unfold meanT
  simp only [hp, triInt_quad]
  norm_num

theorem meanT_mid_ac : meanT (fun x y => mid_ac x y) = 1 / 3 := by
  have hp : ∀ x y : ℝ, mid_ac x y
      = 0 + 0 * x + 4 * y + 0 * x ^ 2 + (-4) * (x * y) + (-4) * y ^ 2 := by
    intro x y; simp only [mid_ac]; ring
  unfold meanT
  simp only [hp, triInt_quad]
  norm_num

theorem meanT_mid_bc : meanT (fun x y => mid_bc x y) = 1 / 3 := by
  have hp : ∀ x y : ℝ, mid_bc x y
      = 0 + 0 * x + 0 * y + 0 * x ^ 2 + 4 * (x * y) + 0 * y ^ 2 := by
    intro x y; simp only [mid_bc]; ring
  unfold meanT
  simp only [hp, triInt_quad]
  norm_num

/-! ## 4. P2 场的单元均值：只看三个棱中点值 -/

/-- P2 插值场：6 点值 v = (b_K, u_b, u_c, m_ab, m_ac, m_bc)（下标 0..5）↦ p_T -/
def p2 (v : ℕ → ℝ) (x y : ℝ) : ℝ :=
  v 0 * corner_a x y + v 1 * corner_b x y + v 2 * corner_c x y
    + v 3 * mid_ab x y + v 4 * mid_ac x y + v 5 * mid_bc x y

/-- T̂ 上的单元平均 u_K（最小 patch = 单个环三角形） -/
noncomputable def meanP2 (v : ℕ → ℝ) : ℝ := meanT (fun x y => p2 v x y)

/-- **核心恒等式**：均值 = (m_ab + m_ac + m_bc)/3，三个角值（含胞心 b_K）系数恒为 0。 -/
theorem meanP2_eq_midpoints (v : ℕ → ℝ) : meanP2 v = (v 3 + v 4 + v 5) / 3 := by
  have hp : ∀ x y : ℝ, p2 v x y
      = (v 0) + (-3 * v 0 - v 1 + 4 * v 3) * x + (-3 * v 0 - v 2 + 4 * v 4) * y
          + (2 * v 0 + 2 * v 1 - 4 * v 3) * x ^ 2
          + (4 * v 0 - 4 * v 3 - 4 * v 4 + 4 * v 5) * (x * y)
          + (2 * v 0 + 2 * v 2 - 4 * v 4) * y ^ 2 := by
    intro x y
    simp only [p2, corner_a, corner_b, corner_c, mid_ab, mid_ac, mid_bc]
    ring
  unfold meanP2 meanT
  simp only [hp, triInt_quad]
  ring

/-! ## 5. 反解变量替换：dof 向量 b_K 与其余 dof -/

/-- 自由度向量：下标 0 = 胞心值 b_K，下标 i+1 = 其余 dof r i
（1..5 = u_b, u_c, m_ab, m_ac, m_bc） -/
def dof (b : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => b
  | n + 1 => r (n + 1)

theorem meanP2_dof (b : ℝ) (r : ℕ → ℝ) : meanP2 (dof b r) = (r 3 + r 4 + r 5) / 3 := by
  rw [meanP2_eq_midpoints]
  simp [dof]

/-- u_K 与 b_K 无关（对任意其余 dof）——反解退化的函数形式 -/
theorem meanP2_independent_of_b (b b' : ℝ) (r : ℕ → ℝ) :
    meanP2 (dof b r) = meanP2 (dof b' r) := by
  rw [meanP2_dof, meanP2_dof]

/-- **∂u_K/∂b_K = 0**（字面导数形式：均值对胞心值的导数恒为零） -/
theorem dmean_db_zero (r : ℕ → ℝ) (x : ℝ) :
    deriv (fun b : ℝ => meanP2 (dof b r)) x = 0 := by
  have key : (fun b : ℝ => meanP2 (dof b r)) = fun _ => meanP2 (dof 0 r) := by
    funext b
    exact meanP2_independent_of_b b 0 r
  rw [key]
  exact deriv_const _ _

/-! ## 6. 证反主定理：均值约束反解 b_K 不可能 -/

/-- **最小反例（显式数据）**：胞心角形模（b_K = 1，其余 5 个 dof 全 0）与零场
（b_K = 0，其余 0）的单元均值同为 0：u_K 看不见 b_K。 -/
theorem ring_hi1_counterexample_data :
    meanP2 (dof (1:ℝ) 0) = 0 ∧ meanP2 (dof (0:ℝ) 0) = 0 ∧ (1:ℝ) ≠ 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [meanP2_dof]; norm_num
  · rw [meanP2_dof]; norm_num

/-- **证反主定理**：候选 spec §1「∂u_K/∂b_K ≠ 0 ⇒ 可反解 b_K = affine(u_K, 其余 dof)」为假。
不存在任何反解映射 recover : u_K → 其余 dof → b_K 能对所有 b_K 复原 b_K——
因为 u_K 与 b_K 无关（同一 u_K 对应两个不同的 b_K）。P3-reproduction 门的死亡条件
「∂u_K/∂b_K = 0 ⇒ 该胞族死」由此机器可查地触发。 -/
theorem ring_hi1_p3_mean_backsolve_false :
    ¬ ∃ recover : ℝ → (ℕ → ℝ) → ℝ,
      ∀ (b : ℝ) (r : ℕ → ℝ), recover (meanP2 (dof b r)) r = b := by
  rintro ⟨recover, h⟩
  have e0 : recover (meanP2 (dof (0:ℝ) 0)) 0 = 0 := h 0 0
  have e1 : recover (meanP2 (dof (1:ℝ) 0)) 0 = 1 := h 1 0
  rw [meanP2_independent_of_b 0 1 0] at e0
  linarith

/-! ## 7. 公理审计：仅标准三公理 -/

#print axioms inner_quad
#print axioms outer_cubic
#print axioms triInt_quad
#print axioms meanT_corner_a
#print axioms meanP2_eq_midpoints
#print axioms dmean_db_zero
#print axioms ring_hi1_counterexample_data
#print axioms ring_hi1_p3_mean_backsolve_false

end RingHi1.Refute
