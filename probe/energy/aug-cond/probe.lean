/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# probe.lean — 候选 `aug-cond`（增广能量 + 静态凝聚）P1–P4 形式化验证

**候选（spec.md）**：全局未知 = 单元均值 `u_K` + 单值面迹均值 `v_σ`；胞内取约束极小
（静态凝聚，无罚）：

    Ê(u,v) = Σ_K  min_{p ∈ A_K(u,v)}  ½ ∫_K ∇p ᵀ Λ ∇p dx,
    A_K(u,v) = { p ∈ P_r(K) : mean_K p = u_K,  mean_σ p = v_σ ∀σ ⊂ ∂K }.

## 0. 脱离 Lean 的数学论证（规则 1；先论证后动手）

局部问题取**积分归一**的约束（行缩放不改变极小元）：约束泛函
`c_0(p) = ∫_K p`，`c_σ(p) = ∫_σ p`，数据 `b = (u_K·|K|, (v_σ·|σ|)_σ)`；
能量 `E(p) = ½ p ᵀ A p`，`A` = 梯度 Gram（对称、PSD、ker = 常数方向 z）。
KKT/驻值（拉格朗日 `L = E − μ_0(c_0 − b_0) − Σ_σ μ_σ(c_σ − b_σ)`）：

    A p = Cᵀ μ,   C p = b.                                    (EL/KKT)

**P1a（乘子恒等式，δp≡1）**：`z ∈ ker A`（常数场零能量）⇒
`0 = z ᵀ A p = z ᵀ Cᵀ μ = (C z) ᵀ μ = |K|·μ_0 + Σ_σ |σ|·μ_σ`。
即胞平衡：`Σ_σ |σ|·(−μ_σ) = |K|·μ_0 = f_K·|K|`（取 u 方程 `μ_0 = f_K`），
故面通量 `F̂_{K,σ} = −μ_σ`（= −λ_σ/|σ|——**注意 spec §2 字面定标 `−λ_σ/|K|` 有误**，
数值侧 `results.csv` 在不等面积片上已见红；正确通量定标按面归一）。

**P1c（包络，二次型特例）**：约简能量 `Ê(b) = ½ b ᵀ M b`（M 对称：KKT 唯一可解
⇒ Schur 补对称；此处作结构输入），则精确展开
`Ê(b + d) = Ê(b) + (M b) ᵀ d + Ê(d)`——梯度 = 乘子 `μ = M b`（包络定理的二次型特例）。

**P1b（两胞反对称）**：`v_σ` 是两胞共享变量，胞内其余数据固定；把共享面数据记 `x`。
`g(x) = Ê_K(base_K + x·e_σ) + Ê_L(base_L + x·e_σ)`，一阶增量系数
`c = (M_K b_K)_σ + (M_L b_L)_σ = μ^K_σ + μ^L_σ`。面方程（`∂Ê/∂v_σ = 0`）
= `g` 在 x 处无一次项 ⇒ `c = 0` ⇒ `F̂_{K,σ} + F̂_{L,σ} = −μ^K_σ − μ^L_σ = 0`（逐面机器恒等）。

**P2（核刻画）**：`Ê = 0` ⇒ 逐胞 `p_K ᵀ A p_K = 0` ⇒ `p_K = c_K·z`（单胞核 = 常数，
Poincaré 输入）⇒ 数据 `b_K = c_K·(C z)`；共享面 `b_K|_σ = b_L|_σ`、权重 `|σ| ≠ 0`
⇒ `c_K = c_L`；网格连通 ⇒ 全局常数模。**无棋盘模，无需稳定项。**

**P3（复现）——本候选的要害**：spec §6 声称「`(u,v)` 来自全局 `p ∈ P_r` ⇒ `p|_K` 是
`A_K(u,v)` 中的最小元 ⇒ 重构精确」。**「是最小元」为假**：
极小元 = 数据类中的 EL 驻值元（`∃μ, A p = Cᵀ μ`）；一般 `p ∈ P_2` 不驻值。
反例（手证 + `probe.py` 数值双确认）：单位直角三角形 `(0,0),(1,0),(0,1)`，`Λ = I`，
`r = 2`，`p = x²`：数据类极小元是 `q* = (x−y)/3 + (x²+y²)/2` ≠ `p`（‖q*−p‖ ≈ 0.85），
复现残差 `4.75e-4 ≫ 1e-9`（`results.csv: recon-tri-x2` 红）。
**复现恰在 EL 兼容子空间上成立**：`p` 被精确复现 ⟺ `∃μ, A p = Cᵀ μ`
（三角形上 = span{1, x, y, x²+y²}，与数值 `x2py2` 绿、`x2/xy` 红逐场吻合）。
⇒ Lean 侧证充分方向 `p3_reproduction_of_stationary`（驻值 ⇒ 精确复现），
并判「全 P₂ 复现」**反例 A**。另有数值裁决：三网格末段斜率 1.98–2.00 < 2.85 红
⇒ 名义 3 阶主张一并判死（`results.csv: P3-rates`）。

**P4（参数清单）**：空——无罚参数、无稳定化常数；仅 `Λ` 与几何定标（构造属性，
`results.csv: P4-params` 绿；`r=1` 维数墙显式报红已见）。
-/

namespace ProbeAugCond

open Matrix

/-! ## 0. 记号与引理套件（dotProduct/矩阵小引理；坑 3：dotProduct 保持原子，只在引理内展开） -/

lemma dotProduct_comm' {m : ℕ} (v w : Fin m → ℝ) : v ⬝ᵥ w = w ⬝ᵥ v := by
  show ∑ i, v i * w i = ∑ i, w i * v i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dotProduct_add_right {m : ℕ} (v a b : Fin m → ℝ) :
    v ⬝ᵥ (a + b) = v ⬝ᵥ a + v ⬝ᵥ b := by
  simp [dotProduct, mul_add, Finset.sum_add_distrib]

lemma dotProduct_add_left {m : ℕ} (a b v : Fin m → ℝ) :
    (a + b) ⬝ᵥ v = a ⬝ᵥ v + b ⬝ᵥ v := by
  simp [dotProduct, add_mul, Finset.sum_add_distrib]

lemma dotProduct_smul_right {m : ℕ} (v a : Fin m → ℝ) (r : ℝ) :
    v ⬝ᵥ (r • a) = r * (v ⬝ᵥ a) := by
  show ∑ i, v i * (r * a i) = r * (∑ i, v i * a i)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm (v i) r (a i)

lemma dotProduct_smul_left {m : ℕ} (v a : Fin m → ℝ) (r : ℝ) :
    (r • v) ⬝ᵥ a = r * (v ⬝ᵥ a) := by
  rw [dotProduct_comm', dotProduct_comm' v a, dotProduct_smul_right]

lemma dotProduct_zero_left {m : ℕ} (v : Fin m → ℝ) : (0 : Fin m → ℝ) ⬝ᵥ v = 0 := by
  show ∑ i, (0 : ℝ) * v i = 0
  simp

lemma dotProduct_zero_right {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ (0 : Fin m → ℝ) = 0 := by
  rw [dotProduct_comm']; exact dotProduct_zero_left v

/-- 交叉项交换：对称矩阵下 `d ᵀ M b = b ᵀ M d`。 -/
lemma cross_swap {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : Mᵀ = M)
    (b d : Fin m → ℝ) : d ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ d) := by
  calc d ⬝ᵥ (M *ᵥ b) = (d ᵥ* M) ⬝ᵥ b := Matrix.dotProduct_mulVec d M b
    _ = (Mᵀ *ᵥ d) ⬝ᵥ b := by rw [← Matrix.mulVec_transpose M d]
    _ = (M *ᵥ d) ⬝ᵥ b := by rw [hM]
    _ = b ⬝ᵥ (M *ᵥ d) := dotProduct_comm' _ _

/-- `Cᵀ μ` 的对偶作用：`(Cᵀ *ᵥ μ) ⬝ᵥ d = μ ⬝ᵥ (C *ᵥ d)`。 -/
lemma dual_action {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (μ : Fin m → ℝ) (d : Fin n → ℝ) :
    (Cᵀ *ᵥ μ) ⬝ᵥ d = μ ⬝ᵥ (C *ᵥ d) := by
  calc (Cᵀ *ᵥ μ) ⬝ᵥ d = d ⬝ᵥ (Cᵀ *ᵥ μ) := dotProduct_comm' _ _
    _ = (d ᵥ* Cᵀ) ⬝ᵥ μ := Matrix.dotProduct_mulVec d Cᵀ μ
    _ = (C *ᵥ d) ⬝ᵥ μ := by rw [← Matrix.vecMul_transpose C d]
    _ = μ ⬝ᵥ (C *ᵥ d) := dotProduct_comm' _ _

lemma mulVec_sub {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (q p : Fin n → ℝ) :
    C *ᵥ (q - p) = C *ᵥ q - C *ᵥ p := by
  funext i
  show ∑ j, C i j * (q j - p j) = _
  simp [mul_sub, Finset.sum_sub_distrib, Matrix.mulVec_apply_eq_sum]

/-- 单位坐标方向（共享面迹在数据向量中的方向）。 -/
def esingle {m : ℕ} (s : Fin m) : Fin m → ℝ := Pi.single s 1

lemma esingle_dot {m : ℕ} (s : Fin m) (v : Fin m → ℝ) : esingle s ⬝ᵥ v = v s := by
  simp [esingle, dotProduct, Pi.single_apply]

lemma esingle_dot_left {m : ℕ} (s : Fin m) (v : Fin m → ℝ) : v ⬝ᵥ esingle s = v s := by
  rw [dotProduct_comm']; exact esingle_dot s v

lemma data_shift {m : ℕ} (base e : Fin m → ℝ) (x t : ℝ) :
    base + (x + t) • e = (base + x • e) + t • e := by
  funext i
  simp [Pi.add_apply, Pi.smul_apply, add_smul, add_assoc]

/-! ## 1. 约简能量（二次型）与包络 -/

/-- 二倍约简能量 `b ᵀ M b`（避开 1/2 的域运算；`red` 由它归一）。 -/
def twoRed {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) : ℝ :=
  b ⬝ᵥ (M *ᵥ b)

/-- 约简能量 `Ê(b) = ½ b ᵀ M b`（M 对称作结构输入：Gram/Schur 补对称，"Hessian 对称白送"）。 -/
noncomputable def red {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * twoRed M b

lemma twoRed_expand {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : Mᵀ = M)
    (b d : Fin m → ℝ) :
    twoRed M (b + d) = twoRed M b + 2 * ((M *ᵥ b) ⬝ᵥ d) + twoRed M d := by
  unfold twoRed
  rw [mulVec_add, dotProduct_add_right, dotProduct_add_left, dotProduct_add_left]
  rw [cross_swap M hM b d, dotProduct_comm' (M *ᵥ b) d, cross_swap M hM b d]
  ring

lemma twoRed_smul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (e : Fin m → ℝ) (r : ℝ) :
    twoRed M (r • e) = r * r * twoRed M e := by
  unfold twoRed
  rw [Matrix.mulVec_smul, dotProduct_smul_right, dotProduct_smul_left]
  ring

lemma red_smul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (e : Fin m → ℝ) (r : ℝ) :
    red M (r • e) = r * r * red M e := by
  have h := twoRed_smul M e r
  simp only [red, h]
  ring

/-- **P1c（包络，二次型精确形式）**：约简能量沿 `d` 的精确增量分解；
一次项系数 `(M *ᵥ b) ⬝ᵥ d` 即梯度，KKT 约简形 `μ = M *ᵥ b` 下 = 乘子 `μ ⬝ᵥ d`。 -/
theorem p1c_reducedGrad {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : Mᵀ = M)
    (b d : Fin m → ℝ) :
    red M (b + d) = red M b + ((M *ᵥ b) ⬝ᵥ d) + red M d := by
  have h := twoRed_expand M hM b d
  simp only [red, h]
  ring

/-- **P1c（包络 = 乘子）**：若乘子满足 KKT 约简形 `μ = M *ᵥ b`，则
`Ê(b + t·d) = Ê(b) + t·(μ ⬝ᵥ d) + t²·Ê(d)`——梯度恰为乘子。 -/
theorem p1c_envelope {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : Mᵀ = M)
    (b d : Fin m → ℝ) (μ : Fin m → ℝ) (hμ : μ = M *ᵥ b) (t : ℝ) :
    red M (b + t • d) = red M b + t * (μ ⬝ᵥ d) + t * t * red M d := by
  calc red M (b + t • d)
      = red M b + ((M *ᵥ b) ⬝ᵥ (t • d)) + red M (t • d) := p1c_reducedGrad M hM b (t • d)
    _ = red M b + (t * ((M *ᵥ b) ⬝ᵥ d)) + (t * t * red M d) := by
        rw [dotProduct_smul_right, red_smul]
    _ = red M b + t * (μ ⬝ᵥ d) + t * t * red M d := by rw [hμ]

/-! ## 2. P1a — 乘子恒等式与胞平衡（δp ≡ 1） -/

/-- **P1a 核心**：KKT 驻值 + `z ∈ ker A`（常数场零能量）⇒ `(C z) ᵀ μ = 0`。
取 `z` = 常数多项式系数方向、`C z = (|K|, (|σ|)_σ)`（积分归一）即得
`|K|·μ_0 + Σ_σ |σ|·μ_σ = 0`——恒等式 (I) 的干净版本。 -/
theorem p1a_kernelMultiplierIdentity {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (p z : Fin n → ℝ) (μ : Fin m → ℝ)
    (hA : Aᵀ = A) (hKKT : A *ᵥ p = Cᵀ *ᵥ μ) (hz : A *ᵥ z = 0) :
    (C *ᵥ z) ⬝ᵥ μ = 0 := by
  have h1 : (C *ᵥ z) ⬝ᵥ μ = z ⬝ᵥ (Cᵀ *ᵥ μ) := by
    rw [← Matrix.vecMul_transpose C z]
    exact (Matrix.dotProduct_mulVec z Cᵀ μ).symm
  have h2 : z ⬝ᵥ (A *ᵥ p) = (A *ᵥ z) ⬝ᵥ p := by
    rw [Matrix.dotProduct_mulVec z A p, ← Matrix.mulVec_transpose A z, hA]
  rw [h1, ← hKKT, h2, hz]
  exact dotProduct_zero_left p

/-- 求和拆分：`∑ s, g s = g 0 + ∑_{s ≠ 0}, g s`（约束槽 0 = 胞均值/胞积分约束）。 -/
lemma sum_split_zero {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ s : Fin (m + 1), g s = g 0 + ∑ s ∈ (Finset.univ.filter (· ≠ (0 : Fin (m + 1)))), g s := by
  conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not
    (p := (· = (0 : Fin (m + 1)))) (s := Finset.univ) (f := g)]
  have hsingle : ∑ s ∈ (Finset.univ.filter (· = (0 : Fin (m + 1)))), g s = g 0 := by
    refine Finset.sum_eq_single 0 ?_ ?_
    · intro b hmem hbne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact absurd hmem hbne
    · intro h
      exact absurd (by simp : (0 : Fin (m + 1)) ∈ Finset.univ.filter (· = 0)) h
  rw [hsingle]

/-- **P1a 拆分形式**：胞项 = 面项之和的负值。
`w = C *ᵥ z`（权重：积分归一下 `w 0 = |K|`、`w s = |σ_s|`）。 -/
theorem p1a_multiplierBalance {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin (m + 1)) (Fin n) ℝ)
    (p z : Fin n → ℝ) (μ : Fin (m + 1) → ℝ)
    (hA : Aᵀ = A) (hKKT : A *ᵥ p = Cᵀ *ᵥ μ) (hz : A *ᵥ z = 0) :
    (C *ᵥ z) 0 * μ 0
      = -∑ s ∈ (Finset.univ.filter (· ≠ (0 : Fin (m + 1)))), (C *ᵥ z) s * μ s := by
  have hid := p1a_kernelMultiplierIdentity A C p z μ hA hKKT hz
  have hsum : (C *ᵥ z) ⬝ᵥ μ = ∑ s : Fin (m + 1), (C *ᵥ z) s * μ s := rfl
  rw [hsum, sum_split_zero] at hid
  linarith

/-- 面通量定义：`F̂_{K,σ} = −μ_σ`（= 面平均法向通量，解释层；红灯只用恒等式本身）。 -/
def flux {m : ℕ} (μ : Fin (m + 1) → ℝ) (s : Fin (m + 1)) : ℝ := -μ s

/-- **P1a 胞平衡（FV）**：`Σ_σ |σ|·F̂_{K,σ} = f_K·|K|`。
`hsrc` = u 方程 `μ_0 = f_K`（`∂Ê/∂u_K = |K|·μ_0`（P1c 包络）与 `∂Ê/∂u_K = f_K·|K|` 合并）。
**通量定标更正**：`F̂ = −μ_σ` 对应 spec §2 的 `−λ_σ/|σ|`（非字面 `−λ_σ/|K|`；
字面定标在不等面积片上违反两胞反号——`results.csv` 已红）。 -/
theorem p1a_fvBalance {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin (m + 1)) (Fin n) ℝ)
    (p z : Fin n → ℝ) (μ : Fin (m + 1) → ℝ) (f : ℝ)
    (hA : Aᵀ = A) (hKKT : A *ᵥ p = Cᵀ *ᵥ μ) (hz : A *ᵥ z = 0) (hsrc : μ 0 = f) :
    ∑ s ∈ (Finset.univ.filter (· ≠ (0 : Fin (m + 1)))),
        (C *ᵥ z) s * flux μ s
      = f * (C *ᵥ z) 0 := by
  have hbal := p1a_multiplierBalance A C p z μ hA hKKT hz
  have hpw : ∀ s ∈ (Finset.univ.filter (· ≠ (0 : Fin (m + 1)))),
      (C *ᵥ z) s * flux μ s = -((C *ᵥ z) s * μ s) := by
    intro s _
    show (C *ᵥ z) s * (-μ s) = -((C *ᵥ z) s * μ s)
    ring
  have hrew : (∑ s ∈ (Finset.univ.filter (· ≠ (0 : Fin (m + 1)))), (C *ᵥ z) s * flux μ s)
      = -∑ s ∈ (Finset.univ.filter (· ≠ (0 : Fin (m + 1)))), (C *ᵥ z) s * μ s :=
    (Finset.sum_congr rfl hpw).trans
      (Finset.sum_neg_distrib fun x => (C *ᵥ z) x * μ x)
  rw [hrew, ← hsrc]
  linarith

/-! ## 3. P1b — 两胞反对称（共享面变量的驻值 = 链式法则） -/

/-- 单胞约简能量对面数据 `x` 的依赖：`b(x) = base + x·e_σ`（其余面数据冻结在 base）。 -/
noncomputable def cellRed {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (base : Fin m → ℝ) (s : Fin m) (x : ℝ) : ℝ :=
  red M (base + x • esingle s)

/-- 两胞共享面的总约简能量：`g(x) = Ê_K(b_K(x)) + Ê_L(b_L(x))`。 -/
noncomputable def twoCellRed {mK mL : ℕ}
    (MK : Matrix (Fin mK) (Fin mK) ℝ) (baseK : Fin mK → ℝ) (sK : Fin mK)
    (ML : Matrix (Fin mL) (Fin mL) ℝ) (baseL : Fin mL → ℝ) (sL : Fin mL) (x : ℝ) : ℝ :=
  cellRed MK baseK sK x + cellRed ML baseL sL x

/-- 胞内乘子在共享面槽的取值 `μ_σ = (M *ᵥ b)_σ`。 -/
noncomputable def faceMultiplier {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (base : Fin m → ℝ) (s : Fin m) (x : ℝ) : ℝ :=
  (M *ᵥ (base + x • esingle s)) s

lemma cellRed_shift {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (base : Fin m → ℝ) (s : Fin m) (x t : ℝ) :
    cellRed M base s (x + t) = red M (base + x • esingle s + t • esingle s) := by
  unfold cellRed
  rw [data_shift base (esingle s) x t]

/-- 单胞增量分解：`Ê_K(b(x+t)) = Ê_K(b(x)) + t·μ_σ + t²·Ê_K(e_σ)`。 -/
theorem cellRed_increment {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : Mᵀ = M)
    (base : Fin m → ℝ) (s : Fin m) (x t : ℝ) :
    cellRed M base s (x + t)
      = cellRed M base s x + t * faceMultiplier M base s x
          + t * t * red M (esingle s) := by
  rw [cellRed_shift, p1c_reducedGrad M hM (base + x • esingle s) (t • esingle s),
      dotProduct_smul_right, red_smul, esingle_dot_left]
  unfold faceMultiplier cellRed
  ring

/-- **P1b 增量分解（两胞）**：一次项系数 = 两胞乘子之和 `μ^K_σ + μ^L_σ`。 -/
theorem p1b_increment {mK mL : ℕ}
    (MK : Matrix (Fin mK) (Fin mK) ℝ) (hMK : MKᵀ = MK)
    (baseK : Fin mK → ℝ) (sK : Fin mK)
    (ML : Matrix (Fin mL) (Fin mL) ℝ) (hML : MLᵀ = ML)
    (baseL : Fin mL → ℝ) (sL : Fin mL) (x t : ℝ) :
    twoCellRed MK baseK sK ML baseL sL (x + t)
      = twoCellRed MK baseK sK ML baseL sL x
          + t * (faceMultiplier MK baseK sK x + faceMultiplier ML baseL sL x)
          + t * t * (red MK (esingle sK) + red ML (esingle sL)) := by
  unfold twoCellRed
  rw [cellRed_increment MK hMK baseK sK x t, cellRed_increment ML hML baseL sL x t]
  ring

/-- **P1b（两胞反对称）**：共享面变量驻值（总约简能量在 `x` 无一次项）
⇒ 两胞乘子反号 ⇒ 单值面通量 `F̂_K + F̂_L = 0`（逐面机器恒等；全局守恒望远镜免费）。 -/
theorem p1b_twoCellAntisym {mK mL : ℕ}
    (MK : Matrix (Fin mK) (Fin mK) ℝ) (hMK : MKᵀ = MK)
    (baseK : Fin mK → ℝ) (sK : Fin mK)
    (ML : Matrix (Fin mL) (Fin mL) ℝ) (hML : MLᵀ = ML)
    (baseL : Fin mL → ℝ) (sL : Fin mL) (x : ℝ)
    (hstat : ∀ t : ℝ, twoCellRed MK baseK sK ML baseL sL (x + t)
      = twoCellRed MK baseK sK ML baseL sL x
          + t * t * (red MK (esingle sK) + red ML (esingle sL))) :
    -(faceMultiplier MK baseK sK x) + -(faceMultiplier ML baseL sL x) = 0 := by
  have h1 := p1b_increment MK hMK baseK sK ML hML baseL sL x 1
  have h2 := hstat 1
  have hsum : faceMultiplier MK baseK sK x + faceMultiplier ML baseL sL x = 0 := by
    have hd := h1.symm.trans h2
    ring_nf at hd
    linarith
  linarith

/-- P1b 通量形式：`F̂_{K,σ} + F̂_{L,σ} = 0`（`F̂ := −μ_σ`，两胞共用一个数、两个符号）。 -/
theorem p1b_fluxAntisym {mK mL : ℕ}
    (MK : Matrix (Fin mK) (Fin mK) ℝ) (hMK : MKᵀ = MK)
    (baseK : Fin mK → ℝ) (sK : Fin mK)
    (ML : Matrix (Fin mL) (Fin mL) ℝ) (hML : MLᵀ = ML)
    (baseL : Fin mL → ℝ) (sL : Fin mL) (x : ℝ)
    (hstat : ∀ t : ℝ, twoCellRed MK baseK sK ML baseL sL (x + t)
      = twoCellRed MK baseK sK ML baseL sL x
          + t * t * (red MK (esingle sK) + red ML (esingle sL))) :
    (-(faceMultiplier MK baseK sK x)) + (-(faceMultiplier ML baseL sL x)) = 0 :=
  p1b_twoCellAntisym MK hMK baseK sK ML hML baseL sL x hstat

/-! ## 4. P2 — 核刻画 / 条件正定（binder：单胞核 = Poincaré 输入） -/

/-- 胞内能量 `E(p) = ½ p ᵀ A p`。 -/
noncomputable def energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (p ⬝ᵥ (A *ᵥ p))

lemma energy_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    energy A p = 0 ↔ p ⬝ᵥ (A *ᵥ p) = 0 := by
  have h2 : (2 : ℝ)⁻¹ ≠ 0 := by norm_num
  simp [energy, mul_eq_zero, h2]

/-- 常数方向零能量：`z ∈ ker A` ⇒ `E(c·z) = 0`（核中的一支）。 -/
theorem p2_const_zero_energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℝ) (hz : A *ᵥ z = 0) (c : ℝ) :
    energy A (c • z) = 0 := by
  rw [energy_zero_iff, Matrix.mulVec_smul, hz, smul_zero]
  exact dotProduct_zero_right (c • z)

/-- 单胞核（binder，Poincaré 输入）：`E(q) = 0 ⇒ q = c·z`。结论是全局常数化/无棋盘，
与该单胞输入不同层——非假设洗白。 -/
def KernelConst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Prop :=
  ∀ q : Fin n → ℝ, q ⬝ᵥ (A *ᵥ q) = 0 → ∃ c : ℝ, q = c • z

/-- 零能量 ⇒ 该胞是常数模，且数据 = 常数 × 权重（`C z` = 权重向量）。 -/
theorem p2_cell_const_of_zeroEnergy {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (z p : Fin n → ℝ) (hker : KernelConst A z) (hE : energy A p = 0) :
    ∃ c : ℝ, p = c • z ∧ C *ᵥ p = c • (C *ᵥ z) := by
  obtain ⟨c, hc⟩ := hker p (energy_zero_iff A p |>.mp hE)
  refine ⟨c, hc, ?_⟩
  rw [hc, Matrix.mulVec_smul]

/-- 两胞共享面常数一致（无棋盘模的局部形态）：
零能量 + 单值面迹（共享面数据相同）+ 同一面权重相同 + 权重非零 ⇒ `c_K = c_L`。 -/
theorem p2_twoCellRigidity {nK nL mK mL : ℕ}
    (AK : Matrix (Fin nK) (Fin nK) ℝ) (CK : Matrix (Fin mK) (Fin nK) ℝ)
    (zK pK : Fin nK → ℝ)
    (AL : Matrix (Fin nL) (Fin nL) ℝ) (CL : Matrix (Fin mL) (Fin nL) ℝ)
    (zL pL : Fin nL → ℝ)
    (hkerK : KernelConst AK zK) (hkerL : KernelConst AL zL)
    (hEK : energy AK pK = 0) (hEL : energy AL pL = 0)
    (sK : Fin mK) (sL : Fin mL)
    (hshared : (CK *ᵥ pK) sK = (CL *ᵥ pL) sL)
    (hweight : (CK *ᵥ zK) sK = (CL *ᵥ zL) sL)
    (hwne : (CK *ᵥ zK) sK ≠ 0) :
    ∃ c : ℝ, pK = c • zK ∧ pL = c • zL := by
  obtain ⟨cK, hK, hDK⟩ := p2_cell_const_of_zeroEnergy AK CK zK pK hkerK hEK
  obtain ⟨cL, hL, hDL⟩ := p2_cell_const_of_zeroEnergy AL CL zL pL hkerL hEL
  have hKs : (CK *ᵥ pK) sK = cK * (CK *ᵥ zK) sK := by rw [hDK, Pi.smul_apply, smul_eq_mul]
  have hLs : (CL *ᵥ pL) sL = cL * (CL *ᵥ zL) sL := by rw [hDL, Pi.smul_apply, smul_eq_mul]
  have h1 : cK * (CK *ᵥ zK) sK = cL * (CK *ᵥ zK) sK := by
    calc cK * (CK *ᵥ zK) sK = cL * (CL *ᵥ zL) sL := hKs.symm.trans (hshared.trans hLs)
      _ = cL * (CK *ᵥ zK) sK := by rw [hweight]
  have hcancel : (cK - cL) * (CK *ᵥ zK) sK = 0 := by
    rw [sub_mul]
    linarith
  have hc : cK = cL := by
    rw [mul_eq_zero] at hcancel
    cases hcancel with
    | inl h => exact sub_eq_zero.mp h
    | inr h => exact absurd h hwne
  exact ⟨cK, hK, hc ▸ hL⟩

/-- 连通性提升：局部一致 ⇒ 沿 `ReflTransGen` 全局一致。 -/
theorem const_eq_of_transGen {ι : Type*} (r : ι → ι → Prop) (c : ι → ℝ)
    (hstep : ∀ a b, r a b → c a = c b) {a b : ι}
    (hpath : Relation.ReflTransGen r a b) : c a = c b := by
  induction hpath with
  | refl => rfl
  | tail h1 h2 ih => exact ih.trans (hstep _ _ h2)

/-- **P2 主定理（无棋盘模）**：网格连通 + 单胞核 = 常数（binder）+ 零总能量 + 单值面迹
⇒ 全局常数模：`∃ c, ∀ i, p_i = c·z_i`。常数对 h 的一致性（显式 SPD 常数）是 F4 雾区，
以 binder 单列（verdict：binder），不许 h 依赖常数（规则 5）。 -/
theorem p2_noCheckerboard {n m : ℕ} {ι : Type*}
    (A : ι → Matrix (Fin n) (Fin n) ℝ) (C : ι → Matrix (Fin m) (Fin n) ℝ)
    (z : ι → Fin n → ℝ) (p : ι → Fin n → ℝ) (r : ι → ι → Prop)
    (hker : ∀ i, KernelConst (A i) (z i))
    (hE : ∀ i, energy (A i) (p i) = 0)
    (hadj : ∀ a b, r a b → ∃ sA sB : Fin m,
        (C a *ᵥ p a) sA = (C b *ᵥ p b) sB
      ∧ (C a *ᵥ z a) sA = (C b *ᵥ z b) sB
      ∧ (C a *ᵥ z a) sA ≠ 0)
    (hconn : ∀ a b : ι, Relation.ReflTransGen r a b) :
    ∃ c : ℝ, ∀ i : ι, p i = c • z i := by
  have hex : ∀ i : ι, ∃ c : ℝ, p i = c • z i ∧ C i *ᵥ p i = c • (C i *ᵥ z i) :=
    fun i => p2_cell_const_of_zeroEnergy (A i) (C i) (z i) (p i) (hker i) (hE i)
  by_cases hι : Nonempty ι
  · obtain ⟨i0⟩ := hι
    choose c hc using hex
    have hstep : ∀ a b, r a b → c a = c b := by
      intro a b hab
      obtain ⟨sA, sB, hsh, hwt, hwne⟩ := hadj a b hab
      have hKa : (C a *ᵥ p a) sA = c a * (C a *ᵥ z a) sA := by
        rw [(hc a).2, Pi.smul_apply, smul_eq_mul]
      have hKb : (C b *ᵥ p b) sB = c b * (C b *ᵥ z b) sB := by
        rw [(hc b).2, Pi.smul_apply, smul_eq_mul]
      have h1 : c a * (C a *ᵥ z a) sA = c b * (C a *ᵥ z a) sA := by
        calc c a * (C a *ᵥ z a) sA = c b * (C b *ᵥ z b) sB := hKa.symm.trans (hsh.trans hKb)
          _ = c b * (C a *ᵥ z a) sA := by rw [hwt]
      have hcancel : (c a - c b) * (C a *ᵥ z a) sA = 0 := by
        rw [sub_mul]
        linarith
      rw [mul_eq_zero] at hcancel
      cases hcancel with
      | inl h => exact sub_eq_zero.mp h
      | inr h => exact absurd h hwne
    refine ⟨c i0, ?_⟩
    intro i
    have hi := const_eq_of_transGen r c hstep (hconn i0 i)
    rw [(hc i).1, hi]
  · refine ⟨0, ?_⟩
    intro i
    exact absurd (Nonempty.intro i) hι

/-- **P2 去常数模严格正定（条件正定核心形态）**：PSD + 单胞核 = span{z} ⇒
非常数方向能量严格正。`h` 一致的显式 κ 下界（胞 Poincaré–Friedrichs，F4 雾区）
以 binder 记账（verdict：binder），禁止 h 依赖常数（规则 5）。 -/
theorem p2_strictPositivity_mod_constants {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (z p : Fin n → ℝ)
    (hAp : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v))
    (hker : KernelConst A z) (hp : ∀ c : ℝ, p ≠ c • z) :
    0 < p ⬝ᵥ (A *ᵥ p) := by
  by_contra hneg
  rw [not_lt] at hneg
  have hz : p ⬝ᵥ (A *ᵥ p) = 0 := le_antisymm hneg (hAp p)
  obtain ⟨c, hc⟩ := hker p hz
  exact hp c hc

/-! ## 5. P3 — 多项式复现（reproduction） -/

/-- **P3 可证部分（驻值 ⇒ 精确复现）**：若 `p` 在其数据类中 EL 驻值（`A p = Cᵀ μ`），
则 `p` 就是该数据类的能量极小元，且
`E(q) = E(p) + E(q−p)`、`E(q) ≥ E(p)`、等号 ⟺ `q−p ∈ ker A`。 -/
theorem p3_reproduction_of_stationary {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (p q : Fin n → ℝ) (μ : Fin m → ℝ)
    (hA : Aᵀ = A) (hAp : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v))
    (hEL : A *ᵥ p = Cᵀ *ᵥ μ) (hdata : C *ᵥ q = C *ᵥ p) :
    energy A q = energy A p + energy A (q - p)
      ∧ 0 ≤ energy A (q - p)
      ∧ (energy A q = energy A p ↔ (q - p) ⬝ᵥ (A *ᵥ (q - p)) = 0) := by
  have hq : q = p + (q - p) := (add_sub_cancel p q).symm
  have hcross : p ⬝ᵥ (A *ᵥ (q - p)) = 0 := by
    calc p ⬝ᵥ (A *ᵥ (q - p)) = (q - p) ⬝ᵥ (A *ᵥ p) :=
        (cross_swap A hA p (q - p)).symm
      _ = (q - p) ⬝ᵥ (Cᵀ *ᵥ μ) := by rw [← hEL]
      _ = μ ⬝ᵥ (C *ᵥ (q - p)) := by rw [dotProduct_comm', dual_action]
      _ = μ ⬝ᵥ (C *ᵥ q - C *ᵥ p) := by rw [mulVec_sub]
      _ = μ ⬝ᵥ (0 : Fin m → ℝ) := by rw [← hdata, sub_self]
      _ = 0 := dotProduct_zero_right μ
  have hqp : (q - p) ⬝ᵥ (A *ᵥ p) = 0 := (cross_swap A hA p (q - p)).trans hcross
  have hex : q ⬝ᵥ (A *ᵥ q) = p ⬝ᵥ (A *ᵥ p) + (q - p) ⬝ᵥ (A *ᵥ (q - p)) := by
    conv_lhs => rw [hq]
    rw [mulVec_add, dotProduct_add_right, dotProduct_add_left, dotProduct_add_left]
    rw [hcross, hqp]
    ring
  have hsplit : energy A q = energy A p + energy A (q - p) := by
    simp only [energy, hex]
    ring
  refine ⟨hsplit, ?_, ?_⟩
  · have hnn := hAp (q - p)
    show (0 : ℝ) ≤ (2 : ℝ)⁻¹ * ((q - p) ⬝ᵥ (A *ᵥ (q - p)))
    exact mul_nonneg (by norm_num) hnn
  · constructor
    · intro heq
      have hz : energy A (q - p) = 0 := by linarith
      exact energy_zero_iff A (q - p) |>.mp hz
    · intro hqz
      have hz : energy A (q - p) = 0 := energy_zero_iff A (q - p) |>.mpr hqz
      linarith

/-- **P3 常数复现**（P2 半边）：常数场能量 0 最小，任何可行元能量 ≥ 0
（`hdata` 甚至不需要：最小性对全空间成立）。 -/
theorem p3_constant_reproduction {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (hz : A *ᵥ z = 0) (hAp : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v))
    (c : ℝ) (q : Fin n → ℝ) (_hdata : C *ᵥ q = C *ᵥ (c • z)) :
    energy A (c • z) ≤ energy A q := by
  rw [p2_const_zero_energy A z hz c]
  have hnn := hAp q
  show (0 : ℝ) ≤ (2 : ℝ)⁻¹ * (q ⬝ᵥ (A *ᵥ q))
  exact mul_nonneg (by norm_num) hnn

/-!
## 5b. P3 反例（A）——「全 P_r 复现」判死（已由证反代理正式造反例，见 `refute.lean`）

spec §6 的「`p|_K` 是最小元 ⇒ 重构精确」为假。最小反例方向（已手证 + `probe.py`
数值双确认，见 `results.csv`）：

* 胞 = 单位直角三角形 `(0,0),(1,0),(0,1)`（`|K| = 1/2`），`Λ = I`，`r = 2`，
  基 `1, x, y, x², xy, y²`；约束 = 胞均值 + 3 面均值（积分归一）。
* 取全局 `p = x²`。数据类 `A_K(u,v)` 的能量极小元（KKT 解）为
  `q* = (x−y)/3 + (x²+y²)/2` ≠ `p`（系数 `(0, 1/3, −1/3, 1/2, 0, 1/2)` vs `(0,0,0,1,0,0)`）。
* 等价刻画：`p` 被精确复现 ⟺ `p` 在其数据类中 EL 驻值（`∃μ, A p = Cᵀ μ`，
  即 `p3_reproduction_of_stationary` 的前提）；该三角形上可复现子空间 =
  `span{1, x, y, x²+y²}`（维数 4 = 约束数），全 `P₂`（维 6）不成立。
* 数值红灯（独立通道）：`recon-tri-x2 = 4.75e-4 ≫ 1e-9`（红）；`x2/xy/x2my2` 红、
  `x2py2` 绿，逐场吻合 EL 兼容判据；quad 上 `xy/x²y/xy²/x²y²` 红、`x²/y²` 绿，同理。
* 连带：三网格末段斜率 1.98–2.00 < 2.85（`P3-rates` 红）⇒ 名义 3 阶主张一并判死。
-/

/-! ## 6. P4 — 参数清单（构造属性，非定理）

无罚参数、无稳定化常数；`Λ` 与几何（`|K|,|σ|`、精确矩）只做定标。
局部 QP 求解是确定性线性代数，不引入自由常数（`results.csv: P4-params` 参数清单 = []；
`r=1` 维数墙显式报红已见）。维数墙良定条件 `dim P_r ≥ 1 + n_K`（tri r=2: 6 ≥ 4 ✓，
quad Q2: 9 ≥ 5 ✓）为构造层断言，数值侧 `sigma_min` 形状正则下界 5.8e-2 绿。 -/

/-! ## 7. 公理审计（仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeAugCond.p1a_kernelMultiplierIdentity
#print axioms ProbeAugCond.p1a_multiplierBalance
#print axioms ProbeAugCond.p1a_fvBalance
#print axioms ProbeAugCond.p1c_reducedGrad
#print axioms ProbeAugCond.p1c_envelope
#print axioms ProbeAugCond.p1b_twoCellAntisym
#print axioms ProbeAugCond.p1b_fluxAntisym
#print axioms ProbeAugCond.p2_const_zero_energy
#print axioms ProbeAugCond.p2_cell_const_of_zeroEnergy
#print axioms ProbeAugCond.p2_twoCellRigidity
#print axioms ProbeAugCond.const_eq_of_transGen
#print axioms ProbeAugCond.p2_noCheckerboard
#print axioms ProbeAugCond.p2_strictPositivity_mod_constants
#print axioms ProbeAugCond.p3_reproduction_of_stationary
#print axioms ProbeAugCond.p3_constant_reproduction

end ProbeAugCond
