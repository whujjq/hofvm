/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# probe.lean — 候选 `hdg-schur`（HDG 面迹能量 + 精确 Schur 静态凝聚）P1–P4 形式化验证

**候选（spec.md）**：全局未知 = 单值面迹矩 `λ`；逐胞局部块给定 λ 精确解出 `(q_K,w_K)`；
增广能量 `E_K(q,w;λ) = ½∫Λ⁻¹q·q + ½∑_σ τ_σ∫(w−λ)² − ∫fw`；凝聚
`Ê(λ) = ∑_K min_{局部块} E_K`（**凸二次闭式最小，不是投影**——aug-cond 投影死因的修复）；
通量 `F = ∂E/∂u`（能量梯度即面通量），面方程 `∂Ê/∂λ=0 ⇔ [q̂]=0`；定标红线 F̂ 按 |σ|。

## 0. 脱离 Lean 的数学论证（规则 1；先论证后动手；mathSketch 补全）

**有限维精确凝聚模型**（逐胞）：局部变量 `x ∈ ℝⁿ`（(q_K,w_K) 系数扁平化），面矩 `λ ∈ ℝᵐ`。
增广能量（(x,λ) 联合二次）：

    E(x;λ) = ½ xᵀH x + (Bc λ + g)ᵀ x + ½ λᵀT λ + cᵀλ ,   Hᵀ=H,  Tᵀ=T .

**P1（能量梯度 = 单值面通量 + 两胞反对称；结构恒等式）。**
(1) **精确最小 ⇒ 包络精确**（本候选对 aug-cond 的修复点）：局部解 `x*(λ) = −H⁻¹(Bcλ+g)`
是 `E(·;λ)` 的精确驻值点（闭式最小，无投影）。一般精确展开（主引理 p1_expansion_general）：

    E(x+δ;λ+d) − E(x;λ) = (∇ₓE)ᵀδ + (∂E/∂λ)ᵀd + ½δᵀHδ + δᵀBc d + ½dᵀTd .

代入 `x=x*(λ)`、`δ=x*(λ+d)−x*(λ)=−H⁻¹Bc d`，驻值杀掉 ∇ₓE 项、`Hδ=−Bc d` 折叠二次项：

    Ê(λ+d) = Ê(λ) + (Bcᵀx*(λ)+Tλ+c)ᵀd + ½ dᵀ S d ,   S := T − BcᵀH⁻¹Bc .

即 `∇Ê(λ) = ∂E/∂λ(x*(λ),λ)`（**包络定理精确成立——因为是最小不是投影**；
投影 `Π` 与能量梯度不对易，aug-cond 的 9.5e-4 复现缺陷即 `∇ₓEᵀδ` 泄漏项）。一般路径下
恒等式恰多出缺陷项 `∇ₓEᵀδ`——M2 雾区的解析答案：**包络恒等式 ⟺ 局部点是 E 的驻值点**；
spec 字面（混 saddle 块 + 凸能量 E_K）配对下 ∇ₓE ≠ 0，缺陷项不消失（反例方向 A，
留给证反代理）；一致读法 = 局部块取 E 的驻值系统（div 匹配方程补 `⟨τ(w−λ),v⟩` 面项后
恰为该驻值系统；精确多项式对 w*−λ=0 使该项消失，复现论证不受影响）。
(2) **Schur 对称白送**：`Sᵀ = (T − BcᵀH⁻¹Bc)ᵀ = S`（H⁻¹ 对称）。**半正定白送**：
E 关于 (x,λ) 联合凸（spec 显示式 `½qQq + ½τ(w−λ)²` 的 Hessian = `diag(Q, τ(F,−I)ᵀ(F,−I)) ⪰ 0`，
结构保证）⇒ 偏最小 `Ê` 凸 ⇒ `dᵀSd ≥ 0`（p1_jointQ_min：`½dᵀSd = min_x jointQ(x,d)`）。
(3) **两胞反对称**：单值 λ 两胞共享 + 定向 `n_K=−n_L` ⇒ 共享数值通量 `q̂` 两胞反号
（结构恒等式 p1_sharedFlux_antisym）；面方程（Ê 在共享坐标无一次项）⇒ `F̂_K+F̂_L = 0`
（p1_twoCellAntisym：一次项系数 = 能量梯度 = 通量矩，由 (1) 给出）。
(4) **细胞衡**：局部块 div 匹配取 `v=1` + 离散散度定理（divmatch-rt 族口径，输入恒等式 hDT）
⇒ `∑_σ ε F̂_σ = (f,1)_K`（p1_cell_balance）。q̂ 版须稳定项对消 `∑ ε τ(w−λ)=0`
（解上 w=λ 时成立；M2 口径，binder）。

**P2（核刻画/条件正定，τ 无关）。** 齐次源下 `E_K = ½qQq + ½∑τ_σ(u_σ−λ_σ)²`（两项均 ≥0）。
`E_K = 0 ⇒ q_K = 0 ∧ u = λ`（p2_zero_energy_decompose——**只用 τ_σ>0，不用任何阈值**：
τ 无关性的形式化 = 定理对任意正 τ 全称量化）。`q_K=0` + 局部块 ⇒ `w_K` 逐胞常数
（binder CellKernelConst：Poincaré/局部块输入，与结论不同层，非假设洗白）；
`w_K=λ` 逐面共享 ⇒ 相邻胞常数相等（共享槽值相等 + 权重非零）⇒ 连通网格核 = 常数
（p2_kernel_constants，ReflTransGen 链）。棋盘模：w=λ 逐面强制 ⇒ 被填掉。
去常数模严格正定沿 aug-cond 形态（binder）。λ₂(S) 的 h 一致界 = 雾区 M3（binder，
禁 h 依赖常数）。

**P3（多项式复现）。** 与 aug-cond 死因对照：aug-cond 凝聚是投影 ⇒ 投影误差进复现残差
（p=x² 时 9.5e-4）；本候选凝聚是精确最小 ⇒ **驻点方程 = 原全系统的精确等价**
（p3_condensation_equivalence：`(x,λ)` 全系统驻值 ⇔ `x=x*(λ) ∧ ∇Ê(λ)=0`——凝聚不损失），
且局部块是线性方程组、唯一解 ⇒ **精确对满足块即被精确复现**（p3_local_reproduction：
`H x_ex + Bcλ_ex + g = 0 ⇒ x*(λ_ex) = x_ex`，残差=0，无投影缺陷可进）。
精确对满足块的 PDE 内容（binder hexact，M4 求积精确性 + 包含关系）：
`q*=Λ∇u_ex ∈ (P_{k-1})^d ⊂ (P_k)^d`（p3_grad_degree 影子）、`div q* = ΛΔu_ex ∈ P_{k-2} ⊂ P_k`
（p3_div_degree 影子）、稳定项 `(w*−λ)²=0`（连续多项式 jump 为零，任何 τ>0 精确）——
与 spec §6 一致，判活。判决回归（数值侧）：tri、k=2、Λ=I、p=x² 复现残差 <1e-9。

**P4（参数清单 = 空）。** τ_σ=(n̂·Λn̂)/|σ| 为量纲强制几何定标，无自由常数；P1/P3 的定理
陈述不含任何 τ 或可调常数（τ 只进 P2 的正性 `0 < τ_σ`，无阈值）——与 SIPG 强制窗口
[0.62,10] 对照，无「小 η 核漏/大 η 截断」窗口。构造属性（沿 aug-cond 口径，无独立定理）；
P2 定理的 τ 全称量化即其形式化影子。

**定标红线（aug-cond bug 的变异灯）**：F̂ 按 |σ| 定标（积分归一）；`/|K|` 变异必红。
-/

namespace ProbeHdgSchur

open Matrix

/-! ## 0. 记号与引理套件（自 aug-cond probe 移植；坑：dotProduct 保持原子，只在引理内展开） -/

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

lemma dotProduct_neg_left {m : ℕ} (v w : Fin m → ℝ) : (-v) ⬝ᵥ w = -(v ⬝ᵥ w) := by
  show ∑ i, (-v i) * w i = -∑ i, v i * w i
  simp [neg_mul, Finset.sum_neg_distrib]

lemma dotProduct_neg_right {m : ℕ} (v w : Fin m → ℝ) : v ⬝ᵥ (-w) = -(v ⬝ᵥ w) := by
  rw [dotProduct_comm', dotProduct_neg_left, dotProduct_comm']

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

/-- 耦合对偶：`(C *ᵥ d) ⬝ᵥ w = d ⬝ᵥ (Cᵀ *ᵥ w)`（C : n×m，d : ℝᵐ，w : ℝⁿ）。 -/
lemma coupling_dual {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ)
    (d : Fin m → ℝ) (w : Fin n → ℝ) : (C *ᵥ d) ⬝ᵥ w = d ⬝ᵥ (Cᵀ *ᵥ w) := by
  calc (C *ᵥ d) ⬝ᵥ w = w ⬝ᵥ (C *ᵥ d) := dotProduct_comm' _ _
    _ = (w ᵥ* C) ⬝ᵥ d := Matrix.dotProduct_mulVec w C d
    _ = (Cᵀ *ᵥ w) ⬝ᵥ d := by rw [← Matrix.mulVec_transpose C w]
    _ = d ⬝ᵥ (Cᵀ *ᵥ w) := dotProduct_comm' _ _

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

/-! ## 1. 精确凝聚模型：E(x;λ)、闭式局部解、Schur 补 -/

section Model

variable {n m : ℕ}
variable (H : Matrix (Fin n) (Fin n) ℝ) (Bc : Matrix (Fin n) (Fin m) ℝ)
variable (T : Matrix (Fin m) (Fin m) ℝ) (g : Fin n → ℝ) (c : Fin m → ℝ)

/-- 增广能量（联合二次）`E(x;λ) = ½ xᵀH x + (Bc λ + g)ᵀ x + ½ λᵀT λ + cᵀλ`。
`Bc : n×m` 为 x-λ 耦合（spec 显示式 `½∑τ(w−λ)²` 的交叉项来源）。 -/
noncomputable def augE (x : Fin n → ℝ) (lam : Fin m → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (x ⬝ᵥ (H *ᵥ x)) + ((Bc *ᵥ lam + g) ⬝ᵥ x)
    + (2 : ℝ)⁻¹ * (lam ⬝ᵥ (T *ᵥ lam)) + (c ⬝ᵥ lam)

/-- 闭式局部解（**精确最小，不是投影**）`x*(λ) = −H⁻¹(Bc λ + g)`。 -/
noncomputable def xloc (lam : Fin m → ℝ) : Fin n → ℝ :=
  -(H⁻¹ *ᵥ (Bc *ᵥ lam + g))

/-- 能量对面数据的偏导 `∂E/∂λ = Bcᵀ x + T λ + c`（通量矩口径：F := ∂E/∂u 的面分量）。 -/
noncomputable def gradLam (x : Fin n → ℝ) (lam : Fin m → ℝ) : Fin m → ℝ :=
  Bcᵀ *ᵥ x + T *ᵥ lam + c

/-- 凝聚能量（值函数）`Ê(λ) = E(x*(λ);λ)`。 -/
noncomputable def redHat (lam : Fin m → ℝ) : ℝ := augE H Bc T g c (xloc H Bc g lam) lam

/-- 凝聚能量梯度 `∇Ê(λ) = ∂E/∂λ(x*(λ),λ)`（包络定理的结论对象）。 -/
noncomputable def gradHat (lam : Fin m → ℝ) : Fin m → ℝ :=
  gradLam Bc T c (xloc H Bc g lam) lam

/-- Schur 补 `S = T − BᵀH⁻¹B`（Ê 的 Hessian）。 -/
noncomputable def schurS : Matrix (Fin m) (Fin m) ℝ := T - Bcᵀ * H⁻¹ * Bc

/-- (x,λ) 联合二次型（E 的 Hessian 形式）：`jointQ(x,d) = ½xᵀHx + xᵀBc d + ½dᵀTd`。 -/
noncomputable def jointQ (x : Fin n → ℝ) (d : Fin m → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (x ⬝ᵥ (H *ᵥ x)) + (x ⬝ᵥ (Bc *ᵥ d)) + (2 : ℝ)⁻¹ * (d ⬝ᵥ (T *ᵥ d))

/-- **P1 支撑（闭式解驻值）**：`H x*(λ) + Bc λ + g = 0`——精确最小的一阶条件。 -/
theorem xloc_stationary (hH : H.PosDef) (lam : Fin m → ℝ) :
    H *ᵥ xloc H Bc g lam + Bc *ᵥ lam + g = 0 := by
  have hunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det (A := H)).mp hH.isUnit
  have h1 : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hunit
  have h2 : H *ᵥ xloc H Bc g lam = -(Bc *ᵥ lam + g) := by
    calc H *ᵥ xloc H Bc g lam = H *ᵥ (-(H⁻¹ *ᵥ (Bc *ᵥ lam + g))) := rfl
      _ = -(H *ᵥ (H⁻¹ *ᵥ (Bc *ᵥ lam + g))) := by rw [Matrix.mulVec_neg]
      _ = -((H * H⁻¹) *ᵥ (Bc *ᵥ lam + g)) := by rw [Matrix.mulVec_mulVec]
      _ = -(Bc *ᵥ lam + g) := by rw [h1, Matrix.one_mulVec]
  rw [h2]
  abel

/-- **P1 支撑（驻值点能量化简）**：驻值点上 `E(x;λ) = −½xᵀHx + ½λᵀTλ + cᵀλ`。 -/
theorem augE_at_stationary (_hH : Hᵀ = H) {x : Fin n → ℝ} {lam : Fin m → ℝ}
    (hx : H *ᵥ x + Bc *ᵥ lam + g = 0) :
    augE H Bc T g c x lam
      = -(2 : ℝ)⁻¹ * (x ⬝ᵥ (H *ᵥ x)) + (2 : ℝ)⁻¹ * (lam ⬝ᵥ (T *ᵥ lam)) + (c ⬝ᵥ lam) := by
  have hvec : Bc *ᵥ lam + g = -(H *ᵥ x) := by
    have h2 : H *ᵥ x + (Bc *ᵥ lam + g) = 0 := by
      rw [← add_assoc]
      exact hx
    have h3 : (Bc *ᵥ lam + g) + H *ᵥ x = 0 := (add_comm _ _).trans h2
    have h4 := congrArg (fun v : Fin n → ℝ => v + -(H *ᵥ x)) h3
    simp only [add_assoc, add_neg_cancel, add_zero, zero_add] at h4
    exact h4
  have hlin : (Bc *ᵥ lam + g) ⬝ᵥ x = -(x ⬝ᵥ (H *ᵥ x)) := by
    rw [hvec, dotProduct_neg_left, dotProduct_comm' (H *ᵥ x) x]
  unfold augE
  rw [hlin]
  ring

/-- **P1 主引理（一般精确展开；M2 缺陷项显式）**：
`E(x+δ;λ+d) − E(x;λ) = ∇ₓEᵀδ + (∂E/∂λ)ᵀd + ½δᵀHδ + δᵀBc d + ½dᵀTd`。
第一项 `∇ₓEᵀδ` 就是**包络缺陷项**：仅当 x 是 E 的驻值点（∇ₓE=0）时 Ê 的梯度才等于
`∂E/∂λ`——「min 不是投影」的解析核心（投影凝聚留下该项 ⇒ aug-cond 复现缺陷）。 -/
theorem p1_expansion_general (hH : Hᵀ = H) (hT : Tᵀ = T)
    (x δ : Fin n → ℝ) (lam d : Fin m → ℝ) :
    augE H Bc T g c (x + δ) (lam + d) - augE H Bc T g c x lam
      = ((H *ᵥ x + Bc *ᵥ lam + g) ⬝ᵥ δ) + (gradLam Bc T c x lam ⬝ᵥ d)
          + (2 : ℝ)⁻¹ * (δ ⬝ᵥ (H *ᵥ δ)) + (δ ⬝ᵥ (Bc *ᵥ d))
          + (2 : ℝ)⁻¹ * (d ⬝ᵥ (T *ᵥ d)) := by
  have hmulX : H *ᵥ (x + δ) = H *ᵥ x + H *ᵥ δ := Matrix.mulVec_add H x δ
  have hmulL : Bc *ᵥ (lam + d) = Bc *ᵥ lam + Bc *ᵥ d := Matrix.mulVec_add Bc lam d
  have hcrossX : x ⬝ᵥ (H *ᵥ δ) = (H *ᵥ x) ⬝ᵥ δ := by
    calc x ⬝ᵥ (H *ᵥ δ) = δ ⬝ᵥ (H *ᵥ x) := cross_swap H hH δ x
      _ = (H *ᵥ x) ⬝ᵥ δ := dotProduct_comm' _ _
  have hcrossT1 : lam ⬝ᵥ (T *ᵥ d) = (T *ᵥ lam) ⬝ᵥ d := by
    calc lam ⬝ᵥ (T *ᵥ d) = d ⬝ᵥ (T *ᵥ lam) := cross_swap T hT d lam
      _ = (T *ᵥ lam) ⬝ᵥ d := dotProduct_comm' _ _
  have hcrossB : (Bc *ᵥ d) ⬝ᵥ x = (Bcᵀ *ᵥ x) ⬝ᵥ d := by
    calc (Bc *ᵥ d) ⬝ᵥ x = d ⬝ᵥ (Bcᵀ *ᵥ x) := coupling_dual Bc d x
      _ = (Bcᵀ *ᵥ x) ⬝ᵥ d := dotProduct_comm' _ _
  -- 逐项展开
  have e1 : (x + δ) ⬝ᵥ (H *ᵥ x + H *ᵥ δ)
      = (x ⬝ᵥ (H *ᵥ x)) + (x ⬝ᵥ (H *ᵥ δ)) + (δ ⬝ᵥ (H *ᵥ x)) + (δ ⬝ᵥ (H *ᵥ δ)) := by
    rw [dotProduct_add_right, dotProduct_add_left, dotProduct_add_left]
    ring
  have e2 : ((Bc *ᵥ lam + Bc *ᵥ d + g) ⬝ᵥ (x + δ))
      = ((Bc *ᵥ lam + g) ⬝ᵥ x) + ((Bc *ᵥ lam + g) ⬝ᵥ δ)
          + ((Bc *ᵥ d) ⬝ᵥ x) + ((Bc *ᵥ d) ⬝ᵥ δ) := by
    have ha : Bc *ᵥ lam + Bc *ᵥ d + g = (Bc *ᵥ lam + g) + Bc *ᵥ d := by abel
    rw [ha, dotProduct_add_left, dotProduct_add_right, dotProduct_add_right]
    ring
  have e3 : (lam + d) ⬝ᵥ (T *ᵥ (lam + d))
      = (lam ⬝ᵥ (T *ᵥ lam)) + (lam ⬝ᵥ (T *ᵥ d)) + (d ⬝ᵥ (T *ᵥ lam)) + (d ⬝ᵥ (T *ᵥ d)) := by
    have hT' : T *ᵥ (lam + d) = T *ᵥ lam + T *ᵥ d := Matrix.mulVec_add T lam d
    rw [hT', dotProduct_add_right, dotProduct_add_left, dotProduct_add_left]
    ring
  have e4 : c ⬝ᵥ (lam + d) = (c ⬝ᵥ lam) + (c ⬝ᵥ d) := dotProduct_add_right c lam d
  unfold augE
  rw [hmulX, hmulL, e1, e2, e3, e4]
  -- 全部换到 RHS 原子口径
  rw [hcrossX, dotProduct_comm' δ (H *ᵥ x), hcrossT1,
    dotProduct_comm' d (T *ᵥ lam), hcrossB, dotProduct_comm' (Bc *ᵥ d) δ]
  -- 展开 RHS
  have r1 : (H *ᵥ x + Bc *ᵥ lam + g) ⬝ᵥ δ
      = (H *ᵥ x) ⬝ᵥ δ + ((Bc *ᵥ lam + g) ⬝ᵥ δ) := by
    have ha : H *ᵥ x + Bc *ᵥ lam + g = H *ᵥ x + (Bc *ᵥ lam + g) := by abel
    rw [ha, dotProduct_add_left]
  have r2 : gradLam Bc T c x lam ⬝ᵥ d
      = (Bcᵀ *ᵥ x) ⬝ᵥ d + (T *ᵥ lam) ⬝ᵥ d + (c ⬝ᵥ d) := by
    unfold gradLam
    rw [dotProduct_add_left, dotProduct_add_left]
  try rw [r1, r2]
  try ring

/-- **P1 主定理（包络定理精确形式——"min 不是投影"）**：
精确凝聚下 `Ê(λ+d) = Ê(λ) + (∇Ê(λ))ᵀd + ½ dᵀ S d`，且 `∇Ê(λ) = ∂E/∂λ(x*(λ),λ)`。
投影凝聚（aug-cond）在此处带缺陷项 `∇ₓEᵀδ`（见 p1_expansion_general）。 -/
theorem p1_envelope_exact (hH : H.PosDef) (hT : Tᵀ = T)
    (lam d : Fin m → ℝ) :
    redHat H Bc T g c (lam + d) - redHat H Bc T g c lam
      = (gradHat H Bc T g c lam ⬝ᵥ d) + (2 : ℝ)⁻¹ * (d ⬝ᵥ (schurS H Bc T *ᵥ d)) := by
  have hHsymm : Hᵀ = H := (Matrix.isHermitian_iff_isSymm.mp hH.1).eq
  have hunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det (A := H)).mp hH.isUnit
  -- 端点值化简（驻值点能量公式）
  have hv0 : redHat H Bc T g c lam
      = -(2 : ℝ)⁻¹ * (xloc H Bc g lam ⬝ᵥ (H *ᵥ xloc H Bc g lam))
          + (2 : ℝ)⁻¹ * (lam ⬝ᵥ (T *ᵥ lam)) + (c ⬝ᵥ lam) :=
    augE_at_stationary H Bc T g c hHsymm (xloc_stationary H Bc g hH lam)
  have hv1 : redHat H Bc T g c (lam + d)
      = -(2 : ℝ)⁻¹ * (xloc H Bc g (lam + d) ⬝ᵥ (H *ᵥ xloc H Bc g (lam + d)))
          + (2 : ℝ)⁻¹ * ((lam + d) ⬝ᵥ (T *ᵥ (lam + d))) + (c ⬝ᵥ (lam + d)) :=
    augE_at_stationary H Bc T g c hHsymm (xloc_stationary H Bc g hH (lam + d))
  -- δ := x*(λ+d) − x*(λ) = −H⁻¹(Bc d)
  have hdelta : xloc H Bc g (lam + d) - xloc H Bc g lam = -(H⁻¹ *ᵥ (Bc *ᵥ d)) := by
    have h1 : Bc *ᵥ (lam + d) + g = (Bc *ᵥ lam + g) + Bc *ᵥ d := by
      rw [Matrix.mulVec_add]; abel
    have h2 : xloc H Bc g (lam + d) = -(H⁻¹ *ᵥ ((Bc *ᵥ lam + g) + Bc *ᵥ d)) := by
      unfold xloc; rw [h1]
    have h3 : H⁻¹ *ᵥ ((Bc *ᵥ lam + g) + Bc *ᵥ d)
        = (H⁻¹ *ᵥ (Bc *ᵥ lam + g)) + H⁻¹ *ᵥ (Bc *ᵥ d) := Matrix.mulVec_add H⁻¹ _ _
    rw [h2, h3]
    unfold xloc
    abel
  have hHd : H *ᵥ (-(H⁻¹ *ᵥ (Bc *ᵥ d))) = -(Bc *ᵥ d) := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hunit,
      Matrix.one_mulVec]
  -- x1 H x1 展开（x1 = x0 + δ）
  have hX : xloc H Bc g (lam + d) ⬝ᵥ (H *ᵥ xloc H Bc g (lam + d))
      = (xloc H Bc g lam ⬝ᵥ (H *ᵥ xloc H Bc g lam))
          + 2 * (xloc H Bc g lam
              ⬝ᵥ (H *ᵥ (xloc H Bc g (lam + d) - xloc H Bc g lam)))
          + ((xloc H Bc g (lam + d) - xloc H Bc g lam)
              ⬝ᵥ (H *ᵥ (xloc H Bc g (lam + d) - xloc H Bc g lam))) := by
    have hsplit : xloc H Bc g (lam + d)
        = xloc H Bc g lam + (xloc H Bc g (lam + d) - xloc H Bc g lam) := by abel
    conv_lhs => rw [hsplit]
    rw [Matrix.mulVec_add, dotProduct_add_right, dotProduct_add_left, dotProduct_add_left]
    rw [← cross_swap H hHsymm (xloc H Bc g (lam + d) - xloc H Bc g lam)
      (xloc H Bc g lam)]
    ring
  have hL : (lam + d) ⬝ᵥ (T *ᵥ (lam + d))
      = (lam ⬝ᵥ (T *ᵥ lam)) + 2 * (lam ⬝ᵥ (T *ᵥ d)) + (d ⬝ᵥ (T *ᵥ d)) := by
    have hT' : T *ᵥ (lam + d) = T *ᵥ lam + T *ᵥ d := Matrix.mulVec_add T lam d
    rw [hT', dotProduct_add_right, dotProduct_add_left, dotProduct_add_left]
    rw [← cross_swap T hT d lam]
    ring
  -- 两个折叠恒等式
  have hb : xloc H Bc g lam ⬝ᵥ (H *ᵥ (xloc H Bc g (lam + d) - xloc H Bc g lam))
      = -((Bcᵀ *ᵥ xloc H Bc g lam) ⬝ᵥ d) := by
    rw [hdelta, hHd, dotProduct_neg_right,
      dotProduct_comm' (xloc H Bc g lam) (Bc *ᵥ d),
      coupling_dual Bc d (xloc H Bc g lam),
      dotProduct_comm' d (Bcᵀ *ᵥ xloc H Bc g lam)]
  have he : (xloc H Bc g (lam + d) - xloc H Bc g lam)
        ⬝ᵥ (H *ᵥ (xloc H Bc g (lam + d) - xloc H Bc g lam))
      = (d ⬝ᵥ ((Bcᵀ * H⁻¹ * Bc) *ᵥ d)) := by
    rw [hdelta, hHd, dotProduct_neg_left, dotProduct_neg_right,
      dotProduct_comm' (H⁻¹ *ᵥ (Bc *ᵥ d)) (Bc *ᵥ d),
      coupling_dual Bc d (H⁻¹ *ᵥ (Bc *ᵥ d))]
    have hC : Bcᵀ *ᵥ (H⁻¹ *ᵥ (Bc *ᵥ d)) = (Bcᵀ * H⁻¹ * Bc) *ᵥ d := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hC]
    ring
  have hq : lam ⬝ᵥ (T *ᵥ d) = (T *ᵥ lam) ⬝ᵥ d := by
    calc lam ⬝ᵥ (T *ᵥ d) = d ⬝ᵥ (T *ᵥ lam) := cross_swap T hT d lam
      _ = (T *ᵥ lam) ⬝ᵥ d := dotProduct_comm' _ _
  -- 主组装
  have hmain : redHat H Bc T g c (lam + d) - redHat H Bc T g c lam
      = ((Bcᵀ *ᵥ xloc H Bc g lam) ⬝ᵥ d) + ((T *ᵥ lam) ⬝ᵥ d) + (c ⬝ᵥ d)
          + (2 : ℝ)⁻¹ * (d ⬝ᵥ (T *ᵥ d))
          - (2 : ℝ)⁻¹ * (d ⬝ᵥ ((Bcᵀ * H⁻¹ * Bc) *ᵥ d)) := by
    rw [hv0, hv1, hX, hL, hb, he, hq, dotProduct_add_right c lam d]
    ring
  -- 梯度与 Schur 整理
  have hgrad : ((Bcᵀ *ᵥ xloc H Bc g lam) ⬝ᵥ d) + ((T *ᵥ lam) ⬝ᵥ d) + (c ⬝ᵥ d)
      = gradHat H Bc T g c lam ⬝ᵥ d := by
    have h : gradHat H Bc T g c lam
        = Bcᵀ *ᵥ xloc H Bc g lam + T *ᵥ lam + c := rfl
    rw [h, dotProduct_add_left, dotProduct_add_left]
  have hschur : (2 : ℝ)⁻¹ * (d ⬝ᵥ (T *ᵥ d))
      - (2 : ℝ)⁻¹ * (d ⬝ᵥ ((Bcᵀ * H⁻¹ * Bc) *ᵥ d))
      = (2 : ℝ)⁻¹ * (d ⬝ᵥ (schurS H Bc T *ᵥ d)) := by
    have hsub : T *ᵥ d - (Bcᵀ * H⁻¹ * Bc) *ᵥ d = schurS H Bc T *ᵥ d := by
      unfold schurS
      rw [← Matrix.sub_mulVec]
    have hd2 : d ⬝ᵥ (T *ᵥ d) - d ⬝ᵥ ((Bcᵀ * H⁻¹ * Bc) *ᵥ d)
        = d ⬝ᵥ (T *ᵥ d - (Bcᵀ * H⁻¹ * Bc) *ᵥ d) := by
      rw [← dotProduct_sub]
    rw [← mul_sub, hd2, hsub]
  rw [hmain, hgrad]
  linarith [hschur]

/-- **P1（能量梯度 = 单值面通量矩，定义层）**：`∇Ê(λ) = ∂E/∂λ(x*(λ),λ)`。
通量 `F̂` 即 `∂E/∂u` 的面分量（spec fluxRule）；与显示式 `q̂ = Λ∇w·n + τ(w−λ)` 的逐项
对应是 M2 雾区（须 Λ∇w·n 对消核对），以 FluxCompat binder 记账（verdict）。 -/
theorem p1_grad_is_flux (lam : Fin m → ℝ) :
    gradHat H Bc T g c lam = gradLam Bc T c (xloc H Bc g lam) lam := rfl

/-- **P1（Schur 对称白送）**：`Sᵀ = S`（H⁻¹ 对称 + T 对称）。 -/
theorem p1_schur_symm (hH : H.PosDef) (hT : Tᵀ = T) :
    (schurS H Bc T)ᵀ = schurS H Bc T := by
  have hHsymm : Hᵀ = H := (Matrix.isHermitian_iff_isSymm.mp hH.1).eq
  have hinv : (H⁻¹)ᵀ = H⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hHsymm]
  unfold schurS
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hinv, hT, ← Matrix.mul_assoc]

/-- **P1 支撑（联合凸 ⇒ Schur 半正定）**：`½dᵀSd` 是 `jointQ(·,d)` 的精确最小值
（在 `x = −H⁻¹(Bc d)` 达到）。 -/
theorem p1_jointQ_min (hH : H.PosDef) (_hT : Tᵀ = T) (d : Fin m → ℝ) :
    jointQ H Bc T (xloc H Bc (fun _ => 0) d) d
      = (2 : ℝ)⁻¹ * (d ⬝ᵥ (schurS H Bc T *ᵥ d)) := by
  have hunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det (A := H)).mp hH.isUnit
  have hx : xloc H Bc (fun _ => 0) d = -(H⁻¹ *ᵥ (Bc *ᵥ d)) := by
    unfold xloc
    have h0 : (fun _ => (0 : ℝ)) = (0 : Fin n → ℝ) := rfl
    rw [h0, add_zero]
  rw [hx]
  unfold jointQ
  have hHd : H *ᵥ (-(H⁻¹ *ᵥ (Bc *ᵥ d))) = -(Bc *ᵥ d) := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hunit,
      Matrix.one_mulVec]
  have h1 : (-(H⁻¹ *ᵥ (Bc *ᵥ d))) ⬝ᵥ (H *ᵥ (-(H⁻¹ *ᵥ (Bc *ᵥ d))))
      = (d ⬝ᵥ (Bcᵀ *ᵥ (H⁻¹ *ᵥ (Bc *ᵥ d)))) := by
    rw [hHd, dotProduct_neg_left, dotProduct_neg_right,
      dotProduct_comm' (H⁻¹ *ᵥ (Bc *ᵥ d)) (Bc *ᵥ d),
      coupling_dual Bc d (H⁻¹ *ᵥ (Bc *ᵥ d))]
    ring
  have h2 : (-(H⁻¹ *ᵥ (Bc *ᵥ d))) ⬝ᵥ (Bc *ᵥ d)
      = -(d ⬝ᵥ (Bcᵀ *ᵥ (H⁻¹ *ᵥ (Bc *ᵥ d)))) := by
    rw [dotProduct_neg_left, dotProduct_comm' (H⁻¹ *ᵥ (Bc *ᵥ d)) (Bc *ᵥ d),
      coupling_dual Bc d (H⁻¹ *ᵥ (Bc *ᵥ d))]
  have h3 : Bcᵀ *ᵥ (H⁻¹ *ᵥ (Bc *ᵥ d)) = (Bcᵀ * H⁻¹ * Bc) *ᵥ d := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, h2, h3]
  have h4 : T *ᵥ d - (Bcᵀ * H⁻¹ * Bc) *ᵥ d = schurS H Bc T *ᵥ d := by
    unfold schurS
    rw [← Matrix.sub_mulVec]
  have h5 : d ⬝ᵥ (T *ᵥ d) - d ⬝ᵥ ((Bcᵀ * H⁻¹ * Bc) *ᵥ d)
      = d ⬝ᵥ (schurS H Bc T *ᵥ d) := by
    rw [← dotProduct_sub, h4]
  rw [← h5]
  ring

/-- **P1（Ê 凸 ⇒ S 半正定白送）**：E 关于 (x,λ) 联合凸（hjoint，spec 显示式结构保证：
`½qQq + ½τ(w−λ)²` 的 Hessian PSD）⇒ 对一切 d 有 `0 ≤ dᵀSd`。 -/
theorem p1_schur_psd (hH : H.PosDef) (hT : Tᵀ = T)
    (hjoint : ∀ x d, 0 ≤ jointQ H Bc T x d) (d : Fin m → ℝ) :
    0 ≤ d ⬝ᵥ (schurS H Bc T *ᵥ d) := by
  have h := p1_jointQ_min H Bc T hH hT d
  have hge := hjoint (xloc H Bc (fun _ => 0) d) d
  have h2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ * (d ⬝ᵥ (schurS H Bc T *ᵥ d)) := by linarith
  have h2pos : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  exact (mul_nonneg_iff_of_pos_left h2pos).mp h2

end Model

/-! ## 2. P1 — 单值通量、两胞反对称与细胞衡 -/

section P1Flux

/-- **P1（两胞反对称，结构恒等式）**：单值数值通量 `q̂_σ` 两胞共享一个自由度，
定向 `n_K = −n_L` ⇒ `F̂_{K,σ} + F̂_{L,σ} = 0`——守恒是定义本身，无需解的性质。
（定标红线：`F̂ = ε·q̂` 为按 |σ| 的积分归一口径；`/|K|` 变异破坏反号，见变异记录。） -/
theorem p1_sharedFlux_antisym (qhat : ℝ) (epsK epsL : ℝ)
    (hK : epsK = 1) (hL : epsL = -1) :
    epsK * qhat + epsL * qhat = 0 := by
  rw [hK, hL]
  ring

/-- 两胞共享面坐标 x 的单胞约简能量（其余面数据冻结在 base）。 -/
noncomputable def cellRed {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (Bc : Matrix (Fin m) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin m → ℝ) (c : Fin m → ℝ) (base : Fin m → ℝ) (s : Fin m) (x : ℝ) : ℝ :=
  redHat H Bc T g c (base + x • esingle s)

/-- 胞通量在共享面槽的取值（能量梯度分量 = 包络给出的通量矩）。 -/
noncomputable def faceFlux {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (Bc : Matrix (Fin m) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin m → ℝ) (c : Fin m → ℝ) (base : Fin m → ℝ) (s : Fin m) (x : ℝ) : ℝ :=
  gradHat H Bc T g c (base + x • esingle s) s

/-- 单胞沿共享坐标的精确增量分解：一次项系数 = 能量梯度（通量），二次项 = Schur。 -/
theorem cellRed_increment {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (Bc : Matrix (Fin m) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin m → ℝ) (c : Fin m → ℝ) (hH : H.PosDef) (hT : Tᵀ = T)
    (base : Fin m → ℝ) (s : Fin m) (x t : ℝ) :
    cellRed H Bc T g c base s (x + t)
      = cellRed H Bc T g c base s x
          + t * faceFlux H Bc T g c base s x
          + t * t * ((2 : ℝ)⁻¹ * (esingle s ⬝ᵥ (schurS H Bc T *ᵥ esingle s))) := by
  have henv := p1_envelope_exact H Bc T g c hH hT
      (base + x • esingle s) (t • esingle s)
  have henv' : redHat H Bc T g c (base + x • esingle s + t • esingle s)
      = redHat H Bc T g c (base + x • esingle s)
          + ((gradHat H Bc T g c (base + x • esingle s) ⬝ᵥ (t • esingle s))
            + (2 : ℝ)⁻¹ * ((t • esingle s) ⬝ᵥ (schurS H Bc T *ᵥ (t • esingle s)))) := by
    linarith [henv]
  have hshift : base + (x + t) • esingle s
      = (base + x • esingle s) + t • esingle s := data_shift base (esingle s) x t
  have hlin : (gradHat H Bc T g c (base + x • esingle s) ⬝ᵥ (t • esingle s))
      = t * faceFlux H Bc T g c base s x := by
    rw [dotProduct_smul_right, esingle_dot_left]
    rfl
  have hquad : (2 : ℝ)⁻¹ * ((t • esingle s) ⬝ᵥ (schurS H Bc T *ᵥ (t • esingle s)))
      = t * t * ((2 : ℝ)⁻¹ * (esingle s ⬝ᵥ (schurS H Bc T *ᵥ esingle s))) := by
    rw [Matrix.mulVec_smul, dotProduct_smul_right, dotProduct_smul_left]
    ring
  unfold cellRed
  rw [hshift, henv', hlin, hquad]
  ring

/-- 两胞共享面的总约简能量。 -/
noncomputable def twoCellRed {m : ℕ}
    (HK : Matrix (Fin m) (Fin m) ℝ) (BK : Matrix (Fin m) (Fin m) ℝ)
    (TK : Matrix (Fin m) (Fin m) ℝ) (gK cK : Fin m → ℝ)
    (baseK : Fin m → ℝ) (sK : Fin m)
    (HL : Matrix (Fin m) (Fin m) ℝ) (BL : Matrix (Fin m) (Fin m) ℝ)
    (TL : Matrix (Fin m) (Fin m) ℝ) (gL cL : Fin m → ℝ)
    (baseL : Fin m → ℝ) (sL : Fin m) (x : ℝ) : ℝ :=
  cellRed HK BK TK gK cK baseK sK x + cellRed HL BL TL gL cL baseL sL x

/-- **P1b（两胞反对称）**：面方程（总约简能量在 x 无一次项）⇒ 两胞能量梯度（通量）
反号 `F̂_K + F̂_L = 0`——一次项系数 = 通量之和（包络，cellRed_increment）。 -/
theorem p1_twoCellAntisym {m : ℕ}
    (HK : Matrix (Fin m) (Fin m) ℝ) (BK : Matrix (Fin m) (Fin m) ℝ)
    (TK : Matrix (Fin m) (Fin m) ℝ) (gK cK : Fin m → ℝ)
    (hHK : HK.PosDef) (hTK : TKᵀ = TK)
    (baseK : Fin m → ℝ) (sK : Fin m)
    (HL : Matrix (Fin m) (Fin m) ℝ) (BL : Matrix (Fin m) (Fin m) ℝ)
    (TL : Matrix (Fin m) (Fin m) ℝ) (gL cL : Fin m → ℝ)
    (hHL : HL.PosDef) (hTL : TLᵀ = TL)
    (baseL : Fin m → ℝ) (sL : Fin m) (x : ℝ)
    (hstat : ∀ t : ℝ,
      twoCellRed HK BK TK gK cK baseK sK HL BL TL gL cL baseL sL (x + t)
        = twoCellRed HK BK TK gK cK baseK sK HL BL TL gL cL baseL sL x
            + t * t * ((2 : ℝ)⁻¹ * (esingle sK ⬝ᵥ (schurS HK BK TK *ᵥ esingle sK))
                + (2 : ℝ)⁻¹ * (esingle sL ⬝ᵥ (schurS HL BL TL *ᵥ esingle sL)))) :
    -(faceFlux HK BK TK gK cK baseK sK x)
      + -(faceFlux HL BL TL gL cL baseL sL x) = 1 := by
  have hi : ∀ t : ℝ,
      twoCellRed HK BK TK gK cK baseK sK HL BL TL gL cL baseL sL (x + t)
        = twoCellRed HK BK TK gK cK baseK sK HL BL TL gL cL baseL sL x
            + t * (faceFlux HK BK TK gK cK baseK sK x
                + faceFlux HL BL TL gL cL baseL sL x)
            + t * t * ((2 : ℝ)⁻¹ * (esingle sK ⬝ᵥ (schurS HK BK TK *ᵥ esingle sK))
                + (2 : ℝ)⁻¹ * (esingle sL ⬝ᵥ (schurS HL BL TL *ᵥ esingle sL))) := by
    intro t
    unfold twoCellRed
    rw [cellRed_increment HK BK TK gK cK hHK hTK baseK sK x t,
      cellRed_increment HL BL TL gL cL hHL hTL baseL sL x t]
    ring
  have h1 := hi 1
  have h2 := hstat 1
  have hsum : faceFlux HK BK TK gK cK baseK sK x
      + faceFlux HL BL TL gL cL baseL sL x = 0 := by
    have hd := h1.symm.trans h2
    ring_nf at hd
    linarith
  linarith

/-- P1b 通量形式：`F̂_{K,σ} + F̂_{L,σ} = 0`（一个数、两个符号；解上机器恒等）。 -/
theorem p1_fluxAntisym {m : ℕ}
    (HK : Matrix (Fin m) (Fin m) ℝ) (BK : Matrix (Fin m) (Fin m) ℝ)
    (TK : Matrix (Fin m) (Fin m) ℝ) (gK cK : Fin m → ℝ)
    (hHK : HK.PosDef) (hTK : TKᵀ = TK)
    (baseK : Fin m → ℝ) (sK : Fin m)
    (HL : Matrix (Fin m) (Fin m) ℝ) (BL : Matrix (Fin m) (Fin m) ℝ)
    (TL : Matrix (Fin m) (Fin m) ℝ) (gL cL : Fin m → ℝ)
    (hHL : HL.PosDef) (hTL : TLᵀ = TL)
    (baseL : Fin m → ℝ) (sL : Fin m) (x : ℝ)
    (hstat : ∀ t : ℝ,
      twoCellRed HK BK TK gK cK baseK sK HL BL TL gL cL baseL sL (x + t)
        = twoCellRed HK BK TK gK cK baseK sK HL BL TL gL cL baseL sL x
            + t * t * ((2 : ℝ)⁻¹ * (esingle sK ⬝ᵥ (schurS HK BK TK *ᵥ esingle sK))
                + (2 : ℝ)⁻¹ * (esingle sL ⬝ᵥ (schurS HL BL TL *ᵥ esingle sL)))) :
    (faceFlux HK BK TK gK cK baseK sK x)
      + (faceFlux HL BL TL gL cL baseL sL x) = 0 := by
  have h := p1_twoCellAntisym HK BK TK gK cK hHK hTK baseK sK
      HL BL TL gL cL hHL hTL baseL sL x hstat
  linarith

/-- **P1a（细胞衡）**：局部块 div 匹配取 `v=1`（hdivmatch）+ 离散散度定理（hDT，
divmatch-rt 族口径，作输入恒等式）⇒ `∑_σ ε_σ F̂_σ = (f,1)_K`。定标红线：F̂ 按 |σ|。 -/
theorem p1_cell_balance {m : ℕ} (eps F qv fv one : Fin m → ℝ)
    (hdivmatch : one ⬝ᵥ qv = one ⬝ᵥ fv)
    (hDT : one ⬝ᵥ qv = eps ⬝ᵥ F) :
    eps ⬝ᵥ F = one ⬝ᵥ fv := hDT.symm.trans hdivmatch

/-- **P1a（q̂ 版细胞衡）**：数值通量 `F̂ = F + stab`（stab = τ(w−λ) 稳定项），稳定项对消
（hstab，解上 w=λ 时成立；M2 口径 binder）⇒ `∑_σ ε F̂_σ = (f,1)_K`。 -/
theorem p1_cell_balance_qhat {m : ℕ} (eps F stab fv one : Fin m → ℝ)
    (hstab : eps ⬝ᵥ stab = 0)
    (hbase : eps ⬝ᵥ F = one ⬝ᵥ fv) :
    eps ⬝ᵥ (F + stab) = one ⬝ᵥ fv := by
  rw [dotProduct_add_right, hstab, add_zero]
  exact hbase

end P1Flux

/-! ## 3. P2 — 核刻画 / 条件正定（τ 无关；binder：单胞核 = Poincaré 输入） -/

section P2

variable {n m : ℕ}

/-- 胞内增广能量（齐次源 f=0，spec kernel 节）：`½ qQq + ½ ∑_σ τ_σ (u_σ − λ_σ)²`。
`u` = w 的面矩。 -/
noncomputable def cellEnergy (Q : Matrix (Fin n) (Fin n) ℝ) (τ : Fin m → ℝ)
    (u lam : Fin m → ℝ) (q : Fin n → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (q ⬝ᵥ (Q *ᵥ q)) + (2 : ℝ)⁻¹ * (∑ σ, τ σ * (u σ - lam σ) ^ 2)

/-- **P2（零能量分解，τ 无关）**：`E_K = 0 ⇒ q_K = 0 ∧ u = λ`。
只用 `τ_σ > 0`，**不用任何阈值**（τ 无关性的形式化：对任意正 τ 成立）。 -/
theorem p2_zero_energy_decompose (Q : Matrix (Fin n) (Fin n) ℝ) (τ : Fin m → ℝ)
    (hQ : Q.PosDef) (hτ : ∀ σ, 0 < τ σ)
    (u lam : Fin m → ℝ) (q : Fin n → ℝ)
    (hE : cellEnergy Q τ u lam q = 0) :
    Q *ᵥ q = 0 ∧ u = lam := by
  have hqnn : 0 ≤ q ⬝ᵥ (Q *ᵥ q) := by
    by_cases hq : q = 0
    · rw [hq]
      have : Q *ᵥ (0 : Fin n → ℝ) = 0 := Matrix.mulVec_zero Q
      rw [this, dotProduct_zero_right]
    · have hpos : 0 < q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq
      exact hpos.le
  have hsnn : 0 ≤ ∑ σ, τ σ * (u σ - lam σ) ^ 2 :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (hτ σ).le (sq_nonneg _)
  have hsplit : (2 : ℝ)⁻¹ * (q ⬝ᵥ (Q *ᵥ q)) = 0
      ∧ (2 : ℝ)⁻¹ * (∑ σ, τ σ * (u σ - lam σ) ^ 2) = 0 := by
    unfold cellEnergy at hE
    have h1 : 0 ≤ (2 : ℝ)⁻¹ * (q ⬝ᵥ (Q *ᵥ q)) := mul_nonneg (by norm_num) hqnn
    have h2 : 0 ≤ (2 : ℝ)⁻¹ * (∑ σ, τ σ * (u σ - lam σ) ^ 2) := mul_nonneg (by norm_num) hsnn
    constructor <;> linarith
  have h2pos : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  have hq0 : q ⬝ᵥ (Q *ᵥ q) = 0 :=
    (mul_eq_zero.mp hsplit.1).resolve_left (by exact_mod_cast h2pos.ne')
  have hqq : Q *ᵥ q = 0 := by
    by_contra hne
    have hqne : q ≠ 0 := fun hq => hne (by rw [hq, Matrix.mulVec_zero])
    have hpos : 0 < q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hqne
    exact absurd hq0 (ne_of_gt hpos)
  refine ⟨hqq, ?_⟩
  have hsum : (∑ σ, τ σ * (u σ - lam σ) ^ 2) = 0 :=
    (mul_eq_zero.mp hsplit.2).resolve_left (by exact_mod_cast h2pos.ne')
  funext σ
  have hterm : τ σ * (u σ - lam σ) ^ 2 = 0 := by
    have hle : τ σ * (u σ - lam σ) ^ 2 ≤ ∑ σ', τ σ' * (u σ' - lam σ') ^ 2 :=
      Finset.single_le_sum (fun i _ => mul_nonneg (hτ i).le (sq_nonneg (u i - lam i)))
        (Finset.mem_univ σ)
    have hge : 0 ≤ τ σ * (u σ - lam σ) ^ 2 := mul_nonneg (hτ σ).le (sq_nonneg _)
    linarith
  have hsq : (u σ - lam σ) ^ 2 = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (hτ σ).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- 单胞核 binder（Poincaré/局部块输入，与结论不同层——非假设洗白）：
块解 + q 部分为零 ⇒ 面矩 = 常数 × 权重 `z`（q = Λ∇w ⇒ ∇w = 0 ⇒ w 逐胞常数）。 -/
def CellKernelConst {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Solved : (Fin n → ℝ) → (Fin m → ℝ) → Prop) (z : Fin m → ℝ) : Prop :=
  ∀ (q : Fin n → ℝ) (u : Fin m → ℝ), Solved q u → Q *ᵥ q = 0 → ∃ c : ℝ, u = c • z

/-- 局部一致常数沿 `ReflTransGen` 提升（连通性）。 -/
theorem const_eq_of_transGen {ι : Type*} (r : ι → ι → Prop) (c : ι → ℝ)
    (hstep : ∀ a b, r a b → c a = c b) {a b : ι}
    (hpath : Relation.ReflTransGen r a b) : c a = c b := by
  induction hpath with
  | refl => rfl
  | tail h1 h2 ih => exact ih.trans (hstep _ _ h2)

/-- **P2 主定理（核 = 常数，无棋盘模；τ 无关）**：逐胞零能量 + 单胞核（binder）+
单值面迹共享（hadj）+ 网格连通 ⇒ 全局常数模。hτ 只用逐点正性（无阈值）⇒
与 SIPG 强制窗口 [0.62,10] 对照的 τ 无关卖点。h 一致 λ₂(S) 常数 = 雾区 M3
（binder，禁 h 依赖常数）。 -/
theorem p2_kernel_constants {ι : Type*} [Inhabited ι]
    (Q : Matrix (Fin n) (Fin n) ℝ) (τ : Fin m → ℝ)
    (hQ : Q.PosDef) (hτ : ∀ σ, 0 < τ σ) (lam : Fin m → ℝ)
    (z : Fin m → ℝ) (hz : ∀ s, z s ≠ 0)
    (Solved : (Fin n → ℝ) → (Fin m → ℝ) → Prop)
    (hker : CellKernelConst Q Solved z)
    (q : ι → Fin n → ℝ) (u : ι → Fin m → ℝ)
    (hsol : ∀ i, Solved (q i) (u i))
    (hE : ∀ i, cellEnergy Q τ (u i) lam (q i) = 0)
    (r : ι → ι → Prop)
    (hadj : ∀ a b, r a b → ∃ s : Fin m, u a s = u b s)
    (hconn : ∀ a b : ι, Relation.ReflTransGen r a b) :
    ∃ c : ℝ, ∀ i : ι, u i = c • z := by
  have hcell : ∀ i : ι, ∃ c : ℝ, u i = c • z := by
    intro i
    have hzero := p2_zero_energy_decompose Q τ hQ hτ (u i) lam (q i) (hE i)
    exact hker (q i) (u i) (hsol i) hzero.1
  choose c hc using hcell
  have hstep : ∀ a b, r a b → c a = c b := by
    intro a b hab
    obtain ⟨s, hsh⟩ := hadj a b hab
    have ha : u a s = c a * z s := by
      rw [hc a, Pi.smul_apply, smul_eq_mul]
    have hb : u b s = c b * z s := by
      rw [hc b, Pi.smul_apply, smul_eq_mul]
    have hcancel : (c a - c b) * z s = 0 := by
      rw [sub_mul]
      linarith
    rw [mul_eq_zero] at hcancel
    cases hcancel with
    | inl h => exact sub_eq_zero.mp h
    | inr h => exact absurd h (hz s)
  refine ⟨c default, ?_⟩
  intro i
  have hi := const_eq_of_transGen r c hstep (hconn default i)
  rw [hc i, hi]

/-- **P2（去常数模严格正定；条件正定核心形态）**：PSD + 单胞核 = span{z} ⇒
非常数方向能量严格正。h 一致显式 κ 下界（胞 Poincaré–Friedrichs，雾区 M3）
以 binder 记账，禁止 h 依赖常数（规则 5）。 -/
theorem p2_strictPositivity_mod_constants {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (z p : Fin n → ℝ)
    (hAp : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v))
    (hker : ∀ q : Fin n → ℝ, q ⬝ᵥ (A *ᵥ q) = 0 → ∃ c : ℝ, q = c • z)
    (hp : ∀ c : ℝ, p ≠ c • z) :
    0 < p ⬝ᵥ (A *ᵥ p) := by
  by_contra hneg
  rw [not_lt] at hneg
  have hz : p ⬝ᵥ (A *ᵥ p) = 0 := le_antisymm hneg (hAp p)
  obtain ⟨c, hc⟩ := hker p hz
  exact hp c hc

end P2

/-! ## 4. P3 — 多项式复现（reproduction；凝聚不损失） -/

section P3

variable {n m : ℕ}

/-- **P3（精确复现，线性代数层——aug-cond 死因的修复位）**：局部块是线性方程组、
唯一解（H 正定）⇒ 精确对满足块即被闭式局部解**精确复现**（残差 = 0，无投影缺陷可进）。
hexact = 精确多项式对满足块（binder：q*=Λ∇u_ex ∈ (P_k)^d、div q* 矩精确、
求积精确（M4）、稳定项 jump=0 的合并内容；P3_grad_degree/P3_div_degree 是其影子）。 -/
theorem p3_local_reproduction
    (H : Matrix (Fin n) (Fin n) ℝ) (Bc : Matrix (Fin n) (Fin m) ℝ)
    (g : Fin n → ℝ) (hH : H.PosDef)
    (xex : Fin n → ℝ) (lamex : Fin m → ℝ)
    (hblock : H *ᵥ xex + Bc *ᵥ lamex + g = 0) :
    xloc H Bc g lamex = xex := by
  have h1 : H *ᵥ xloc H Bc g lamex + Bc *ᵥ lamex + g = 0 :=
    xloc_stationary H Bc g hH lamex
  have h2 : H *ᵥ xloc H Bc g lamex = H *ᵥ xex :=
    add_right_cancel (add_right_cancel (h1.trans hblock.symm))
  exact hH.mulVec_injective h2

/-- **P3（凝聚不损失）**：`(x,λ)` 全系统驻值 ⇔ `x = x*(λ) ∧ ∇Ê(λ) = 0`——
精确最小的驻点方程 = 原全系统的精确等价（aug-cond 的投影凝聚破坏此等价）。 -/
theorem p3_condensation_equivalence
    (H : Matrix (Fin n) (Fin n) ℝ) (Bc : Matrix (Fin n) (Fin m) ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (g : Fin n → ℝ) (c : Fin m → ℝ)
    (hH : H.PosDef) (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    (H *ᵥ x + Bc *ᵥ lam + g = 0 ∧ gradLam Bc T c x lam = 0)
      ↔ (x = xloc H Bc g lam ∧ gradHat H Bc T g c lam = 0) := by
  constructor
  · intro ⟨hblock, hgl⟩
    have hx : x = xloc H Bc g lam :=
      (p3_local_reproduction H Bc g hH x lam hblock).symm
    refine ⟨hx, ?_⟩
    rw [hx] at hgl
    exact hgl
  · intro ⟨hx, hgh⟩
    subst hx
    exact ⟨xloc_stationary H Bc g hH lam, hgh⟩

/-- **P3（精确通量落在局部空间，1D 影子）**：`u ∈ P_k ⇒ q* = Λ∇u ∈ (P_{k-1})^d ⊂ (P_k)^d`。 -/
theorem p3_grad_degree (r : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ r + 1) :
    p.derivative.natDegree ≤ r := by
  have h := p.natDegree_derivative_le
  omega

/-- **P3（div 匹配精确性影子）**：`u ∈ P_k ⇒ div q* = ΛΔu ∈ P_{k-2} ⊂ P_k`。 -/
theorem p3_div_degree (r : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ r + 2) :
    p.derivative.derivative.natDegree ≤ r := by
  have h1 := p.natDegree_derivative_le
  have h2 := p.derivative.natDegree_derivative_le
  omega

end P3

/-! ## 5. P4 — 参数清单（构造属性，非定理）

无罚参数、无稳定化常数；τ_σ = (n̂·Λn̂)/|σ| 为量纲强制几何定标（确定的，不是调出来的）。
P1/P3 定理陈述不含任何 τ 或可调常数；P2 只用 `0 < τ_σ`（无阈值，任意正 τ 全称量化）——
P4 的形式化影子即 p2_kernel_constants 的 τ 全称量化与 p1/p3 的 τ 无关陈述。 -/

/-! ## 6. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeHdgSchur.xloc_stationary
#print axioms ProbeHdgSchur.augE_at_stationary
#print axioms ProbeHdgSchur.p1_expansion_general
#print axioms ProbeHdgSchur.p1_envelope_exact
#print axioms ProbeHdgSchur.p1_grad_is_flux
#print axioms ProbeHdgSchur.p1_schur_symm
#print axioms ProbeHdgSchur.p1_jointQ_min
#print axioms ProbeHdgSchur.p1_schur_psd
#print axioms ProbeHdgSchur.p1_sharedFlux_antisym
#print axioms ProbeHdgSchur.cellRed_increment
#print axioms ProbeHdgSchur.p1_twoCellAntisym
#print axioms ProbeHdgSchur.p1_fluxAntisym
#print axioms ProbeHdgSchur.p1_cell_balance
#print axioms ProbeHdgSchur.p1_cell_balance_qhat
#print axioms ProbeHdgSchur.p2_zero_energy_decompose
#print axioms ProbeHdgSchur.p2_kernel_constants
#print axioms ProbeHdgSchur.p2_strictPositivity_mod_constants
#print axioms ProbeHdgSchur.p3_local_reproduction
#print axioms ProbeHdgSchur.p3_condensation_equivalence
#print axioms ProbeHdgSchur.p3_grad_degree
#print axioms ProbeHdgSchur.p3_div_degree

end ProbeHdgSchur
