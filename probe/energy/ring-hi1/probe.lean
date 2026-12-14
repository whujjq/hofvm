import Mathlib

open Matrix

set_option maxHeartbeats 800000

/-!
# ring-hi1 — 环三角形 P2 梯度能量（SM-VFVM 严格升阶，控制组）：P1–P4 形式化探针

候选规格：`probe/energy/ring-hi1/spec.md`；数学论证：同目录 `proof-sketch.md`（规则 1）。

* **P1** 能量梯度 = 单值面通量 + 两胞（两端）反对称（结构恒等式）：
  `grad_eq_directional`（F = ∂E/∂u，HasDerivAt 方向导数刻画）、`gradE_eq_contrib_sum`
  （每面一个标量 f_α）、`contrib_antisym`（δ 行 ±1 两端反号）、`contrib_telescope` /
  `global_conservation`（行和零 ⇒ 望远镜守恒，κ 行 (1,−2,1) 同样成立）、
  `stiffness_transpose`（K = Σ DᵀHD，H_T 对称 ⇒ K 对称白送）。
* **P2** 核刻画 / 条件正定（显式 binder：hK_pos = 面空间 K 正定；hconn = 模板连通性；
  hrow = 行和为零，具体 δ/κ 面基已证）：`energy_zero_iff_const`、`energy_pos_of_nonconst`。
* **P3** 多项式复现：`q1_delta_exact` / `q1_kappa_exact`（沿棱中心差分/二阶差分对二次精确）、
  `quad2_p2_unisolvence`（非退化三角形 6 点对二次场 unisolvent）、
  `quad2_reproduction`（6 点插值复现二次场，残差 = 0）。
* **P4** 参数清单空：`parameter_free`（定义层，能量只含 D、K、u）。
* **证反（spec §1 伪断言）**：`spec_affine_bijection_false` —「6 点值 ↔ (δ,κ)₆ 仿射双射」
  为假：面基量平移不变 ⇒ 核含常数（1 维）⇒ 非单射。`face6_kernel_eq_const` 给出核的精确
  刻画。P1–P4 不受影响（能量只用 ∇p_T；p_T 的加性常数由均值约束定死）。
* **spec 公式注记**：κ_e = u_a − 2u_m + u_b = c₂|e|²/2 = q''·|e|²/4（q'' = 2c₂ 为二阶导）；
  spec §1「κ_e = q''|e|²/2」按常规 q'' 读法差 2 倍（若 q'' 指 t² 系数则一致）。
  Lean 侧一律用显式系数陈述，无歧义。

0 `sorry` / `admit` / 自定义 `axiom`；文末 `#print axioms` 仅标准三公理。
-/

namespace RingHi1

/-! ## 0. 具体面基行：δ 型 (1,−1) 与 κ 型 (1,−2,1) -/

section FaceRows

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- δ 型面基行：δ_e = u_a − u_b 的系数行 -/
def deltaRow (a b : ι) : ι → ℝ := Pi.single a 1 + Pi.single b (-1)

/-- κ 型面基行：κ_e = u_a − 2 u_m + u_b 的系数行 -/
def kappaRow (a m b : ι) : ι → ℝ := Pi.single a 1 + Pi.single m (-2) + Pi.single b 1

/-- δ 型行和为零（望远镜来源）；与端点是否重合无关 -/
theorem sum_deltaRow (a b : ι) : ∑ i, deltaRow a b i = 0 := by
  simp [deltaRow, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq']

/-- κ 型行和为零：1 + (−2) + 1 = 0 -/
theorem sum_kappaRow (a m b : ι) : ∑ i, kappaRow a m b i = 0 := by
  simp [kappaRow, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq'] <;> norm_num

/-- δ 型两端系数恰为 ±1（SM-VFVM Eq.16 机制） -/
theorem deltaRow_endpoints (a b : ι) (hab : a ≠ b) :
    deltaRow a b a = 1 ∧ deltaRow a b b = -1 := by
  constructor <;> simp [deltaRow, Pi.single_apply, hab]

/-- δ 型：两端对同一通量 f 的贡献反号，和为 0（同一个数，不是抵消） -/
theorem deltaRow_antisym (a b : ι) (hab : a ≠ b) (f : ℝ) :
    deltaRow a b a * f + deltaRow a b b * f = 0 := by
  rw [(deltaRow_endpoints a b hab).1, (deltaRow_endpoints a b hab).2]; ring

/-- κ 型三端系数为 (1, −2, 1)（修正 spec §3 措辞：κ 行不是 ±1） -/
theorem kappaRow_values (a m b : ι) (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b) :
    kappaRow a m b a = 1 ∧ kappaRow a m b m = -2 ∧ kappaRow a m b b = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [kappaRow, Pi.single_apply, ham, hmb, hab, ne_comm]

end FaceRows

/-! ## 1. P1：F = ∂E/∂u = 单值面通量 + 两端反对称 + 望远镜守恒 -/

section P1

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- 能量 E(u) = ½ (Du)ᵀ K (Du)，δ = D u 为面基变量 -/
noncomputable def energy (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (u : ι → ℝ) : ℝ :=
  2⁻¹ * ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ u)))

/-- 每条面基变量的单标量通量 f = K (D u) -/
def faceFlux (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (u : ι → ℝ) : α → ℝ :=
  K *ᵥ (D *ᵥ u)

/-- 能量梯度 F = Dᵀ (K D u) -/
def gradE (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (u : ι → ℝ) : ι → ℝ :=
  Dᵀ *ᵥ (K *ᵥ (D *ᵥ u))

/-- 面基变量 a 对方程 i 的贡献：系数 D a i × 单值通量 f_a -/
def contrib (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (u : ι → ℝ) (a : α) (i : ι) : ℝ :=
  D a i * faceFlux D K u a

/-- P1（b）：F 逐方程 = 各面单标量贡献之和；每面只有一个数 f_a 被所有相关方程共享 -/
theorem gradE_eq_contrib_sum (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (u : ι → ℝ) (i : ι) :
    gradE D K u i = ∑ a, contrib D K u a i := by
  have h : gradE D K u i = ∑ a, faceFlux D K u a * D a i := by
    simp only [gradE, faceFlux, Matrix.mulVec_transpose, Matrix.vecMul_apply, dotProduct,
      Matrix.col_apply]
  rw [h]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- P1（c）：面基变量对两端系数反号（D a i + D a j = 0，δ 型 ±1 是特例）⇒ 两端贡献和为 0 -/
theorem contrib_antisym (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (u : ι → ℝ)
    (a : α) (i j : ι) (h : D a i + D a j = 0) :
    contrib D K u a i + contrib D K u a j = 0 := by
  simp only [contrib]
  rw [← add_mul, h, zero_mul]

/-- P1（d）：行和为零的面基变量（δ 行 (1,−1)、κ 行 (1,−2,1)）对全部方程的贡献望远镜归零 -/
theorem contrib_telescope (D : Matrix α ι ℝ) (K : Matrix α α ℝ)
    (hrow : ∀ a : α, ∑ i, D a i = 0) (u : ι → ℝ) (a : α) :
    ∑ i, contrib D K u a i = 0 := by
  simp only [contrib]
  rw [← Finset.sum_mul, hrow a]
  ring

/-- P1（d′）：全局守恒 = 望远镜和：Σ_i F_i = 0 -/
theorem global_conservation (D : Matrix α ι ℝ) (K : Matrix α α ℝ)
    (hrow : ∀ a : α, ∑ i, D a i = 0) (u : ι → ℝ) :
    ∑ i, gradE D K u i = 0 := by
  rw [Finset.sum_congr rfl (fun i _ => gradE_eq_contrib_sum D K u i)]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ => contrib_telescope D K hrow u a

/-! ### P1（a）：F = ∂E/∂u 的方向导数刻画 -/

lemma dotProduct_add_left {m : Type} [Fintype m] (u v w : m → ℝ) :
    (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w := by
  rw [dotProduct_comm (u + v) w, dotProduct_add, dotProduct_comm w u, dotProduct_comm w v]

lemma dotProduct_smul_left {m : Type} [Fintype m] (t : ℝ) (u w : m → ℝ) :
    (t • u) ⬝ᵥ w = t * (u ⬝ᵥ w) := by
  rw [dotProduct_comm (t • u) w, dotProduct_smul, dotProduct_comm w u, smul_eq_mul]

/-- K 对称时双线性型对称：y ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ (K *ᵥ y) -/
lemma dotProduct_K_symm {α : Type} [Fintype α] (K : Matrix α α ℝ) (hK : K = Kᵀ)
    (x y : α → ℝ) : y ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ (K *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hK, dotProduct_comm (K *ᵥ y) x]

/-- 二次型展开（K 对称）：(x+ty)ᵀK(x+ty) = xᵀKx + 2t·xᵀKy + t²·yᵀKy -/
lemma quad_expand {α : Type} [Fintype α] (K : Matrix α α ℝ) (hK : K = Kᵀ)
    (x y : α → ℝ) (t : ℝ) :
    (x + t • y) ⬝ᵥ (K *ᵥ (x + t • y))
      = x ⬝ᵥ (K *ᵥ x) + 2 * t * (x ⬝ᵥ (K *ᵥ y)) + t^2 * (y ⬝ᵥ (K *ᵥ y)) := by
  have h1 : K *ᵥ (x + t • y) = K *ᵥ x + t • (K *ᵥ y) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [h1, dotProduct_add, dotProduct_add_left, dotProduct_add_left]
  simp only [dotProduct_smul, dotProduct_smul_left, smul_eq_mul]
  rw [dotProduct_K_symm K hK y x]
  ring

/-- 能量沿方向的二次展开：E(u + t v) = E(u) + t·(Du ⬝ᵥ K Dv) + t²·E(v) -/
lemma energy_expand (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (hK : K = Kᵀ)
    (u v : ι → ℝ) (t : ℝ) :
    energy D K (u + t • v)
      = energy D K u + t * ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v))) + t * t * energy D K v := by
  simp only [energy]
  have hD : D *ᵥ (u + t • v) = D *ᵥ u + t • (D *ᵥ v) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hD, quad_expand K hK]
  field_simp; try ring

/-- 梯度恒等式的点积形态：⟨F u, v⟩ = (Du) ⬝ᵥ K (Dv) -/
lemma gradE_dot (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (hK : K = Kᵀ) (u v : ι → ℝ) :
    gradE D K u ⬝ᵥ v = (D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v)) := by
  rw [gradE, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  exact dotProduct_K_symm K hK (D *ᵥ u) (D *ᵥ v)

/-- P1（a）主定理：F = ∂E/∂u —— t ↦ E(u+tv) 在 0 处的方向导数恰为 F(u)·v -/
theorem grad_eq_directional (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (hK : K = Kᵀ)
    (u v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => energy D K (u + t • v)) (gradE D K u ⬝ᵥ v) 0 := by
  have hexp : (fun t : ℝ => energy D K (u + t • v))
      = fun t : ℝ =>
          energy D K u + t * ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v))) + t * t * energy D K v :=
    funext fun t => energy_expand D K hK u v t
  rw [hexp]
  have hderiv : HasDerivAt
      (fun t : ℝ => energy D K u + t * ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v))) + t * t * energy D K v)
      (((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v))) + 2 * 0 * energy D K v) 0 := by
    have p1 := HasDerivAt.add (hasDerivAt_const (0 : ℝ) (energy D K u))
      ((hasDerivAt_id' (0:ℝ)).mul
        (hasDerivAt_const (0 : ℝ) ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v)))))
    have p2 := ((hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_id' (0:ℝ))).mul
      (hasDerivAt_const (0 : ℝ) (energy D K v))
    refine (HasDerivAt.add p1 p2).congr_deriv ?_
    ring
  refine hderiv.congr_deriv ?_
  rw [← gradE_dot D K hK u v]
  ring

/-! ### P1（e）：K = Σ_T D_Tᵀ H_T D_T，H_T 对称 ⇒ K 对称（"Hessian 对称白送"） -/

variable {τ β : Type} [Fintype τ] [Fintype β]

/-- 单元刚度阵聚合：K = Σ_T D_Tᵀ H_T D_T（D_T : 全局面基数据 → T 的局部面基数据） -/
def stiffness (DT : τ → Matrix β α ℝ) (HT : τ → Matrix β β ℝ) : Matrix α α ℝ :=
  ∑ t, (DT t)ᵀ * HT t * DT t

theorem stiffness_transpose (DT : τ → Matrix β α ℝ) (HT : τ → Matrix β β ℝ)
    (hH : ∀ t, (HT t)ᵀ = HT t) : (stiffness DT HT)ᵀ = stiffness DT HT := by
  simp only [stiffness, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  calc
    ((DT t)ᵀ * HT t * DT t)ᵀ = (DT t)ᵀ * ((DT t)ᵀ * HT t)ᵀ := by
        rw [Matrix.transpose_mul]
    _ = (DT t)ᵀ * ((HT t)ᵀ * ((DT t)ᵀ)ᵀ) := by rw [Matrix.transpose_mul]
    _ = (DT t)ᵀ * (HT t * DT t) := by rw [hH, Matrix.transpose_transpose]
    _ = (DT t)ᵀ * HT t * DT t := by rw [← Matrix.mul_assoc]

end P1

/-! ## 2. P2：核恰为常数 / 条件正定（binder：K 正定 + 模板连通性 + 行和零） -/

section P2

variable {ι α : Type} [Fintype ι] [Fintype α]

variable (D : Matrix α ι ℝ) (K : Matrix α α ℝ)

-- **binder hK_pos**：面空间刚度阵 K 正定。
-- 物理来源：Λ_T ≻ 0 + 局部映射 A_T 满秩 + 形状正则；显式谱常数见雾区 E3（未证，
-- 须入 assumption-ledger，且不得写成 h 依赖常数）。
variable (hK_pos : ∀ x : α → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (K *ᵥ x))

-- **binder hconn**：模板连通性（离散 Poincaré）：面基数据全零 ⇒ u 为全局常数。
-- 注意：这是关于提取映射 D 的核的假设；结论是能量 E 的核——由 hK_pos 把 E 的核换成
-- D 的核之后才使用，**没有把结论当假设**。
variable (hconn : ∀ u : ι → ℝ, D *ᵥ u = 0 → ∃ c : ℝ, ∀ i, u i = c)

-- **前提 hrow**：面基提取矩阵行和为零（对具体 δ/κ 面基已证：sum_deltaRow / sum_kappaRow）。
variable (hrow : ∀ a : α, ∑ i, D a i = 0)

-- 本 Lean 版本：theorem 仅按陈述自动捕获 section variable，证明体引用不捕获。
-- include 强制绑定三个 binder（保留 variable 呈现假设的形式）。
include hK_pos hconn hrow

/-- 常数场的面基数据为零（行和零 ⇒ 平移不变的离散形态） -/
theorem faceData_const (c : ℝ) : D *ᵥ (fun _ : ι => c) = 0 := by
  funext a
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Pi.zero_apply]
  rw [← Finset.sum_mul, hrow a]
  ring

/-- 常数模 ∈ ker E（无 binder 可证的部分：核至少含常数） -/
theorem const_mem_ker (c : ℝ) : energy D K (fun _ : ι => c) = 0 := by
  simp only [energy, faceData_const D K hK_pos hconn hrow c]
  simp [dotProduct]

/-- K 正定时 E 的核 = D 的核（E(u)=0 ⇔ δ=Du=0） -/
theorem energy_zero_iff_faceData_zero (u : ι → ℝ) :
    energy D K u = 0 ↔ D *ᵥ u = 0 := by
  constructor
  · intro h
    have hq : (D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ u)) = 0 := by
      simp only [energy] at h
      rw [mul_eq_zero] at h
      exact h.resolve_left (by norm_num)
    by_contra hne
    exact (ne_of_gt (hK_pos (D *ᵥ u) hne)) hq
  · intro h
    simp only [energy]
    rw [h]
    simp [dotProduct]

/-- **P2 主定理**：核恰为全局常数（连通网格上无棋盘模）：
E(u) = 0 ⇔ u 为常数。⇒ 凸二次型去常数模后正定（条件正定）。 -/
theorem energy_zero_iff_const (u : ι → ℝ) :
    energy D K u = 0 ↔ ∃ c : ℝ, ∀ i, u i = c := by
  constructor
  · intro h
    exact hconn u ((energy_zero_iff_faceData_zero D K hK_pos hconn hrow u).mp h)
  · rintro ⟨c, hc⟩
    have : u = fun _ => c := funext fun i => hc i
    rw [this]
    exact const_mem_ker D K hK_pos hconn hrow c

/-- **P2 推论**：非常数场能量严格为正（条件正定的正性半边） -/
theorem energy_pos_of_nonconst (u : ι → ℝ) (hnon : ¬ ∃ c : ℝ, ∀ i, u i = c) :
    0 < energy D K u := by
  by_contra hle
  have hle' : energy D K u ≤ 0 := le_of_not_gt hle
  have hnn : 0 ≤ energy D K u := by
    by_cases hx : D *ᵥ u = 0
    · have h0 : energy D K u = 0 :=
        (energy_zero_iff_faceData_zero D K hK_pos hconn hrow u).2 hx
      linarith
    · have hq := hK_pos (D *ᵥ u) hx
      simp only [energy]
      positivity
  have heq : energy D K u = 0 := by linarith
  exact hnon ((energy_zero_iff_const D K hK_pos hconn hrow u).mp heq)

/-- P2 辅助：E 处处非负（凸性半边） -/
theorem energy_nonneg (u : ι → ℝ) : 0 ≤ energy D K u := by
  by_cases hx : D *ᵥ u = 0
  · have h0 : energy D K u = 0 := (energy_zero_iff_faceData_zero D K hK_pos hconn hrow u).2 hx
    linarith
  · have hq := hK_pos (D *ᵥ u) hx
    simp only [energy]
    positivity

end P2

/-! ## 3. P3：多项式复现（reproduction） -/

section P3

/-- 一维二次场 q(t) = c₀ + c₁ t + c₂ t² -/
def q1 (c0 c1 c2 : ℝ) (t : ℝ) : ℝ := c0 + c1 * t + c2 * t^2

/-- 中心差分对二次场精确：q(a) − q(b) = (a−b)·(c₁ + c₂(a+b)) -/
theorem q1_delta_exact (c0 c1 c2 a b : ℝ) :
    q1 c0 c1 c2 a - q1 c0 c1 c2 b = (a - b) * (c1 + c2 * (a + b)) := by
  simp only [q1]
  ring

/-- 中心差分 = 中点导数 × 棱长：q(a) − q(b) = (a−b)·q'((a+b)/2)，q'(t) = c₁ + 2c₂t -/
theorem q1_delta_exact_deriv (c0 c1 c2 a b : ℝ) :
    q1 c0 c1 c2 a - q1 c0 c1 c2 b = (a - b) * (c1 + 2 * c2 * ((a + b) / 2)) := by
  have h := q1_delta_exact c0 c1 c2 a b
  rw [h]
  field_simp

/-- 二阶差分对二次场精确：κ = q(a) − 2q((a+b)/2) + q(b) = c₂(a−b)²/2 -/
theorem q1_kappa_exact (c0 c1 c2 a b : ℝ) :
    q1 c0 c1 c2 a - 2 * q1 c0 c1 c2 ((a + b) / 2) + q1 c0 c1 c2 b
      = c2 * (a - b)^2 / 2 := by
  simp only [q1]
  field_simp; try ring

/-- κ 与二阶导的换算：q'' = 2c₂ ⇒ κ = q''·(a−b)²/4（spec §1 写 /2，按常规 q'' 读法差 2 倍） -/
theorem q1_kappa_qpp (c0 c1 c2 a b : ℝ) :
    q1 c0 c1 c2 a - 2 * q1 c0 c1 c2 ((a + b) / 2) + q1 c0 c1 c2 b
      = (2 * c2) * (a - b)^2 / 4 := by
  simp only [q1]
  field_simp; try ring

/-! ### 2D：六点 unisolvency ⇒ 复现 -/

/-- 二维二次场 q(x,y) = k₀ + k₁x + k₂y + k₃x² + k₄xy + k₅y² -/
def q2 (k0 k1 k2 k3 k4 k5 : ℝ) (x y : ℝ) : ℝ :=
  k0 + k1 * x + k2 * y + k3 * x^2 + k4 * x * y + k5 * y^2

/-- q 的二次部 𝒫(v) = k₃v₁² + k₄v₁v₂ + k₅v₂² -/
def Pfun (k3 k4 k5 : ℝ) (x y : ℝ) : ℝ := k3 * x^2 + k4 * x * y + k5 * y^2

/-- 棱中点 -/
noncomputable def midP (A B : ℝ × ℝ) : ℝ × ℝ := ((A.1 + B.1) / 2, (A.2 + B.2) / 2)

/-- 中点恒等式（清分母形态）：2·(q(A) − 2q(mid A B) + q(B)) = 𝒫(A−B) -/
theorem q2_midpoint (k0 k1 k2 k3 k4 k5 : ℝ) (A B : ℝ × ℝ) :
    2 * (q2 k0 k1 k2 k3 k4 k5 A.1 A.2
        - 2 * q2 k0 k1 k2 k3 k4 k5 (midP A B).1 (midP A B).2
        + q2 k0 k1 k2 k3 k4 k5 B.1 B.2)
      = Pfun k3 k4 k5 (A.1 - B.1) (A.2 - B.2) := by
  simp only [q2, Pfun, midP]
  field_simp; try ring

/-- 𝒫 是偶函数（齐次二次） -/
theorem Pfun_even (k3 k4 k5 : ℝ) (x y : ℝ) :
    Pfun k3 k4 k5 (-x) (-y) = Pfun k3 k4 k5 x y := by
  simp only [Pfun]
  ring

/-- 𝒫 的齐次组合恒等式：𝒫(sv+tw) = s²𝒫(v) + t²𝒫(w) + st·(2k₃v₁w₁ + k₄(v₁w₂+v₂w₁) + 2k₅v₂w₂) -/
theorem Pfun_combo (k3 k4 k5 : ℝ) (s t x1 y1 x2 y2 : ℝ) :
    Pfun k3 k4 k5 (s * x1 + t * x2) (s * y1 + t * y2)
      = s^2 * Pfun k3 k4 k5 x1 y1 + t^2 * Pfun k3 k4 k5 x2 y2
        + s * t * (2 * k3 * x1 * x2 + k4 * (x1 * y2 + y1 * x2) + 2 * k5 * y1 * y2) := by
  simp only [Pfun]
  ring

/-- **P3 主定理（6 点 unisolvency）**：二次函数在非退化三角形的 3 顶点 + 3 棱中点处
取零 ⇒ 系数全零。证明见 proof-sketch.md §3(b)：中点恒等式清二次部（𝒫(v)=𝒫(w)=𝒫(v+w)=0
⇒ B_𝒫(v,w)=0 ⇒ 𝒫(sv+tw)≡0 ⇒ k₃=k₄=k₅=0），再由 3 顶点方程清仿射部。 -/
theorem quad2_p2_unisolvence (k0 k1 k2 k3 k4 k5 : ℝ) (A B C : ℝ × ℝ)
    (hdet : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0)
    (hA : q2 k0 k1 k2 k3 k4 k5 A.1 A.2 = 0)
    (hB : q2 k0 k1 k2 k3 k4 k5 B.1 B.2 = 0)
    (hC : q2 k0 k1 k2 k3 k4 k5 C.1 C.2 = 0)
    (hAB : q2 k0 k1 k2 k3 k4 k5 (midP A B).1 (midP A B).2 = 0)
    (hBC : q2 k0 k1 k2 k3 k4 k5 (midP B C).1 (midP B C).2 = 0)
    (hCA : q2 k0 k1 k2 k3 k4 k5 (midP C A).1 (midP C A).2 = 0) :
    k3 = 0 ∧ k4 = 0 ∧ k5 = 0 ∧ k0 = 0 ∧ k1 = 0 ∧ k2 = 0 := by
  -- 节点方程组合出三点二阶差分 = 0
  have hAB0 : q2 k0 k1 k2 k3 k4 k5 A.1 A.2
      - 2 * q2 k0 k1 k2 k3 k4 k5 (midP A B).1 (midP A B).2
      + q2 k0 k1 k2 k3 k4 k5 B.1 B.2 = 0 := by rw [hA, hAB, hB]; ring
  have hBC0 : q2 k0 k1 k2 k3 k4 k5 B.1 B.2
      - 2 * q2 k0 k1 k2 k3 k4 k5 (midP B C).1 (midP B C).2
      + q2 k0 k1 k2 k3 k4 k5 C.1 C.2 = 0 := by rw [hB, hBC, hC]; ring
  have hCA0 : q2 k0 k1 k2 k3 k4 k5 C.1 C.2
      - 2 * q2 k0 k1 k2 k3 k4 k5 (midP C A).1 (midP C A).2
      + q2 k0 k1 k2 k3 k4 k5 A.1 A.2 = 0 := by rw [hC, hCA, hA]; ring
  -- 二次部三值为零
  have hPu : Pfun k3 k4 k5 (A.1 - B.1) (A.2 - B.2) = 0 := by
    have := q2_midpoint k0 k1 k2 k3 k4 k5 A B
    rw [hAB0] at this
    linarith
  have hPw : Pfun k3 k4 k5 (B.1 - C.1) (B.2 - C.2) = 0 := by
    have := q2_midpoint k0 k1 k2 k3 k4 k5 B C
    rw [hBC0] at this
    linarith
  have hPsum : Pfun k3 k4 k5 (C.1 - A.1) (C.2 - A.2) = 0 := by
    have := q2_midpoint k0 k1 k2 k3 k4 k5 C A
    rw [hCA0] at this
    linarith
  -- 记 v = A−B, w = B−C；C−A = −(v+w)；𝒫 偶 ⇒ 𝒫(v+w) = 0
  set u1 : ℝ := A.1 - B.1 with hu1
  set u2 : ℝ := A.2 - B.2 with hu2
  set w1 : ℝ := B.1 - C.1 with hw1
  set w2 : ℝ := B.2 - C.2 with hw2
  have hCA1 : C.1 - A.1 = -(u1 + w1) := by rw [hu1, hw1]; ring
  have hCA2 : C.2 - A.2 = -(u2 + w2) := by rw [hu2, hw2]; ring
  have hPv : Pfun k3 k4 k5 u1 u2 = 0 := by rw [hu1, hu2]; exact hPu
  have hPw' : Pfun k3 k4 k5 w1 w2 = 0 := by rw [hw1, hw2]; exact hPw
  have hPsum' : Pfun k3 k4 k5 (u1 + w1) (u2 + w2) = 0 := by
    rw [hCA1, hCA2] at hPsum
    rw [Pfun_even] at hPsum
    exact hPsum
  -- 交叉项为零：𝒫(v+w) − 𝒫(v) − 𝒫(w) = 2B_𝒫(v,w) = 0
  have hcross : 2 * k3 * u1 * w1 + k4 * (u1 * w2 + u2 * w1) + 2 * k5 * u2 * w2 = 0 := by
    have h1 := Pfun_combo k3 k4 k5 1 1 u1 u2 w1 w2
    simp only [one_pow, one_mul] at h1
    nlinarith
  -- det(v,w) = det(B−A, C−A) ≠ 0
  have hD0 : u1 * w2 - u2 * w1
      = (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := by
    rw [hu1, hu2, hw1, hw2]; ring
  have hD0ne : u1 * w2 - u2 * w1 ≠ 0 := by rw [hD0]; exact hdet
  have hsq : 0 < (u1 * w2 - u2 * w1)^2 := sq_pos_of_ne_zero hD0ne
  -- 齐次组合恒等式对一切 s,t：𝒫(sv+tw) = 0
  have hzero : ∀ s t : ℝ, Pfun k3 k4 k5 (s * u1 + t * w1) (s * u2 + t * w2) = 0 := by
    intro s t
    have h1 := Pfun_combo k3 k4 k5 s t u1 u2 w1 w2
    rw [h1, hPv, hPw', hcross]
    ring
  -- k₃ = 0：组合 (s,t) = (w₂, −u₂) ⇒ 𝒫(D,0) = k₃D² = 0
  have hk3 : k3 = 0 := by
    have hz := hzero w2 (-u2)
    have n1 : w2 * u1 + -u2 * w1 = u1 * w2 - u2 * w1 := by ring
    have n2 : w2 * u2 + -u2 * w2 = (0:ℝ) := by ring
    rw [n1, n2] at hz
    have hz' : Pfun k3 k4 k5 (u1 * w2 - u2 * w1) 0 = k3 * (u1 * w2 - u2 * w1) ^ 2 := by
      simp [Pfun]
    rw [hz'] at hz
    by_contra hn
    exact absurd hz (mul_ne_zero hn (ne_of_gt hsq))
  -- k₅ = 0：组合 (s,t) = (−w₁, u₁) ⇒ 𝒫(0,D) = k₅D² = 0
  have hk5 : k5 = 0 := by
    have hz := hzero (-w1) u1
    have n1 : -w1 * u1 + u1 * w1 = (0:ℝ) := by ring
    have n2 : -w1 * u2 + u1 * w2 = u1 * w2 - u2 * w1 := by ring
    rw [n1, n2] at hz
    have hz' : Pfun k3 k4 k5 0 (u1 * w2 - u2 * w1) = k5 * (u1 * w2 - u2 * w1) ^ 2 := by
      simp [Pfun]
    rw [hz'] at hz
    by_contra hn
    exact absurd hz (mul_ne_zero hn (ne_of_gt hsq))
  -- k₄ = 0：组合到 (D,D) ⇒ (k₃+k₄+k₅)D² = 0
  have hk4 : k4 = 0 := by
    have hz := hzero (w2 - w1) (u1 - u2)
    have n1 : (w2 - w1) * u1 + (u1 - u2) * w1 = u1 * w2 - u2 * w1 := by ring
    have n2 : (w2 - w1) * u2 + (u1 - u2) * w2 = u1 * w2 - u2 * w1 := by ring
    rw [n1, n2] at hz
    have hz' : Pfun k3 k4 k5 (u1 * w2 - u2 * w1) (u1 * w2 - u2 * w1)
        = (k3 + k4 + k5) * (u1 * w2 - u2 * w1) ^ 2 := by
      simp only [Pfun]
      ring
    rw [hz'] at hz
    rw [mul_eq_zero] at hz
    rcases hz with h | h
    · linarith
    · exact absurd h (ne_of_gt hsq)
  -- 仿射部：三顶点方程 + det ≠ 0 ⇒ k₀=k₁=k₂=0
  have aA : k0 + k1 * A.1 + k2 * A.2 = 0 := by
    rw [← hA]; simp only [q2, hk3, hk4, hk5]; ring
  have aB : k0 + k1 * B.1 + k2 * B.2 = 0 := by
    rw [← hB]; simp only [q2, hk3, hk4, hk5]; ring
  have aC : k0 + k1 * C.1 + k2 * C.2 = 0 := by
    rw [← hC]; simp only [q2, hk3, hk4, hk5]; ring
  have dAB : k1 * u1 + k2 * u2 = 0 := by
    rw [hu1, hu2]; linear_combination aA - aB
  have dBC : k1 * w1 + k2 * w2 = 0 := by
    rw [hw1, hw2]; linear_combination aB - aC
  have hk1 : k1 = 0 := by
    have e : k1 * (u1 * w2 - u2 * w1) = 0 := by
      linear_combination w2 * dAB - u2 * dBC
    by_contra hn
    exact absurd e (mul_ne_zero hn hD0ne)
  have hk2 : k2 = 0 := by
    have e : k2 * (u1 * w2 - u2 * w1) = 0 := by
      linear_combination -(w1 * dAB) + u1 * dBC
    by_contra hn
    exact absurd e (mul_ne_zero hn hD0ne)
  have hk0 : k0 = 0 := by
    rw [hk1, hk2] at aA
    linarith
  exact ⟨hk3, hk4, hk5, hk0, hk1, hk2⟩

/-- 差系数场 = 两场之差（q2 对系数线性） -/
theorem q2_sub (k0 k1 k2 k3 k4 k5 l0 l1 l2 l3 l4 l5 : ℝ) (x y : ℝ) :
    q2 (k0 - l0) (k1 - l1) (k2 - l2) (k3 - l3) (k4 - l4) (k5 - l5) x y
      = q2 k0 k1 k2 k3 k4 k5 x y - q2 l0 l1 l2 l3 l4 l5 x y := by
  simp only [q2]
  ring

/-- **P3 复现**：两个二次场在非退化三角形 6 个 P2 节点处取值相同 ⇒ 处处相等。
即 6 点插值对二次场逐点精确，复现残差 = 0。 -/
theorem quad2_reproduction (k0 k1 k2 k3 k4 k5 l0 l1 l2 l3 l4 l5 : ℝ) (A B C : ℝ × ℝ)
    (hdet : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0)
    (hA : q2 k0 k1 k2 k3 k4 k5 A.1 A.2 = q2 l0 l1 l2 l3 l4 l5 A.1 A.2)
    (hB : q2 k0 k1 k2 k3 k4 k5 B.1 B.2 = q2 l0 l1 l2 l3 l4 l5 B.1 B.2)
    (hC : q2 k0 k1 k2 k3 k4 k5 C.1 C.2 = q2 l0 l1 l2 l3 l4 l5 C.1 C.2)
    (hAB : q2 k0 k1 k2 k3 k4 k5 (midP A B).1 (midP A B).2
        = q2 l0 l1 l2 l3 l4 l5 (midP A B).1 (midP A B).2)
    (hBC : q2 k0 k1 k2 k3 k4 k5 (midP B C).1 (midP B C).2
        = q2 l0 l1 l2 l3 l4 l5 (midP B C).1 (midP B C).2)
    (hCA : q2 k0 k1 k2 k3 k4 k5 (midP C A).1 (midP C A).2
        = q2 l0 l1 l2 l3 l4 l5 (midP C A).1 (midP C A).2) :
    ∀ x y : ℝ, q2 k0 k1 k2 k3 k4 k5 x y = q2 l0 l1 l2 l3 l4 l5 x y := by
  have dA : q2 (k0 - l0) (k1 - l1) (k2 - l2) (k3 - l3) (k4 - l4) (k5 - l5) A.1 A.2 = 0 := by
    rw [q2_sub, hA]; ring
  have dB : q2 (k0 - l0) (k1 - l1) (k2 - l2) (k3 - l3) (k4 - l4) (k5 - l5) B.1 B.2 = 0 := by
    rw [q2_sub, hB]; ring
  have dC : q2 (k0 - l0) (k1 - l1) (k2 - l2) (k3 - l3) (k4 - l4) (k5 - l5) C.1 C.2 = 0 := by
    rw [q2_sub, hC]; ring
  have dAB' : q2 (k0 - l0) (k1 - l1) (k2 - l2) (k3 - l3) (k4 - l4) (k5 - l5)
      (midP A B).1 (midP A B).2 = 0 := by
    rw [q2_sub, hAB]; ring
  have dBC' : q2 (k0 - l0) (k1 - l1) (k2 - l2) (k3 - l3) (k4 - l4) (k5 - l5)
      (midP B C).1 (midP B C).2 = 0 := by
    rw [q2_sub, hBC]; ring
  have dCA' : q2 (k0 - l0) (k1 - l1) (k2 - l2) (k3 - l3) (k4 - l4) (k5 - l5)
      (midP C A).1 (midP C A).2 = 0 := by
    rw [q2_sub, hCA]; ring
  obtain ⟨e3, e4, e5, e0, e1, e2⟩ :=
    quad2_p2_unisolvence (k0 - l0) (k1 - l1) (k2 - l2) (k3 - l3) (k4 - l4) (k5 - l5)
      A B C hdet dA dB dC dAB' dBC' dCA'
  have r0 : k0 = l0 := by linarith
  have r1 : k1 = l1 := by linarith
  have r2 : k2 = l2 := by linarith
  have r3 : k3 = l3 := by linarith
  have r4 : k4 = l4 := by linarith
  have r5 : k5 = l5 := by linarith
  intro x y
  simp only [q2, r0, r1, r2, r3, r4, r5]

end P3

/-! ## 4. P4：参数清单（空） -/

section P4

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- **P4**：能量二次型不含任何自由参数——只由面基提取 D（网格几何/拓扑）、
刚度阵 K（= Σ DᵀHD，Λ_T 定标）与场值 u 决定；定义层检查，无任何自由标量。 -/
theorem parameter_free (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (u : ι → ℝ) :
    energy D K u = 2⁻¹ * ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ u))) := rfl

end P4

/-! ## 5. 证反：spec §1「6 点值 ↔ (δ,κ)₆ 仿射双射」为假 -/

section SpecCounterexample

/-- 核刻画：六面基量 (δ_ab,κ_ab,δ_bc,κ_bc,δ_ca,κ_ca) 全零 ⇒ 六点值全相等（核 = 常数向量，
1 维）⇒ 映射非单射。 -/
theorem face6_kernel_eq_const
    (ua ub uc mab mbc mca : ℝ)
    (hδab : ua - ub = 0) (hκab : ua - 2 * mab + ub = 0)
    (hδbc : ub - uc = 0) (hκbc : ub - 2 * mbc + uc = 0)
    (_hδca : uc - ua = 0) (hκca : uc - 2 * mca + ua = 0) :
    ua = ub ∧ ub = uc ∧ mab = ua ∧ mbc = ua ∧ mca = ua := by
  have e1 : ua = ub := by linarith
  have e2 : ub = uc := by linarith
  have e3 : mab = ua := by nlinarith
  have e4 : mbc = ua := by nlinarith
  have e5 : mca = ua := by nlinarith
  exact ⟨e1, e2, e3, e4, e5⟩

/-- 平移不变性：所有点值加同一常数，六面基量不变（δ: 1−1=0；κ: 1−2+1=0） -/
theorem face6_translation_invariant (ua ub uc mab mbc mca c : ℝ) :
    (ua + c) - (ub + c) = ua - ub ∧
    (ua + c) - 2 * (mab + c) + (ub + c) = ua - 2 * mab + ub ∧
    (ub + c) - (uc + c) = ub - uc ∧
    (ub + c) - 2 * (mbc + c) + (uc + c) = ub - 2 * mbc + uc ∧
    (uc + c) - (ua + c) = uc - ua ∧
    (uc + c) - 2 * (mca + c) + (ua + c) = uc - 2 * mca + ua := by
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **证反定理**：6 点值 ↦ 6 面基量 不是单射（故 spec §1「仿射双射」为假）。
反例：常数向量 0 与 1 给出相同面基数据，但值向量不同。 -/
theorem spec_affine_bijection_false :
    ∃ u v : Fin 6 → ℝ, u ≠ v ∧
      u 0 - u 1 = v 0 - v 1 ∧
      u 0 - 2 * u 3 + u 1 = v 0 - 2 * v 3 + v 1 ∧
      u 1 - u 2 = v 1 - v 2 ∧
      u 1 - 2 * u 4 + u 2 = v 1 - 2 * v 4 + v 2 ∧
      u 2 - u 0 = v 2 - v 0 ∧
      u 2 - 2 * u 5 + u 0 = v 2 - 2 * v 5 + v 0 := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  all_goals norm_num

end SpecCounterexample

/-! ## 6. 公理审计（仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms RingHi1.gradE_eq_contrib_sum
#print axioms RingHi1.contrib_antisym
#print axioms RingHi1.global_conservation
#print axioms RingHi1.grad_eq_directional
#print axioms RingHi1.stiffness_transpose
#print axioms RingHi1.const_mem_ker
#print axioms RingHi1.energy_zero_iff_const
#print axioms RingHi1.energy_pos_of_nonconst
#print axioms RingHi1.q1_kappa_exact
#print axioms RingHi1.quad2_p2_unisolvence
#print axioms RingHi1.quad2_reproduction
#print axioms RingHi1.parameter_free
#print axioms RingHi1.face6_kernel_eq_const
#print axioms RingHi1.spec_affine_bijection_false

end RingHi1
