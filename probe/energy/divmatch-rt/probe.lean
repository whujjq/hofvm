import Mathlib

open scoped Matrix

/-!
# probe/energy/divmatch-rt/probe.lean —— div 匹配 RT 互补能量（mimetic-flux 1/12 死因修复版）

候选规格 `probe/energy/divmatch-rt/spec.md`（mathSketch 补全节含完整数学论证，规则 1 先行）。
能量 `E(q) = ½ qᵀ W q`（`W` SPD）；硬约束 `Bᵀ q = f`，r+1 条/胞（χ ∈ P_r，div 匹配）；
KKT ⇒ `q = W⁻¹ B u`、凝聚 `A = Bᵀ W⁻¹ B`、`A u = f`。

**形式化模型（诚实边界）**：r=1 规范形（死因回归配置 RT₁/P₁，矩空间 `Fin 2`：e₀=常数矩、
e₁=线性矩）。行集 `B`：面矩行 (σ,i) = 矩跳跃 `u_{L,i} - u_{R,i}`（div 匹配：两矩都可见；
仿射一致网格的典范化）+ 气泡行 (K) = 线性矩 `u_{K,1}`（常数模正交补的探测）。
对照行集 `B0`（mimetic-flux 行集）：仅 χ=1 均值跳跃行。抽象跳跃/气泡模型 **不是** RT 单元
理论的形式化——`div RT_r = P_r`、`∇P_{r+1} ⊂ RT_r`、h 一致 λ₂ 界（M2）均为 D 类缺口，
见 verdict；本探针证的是它们的代数内核（结构恒等式、核刻画、L² 正交复现、1/12 精确回归）。

## 数学论证（规则 1；详见 spec §mathSketch 补全）

**P1。** `F̂^i_{K,σ} = ε_{Kσ} q_σ^i`（单值面自由度 + 定向）⇒ 两胞反号恒等 `F̂_K + F̂_L = 0`；
`E` 一阶变分 `E(q+v)-E(q) = (Wq)·v + ½vᵀWv` ⇒ `∇E = Wq`；KKT 驻点 `Wq = Bu` ⇒
`q = W⁻¹Bu`，面矩即单值面通量；`∂Ê/∂u = Au = Bᵀq`，胞行 = 散度矩 = 源（解上）；
j=0 行（χ=1）= 守恒 `Σ_σ ±q_σ^0 = (f,1)_K`；j=1 行 = div 匹配新增行（mimetic-flux 缺失项）。

**P2。** `uᵀAu = (Bu)ᵀW⁻¹(Bu)`，W SPD ⇒ `uᵀAu = 0 ↔ Bu = 0`、`ker A = ker B`。
`Bu = 0`：面行 + 矩族分离 ⇒ 全场同一矩向量 v（连通）；气泡行 ⇒ v = 常数模。
⇒ `ker B = 常数模`（纯 Neumann：边界面矩固定、内面行成对相消）；Dirichlet 面矩代入
（单侧边界行）⇒ `ker = 0` ⇒ A SPD。对照：行集只有 χ=1（`B0`）⇒ 全场 e₁ 模是核中
非常数模（1/12 缺陷的藏身处）——div 匹配正是核声称的来源。

**P3。** L² 正交投影复现：`(Πu, χ) = (u, χ)`（Mathlib `inner_orthogonalProjectionOnto_eq_of_mem_right`）
⇒ 缺陷 `(u - Πu, χ) = 0`。死因回归（精确有理）：`∫₀¹ x(x-1/2) = 1/12`（精确）、
`∫₀¹ (1/2)(x-1/2) = 0`（P₀ 乘子）、`∫₀¹ (x-1/2)² = 1/12`（缺陷恰 1/12）、
`∫₀¹ (x-x)(x-1/2) = 0`（Π₁x = x ⇒ 缺陷归零）。

**P4。** 无手调参数 = 确定性：KKT 解由 (W,B,f) 唯一决定（通量唯一、压强模常数唯一）；
守恒是约束本身，陈述中不含任何可调常数（任意 SPD W、任意拓扑一致成立）。
-/

namespace ProbeDivmatchRT

/-- 通量自由度索引：面矩 `(σ,i)` + 气泡 `(K)`。 -/
abbrev FD (Cell Face : Type*) := (Face × Fin 2) ⊕ Cell

/-- 胞乘子索引：胞矩 `(K,j)`（P_r(K) 基系数，r=1）。 -/
abbrev CD (Cell : Type*) := Cell × Fin 2

/-- 常数模（ker 的候选刻画）：每胞线性矩为 0、常数矩全场同值。 -/
abbrev ConstMode {Cell : Type*} (u : CD Cell → ℝ) : Prop :=
  ∃ c : ℝ, ∀ K : Cell, u (K, 0) = c ∧ u (K, 1) = 0

/-- Fin 2 案例分割（`0`/`1` 用本文件字面量，避免 `fin_cases` 代入项与字面量的句法错位）。 -/
theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- 连续函数的区间可积（`Continuous.intervalIntegrable` 包装）。 -/
theorem ii_cont {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume (0:ℝ) 1 :=
  hf.intervalIntegrable _ _

/-! ## 1. 拓扑、定向符号与单值面矩通量（P1 结构层） -/

/-- 网格内面拓扑：每面恰两个相邻胞且两端不同（边界面处理见 spec 雾区 M5；
纯 Neumann = 边界面矩固定/消去，正是 `ker = 常数` 读法所需）。 -/
structure Topo (Cell Face : Type*) where
  /-- 面的左端胞 -/
  left : Face → Cell
  /-- 面的右端胞 -/
  right : Face → Cell
  /-- 同一面的两个相邻胞不同 -/
  hne : ∀ σ : Face, left σ ≠ right σ

namespace Topo

variable {Cell Face : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Face] [DecidableEq Face]

/-- 面 σ 相对胞 K 的定向符号（n_K = -n_L 的离散版）：+1 左端 / −1 右端 / 0 不相邻。 -/
def sign (t : Topo Cell Face) (K : Cell) (σ : Face) : ℝ :=
  if K = t.left σ then 1 else if K = t.right σ then -1 else 0

@[simp] theorem sign_left (t : Topo Cell Face) (σ : Face) : t.sign (t.left σ) σ = 1 := by
  simp [sign]

@[simp] theorem sign_right (t : Topo Cell Face) (σ : Face) : t.sign (t.right σ) σ = -1 := by
  have h : t.right σ ≠ t.left σ := (t.hne σ).symm
  simp [sign, h]

theorem sign_left_add_right (t : Topo Cell Face) (σ : Face) :
    t.sign (t.left σ) σ + t.sign (t.right σ) σ = 0 := by
  rw [t.sign_left, t.sign_right]
  ring

/-- 单值面矩通量：`F̂^i_{K,σ} = ε_{Kσ} q_σ^i`——两胞共享同一面矩自由度，法向由定向符号处理。 -/
def Fhat (t : Topo Cell Face) (q : FD Cell Face → ℝ) (K : Cell) (σ : Face) (i : Fin 2) : ℝ :=
  t.sign K σ * q (Sum.inl (σ, i))

theorem sum_sign_mul (t : Topo Cell Face) (σ : Face) (w : Cell → ℝ) :
    ∑ K : Cell, t.sign K σ * w K = w (t.left σ) - w (t.right σ) := by
  have hkey (K : Cell) : t.sign K σ * w K
      = (if K = t.left σ then w K else 0) + (if K = t.right σ then - w K else 0) := by
    by_cases h1 : K = t.left σ
    · subst h1
      simp [sign, t.hne σ]
    · by_cases h2 : K = t.right σ
      · subst h2
        simp [sign, h1]
      · simp [sign, h1, h2]
  rw [Finset.sum_congr rfl (fun K _ => hkey K), Finset.sum_add_distrib, sub_eq_add_neg]
  simp

/-- div 匹配规范形（r=1）的约束/梯度矩阵 `B`：
面行 `(σ,i)` = 矩跳跃（div RT₁ = P₁：两矩都可见），气泡行 `(K)` = 线性矩（常数模正交补）。 -/
def B (t : Topo Cell Face) : Matrix (FD Cell Face) (CD Cell) ℝ
  | Sum.inl (σ, i), (K, j) => t.sign K σ * (if i = j then (1:ℝ) else 0)
  | Sum.inr K', (K, j) => if K' = K then (if j = (1 : Fin 2) then (1:ℝ) else 0) else 0

@[simp] theorem b_apply_face (t : Topo Cell Face) (σ : Face) (i : Fin 2) (K : Cell) (j : Fin 2) :
    t.B (Sum.inl (σ, i)) (K, j) = t.sign K σ * (if i = j then (1:ℝ) else 0) := rfl

@[simp] theorem b_apply_bub (t : Topo Cell Face) (K' : Cell) (K : Cell) (j : Fin 2) :
    t.B (Sum.inr K') (K, j) = if K' = K then (if j = (1 : Fin 2) then (1:ℝ) else 0) else 0 := rfl

/-- ite 求和（a 在左）。 -/
theorem sum_ite_delta_left {α : Type*} [Fintype α] [DecidableEq α] (a : α) (g : α → ℝ) :
    ∑ i : α, (if a = i then (1:ℝ) else 0) * g i = g a := by
  have h : (fun i : α => (if a = i then (1:ℝ) else 0) * g i)
      = fun i => if a = i then g i else 0 := by
    funext i
    by_cases hai : a = i <;> simp [hai]
  rw [h, Fintype.sum_eq_single a]
  · simp
  · intro i hai
    rw [if_neg (Ne.symm hai)]

/-- ite 求和（a 在右）。 -/
theorem sum_ite_delta_right {α : Type*} [Fintype α] [DecidableEq α] (a : α) (g : α → ℝ) :
    ∑ i : α, (if i = a then (1:ℝ) else 0) * g i = g a := by
  have h : (fun i : α => (if i = a then (1:ℝ) else 0) * g i)
      = fun i => if i = a then g i else 0 := by
    funext i
    by_cases hia : i = a <;> simp [hia]
  rw [h, Fintype.sum_eq_single a]
  · simp
  · intro i hia
    rw [if_neg hia]

theorem bmulVec_face (t : Topo Cell Face) (u : CD Cell → ℝ) (σ : Face) (i : Fin 2) :
    (t.B *ᵥ u) (Sum.inl (σ, i)) = u (t.left σ, i) - u (t.right σ, i) := by
  show (∑ p : CD Cell, t.B (Sum.inl (σ, i)) p * u p) = _
  rw [Fintype.sum_prod_type]
  simp only [b_apply_face]
  have hinner : ∀ K : Cell,
      (∑ j : Fin 2, t.sign K σ * (if i = j then (1:ℝ) else 0) * u (K, j))
      = t.sign K σ * u (K, i) := by
    intro K
    have h1 : (fun j : Fin 2 => t.sign K σ * (if i = j then (1:ℝ) else 0) * u (K, j))
        = fun j => t.sign K σ * ((if i = j then (1:ℝ) else 0) * u (K, j)) := by
      funext j
      ring
    rw [h1, ← Finset.mul_sum, sum_ite_delta_left i (fun j => u (K, j))]
  rw [Finset.sum_congr rfl (fun K _ => hinner K)]
  exact t.sum_sign_mul σ (fun K => u (K, i))

theorem bmulVec_bub (t : Topo Cell Face) (u : CD Cell → ℝ) (K : Cell) :
    (t.B *ᵥ u) (Sum.inr K) = u (K, 1) := by
  show (∑ p : CD Cell, t.B (Sum.inr K) p * u p) = _
  rw [Fintype.sum_prod_type]
  have hinner : ∀ K' : Cell,
      (∑ j : Fin 2, t.B (Sum.inr K) (K', j) * u (K', j))
      = if K = K' then u (K', 1) else 0 := by
    intro K'
    simp only [b_apply_bub]
    by_cases hk : K = K'
    · have h1 : (fun j : Fin 2 =>
            (if K = K' then (if j = (1 : Fin 2) then (1:ℝ) else 0) else 0) * u (K', j))
          = fun j => (if j = (1 : Fin 2) then (1:ℝ) else 0) * u (K', j) := by
        funext j
        rw [if_pos hk]
      rw [h1, if_pos hk]
      exact sum_ite_delta_right (1 : Fin 2) (fun j => u (K', j))
    · have h1 : (fun j : Fin 2 =>
            (if K = K' then (if j = (1 : Fin 2) then (1:ℝ) else 0) else 0) * u (K', j))
          = fun _ => (0:ℝ) := by
        funext j
        rw [if_neg hk]
        exact zero_mul _
      rw [h1, if_neg hk]
      exact Finset.sum_const_zero
  rw [Finset.sum_congr rfl (fun K' _ => hinner K'), Fintype.sum_eq_single K]
  · simp
  · intro K' hk'
    rw [if_neg (Ne.symm hk')]

/-- 散度矩分解：胞行 (K,j) = `Σ_σ ± q_σ^j`（+ j=1 处的气泡矩）。j=0 行即守恒行；
j=1 行是 div 匹配新增行（mimetic-flux 的 χ=1 行集缺的就是它）。 -/
theorem p1_divmoment (t : Topo Cell Face) (q : FD Cell Face → ℝ) (K : Cell) (j : Fin 2) :
    (t.Bᵀ *ᵥ q) (K, j)
      = ∑ σ : Face, t.Fhat q K σ j + (if j = (1 : Fin 2) then q (Sum.inr K) else 0) := by
  show (∑ r : FD Cell Face, t.B r (K, j) * q r) = _
  rw [Fintype.sum_sum_type]
  have hl : (∑ p : Face × Fin 2, t.B (Sum.inl p) (K, j) * q (Sum.inl p))
      = ∑ σ : Face, t.Fhat q K σ j := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [b_apply_face, Fhat]
    have h1 : (fun i : Fin 2 => t.sign K σ * (if i = j then (1:ℝ) else 0) * q (Sum.inl (σ, i)))
        = fun i => t.sign K σ * ((if i = j then (1:ℝ) else 0) * q (Sum.inl (σ, i))) := by
      funext i
      ring
    rw [h1, ← Finset.mul_sum, sum_ite_delta_right j (fun i => q (Sum.inl (σ, i)))]
  have hr : (∑ K' : Cell, t.B (Sum.inr K') (K, j) * q (Sum.inr K'))
      = if j = (1 : Fin 2) then q (Sum.inr K) else 0 := by
    simp only [b_apply_bub]
    have h1 : (fun K' : Cell =>
        (if K' = K then (if j = (1 : Fin 2) then (1:ℝ) else 0) else 0) * q (Sum.inr K'))
        = fun K' => if K' = K then (if j = (1 : Fin 2) then (1:ℝ) else 0) * q (Sum.inr K') else 0 := by
      funext K'
      by_cases hk : K' = K <;> simp [hk]
    rw [h1, Fintype.sum_eq_single K]
    · by_cases hj : j = (1 : Fin 2) <;> simp [hj]
    · intro K' hk'
      rw [if_neg hk']
  rw [hl, hr]

/-- **P1（两胞反对称，结构恒等式）**：`F̂^i_{K,σ} + F̂^i_{L,σ} = 0`——
单一共享面自由度 + 法向反向（n_K = -n_L），对任意状态恒等（非仅解上）。 -/
theorem p1_two_cell_antisym (t : Topo Cell Face) (q : FD Cell Face → ℝ)
    (σ : Face) (i : Fin 2) :
    t.Fhat q (t.left σ) σ i + t.Fhat q (t.right σ) σ i = 0 := by
  simp only [Fhat, t.sign_left, t.sign_right]
  ring

/-- **P1（反号的任意两胞形式）**：共享面 σ 的两胞 K、L 面矩通量之和为零。 -/
theorem p1_face_balance (t : Topo Cell Face) (q : FD Cell Face → ℝ)
    (σ : Face) (i : Fin 2) (K L : Cell) (hK : K = t.left σ) (hL : L = t.right σ) :
    t.Fhat q K σ i + t.Fhat q L σ i = 0 := by
  subst hK hL
  exact t.p1_two_cell_antisym q σ i

end Topo

/-! ## 2. KKT / 静态凝聚：能量梯度 = 单值面通量（P1）+ Hessian 恒等式 -/

namespace Topo

section Energy

variable {Cell Face : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Face] [DecidableEq Face]
variable (t : Topo Cell Face) (W : Matrix (FD Cell Face) (FD Cell Face) ℝ)

/-- 凝聚矩阵（Schur 补）`A = Bᵀ W⁻¹ B`。 -/
noncomputable def A : Matrix (CD Cell) (CD Cell) ℝ := t.Bᵀ * W⁻¹ * t.B

/-- KKT 驻点通量 `q = W⁻¹ B u`（面矩自由度即单值面通量）。 -/
noncomputable def qstar (u : CD Cell → ℝ) : FD Cell Face → ℝ := W⁻¹ *ᵥ (t.B *ᵥ u)

/-- 原变量（凝聚）能量 `Ê(u) = ½ uᵀ A u − fᵀ u`。 -/
noncomputable def eHat (u f : CD Cell → ℝ) : ℝ := (2 : ℝ)⁻¹ * (u ⬝ᵥ (t.A W *ᵥ u)) - f ⬝ᵥ u

/-- W 可逆（SPD ⇒ det ≠ 0）。 -/
theorem w_isUnit (hW : W.PosDef) : IsUnit W.det :=
  (Matrix.isUnit_iff_isUnit_det (A := W)).mp hW.isUnit

/-- KKT 第一方程 `W q = B u` 由 `q = W⁻¹Bu` 精确满足。 -/
theorem qstar_W (hW : W.PosDef) (u : CD Cell → ℝ) : W *ᵥ t.qstar W u = t.B *ᵥ u := by
  have h1 : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W (w_isUnit W hW)
  calc W *ᵥ t.qstar W u = (W * W⁻¹) *ᵥ (t.B *ᵥ u) := by
        simp only [qstar, ← Matrix.mulVec_mulVec]
    _ = t.B *ᵥ u := by rw [h1, Matrix.one_mulVec]

/-- 凝聚算子作用：`A u = Bᵀ q`（`q = W⁻¹Bu`）——纯矩阵代数。 -/
theorem a_mulVec (u : CD Cell → ℝ) : t.A W *ᵥ u = t.Bᵀ *ᵥ (t.qstar W u) := by
  simp only [A, qstar, ← Matrix.mulVec_mulVec]

/-- **P1（Hessian 恒等式）**：`A = Bᵀ W⁻¹ B` 对称——"矩阵 = Hessian" 的结构断言。 -/
theorem p1_hessian_symm (hW : W.PosDef) : (t.A W)ᵀ = t.A W := by
  have hsymm : Wᵀ = W := (Matrix.isHermitian_iff_isSymm.mp hW.1).eq
  simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hsymm, Matrix.mul_assoc]

/-- P1 支撑引理：能量双线性型与对称 Hessian 一致。 -/
theorem energy_cross (hW : W.PosDef) (u v : CD Cell → ℝ) :
    u ⬝ᵥ (t.A W *ᵥ v) = (t.A W *ᵥ u) ⬝ᵥ v := by
  have hsymm : (t.A W)ᵀ = t.A W := t.p1_hessian_symm W hW
  calc u ⬝ᵥ (t.A W *ᵥ v) = u ⬝ᵥ ((t.A W)ᵀ *ᵥ v) := by rw [hsymm]
    _ = v ⬝ᵥ (t.A W *ᵥ u) := Matrix.dotProduct_transpose_mulVec (t.A W) u v
    _ = (t.A W *ᵥ u) ⬝ᵥ v := dotProduct_comm _ _

/-- **P1（能量梯度 = 单值面通量）**：`A u − f` 逐胞分解为面矩通量的定向和
（+ 气泡矩）——`F = ∂Ê/∂u = A u` 的面分量就是面自由度本身 `F̂^i_{K,σ} = ε_{Kσ} q_σ^i`。 -/
theorem p1_energy_gradient_face_flux (u f : CD Cell → ℝ) :
    t.A W *ᵥ u - f
      = fun x => (t.Bᵀ *ᵥ (t.qstar W u)) x - f x := by
  funext x
  have h := congrFun (t.a_mulVec W u) x
  simp only [Pi.sub_apply, h]

/-- **P1（一阶变分恒等式）**：`Ê(u+v) − Ê(u) = (Au − f)ᵀ v + ½ vᵀ A v`
（用 A 对称）⇒ `∂Ê/∂u = Au − f`，其面分解见 `p1_energy_gradient_face_flux`。 -/
theorem p1_first_variation (hW : W.PosDef) (u v f : CD Cell → ℝ) :
    t.eHat W (u + v) f - t.eHat W u f
      = (t.A W *ᵥ u - f) ⬝ᵥ v + (2 : ℝ)⁻¹ * (v ⬝ᵥ (t.A W *ᵥ v)) := by
  have hmul : t.A W *ᵥ (u + v) = t.A W *ᵥ u + t.A W *ᵥ v := Matrix.mulVec_add (t.A W) u v
  have hcross : u ⬝ᵥ (t.A W *ᵥ v) = (t.A W *ᵥ u) ⬝ᵥ v := t.energy_cross W hW u v
  have hcross' : v ⬝ᵥ (t.A W *ᵥ u) = (t.A W *ᵥ u) ⬝ᵥ v := dotProduct_comm _ _
  simp only [eHat, hmul, dotProduct_add, add_dotProduct, mul_add,
    sub_dotProduct, hcross, hcross']
  ring

/-- **P1（守恒硬约束 = χ=1 行）**：`Bᵀ q = f` 的 (K,0) 行即
`Σ_σ ± q_σ^0 = f_{K,0}`——守恒是求解器的硬约束，机器精度恒等。 -/
theorem p1_conservation_chi1 (q : FD Cell Face → ℝ) (f : CD Cell → ℝ)
    (h : t.Bᵀ *ᵥ q = f) (K : Cell) : ∑ σ : Face, t.Fhat q K σ 0 = f (K, 0) := by
  have h0 := congrFun h (K, 0)
  rw [t.p1_divmoment q K 0] at h0
  have hz : (if (0 : Fin 2) = 1 then q (Sum.inr K) else 0) = 0 := by
    have : (0 : Fin 2) ≠ 1 := by decide
    simp [this]
  rw [hz, add_zero] at h0
  exact h0

/-- **P1（div 匹配新增行 = j=1 行）**：`Σ_σ ± q_σ^1 + q_K^{bub} = f_{K,1}`——
mimetic-flux（χ=1 单行）缺的就是这条；它同时是复现与核的来源（P2/P3）。 -/
theorem p1_divmatch_row (q : FD Cell Face → ℝ) (f : CD Cell → ℝ)
    (h : t.Bᵀ *ᵥ q = f) (K : Cell) :
    ∑ σ : Face, t.Fhat q K σ 1 + q (Sum.inr K) = f (K, 1) := by
  have h1 := congrFun h (K, 1)
  rw [t.p1_divmoment q K 1] at h1
  have h1e : (if (1 : Fin 2) = 1 then q (Sum.inr K) else 0) = q (Sum.inr K) := by simp
  rw [h1e] at h1
  exact h1

/-- **P1（KKT 等价刻画）**：`(Wq = Bu ∧ Bᵀq = f) ↔ (q = W⁻¹Bu ∧ Au = f)`——
守恒是约束本身、通量就是面矩自由度本身。 -/
theorem p1_kkt_iff (hW : W.PosDef) (q : FD Cell Face → ℝ) (u f : CD Cell → ℝ) :
    (W *ᵥ q = t.B *ᵥ u ∧ t.Bᵀ *ᵥ q = f) ↔ (q = t.qstar W u ∧ t.A W *ᵥ u = f) := by
  constructor
  · intro ⟨h1, h2⟩
    have hinj : Function.Injective W.mulVec := hW.mulVec_injective
    have hq : q = t.qstar W u := hinj (h1.trans (t.qstar_W W hW u).symm)
    refine ⟨hq, ?_⟩
    rw [← h2, hq]
    exact t.a_mulVec W u
  · intro ⟨hq, hA⟩
    subst hq
    exact ⟨t.qstar_W W hW u, (t.a_mulVec W u).symm.trans hA⟩

end Energy

/-! ## 3. 核刻画与条件正定（P2） -/

section Kernel

variable {Cell Face : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Face] [DecidableEq Face]
variable (t : Topo Cell Face) (W : Matrix (FD Cell Face) (FD Cell Face) ℝ)

/-- **P2（Legendre/能量恒等式）**：`uᵀ A u = (Bu)ᵀ W⁻¹ (Bu)`。 -/
theorem p2_energy_formula (u : CD Cell → ℝ) :
    u ⬝ᵥ (t.A W *ᵥ u) = (t.B *ᵥ u) ⬝ᵥ (W⁻¹ *ᵥ (t.B *ᵥ u)) := by
  rw [t.a_mulVec W u, Topo.qstar, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- **P2（原始能量 = 凝聚能量）**：`uᵀ A u = qᵀ W q`（`q = W⁻¹Bu`，Legendre 变换恒等式）。 -/
theorem p2_energy_eq_primal (hW : W.PosDef) (u : CD Cell → ℝ) :
    u ⬝ᵥ (t.A W *ᵥ u) = t.qstar W u ⬝ᵥ (W *ᵥ t.qstar W u) := by
  rw [t.p2_energy_formula W u, t.qstar_W W hW u, Topo.qstar, dotProduct_comm]

/-- **P2（核 = 跳量核）**：`A u = 0 ↔ B u = 0`（W SPD ⇒ W⁻¹ SPD）——无条件代数层。 -/
theorem p2_kerA_eq_kerB (hW : W.PosDef) (u : CD Cell → ℝ) :
    t.A W *ᵥ u = 0 ↔ t.B *ᵥ u = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < (t.B *ᵥ u) ⬝ᵥ (W⁻¹ *ᵥ (t.B *ᵥ u)) := by
      simpa using hW.inv.dotProduct_mulVec_pos hne
    have hzero : (t.B *ᵥ u) ⬝ᵥ (W⁻¹ *ᵥ (t.B *ᵥ u)) = 0 := by
      rw [← t.p2_energy_formula W u, h, dotProduct_zero]
    rw [hzero] at hpos
    exact lt_irrefl _ hpos
  · intro h
    rw [t.a_mulVec W u, qstar, h, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **P2（能量正性）**：`0 < uᵀAu ↔ Bu ≠ 0`。 -/
theorem p2_energy_pos_iff (hW : W.PosDef) (u : CD Cell → ℝ) :
    0 < u ⬝ᵥ (t.A W *ᵥ u) ↔ t.B *ᵥ u ≠ 0 := by
  rw [t.p2_energy_formula W u]
  constructor
  · intro h hzero
    simp [hzero] at h
  · intro h
    simpa using hW.inv.dotProduct_mulVec_pos h

/-- 面图上的相邻关系（两胞共享一面）。 -/
def adj (t : Topo Cell Face) (a b : Cell) : Prop :=
  ∃ σ : Face, (t.left σ = a ∧ t.right σ = b) ∨ (t.left σ = b ∧ t.right σ = a)

/-- 网格连通：面图上任意两胞可达。 -/
def Connected (t : Topo Cell Face) : Prop := ∀ a b : Cell, Relation.ReflTransGen t.adj a b

theorem const_of_adj (t : Topo Cell Face) {u : Cell → ℝ}
    (hadj : ∀ a b : Cell, t.adj a b → u a = u b) {a b : Cell} :
    Relation.ReflTransGen t.adj a b → u a = u b := by
  intro h
  induction h with
  | refl => rfl
  | tail hab hbc ih => rw [ih, hadj _ _ hbc]

/-- **P2（核刻画）**：`Bu = 0 ↔ u = 常数模`——
面行（div 匹配：两矩可见）+ 连通 ⇒ 全场同一矩向量；气泡行 ⇒ 线性矩为 0 ⇒ 常数模。
`ker A = ker B = 常数模`（纯 Neumann 读法：边界面矩固定、内面行成对相消；见 spec 补全）。 -/
theorem p2_kerB_eq_constMode [Inhabited Cell] (hconn : t.Connected) (u : CD Cell → ℝ) :
    t.B *ᵥ u = 0 ↔ ConstMode u := by
  constructor
  · intro h
    have hjump : ∀ σ : Face, ∀ i : Fin 2, u (t.left σ, i) = u (t.right σ, i) := by
      intro σ i
      have hσ : u (t.left σ, i) - u (t.right σ, i) = 0 := by
        simpa [t.bmulVec_face] using congrFun h (Sum.inl (σ, i))
      exact sub_eq_zero.mp hσ
    have hconst : ∀ i : Fin 2, ∀ K : Cell, u (K, i) = u (default, i) := by
      intro i K
      have hadji : ∀ a b : Cell, t.adj a b → (fun K => u (K, i)) a = (fun K => u (K, i)) b := by
        intro a b ⟨σ, hσ⟩
        rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hjump σ i
        · exact (hjump σ i).symm
      exact (t.const_of_adj hadji (hconn default K)).symm
    have hbub : ∀ K : Cell, u (K, 1) = 0 := by
      intro K
      simpa [t.bmulVec_bub] using congrFun h (Sum.inr K)
    refine ⟨u (default, 0), ?_⟩
    intro K
    exact ⟨hconst 0 K, (hconst 1 K).trans (hbub default)⟩
  · intro ⟨c, hc⟩
    funext r
    simp only [Pi.zero_apply]
    rcases r with ⟨σ, i⟩ | K
    · rw [t.bmulVec_face u σ i]
      rcases fin2_cases i with hi | hi
      · rw [hi, (hc (t.left σ)).1, (hc (t.right σ)).1]
        ring
      · rw [hi, (hc (t.left σ)).2, (hc (t.right σ)).2]
        ring
    · rw [t.bmulVec_bub u K]
      exact (hc K).2

/-- **P2（条件正定）**：`0 < uᵀAu ↔ u 非常数模`——核恰为常数模、其外一致正定；
无稳定项、无罚参数。（λ₂ 的 h 一致界 = 雾区 M2，未证，禁止 h 依赖常数洗白。） -/
theorem p2_conditional_posdef (hW : W.PosDef) [Inhabited Cell] (hconn : t.Connected)
    (u : CD Cell → ℝ) : 0 < u ⬝ᵥ (t.A W *ᵥ u) ↔ ¬ ConstMode u := by
  rw [t.p2_energy_pos_iff W hW]
  constructor
  · intro h hexact
    exact h ((t.p2_kerB_eq_constMode hconn u).2 hexact)
  · intro h hzero
    exact h ((t.p2_kerB_eq_constMode hconn u).1 hzero)

/-- **P2（Dirichlet 面矩代入 ⇒ SPD）**：单侧边界行（此处以均值矩钉死一胞）杀死常数模
⇒ `ker = 0`。 -/
theorem p2_boundary_spd [Inhabited Cell] (hconn : t.Connected) (K₀ : Cell)
    (u : CD Cell → ℝ) (h : t.B *ᵥ u = 0) (hb : u (K₀, 0) = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := (t.p2_kerB_eq_constMode hconn u).1 h
  have hc0 : c = 0 := (hc K₀).1.symm.trans hb
  funext p
  rcases p with ⟨K, i⟩
  simp only [Pi.zero_apply]
  rcases fin2_cases i with hi | hi
  · rw [hi]
    exact (hc K).1.trans hc0
  · rw [hi]
    exact (hc K).2

end Kernel

end Topo

/-! ## 3b. 对照：mimetic-flux 行集（χ=1 均值跳跃）留下的非常数核模（核侧死因） -/

section Contrast

variable {Cell Face : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Face] [DecidableEq Face]

/-- mimetic-flux 行集：仅 χ=1 均值跳跃行（无 j=1 面行、无气泡行）。 -/
def B0 (t : Topo Cell Face) : Matrix Face (CD Cell) ℝ :=
  fun σ p => t.sign p.1 σ * (if p.2 = (0 : Fin 2) then (1:ℝ) else 0)

/-- 全场线性矩模：每胞 `u_K ≡ e₁`（常数矩 0、线性矩 1）。 -/
def e1mode {Cell : Type*} : CD Cell → ℝ := fun p => if p.2 = (1 : Fin 2) then (1:ℝ) else 0

/-- **P2 对照（div 匹配的第二重作用）**：行集只有 χ=1 时，全场 e₁ 模是核中的**非常数模**
——`ker ⊋ 常数模`，条件正定失效；该模即 1/12 复现缺陷的藏身处（P3 精确回归）。
（须网格非空：空网格上 `ConstMode` 空洞真。） -/
theorem p2_unmatched_spurious [Inhabited Cell] (t : Topo Cell Face) :
    B0 t *ᵥ (e1mode (Cell := Cell)) = 0 ∧ ¬ ConstMode (e1mode (Cell := Cell)) := by
  constructor
  · funext σ
    simp only [Pi.zero_apply]
    show (∑ p : CD Cell, B0 t σ p * e1mode p) = 0
    rw [Fintype.sum_prod_type]
    simp only [B0, e1mode]
    have hinner : ∀ K : Cell,
        (∑ j : Fin 2, t.sign K σ * (if j = (0 : Fin 2) then (1:ℝ) else 0)
          * (if j = (1 : Fin 2) then (1:ℝ) else 0)) = 0 := by
      intro K
      have h1 : (fun j : Fin 2 => t.sign K σ * (if j = (0 : Fin 2) then (1:ℝ) else 0)
          * (if j = (1 : Fin 2) then (1:ℝ) else 0))
          = fun j => t.sign K σ * ((if j = (0 : Fin 2) then (1:ℝ) else 0)
            * (if j = (1 : Fin 2) then (1:ℝ) else 0)) := by
        funext j
        ring
      rw [h1, ← Finset.mul_sum]
      have hz : (if (0 : Fin 2) = 1 then (1:ℝ) else 0) = 0 := if_neg (by decide)
      rw [Topo.sum_ite_delta_right (0 : Fin 2) (fun j => (if j = (1 : Fin 2) then (1:ℝ) else 0))]
      rw [hz]
      exact mul_zero _
    rw [Finset.sum_congr rfl (fun K _ => hinner K)]
    simp
  · intro ⟨c, hc⟩
    have h1 : e1mode ((default : Cell), 1) = (1:ℝ) := by
      simp [e1mode]
    rw [(hc default).2] at h1
    simp at h1

end Contrast

/-! ## 4. 多项式复现（P3） -/

section P3

/-- **P3（复现 = L² 正交，抽象层）**：离散方程只经 `(u, χ)`（χ ∈ 测试空间 P）看见 u；
`Π_P` 是 L² 正交投影 ⇒ 矩配对被 `Π_P u` 完全决定——
mimetic-flux 死于"测试空间看不见 u − Π₀u"；div 匹配让测试空间 = 乘子空间全量。 -/
theorem p3_projection_reproduction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Submodule ℝ E) [P.HasOrthogonalProjection] (u : E) (χ : P) :
    inner ℝ (P.orthogonalProjectionOnto u : E) (χ : E) = inner ℝ u (χ : E) :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right χ u

/-- **P3（缺陷正交）**：`(u − Π_P u, χ) = 0` 对一切 χ ∈ P——复现缺陷由正交性精确为零。 -/
theorem p3_defect_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Submodule ℝ E) [P.HasOrthogonalProjection] (u : E) (χ : P) :
    inner ℝ (u - (P.orthogonalProjectionOnto u : E)) (χ : E) = 0 := by
  rw [inner_sub_left, p3_projection_reproduction P u χ]
  exact sub_self _

/-- **P3（测试族矩复现）**：对任意测试族 `w : ι → P`，`Π_P u` 与 `u` 的配对逐分量相同
⇒ 任何 `u ∈ P_{r+1}` 被 `Π_r u` 精确复现（离散方程层面残差 = 0）。 -/
theorem p3_reproduction_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Submodule ℝ E) [P.HasOrthogonalProjection] (u : E) {ι : Type*} (w : ι → P) :
    ∀ i : ι, inner ℝ (P.orthogonalProjectionOnto u : E) (w i : E) = inner ℝ u (w i : E) :=
  fun i => p3_projection_reproduction P u (w i)

/-- 单项式矩：`∫₀¹ x^m dx = 1/(m+1)`。 -/
theorem p3_pow_moment (m : ℕ) : ∫ x in (0:ℝ)..1, x ^ m = (((m + 1 : ℕ) : ℝ)⁻¹) := by
  rw [integral_pow]
  have hz : (0:ℝ) ^ (m + 1) = 0 := zero_pow (by positivity)
  rw [one_pow, hz, sub_zero, one_div, Nat.cast_succ]

/-- 一阶矩：`∫₀¹ x dx = 1/2`。 -/
theorem p3_int_id : ∫ x in (0:ℝ)..1, x = (2:ℝ)⁻¹ := by
  have h : (fun x : ℝ => x) = fun x => x ^ 1 := by
    funext x
    exact (pow_one x).symm
  rw [h, p3_pow_moment 1]
  norm_num

/-- **P3 死因回归（精确配对）**：`u_ex = x`、见证 `χ₀ = x − 1/2`
（mimetic-flux refute 中 `τ₀ = ((x²−x)/2, 0)` 的 div）：精确值 `∫₀¹ x(x−1/2) = 1/12`。 -/
theorem p3_exact_pairing : ∫ x in (0:ℝ)..1, x * (x - 1/2) = (1:ℝ) / 12 := by
  have hexp : (fun x : ℝ => x * (x - 1/2))
      = fun x => x ^ 2 + (-(2:ℝ)⁻¹ * x) := by
    funext x
    ring
  rw [hexp, intervalIntegral.integral_add (ii_cont (continuous_pow 2))
    (ii_cont (by continuity))]
  rw [p3_pow_moment 2, intervalIntegral.integral_const_mul, p3_int_id]
  norm_num

/-- **P3 死因回归（P₀ 乘子）**：`Π₀ u_ex = 1/2` ⇒ `(Π₀u_ex, χ₀) = ∫₀¹ (1/2)(x−1/2) = 0`
——测试空间看不见 `u − Π₀u`，缺陷恰 = 精确值 1/12（mimetic-flux 的死因）。 -/
theorem p3_p0_pairing : ∫ x in (0:ℝ)..1, (1/2:ℝ) * (x - 1/2) = 0 := by
  rw [intervalIntegral.integral_const_mul]
  have hexp : (fun x : ℝ => x - 1/2) = fun x => x + -(1/2:ℝ) := by
    funext x
    ring
  rw [hexp]
  have hI : (∫ x in (0:ℝ)..1, x + -(1/2:ℝ))
      = (∫ x in (0:ℝ)..1, x) + ∫ x in (0:ℝ)..1, (-(1/2:ℝ)) :=
    intervalIntegral.integral_add (ii_cont (by continuity)) (ii_cont continuous_const)
  rw [hI, p3_int_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- **P3 死因回归（缺陷恰 1/12）**：`(u_ex − Π₀u_ex, χ₀) = ∫₀¹ (x−1/2)² = 1/12`——
falsifiable #1 的判决点：div 匹配修复后此值必须为 0（见 `p3_p1_defect_zero`）。 -/
theorem p3_death_defect : ∫ x in (0:ℝ)..1, (x - 1/2) * (x - 1/2) = (1:ℝ) / 12 := by
  have hexp : (fun x : ℝ => (x - 1/2) * (x - 1/2))
      = fun x => x ^ 2 + (-x + (1/4:ℝ)) := by
    funext x
    ring
  rw [hexp]
  have hI1 : (∫ x in (0:ℝ)..1, x ^ 2 + (-x + (1/4:ℝ)))
      = (∫ x in (0:ℝ)..1, x ^ 2) + ∫ x in (0:ℝ)..1, (-x + (1/4:ℝ)) :=
    intervalIntegral.integral_add (ii_cont (continuous_pow 2)) (ii_cont (by continuity))
  rw [hI1, p3_pow_moment 2]
  have hI2 : (∫ x in (0:ℝ)..1, -x + (1/4:ℝ))
      = (∫ x in (0:ℝ)..1, -x) + ∫ x in (0:ℝ)..1, (1/4:ℝ) :=
    intervalIntegral.integral_add (ii_cont (by continuity)) (ii_cont continuous_const)
  rw [hI2]
  have hneg : (∫ x in (0:ℝ)..1, -x) = -∫ x in (0:ℝ)..1, x := intervalIntegral.integral_neg
  rw [hneg, p3_int_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- **P3 修复验证（缺陷归零）**：乘子升到 P₁ 后 `Π₁ u_ex = u_ex`（x ∈ P₁）⇒
`(u_ex − Π₁u_ex, χ₀) = ∫₀¹ (x−x)(x−1/2) = 0`——死因判决回归通过（defect = 0 < 1e-12）。 -/
theorem p3_p1_defect_zero : ∫ x in (0:ℝ)..1, (x - x) * (x - 1/2) = 0 := by
  have h : (fun x : ℝ => (x - x) * (x - 1/2)) = fun _ => (0:ℝ) := by
    funext x
    ring
  rw [h, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- **P3（缺陷 = 精确 − P₀，恒等式）**：`∫₀¹ (x−1/2)² = ∫₀¹ x(x−1/2) − ∫₀¹ (1/2)(x−1/2)`
= 1/12 − 0——"缺陷恰 1/12" 的双路核对（精确 ℚ 恒等式）。 -/
theorem p3_death_defect_eq :
    ∫ x in (0:ℝ)..1, (x - 1/2) * (x - 1/2)
      = (∫ x in (0:ℝ)..1, x * (x - 1/2)) - (∫ x in (0:ℝ)..1, (1/2:ℝ) * (x - 1/2)) := by
  rw [p3_death_defect, p3_exact_pairing, p3_p0_pairing]
  norm_num

/-- **P3（精确通量落在离散空间，1D 影子）**：`u ∈ P_{r+1} ⇒ q = u' ∈ P_r`——
`∇P_{r+1} ⊂ RT_r` 的一维版本（d 维 RT 版为 D 类缺口，见 verdict）。 -/
theorem p3_flux_degree (r : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ r + 1) :
    p.derivative.natDegree ≤ r := by
  have h := p.natDegree_derivative_le
  omega

end P3

/-! ## 5. 无手调参数 = 确定性（P4） -/

section P4

variable {Cell Face : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Face] [DecidableEq Face]
variable (t : Topo Cell Face) (W : Matrix (FD Cell Face) (FD Cell Face) ℝ)

/-- **P4（守恒恒等式，无自由常数）**：`Bᵀ q = f` 即 `Σ_σ ± q_σ^0 = f_{K,0}`——
约束本身即守恒；陈述中不含任何可调常数/稳定项/罚参数，对任意拓扑与任意 `q` 成立。 -/
theorem p4_parameter_free_conservation (q : FD Cell Face → ℝ) (f : CD Cell → ℝ)
    (h : t.Bᵀ *ᵥ q = f) (K : Cell) : ∑ σ : Face, t.Fhat q K σ 0 = f (K, 0) :=
  t.p1_conservation_chi1 q f h K

/-- **P4（解确定性 = 无手调参数）**：KKT 解由 (W,B,f) 唯一决定——
通量 q 唯一、压强模常数模唯一（`u − u' ∈ ker A = 常数模` 且 `q − q' = W⁻¹B(u−u') = 0`）。 -/
theorem p4_solution_determinacy (hW : W.PosDef) [Inhabited Cell] (hconn : t.Connected)
    (q q' : FD Cell Face → ℝ) (u u' f : CD Cell → ℝ)
    (h : W *ᵥ q = t.B *ᵥ u ∧ t.Bᵀ *ᵥ q = f)
    (h' : W *ᵥ q' = t.B *ᵥ u' ∧ t.Bᵀ *ᵥ q' = f) :
    q = q' ∧ ConstMode (u - u') := by
  obtain ⟨hq, hA⟩ := (t.p1_kkt_iff W hW q u f).1 h
  obtain ⟨hq', hA'⟩ := (t.p1_kkt_iff W hW q' u' f).1 h'
  have hAA : t.A W *ᵥ (u - u') = 0 := by
    rw [Matrix.mulVec_sub, hA, hA', sub_self]
  have hker : t.B *ᵥ (u - u') = 0 := (t.p2_kerA_eq_kerB W hW (u - u')).1 hAA
  have hconst : ConstMode (u - u') := (t.p2_kerB_eq_constMode hconn (u - u')).1 hker
  have hBu : t.B *ᵥ u = t.B *ᵥ u' :=
    sub_eq_zero.mp ((Matrix.mulVec_sub t.B u u').symm.trans hker)
  have hqeq : q = q' := by
    rw [hq, hq']
    simp only [Topo.qstar]
    rw [hBu]
  exact ⟨hqeq, hconst⟩

end P4

/-! ## 6. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeDivmatchRT.fin2_cases
#print axioms ProbeDivmatchRT.Topo.p1_two_cell_antisym
#print axioms ProbeDivmatchRT.Topo.p1_face_balance
#print axioms ProbeDivmatchRT.Topo.p1_divmoment
#print axioms ProbeDivmatchRT.Topo.p1_hessian_symm
#print axioms ProbeDivmatchRT.Topo.p1_energy_gradient_face_flux
#print axioms ProbeDivmatchRT.Topo.p1_first_variation
#print axioms ProbeDivmatchRT.Topo.p1_conservation_chi1
#print axioms ProbeDivmatchRT.Topo.p1_divmatch_row
#print axioms ProbeDivmatchRT.Topo.p1_kkt_iff
#print axioms ProbeDivmatchRT.Topo.p2_energy_formula
#print axioms ProbeDivmatchRT.Topo.p2_kerA_eq_kerB
#print axioms ProbeDivmatchRT.Topo.p2_kerB_eq_constMode
#print axioms ProbeDivmatchRT.Topo.p2_conditional_posdef
#print axioms ProbeDivmatchRT.Topo.p2_boundary_spd
#print axioms ProbeDivmatchRT.p2_unmatched_spurious
#print axioms ProbeDivmatchRT.p3_projection_reproduction
#print axioms ProbeDivmatchRT.p3_defect_orthogonal
#print axioms ProbeDivmatchRT.p3_exact_pairing
#print axioms ProbeDivmatchRT.p3_p0_pairing
#print axioms ProbeDivmatchRT.p3_death_defect
#print axioms ProbeDivmatchRT.p3_p1_defect_zero
#print axioms ProbeDivmatchRT.p3_death_defect_eq
#print axioms ProbeDivmatchRT.p3_flux_degree
#print axioms ProbeDivmatchRT.p4_parameter_free_conservation
#print axioms ProbeDivmatchRT.p4_solution_determinacy

end ProbeDivmatchRT

/-!
## 7. 变异测试记录（规则 8：断言必须能变红，且指对位置）——实测 2026-12

| 变异 | 结果 | 变红位置 |
|---|---|---|
| `Topo.sign` 常数 `−1 → −2`（破坏两胞反号 / H(div) 共形） | KILLED | `sign_right`（常数消费点，`-2 = -1` 不可证）+ 连锁 `sum_sign_mul`；见 `mutation1-sign.txt` |
| `p3_death_defect` 常数 `1/12 → 1/13`（死因回归值改坏） | KILLED | `p3_death_defect` 本体（`norm_num` 在错误常数下导出 False）+ 连锁 `p3_death_defect_eq`；见 `mutation2-constant.txt` |

两次变异均已改回；改回后 `lake env lean probe/energy/divmatch-rt/probe.lean` exit 0、零 sorry/admit/axiom、
26 条 `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。
-/
