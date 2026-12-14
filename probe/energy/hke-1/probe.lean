import Mathlib

/-!
# hke-1 — 高阶环三角形能量·VEM 矩匹配：P1–P4 形式化探针

候选规格：`probe/energy/hke-1/spec.md`；数学论证：同目录 `proof-sketch.md`（规则 1）。

**契约口径（全程一致，禁用「F=∂E/∂u」）**：`z = G_h u`（有向面变量）· `φ = ∂E/∂z`（面共轭）·
`r = ∇_u E = G_hᵀφ`（单元残差）。

* **P1** 显式构造 `F̂` 并证 `r = D_hᵀ F̂`：`p1_Fhat_eq_phi`（F̂ = 支撑胞逐胞通量和 = φ，面局部单值）、
  `p1_Fhat_boundary` / `p1_Fhat_two_cell`（边界面单侧项 / 内面两胞平衡）、
  `p1_r_eq_DhT_Fhat`（D_h = G_h 纯 (0,±1/1) 关联）、`rvec_vertex_incidence`（顶点行 ±1 关联展开，
  **两端反号** `p1_two_end_antisym`）、`rvec_emom`（边矩行 = 两胞平衡）、`rvec_bmom`（泡矩行单胞方程）、
  `p1_global_conservation`（望远镜守恒）、`p1_phi_directional` / `p1_r_directional`
  （φ=∂E/∂z、r=∇_u E 方向导数刻画——链式法则本身不给出 incidence 分解，分解在行展开定理里）。
* **P2** 核刻画（binder 显式 = 定理签名内假设；§P2 注释写物理来源）：`p2_kerG_eq_const`
  （ker G_h = 常数）、`p2_kerA_eq_kerG` / `p2_kerA_eq_const`（ker A_h = ker G_h = 常数）、
  `p2_energy_zero_iff_const`、`p2_Ah_symmetric`（对称=W 对称）、`p2_Ah_psd`（半正定=W 半正定）、
  `p2_Wof_pos`（W_h 严格正定由逐胞 unisolvency+覆盖导出）、`p2_quad_pos_of_nonconst`、
  `p2_spd_zero_mean`（严格正定**只**在零均值/去常数模上谈——周期/Neumann = PSD + 1 维常数核；
  **均匀稳定（对参考 H1/Gram 广义特征值 h 一致下界）本轮不主张**，裸欧氏 λ_min 不作数）。
* **P3** 复现：`p3_reproduction`（矩条件 + unisolvency ⇒ R(D(u)) = u）、`p3_grad_reproduction`、
  `p3_energy_match`（离散能量 = 真能量密度求积）、`p3_energy_exact`（binder hquad：求积精确）。
* **P4** 参数空：`p4_parameter_free` + `p4_flux_is_conjugate`（F̂=φ=W_h z，无独立通量参数、
  无稳定化项；P2 核刻画在零稳定项下成立）。

0 `sorry` / `admit` / 自定义 `axiom`；文末 `#print axioms` 仅标准三公理。
所有解析输入一律显式 binder（条件定理；proof_attempts 教训：假设写进定理签名，variable 只留类型）。
-/

open Matrix

set_option maxHeartbeats 800000

namespace Hke1

/-! ## 0. 网格、全局未知与面组（z 指标 / u 指标） -/

section Mesh

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {m b : ℕ}
variable (tail head : E → V)

/-- z 指标（面组分量，spec §2「每边 k=m+1 个标量」）：
`inl (σ, none)` = 有向跳跃 δ_σ；`inl (σ, some j)` = 边矩 a_σ^{(j+1)}；`inr (K, j)` = 泡矩 b̃_K^{(j)}。 -/
abbrev ZIdx (E C : Type) (m b : ℕ) := (E × Option (Fin m)) ⊎ (C × Fin b)

/-- u 指标（全局未知）：`inl ν` = 顶点值 u_ν；`inr (inl (σ, j))` = 边矩；`inr (inr (K, j))` = 泡矩。 -/
abbrev UIdx (V E C : Type) (m b : ℕ) := V ⊎ (E × Fin m) ⊎ (C × Fin b)

/-- δ 行（D_h 的 δ 块关联行，(0,±1)）：δ_σ = u_tailσ − u_headσ 的系数行 -/
def deltaRow (σ : E) : V → ℝ := fun ν =>
  (if ν = tail σ then 1 else 0) - (if ν = head σ then 1 else 0)

/-- 单点 ite 求和：∑ x, (if x = a then 1 else 0) * f x = f a -/
lemma ite_mul_sum {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℝ) :
    ∑ x : ι, (if x = a then 1 else 0) * f x = f a := by
  have h : (fun x : ι => (if x = a then (1:ℝ) else 0) * f x) = fun x => if x = a then f x else 0 := by
    funext x
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]
  rw [h, Finset.sum_ite_eq']
  simp

/-- ite 求和：∑ x, (if p x then f x else 0) = ∑ x ∈ filter p, f x -/
lemma sum_if_pred {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) :
    ∑ x : ι, (if p x then f x else 0) = ∑ x ∈ (univ : Finset ι).filter p, f x := by
  rw [Finset.sum_ite]
  simp

/-- 单位行求和：∑ x, Pi.single a c x * f x = c * f a -/
lemma sum_single_mul {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (c : ℝ) (f : ι → ℝ) :
    ∑ x : ι, Pi.single a c x * f x = c * f a := by
  rw [Finset.sum_eq_single a]
  · simp [Pi.single_apply]
  · intro x _ hx; simp [Pi.single_apply, hx]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- δ 行配对：∑ ν, δRow(σ,ν)·f(ν) = f(tail σ) − f(head σ) -/
theorem deltaRow_dot (σ : E) (f : V → ℝ) :
    ∑ ν : V, deltaRow tail head σ ν * f ν = f (tail σ) - f (head σ) := by
  simp only [deltaRow, sub_mul, Finset.sum_sub_distrib, ite_mul_sum]

/-- δ 行行和为零（全局守恒 telescope 来源） -/
theorem sum_deltaRow (σ : E) : ∑ ν : V, deltaRow tail head σ ν = 0 := by
  have h := deltaRow_dot tail head σ (fun _ => 1)
  simpa using h

/-- δ 行两端系数恰为 ±1（SM-VFVM Eq.16 机制；须两端不同） -/
theorem deltaRow_endpoints (σ : E) (hne : tail σ ≠ head σ) :
    deltaRow tail head σ (tail σ) = 1 ∧ deltaRow tail head σ (head σ) = -1 := by
  constructor
  · simp [deltaRow, hne]
  · simp [deltaRow, hne, Ne.symm hne]

/-- 两端对同一通量 f 的贡献反号（同一个数，不是抵消） -/
theorem deltaRow_antisym (σ : E) (hne : tail σ ≠ head σ) (f : ℝ) :
    deltaRow tail head σ (tail σ) * f + deltaRow tail head σ (head σ) * f = 0 := by
  rw [(deltaRow_endpoints tail head σ hne).1, (deltaRow_endpoints tail head σ hne).2]
  ring

/-- 支撑胞集：δ/边矩行 (σ,·) 的支撑胞 = 包含 σ 的胞；泡矩行 (K,j) 的支撑胞 = {K} -/
def cellsOf (edgesOf : C → Finset E) (l : ZIdx E C m b) : Finset C :=
  match l with
  | inl (σ, _) => (univ.filter fun K => σ ∈ edgesOf K)
  | inr (K, _) => {K}

/-- 常数核向量（顶点常数 c、矩未知量 0） -/
def kconst (c : ℝ) : UIdx V E C m b → ℝ := fun x =>
  match x with
  | inl _ => c
  | inr _ => 0

end Mesh

/-! ## 1. G_h = D_h 的行（面梯度/关联算子；hke-1 中 G_h 纯关联，矩匹配在 Gram 内） -/

section Row

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {m b : ℕ}
variable (tail head : E → V)

/-- δ 行提升到 U 指标（顶点 ±1，其余 0） -/
def deltaRowU (σ : E) : UIdx V E C m b → ℝ := fun x =>
  match x with
  | inl ν => deltaRow tail head σ ν
  | inr _ => 0

/-- D_h = G_h 的行：δ 行 / 边矩单位行 / 泡矩单位行 -/
def rowOf : ZIdx E C m b → (UIdx V E C m b → ℝ)
  | inl (σ, none) => deltaRowU tail head σ
  | inl (σ, some j) => Pi.single (inr (inl (σ, j)) : UIdx V E C m b) 1
  | inr (K, j) => Pi.single (inr (inr (K, j)) : UIdx V E C m b) 1

/-- G_h = D_h：z = G_h u（δ 行 ±1 关联；边矩/泡矩行单位） -/
def Gh : Matrix (ZIdx E C m b) (UIdx V E C m b) ℝ := fun l => rowOf tail head l

@[simp] theorem rowOf_delta (σ : E) :
    rowOf tail head (inl (σ, none)) = deltaRowU tail head σ := by simp [rowOf]

@[simp] theorem rowOf_emom (σ : E) (j : Fin m) :
    rowOf tail head (inl (σ, some j)) = Pi.single (inr (inl (σ, j)) : UIdx V E C m b) 1 := by
  simp [rowOf]

@[simp] theorem rowOf_bmom (K : C) (j : Fin b) :
    rowOf tail head (inr (K, j)) = Pi.single (inr (inr (K, j)) : UIdx V E C m b) 1 := by
  simp [rowOf]

@[simp] theorem rowOf_delta_inl (σ : E) (ν : V) :
    rowOf tail head (inl (σ, none)) (inl ν) = deltaRow tail head σ ν := by
  simp [rowOf, deltaRowU]

/-! ### 行展开主引理：r = D_hᵀ F̂ 的逐行 incidence 结构（链式法则不给出的部分） -/

/-- 顶点行：∑ l, φ(l)·D_h(l,ν) = ∑ σ, δRow(σ,ν)·φ(δ_σ) -/
theorem sum_rowOf_inl (φ : ZIdx E C m b → ℝ) (ν : V) :
    ∑ l : ZIdx E C m b, φ l * rowOf tail head l (inl ν)
      = ∑ σ : E, deltaRow tail head σ ν * φ (inl (σ, none)) := by
  rw [Fintype.sum_sum_type]
  have h2 : (∑ q : C × Fin b, φ (inr q) * rowOf tail head (inr q) (inl ν)) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨K, j⟩ _
    simp [rowOf, Pi.single_apply]
  rw [h2, add_zero]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_option]
  have hs : (∑ j : Fin m, φ (inl (σ, some j)) * rowOf tail head (inl (σ, some j)) (inl ν)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [rowOf_emom]
    simp [Pi.single_apply]
  rw [hs, add_zero]
  simp only [rowOf_delta_inl]
  ring

/-- 边矩行：∑ l, φ(l)·D_h(l,(σ,j)) = φ(边矩 (σ,j))（两胞平衡方程的来源） -/
theorem sum_rowOf_emom (φ : ZIdx E C m b → ℝ) (σ : E) (j : Fin m) :
    ∑ l : ZIdx E C m b, φ l * rowOf tail head l (inr (inl (σ, j)))
      = φ (inl (σ, some j)) := by
  rw [Fintype.sum_sum_type]
  have h2 : (∑ q : C × Fin b, φ (inr q) * rowOf tail head (inr q) (inr (inl (σ, j)))) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨K, j'⟩ _
    simp [rowOf, Pi.single_apply]
  rw [h2, add_zero]
  rw [Fintype.sum_prod_type]
  have hσ : ∀ σ' : E, σ' ∈ (univ : Finset E) → σ' ≠ σ →
      (∑ o : Option (Fin m), φ (inl (σ', o)) * rowOf tail head (inl (σ', o)) (inr (inl (σ, j)))) = 0 := by
    intro σ' _ hσ'
    rw [Fintype.sum_option]
    have hnone : φ (inl (σ', none)) * rowOf tail head (inl (σ', none)) (inr (inl (σ, j))) = 0 := by
      simp [rowOf, deltaRowU]
    have hs : (∑ j' : Fin m, φ (inl (σ', some j')) * rowOf tail head (inl (σ', some j'))
        (inr (inl (σ, j)))) = 0 := by
      apply Finset.sum_eq_zero
      intro j' _
      rw [rowOf_emom]
      simp [Pi.single_apply, hσ', Ne.symm hσ']
    rw [hnone, hs]
    ring
  have hσ0 : σ ∉ (univ : Finset E) →
      (∑ o : Option (Fin m), φ (inl (σ, o)) * rowOf tail head (inl (σ, o)) (inr (inl (σ, j)))) = 0 :=
    fun h => absurd (Finset.mem_univ σ) h
  rw [Finset.sum_eq_single σ hσ hσ0]
  rw [Fintype.sum_option]
  have hnone : φ (inl (σ, none)) * rowOf tail head (inl (σ, none)) (inr (inl (σ, j))) = 0 := by
    simp [rowOf, deltaRowU]
  rw [hnone, zero_add]
  have hj : ∀ j' : Fin m, j' ∈ (univ : Finset (Fin m)) → j' ≠ j →
      φ (inl (σ, some j')) * rowOf tail head (inl (σ, some j')) (inr (inl (σ, j))) = 0 := by
    intro j' _ hj'
    rw [rowOf_emom]
    simp [Pi.single_apply, hj', Ne.symm hj']
  have hj0 : j ∉ (univ : Finset (Fin m)) →
      φ (inl (σ, some j)) * rowOf tail head (inl (σ, some j)) (inr (inl (σ, j))) = 0 :=
    fun h => absurd (Finset.mem_univ j) h
  rw [Finset.sum_eq_single j hj hj0]
  rw [rowOf_emom]
  simp [Pi.single_apply]

/-- 泡矩行：∑ l, φ(l)·D_h(l,(K,j)) = φ(泡矩 (K,j))（单胞方程） -/
theorem sum_rowOf_bmom (φ : ZIdx E C m b → ℝ) (K : C) (j : Fin b) :
    ∑ l : ZIdx E C m b, φ l * rowOf tail head l (inr (inr (K, j)))
      = φ (inr (K, j)) := by
  rw [Fintype.sum_sum_type]
  have h1 : (∑ p : E × Option (Fin m), φ (inl p) * rowOf tail head (inl p) (inr (inr (K, j)))) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨σ, o⟩ _
    cases o with
    | none => simp [rowOf, deltaRowU]
    | some j' => rw [rowOf_emom]; simp [Pi.single_apply]
  rw [h1, zero_add]
  rw [Fintype.sum_prod_type]
  have hK : ∀ K' : C, K' ∈ (univ : Finset C) → K' ≠ K →
      (∑ j' : Fin b, φ (inr (K', j')) * rowOf tail head (inr (K', j')) (inr (inr (K, j)))) = 0 := by
    intro K' _ hK'
    apply Finset.sum_eq_zero
    intro j' _
    rw [rowOf_bmom]
    simp [Pi.single_apply, hK', Ne.symm hK']
  have hK0 : K ∉ (univ : Finset C) →
      (∑ j' : Fin b, φ (inr (K, j')) * rowOf tail head (inr (K, j')) (inr (inr (K, j)))) = 0 :=
    fun h => absurd (Finset.mem_univ K) h
  rw [Finset.sum_eq_single K hK hK0]
  have hj : ∀ j' : Fin b, j' ∈ (univ : Finset (Fin b)) → j' ≠ j →
      φ (inr (K, j')) * rowOf tail head (inr (K, j')) (inr (inr (K, j))) = 0 := by
    intro j' _ hj'
    rw [rowOf_bmom]
    simp [Pi.single_apply, hj', Ne.symm hj']
  have hj0 : j ∉ (univ : Finset (Fin b)) →
      φ (inr (K, j)) * rowOf tail head (inr (K, j)) (inr (inr (K, j))) = 0 :=
    fun h => absurd (Finset.mem_univ j) h
  rw [Finset.sum_eq_single j hj hj0]
  rw [rowOf_bmom]
  simp [Pi.single_apply]

/-- G_h 的 δ 行作用（= 契约 z = G_h u 的 δ 分量）：(G_h u)(δ_σ) = u_tailσ − u_headσ -/
theorem mulVec_Gh_delta (u : UIdx V E C m b) (σ : E) :
    (Gh tail head *ᵥ u) (inl (σ, none)) = u (inl (tail σ)) - u (inl (head σ)) := by
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Gh, rowOf_delta]
  rw [Fintype.sum_sum_type]
  have h2 : (∑ x : (E × Fin m) ⊎ (C × Fin b), deltaRowU tail head σ (inr x) * u (inr x)) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨p | p⟩ _ <;> simp [deltaRowU]
  rw [h2, add_zero]
  exact deltaRow_dot tail head σ (fun ν => u (inl ν))

/-- G_h 的边矩行作用：(G_h u)(a_σ^{(j+1)}) = 边矩未知量 -/
theorem mulVec_Gh_emom (u : UIdx V E C m b) (σ : E) (j : Fin m) :
    (Gh tail head *ᵥ u) (inl (σ, some j)) = u (inr (inl (σ, j))) := by
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Gh, rowOf_emom]
  simpa using sum_single_mul (ι := UIdx V E C m b) (inr (inl (σ, j))) 1 u

/-- G_h 的泡矩行作用：(G_h u)(b̃_K^{(j)}) = 泡矩未知量 -/
theorem mulVec_Gh_bmom (u : UIdx V E C m b) (K : C) (j : Fin b) :
    (Gh tail head *ᵥ u) (inr (K, j)) = u (inr (inr (K, j))) := by
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Gh, rowOf_bmom]
  simpa using sum_single_mul (ι := UIdx V E C m b) (inr (inr (K, j))) 1 u

end Row

/-! ## 2. 能量、面共轭 φ、显式 F̂ 与残差 r（契约：z=G_h u；φ=∂E/∂z；r=G_hᵀφ） -/

section Scheme

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {m b : ℕ}
variable (tail head : E → V)
variable (Mk : C → Matrix (ZIdx E C m b) (ZIdx E C m b) ℝ)

/-- 装配 Gram W_h = Σ_K M_K（M_K = Σ_q ω_q J_qᵀΛ_qJ_q，spec §3；逐胞支撑） -/
def Wof : Matrix (ZIdx E C m b) (ZIdx E C m b) ℝ := ∑ K : C, Mk K

/-- 逐胞通量 F_{K,l} = (M_K z)_l（∂E_K/∂d_K 嵌入全局面组） -/
def Fk (K : C) (z : ZIdx E C m b → ℝ) : ZIdx E C m b → ℝ := Mk K *ᵥ z

/-- 面共轭 φ = ∂E/∂z = W_h z -/
def phi (z : ZIdx E C m b → ℝ) : ZIdx E C m b → ℝ := Wof Mk *ᵥ z

/-- **F̂ 的显式构造（面局部单值）**：面组分量 l 的通量 = 支撑胞逐胞通量之和；
边界面 cellsOf = {K} 单侧项；内面 = 两胞之和。 -/
def Fhat (edgesOf : C → Finset E) (z : ZIdx E C m b → ℝ) (l : ZIdx E C m b) : ℝ :=
  ∑ K ∈ cellsOf edgesOf l, Fk Mk K z l

/-! ### 链式法则刻画（φ=∂E/∂z、r=∇_u E）：二次型方向导数 -/

section Chain

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- 二次能量 qE(D,K,u) = ½ (Du)ᵀ K (Du) -/
noncomputable def qE (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (u : ι → ℝ) : ℝ :=
  2⁻¹ * ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ u)))

/-- 二次梯度 qR(D,K,u) = Dᵀ (K (D u)) -/
def qR (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (u : ι → ℝ) : ι → ℝ :=
  Dᵀ *ᵥ (K *ᵥ (D *ᵥ u))

lemma qdot_add_left (u v w : ι → ℝ) : (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w := by
  rw [dotProduct_comm (u + v) w, dotProduct_add, dotProduct_comm w u, dotProduct_comm w v]

lemma qdot_smul_left (t : ℝ) (u w : ι → ℝ) : (t • u) ⬝ᵥ w = t * (u ⬝ᵥ w) := by
  rw [dotProduct_comm (t • u) w, dotProduct_smul, dotProduct_comm w u, smul_eq_mul]

/-- K 对称时双线性型对称 -/
lemma qdot_K_symm (K : Matrix α α ℝ) (hK : K = Kᵀ) (x y : α → ℝ) :
    y ⬝ᵥ (K *ᵥ x) = x ⬝ᵥ (K *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hK, dotProduct_comm (K *ᵥ y) x]

/-- 二次型展开：(x+ty)ᵀK(x+ty) = xᵀKx + 2t·xᵀKy + t²·yᵀKy -/
lemma quad_expand (K : Matrix α α ℝ) (hK : K = Kᵀ) (x y : α → ℝ) (t : ℝ) :
    (x + t • y) ⬝ᵥ (K *ᵥ (x + t • y))
      = x ⬝ᵥ (K *ᵥ x) + 2 * t * (x ⬝ᵥ (K *ᵥ y)) + t^2 * (y ⬝ᵥ (K *ᵥ y)) := by
  have h1 : K *ᵥ (x + t • y) = K *ᵥ x + t • (K *ᵥ y) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [h1, dotProduct_add, qdot_add_left, qdot_add_left]
  simp only [dotProduct_smul, qdot_smul_left, smul_eq_mul]
  rw [qdot_K_symm K hK y x]
  ring

/-- 能量沿方向的二次展开 -/
lemma qE_expand (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (hK : K = Kᵀ) (u v : ι → ℝ) (t : ℝ) :
    qE D K (u + t • v)
      = qE D K u + t * ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v))) + t * t * qE D K v := by
  simp only [qE]
  have hD : D *ᵥ (u + t • v) = D *ᵥ u + t • (D *ᵥ v) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hD, quad_expand K hK]
  field_simp
  ring

/-- 梯度恒等式点积形态：⟨qR u, v⟩ = (Du)ᵀ K (Dv) -/
lemma qR_dot (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (hK : K = Kᵀ) (u v : ι → ℝ) :
    qR D K u ⬝ᵥ v = (D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v)) := by
  rw [qR, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  exact qdot_K_symm K hK (D *ᵥ u) (D *ᵥ v)

/-- 主链式定理：t ↦ qE(u+tv) 在 0 处方向导数 = ⟨qR u, v⟩（梯度刻画） -/
theorem qR_directional (D : Matrix α ι ℝ) (K : Matrix α α ℝ) (hK : K = Kᵀ) (u v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => qE D K (u + t • v)) (qR D K u ⬝ᵥ v) 0 := by
  have hexp : (fun t : ℝ => qE D K (u + t • v))
      = fun t : ℝ =>
          qE D K u + t * ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v))) + t * t * qE D K v :=
    funext fun t => qE_expand D K hK u v t
  rw [hexp]
  have hderiv : HasDerivAt
      (fun t : ℝ => qE D K u + t * ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v))) + t * t * qE D K v)
      (((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v))) + 2 * 0 * qE D K v) 0 := by
    have p1 := HasDerivAt.add (hasDerivAt_const (0 : ℝ) (qE D K u))
      ((hasDerivAt_id' (0:ℝ)).mul
        (hasDerivAt_const (0 : ℝ) ((D *ᵥ u) ⬝ᵥ (K *ᵥ (D *ᵥ v)))))
    have p2 := ((hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_id' (0:ℝ))).mul
      (hasDerivAt_const (0 : ℝ) (qE D K v))
    refine (HasDerivAt.add p1 p2).congr_deriv ?_
    ring
  refine hderiv.congr_deriv ?_
  rw [← qR_dot D K hK u v]
  ring

/-- 转置点积恒等式：x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y -/
lemma dotProduct_transpose_mulVec {L U : Type} [Fintype L] [Fintype U]
    (A : Matrix L U ℝ) (x : U → ℝ) (y : L → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  simp only [Matrix.mulVec_transpose, Matrix.vecMul_apply, Matrix.mulVec_apply, Matrix.row_apply,
    Matrix.col_apply, dotProduct]
  have hL : (∑ j : U, x j * ∑ i : L, y i * A i j) = ∑ j : U, ∑ i : L, x j * y i * A i j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hR : (∑ i : L, (∑ j : U, A i j * x j) * y i) = ∑ i : L, ∑ j : U, x j * y i * A i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hL, hR]
  exact (Finset.sum_comm (f := fun (i : L) (j : U) => x j * y i * A i j)).symm

end Chain

/-- 能量 E(u) = ½ zᵀ W_h z，z = G_h u（spec §3 二次型；能量与矩阵同求积 ⇒ Hessian 一致） -/
noncomputable def energy (u : UIdx V E C m b) : ℝ := qE (Gh tail head) (Wof Mk) u

/-- 残差 r = ∇_u E = G_hᵀ φ -/
def rvec (u : UIdx V E C m b) : UIdx V E C m b → ℝ := qR (Gh tail head) (Wof Mk) u

/-- 装配矩阵作用 A_h = G_hᵀ W_h G_h（链式作用形，规避矩阵乘实例坑；anq-1 教训） -/
def Ah (u : UIdx V E C m b) : UIdx V E C m b → ℝ := rvec tail head Mk u

/-! ### P1a：φ = ∂E/∂z、r = ∇_u E 的方向导数刻画 -/

/-- W 对称 ⇒ 装配 Gram 对称 -/
theorem Wof_transpose (hMksym : ∀ K : C, (Mk K)ᵀ = Mk K) : (Wof Mk)ᵀ = Wof Mk := by
  simp only [Wof, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun K _ => hMksym K

/-- **P1(a-1)** φ = ∂E/∂z：z-形式能量沿方向 w 的方向导数 = ⟨φ z, w⟩ -/
theorem p1_phi_directional (hMksym : ∀ K : C, (Mk K)ᵀ = Mk K) (z w : ZIdx E C m b → ℝ) :
    HasDerivAt (fun t : ℝ => qE (1 : Matrix (ZIdx E C m b) (ZIdx E C m b) ℝ) (Wof Mk) (z + t • w))
      (phi Mk z ⬝ᵥ w) 0 := by
  refine (qR_directional 1 (Wof Mk) (Wof_transpose Mk hMksym) z w).congr_deriv ?_
  simp [qR, phi, Matrix.one_mulVec, Matrix.transpose_one]

/-- **P1(a-2)** r = ∇_u E：u-形式能量沿方向 v 的方向导数 = ⟨r u, v⟩（链式法则本身） -/
theorem p1_r_directional (hMksym : ∀ K : C, (Mk K)ᵀ = Mk K) (u v : UIdx V E C m b → ℝ) :
    HasDerivAt (fun t : ℝ => energy tail head Mk (u + t • v)) (rvec tail head Mk u ⬝ᵥ v) 0 :=
  qR_directional (Gh tail head) (Wof Mk) (Wof_transpose Mk hMksym) u v

/-- 转置行展开：(G_hᵀ φ)(x) = ∑ l, φ(l)·D_h(l,x) —— incidence 分解的入口 -/
theorem rvec_expand (u x : UIdx V E C m b) :
    rvec tail head Mk u x
      = ∑ l : ZIdx E C m b, (Wof Mk *ᵥ (Gh tail head *ᵥ u)) l * rowOf tail head l x := by
  simp only [rvec, qR, Matrix.mulVec_transpose, Matrix.vecMul_apply, Matrix.col_apply,
    dotProduct, Gh]

/-- **P1(c-1)** 顶点残差行：r_ν = ∑ σ δRow(σ,ν)·φ(δ_σ)（±1 关联行展开） -/
theorem rvec_vertex (u : UIdx V E C m b) (ν : V) :
    rvec tail head Mk u (inl ν)
      = ∑ σ : E, deltaRow tail head σ ν * (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none)) := by
  rw [rvec_expand]
  exact sum_rowOf_inl tail head (Wof Mk *ᵥ (Gh tail head *ᵥ u)) ν

/-- **P1(c-2)** 边矩残差行：r_{(σ,j)} = F̂(a_σ^{(j+1)})（两胞平衡 F_K + F_L；边界面单侧） -/
theorem rvec_emom (u : UIdx V E C m b) (σ : E) (j : Fin m) :
    rvec tail head Mk u (inr (inl (σ, j)))
      = (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, some j)) := by
  rw [rvec_expand]
  exact sum_rowOf_emom tail head (Wof Mk *ᵥ (Gh tail head *ᵥ u)) σ j

/-- **P1(c-3)** 泡矩残差行：r_{(K,j)} = F̂(b̃_K^{(j)})（单胞方程） -/
theorem rvec_bmom (u : UIdx V E C m b) (K : C) (j : Fin b) :
    rvec tail head Mk u (inr (inr (K, j)))
      = (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inr (K, j)) := by
  rw [rvec_expand]
  exact sum_rowOf_bmom tail head (Wof Mk *ᵥ (Gh tail head *ᵥ u)) K j

/-- **P1(b)** 顶点残差的 incidence 形：r_ν = ∑_{ν=tail σ} F̂_σ − ∑_{ν=head σ} F̂_σ
（两端反号：同一面通量在尾端 +1、头端 −1） -/
theorem rvec_vertex_incidence (u : UIdx V E C m b) (ν : V) :
    rvec tail head Mk u (inl ν)
      = (∑ σ ∈ (univ : Finset E).filter (fun σ => ν = tail σ),
          (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none)))
      - (∑ σ ∈ (univ : Finset E).filter (fun σ => ν = head σ),
          (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none))) := by
  rw [rvec_vertex]
  simp only [deltaRow, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · have h : ∀ σ : E,
        (if ν = tail σ then (1:ℝ) else 0) * (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none))
          = if ν = tail σ then (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none)) else 0 := by
      intro σ; by_cases h : ν = tail σ <;> simp [h]
    simp only [h]
    exact sum_if_pred (fun σ => ν = tail σ) (fun σ => (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none)))
  · have h : ∀ σ : E,
        (if ν = head σ then (1:ℝ) else 0) * (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none))
          = if ν = head σ then (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none)) else 0 := by
      intro σ; by_cases h : ν = head σ <;> simp [h]
    simp only [h]
    exact sum_if_pred (fun σ => ν = head σ) (fun σ => (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none)))

/-- **P1（两端反号）** 顶点行 ±1 系数对同一面通量贡献和为 0（δ 行 (1,−1)） -/
theorem p1_two_end_antisym (σ : E) (hne : tail σ ≠ head σ) (f : ℝ) :
    deltaRow tail head σ (tail σ) * f + deltaRow tail head σ (head σ) * f = 0 :=
  deltaRow_antisym tail head σ hne f

/-- **P1（全局守恒）** ∑_ν r_ν = 0（行和零 ⇒ telescope；对任意残差态成立） -/
theorem p1_global_conservation (u : UIdx V E C m b) :
    ∑ ν : V, rvec tail head Mk u (inl ν) = 0 := by
  have h : ∑ ν : V, rvec tail head Mk u (inl ν)
      = ∑ ν : V, ∑ σ : E, deltaRow tail head σ ν * (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none)) :=
    Finset.sum_congr rfl fun ν _ => rvec_vertex tail head Mk u ν
  rw [h, Finset.sum_comm]
  have h2 : ∀ σ : E,
      (∑ ν : V, deltaRow tail head σ ν * (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none)))
        = (Wof Mk *ᵥ (Gh tail head *ᵥ u)) (inl (σ, none)) * ∑ ν : V, deltaRow tail head σ ν := by
    intro σ
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ => mul_comm _ _
  simp only [h2, sum_deltaRow, mul_zero]
  simp

/-! ### P1(b)：F̂ = φ（面局部单值）+ 边界面单侧项 -/

/-- 逐胞通量和 = 面共轭（无 binder） -/
theorem phi_eq_sum_Fk (z : ZIdx E C m b → ℝ) (l : ZIdx E C m b) :
    phi Mk z l = ∑ K : C, Fk Mk K z l := by
  simp only [phi, Fk, Wof, Matrix.sum_mulVec, Finset.sum_apply]

/-- **P1(b-1) F̂ = φ（面局部单值）**：两胞的 ∂E_K/∂δ 合成每面一个数。
binder hMklocal：Gram 逐胞支撑（M_K 在 K 的面组分量外零行；J_q 列支撑） -/
theorem p1_Fhat_eq_phi (edgesOf : C → Finset E)
    (hMklocal : ∀ K : C, ∀ l : ZIdx E C m b, K ∉ cellsOf edgesOf l → ∀ z : ZIdx E C m b → ℝ,
      (Mk K *ᵥ z) l = 0)
    (z : ZIdx E C m b → ℝ) : Fhat Mk edgesOf z = phi Mk z := by
  funext l
  simp only [Fhat, phi_eq_sum_Fk, Fk]
  exact Finset.sum_subset (Finset.subset_univ (cellsOf edgesOf l))
    (fun K _ hK => hMklocal K l hK z)

/-- **P1(b-2) 边界面单侧项**：cellsOf l = {K} ⇒ F̂_l = F_{K,l}（仅一胞贡献） -/
theorem p1_Fhat_boundary (edgesOf : C → Finset E) (l : ZIdx E C m b) (K : C)
    (h : cellsOf edgesOf l = {K}) (z : ZIdx E C m b → ℝ) :
    Fhat Mk edgesOf z l = Fk Mk K z l := by
  simp only [Fhat, h, Finset.sum_singleton]

/-- **P1(b-3) 内面两胞平衡**：cellsOf l = {K, L} ⇒ F̂_l = F_{K,l} + F_{L,l}
（边矩方程 F_K + F_L = 荷载 的左侧） -/
theorem p1_Fhat_two_cell (edgesOf : C → Finset E) (l : ZIdx E C m b) (K L : C) (hne : K ≠ L)
    (h : cellsOf edgesOf l = {K, L}) (z : ZIdx E C m b → ℝ) :
    Fhat Mk edgesOf z l = Fk Mk K z l + Fk Mk L z l := by
  simp only [Fhat, h]
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]

/-- **P1 主定理** r = D_hᵀ F̂（D_h = G_h 纯关联；F̂ = 单值面通量；边界面单侧在 F̂ 分解里） -/
theorem p1_r_eq_DhT_Fhat (edgesOf : C → Finset E)
    (hMklocal : ∀ K : C, ∀ l : ZIdx E C m b, K ∉ cellsOf edgesOf l → ∀ z : ZIdx E C m b → ℝ,
      (Mk K *ᵥ z) l = 0)
    (u : UIdx V E C m b) :
    rvec tail head Mk u = (Gh tail head)ᵀ *ᵥ Fhat Mk edgesOf (Gh tail head *ᵥ u) := by
  rw [p1_Fhat_eq_phi Mk edgesOf hMklocal (Gh tail head *ᵥ u)]
  rfl

end Scheme

/-! ## 3. P2：ker A_h = ker G_h = 常数（binder 显式；周期/Neumann = PSD + 1 维常数核） -/

section P2

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {m b : ℕ}
variable (tail head : E → V)
variable (Mk : C → Matrix (ZIdx E C m b) (ZIdx E C m b) ℝ)
variable (edgesOf : C → Finset E)

-- 解析输入（binder；物理来源注释）：
-- * hMkpsd：逐胞 M_K 半正定（Λ_q ⪰ 0、ω_q > 0 ⇒ 加权 Gram PSD；spec §3）。
-- * hMkpos：unisolvency 定理 U 的能量读法（E_K=0 ⇔ ∇p_K=0 ⇔ d=0，spec §6.2；
--   证明 = 定理 U + Λ ≻ 0 + 求积，本轮作 binder）。
-- * hMklocal：Gram 逐胞支撑（J_q 列在 K 的面组分量外为零）。
-- * hMksym：逐胞 M_K 对称（Hessian 一致性）。
-- * hcover：覆盖（每个面组分量属于某胞；无悬边）。
-- * hconn：网格图连通（f∘tail = f∘head 处处 ⇒ f 顶点常数）。

/-- 点积对第二变量求和交换 -/
lemma dotProduct_sum_right {L ι : Type} [Fintype L] [Fintype ι] (z : L → ℝ) (w : ι → (L → ℝ)) :
    z ⬝ᵥ (∑ i, w i) = ∑ i, z ⬝ᵥ w i := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **P2-1**：G_h u = 0 ⇔ u = 常数核向量（顶点常数 + 矩未知量 0；binder hconn 连通性） -/
theorem p2_kerG_eq_const (hconn : ∀ f : V → ℝ, (∀ σ : E, f (tail σ) = f (head σ)) →
    ∃ c : ℝ, ∀ ν : V, f ν = c) (u : UIdx V E C m b) :
    Gh tail head *ᵥ u = 0 ↔ ∃ c : ℝ, u = kconst c := by
  constructor
  · intro h
    have hδ : ∀ σ : E, u (inl (tail σ)) = u (inl (head σ)) := by
      intro σ
      have hrow := congrFun h (inl (σ, none))
      simp only [Pi.zero_apply] at hrow
      rw [mulVec_Gh_delta] at hrow
      linarith
    obtain ⟨c, hc⟩ := hconn (fun ν => u (inl ν)) hδ
    refine ⟨c, ?_⟩
    funext x
    cases x with
    | inl ν => exact hc ν
    | inr q =>
      rcases q with ⟨σ, j⟩ | ⟨K, j⟩
      · have hrow := congrFun h (inl (σ, some j))
        simp only [Pi.zero_apply] at hrow
        rw [mulVec_Gh_emom] at hrow
        simpa [kconst] using hrow
      · have hrow := congrFun h (inr (K, j))
        simp only [Pi.zero_apply] at hrow
        rw [mulVec_Gh_bmom] at hrow
        simpa [kconst] using hrow
  · rintro ⟨c, rfl⟩
    funext x
    simp only [Pi.zero_apply]
    cases x with
    | inl p =>
      rcases p with ⟨σ, o⟩
      cases o with
      | none =>
        rw [mulVec_Gh_delta]
        simp [kconst]
      | some j =>
        rw [mulVec_Gh_emom]
        simp [kconst]
    | inr p =>
      rcases p with ⟨K, j⟩
      rw [mulVec_Gh_bmom]
      simp [kconst]

/-- W_h 半正定（A_h 半正定 = W_h 半正定；binder hMkpsd） -/
theorem p2_Wof_psd (hMkpsd : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, 0 ≤ z ⬝ᵥ (Mk K *ᵥ z))
    (z : ZIdx E C m b → ℝ) : 0 ≤ z ⬝ᵥ (Wof Mk *ᵥ z) := by
  simp only [Wof, Matrix.sum_mulVec, dotProduct_sum_right]
  exact Finset.sum_nonneg fun K _ => hMkpsd K z

/-- **W_h 严格正定**（逐胞 unisolvency + 覆盖导出，无新增假设；binder hMkpsd/hMkpos/hcover） -/
theorem p2_Wof_pos (hMkpsd : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, 0 ≤ z ⬝ᵥ (Mk K *ᵥ z))
    (hMkpos : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, z ⬝ᵥ (Mk K *ᵥ z) = 0 →
      ∀ l : ZIdx E C m b, K ∈ cellsOf edgesOf l → z l = 0)
    (hcover : ∀ l : ZIdx E C m b, ∃ K : C, K ∈ cellsOf edgesOf l)
    (z : ZIdx E C m b → ℝ) (hz : z ≠ 0) : 0 < z ⬝ᵥ (Wof Mk *ᵥ z) := by
  simp only [Wof, Matrix.sum_mulVec, dotProduct_sum_right]
  by_contra hle
  have h0 : ∑ K : C, z ⬝ᵥ (Mk K *ᵥ z) = 0 := by
    have hnn : ∀ K : C, 0 ≤ z ⬝ᵥ (Mk K *ᵥ z) := fun K => hMkpsd K z
    have hsumnn : 0 ≤ ∑ K : C, z ⬝ᵥ (Mk K *ᵥ z) := Finset.sum_nonneg fun K _ => hnn K
    linarith
  have hterm : ∀ K : C, z ⬝ᵥ (Mk K *ᵥ z) = 0 := by
    intro K
    have hleK : z ⬝ᵥ (Mk K *ᵥ z) ≤ ∑ K' : C, z ⬝ᵥ (Mk K' *ᵥ z) :=
      Finset.single_le_sum (fun K' _ => hMkpsd K' z) (Finset.mem_univ K)
    linarith
  have hzK : ∀ K : C, ∀ l : ZIdx E C m b, K ∈ cellsOf edgesOf l → z l = 0 := fun K =>
    hMkpos K z (hterm K)
  apply hz
  funext l
  obtain ⟨K, hK⟩ := hcover l
  exact hzK K l hK

/-- **P2-2** ker A_h = ker G_h（binder hMkpsd/hMkpos/hcover）：严格正定须核刻画的第一半 -/
theorem p2_kerA_eq_kerG (hMkpsd : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, 0 ≤ z ⬝ᵥ (Mk K *ᵥ z))
    (hMkpos : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, z ⬝ᵥ (Mk K *ᵥ z) = 0 →
      ∀ l : ZIdx E C m b, K ∈ cellsOf edgesOf l → z l = 0)
    (hcover : ∀ l : ZIdx E C m b, ∃ K : C, K ∈ cellsOf edgesOf l)
    (u : UIdx V E C m b → ℝ) : Ah tail head Mk u = 0 ↔ Gh tail head *ᵥ u = 0 := by
  constructor
  · intro h
    have hq : (Gh tail head *ᵥ u) ⬝ᵥ (Wof Mk *ᵥ (Gh tail head *ᵥ u)) = 0 := by
      have h1 : u ⬝ᵥ Ah tail head Mk u = 0 := by rw [h]; simp
      rw [Ah, rvec, qR, dotProduct_transpose_mulVec] at h1
      exact h1
    by_contra hne
    exact (ne_of_gt (p2_Wof_pos Mk edgesOf hMkpsd hMkpos hcover (Gh tail head *ᵥ u) hne)) hq
  · intro h
    rw [Ah, rvec, qR, h, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **P2-3** ker A_h = ker G_h = 常数核 span{(1,0,0)}（binder hconn + Gram 三件套）。
周期/Neumann 读法 = PSD + 1 维常数核（不是无条件 SPD）。 -/
theorem p2_kerA_eq_const (hMkpsd : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, 0 ≤ z ⬝ᵥ (Mk K *ᵥ z))
    (hMkpos : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, z ⬝ᵥ (Mk K *ᵥ z) = 0 →
      ∀ l : ZIdx E C m b, K ∈ cellsOf edgesOf l → z l = 0)
    (hcover : ∀ l : ZIdx E C m b, ∃ K : C, K ∈ cellsOf edgesOf l)
    (hconn : ∀ f : V → ℝ, (∀ σ : E, f (tail σ) = f (head σ)) → ∃ c : ℝ, ∀ ν : V, f ν = c)
    (u : UIdx V E C m b → ℝ) : Ah tail head Mk u = 0 ↔ ∃ c : ℝ, u = kconst c :=
  (p2_kerA_eq_kerG Mk edgesOf hMkpsd hMkpos hcover u).trans
    (p2_kerG_eq_const tail head hconn u)

/-- **P2-4** E(u) = 0 ⇔ u = 常数核向量（严格凸的核刻画） -/
theorem p2_energy_zero_iff_const (hMkpsd : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, 0 ≤ z ⬝ᵥ (Mk K *ᵥ z))
    (hMkpos : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, z ⬝ᵥ (Mk K *ᵥ z) = 0 →
      ∀ l : ZIdx E C m b, K ∈ cellsOf edgesOf l → z l = 0)
    (hcover : ∀ l : ZIdx E C m b, ∃ K : C, K ∈ cellsOf edgesOf l)
    (hconn : ∀ f : V → ℝ, (∀ σ : E, f (tail σ) = f (head σ)) → ∃ c : ℝ, ∀ ν : V, f ν = c)
    (u : UIdx V E C m b → ℝ) : energy tail head Mk u = 0 ↔ ∃ c : ℝ, u = kconst c := by
  constructor
  · intro h
    have hq : (Gh tail head *ᵥ u) ⬝ᵥ (Wof Mk *ᵥ (Gh tail head *ᵥ u)) = 0 := by
      have h2 : (Gh tail head *ᵥ u) ⬝ᵥ (Wof Mk *ᵥ (Gh tail head *ᵥ u))
          = 2 * energy tail head Mk u := by
        simp only [energy, qE]
        ring
      rw [h2, h]
      ring
    by_cases hz : Gh tail head *ᵥ u = 0
    · exact (p2_kerG_eq_const tail head hconn u).mp hz
    · exact absurd hq (ne_of_gt (p2_Wof_pos Mk edgesOf hMkpsd hMkpos hcover _ hz))
  · rintro ⟨c, rfl⟩
    have hz : Gh tail head *ᵥ (kconst c) = 0 :=
      (p2_kerG_eq_const tail head hconn (kconst c)).mpr ⟨c, rfl⟩
    simp [energy, qE, hz]

/-- **P2-5** A_h 双线性型对称（对称 = W_h 对称，契约 SPD 口径；binder hMksym） -/
theorem p2_Ah_symmetric (hMksym : ∀ K : C, (Mk K)ᵀ = Mk K)
    (u v : UIdx V E C m b → ℝ) : u ⬝ᵥ Ah tail head Mk v = v ⬝ᵥ Ah tail head Mk u := by
  simp only [Ah, rvec, qR]
  rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  exact qdot_K_symm (Wof Mk) (Wof_transpose Mk hMksym).symm
    (Gh tail head *ᵥ v) (Gh tail head *ᵥ u)

/-- **P2-6** A_h 半正定（半正定 = W_h 半正定；binder hMkpsd） -/
theorem p2_Ah_psd (hMkpsd : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, 0 ≤ z ⬝ᵥ (Mk K *ᵥ z))
    (u : UIdx V E C m b → ℝ) : 0 ≤ u ⬝ᵥ Ah tail head Mk u := by
  simp only [Ah, rvec, qR]
  rw [dotProduct_transpose_mulVec]
  exact p2_Wof_psd Mk hMkpsd (Gh tail head *ᵥ u)

/-- **P2-7** 去常数模严格正定（正性半边）：u 非常数核向量 ⇒ uᵀA_h u > 0 -/
theorem p2_quad_pos_of_nonconst (hMkpsd : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, 0 ≤ z ⬝ᵥ (Mk K *ᵥ z))
    (hMkpos : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, z ⬝ᵥ (Mk K *ᵥ z) = 0 →
      ∀ l : ZIdx E C m b, K ∈ cellsOf edgesOf l → z l = 0)
    (hcover : ∀ l : ZIdx E C m b, ∃ K : C, K ∈ cellsOf edgesOf l)
    (hconn : ∀ f : V → ℝ, (∀ σ : E, f (tail σ) = f (head σ)) → ∃ c : ℝ, ∀ ν : V, f ν = c)
    (u : UIdx V E C m b → ℝ) (hu : ¬ ∃ c : ℝ, u = kconst c) :
    0 < u ⬝ᵥ Ah tail head Mk u := by
  rw [Ah, rvec, qR, dotProduct_transpose_mulVec]
  by_cases hz : Gh tail head *ᵥ u = 0
  · exact absurd ((p2_kerG_eq_const tail head hconn u).mp hz) hu
  · exact p2_Wof_pos Mk edgesOf hMkpsd hMkpos hcover _ hz

/-- **P2-8** 零均值商空间上严格正定（SPD 只在此谈；需 Nonempty V）：
∑_ν u_ν = 0 ∧ u ≠ 0 ⇒ uᵀA_h u > 0。常数模商掉后正定（Dirichlet 固定常数同款）。
**不主张 h 一致均匀稳定**（那是对参考 H1/Gram 的广义特征值下界，裸 λ_min 不作数）。 -/
theorem p2_spd_zero_mean (hMkpsd : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, 0 ≤ z ⬝ᵥ (Mk K *ᵥ z))
    (hMkpos : ∀ K : C, ∀ z : ZIdx E C m b → ℝ, z ⬝ᵥ (Mk K *ᵥ z) = 0 →
      ∀ l : ZIdx E C m b, K ∈ cellsOf edgesOf l → z l = 0)
    (hcover : ∀ l : ZIdx E C m b, ∃ K : C, K ∈ cellsOf edgesOf l)
    (hconn : ∀ f : V → ℝ, (∀ σ : E, f (tail σ) = f (head σ)) → ∃ c : ℝ, ∀ ν : V, f ν = c)
    (hV : Nonempty V) (u : UIdx V E C m b → ℝ)
    (hmean : ∑ ν : V, u (inl ν) = 0) (hne : u ≠ 0) :
    0 < u ⬝ᵥ Ah tail head Mk u := by
  refine p2_quad_pos_of_nonconst Mk edgesOf hMkpsd hMkpos hcover hconn u ?_
  intro hex
  obtain ⟨c, rfl⟩ := hex
  apply hne
  have h2 : (Fintype.card V : ℝ) * c = 0 := by
    have hs : (∑ ν : V, (c : ℝ)) = (Fintype.card V : ℝ) * c := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [kconst] at hmean
    rw [← hs]
    exact hmean
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hV).ne'
  have hc : c = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hcard
    · exact h
  funext x
  cases x with
  | inl ν => simp [kconst, hc]
  | inr q => rcases q with ⟨p | p⟩ <;> simp [kconst]

end P2

/-! ## 4. P3：复现（定理 U ⇒ R(D(u)) = u ⇒ 能量精确） -/

section P3

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {m b n : ℕ}

/-- **P3-1 复现定理**：矩条件（重构按定义满足矩方程）+ unisolvency（定理 U，Mom 单射）
⇒ R(D(u)) = u（系数复现）。binder hMomrec/hUnisol。 -/
theorem p3_reproduction
    (Mom : Matrix (ZIdx E C m b) (Fin n) ℝ) (Crec : Matrix (Fin n) (ZIdx E C m b) ℝ)
    (hMomrec : ∀ d : ZIdx E C m b → ℝ, Mom *ᵥ (Crec *ᵥ d) = d)
    (hUnisol : ∀ x : Fin n → ℝ, Mom *ᵥ x = 0 → x = 0) (c : Fin n → ℝ) :
    Crec *ᵥ (Mom *ᵥ c) = c := by
  have h2 : Mom *ᵥ (Crec *ᵥ (Mom *ᵥ c) - c) = 0 := by
    rw [Matrix.mulVec_sub, hMomrec (Mom *ᵥ c)]
    ring
  have h3 := hUnisol (Crec *ᵥ (Mom *ᵥ c) - c) h2
  exact sub_eq_zero.mp h3

/-- 复现 ⇒ 逐求积点梯度精确：J_q (R(D(u))) = J_q u -/
theorem p3_grad_reproduction
    {Q : Type} [Fintype Q] (Gq : Q → Matrix (Fin 2) (Fin n) ℝ)
    (Mom : Matrix (ZIdx E C m b) (Fin n) ℝ) (Crec : Matrix (Fin n) (ZIdx E C m b) ℝ)
    (hMomrec : ∀ d : ZIdx E C m b → ℝ, Mom *ᵥ (Crec *ᵥ d) = d)
    (hUnisol : ∀ x : Fin n → ℝ, Mom *ᵥ x = 0 → x = 0) (q : Q) (c : Fin n → ℝ) :
    Gq q *ᵥ (Crec *ᵥ (Mom *ᵥ c)) = Gq q *ᵥ c := by
  rw [p3_reproduction Mom Crec hMomrec hUnisol c]

/-- 离散能量（重构版）：E_h(d) = ½ Σ_q ω_q ∇p(x_q;d)ᵀΛ_q∇p(x_q;d)，∇p(x_q;d)=J_q(Crec d)。
q_m/φ_j 规范基 + 次数精确求积 = 几何定标，非参数（spec §8）。 -/
noncomputable def Eh {Q : Type} [Fintype Q] (wq : Q → ℝ)
    (Gq : Q → Matrix (Fin 2) (Fin n) ℝ) (Lam : Q → Matrix (Fin 2) (Fin 2) ℝ)
    (Crec : Matrix (Fin n) (ZIdx E C m b) ℝ) (d : ZIdx E C m b → ℝ) : ℝ :=
  2⁻¹ * ∑ q : Q, wq q * ((Gq q *ᵥ (Crec *ᵥ d)) ⬝ᵥ (Lam q *ᵥ (Gq q *ᵥ (Crec *ᵥ d))))

/-- 真能量密度求积：E_ex(c) = ½ Σ_q ω_q ∇u(x_q)ᵀΛ_q∇u(x_q) -/
noncomputable def Eex {Q : Type} [Fintype Q] (wq : Q → ℝ)
    (Gq : Q → Matrix (Fin 2) (Fin n) ℝ) (Lam : Q → Matrix (Fin 2) (Fin 2) ℝ)
    (c : Fin n → ℝ) : ℝ :=
  2⁻¹ * ∑ q : Q, wq q * ((Gq q *ᵥ c) ⬝ᵥ (Lam q *ᵥ (Gq q *ᵥ c)))

/-- **P3-2 能量匹配**：u ∈ P_k（系数 c）⇒ E_h(D(u)) = 真能量密度求积（精确，spec §7.1） -/
theorem p3_energy_match {Q : Type} [Fintype Q] (wq : Q → ℝ)
    (Gq : Q → Matrix (Fin 2) (Fin n) ℝ) (Lam : Q → Matrix (Fin 2) (Fin 2) ℝ)
    (Mom : Matrix (ZIdx E C m b) (Fin n) ℝ) (Crec : Matrix (Fin n) (ZIdx E C m b) ℝ)
    (hMomrec : ∀ d : ZIdx E C m b → ℝ, Mom *ᵥ (Crec *ᵥ d) = d)
    (hUnisol : ∀ x : Fin n → ℝ, Mom *ᵥ x = 0 → x = 0) (c : Fin n → ℝ) :
    Eh wq Gq Lam Crec (Mom *ᵥ c) = Eex wq Gq Lam c := by
  simp only [Eh, Eex, p3_reproduction Mom Crec hMomrec hUnisol c]

/-- **P3-3 能量精确**（binder hquad = 求积精确性，deg Q ≥ 2(k−1)+deg Λ ⇒ 求积=积分）：
E_h(D(u)) = ½∫∇uᵀΛ∇u。hquad 是 G4/T4 求积误差界同族缺口（D 类），binder 如实标注。 -/
theorem p3_energy_exact {Q : Type} [Fintype Q] (wq : Q → ℝ)
    (Gq : Q → Matrix (Fin 2) (Fin n) ℝ) (Lam : Q → Matrix (Fin 2) (Fin 2) ℝ)
    (Mom : Matrix (ZIdx E C m b) (Fin n) ℝ) (Crec : Matrix (Fin n) (ZIdx E C m b) ℝ)
    (hMomrec : ∀ d : ZIdx E C m b → ℝ, Mom *ᵥ (Crec *ᵥ d) = d)
    (hUnisol : ∀ x : Fin n → ℝ, Mom *ᵥ x = 0 → x = 0)
    (Iex : (Fin n → ℝ) → ℝ) (hquad : ∀ c : Fin n → ℝ, Eex wq Gq Lam c = Iex c) (c : Fin n → ℝ) :
    Eh wq Gq Lam Crec (Mom *ᵥ c) = Iex c := by
  rw [p3_energy_match wq Gq Lam Mom Crec hMomrec hUnisol c, hquad c]

end P3

/-! ## 5. P4：参数清单（空） -/

section P4

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]
variable {m b : ℕ}
variable (tail head : E → V)
variable (Mk : C → Matrix (ZIdx E C m b) (ZIdx E C m b) ℝ)

/-- **P4-1** 能量二次型不含任何自由参数：只由 G_h（拓扑关联）、W_h（= Σ M_K，几何定标）
与场值 u 决定（定义层检查；q_m/φ_j 规范基、次数精确求积均几何定标，spec §8） -/
theorem p4_parameter_free (u : UIdx V E C m b → ℝ) :
    energy tail head Mk u
      = 2⁻¹ * ((Gh tail head *ᵥ u) ⬝ᵥ (Wof Mk *ᵥ (Gh tail head *ᵥ u))) := rfl

/-- **P4-2** 通量即能量面共轭 F̂ = φ = W_h z（spec §4 mimetic 伴随恒等式的能量版）：
无独立通量参数、无稳定化项。P2 核刻画（p2_kerA_eq_const）在零稳定项下成立——
unisolvency 顶替稳定化（spec §6.2「稳定项：不需要」）。 -/
theorem p4_flux_is_conjugate (edgesOf : C → Finset E)
    (hMklocal : ∀ K : C, ∀ l : ZIdx E C m b, K ∉ cellsOf edgesOf l → ∀ z : ZIdx E C m b → ℝ,
      (Mk K *ᵥ z) l = 0)
    (z : ZIdx E C m b → ℝ) : Fhat Mk edgesOf z = Wof Mk *ᵥ z :=
  p1_Fhat_eq_phi Mk edgesOf hMklocal z

end P4

/-! ## 6. 公理审计（仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms Hke1.deltaRow_dot
#print axioms Hke1.sum_rowOf_inl
#print axioms Hke1.sum_rowOf_emom
#print axioms Hke1.sum_rowOf_bmom
#print axioms Hke1.mulVec_Gh_delta
#print axioms Hke1.p1_phi_directional
#print axioms Hke1.p1_r_directional
#print axioms Hke1.rvec_vertex_incidence
#print axioms Hke1.p1_two_end_antisym
#print axioms Hke1.p1_global_conservation
#print axioms Hke1.p1_Fhat_eq_phi
#print axioms Hke1.p1_Fhat_two_cell
#print axioms Hke1.p1_r_eq_DhT_Fhat
#print axioms Hke1.p2_kerG_eq_const
#print axioms Hke1.p2_Wof_pos
#print axioms Hke1.p2_kerA_eq_kerG
#print axioms Hke1.p2_kerA_eq_const
#print axioms Hke1.p2_energy_zero_iff_const
#print axioms Hke1.p2_Ah_symmetric
#print axioms Hke1.p2_Ah_psd
#print axioms Hke1.p2_quad_pos_of_nonconst
#print axioms Hke1.p2_spd_zero_mean
#print axioms Hke1.p3_reproduction
#print axioms Hke1.p3_grad_reproduction
#print axioms Hke1.p3_energy_match
#print axioms Hke1.p3_energy_exact
#print axioms Hke1.p4_parameter_free
#print axioms Hke1.p4_flux_is_conjugate

end Hke1
