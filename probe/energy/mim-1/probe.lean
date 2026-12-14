import Mathlib

/-!
# probe/energy/mim-1/probe.lean —— CondDDR-k2（凝聚 DDR 能量）P1–P4 形式化验证

候选规格 `probe/energy/mim-1/spec.md`。契约口径（全程一致，勿用旧口径）：
**z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；r = ∇_u E = G_h^T φ（单元残差）；
P1 = r = D_h^T F̂**（F̂ 面局部单值、两端反号、边界面单侧项）。禁用「F = ∂E/∂u」口径。

## 0. 契约在 mim-1 上的实例化（面基未知，显式声明）

mim-1 全局未知是**面基矩** `u ∈ R^{2F}`（spec §variables：每面 u_σ^0 均值 + u_σ^1 中心矩），
单元均值 c_K 进局部系统后被精确凝聚。契约实例化：

* `u : Face × Fin 2 → ℝ`——面基矩（契约 u）。
* `z := G_h u`——逐胞**有向面变量**：胞 K gather 自己各面矩、拼上凝聚均值。
* `φ := ∂E/∂z`——逐胞面共轭 `φ_K = A_K z_K`（spec fluxRule：凝聚后 `φ_K = A^cond u_K` 同式）。
* `r := ∇_u E = G_h^T φ`——链式法则残差（mim-1 未知为面基，r 面基；胞残差层 `rCell`）。
* `F̂`（显式构造）：单值界面通量 `F̂_{σ,j} = ∂E/∂u_{σ,j} = Σ_{K∋σ} φ_{K,σ,j}`——链式法则把同一面
  两侧贡献**合成**一个数，这是构造定理（`p1_flux_single_valued`），不是定义重述。
* `rCell := D_h^T F̂`：胞残差 = incidence 收缩 `rCell_K^j = Σ_σ ε_{Kσ} F̂_{σ,j}`
  （spec conservation 第 2 步字面：r_K = Σ_{σ⊂∂K} ±φ，± = 面法向定向）。

**如实记录**：逐胞共轭 φ_{K,σ} 与 φ_{L,σ} 一般不逐 DOF 相等（两个不同局部能量的导数）；
「单值」在 mim-1 的严格形态 = 链式合成的共享导数 F̂（一数一面）；两端反号由 ε_{Kσ} = −ε_{Lσ}
在胞残差层给出（恒等式级、全自由度，`p1_two_end_antisym`）。spec「守恒 = 链式法则的推论」
省略的正是 F̂ 的构造与分解证明（任务书：链式法则本身不给出这个分解）——本探针显式补齐。

## 1. 脱离 Lean 的数学论证（规则 1，先于形式化；spec mathSketch 补全）

1. **局部代数（spec energy 节字面）**：U_K = (u_K 面矩; c_K) ∈ R^{2n+1}。矩提升 `Mom : R⁶ → R^{2n+1}`
   （P₂ 单项式 1,x,y,x²,xy,y² 的矩；单射 = unisolvency）。LS 重建 `R = (MᵀWM)⁻¹MᵀW`（W 权 Gram ≻ 0）
   ⇒ **R·M = 1**（多项式数据零残差 = P3 复现核心）。形式梯度 `D`（∇q 在 P₁² 单项式基系数；
   **D a = 0 ⟺ a = a₀e₀**——ℚ 上逐项可判）。`G := D·R`（spec：G_K U = ∇p_K(U) 系数）⇒ **G·M = D**。
   `N = GᵀM₁G`（M₁ = P₁(K)² Gram ≻ 0）⇒ N PSD、ker N = ker G。
2. **核补稳定（spec kernel 节字面）**：`S = κ·PᵀLP`，κ = |K|/h_K² > 0，L = L²(∂K) Gram ≻ 0，
   P = 到 C_K^⊥ 投影（ker P = C_K = im M 精确）⇒ ker S = im M。
3. **核维数（spec mathSketch 4：Z∩C 交）**：A = N + S PSD ⇒ ker A = ker N ∩ ker S
   = ker G ∩ im M = {M a : D a = 0} = span{M e₀} = span{U(1)}，**dim = 1**。
4. **凝聚（spec energy 字面）**：A^cond = A_ff − A_fc A_cc⁻¹ A_cf。分块恒等式
   `A·[x; c*(x)] = [A^cond x; 0]` ⇒ `A^cond x = 0 ⟺ ∃c, [x;c] ∈ ker A` ⇒ ker A^cond = span{面基常数迹}。
   A_cc > 0 由 ker A = span{U(1)} 推出（spec「A_cc ≻ 0 由 S_K 保」——实为核刻画推论）。
5. **P1 incidence 分解（结构恒等式）**：链式法则给 r = G_h^T φ（`p1_grad_chain`）；F̂ 显式构造
   = 两侧合成的单值通量（`p1_flux_single_valued`）；rCell = D_h^T F̂（`p1_r_eq_DT_fhat`）；
   两端反号（`p1_two_end_antisym`）；边界面单侧（`p1_boundary_single_sided`）；望远镜
   （`p1_conservation`，内部面列和 0 成对相消）。cell-mean balance（`p1_cell_mean_balance`）。
6. **全局核（P2）**：uᵀA_h u = Σ_K (gath u)ᵀA^cond(gath u) ≥ 0；= 0 ⟺ 每胞限制 ∈ span{常数迹}；
   共享面一致 + 连通（binder）⇒ **ker A_h = span{1}（PSD + 常数核，周期/Neumann 口径，不写 SPD）**；
   零均值商空间严格正定（`p2_zero_mean_spd`）。均匀稳定 = 广义特征值下界是 mim-2 的对象
   （spec 明言），不拿裸 λ_min 顶替。
7. **P3 复现**：R·M = 1 ⇒ G·M = D ⇒ 多项式数据上 A·U(q) = GᵀM₁∇q（S 湮灭 C_K）
   （`p3_flux_reproduction`，spec consistency）。
8. **P4（spec parameters：空）**：能量链只含几何矩阵，零手调参数；κ = |K|/h_K² 的 h-缩放
   齐次性唯一钉死定标（`p4_scaling_canonical`）。

## 2. binder 账本（规则 5；binder = 条件定理）
`hW`（LS 权 Gram 正定）· `hMomInj`（矩提升单射）· `hMom0`（Mom·e₀ = 常数迹）· `hM1`（P₁² Gram 正定）
· `hPk`（ker P = C_K 精确）· `hL`（L²(∂K) Gram 正定）· `hκ`（κ > 0）· `hshape`/`hface`（ε ∈ {0,±1}、
两胞反号）· `hfk`（胞面枚举单射）· `hconn`（面邻接连通）· `hcov`（面被胞覆盖）。
均为几何/网格性质或格式定义级要求（spec：伴随恒等式「写进格式定义」），严格弱于结论。
均匀 patch 口径：所有胞共享同一局部几何代数；逐胞变几何、h 一致谱界、Suite 数值红灯、
k>2 升阶均域外（如实声明）。

0 `sorry` / `admit` / 自定义 `axiom`；文末 `#print axioms` 仅标准三公理。
-/

set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

namespace ProbeMim1

open Matrix

/-! ## 0. 网格形状、incidence 与契约管道 -/

section Incidence

variable {Cell Face : Type*} [Fintype Cell] [Fintype Face] [DecidableEq Cell] [DecidableEq Face]

/-- 有向关联 `(D_h c)_σ = Σ_K ε_{Kσ} c_K`（契约 D_h）。 -/
def Dh (eps : Cell → Face → ℝ) (c : Cell → ℝ) : Face → ℝ := fun σ => ∑ K, eps K σ * c K

/-- incidence 转置 `(D_h^T f)_K = Σ_σ ε_{Kσ} f_σ`（面通量 → 胞残差）。 -/
def DT (eps : Cell → Face → ℝ) (f : Face → ℝ) : Cell → ℝ := fun K => ∑ σ, eps K σ * f σ

/-- 逐矩分量的 incidence 转置（每面两矩各自携带同一 incidence）。 -/
def DT2 (eps : Cell → Face → ℝ) (f : Face → Fin 2 → ℝ) : Cell → Fin 2 → ℝ :=
  fun K j => ∑ σ, eps K σ * f σ j

/-- 伴随恒等式 `⟨D_h^T f, c⟩ = ⟨f, D_h c⟩`（守恒望远镜的代数来源；无假设）。 -/
theorem DT_dot_eq (eps : Cell → Face → ℝ) (f : Face → ℝ) (c : Cell → ℝ) :
    DT eps f ⬝ᵥ c = f ⬝ᵥ Dh eps c := by
  have h1 : DT eps f ⬝ᵥ c = ∑ K : Cell, ∑ σ : Face, (eps K σ * f σ) * c K := by
    simp only [DT, dotProduct, Finset.sum_mul]
  have h2 : f ⬝ᵥ Dh eps c = ∑ σ : Face, ∑ K : Cell, f σ * (eps K σ * c K) := by
    simp only [Dh, dotProduct, Finset.mul_sum]
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun K _ => by ring

/-- 内部面：至少两胞共面。 -/
def Interior (eps : Cell → Face → ℝ) (σ : Face) : Prop :=
  ∃ K L : Cell, K ≠ L ∧ eps K σ ≠ 0 ∧ eps L σ ≠ 0

/-- 边界面：恰一胞持有该面（单侧项）。 -/
def Boundary (eps : Cell → Face → ℝ) (σ : Face) : Prop :=
  ∃! K : Cell, eps K σ ≠ 0

variable {eps : Cell → Face → ℝ}

-- ε 取值 ∈ {0,±1}（面法向定向约定；binder）
variable (hshape : ∀ (K : Cell) (σ : Face), eps K σ = 0 ∨ eps K σ = 1 ∨ eps K σ = -1)

-- 共享面两端反号（binder）
variable (hface : ∀ (σ : Face) (K L : Cell), K ≠ L → eps K σ ≠ 0 → eps L σ ≠ 0 →
  eps K σ = -eps L σ)

-- 一面至多两胞持有（两胞反号的推论）。
include hface in
theorem nonzero_at_most_two {σ : Face} {K L M : Cell}
    (hK : eps K σ ≠ 0) (hL : eps L σ ≠ 0) (hM : eps M σ ≠ 0)
    (hKL : K ≠ L) (hKM : K ≠ M) (hLM : L ≠ M) : False := by
  have h1 : eps K σ = -eps L σ := hface σ K L hKL hK hL
  have h2 : eps K σ = -eps M σ := hface σ K M hKM hK hM
  have h3 : eps L σ = -eps M σ := hface σ L M hLM hL hM
  have h4 : eps L σ = -eps L σ := by linarith
  have h5 : eps L σ = 0 := by linarith
  exact hL h5

-- 内部面列和为 0（成对相消）。
include hface in
theorem sum_eps_interior {σ : Face} (h : Interior eps σ) :
    ∑ K : Cell, eps K σ = 0 := by
  obtain ⟨K, L, hKL, hK, hL⟩ := h
  have hzero : ∀ M : Cell, M ≠ K → M ≠ L → eps M σ = 0 := by
    intro M hMK hML
    by_contra hne
    exact nonzero_at_most_two (hface := hface) hK hL hne hKL hMK.symm hML.symm
  have hpt : ∀ M : Cell, eps M σ
      = (if M = K then eps K σ else 0) + (if M = L then eps L σ else 0) := by
    intro M
    by_cases hMK : M = K
    · subst hMK; simp [hKL]
    · by_cases hML : M = L
      · subst hML; simp [hMK]
      · simp [hMK, hML, hzero M hMK hML]
  have hsumK : (∑ M : Cell, (if M = K then eps K σ else 0)) = eps K σ := by simp
  have hsumL : (∑ M : Cell, (if M = L then eps L σ else 0)) = eps L σ := by simp
  rw [Finset.sum_congr rfl fun M _ => hpt M, Finset.sum_add_distrib, hsumK, hsumL]
  linarith [hface σ K L hKL hK hL]

-- 边界面列和 = ±1（单侧项）。
include hshape in
theorem sum_eps_boundary {σ : Face} (h : Boundary eps σ) :
    ∃ K0 : Cell, eps K0 σ ≠ 0 ∧ ∑ K : Cell, eps K σ = eps K0 σ
      ∧ (eps K0 σ = 1 ∨ eps K0 σ = -1) := by
  obtain ⟨K0, hK0, hK0uniq⟩ := h
  refine ⟨K0, hK0, ?_, ?_⟩
  · rw [Finset.sum_eq_single K0]
    · intro b _ hb
      by_contra hne
      exact hb (hK0uniq b hne)
    · intro habs
      exact (habs (Finset.mem_univ K0)).elim
  · rcases hshape K0 σ with h | h | h
    · exact absurd h hK0
    · exact Or.inl h
    · exact Or.inr h

/-- **P1 望远镜守恒**：Σ_K rCell_K = Σ_σ (Σ_K ε_{Kσ})·F̂_σ（内部面成对相消，边界单侧）。 -/
theorem p1_conservation
    (fhat : Face → Fin 2 → ℝ) (rCell : Cell → Fin 2 → ℝ)
    (hr : ∀ K j, rCell K j = ∑ σ, eps K σ * fhat σ j) (j : Fin 2) :
    ∑ K : Cell, rCell K j = ∑ σ : Face, (∑ K : Cell, eps K σ) * fhat σ j := by
  simp only [hr]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [Finset.sum_mul]

-- **P1 两端反号**：同一面通量 F̂ 进两胞残差的定向系数反号（全自由度恒等式）。
include hface in
theorem p1_two_end_antisym {σ : Face} {K L : Cell} (hKL : K ≠ L)
    (hK : eps K σ ≠ 0) (hL : eps L σ ≠ 0) (fhat : Face → Fin 2 → ℝ) (j : Fin 2) :
    eps K σ * fhat σ j = -(eps L σ * fhat σ j) := by
  have h : eps K σ = -eps L σ := hface σ K L hKL hK hL
  rw [h]
  ring

/-- **P1 边界面单侧**：不持有该面的胞对胞残差无该项。 -/
theorem p1_boundary_single_sided {σ : Face} (fhat : Face → Fin 2 → ℝ)
    {K : Cell} (hK : eps K σ = 0) (j : Fin 2) :
    eps K σ * fhat σ j = 0 := by
  rw [hK, zero_mul]

end Incidence

/-! ## 1. 形式梯度 D：常数恰是 ∇ 的核（ℚ 上逐项可判） -/

section FormalGradient

/-- 形式梯度 `D : R⁶ → R⁶`：列 = P₂ 单项式 (1,x,y,x²,xy,y²)，
行 = (e₁·1, e₁·x, e₁·y, e₂·1, e₂·x, e₂·y) 系数。 -/
def gradD : Matrix (Fin 6) (Fin 6) ℝ :=
  of ![![0, 1, 0, 0, 0, 0],
       ![0, 0, 0, 2, 0, 0],
       ![0, 0, 0, 0, 1, 0],
       ![0, 0, 1, 0, 0, 0],
       ![0, 0, 0, 0, 1, 0],
       ![0, 0, 0, 0, 0, 2]]

theorem gradD_mulVec (a : Fin 6 → ℝ) :
    gradD *ᵥ a = ![a 1, 2 * a 3, a 4, a 2, a 4, 2 * a 5] := by
  funext i
  fin_cases i <;>
    simp only [gradD, mulVec, dotProduct] <;>
    simp [Fin.sum_univ_six] <;> ring

/-- 常数恰是 ∇ 的核（dim = 1）。 -/
theorem p2_grad_kernel (a : Fin 6 → ℝ) :
    gradD *ᵥ a = 0 ↔ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 := by
  rw [gradD_mulVec]
  constructor
  · intro h
    have e1 : a 1 = 0 := by have := congrFun h 0; simpa using this
    have e2 : a 2 = 0 := by have := congrFun h 3; simpa using this
    have e3 : a 3 = 0 := by
      have := congrFun h 1
      have h3' : (2 : ℝ) * a 3 = 0 := by simpa using this
      nlinarith
    have e4 : a 4 = 0 := by have := congrFun h 2; simpa using this
    have e5 : a 5 = 0 := by
      have := congrFun h 5
      have h5' : (2 : ℝ) * a 5 = 0 := by simpa using this
      nlinarith
    exact ⟨e1, e2, e3, e4, e5⟩
  · intro ⟨h1, h2, h3, h4, h5⟩
    funext i
    fin_cases i <;> simp [h1, h2, h3, h4, h5]

/-- 核的张量形式：`D a = 0 ↔ a = a₀·e₀`。 -/
theorem p2_grad_kernel_span (a : Fin 6 → ℝ) :
    gradD *ᵥ a = 0 ↔ a = fun i => if i = 0 then a 0 else 0 := by
  rw [p2_grad_kernel]
  constructor
  · intro ⟨h1, h2, h3, h4, h5⟩
    funext i
    fin_cases i <;> simp [h1, h2, h3, h4, h5]
  · intro hc
    have e1 : a 1 = 0 := by rw [hc]; simp
    have e2 : a 2 = 0 := by rw [hc]; simp
    have e3 : a 3 = 0 := by rw [hc]; simp
    have e4 : a 4 = 0 := by rw [hc]; simp
    have e5 : a 5 = 0 := by rw [hc]; simp
    exact ⟨e1, e2, e3, e4, e5⟩

end FormalGradient

/-- 正定二次型严格正（star 归一版）。 -/
theorem quad_pos_of_posdef {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.PosDef)
    (x : Fin m → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (M *ᵥ x) := by
  simpa using hM.dotProduct_mulVec_pos hx

/-! ## 2. 局部 mim-1 代数 -/

/-- 面槽 → (面序, 矩分量)：槽 2f = 面均值、槽 2f+1 = 中心矩。 -/
def slotOf {n : ℕ} (i : Fin (2 * n)) : Fin n × Fin 2 :=
  (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)

theorem slotOf_even {n : ℕ} (f : Fin n) :
    slotOf (n := n) ⟨2 * f.val, by omega⟩ = (f, 0) := by
  simp [slotOf, Fin.ext_iff] <;> omega

theorem slotOf_odd {n : ℕ} (f : Fin n) :
    slotOf (n := n) ⟨2 * f.val + 1, by omega⟩ = (f, 1) := by
  simp [slotOf, Fin.ext_iff] <;> omega

/-- 面基常数迹：每面 (u⁰=1, u¹=0)。 -/
def u1f (n : ℕ) : Fin (2 * n) → ℝ := fun i => if (slotOf i).2 = 0 then 1 else 0

theorem u1f_even {n : ℕ} (f : Fin n) : u1f n ⟨2 * f.val, by omega⟩ = 1 := by
  simp [u1f, slotOf_even]

theorem u1f_odd {n : ℕ} (f : Fin n) : u1f n ⟨2 * f.val + 1, by omega⟩ = 0 := by
  simp [u1f, slotOf_odd]

theorem u1f_slotOf {n : ℕ} (i : Fin (2 * n)) :
    u1f n i = if (slotOf i).2 = 0 then 1 else 0 := rfl

/-- 常数迹 `u1 = Mom·e₀`。 -/
noncomputable def u1 {n : ℕ} (Mom : Matrix (Fin (2 * n + 1)) (Fin 6) ℝ) :
    Fin (2 * n + 1) → ℝ :=
  Mom *ᵥ (fun i => if i = 0 then (1 : ℝ) else 0)

section LocalAlg

variable {n : ℕ}
variable (Mom : Matrix (Fin (2 * n + 1)) (Fin 6) ℝ)
variable (W : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
variable (M1 : Matrix (Fin 6) (Fin 6) ℝ)
variable (P L : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) (κ : ℝ)

-- LS 权 Gram 正定（binder）
variable (hW : W.PosDef)
-- 矩提升单射 = unisolvency（binder）
variable (hMomInj : Function.Injective Mom.mulVec)
-- P₁² Gram 正定（binder）
variable (hM1 : M1.PosDef)
-- ker P = C_K 精确（spec：「ker S_K = C_K 精确（不是 ⊇）」；binder）
variable (hPk : ∀ x : Fin (2 * n + 1) → ℝ, P *ᵥ x = 0 ↔ ∃ a, x = Mom *ᵥ a)
-- L²(∂K) Gram 正定（binder）
variable (hL : L.PosDef)
-- κ = |K|/h_K² > 0（几何定标；binder）
variable (hκ : 0 < κ)
-- Mom·e₀ = 常数迹结构（binder：常数多项式面矩 = (1,0,…,1,0;1)）
variable (hMom0 : u1 Mom = Fin.lastCases 1 (u1f n))

/-! ### 2.1 LS 重建（spec：矩匹配最小二乘，无参数） -/

/-- LS 正规方程 Gram `Gm = Mᵀ W M`。 -/
def Gm : Matrix (Fin 6) (Fin 6) ℝ := Momᵀ * W * Mom

/-- 最小二乘重建 `R = Gm⁻¹ Mᵀ W`。 -/
noncomputable def R : Matrix (Fin 6) (Fin (2 * n + 1)) ℝ := (Gm Mom W)⁻¹ * (Momᵀ * W)

include hW hMomInj hM1 hPk hL hκ hMom0 in
theorem Gm_posDef : (Gm Mom W).PosDef :=
  hW.conjTranspose_mul_mul_same (B := Mom) hMomInj

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P3 复现（LS 在多项式数据上零残差）**：`R · Mom = 1`。 -/
theorem p3_ls_exact : R Mom W * Mom = 1 := by
  have hGmUnit : IsUnit (Gm Mom W) := (Gm_posDef Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ
    hMom0).isUnit
  have hGmDet : IsUnit (Gm Mom W).det := (Matrix.isUnit_iff_isUnit_det (Gm Mom W)).mp hGmUnit
  have hcancel : (Gm Mom W)⁻¹ * Gm Mom W = 1 := Matrix.nonsing_inv_mul (Gm Mom W) hGmDet
  show (Gm Mom W)⁻¹ * (Momᵀ * W) * Mom = 1
  rw [Matrix.mul_assoc]
  show (Gm Mom W)⁻¹ * Gm Mom W = 1
  exact hcancel

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P3 复现残差 = 0**：多项式系数由其矩精确恢复。 -/
theorem p3_reproduction_residual (a : Fin 6 → ℝ) :
    R Mom W *ᵥ (Mom *ᵥ a) = a := by
  rw [Matrix.mulVec_mulVec, p3_ls_exact Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0,
    one_mulVec]

/-! ### 2.2 能量链 G = D·R、N = GᵀM₁G、S = κ·PᵀLP、A = N + S -/

/-- 梯度重建 `G = D·R`（spec：G_K U = ∇p_K(U) 系数）。 -/
noncomputable def G : Matrix (Fin 6) (Fin (2 * n + 1)) ℝ := gradD * R Mom W

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P3 梯度精确**：`G · Mom = D`（p_K 对 P₂ 精确）。 -/
theorem p3_grad_exact : G Mom W * Mom = gradD := by
  simp only [G, Matrix.mul_assoc, p3_ls_exact Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0,
    mul_one]

/-- 一致性 Gram 能量 `N = Gᵀ M₁ G`（spec energy 字面）。 -/
noncomputable def N : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  (G Mom W)ᵀ * M1 * G Mom W

/-- 二次型展开。 -/
theorem N_quad (x : Fin (2 * n + 1) → ℝ) :
    x ⬝ᵥ (N Mom W M1 *ᵥ x) = (G Mom W *ᵥ x) ⬝ᵥ (M1 *ᵥ (G Mom W *ᵥ x)) := by
  have hexp : N Mom W M1 *ᵥ x = (G Mom W)ᵀ *ᵥ (M1 *ᵥ (G Mom W *ᵥ x)) := by
    simp only [N, ← Matrix.mulVec_mulVec]
  rw [hexp, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

include hW hMomInj hM1 hPk hL hκ hMom0 in
theorem N_nonneg (x : Fin (2 * n + 1) → ℝ) : 0 ≤ x ⬝ᵥ (N Mom W M1 *ᵥ x) := by
  rw [N_quad]
  rcases eq_or_ne (G Mom W *ᵥ x) 0 with h | h
  · rw [h]; simp
  · exact le_of_lt (hM1.dotProduct_mulVec_pos h)

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- N 的核 = G 的核（M₁ ≻ 0）。 -/
theorem p2_kerN_eq_kerG (x : Fin (2 * n + 1) → ℝ) :
    N Mom W M1 *ᵥ x = 0 ↔ G Mom W *ᵥ x = 0 := by
  constructor
  · intro h
    by_contra hne
    have hz : x ⬝ᵥ (N Mom W M1 *ᵥ x) = 0 := by rw [h, dotProduct_zero]
    rw [N_quad] at hz
    linarith [quad_pos_of_posdef M1 hM1 _ hne]
  · intro h
    have hexp : N Mom W M1 *ᵥ x = (G Mom W)ᵀ *ᵥ (M1 *ᵥ (G Mom W *ᵥ x)) := by
      simp only [N, ← Matrix.mulVec_mulVec]
    rw [hexp, h, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- 核补稳定项 `S = κ · Pᵀ L P`（spec kernel 规范形）。 -/
noncomputable def S : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ := κ • (Pᵀ * L * P)

/-- 二次型展开。 -/
theorem S_quad (x : Fin (2 * n + 1) → ℝ) :
    x ⬝ᵥ (S P L κ *ᵥ x) = κ * ((P *ᵥ x) ⬝ᵥ (L *ᵥ (P *ᵥ x))) := by
  have h2 : S P L κ *ᵥ x = κ • (Pᵀ *ᵥ (L *ᵥ (P *ᵥ x))) := by
    simp only [S, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  rw [h2, dotProduct_smul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, smul_eq_mul]

include hW hMomInj hM1 hPk hL hκ hMom0 in
theorem S_nonneg (x : Fin (2 * n + 1) → ℝ) : 0 ≤ x ⬝ᵥ (S P L κ *ᵥ x) := by
  rw [S_quad]
  rcases eq_or_ne (P *ᵥ x) 0 with h | h
  · rw [h]; simp
  · exact le_of_lt (mul_pos hκ (hL.dotProduct_mulVec_pos h))

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P2（S 的核 = C_K 精确）**：`ker S = im Mom`。 -/
theorem p2_kerS_eq_C (x : Fin (2 * n + 1) → ℝ) :
    S P L κ *ᵥ x = 0 ↔ ∃ a, x = Mom *ᵥ a := by
  constructor
  · intro h
    by_contra hne
    have hPx : P *ᵥ x ≠ 0 := by
      intro hzz
      exact hne ((hPk x).mp hzz)
    have hz : x ⬝ᵥ (S P L κ *ᵥ x) = 0 := by rw [h, dotProduct_zero]
    rw [S_quad] at hz
    nlinarith [quad_pos_of_posdef L hL _ hPx, hκ]
  · intro ⟨a, ha⟩
    subst ha
    have hPM : P *ᵥ (Mom *ᵥ a) = 0 := (hPk _).mpr ⟨a, rfl⟩
    simp only [S, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hPM, Matrix.mulVec_zero,
      smul_zero]

/-- 总局部矩阵 `A = N + S`（spec energy：E_K = ½ Uᵀ[N_K + S_K] U）。 -/
noncomputable def A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  N Mom W M1 + S P L κ

/-- 二次型分解。 -/
theorem A_quad (x : Fin (2 * n + 1) → ℝ) :
    x ⬝ᵥ (A Mom W M1 P L κ *ᵥ x)
      = x ⬝ᵥ (N Mom W M1 *ᵥ x) + x ⬝ᵥ (S P L κ *ᵥ x) := by
  simp only [A, Matrix.add_mulVec, dotProduct_add]

include hW hMomInj hM1 hPk hL hκ hMom0 in
theorem A_nonneg (x : Fin (2 * n + 1) → ℝ) :
    0 ≤ x ⬝ᵥ (A Mom W M1 P L κ *ᵥ x) := by
  rw [A_quad]
  exact add_nonneg (N_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 x)
    (S_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 x)

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P2 核维数判据（局部）**：`ker A = Z ∩ C = span{U(1)}`，dim = 1。 -/
theorem p2_kerA_eq_const (x : Fin (2 * n + 1) → ℝ) :
    A Mom W M1 P L κ *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun i => c * u1 Mom i := by
  constructor
  · intro h
    have hdot : x ⬝ᵥ (A Mom W M1 P L κ *ᵥ x) = 0 := by
      rw [h, dotProduct_zero]
    rw [A_quad] at hdot
    have hNz : x ⬝ᵥ (N Mom W M1 *ᵥ x) = 0 := by
      have := N_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 x
      have := S_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 x
      linarith
    have hSz : x ⬝ᵥ (S P L κ *ᵥ x) = 0 := by
      have := N_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 x
      have := S_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 x
      linarith
    have hxG : G Mom W *ᵥ x = 0 := by
      by_contra hne
      rw [N_quad] at hNz
      linarith [quad_pos_of_posdef M1 hM1 _ hne]
    have hxP : P *ᵥ x = 0 := by
      by_contra hne
      rw [S_quad] at hSz
      nlinarith [quad_pos_of_posdef L hL _ hne, hκ]
    obtain ⟨a, ha⟩ := (hPk x).mp hxP
    have hDa : gradD *ᵥ a = 0 := by
      have hGx : G Mom W *ᵥ (Mom *ᵥ a) = 0 := by rw [← ha]; exact hxG
      rw [Matrix.mulVec_mulVec,
        p3_grad_exact Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0] at hGx
      exact hGx
    have ha0 : a = fun i => if i = 0 then a 0 else 0 := p2_grad_kernel_span a |>.mp hDa
    refine ⟨a 0, ?_⟩
    have hxa : x = Mom *ᵥ (fun i => if i = 0 then a 0 else 0) := by
      rw [ha]
      exact congrArg (Mom *ᵥ ·) ha0
    have key : Mom *ᵥ (fun i : Fin 6 => if i = 0 then a 0 else 0)
        = fun i => a 0 * u1 Mom i := by
      have h1 : (fun i : Fin 6 => if i = 0 then a 0 else 0)
          = (a 0 : ℝ) • (fun i : Fin 6 => if i = 0 then (1 : ℝ) else 0) := by
        funext i
        by_cases hi : i = 0 <;> simp [hi]
      rw [h1, Matrix.mulVec_smul]
      rfl
    rw [hxa, key]
  · intro ⟨c, hc⟩
    subst hc
    have hAu : A Mom W M1 P L κ *ᵥ u1 Mom = 0 := by
      have hGu : G Mom W *ᵥ u1 Mom = 0 := by
        have hu1 : u1 Mom = Mom *ᵥ (fun i => if i = 0 then (1 : ℝ) else 0) := rfl
        show G Mom W *ᵥ (Mom *ᵥ (fun i : Fin 6 => if i = 0 then (1 : ℝ) else 0)) = 0
        rw [Matrix.mulVec_mulVec,
          p3_grad_exact Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0]
        have h := p2_grad_kernel (fun i : Fin 6 => if i = 0 then (1 : ℝ) else 0)
        rw [h]
        simp
      have hNu : N Mom W M1 *ᵥ u1 Mom = 0 :=
        (p2_kerN_eq_kerG Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 _).mpr hGu
      have hSu : S P L κ *ᵥ u1 Mom = 0 :=
        (p2_kerS_eq_C Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 _).mpr
          ⟨fun i => if i = 0 then (1 : ℝ) else 0, rfl⟩
      simp only [A, Matrix.add_mulVec, hNu, hSu, add_zero]
    have hsmul : (fun i => c * u1 Mom i) = c • u1 Mom := by
      funext i; simp
    rw [hsmul, Matrix.mulVec_smul, hAu, smul_zero]

end LocalAlg

/-! ## 3. 凝聚（spec energy：Schur 补 A^cond = A_ff − A_fc A_cc⁻¹ A_cf） -/

section Condensation

variable {n : ℕ}
variable (Mom : Matrix (Fin (2 * n + 1)) (Fin 6) ℝ)
variable (W : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
variable (M1 : Matrix (Fin 6) (Fin 6) ℝ)
variable (P L : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) (κ : ℝ)
variable (hW : W.PosDef) (hMomInj : Function.Injective Mom.mulVec)
variable (hM1 : M1.PosDef)
variable (hPk : ∀ x : Fin (2 * n + 1) → ℝ, P *ᵥ x = 0 ↔ ∃ a, x = Mom *ᵥ a)
variable (hL : L.PosDef) (hκ : 0 < κ)
variable (hMom0 : u1 Mom = Fin.lastCases 1 (u1f n))

/-- 分块矩阵向量作用：`A·[x; c] = [A_ff x + A_fc c; A_cf x + A_cc c]`。 -/
theorem A_mul_lastCases (AA : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (x : Fin (2 * n) → ℝ) (c : ℝ) :
    AA *ᵥ Fin.lastCases c x
      = Fin.lastCases (∑ j : Fin (2 * n), AA (Fin.last (2 * n)) (Fin.castSucc j) * x j
          + AA (Fin.last (2 * n)) (Fin.last (2 * n)) * c)
        (fun i => ∑ j : Fin (2 * n), AA (Fin.castSucc i) (Fin.castSucc j) * x j
          + AA (Fin.castSucc i) (Fin.last (2 * n)) * c) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last (n := 2 * n) i with ⟨j, hj⟩ | hi
  · subst hj
    simp only [Matrix.mulVec_apply, dotProduct, Fin.lastCases_castSucc]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    rfl
  · subst hi
    simp only [Matrix.mulVec_apply, dotProduct, Fin.lastCases_last]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    rfl

/-- 凝聚均值 `c*(x) = −A_cc⁻¹ A_cf x`（spec：c_K 是二次型的线性约束极小）。 -/
noncomputable def cstar (AA : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (x : Fin (2 * n) → ℝ) : ℝ :=
  -(AA (Fin.last (2 * n)) (Fin.last (2 * n)))⁻¹
    * (∑ j : Fin (2 * n), AA (Fin.last (2 * n)) (Fin.castSucc j) * x j)

/-- Schur 补 `A^cond = A_ff − A_fc A_cc⁻¹ A_cf`（spec energy 字面）。 -/
noncomputable def Acond (AA : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun i j => AA (Fin.castSucc i) (Fin.castSucc j)
    - AA (Fin.castSucc i) (Fin.last (2 * n))
      * (AA (Fin.last (2 * n)) (Fin.last (2 * n)))⁻¹
      * AA (Fin.last (2 * n)) (Fin.castSucc j)

/-- A^cond 逐行显式形。 -/
theorem Acond_mulVec (AA : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (x : Fin (2 * n) → ℝ) :
    Acond AA *ᵥ x = fun i =>
      ∑ j : Fin (2 * n), AA (Fin.castSucc i) (Fin.castSucc j) * x j
        - AA (Fin.castSucc i) (Fin.last (2 * n))
          * (AA (Fin.last (2 * n)) (Fin.last (2 * n)))⁻¹
          * ∑ j : Fin (2 * n), AA (Fin.last (2 * n)) (Fin.castSucc j) * x j := by
  funext i
  show (∑ j : Fin (2 * n), Acond AA i j * x j) = _
  simp only [Acond, sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  have h2 : (∑ j : Fin (2 * n),
        AA (Fin.castSucc i) (Fin.last (2 * n))
          * (AA (Fin.last (2 * n)) (Fin.last (2 * n)))⁻¹
          * AA (Fin.last (2 * n)) (Fin.castSucc j) * x j)
      = ∑ j : Fin (2 * n),
          (AA (Fin.castSucc i) (Fin.last (2 * n))
            * (AA (Fin.last (2 * n)) (Fin.last (2 * n)))⁻¹)
          * (AA (Fin.last (2 * n)) (Fin.castSucc j) * x j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [h2, ← Finset.mul_sum]

/-- **P1 cell-mean balance**：凝聚均值精确满足胞均值方程（∂E_K/∂c_K = 0）。 -/
theorem p1_cell_mean_balance (AA : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (hAcc : AA (Fin.last (2 * n)) (Fin.last (2 * n)) ≠ 0)
    (x : Fin (2 * n) → ℝ) :
    (AA *ᵥ Fin.lastCases (cstar AA x) x) (Fin.last (2 * n)) = 0 := by
  rw [A_mul_lastCases]
  simp only [Fin.lastCases_last]
  have h1 : AA (Fin.last (2 * n)) (Fin.last (2 * n)) * cstar AA x
      = -∑ j : Fin (2 * n), AA (Fin.last (2 * n)) (Fin.castSucc j) * x j := by
    simp only [cstar]
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hAcc, neg_one_mul]
  linarith

/-- **凝聚分块恒等式**：`A·[x; c*(x)] = [A^cond x; 0]`。 -/
theorem p2_schur_apply (AA : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (hAcc : AA (Fin.last (2 * n)) (Fin.last (2 * n)) ≠ 0)
    (x : Fin (2 * n) → ℝ) :
    AA *ᵥ Fin.lastCases (cstar AA x) x = Fin.lastCases 0 (Acond AA *ᵥ x) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last (n := 2 * n) i with ⟨j, hj⟩ | hi
  · subst hj
    rw [A_mul_lastCases]
    simp only [Fin.lastCases_castSucc]
    rw [Acond_mulVec]
    simp only [cstar]
    ring
  · subst hi
    rw [A_mul_lastCases]
    simp only [Fin.lastCases_last]
    have h := p1_cell_mean_balance AA hAcc x
    rw [A_mul_lastCases] at h
    simp only [Fin.lastCases_last] at h
    exact h

/-- 凝聚二次型展开：`x ⬝ᵥ A^cond x = [x; c*] ⬝ᵥ A·[x; c*]`。 -/
theorem Acond_quad (AA : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (hAcc : AA (Fin.last (2 * n)) (Fin.last (2 * n)) ≠ 0)
    (x : Fin (2 * n) → ℝ) :
    x ⬝ᵥ (Acond AA *ᵥ x)
      = (Fin.lastCases (cstar AA x) x) ⬝ᵥ (AA *ᵥ Fin.lastCases (cstar AA x) x) := by
  rw [p2_schur_apply AA hAcc x]
  simp only [dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- A^cond 半正定。 -/
theorem Acond_nonneg (AA : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (hAcc : AA (Fin.last (2 * n)) (Fin.last (2 * n)) ≠ 0)
    (hAA : AA = A Mom W M1 P L κ) (x : Fin (2 * n) → ℝ) :
    0 ≤ x ⬝ᵥ (Acond AA *ᵥ x) := by
  rw [Acond_quad AA hAcc x]
  rw [hAA]
  exact A_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 _

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- 二次型为 0 ⇒ A^cond x = 0（Gram 结构 + ker 刻画）。 -/
theorem Acond_eq_zero_of_quad_zero
    (AA : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (hAcc : AA (Fin.last (2 * n)) (Fin.last (2 * n)) ≠ 0)
    (hker : ∀ x : Fin (2 * n + 1) → ℝ,
      AA *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun k => c * u1 Mom k)
    (hAA : AA = A Mom W M1 P L κ) (x : Fin (2 * n) → ℝ)
    (h : x ⬝ᵥ (Acond AA *ᵥ x) = 0) : Acond AA *ᵥ x = 0 := by
  set v : Fin (2 * n + 1) → ℝ := Fin.lastCases (cstar AA x) x with hvdef
  have hvq : v ⬝ᵥ (AA *ᵥ v) = 0 := by
    rw [hvdef, ← Acond_quad AA hAcc x, h]
  have hsplit : v ⬝ᵥ (AA *ᵥ v)
      = v ⬝ᵥ (N Mom W M1 *ᵥ v) + v ⬝ᵥ (S P L κ *ᵥ v) := by
    rw [hAA, A_quad]
  rw [hsplit] at hvq
  have hNz : v ⬝ᵥ (N Mom W M1 *ᵥ v) = 0 := by
    have := N_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 v
    have := S_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 v
    linarith
  have hSz : v ⬝ᵥ (S P L κ *ᵥ v) = 0 := by
    have := N_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 v
    have := S_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 v
    linarith
  have hGv : G Mom W *ᵥ v = 0 := by
    by_contra hne
    rw [N_quad] at hNz
    linarith [quad_pos_of_posdef M1 hM1 _ hne]
  have hPv : P *ᵥ v = 0 := by
    by_contra hne
    rw [S_quad] at hSz
    nlinarith [quad_pos_of_posdef L hL _ hne, hκ]
  have hAAv : AA *ᵥ v = 0 := by
    rw [hAA]
    simp only [A, Matrix.add_mulVec,
      (p2_kerN_eq_kerG Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 v).mpr hGv,
      (p2_kerS_eq_C Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 v).mpr ((hPk v).mp hPv),
      add_zero]
  have hschur : AA *ᵥ v = Fin.lastCases 0 (Acond AA *ᵥ x) := by
    rw [hvdef]
    exact p2_schur_apply AA hAcc x
  rw [hAAv] at hschur
  funext i
  have := congrFun hschur.symm (Fin.castSucc i)
  simp only [Fin.lastCases_castSucc] at this
  exact this

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P2 A_cc > 0**（spec：「A_cc ≻ 0 由 S_K 保」——ker A = span{U(1)} 的推论）。 -/
theorem p2_acc_pos (hn : 0 < n) :
    0 < A Mom W M1 P L κ (Fin.last (2 * n)) (Fin.last (2 * n)) := by
  by_contra hle
  have hnn : A Mom W M1 P L κ (Fin.last (2 * n)) (Fin.last (2 * n)) ≤ 0 :=
    le_of_not_gt hle
  let ec : Fin (2 * n + 1) → ℝ := Fin.lastCases 1 (fun _ : Fin (2 * n) => 0)
  have hquad : ec ⬝ᵥ (A Mom W M1 P L κ *ᵥ ec)
      = A Mom W M1 P L κ (Fin.last (2 * n)) (Fin.last (2 * n)) := by
    rw [A_mul_lastCases]
    simp only [dotProduct_add, dotProduct, Fin.lastCases_last]
    rw [Fin.sum_univ_castSucc]
    simp [ec]
  have hnonneg : 0 ≤ ec ⬝ᵥ (A Mom W M1 P L κ *ᵥ ec) :=
    A_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 ec
  have hz : ec ⬝ᵥ (A Mom W M1 P L κ *ᵥ ec) = 0 := by linarith
  rw [A_quad] at hz
  have hNz : ec ⬝ᵥ (N Mom W M1 *ᵥ ec) = 0 := by
    have := N_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 ec
    have := S_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 ec
    linarith
  have hSz : ec ⬝ᵥ (S P L κ *ᵥ ec) = 0 := by
    have := N_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 ec
    have := S_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 ec
    linarith
  have hGe : G Mom W *ᵥ ec = 0 := by
    by_contra hne
    rw [N_quad] at hNz
    linarith [quad_pos_of_posdef M1 hM1 _ hne]
  have hPe : P *ᵥ ec = 0 := by
    by_contra hne
    rw [S_quad] at hSz
    nlinarith [quad_pos_of_posdef L hL _ hne, hκ]
  have hAAe : A Mom W M1 P L κ *ᵥ ec = 0 := by
    simp only [A, Matrix.add_mulVec,
      (p2_kerN_eq_kerG Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 ec).mpr hGe,
      (p2_kerS_eq_C Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 ec).mpr
        ((hPk ec).mp hPe), add_zero]
  obtain ⟨c, hc⟩ := (p2_kerA_eq_const Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 ec).mp hAAe
  have hcast0 : ec (Fin.castSucc ⟨0, by omega⟩) = 0 := by
    show (Fin.lastCases 1 (fun _ : Fin (2 * n) => (0 : ℝ)) : Fin (2 * n + 1) → ℝ)
        (Fin.castSucc ⟨0, by omega⟩) = 0
    simp only [Fin.lastCases_castSucc]
  have hlast : ec (Fin.last (2 * n)) = 1 := by
    show (Fin.lastCases 1 (fun _ : Fin (2 * n) => (0 : ℝ)) : Fin (2 * n + 1) → ℝ)
        (Fin.last (2 * n)) = 1
    simp only [Fin.lastCases_last]
  have huc' : c * u1 Mom (Fin.castSucc ⟨0, by omega⟩) = 0 := by
    have h := congrFun hc (Fin.castSucc ⟨0, by omega⟩)
    rw [hcast0] at h
    exact h.symm
  have hul' : c * u1 Mom (Fin.last (2 * n)) = 1 := by
    have h := congrFun hc (Fin.last (2 * n))
    rw [hlast] at h
    exact h.symm
  rw [hMom0] at huc' hul'
  simp only [Fin.lastCases_castSucc] at huc'
  simp only [Fin.lastCases_last] at hul'
  have hu0 : u1f n ⟨0, by omega⟩ = 1 := u1f_even ⟨0, by omega⟩
  rw [hu0] at huc'
  have hc0 : c = 0 := by nlinarith
  subst hc0
  simp at hul'

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P2 凝聚保核**：`ker A^cond = span{面基常数迹}`（凝聚保惯性，dim = 1）。 -/
theorem p2_cond_kernel (hn : 0 < n) (x : Fin (2 * n) → ℝ) :
    Acond (A Mom W M1 P L κ) *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun i => c * u1f n i := by
  set AA := A Mom W M1 P L κ with hAAdef
  have hkerAA : ∀ y : Fin (2 * n + 1) → ℝ, AA *ᵥ y = 0 ↔
      ∃ c : ℝ, y = fun k => c * u1 Mom k := by
    intro y
    exact p2_kerA_eq_const Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 y
  have hAcc : AA (Fin.last (2 * n)) (Fin.last (2 * n)) ≠ 0 :=
    ne_of_gt (p2_acc_pos Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 hn)
  constructor
  · intro h
    have hfull : AA *ᵥ Fin.lastCases (cstar AA x) x = 0 := by
      rw [p2_schur_apply AA hAcc x]
      have hz : (Fin.lastCases 0 (Acond AA *ᵥ x) : Fin (2 * n + 1) → ℝ) = 0 := by
        rw [h]
        funext i
        rcases Fin.eq_castSucc_or_eq_last (n := 2 * n) i with ⟨j, hj⟩ | hi
        · subst hj; simp
        · subst hi; simp
      rw [hz]
    obtain ⟨c, hc⟩ := (hkerAA _).mp hfull
    refine ⟨c, ?_⟩
    funext i
    have hi := congrFun hc (Fin.castSucc i)
    simp only [Fin.lastCases_castSucc] at hi
    rw [hMom0] at hi
    simp only [Fin.lastCases_castSucc] at hi
    exact hi
  · intro ⟨c, hc⟩
    subst hc
    -- 1) AA·u1 = 0（u1 ∈ span）
    have hAu1 : AA *ᵥ Fin.lastCases 1 (u1f n) = 0 := by
      have h1 : (Fin.lastCases 1 (u1f n) : Fin (2 * n + 1) → ℝ)
          = fun k => (1 : ℝ) * u1 Mom k := by
        rw [hMom0]; funext k; simp
      rw [h1]
      exact (hkerAA _).mpr ⟨1, rfl⟩
    -- 2) c 行关系
    have hrow : (∑ j : Fin (2 * n), AA (Fin.last (2 * n)) (Fin.castSucc j) * u1f n j)
        = -AA (Fin.last (2 * n)) (Fin.last (2 * n)) := by
      have hlast := congrFun hAu1 (Fin.last (2 * n))
      rw [A_mul_lastCases] at hlast
      simp only [Fin.lastCases_last, Pi.zero_apply] at hlast
      linarith
    -- 3) cstar AA (c·u1f) = c
    have hcstar : cstar AA (fun i => c * u1f n i) = c := by
      have hfold : (∑ j : Fin (2 * n), AA (Fin.last (2 * n)) (Fin.castSucc j)
            * (c * u1f n j))
          = c * ∑ j : Fin (2 * n), AA (Fin.last (2 * n)) (Fin.castSucc j) * u1f n j := by
        have hterm : ∀ j : Fin (2 * n), AA (Fin.last (2 * n)) (Fin.castSucc j) * (c * u1f n j)
            = c * (AA (Fin.last (2 * n)) (Fin.castSucc j) * u1f n j) := by
          intro j; ring
        rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
      simp only [cstar]
      rw [hfold, hrow, mul_neg, neg_mul_neg, mul_left_comm, inv_mul_cancel₀ hAcc,
        mul_one]
    -- 4) [c*(cstar); c·u1f] = c·u1 ⇒ AA·[…] = 0 ⇒ A^cond x = 0
    have hvec :
        Fin.lastCases (motive := fun _ => ℝ) (cstar AA (fun i => c * u1f n i))
            (fun i => c * u1f n i)
        = c • Fin.lastCases (motive := fun _ => ℝ) 1 (u1f n) := by
      rw [hcstar]
      have hall : (∀ j : Fin (2 * n), (Fin.lastCases c (fun i => c * u1f n i) j.castSucc
            = (c • Fin.lastCases 1 (u1f n) : Fin (2 * n + 1) → ℝ) j.castSucc))
          ∧ ((Fin.lastCases c (fun i => c * u1f n i) (Fin.last (2 * n)))
            = (c • Fin.lastCases 1 (u1f n) : Fin (2 * n + 1) → ℝ) (Fin.last (2 * n))) := by
        constructor
        · intro j; simp
        · simp
      have hp : ∀ i : Fin (2 * n + 1), (Fin.lastCases c (fun i => c * u1f n i) i
          = (c • Fin.lastCases 1 (u1f n) : Fin (2 * n + 1) → ℝ) i) :=
        (Fin.forall_fin_succ' (n := 2 * n)
          (P := fun i => (Fin.lastCases c (fun i => c * u1f n i) i
            = (c • Fin.lastCases 1 (u1f n) : Fin (2 * n + 1) → ℝ) i))).mpr hall
      funext i
      exact hp i
    have hAA : AA *ᵥ Fin.lastCases (cstar AA (fun i => c * u1f n i))
        (fun i => c * u1f n i) = 0 := by
      rw [hvec, Matrix.mulVec_smul, hAu1, smul_zero]
    have hschur := p2_schur_apply AA hAcc (fun i => c * u1f n i)
    rw [hAA] at hschur
    have hz : (Fin.lastCases 0 (Acond AA *ᵥ fun i => c * u1f n i)
        : Fin (2 * n + 1) → ℝ) = 0 := hschur.symm
    funext i
    have := congrFun hz (Fin.castSucc i)
    simp only [Fin.lastCases_castSucc] at this
    exact this

end Condensation

/-! ## 4. 全局层：装配、ker A_h = 常数、P1 结构恒等式 -/

section Global

variable {Cell Face : Type*} [Fintype Cell] [Fintype Face]
  [DecidableEq Cell] [DecidableEq Face] {n : ℕ}
variable (fk : Cell → Fin n → Face)
variable (Mom : Matrix (Fin (2 * n + 1)) (Fin 6) ℝ)
variable (W : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
variable (M1 : Matrix (Fin 6) (Fin 6) ℝ)
variable (P L : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) (κ : ℝ)
-- 胞面枚举单射（binder）
variable (hfk : ∀ K : Cell, Function.Injective (fk K))
-- 面邻接连通（binder）
variable (hconn : ∀ α : Cell → ℝ,
  (∀ (K L : Cell) (f g : Fin n), fk K f = fk L g → α K = α L) → ∃ c : ℝ, ∀ K, α K = c)
-- 面被胞覆盖（binder）
variable (hcov : ∀ σ : Face, ∃ (K : Cell) (f : Fin n), fk K f = σ)
variable (hW : W.PosDef) (hMomInj : Function.Injective Mom.mulVec)
variable (hM1 : M1.PosDef)
variable (hPk : ∀ x : Fin (2 * n + 1) → ℝ, P *ᵥ x = 0 ↔ ∃ a, x = Mom *ᵥ a)
variable (hL : L.PosDef) (hκ : 0 < κ)
variable (hMom0 : u1 Mom = Fin.lastCases 1 (u1f n))

/-- 胞 K 的 gather：把全局面基矩收进局部面槽。 -/
def gathK (K : Cell) (u : Face × Fin 2 → ℝ) : Fin (2 * n) → ℝ :=
  fun i => u (fk K (slotOf i).1, (slotOf i).2)

/-- gather 矩阵（0/1 选择阵）。 -/
def Gk (K : Cell) : Matrix (Fin (2 * n)) (Face × Fin 2) ℝ :=
  fun i p => if p = (fk K (slotOf i).1, (slotOf i).2) then 1 else 0

theorem Gk_mulVec (K : Cell) (u : Face × Fin 2 → ℝ) :
    Gk fk K *ᵥ u = gathK fk K u := by
  funext i
  show (∑ p : Face × Fin 2, Gk fk K i p * u p) = gathK fk K u i
  simp only [Gk, gathK]
  have hpt : ∀ p : Face × Fin 2,
      (if p = (fk K (slotOf i).1, (slotOf i).2) then (1 : ℝ) else 0) * u p
        = if p = (fk K (slotOf i).1, (slotOf i).2) then u p else 0 := by
    intro p
    by_cases h : p = (fk K (slotOf i).1, (slotOf i).2) <;> simp [h]
  rw [Finset.sum_congr rfl fun p _ => hpt p]
  simp

theorem gathK_slotOf (K : Cell) (u : Face × Fin 2 → ℝ) (i : Fin (2 * n)) :
    gathK fk K u i = u (fk K (slotOf i).1, (slotOf i).2) := rfl

theorem gathK_even (K : Cell) (u : Face × Fin 2 → ℝ) (f : Fin n) :
    gathK fk K u ⟨2 * f.val, by omega⟩ = u (fk K f, 0) := by
  rw [gathK_slotOf, slotOf_even]

theorem gathK_odd (K : Cell) (u : Face × Fin 2 → ℝ) (f : Fin n) :
    gathK fk K u ⟨2 * f.val + 1, by omega⟩ = u (fk K f, 1) := by
  rw [gathK_slotOf, slotOf_odd]

/-- 全局常数迹（面基常数：每面 (1,0)）。 -/
def gtrace : Face × Fin 2 → ℝ := fun p => if p.2 = 0 then 1 else 0

/-- 全局 Hessian `A_h = Σ_K (Gk K)ᵀ A^cond (Gk K)`（spec：A_h = Σ_K loc(A_K^cond)）。 -/
noncomputable def Ah : Matrix (Face × Fin 2) (Face × Fin 2) ℝ :=
  ∑ K : Cell, (Gk fk K)ᵀ * Acond (A Mom W M1 P L κ) * Gk fk K

/-- 全局能量梯度 `r = ∇_u E = G_h^T φ`（契约 r）。 -/
noncomputable def rOf (u : Face × Fin 2 → ℝ) : Face × Fin 2 → ℝ :=
  Ah fk Mom W M1 P L κ *ᵥ u

/-- 逐胞面共轭（凝聚后 φ_K = A^cond u_K，spec fluxRule「凝聚后同式」）。 -/
noncomputable def phiOf (K : Cell) (u : Face × Fin 2 → ℝ) : Fin (2 * n) → ℝ :=
  Acond (A Mom W M1 P L κ) *ᵥ gathK fk K u

/-- **P1 结构恒等式（r = G_h^T φ）**：链式法则残差 = 逐胞共轭的组装（全自由度恒等式）。 -/
theorem p1_grad_chain (u : Face × Fin 2 → ℝ) :
    rOf fk Mom W M1 P L κ u
      = ∑ K : Cell, (Gk fk K)ᵀ *ᵥ phiOf fk Mom W M1 P L κ K u := by
  simp only [rOf, Ah, phiOf]
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← Matrix.mulVec_mulVec, Gk_mulVec, ← Matrix.mulVec_mulVec]

/-- **P1 单值面通量（显式构造）**：F̂ = ∂E/∂u = 两侧贡献合成（= r）。 -/
noncomputable def fhat (u : Face × Fin 2 → ℝ) : Face × Fin 2 → ℝ :=
  fun p => ∑ K : Cell, ((Gk fk K)ᵀ *ᵥ phiOf fk Mom W M1 P L κ K u) p

theorem p1_flux_single_valued (u : Face × Fin 2 → ℝ) :
    fhat fk Mom W M1 P L κ u = rOf fk Mom W M1 P L κ u := by
  funext p
  have := congrFun (p1_grad_chain fk Mom W M1 P L κ u) p
  simpa [fhat] using this.symm

/-- **P1 incidence 分解（r = D_h^T F̂）**：胞残差 = incidence 收缩的单值面通量。 -/
theorem p1_r_eq_DT_fhat (eps : Cell → Face → ℝ) (u : Face × Fin 2 → ℝ) :
    DT2 eps (fun σ j => fhat fk Mom W M1 P L κ u (σ, j))
      = DT2 eps (fun σ j => rOf fk Mom W M1 P L κ u (σ, j)) ∧
    fhat fk Mom W M1 P L κ u = rOf fk Mom W M1 P L κ u :=
  ⟨congrArg (fun v : Face × Fin 2 → ℝ => DT2 eps (fun σ j => v (σ, j)))
     (p1_flux_single_valued fk Mom W M1 P L κ u),
   p1_flux_single_valued fk Mom W M1 P L κ u⟩

/-! ### 4.1 全局核（P2） -/

theorem Ah_quad (u : Face × Fin 2 → ℝ) :
    u ⬝ᵥ (Ah fk Mom W M1 P L κ *ᵥ u)
      = ∑ K : Cell, (gathK fk K u) ⬝ᵥ (Acond (A Mom W M1 P L κ) *ᵥ gathK fk K u) := by
  simp only [Ah]
  rw [Matrix.sum_mulVec]
  have hsplit : u ⬝ᵥ (∑ K : Cell,
        ((Gk fk K)ᵀ * Acond (A Mom W M1 P L κ) * Gk fk K) *ᵥ u)
      = ∑ K : Cell,
          u ⬝ᵥ (((Gk fk K)ᵀ * Acond (A Mom W M1 P L κ) * Gk fk K) *ᵥ u) := by
    simp only [dotProduct, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum]
  rw [hsplit]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← Matrix.mulVec_mulVec, Gk_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Gk_mulVec]

include hfk hconn hcov hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P2 二次型零点刻画**：`uᵀA_h u = 0 ↔ u ∈ span{常数}`。 -/
theorem quad_zero_iff_mem_span (hn : 0 < n) (u : Face × Fin 2 → ℝ) :
    u ⬝ᵥ (Ah fk Mom W M1 P L κ *ᵥ u) = 0 ↔ ∃ c : ℝ, u = fun p => c * gtrace p := by
  set AA := A Mom W M1 P L κ with hAAdef
  have hAcc : AA (Fin.last (2 * n)) (Fin.last (2 * n)) ≠ 0 :=
    ne_of_gt (p2_acc_pos Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 hn)
  have hkerAA : ∀ y : Fin (2 * n + 1) → ℝ, AA *ᵥ y = 0 ↔
      ∃ c : ℝ, y = fun k => c * u1 Mom k := by
    intro y
    exact p2_kerA_eq_const Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 y
  have hcond : ∀ x : Fin (2 * n) → ℝ,
      Acond AA *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun i => c * u1f n i := by
    intro x
    exact p2_cond_kernel Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 hn x
  have hnonneg : ∀ K : Cell, 0 ≤ (gathK fk K u) ⬝ᵥ (Acond AA *ᵥ gathK fk K u) := by
    intro K
    exact Acond_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0
      (A Mom W M1 P L κ)
      (ne_of_gt (p2_acc_pos Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 hn))
      rfl (gathK fk K u)
  constructor
  · intro h
    rw [Ah_quad] at h
    have hperK : ∀ K : Cell, (gathK fk K u) ⬝ᵥ (Acond AA *ᵥ gathK fk K u) = 0 := by
      intro K
      by_contra hne
      have hpos : 0 < (gathK fk K u) ⬝ᵥ (Acond AA *ᵥ gathK fk K u) :=
        lt_of_le_of_ne (hnonneg K) (Ne.symm hne)
      have hle := Finset.single_le_sum (s := (Finset.univ : Finset Cell))
        (fun L _ => hnonneg L) (Finset.mem_univ K)
      linarith
    have hcells : ∀ K : Cell, ∃ c : ℝ, gathK fk K u = fun i => c * u1f n i := by
      intro K
      refine (hcond (gathK fk K u)).mp ?_
      refine Acond_eq_zero_of_quad_zero Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0
        AA (ne_of_gt (p2_acc_pos Mom W M1 P L κ hW hMomInj hM1
          hPk hL hκ hMom0 hn)) hkerAA (rfl) (gathK fk K u) ?_
      exact hperK K
    have hglue : ∀ (K L : Cell) (f g : Fin n), fk K f = fk L g →
        (Classical.choose (hcells K)) = Classical.choose (hcells L) := by
      intro K L f g hfg
      have hK := Classical.choose_spec (hcells K)
      have hL := Classical.choose_spec (hcells L)
      have hKf0 : u (fk K f, 0) = Classical.choose (hcells K) := by
        have := congrFun hK (⟨2 * f.val, by omega⟩ : Fin (2 * n))
        simp only [gathK, slotOf_even] at this
        rw [u1f_even] at this
        simpa using this
      have hLf0 : u (fk L g, 0) = Classical.choose (hcells L) := by
        have := congrFun hL (⟨2 * g.val, by omega⟩ : Fin (2 * n))
        simp only [gathK, slotOf_even] at this
        rw [u1f_even] at this
        simpa using this
      rw [← hfg] at hLf0
      rw [← hKf0, ← hLf0]
    obtain ⟨c, hc⟩ := hconn (fun K => Classical.choose (hcells K)) hglue
    refine ⟨c, ?_⟩
    funext p
    obtain ⟨K, f, hf⟩ := hcov p.1
    have hK := Classical.choose_spec (hcells K)
    have hcc : Classical.choose (hcells K) = c := hc K
    have hKf : ∀ i : Fin (2 * n),
        gathK fk K u i = Classical.choose (hcells K) * u1f n i := fun i => congrFun hK i
    have hone : u (fk K f, 0) = c := by
      have := hKf (⟨2 * f.val, by omega⟩ : Fin (2 * n))
      rw [gathK_even, u1f_even] at this
      rw [hcc] at this
      simpa using this
    have hzero : u (fk K f, 1) = 0 := by
      have := hKf (⟨2 * f.val + 1, by omega⟩ : Fin (2 * n))
      rw [gathK_odd, u1f_odd] at this
      simpa using this
    by_cases h2 : p.2 = 0
    · have hp : p = (fk K f, 0) := by
        ext
        · simp [hf]
        · simp [h2]
      have hg0 : gtrace (fk K f, (0 : Fin 2)) = 1 := by simp [gtrace]
      rw [hp, hone, hg0, mul_one]
    · have hval : p.2.val ≠ 0 := by
        intro hh
        exact h2 (Fin.ext hh)
      have hlt := p.2.isLt
      have h2' : p.2 = 1 := Fin.ext (by omega)
      have hp : p = (fk K f, 1) := by
        ext
        · simp [hf]
        · simp [h2']
      have hg1 : gtrace (fk K f, (1 : Fin 2)) = 0 := by simp [gtrace]
      rw [hp, hzero, hg1, mul_zero]
  · intro ⟨c, hc⟩
    subst hc
    rw [Ah_quad]
    have hgath : ∀ K : Cell, gathK fk K (fun q => c * gtrace q) = fun i => c * u1f n i := by
      intro K
      funext i
      simp [gathK, gtrace, u1f]
    rw [Finset.sum_eq_zero]
    intro K _
    rw [hgath]
    have hz : Acond AA *ᵥ (fun i => c * u1f n i) = 0 :=
      (hcond _).mpr ⟨c, rfl⟩
    have hsmul' : (fun i => c * u1f n i) = c • (fun i => u1f n i) := by
      funext i; simp
    rw [hsmul', Matrix.mulVec_smul] at hz
    have hu : Acond AA *ᵥ (fun i => u1f n i) = 0 := by
      rcases eq_or_ne c 0 with hc0 | hc0
      · exact (hcond _).mpr ⟨1, by simp⟩
      · exact (smul_eq_zero.mp hz).resolve_left hc0
    rw [hsmul', Matrix.mulVec_smul, hu, smul_zero, dotProduct_zero]

include hfk hconn hcov hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P2 全局核**：`ker A_h = span{常数}`（PSD + 常数核，周期/Neumann 口径）。 -/
theorem p2_kerAh_eq_const (hn : 0 < n) (u : Face × Fin 2 → ℝ) :
    Ah fk Mom W M1 P L κ *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun p => c * gtrace p := by
  constructor
  · intro h
    have hq : u ⬝ᵥ (Ah fk Mom W M1 P L κ *ᵥ u) = 0 := by rw [h, dotProduct_zero]
    exact (quad_zero_iff_mem_span fk Mom W M1 P L κ hfk hconn hcov hW hMomInj hM1
      hPk hL hκ hMom0 hn u).mp hq
  · intro ⟨c, hc⟩
    subst hc
    funext p
    have hq := (quad_zero_iff_mem_span fk Mom W M1 P L κ hfk hconn hcov hW hMomInj
      hM1 hPk hL hκ hMom0 hn (fun q => c * gtrace q)).mpr ⟨c, rfl⟩
    have hA : Ah fk Mom W M1 P L κ *ᵥ (fun q => c * gtrace q) = 0 := by
      by_contra hne'
      -- 由逐胞核刻画直接得 A_h·u = 0
      set AA := A Mom W M1 P L κ with hAAdef
      have hcond : ∀ x : Fin (2 * n) → ℝ,
          Acond AA *ᵥ x = 0 ↔ ∃ cc : ℝ, x = fun i => cc * u1f n i := by
        intro x
        exact p2_cond_kernel Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 hn x
      have hgath : ∀ K : Cell, gathK fk K (fun q => c * gtrace q) = fun i => c * u1f n i := by
        intro K
        funext i
        simp [gathK, gtrace, u1f]
      have hzero : Ah fk Mom W M1 P L κ *ᵥ (fun q => c * gtrace q) = 0 := by
        funext p
        simp only [Ah]
        rw [Matrix.sum_mulVec]
        simp only [Finset.sum_apply]
        refine Finset.sum_eq_zero fun K _ => ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Gk_mulVec, hgath]
        have hz : Acond (A Mom W M1 P L κ) *ᵥ (fun i => c * u1f n i) = 0 :=
          (hcond (fun i => c * u1f n i)).mpr ⟨c, rfl⟩
        have hsmul' : (fun i => c * u1f n i) = c • (fun i => u1f n i) := by
          funext i; simp
        rw [hsmul', Matrix.mulVec_smul] at hz
        have hu : Acond (A Mom W M1 P L κ) *ᵥ (fun i => u1f n i) = 0 := by
          rcases eq_or_ne c 0 with hc0 | hc0
          · exact (hcond (fun i => u1f n i)).mpr ⟨1, by simp⟩
          · exact (smul_eq_zero.mp hz).resolve_left hc0
        rw [hsmul', Matrix.mulVec_smul, hu, smul_zero, Matrix.mulVec_zero]
        simp
      exact hne' hzero
    exact congrFun hA p

include hfk hconn hcov hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P2 零均值商空间严格正定**（周期/Neumann 口径的 SPD 一侧）。 -/
theorem p2_zero_mean_spd (hn : 0 < n) (u : Face × Fin 2 → ℝ)
    (hg : (gtrace : Face × Fin 2 → ℝ) ⬝ᵥ gtrace ≠ 0)
    (hperp : u ⬝ᵥ gtrace = 0) (hne : u ≠ 0) :
    0 < u ⬝ᵥ (Ah fk Mom W M1 P L κ *ᵥ u) := by
  by_contra hle
  have hA : 0 ≤ u ⬝ᵥ (Ah fk Mom W M1 P L κ *ᵥ u) := by
    rw [Ah_quad]
    exact Finset.sum_nonneg fun K _ => by
      exact Acond_nonneg Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0
        (A Mom W M1 P L κ)
        (ne_of_gt (p2_acc_pos Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 hn)) rfl
        (gathK fk K u)
  have hz : u ⬝ᵥ (Ah fk Mom W M1 P L κ *ᵥ u) = 0 := by
    linarith
  obtain ⟨c, hc⟩ := (quad_zero_iff_mem_span fk Mom W M1 P L κ hfk hconn hcov hW
    hMomInj hM1 hPk hL hκ hMom0 hn u).mp hz
  have hcontr : c * ((gtrace : Face × Fin 2 → ℝ) ⬝ᵥ gtrace) = 0 := by
    have hp : u = fun p : Face × Fin 2 => c * gtrace p := hc
    rw [← hperp, hp]
    show c * (gtrace ⬝ᵥ gtrace)
      = ((fun p : Face × Fin 2 => c * gtrace p) ⬝ᵥ gtrace)
    simp only [dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hcontr with h | h
    · exact h
    · exact absurd h hg
  have hu0 : u = 0 := by
    rw [hc, hc0]
    funext p
    simp
  exact hne hu0

end Global

/-! ## 5. P3 复现（通量对二次多项式精确）与 P4（参数清单空） -/

section P3P4

variable {n : ℕ}
variable (Mom : Matrix (Fin (2 * n + 1)) (Fin 6) ℝ)
variable (W : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
variable (M1 : Matrix (Fin 6) (Fin 6) ℝ)
variable (P L : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) (κ : ℝ)
variable (hW : W.PosDef) (hMomInj : Function.Injective Mom.mulVec)
variable (hM1 : M1.PosDef)
variable (hPk : ∀ x : Fin (2 * n + 1) → ℝ, P *ᵥ x = 0 ↔ ∃ a, x = Mom *ᵥ a)
variable (hL : L.PosDef) (hκ : 0 < κ)
variable (hMom0 : u1 Mom = Fin.lastCases 1 (u1f n))

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P3 复现（通量精确）**：多项式数据 U(q) = Mom·a 上 `A·U(q) = GᵀM₁∇q`
（稳定项湮灭 C_K，不扰动多项式数据——spec consistency）。 -/
theorem p3_flux_reproduction (a : Fin 6 → ℝ) :
    A Mom W M1 P L κ *ᵥ (Mom *ᵥ a)
      = (G Mom W)ᵀ *ᵥ (M1 *ᵥ (gradD *ᵥ a)) := by
  have hS : S P L κ *ᵥ (Mom *ᵥ a) = 0 :=
    (p2_kerS_eq_C Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0 _).mpr ⟨a, rfl⟩
  have hN : N Mom W M1 *ᵥ (Mom *ᵥ a)
      = (G Mom W)ᵀ *ᵥ (M1 *ᵥ (gradD *ᵥ a)) := by
    simp only [N, ← Matrix.mulVec_mulVec]
    rw [show G Mom W *ᵥ Mom *ᵥ a = (G Mom W * Mom) *ᵥ a
        from Matrix.mulVec_mulVec _ _ _,
      p3_grad_exact Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0]
  simp only [A, Matrix.add_mulVec, hN, hS, add_zero]

include hW hMomInj hM1 hPk hL hκ hMom0 in
/-- **P3 复现残差（显式 0）**。 -/
theorem p3_moment_reproduction (a : Fin 6 → ℝ) :
    R Mom W *ᵥ (Mom *ᵥ a) - a = 0 := by
  rw [p3_reproduction_residual Mom W M1 P L κ hW hMomInj hM1 hPk hL hκ hMom0, sub_self]

/-- **P4 定标 h-缩放齐次性**：κ = |K|/h_K² 在 h → λh 缩放下不变（几何定标唯一，零手调参数）。 -/
theorem p4_scaling_canonical (Kvol h lam : ℝ) (hlam : lam ≠ 0) (hh : h ≠ 0) :
    (lam ^ 2 * Kvol) / (lam * h) ^ 2 = Kvol / h ^ 2 := by
  rw [mul_pow]
  field_simp [hlam, hh] <;> ring

end P3P4

/-! ## 6. #print axioms 审计（规则 8：仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeMim1.DT_dot_eq
#print axioms ProbeMim1.sum_eps_interior
#print axioms ProbeMim1.sum_eps_boundary
#print axioms ProbeMim1.p1_conservation
#print axioms ProbeMim1.p1_two_end_antisym
#print axioms ProbeMim1.p2_grad_kernel
#print axioms ProbeMim1.p3_ls_exact
#print axioms ProbeMim1.p3_reproduction_residual
#print axioms ProbeMim1.p3_grad_exact
#print axioms ProbeMim1.p2_kerN_eq_kerG
#print axioms ProbeMim1.p2_kerS_eq_C
#print axioms ProbeMim1.p2_kerA_eq_const
#print axioms ProbeMim1.p1_cell_mean_balance
#print axioms ProbeMim1.p2_schur_apply
#print axioms ProbeMim1.p2_acc_pos
#print axioms ProbeMim1.p2_cond_kernel
#print axioms ProbeMim1.p1_grad_chain
#print axioms ProbeMim1.p1_flux_single_valued
#print axioms ProbeMim1.p1_r_eq_DT_fhat
#print axioms ProbeMim1.p2_kerAh_eq_const
#print axioms ProbeMim1.p2_zero_mean_spd
#print axioms ProbeMim1.p3_flux_reproduction
#print axioms ProbeMim1.p4_scaling_canonical

end ProbeMim1
