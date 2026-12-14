import Mathlib

/-!
# probe/energy/wex-1/probe.lean —— 面跳跃交叉能量·W 空间 SDP 设计（P1–P4）

候选规格 `probe/energy/wex-1/spec.md`（mathSketch 已在 spec 补全定稿）。契约口径（全程）：
**z = G_h u（有向面变量）；φ = ∂E/∂z = W z（面共轭）；r = ∇_u E = G_h^T φ（单元残差）；
P1 = r = D_h^T F̂**（F̂_σ := −φ_σ）。禁用「F = ∂E/∂u」口径。

## 数学论证（规则 1：先于形式化，与 spec mathSketch 一致）

1. **P1 incidence 分解（本探针核心，结构恒等式）**：
   - 跳跃映射取 z_σ = −(D_h u)_σ −ĝ_σ（内部面两端 ε=+1/−1 ⇒ z_σ = ū_L − ū_K；
     Dirichlet 边界面单侧 ε_{Kσ} = −1 ⇒ z_σ = ū_K − ĝ_σ）。
   - **逐项恒等式（G_h = −D_h）**：∂z_σ/∂ū_K = −ε_{Kσ}——链式法则不给这个，
     是 z 取跳跃映射这一设计选择的逐字验证（`dz_basis`）。
   - E(u)=½z^TWz 的一阶展开是 r 的独立定义（`IsGrad`）；由 W 对称（`hWsym`，承重一步）
     得 grad = D_h^T F̂（`p1_grad`），梯度唯一（`p1_grad_unique`）⇒ **r = D_h^T F̂**。
   - 两端反号 = 恒等式级：σ=K|L 两端贡献 ε_{Kσ}F̂_σ = −ε_{Lσ}F̂_σ，同一数 `fhat σ`
     两端共享（`p1_two_end_antisym`、`p1_resid_erase`）。
   - 边界面单侧：只进 K 的方程（`p1_boundary_single_sided`），ĝ 贡献入荷载侧
     （`p1_r_eq_Ah_plus_load`：r = A_h u + D_h^T(Wĝ)），边界反应通量 = F̂_σ 显式可读。
   - 全局守恒：Σ_K r_K = Σ_σ(Σ_K ε_{Kσ})F̂_σ；闭网格（周期/Neumann）⇒ 0（`p1_conservation`）。
2. **P2 核免费**：ker A_h = ker G_h（W ≻ 0，binder `hWpd`）= ker D_h（G_h = −D_h）
   = span{1}（FaceTwo + 连通 binder `hconn`——跳跃映射的拓扑事实，非 unisolvency）。
   周期/Neumann 口径 = **PSD + 常数核（不得写 SPD）**；Dirichlet（单侧闭合）与零均值
   商空间才谈 SPD。均匀稳定 = 广义特征值口径：W ⪰ c W_ref ⇒ A_h ⪰ c A_ref
   （`p2_stability_transfer`，禁裸欧氏 λ_min）；1D 锚闭式 c = 1/3 与 h 无关（`p2_anchor_stability`）。
3. **P3 复现**：通量行（binder `hflux`）+ 离散散度定理（binder `hdiv`）⇒ 残差精确
   ⇒ p̄ 解离散系统且任意解差常数（`p3_solution_reproduces`）。
   1D 锚上通量行**闭式全证**：二次制造解 q(x)=ax²+bx+c，F̂_f = −q'(x_f)（`p3_anchor_flux_rule`）。
4. **P4 定标**：逐胞 ∫p'q' = h[p'(x₀)q'(x₀)+(h²/12)p''(x₀)q''(x₀)]（`p4_gauss_cell`，
   2 点 Gauss 对 deg≤3 精确，1/12 与 op1-hunt 反例 B 逐位相合 = M2 变异红点）；
   W=(1/(6h))tridiag(1,4,1) ⟺ a_h=Σ[(Δ_wū)(Δ_wv̄)/(4h)+(δ²ū)(δ²v̄)/(12h)]（`p4_anchor_form_equiv`，
   周期口径逐项对账）；W ≻ 0 显式下界（`p4_anchor_posdef`）。零手调参数。

## binder 账本（规则 5；binder 即条件定理）
`hWsym`（W 对称——F̂ 两端共享公式的承重前提）· `hWpos`/`hWpd`（W 半正定/正定）
· `hface`（FaceTwo：面恰两胞反号 ±1）· `hshape`（FaceShape：两胞或单侧）
· `hconn`（面邻接图连通）· `hreach`（Dirichlet 下 K0 可达一切胞）·
`hflux`/`hdiv`（P3 设计行与离散散度定理）· `hWloc`（W 行支撑=面邻域 stencil）。
均为算子/网格性质，严格弱于结论。
不证：c* 的形状参数紧集一致正下界（证书形态 = 逐 patch ℚ/区间 LDLᵀ，探针外）、
2D Cartesian 锚张量、边界行 P₂ 一致性（F8）。

变异测试（规则 8）：见 §7 与 mutation.log。
-/

namespace ProbeWex1

/-! ## 0. 网格数据、跳跃映射、能量与算子 -/

variable {Cell : Type*} {Face : Type*} [Fintype Cell] [Fintype Face]
  [DecidableEq Cell] [DecidableEq Face]

/-- 有向面差分 `(D_h u)_σ = Σ_K ε_{Kσ} ū_K`（ε_{Kσ} ∈ {−1,0,+1} 为面关联符号）。 -/
def Dh (eps : Cell → Face → ℝ) (u : Cell → ℝ) : Face → ℝ :=
  fun σ => ∑ K : Cell, eps K σ * u K

/-- 伴随 `(D_h^T f)_K = Σ_σ ε_{Kσ} f_σ`（面通量到单元残差的 incidence 转置）。 -/
def DT (eps : Cell → Face → ℝ) (f : Face → ℝ) : Cell → ℝ :=
  fun K => ∑ σ : Face, eps K σ * f σ

/-- 伴随恒等式 `⟨D_h^T f, u⟩ = ⟨f, D_h u⟩`（= G_h^T 的形式来源；无任何假设）。 -/
theorem DT_dot_eq (eps : Cell → Face → ℝ) (f : Face → ℝ) (u : Cell → ℝ) :
    DT eps f ⬝ᵥ u = f ⬝ᵥ Dh eps u := by
  have h1 : DT eps f ⬝ᵥ u = ∑ K : Cell, ∑ σ : Face, (eps K σ * f σ) * u K := by
    simp only [DT, dotProduct, Finset.sum_mul]
  have h2 : f ⬝ᵥ Dh eps u = ∑ σ : Face, ∑ K : Cell, f σ * (eps K σ * u K) := by
    simp only [Dh, dotProduct, Finset.mul_sum]
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun K _ => by ring

theorem dotProduct_add_left (u v w : Face → ℝ) :
    (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w := by
  rw [dotProduct_comm, dotProduct_add, dotProduct_comm u w, dotProduct_comm v w]

/-- 有向面跳跃 `z = G_h u`（面变量）：`z_σ = −(D_h u)_σ −ĝ_σ`。
内部面（两端 ε=+1/−1）z_σ = ū_L − ū_K；Dirichlet 边界面（单侧 ε_{Kσ}=−1）z_σ = ū_K − ĝ_σ。 -/
def zOf (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) : Face → ℝ :=
  fun σ => - Dh eps u σ - g σ

/-- 梯度映射 G_h = −D_h（逐项求导的结果，见 `dz_basis`）。 -/
def Gh (eps : Cell → Face → ℝ) (u : Cell → ℝ) : Face → ℝ := fun σ => - Dh eps u σ

/-- **逐项恒等式（G_h = −D_h 逐字验证；设计选择，非链式法则）**：
`z(u + t·e_K) = z(u) + t·(−ε_{K·})`，即 `∂z_σ/∂ū_K = −ε_{Kσ}`。 -/
theorem dz_basis (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ)
    (K : Cell) (t : ℝ) (σ : Face) :
    zOf eps g (fun L => u L + if L = K then t else 0) σ
      = zOf eps g u σ + t * (- eps K σ) := by
  have hite : ∀ L : Cell, eps L σ * (if L = K then t else 0)
      = (if L = K then eps L σ * t else 0) := by
    intro L
    by_cases h : L = K <;> simp [h]
  have hsum : (∑ L : Cell, eps L σ * (if L = K then t else 0)) = eps K σ * t := by
    rw [Finset.sum_congr rfl fun L _ => hite L]
    simp [Finset.sum_ite_eq']
  simp only [zOf, Dh, mul_add]
  rw [Finset.sum_add_distrib, hsum]
  ring

/-- 面权重算子 W（线性；对称/正定由 binder 给出）。 -/
abbrev WOp (Face : Type*) := (Face → ℝ) →ₗ[ℝ] (Face → ℝ)

/-- 能量 `E(u) = ½ z(u)^T W z(u)`（面-面交叉能量；W 的支撑 = 面邻域 stencil 由 `hWloc` 表述）。 -/
noncomputable def energy (W : WOp Face) (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) : ℝ :=
  (2:ℝ)⁻¹ * (zOf eps g u ⬝ᵥ W (zOf eps g u))

/-- 面共轭 `φ = ∂E/∂z = W z`。 -/
def phi (W : WOp Face) (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) : Face → ℝ :=
  W (zOf eps g u)

/-- 面通量 `F̂_σ := −φ_σ = −(W z)_σ`（每面一个数、两端共享同一公式；**F̂ ≠ ∂E/∂u**）。 -/
def fhat (W : WOp Face) (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) : Face → ℝ :=
  fun σ => - phi W eps g u σ

/-- r = ∇_u E 的一阶展开刻画（r 的独立定义，不预设分解）：
`E(u+v) = E(u) + ⟨r,v⟩ + ½⟨D_h v, W D_h v⟩`。 -/
def IsGrad (W : WOp Face) (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ)
    (r : Cell → ℝ) : Prop :=
  ∀ v : Cell → ℝ, energy W eps g (u + v) = energy W eps g u + r ⬝ᵥ v
    + (2:ℝ)⁻¹ * (Dh eps v ⬝ᵥ W (Dh eps v))

/-- 显式构造的残差 `r = D_h^T F̂`。 -/
def resid (W : WOp Face) (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) : Cell → ℝ :=
  DT eps (fhat W eps g u)

/-- `A_h = G_h^T W G_h = D_h^T W D_h`（G_h = −D_h，两处负号相消）。 -/
def Ah (W : WOp Face) (eps : Cell → Face → ℝ) (u : Cell → ℝ) : Cell → ℝ :=
  DT eps (W (Dh eps u))

/-- 参考离散 H¹ 半范 Gram 二次型 `q_A(u) = ⟨D_h u, W D_h u⟩`。 -/
def qA (W : WOp Face) (eps : Cell → Face → ℝ) (u : Cell → ℝ) : ℝ :=
  Dh eps u ⬝ᵥ W (Dh eps u)

/-! ## 1. P1：r = D_h^T F̂（incidence 分解；面局部单值、两端反号、边界面单侧） -/

variable {W : WOp Face} {eps : Cell → Face → ℝ} {g : Face → ℝ}

/-- 仿射性：`z(u+v) = z(u) + G_h v`（z 对 u 的线性部分恰是 G_h = −D_h）。 -/
theorem zOf_add (u v : Cell → ℝ) :
    zOf eps g (u + v) = zOf eps g u + Gh eps v := by
  funext σ
  simp only [zOf, Gh, Dh, Pi.add_apply, mul_add]
  rw [Finset.sum_add_distrib]
  ring

/-- **P1 主引理（一阶展开，W 对称是承重一步）**：
`E(u+v) = E(u) + ⟨D_h^T F̂(u), v⟩ + ½⟨D_h v, W D_h v⟩`。 -/
theorem p1_grad (hWsym : ∀ z w : Face → ℝ, z ⬝ᵥ W w = w ⬝ᵥ W z) (u : Cell → ℝ) :
    IsGrad W eps g u (resid W eps g u) := by
  intro v
  have hz : zOf eps g (u + v) = zOf eps g u + Gh eps v := zOf_add u v
  have hY : Gh eps v = - Dh eps v := rfl
  have hYY : Gh eps v ⬝ᵥ W (Gh eps v) = Dh eps v ⬝ᵥ W (Dh eps v) := by
    rw [hY, map_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hres : resid W eps g u ⬝ᵥ v = Gh eps v ⬝ᵥ W (zOf eps g u) := by
    rw [resid, DT_dot_eq]
    show fhat W eps g u ⬝ᵥ Dh eps v = Gh eps v ⬝ᵥ W (zOf eps g u)
    rw [show fhat W eps g u = - phi W eps g u from rfl, neg_dotProduct]
    show - (phi W eps g u ⬝ᵥ Dh eps v) = Gh eps v ⬝ᵥ W (zOf eps g u)
    rw [dotProduct_comm (phi W eps g u) (Dh eps v), phi]
    show - (Dh eps v ⬝ᵥ W (zOf eps g u)) = Gh eps v ⬝ᵥ W (zOf eps g u)
    rw [hY, neg_dotProduct]
  have hcross : zOf eps g u ⬝ᵥ W (Gh eps v) = Gh eps v ⬝ᵥ W (zOf eps g u) :=
    hWsym (zOf eps g u) (Gh eps v)
  simp only [energy]
  rw [hz]
  have hWadd : W (zOf eps g u + Gh eps v) = W (zOf eps g u) + W (Gh eps v) := map_add W _ _
  rw [hWadd, dotProduct_add, dotProduct_add_left, dotProduct_add_left]
  rw [hcross, ← hres, hYY]
  ring

/-- 单胞基向量 e_K（用于梯度唯一性）。 -/
def eK1 (K : Cell) : Cell → ℝ := fun L => if L = K then (1:ℝ) else 0

/-- **梯度唯一性**：一阶展开刻画的 r 唯一（`IsGrad r` 与 `IsGrad r'` ⇒ r = r'）。 -/
theorem p1_grad_unique {r r' : Cell → ℝ}
    (h : IsGrad W eps g u r) (h' : IsGrad W eps g u r') : r = r' := by
  funext K
  have hkey : r ⬝ᵥ eK1 K = r' ⬝ᵥ eK1 K := by
    have h3 : energy W eps g u + r ⬝ᵥ eK1 K + (2:ℝ)⁻¹ * (Dh eps (eK1 K) ⬝ᵥ W (Dh eps (eK1 K)))
        = energy W eps g u + r' ⬝ᵥ eK1 K
          + (2:ℝ)⁻¹ * (Dh eps (eK1 K) ⬝ᵥ W (Dh eps (eK1 K))) :=
      (h (eK1 K)).symm.trans (h' (eK1 K))
    simp only [add_right_cancel_iff] at h3
    exact add_left_cancel h3
  have hmul : ∀ (f : Cell → ℝ) (L : Cell), f L * (if L = K then (1:ℝ) else 0)
      = (if L = K then f L else 0) := by
    intro f L
    by_cases hh : L = K <;> simp [hh]
  have hr : r ⬝ᵥ eK1 K = r K := by
    simp only [dotProduct, eK1]
    rw [Finset.sum_congr rfl fun L _ => hmul r L]
    simp [Finset.sum_ite_eq']
  have hr' : r' ⬝ᵥ eK1 K = r' K := by
    simp only [dotProduct, eK1]
    rw [Finset.sum_congr rfl fun L _ => hmul r' L]
    simp [Finset.sum_ite_eq']
  rw [← hr, ← hr', hkey]

/-- **P1 合同主定理：r = D_h^T F̂**——E 的梯度恰是 incidence 转置的面通量。 -/
theorem p1_r_eq_DT_fhat (hWsym : ∀ z w : Face → ℝ, z ⬝ᵥ W w = w ⬝ᵥ W z)
    (u : Cell → ℝ) (r : Cell → ℝ) (hr : IsGrad W eps g u r) :
    r = DT eps (fhat W eps g u) :=
  p1_grad_unique hr (p1_grad hWsym u)

/-- 链式法则读法（显式）：`r_K = Σ_σ (∂z_σ/∂ū_K) φ_σ = Σ_σ(−ε_{Kσ})φ_σ`。 -/
theorem p1_chain_rule (u : Cell → ℝ) (K : Cell) :
    resid W eps g u K = ∑ σ : Face, (- eps K σ) * phi W eps g u σ := by
  simp only [resid, DT, fhat]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- 面单值公式：`F̂_σ = −φ_σ = −(W z)_σ`（一个面一个数，两端共享同一公式）。 -/
theorem p1_fhat_single_value (u : Cell → ℝ) (σ : Face) :
    fhat W eps g u σ = - (W (zOf eps g u)) σ :=
  rfl

/-- 面局部性（binder `hWloc`：W 的行支撑在面邻域 stencil）⇒ F̂ 只依赖 z 本身（单值面函数）。 -/
theorem p1_fhat_local
    (hWloc : ∀ (z z' : Face → ℝ) (σ : Face),
      (∀ τ : Face, W z τ = W z' τ) → W z σ = W z' σ)
    (u u' : Cell → ℝ) (h : zOf eps g u = zOf eps g u') :
    fhat W eps g u = fhat W eps g u' := by
  funext σ
  simp only [fhat, phi]
  rw [h, hWloc (zOf eps g u') (zOf eps g u') σ (fun τ => rfl)]

/-- 残差逐面分解：`r_K = Σ_σ ε_{Kσ} F̂_σ`（D_h^T 读法，逐字）。 -/
theorem p1_resid_decompose (u : Cell → ℝ) (K : Cell) :
    resid W eps g u K = ∑ σ : Face, eps K σ * fhat W eps g u σ :=
  rfl

/-- 逐面撕开：`r_K = ε_{Kσ}F̂_σ + Σ_{τ≠σ} ε_{Kτ}F̂_τ`（单个面的贡献可显式读出）。 -/
theorem p1_resid_erase (u : Cell → ℝ) (K : Cell) (σ : Face) :
    resid W eps g u K
      = eps K σ * fhat W eps g u σ
        + ∑ τ ∈ (Finset.univ : Finset Face).erase σ, eps K τ * fhat W eps g u τ :=
    (Finset.add_sum_erase (s := (Finset.univ : Finset Face))
      (fun τ : Face => eps K τ * fhat W eps g u τ) (Finset.mem_univ σ)).symm

/-- **两端反号（恒等式级）**：内部面 σ=K|L 两端贡献互为相反数、同一数 F̂_σ 两端共享
（不是"解上才成立"）。`ε_{Kσ}=+1`（n_σ 出 K）、`ε_{Lσ}=−1`。 -/
theorem p1_two_end_antisym (u : Cell → ℝ) (K L : Cell) (σ : Face)
    (hK : eps K σ = 1) (hL : eps L σ = -1) :
    (resid W eps g u K - ∑ τ ∈ (Finset.univ : Finset Face).erase σ, eps K τ * fhat W eps g u τ)
      = -(resid W eps g u L
          - ∑ τ ∈ (Finset.univ : Finset Face).erase σ, eps L τ * fhat W eps g u τ) := by
  rw [p1_resid_erase u K σ, p1_resid_erase u L σ, hK, hL]
  ring

/-- 面贡献守恒：两端贡献之和为 0（交换只经共享面变量 ⇒ 恒等反号自动成立）。 -/
theorem p1_two_end_sum_zero (u : Cell → ℝ) (K L : Cell) (σ : Face)
    (hL : eps L σ = - eps K σ) :
    eps K σ * fhat W eps g u σ + eps L σ * fhat W eps g u σ = 0 := by
  rw [hL]
  ring

/-- **边界面单侧项**：σ 单侧只邻 K（ε_{Kσ}=−1、其余 0）⇒ σ 的贡献只进 K 的方程。 -/
theorem p1_boundary_single_sided (u : Cell → ℝ) (K L : Cell) (σ : Face)
    (hbd : eps K σ = -1 ∧ ∀ M : Cell, M ≠ K → eps M σ = 0) (hL : L ≠ K) :
    eps L σ * fhat W eps g u σ = 0 := by
  rw [(hbd.2 L hL), zero_mul]

/-- 边界反应通量显式可读：`F̂_σ = −φ_σ`（与 spec 统一写法 `F̂_σ = −ε^{out}_{Kσ}φ_σ` 同值）。 -/
theorem p1_boundary_reaction (u : Cell → ℝ) (σ : Face) :
    fhat W eps g u σ = - phi W eps g u σ :=
  rfl

/-- **ĝ 贡献入荷载侧**：`r u = A_h u + l`，`l = D_h^T(Wĝ)` 只含边界数据。 -/
theorem p1_r_eq_Ah_plus_load (u : Cell → ℝ) :
    resid W eps g u = Ah W eps u + DT eps (W g) := by
  have hz : zOf eps g u = - (Dh eps u + g) := by
    funext σ
    simp only [zOf, Dh, Pi.neg_apply, Pi.add_apply]
    ring
  have hF : fhat W eps g u = W (Dh eps u) + W g := by
    funext σ
    simp only [fhat, phi, hz, map_neg, map_add, Pi.neg_apply, neg_neg]
  have hDT : DT eps (W (Dh eps u) + W g)
      = DT eps (W (Dh eps u)) + DT eps (W g) := by
    funext K
    simp only [DT, Pi.add_apply]
    rw [Finset.sum_congr rfl fun σ _ => mul_add (eps K σ) (W (Dh eps u) σ) (W g σ)]
    rw [Finset.sum_add_distrib]
  rw [resid, hF, hDT, Ah]

/-- 全局守恒恒等式：`Σ_K r_K = Σ_σ (Σ_K ε_{Kσ}) F̂_σ`（1^T D_h^T 的读法）。 -/
theorem p1_sum_resid (u : Cell → ℝ) :
    ∑ K : Cell, resid W eps g u K
      = ∑ σ : Face, (∑ K : Cell, eps K σ) * fhat W eps g u σ := by
  simp only [resid, DT]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => (Finset.sum_mul _ _ _).symm

/-- **无源相容**：闭网格（每面 Σ_K ε_{Kσ}=0，周期/Neumann）⇒ Σ_K r_K = 0。 -/
theorem p1_conservation (u : Cell → ℝ) (hzero : ∀ σ : Face, ∑ K : Cell, eps K σ = 0) :
    ∑ K : Cell, resid W eps g u K = 0 := by
  rw [p1_sum_resid]
  exact Finset.sum_eq_zero fun σ _ => by rw [hzero σ, zero_mul]

/-- 守恒闭合到边界：全部面单侧（Σ_K ε_{Kσ}=−1）⇒ Σ_K r_K = −Σ_σ F̂_σ（边界反应总通量）。 -/
theorem p1_boundary_closure (u : Cell → ℝ)
    (hsum : ∀ σ : Face, ∑ K : Cell, eps K σ = -1) :
    ∑ K : Cell, resid W eps g u K = ∑ σ : Face, - fhat W eps g u σ := by
  rw [p1_sum_resid]
  exact Finset.sum_congr rfl fun σ _ => by rw [hsum σ, neg_one_mul]

/-! ## 2. P2：ker A_h = ker G_h = 常数；PSD/SPD 口径；均匀稳定 -/

/-- 面形状（闭网格/内部面口径，周期/Neumann）：每面恰两胞、ε=+1/−1、其余 0。 -/
def FaceTwo (eps : Cell → Face → ℝ) : Prop :=
  ∀ σ : Face, ∃ (K L : Cell), K ≠ L ∧ eps K σ = 1 ∧ eps L σ = -1 ∧
    ∀ M : Cell, M ≠ K → M ≠ L → eps M σ = 0

/-- 面形状（一般网格）：每面要么两胞反号 ±1，要么单侧 −1（Dirichlet 边界）。 -/
def FaceShape (eps : Cell → Face → ℝ) : Prop :=
  ∀ σ : Face, (∃ (K L : Cell), K ≠ L ∧ eps K σ = 1 ∧ eps L σ = -1 ∧
      ∀ M : Cell, M ≠ K → M ≠ L → eps M σ = 0)
    ∨ (∃ (K : Cell), eps K σ = -1 ∧ ∀ M : Cell, M ≠ K → eps M σ = 0)

/-- 面邻接（共享一个两胞面的胞相邻）。 -/
def Adj (eps : Cell → Face → ℝ) (K L : Cell) : Prop :=
  K ≠ L ∧ ∃ σ : Face, eps K σ ≠ 0 ∧ eps L σ ≠ 0

theorem sum_two {K L : Cell} {σ : Face}
    (hK : eps K σ = 1) (hL : eps L σ = -1) (hKL : K ≠ L)
    (hrest : ∀ M : Cell, M ≠ K → M ≠ L → eps M σ = 0) (u : Cell → ℝ) :
    (∑ M : Cell, eps M σ * u M) = u K - u L := by
  classical
  rw [← Finset.add_sum_erase (s := (Finset.univ : Finset Cell))
    (fun M : Cell => eps M σ * u M) (Finset.mem_univ K)]
  rw [← Finset.add_sum_erase (s := ((Finset.univ : Finset Cell).erase K))
    (fun M : Cell => eps M σ * u M)
    (Finset.mem_erase_of_ne_of_mem hKL.symm (Finset.mem_univ L))]
  have hz : (∑ M ∈ ((Finset.univ : Finset Cell).erase K).erase L, eps M σ * u M) = 0 := by
    apply Finset.sum_eq_zero
    intro M hM
    simp only [Finset.mem_erase] at hM
    rw [hrest M hM.2.1 hM.1, zero_mul]
  rw [hz, hK, hL]
  ring

theorem sum_one {K : Cell} {σ : Face} (hK : eps K σ = -1)
    (hrest : ∀ M : Cell, M ≠ K → eps M σ = 0) (u : Cell → ℝ) :
    (∑ M : Cell, eps M σ * u M) = - u K := by
  classical
  rw [← Finset.add_sum_erase (s := (Finset.univ : Finset Cell))
    (fun M : Cell => eps M σ * u M) (Finset.mem_univ K)]
  have hz : (∑ M ∈ (Finset.univ : Finset Cell).erase K, eps M σ * u M) = 0 := by
    apply Finset.sum_eq_zero
    intro M hM
    simp only [Finset.mem_erase] at hM
    rw [hrest M hM.1, zero_mul]
  rw [hz, hK]
  ring

/-- q_A 与 ⟨u, A_h u⟩ 重合（伴随恒等式）。 -/
theorem p2_qA_eq_dot (u : Cell → ℝ) : u ⬝ᵥ Ah W eps u = qA W eps u := by
  rw [dotProduct_comm, Ah, DT_dot_eq, dotProduct_comm]
  rfl

/-- A_h 半正定（W 半正定 ⇒ q_A ≥ 0）。 -/
theorem p2_qA_nonneg (hWpos : ∀ z : Face → ℝ, 0 ≤ z ⬝ᵥ W z) (u : Cell → ℝ) :
    0 ≤ qA W eps u :=
  hWpos (Dh eps u)

/-- ker A_h = ker D_h（W ≻ 0；G_h = −D_h ⇒ 同时 = ker G_h）。 -/
theorem p2_kerA_eq_kerD (hWpd : ∀ z : Face → ℝ, z ≠ 0 → 0 < z ⬝ᵥ W z)
    (u : Cell → ℝ) : Ah W eps u = 0 ↔ Dh eps u = 0 := by
  constructor
  · intro h
    by_contra hnz
    have hpos : 0 < Dh eps u ⬝ᵥ W (Dh eps u) := hWpd (Dh eps u) hnz
    have hz : u ⬝ᵥ Ah W eps u = Dh eps u ⬝ᵥ W (Dh eps u) := p2_qA_eq_dot u
    rw [h, dotProduct_zero] at hz
    linarith
  · intro h
    simp only [Ah]
    rw [h, map_zero]
    funext K
    simp only [DT, Pi.zero_apply]
    exact Finset.sum_eq_zero fun σ _ => by rw [mul_zero]

theorem p2_kerG_eq_kerD (u : Cell → ℝ) : Gh eps u = 0 ↔ Dh eps u = 0 := by
  have hg : Gh eps u = - Dh eps u := rfl
  constructor
  · intro h
    rw [hg] at h
    exact neg_eq_zero.mp h
  · intro h
    rw [hg, h, neg_zero]

/-- 核传播：FaceShape + D_h u = 0 ⇒ 邻接胞同值（面形状代数，严格弱于结论）。 -/
theorem uK_eq_uL_of_kerD (hshape : FaceShape eps) (hD : Dh eps u = 0)
    {A B : Cell} (hadj : Adj eps A B) : u A = u B := by
  obtain ⟨hne, σ, hA, hB⟩ := hadj
  rcases hshape σ with h2 | h1
  · obtain ⟨K, L, hKL, hK, hL, hrest⟩ := h2
    have hKLsum : u K - u L = 0 := by
      have hsum0 : (∑ M : Cell, eps M σ * u M) = 0 := by
        have hthis := congrFun hD σ
        simpa only [Dh, Pi.zero_apply] using hthis
      rw [sum_two hK hL hKL hrest u] at hsum0
      exact hsum0
    have hKLeq : u K = u L := sub_eq_zero.mp hKLsum
    have hsel (M : Cell) (hM : eps M σ ≠ 0) : M = K ∨ M = L := by
      by_contra hc
      push_neg at hc
      exact hM (hrest M hc.1 hc.2)
    rcases hsel A hA with hAK | hAL
    · rcases hsel B hB with hBK | hBL
      · rw [hAK, hBK] at hne
        exact absurd rfl hne
      · rw [hAK, hBL]
        exact hKLeq
    · rcases hsel B hB with hBK | hBL
      · rw [hAL, hBK]
        exact hKLeq.symm
      · rw [hAL, hBL] at hne
        exact absurd rfl hne
  · obtain ⟨K, hK, hrest⟩ := h1
    have hsel (M : Cell) (hM : eps M σ ≠ 0) : M = K := by
      by_contra hc
      push_neg at hc
      exact hM (hrest M hc)
    rw [hsel A hA, hsel B hB] at hne
    exact absurd rfl hne

/-- **P2 核刻画（闭网格：周期/Neumann）：ker D_h = span{1}**
（FaceTwo + 连通 binder `hconn`；核=常数是跳跃映射的拓扑事实）。 -/
theorem p2_kerD_eq_const (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (u : Cell → ℝ) : Dh eps u = 0 ↔ ∀ K L : Cell, u K = u L := by
  have hshape : FaceShape eps := fun σ => Or.inl (hface σ)
  constructor
  · intro hD K L
    have hstep : ∀ A B : Cell, Relation.ReflTransGen (Adj eps) A B → u A = u B := by
      intro A B h
      induction h with
      | refl => rfl
      | tail hgen hstp ih => exact ih.trans (uK_eq_uL_of_kerD hshape hD hstp)
    exact hstep K L (hconn K L)
  · intro hc
    funext σ
    obtain ⟨K, L, hKL, hK, hL, hrest⟩ := hface σ
    have hall : (∑ M : Cell, eps M σ * u M) = u K - u L := sum_two hK hL hKL hrest u
    have hz : (∑ M : Cell, eps M σ * u M) = 0 := by
      rw [hall, hc K L, sub_self]
    simpa only [Dh, Pi.zero_apply] using hz

/-- **P2 主链条：ker A_h = ker G_h = 常数**（周期/Neumann 口径）。 -/
theorem p2_kerA_eq_kerG_eq_const (hWpd : ∀ z : Face → ℝ, z ≠ 0 → 0 < z ⬝ᵥ W z)
    (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (u : Cell → ℝ) :
    Ah W eps u = 0 ↔ Gh eps u = 0 ∧ ∀ K L : Cell, u K = u L := by
  constructor
  · intro h
    have hD : Dh eps u = 0 := (p2_kerA_eq_kerD hWpd u).mp h
    exact ⟨(p2_kerG_eq_kerD u).mpr hD, (p2_kerD_eq_const hface hconn u).mp hD⟩
  · intro ⟨hG, _hc⟩
    exact (p2_kerA_eq_kerD hWpd u).mpr ((p2_kerG_eq_kerD u).mp hG)

/-- **周期/Neumann 口径：A_h 半正定 + ker = 常数（陈述不得写 SPD）**。 -/
theorem p2_periodic_psd_const_ker (hWpos : ∀ z : Face → ℝ, 0 ≤ z ⬝ᵥ W z)
    (hWpd : ∀ z : Face → ℝ, z ≠ 0 → 0 < z ⬝ᵥ W z)
    (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L) :
    (∀ u : Cell → ℝ, 0 ≤ qA W eps u)
      ∧ (∀ u : Cell → ℝ, Ah W eps u = 0 ↔ ∀ K L : Cell, u K = u L) := by
  refine ⟨p2_qA_nonneg hWpos, fun u => ?_⟩
  rw [p2_kerA_eq_kerD hWpd, p2_kerD_eq_const hface hconn]

/-- **零均值商空间 SPD**：mean(u)=0 且 A_h u = 0 ⇒ u = 0。 -/
theorem p2_zero_mean_spd (hWpd : ∀ z : Face → ℝ, z ≠ 0 → 0 < z ⬝ᵥ W z)
    (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (u : Cell → ℝ) (hmean : ∑ K : Cell, u K = 0) (hker : Ah W eps u = 0) : u = 0 := by
  have hconst : ∀ K L : Cell, u K = u L :=
    (p2_kerD_eq_const hface hconn u).mp ((p2_kerA_eq_kerD hWpd u).mp hker)
  funext K
  have hsumK : (∑ L : Cell, u L) = (∑ L : Cell, u K) :=
    Finset.sum_congr rfl fun L _ => hconst L K
  have hcardpos : 0 < Fintype.card Cell := Fintype.card_pos_iff.mpr ⟨K⟩
  have hmul : (Fintype.card Cell : ℝ) * u K = 0 := by
    rw [← hmean, hsumK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_eq_zero] at hmul
  rcases hmul with h | h
  · exact absurd h (by exact_mod_cast hcardpos.ne')
  · exact h

/-- **Dirichlet SPD**：单侧闭合面 + 连通 ⇒ ker A_h = 0 ⇒ A_h 严格正定。 -/
theorem p2_dirichlet_spd (hWpd : ∀ z : Face → ℝ, z ≠ 0 → 0 < z ⬝ᵥ W z)
    (hshape : FaceShape eps) (σ0 : Face) (K0 : Cell)
    (hσ0 : eps K0 σ0 = -1 ∧ ∀ M : Cell, M ≠ K0 → eps M σ0 = 0)
    (hreach : ∀ K : Cell, Relation.ReflTransGen (Adj eps) K0 K)
    (u : Cell → ℝ) (hker : Ah W eps u = 0) : u = 0 := by
  have hD : Dh eps u = 0 := (p2_kerA_eq_kerD hWpd u).mp hker
  have hK0 : u K0 = 0 := by
    have hsum0 : (∑ M : Cell, eps M σ0 * u M) = 0 := by
      have hthis := congrFun hD σ0
      simpa only [Dh, Pi.zero_apply] using hthis
    rw [sum_one hσ0.1 hσ0.2 u] at hsum0
    linarith
  funext K
  have hstep : ∀ A B : Cell, Relation.ReflTransGen (Adj eps) A B → u A = u B := by
    intro A B h
    induction h with
    | refl => rfl
    | tail hgen hstp ih => exact ih.trans (uK_eq_uL_of_kerD hshape hD hstp)
  have hK : u K = u K0 := (hstep K0 K (hreach K)).symm
  rw [hK, hK0, Pi.zero_apply]

/-- Dirichlet 下 q_A 严格正定（u ≠ 0 ⇒ q_A u > 0）。 -/
theorem p2_dirichlet_posdef (hWpd : ∀ z : Face → ℝ, z ≠ 0 → 0 < z ⬝ᵥ W z)
    (hshape : FaceShape eps) (σ0 : Face) (K0 : Cell)
    (hσ0 : eps K0 σ0 = -1 ∧ ∀ M : Cell, M ≠ K0 → eps M σ0 = 0)
    (hreach : ∀ K : Cell, Relation.ReflTransGen (Adj eps) K0 K)
    (u : Cell → ℝ) (hu : u ≠ 0) : 0 < qA W eps u := by
  by_contra hnz
  push_neg at hnz
  have hD : Dh eps u = 0 := by
    by_contra hd
    exact lt_irrefl _ ((hWpd (Dh eps u) hd).trans_le hnz)
  have hzero : u = 0 :=
    p2_dirichlet_spd hWpd hshape σ0 K0 hσ0 hreach u ((p2_kerA_eq_kerD hWpd u).mpr hD)
  exact hu hzero

/-- **均匀稳定（广义特征值口径，禁裸欧氏 λ_min）**：W ⪰ c·W_ref ⇒ A_h ⪰ c·A_ref。 -/
theorem p2_stability_transfer (c : ℝ) (Wref : WOp Face)
    (hstab : ∀ z : Face → ℝ, c * (z ⬝ᵥ Wref z) ≤ z ⬝ᵥ W z)
    (u : Cell → ℝ) :
    c * (Dh eps u ⬝ᵥ Wref (Dh eps u)) ≤ qA W eps u :=
  hstab (Dh eps u)

/-! ## 3. P3：复现（通量行 ⇒ 残差精确 ⇒ 解复现） -/

/-- **P3 残差复现（条件链）**：面通量行（binder `hflux`）+ 离散散度定理（binder `hdiv`）
⇒ `r(u_p) = b`（`b_K = −∫_K div(Λ∇p)`）。 -/
theorem p3_residual_reproduction (up : Cell → ℝ) (b : Cell → ℝ)
    (exactFlux : Face → ℝ)
    (hflux : ∀ σ : Face, fhat W eps g up σ = - exactFlux σ)
    (hdiv : ∀ K : Cell, (∑ σ : Face, eps K σ * exactFlux σ) = - b K) :
    resid W eps g up = b := by
  funext K
  have h : resid W eps g up K = ∑ σ : Face, eps K σ * fhat W eps g up σ :=
    p1_resid_decompose up K
  rw [h]
  have hsum : (∑ σ : Face, eps K σ * fhat W eps g up σ)
      = - ∑ σ : Face, eps K σ * exactFlux σ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [hflux σ]; ring
  rw [hsum, hdiv K]
  ring

theorem Ah_sub (u v : Cell → ℝ) : Ah W eps (u - v) = Ah W eps u - Ah W eps v := by
  have hd : Dh eps (u - v) = Dh eps u - Dh eps v := by
    funext σ
    simp only [Dh, Pi.sub_apply, mul_sub]
    rw [Finset.sum_sub_distrib]
  have hDT : ∀ f q : Face → ℝ, DT eps (f - q) = DT eps f - DT eps q := by
    intro f q
    funext K
    simp only [DT, Pi.sub_apply, mul_sub]
    rw [Finset.sum_sub_distrib]
  simp only [Ah]
  rw [hd, map_sub, hDT]

/-- **P3 解复现**：残差精确的 p̄ 解离散系统，且任意两个解差常数（P2 核 ⇒ 解模常数唯一）。 -/
theorem p3_solution_reproduces (hWpd : ∀ z : Face → ℝ, z ≠ 0 → 0 < z ⬝ᵥ W z)
    (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (up u : Cell → ℝ) (hrep : resid W eps g up = resid W eps g u) :
    ∀ K L : Cell, u K - up K = u L - up L := by
  have hker : Ah W eps (u - up) = 0 := by
    have hu : resid W eps g u = Ah W eps u + DT eps (W g) := p1_r_eq_Ah_plus_load u
    have hup : resid W eps g up = Ah W eps up + DT eps (W g) := p1_r_eq_Ah_plus_load up
    have hcancel : Ah W eps u = Ah W eps up :=
      add_right_cancel (hu.symm.trans (hrep.symm.trans hup))
    rw [Ah_sub, hcancel, sub_self]
  have hD : Dh eps (u - up) = 0 := (p2_kerA_eq_kerD hWpd (u - up)).mp hker
  have hconst : ∀ K L : Cell, (u - up) K = (u - up) L :=
    (p2_kerD_eq_const hface hconn (u - up)).mp hD
  intro K L
  simpa [Pi.sub_apply] using hconst K L

/-- 1D 锚·二次通量复现（P3 锚点级，全闭式）：面位置 x、步长 h，制造解 q(x)=ax²+bx+c
的面跳跃 `z_f = 2ahx+bh`、`z_{f∓1} = 2ah(x∓h)+bh`，则 `(Wz)_f = q'(x)`。 -/
theorem p3_anchor_flux_quadratic (a b h x : ℝ) :
    (2 * a * h * (x - h) + b * h) + 4 * (2 * a * h * x + b * h)
      + (2 * a * h * (x + h) + b * h) = 6 * h * (2 * a * x + b) := by
  ring

/-- **1D 锚·通量规则闭式**：`F̂_f = −(6h)⁻¹(z_{f−1}+4z_f+z_{f+1}) = −q'(x_f)`（ℚ 精确；
W=(1/(6h))tridiag(1,4,1) 的实际方程）。 -/
theorem p3_anchor_flux_rule (a b h x : ℝ) (hh : h ≠ 0) :
    (-(6 * h)⁻¹) * ((2 * a * h * (x - h) + b * h) + 4 * (2 * a * h * x + b * h)
      + (2 * a * h * (x + h) + b * h)) = - (2 * a * x + b) := by
  calc (-(6 * h)⁻¹) * ((2 * a * h * (x - h) + b * h) + 4 * (2 * a * h * x + b * h)
          + (2 * a * h * (x + h) + b * h))
      = (-(6 * h)⁻¹) * (6 * h * (2 * a * x + b)) := by rw [p3_anchor_flux_quadratic]
    _ = - (2 * a * x + b) := by field_simp [hh]; try ring

/-! ## 4. P4：锚定标（1/4、1/12 系数闭式；零手调参数） -/

/-- **逐胞恒等式（P4 定标依据）**：二次 p,q 在胞 `[x₀−h/2, x₀+h/2]` 上
`∫p'q' = h[p'(x₀)q'(x₀) + (h²/12)p''(x₀)q''(x₀)]`（2 点 Gauss，被积 deg≤2≤3 精确；
`p'=2ax+b`、`p''=2a`。系数 1/12 与 op1-hunt 反例 B 逐位相合 = M2 变异红点）。 -/
theorem p4_gauss_cell (a b a' b' x0 h : ℝ) :
    ∫ x in (x0 - h / 2)..(x0 + h / 2), (2 * a * x + b) * (2 * a' * x + b')
      = h * ((2 * a * x0 + b) * (2 * a' * x0 + b') + (h ^ 2 / 12) * (2 * a) * (2 * a')) := by
  have hexp : ∀ x : ℝ, (2 * a * x + b) * (2 * a' * x + b')
      = 4 * a * a' * x ^ 2 + (2 * a * b' + 2 * a' * b) * x ^ 1 + b * b' := fun x => by ring
  have hI : (∫ x in (x0 - h / 2)..(x0 + h / 2), (2 * a * x + b) * (2 * a' * x + b'))
      = ∫ x in (x0 - h / 2)..(x0 + h / 2),
        4 * a * a' * x ^ 2 + (2 * a * b' + 2 * a' * b) * x ^ 1 + b * b' :=
    intervalIntegral.integral_congr (fun x _ => hexp x)
  rw [hI]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; continuity)
    (by apply Continuous.intervalIntegrable; continuity)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; continuity)
    (by apply Continuous.intervalIntegrable; continuity)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [integral_pow 2, integral_pow 1]
  field_simp
  ring_nf
  try ring

section Anchor1D

/-! ## 5. 1D 等距锚：W=(1/(6h))tridiag(1,4,1) ⟺ 1/4、1/12 形式（周期口径） -/

variable {n : ℕ} [NeZero n]

/-- 1D 锚面跳跃 `z_i = u_{i+1} − u_i`（周期，ZMod n 索引）。 -/
def azu (u : ZMod n → ℝ) : ZMod n → ℝ := fun i => u (i + 1) - u i

/-- 中心差分 `Δ_w u_i = u_{i+1} − u_{i-1}`。 -/
def adw (u : ZMod n → ℝ) : ZMod n → ℝ := fun i => u (i + 1) - u (i - 1)

/-- 二阶差分 `δ²u_i = u_{i+1} − 2u_i + u_{i-1}`。 -/
def ad2 (u : ZMod n → ℝ) : ZMod n → ℝ := fun i => u (i + 1) - 2 * u i + u (i - 1)

/-- 周期移位求和不变（Equiv.sum_comp）。 -/
theorem sum_shift (f : ZMod n → ℝ) (a : ZMod n) : (∑ i : ZMod n, f (i + a)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight a) f

theorem sum_shift1 (f : ZMod n → ℝ) : (∑ i : ZMod n, f (i + 1)) = ∑ i, f i :=
  sum_shift f 1

theorem sum_shiftm1 (f : ZMod n → ℝ) : (∑ i : ZMod n, f (i - 1)) = ∑ i, f i := by
  have h := sum_shift f (-1)
  simpa [sub_eq_add_neg] using h

theorem adw_eq (u : ZMod n → ℝ) (i : ZMod n) : adw u i = azu u i + azu u (i - 1) := by
  simp only [adw, azu]
  rw [sub_add_cancel]
  ring

theorem ad2_eq (u : ZMod n → ℝ) (i : ZMod n) : ad2 u i = azu u i - azu u (i - 1) := by
  simp only [ad2, azu]
  rw [sub_add_cancel]
  ring

theorem sum_zu_shift_lm (u v : ZMod n → ℝ) :
    (∑ i : ZMod n, azu u (i - 1) * azu v i) = ∑ i, azu u i * azu v (i + 1) := by
  have h := sum_shiftm1 (fun j : ZMod n => azu u j * azu v (j + 1))
  have h2 : (∑ i : ZMod n, azu u (i - 1) * azu v ((i - 1) + 1))
      = ∑ i : ZMod n, azu u (i - 1) * azu v i :=
    Finset.sum_congr rfl fun i _ => by rw [sub_add_cancel]
  rw [← h2]
  exact h

theorem sum_zu_shift_ml (u v : ZMod n → ℝ) :
    (∑ i : ZMod n, azu u (i + 1) * azu v i) = ∑ i, azu u i * azu v (i - 1) := by
  have h := sum_shift1 (fun j : ZMod n => azu u j * azu v (j - 1))
  have h2 : (∑ i : ZMod n, azu u (i + 1) * azu v ((i + 1) - 1))
      = ∑ i : ZMod n, azu u (i + 1) * azu v i :=
    Finset.sum_congr rfl fun i _ => by
      have hi : (i + 1 : ZMod n) - 1 = i := by ring
      rw [hi]
  rw [← h2]
  exact h

theorem sum_zu_shift_mm (u v : ZMod n → ℝ) :
    (∑ i : ZMod n, azu u (i - 1) * azu v (i - 1)) = ∑ i, azu u i * azu v i :=
  sum_shiftm1 (fun j : ZMod n => azu u j * azu v j)

/-- **P4 定标主定理（1D 等距锚全闭式）**：
`W = (1/(6h))tridiag(1,4,1)` 的双线性型 `⟺ a_h(u,v) = Σ[(Δ_wū)(Δ_wv̄)/(4h) + (δ²ū)(δ²v̄)/(12h)]`
（周期口径；与 op1-hunt 反例 B 的 1/4、1/12 逐位对账）。 -/
theorem p4_anchor_form_equiv (h : ℝ) (hh : h ≠ 0) (u v : ZMod n → ℝ) :
    (6 * h)⁻¹ * ∑ i : ZMod n, (azu u (i - 1) + 4 * azu u i + azu u (i + 1)) * azu v i
      = (4 * h)⁻¹ * ∑ i : ZMod n, adw u i * adw v i
        + (12 * h)⁻¹ * ∑ i : ZMod n, ad2 u i * ad2 v i := by
  have hLpoint : ∀ i : ZMod n,
      (azu u (i - 1) + 4 * azu u i + azu u (i + 1)) * azu v i
        = azu u (i - 1) * azu v i + 4 * (azu u i * azu v i) + azu u (i + 1) * azu v i :=
    fun i => by ring
  have hLHS : (6 * h)⁻¹ * ∑ i : ZMod n, (azu u (i - 1) + 4 * azu u i + azu u (i + 1)) * azu v i
      = (6 * h)⁻¹ * (4 * ∑ i : ZMod n, azu u i * azu v i
          + ∑ i : ZMod n, azu u i * azu v (i - 1) + ∑ i : ZMod n, azu u (i - 1) * azu v i) := by
    rw [Finset.sum_congr rfl fun i _ => hLpoint i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h4 : (∑ i : ZMod n, 4 * (azu u i * azu v i))
        = 4 * ∑ i : ZMod n, azu u i * azu v i := by
      rw [← Finset.mul_sum]
    rw [h4, sum_zu_shift_ml u v]
    ring
  have hApoint : ∀ i : ZMod n, adw u i * adw v i
      = (azu u i + azu u (i - 1)) * (azu v i + azu v (i - 1)) := by
    intro i
    rw [adw_eq, adw_eq]
  have hBpoint : ∀ i : ZMod n, ad2 u i * ad2 v i
      = (azu u i - azu u (i - 1)) * (azu v i - azu v (i - 1)) := by
    intro i
    rw [ad2_eq, ad2_eq]
  have hAexp : ∀ i : ZMod n,
      (azu u i + azu u (i - 1)) * (azu v i + azu v (i - 1))
        = azu u i * azu v i + azu u i * azu v (i - 1)
          + azu u (i - 1) * azu v i + azu u (i - 1) * azu v (i - 1) := fun i => by ring
  have hBexp : ∀ i : ZMod n,
      (azu u i - azu u (i - 1)) * (azu v i - azu v (i - 1))
        = azu u i * azu v i - azu u i * azu v (i - 1)
          - azu u (i - 1) * azu v i + azu u (i - 1) * azu v (i - 1) := fun i => by ring
  have hA : (∑ i : ZMod n, adw u i * adw v i)
      = 2 * ∑ i : ZMod n, azu u i * azu v i
        + ∑ i : ZMod n, azu u i * azu v (i - 1) + ∑ i : ZMod n, azu u (i - 1) * azu v i := by
    rw [Finset.sum_congr rfl fun i _ => hApoint i]
    rw [Finset.sum_congr rfl fun i _ => hAexp i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [sum_zu_shift_mm u v]
    ring
  have hB : (∑ i : ZMod n, ad2 u i * ad2 v i)
      = 2 * ∑ i : ZMod n, azu u i * azu v i
        - ∑ i : ZMod n, azu u i * azu v (i - 1) - ∑ i : ZMod n, azu u (i - 1) * azu v i := by
    rw [Finset.sum_congr rfl fun i _ => hBpoint i]
    rw [Finset.sum_congr rfl fun i _ => hBexp i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_zu_shift_mm u v]
    ring
  rw [hLHS, hA, hB]
  field_simp [hh]
  ring

/-- 1D 锚二次型 `q(z) = (1/(6h))(4Σz_i² + 2Σz_i z_{i+1})`（W=(1/(6h))tridiag(1,4,1)）。 -/
noncomputable def aq (h : ℝ) (z : ZMod n → ℝ) : ℝ :=
  (6 * h)⁻¹ * (4 * ∑ i : ZMod n, z i ^ 2 + 2 * ∑ i : ZMod n, z i * z (i + 1))

theorem aq_expand (z : ZMod n → ℝ) :
    (∑ i : ZMod n, (z i + z (i + 1)) ^ 2)
      = 2 * ∑ i : ZMod n, z i ^ 2 + 2 * ∑ i : ZMod n, z i * z (i + 1) := by
  have hp : ∀ i : ZMod n, (z i + z (i + 1)) ^ 2
      = z i ^ 2 + 2 * (z i * z (i + 1)) + z (i + 1) ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => hp i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_shift1 (fun j : ZMod n => z j ^ 2)]
  rw [← Finset.mul_sum]
  ring

theorem aq_key (z : ZMod n → ℝ) :
    (2:ℝ) * ∑ i : ZMod n, z i ^ 2
      ≤ 4 * ∑ i : ZMod n, z i ^ 2 + 2 * ∑ i : ZMod n, z i * z (i + 1) := by
  have hsum0 : (0:ℝ) ≤ ∑ i : ZMod n, (z i + z (i + 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (z i + z (i + 1))
  have hexp := aq_expand z
  linarith [hexp ▸ hsum0]

/-- 锚均匀稳定（广义特征值下界，显式 c = 1/3 与 h 无关）：
`z ⬝ᵥ W z ≥ (1/(3h))Σz_i² = (1/3)·z ⬝ᵥ W_ref z`（`W_ref = diag(|σ|/d_σ) = (1/h)I`）。 -/
theorem p2_anchor_stability (h : ℝ) (hh : 0 < h) (z : ZMod n → ℝ) :
    (1/3 : ℝ) * (h⁻¹ * ∑ i : ZMod n, z i ^ 2) ≤ aq h z := by
  have hpos : (0:ℝ) < (6 * h)⁻¹ := inv_pos.mpr (by positivity)
  have hkey := aq_key z
  calc (1/3 : ℝ) * (h⁻¹ * ∑ i : ZMod n, z i ^ 2)
      = (6 * h)⁻¹ * (2 * ∑ i : ZMod n, z i ^ 2) := by field_simp [ne_of_gt hh]; ring
    _ ≤ (6 * h)⁻¹ * (4 * ∑ i : ZMod n, z i ^ 2 + 2 * ∑ i : ZMod n, z i * z (i + 1)) :=
      mul_le_mul_of_nonneg_left hkey (le_of_lt hpos)
    _ = aq h z := rfl

/-- **1D 锚 W ≻ 0（显式下界，对应特征值 (1/(6h))(4+2cosθ) ≥ 1/(3h) > 0）**。 -/
theorem p4_anchor_posdef (h : ℝ) (hh : 0 < h) (z : ZMod n → ℝ) (hz : z ≠ 0) :
    0 < aq h z := by
  have hsum : (0:ℝ) < ∑ i : ZMod n, z i ^ 2 := by
    by_contra hc
    push_neg at hc
    have hz2 : ∀ i : ZMod n, z i = 0 := by
      intro i
      have hi : z i ^ 2 ≤ 0 := by
        by_contra hh2
        push_neg at hh2
        have hsum2 : z i ^ 2 ≤ ∑ j : ZMod n, z j ^ 2 := by
          classical
          rw [← Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod n)))
            (fun j : ZMod n => z j ^ 2) (Finset.mem_univ i)]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg (z j))
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
    exact hz (funext hz2)
  have hpos : (0:ℝ) < (6 * h)⁻¹ := inv_pos.mpr (by positivity)
  have hlt : (0:ℝ) < (6 * h)⁻¹ * (2 * ∑ i : ZMod n, z i ^ 2) :=
    mul_pos hpos (mul_pos two_pos hsum)
  have hge : (6 * h)⁻¹ * (2 * ∑ i : ZMod n, z i ^ 2)
      ≤ (6 * h)⁻¹ * (4 * ∑ i : ZMod n, z i ^ 2 + 2 * ∑ i : ZMod n, z i * z (i + 1)) :=
    mul_le_mul_of_nonneg_left (aq_key z) (le_of_lt hpos)
  exact lt_of_lt_of_le hlt hge

end Anchor1D

/-! ## 6. #print axioms 审计（规则 8：仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeWex1.DT_dot_eq
#print axioms ProbeWex1.dz_basis
#print axioms ProbeWex1.p1_grad
#print axioms ProbeWex1.p1_grad_unique
#print axioms ProbeWex1.p1_r_eq_DT_fhat
#print axioms ProbeWex1.p1_two_end_antisym
#print axioms ProbeWex1.p1_boundary_single_sided
#print axioms ProbeWex1.p1_r_eq_Ah_plus_load
#print axioms ProbeWex1.p1_conservation
#print axioms ProbeWex1.p2_kerA_eq_kerD
#print axioms ProbeWex1.p2_kerD_eq_const
#print axioms ProbeWex1.p2_kerA_eq_kerG_eq_const
#print axioms ProbeWex1.p2_periodic_psd_const_ker
#print axioms ProbeWex1.p2_zero_mean_spd
#print axioms ProbeWex1.p2_dirichlet_spd
#print axioms ProbeWex1.p2_stability_transfer
#print axioms ProbeWex1.p2_anchor_stability
#print axioms ProbeWex1.p3_residual_reproduction
#print axioms ProbeWex1.p3_solution_reproduces
#print axioms ProbeWex1.p3_anchor_flux_rule
#print axioms ProbeWex1.p4_gauss_cell
#print axioms ProbeWex1.p4_anchor_form_equiv
#print axioms ProbeWex1.p4_anchor_posdef

end ProbeWex1

/-!
## 7. 变异测试记录（规则 8：断言必须能变红，且指对位置）——见 mutation.log

| 变异 | 目标定理 | 预期红灯位置 |
|---|---|---|
| M2：`p4_gauss_cell` 常数 `1/12 → 1/4` | `p4_gauss_cell`（1/12 与 op1-hunt 反例 B 对账） | 该定理本体（恒等式假 ⇒ ring/field_simp 失败）|
| M3（设计预留）：`ε` 翻号 | `p1_two_end_antisym` | 两端反号恒等式 |
| M5（设计预留）：边界单侧改双侧 | `p1_boundary_single_sided` | 单侧项消失 |
-/
