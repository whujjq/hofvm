import Mathlib

open scoped Matrix

/-!
# probe/energy/r3g-2/probe.lean —— incidence-coupled Gram 能量·边界完备变体（P1–P4，契约口径）

候选规格 `probe/energy/r3g-2/spec.md`（源自 research/energy/candidates/r3g-2/spec.md）。
数学论证 `probe/energy/r3g-2/mathSketch.md`（规则 1：先脱离 Lean 写清，再形式化）。

契约口径（全程一致，**禁用「F = ∂E/∂u」**）：
**z = G_h u**（有向面变量）· **φ = ∂E/∂z**（面共轭）· **r = ∇_u E = G_hᵀ φ**（单元残差）。
**P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂**（面局部单值、两端反号、边界面单侧项）——
链式法则本身不给出这个分解。
SPD 口径：A_h = G_hᵀ W_h G_h；对称 = W 对称，半正定 = W 半正定；
严格正定须核刻画 ker A_h = ker G_h = 常数（周期/Neumann = PSD + 常数核；
Dirichlet/零均值商空间上才谈 SPD）。均匀稳定 = 对参考离散 Gram 的广义特征值下界
`W ⪰ t·W_0 ⇒ A_h ⪰ t·A_0`（禁裸欧氏 λ_min）。

## 本变体差异（r3g-2 vs r3g-1）

- **W = W_int + W_∂ 分解**：W_∂ ⪰ 0 是显式边界能量项（`p2_psd_decomp`）；
  W_∂ = 0 退化 r3g-1（M11 承重性是经验主张，数值波变异）。
- **边界行单侧**：Dirichlet 面 `(D_hū)_σ = ĝ_σ − ū_K`（ĝ 只经 z 入能量，M4/M5 对象）；
  W_0^∂ 边界对角单侧定标 δ_σ = dist(x_K,x_σ)（几何定义非拟合常数，M6 对象）。
- **P3c-b 边界通量精确 = 强制主张/变体死线**（`p3c_b_boundary_flux_exact`，逐面可红，
  行组 binder `hRc` 显式）。
- **联合稳定证书**（`p2_posdef_joint_cert`）：W_int+W_∂ ⪰ t*W_0、t*>0、W_0≻0 ⇒ W ≻ 0。

## 数学论证摘要（详见 mathSketch.md）

**离散对象**：胞 `Cell`、面 `Face`、关联 `ε_{Kσ}`；`z = [D_hū + ĝ; m] = G x + g⃗`，
`G = blockdiag(D_h, I)`（G_h = D_h 逐字）；`E = ½ zᵀW z`；`φ = W z`；
**显式构造 `F̂ := (φ)_face = H·(D_hū+ĝ) + C·m`**（H = W|_F×F、C = W|_F×M）；`ψ := (φ)_moment`。

**P1**：①装配恒等式 `r = D_hᵀ F̂`（`p1_r_eq_DT_fhat`：独立装配 `rasm` ↔ 交换求和序——
链式法则不给这个分解）；②面局部单值（`p1_fhat_explicit`/`p1_fhat_depends_on_z`）、
两端反号（`p1_two_end_antisym`/`p1_two_end_sum_zero`）、边界面单侧（`p1_boundary_single_sided`）；
③链式法则层另证：`φ = ∂E/∂z`（`p1_grad_z`）、`r = ∇_u E`（`p1_grad_E`，对称 W 是承重前提）、
梯度唯一（`p1_grad_unique`）；配对 `E = ½ z⬝ᵥφ`（`p1_energy_pairing`）。

**P2**：`ker A_h = ker G_h`（`p2_kerA_eq_kerG`，W ≻ 0 binder）；
`ker G = {(c,0)}`（`p2_kerG_eq_const`，FaceTwo + 连通 binder）；
Dirichlet 零核（`p2_kerG_zero_dirichlet`/`p2_dirichlet_spd`）；零均值商 SPD（`p2_zero_mean_spd`）；
W 分解半正定（`p2_psd_decomp`）；联合证书（`p2_posdef_joint_cert`）；
均匀稳定转移（`p2_stability_transfer`，广义特征值口径）。

**P3**：行组 binder `hRa/hRb/hRc`（R_c^∂ 强制）+ 线性传播（`zOf_comb`/`fhat_comb`/`DT_sum`/
`dot_sum_both`）⇒ 组合 `p = Σ c_j p_j` 三线精确：`p3a_energy_exact`、`p3b_residual_exact`、
**`p3c_b_boundary_flux_exact`（变体死线）**；合取 `p3_reproduction`（复现）。

**P4**：零手调参数；阶段二目标严格凸（权重 PosDef binder）+ 仿射可行集 ⇒ 唯一解
（`p4_stage2_unique`）；W_0^∂ 单侧定标是几何定义。

## binder 账本（规则 5；binder 即条件定理，不许当无条件 pass）

`hWsym`（W=Wᵀ）· `hWadd/hWipos/hWbpos`（W=W_int+W_∂ 两块 ⪰0，M12 对象）·
`hcert`（联合证书 W⪰t*W_0、t*>0）· `hW0pd`（W_0≻0）· `hface/hshape/hconn`（面形状+连通）·
`hRa/hRb/hRc`（约束行组；hRc 为本变体强制主张的可行性前提）· `hWq`（阶段二权重 PosDef）。
均严格弱于各自结论。不证（如实标注）：①R_c^∂ 可行性（Farkas，F5 死线，数值波）；
②t* > 0 于边界扰动紧集（F3）；③M11 承重性（经验）；④连续 Λ/界面非对齐；⑤P₃+ 复现。

变异测试（规则 8）：`Ez` 的 `½`（2⁻¹）→ 3⁻¹ ⇒ `half_shift`、`p1_grad_z`、`p1_grad_E`、
`p1_grad_m`、`p1_energy_pairing` 变红（一阶展开 2·(1/2) 归一与配对同失效），
见 mutation-test.log。
-/

namespace ProbeR3G2

/-! ## 0. 网格、堆叠算子、能量与显式面通量（契约 z/G_h/φ/r/D_h 全在此钉死） -/

variable {Cell Face MIdx : Type*} [Fintype Cell] [Fintype Face] [Fintype MIdx]
  [DecidableEq Cell] [DecidableEq Face] [DecidableEq MIdx]

/-- 面跳跃行 `(D_h u)_σ = Σ_K ε_{Kσ} ū_K`（D_h；边界的 ĝ 是仿射平移 g，只经 z 入能量）。 -/
def Dh (eps : Cell → Face → ℝ) (u : Cell → ℝ) : Face → ℝ :=
  fun σ => ∑ K : Cell, eps K σ * u K

/-- incidence 转置 `(D_hᵀ f)_K = Σ_σ ε_{Kσ} f_σ`（面通量 → 单元残差）。 -/
def DT (eps : Cell → Face → ℝ) (f : Face → ℝ) : Cell → ℝ :=
  fun K => ∑ σ : Face, eps K σ * f σ

/-- 梯度算子 `G_h = D_h`（契约逐字：z = G_h u 有向面变量；r3g 口径 z=Dū，无负号翻转）。 -/
def Gh (eps : Cell → Face → ℝ) (u : Cell → ℝ) : Face → ℝ := Dh eps u

/-- 堆叠面变量 `z = [D_hū + ĝ; m]`（ĝ 只经 z 入能量；M4/M5 变异对象）。 -/
def zOf (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) :
    Sum Face MIdx → ℝ :=
  fun i => Sum.elim (fun σ : Face => Dh eps u σ + g σ) m i

/-- 堆叠能量 `E_z(z) = ½ zᵀ W z`（½ 钉死，变异目标）。 -/
noncomputable def Ez (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (z : Sum Face MIdx → ℝ) : ℝ :=
  (2:ℝ)⁻¹ * (z ⬝ᵥ (W *ᵥ z))

/-- 能量 `E(ū,m) := E_z(z(ū,m))`（ĝ 只经 z 入能量，逐字）。 -/
noncomputable def Efun (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) : ℝ :=
  Ez W (zOf eps g u m)

/-- 面共轭（z 级）`φ(z) = W z = ∂E/∂z`（契约）。 -/
def phiZ (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ) (z : Sum Face MIdx → ℝ) :
    Sum Face MIdx → ℝ :=
  W *ᵥ z

/-- 面共轭 `φ = W z`（状态级）。 -/
def phi (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) :
    Sum Face MIdx → ℝ :=
  phiZ W (zOf eps g u m)

/-- **显式构造（块读出）**`F̂ := (φ)_face`：`F̂_σ = Σ_i W_{(inl σ),i} z_i`。 -/
def fhatZ (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ) (z : Sum Face MIdx → ℝ) :
    Face → ℝ :=
  fun σ : Face => ∑ i : Sum Face MIdx, W (Sum.inl σ) i * z i

/-- **显式构造（闭式）**`F̂ = H·(D_hū+ĝ) + C·m`（H = W|_F×F、C = W|_F×M；每面一个数）。 -/
def fhat (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) : Face → ℝ :=
  fun σ : Face =>
    (∑ τ : Face, W (Sum.inl σ) (Sum.inl τ) * (Dh eps u τ + g τ))
      + ∑ j : MIdx, W (Sum.inl σ) (Sum.inr j) * m j

/-- 矩共轭 `ψ := (φ)_moment`。 -/
def psi (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) : MIdx → ℝ :=
  fun j : MIdx => phi W eps g u m (Sum.inr j)

/-- 单元残差的**独立装配**（spec 逐胞方程展开，不从链式法则白拿）：
`r_K = Σ_{σ,τ,K'} ε_{Kσ} H_{στ} ε_{K'τ} ū_{K'} + Σ_{σ,τ} ε_{Kσ} H_{στ} ĝ_τ
     + Σ_{σ,j} ε_{Kσ} C_{σj} m_j`。 -/
def rasm (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) : Cell → ℝ :=
  fun K : Cell =>
    (∑ σ : Face, ∑ τ : Face, ∑ K' : Cell,
        eps K σ * W (Sum.inl σ) (Sum.inl τ) * (eps K' τ * u K'))
      + (∑ σ : Face, ∑ τ : Face, eps K σ * W (Sum.inl σ) (Sum.inl τ) * g τ)
      + (∑ σ : Face, ∑ j : MIdx, eps K σ * W (Sum.inl σ) (Sum.inr j) * m j)

/-- 单元残差（契约读法）`r = D_hᵀ F̂`。 -/
def rvec (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) : Cell → ℝ :=
  DT eps (fhat W eps g u m)

/-- 堆叠算子 `G = blockdiag(D_h, I)`（`z = G x + g⃗`；G_h = D_h 逐字，矩部恒等）。 -/
def Gmat (eps : Cell → Face → ℝ) : Matrix (Sum Face MIdx) (Sum Cell MIdx) ℝ :=
  fun i k => Sum.elim
    (fun σ : Face => Sum.elim (fun K : Cell => eps K σ) (fun _ : MIdx => (0:ℝ)) k)
    (fun j : MIdx => Sum.elim (fun _ : Cell => (0:ℝ))
      (fun k : MIdx => if j = k then (1:ℝ) else 0) k)
    i

/-- 装配矩阵 `A_h = Gᵀ W G`（契约 SPD 口径逐字）。 -/
def Ah (eps : Cell → Face → ℝ) (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ) :
    Matrix (Sum Cell MIdx) (Sum Cell MIdx) ℝ :=
  @HMul.hMul (Matrix (Sum Cell MIdx) (Sum Face MIdx) ℝ)
    (Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (Matrix (Sum Cell MIdx) (Sum Face MIdx) ℝ)
    Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
    (@HMul.hMul (Matrix (Sum Cell MIdx) (Sum Face MIdx) ℝ)
      (Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
      (Matrix (Sum Cell MIdx) (Sum Face MIdx) ℝ)
      Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      (Matrix.transpose (Gmat eps)) W)
    (Gmat eps)

/-- 参考装配 `A_0 = Gᵀ W_0 G`（均匀稳定证书的参考离散 Gram）。 -/
def A0 (eps : Cell → Face → ℝ) (W₀ : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ) :
    Matrix (Sum Cell MIdx) (Sum Cell MIdx) ℝ :=
  @HMul.hMul (Matrix (Sum Cell MIdx) (Sum Face MIdx) ℝ)
    (Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (Matrix (Sum Cell MIdx) (Sum Face MIdx) ℝ)
    Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
    (@HMul.hMul (Matrix (Sum Cell MIdx) (Sum Face MIdx) ℝ)
      (Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
      (Matrix (Sum Cell MIdx) (Sum Face MIdx) ℝ)
      Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      (Matrix.transpose (Gmat eps)) W₀)
    (Gmat eps)

/-- `φ = ∂E/∂z` 的一阶展开刻画（独立定义，不预设）。 -/
def IsGradZ (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (z φ : Sum Face MIdx → ℝ) : Prop :=
  ∀ w : Sum Face MIdx → ℝ, Ez W (z + w) = Ez W z + φ ⬝ᵥ w + Ez W w

/-- `r = ∇_u E` 的一阶展开刻画（独立定义；余项是齐次二次部分 E(w,0)）。 -/
def IsGradU (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ)
    (r : Cell → ℝ) : Prop :=
  ∀ w : Cell → ℝ,
    Efun W eps g (u + w) m = Efun W eps g u m + r ⬝ᵥ w + Efun W eps 0 w 0

/-- 边界面（单侧行）：`σ` 只邻一胞、ε = −1（Dirichlet 口径；ĝ 数据行）。 -/
def IsBd (eps : Cell → Face → ℝ) (σ : Face) : Prop :=
  ∃ K : Cell, eps K σ = -1 ∧ ∀ M : Cell, M ≠ K → eps M σ = 0

/-! ## 0b. 和式/点积小引理（全部避开 kabstract binder 配坑：只在 binder 外 rw） -/

/-- `(u+v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w`（Mathlib 只带右侧分配）。 -/
theorem dotProduct_add_left {m : Type*} [Fintype m] (u v w : m → ℝ) :
    (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w := by
  rw [dotProduct_comm, dotProduct_add, dotProduct_comm u w, dotProduct_comm v w]

/-- Sum 型求和分裂（唯一依赖 `Fintype.sum_sum_type` 的位置，名字错误只改此处）。 -/
theorem sum_split {α β : Type*} [Fintype α] [Fintype β] (f : Sum α β → ℝ) :
    (∑ i : Sum α β, f i) = (∑ a : α, f (Sum.inl a)) + (∑ b : β, f (Sum.inr b)) :=
  Fintype.sum_sum_type f

/-- 伴随读法：`x ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y`。 -/
theorem dotProduct_mulVec_transpose' {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    x ⬝ᵥ (M ᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply]
  have h1 : (∑ i : n, x i * ∑ j : m, M j i * y j)
      = ∑ i : n, ∑ j : m, x i * (M j i * y j) :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have h2 : (∑ j : m, (∑ i : n, M j i * x i) * y j)
      = ∑ i : n, ∑ j : m, x i * (M j i * y j) := by
    have ha : (∑ j : m, (∑ i : n, M j i * x i) * y j)
        = ∑ j : m, ∑ i : n, (M j i * x i) * y j :=
      Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    rw [ha]
    have hb : (∑ j : m, ∑ i : n, (M j i * x i) * y j)
        = ∑ i : n, ∑ j : m, (M j i * x i) * y j := Finset.sum_comm
    rw [hb]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]

/-- 对称核的交叉项：`z ⬝ᵥ (W *ᵥ δ) = (W *ᵥ z) ⬝ᵥ δ`（binder `hWsym`）。 -/
theorem dot_mulVec_sym {n : Type*} [Fintype n] {W : Matrix n n ℝ}
    (hWsym : ∀ i j : n, W i j = W j i) (z δ : n → ℝ) :
    z ⬝ᵥ (W *ᵥ δ) = (W *ᵥ z) ⬝ᵥ δ := by
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum]
  have h1 : (∑ i : n, z i * ∑ j : n, W i j * δ j)
      = ∑ i : n, ∑ j : n, z i * (W i j * δ j) :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have h2 : (∑ j : n, (∑ i : n, W j i * z i) * δ j)
      = ∑ j : n, ∑ i : n, (W j i * z i) * δ j :=
    Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [hWsym j i]
    ring

/-! ## 1. P1：r = D_hᵀ F̂ incidence 分解（结构恒等式，先做） -/

/-- 契约：z = G_h u 逐字（g=0、零矩的面分量）。 -/
theorem p1_z_eq_Gh (eps : Cell → Face → ℝ) (u : Cell → ℝ) (σ : Face) :
    zOf eps (0 : Face → ℝ) u (0 : MIdx → ℝ) (Sum.inl σ) = Gh eps u σ := by
  simp [zOf, Gh, Dh]

/-- 面单值读出：`F̂_σ = Σ_i W_{(inl σ),i} z_i`（块读出定义）。 -/
theorem p1_fhatZ_single_value
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ) (z : Sum Face MIdx → ℝ) (σ : Face) :
    fhatZ W z σ = ∑ i : Sum Face MIdx, W (Sum.inl σ) i * z i := rfl

/-- **显式构造定理**：块读出 = 闭式 `F̂ = H·(D_hū+ĝ) + C·m`（Sum 求和分裂）。 -/
theorem p1_fhat_explicit
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) :
    fhatZ W (zOf eps g u m) = fhat W eps g u m := by
  funext σ
  simp only [fhatZ, fhat, zOf]
  rw [sum_split (fun i : Sum Face MIdx => W (Sum.inl σ) i
    * Sum.elim (fun τ : Face => Dh eps u τ + g τ) m i)]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun τ _ => rfl
  · exact Finset.sum_congr rfl fun j _ => rfl

/-- **F̂ = (φ)_face**（面共轭的面块就是显式通量；构造级）。 -/
theorem p1_phi_face
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) (σ : Face) :
    phi W eps g u m (Sum.inl σ) = fhat W eps g u m σ := by
  rw [← p1_fhat_explicit W eps g u m]
  rfl

/-- 面单值闭式（显式公式的逐字读出）：`F̂_σ = Σ_τ H_{στ}(D_hū+ĝ)_τ + Σ_j C_{σj} m_j`。 -/
theorem p1_fhat_single_value
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) (σ : Face) :
    fhat W eps g u m σ
      = (∑ τ : Face, W (Sum.inl σ) (Sum.inl τ) * (Dh eps u τ + g τ))
        + ∑ j : MIdx, W (Sum.inl σ) (Sum.inr j) * m j := rfl

/-- **P1 主恒等式：r = D_hᵀ F̂**——独立装配残差 = incidence 转置的显式面通量
（交换求和序；装配结构的恒等式，链式法则不给出）。 -/
theorem p1_r_eq_DT_fhat
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) :
    rasm W eps g u m = rvec W eps g u m := by
  funext K
  simp only [rasm, rvec, DT, fhat]
  have hA : (∑ σ : Face, ∑ τ : Face, ∑ K' : Cell,
        eps K σ * W (Sum.inl σ) (Sum.inl τ) * (eps K' τ * u K'))
      = ∑ σ : Face, ∑ τ : Face,
          eps K σ * W (Sum.inl σ) (Sum.inl τ) * (Dh eps u τ) := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    show (∑ K' : Cell, eps K σ * W (Sum.inl σ) (Sum.inl τ) * (eps K' τ * u K'))
      = eps K σ * W (Sum.inl σ) (Sum.inl τ) * (Dh eps u τ)
    conv_rhs => rw [show (Dh eps u τ : ℝ) = ∑ K' : Cell, eps K' τ * u K' from rfl,
      Finset.mul_sum]
    all_goals exact Finset.sum_congr rfl fun K' _ => by ring
  have hg : (∑ σ : Face, ∑ τ : Face, eps K σ * W (Sum.inl σ) (Sum.inl τ) * g τ)
      = ∑ σ : Face, ∑ τ : Face,
          eps K σ * (W (Sum.inl σ) (Sum.inl τ) * g τ) :=
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
  have hm : (∑ σ : Face, ∑ j : MIdx, eps K σ * W (Sum.inl σ) (Sum.inr j) * m j)
      = ∑ σ : Face, ∑ j : MIdx,
          eps K σ * (W (Sum.inl σ) (Sum.inr j) * m j) :=
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => by ring
  have hT12 : (∑ σ : Face, ∑ τ : Face,
        eps K σ * W (Sum.inl σ) (Sum.inl τ) * (Dh eps u τ))
        + (∑ σ : Face, ∑ τ : Face, eps K σ * (W (Sum.inl σ) (Sum.inl τ) * g τ))
      = ∑ σ : Face, ∑ τ : Face,
          eps K σ * (W (Sum.inl σ) (Sum.inl τ) * (Dh eps u τ + g τ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [hA, hg, hm, hT12]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hF : (∑ τ : Face, eps K σ * (W (Sum.inl σ) (Sum.inl τ) * (Dh eps u τ + g τ)))
      = eps K σ * ∑ τ : Face, W (Sum.inl σ) (Sum.inl τ) * (Dh eps u τ + g τ) := by
    rw [Finset.mul_sum]
  have hG : (∑ j : MIdx, eps K σ * (W (Sum.inl σ) (Sum.inr j) * m j))
      = eps K σ * ∑ j : MIdx, W (Sum.inl σ) (Sum.inr j) * m j := by
    rw [Finset.mul_sum]
  rw [hF, hG, mul_add]

/-- 契约链式法则读法：`r = G_hᵀ φ`（面块经 F̂ = (φ)_face 回读）。 -/
theorem p1_r_eq_GhT_phi
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) :
    rvec W eps g u m
      = fun K : Cell => ∑ σ : Face, eps K σ * phi W eps g u m (Sum.inl σ) := by
  funext K
  simp only [rvec, DT]
  exact Finset.sum_congr rfl fun σ _ => by rw [p1_phi_face W eps g u m σ]

/-- 面通量只经 z（面局部单值/支撑读法）：z 相同 ⇒ F̂ 相同。 -/
theorem p1_fhat_depends_on_z
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g g' : Face → ℝ) (u u' : Cell → ℝ) (m m' : MIdx → ℝ)
    (h : zOf eps g u m = zOf eps g' u' m') :
    fhat W eps g u m = fhat W eps g' u' m' := by
  rw [← p1_fhat_explicit W eps g u m, ← p1_fhat_explicit W eps g' u' m', h]

/-- ĝ 只经 z 入能量（M4/M5 的形式化读法）：z 相同 ⇒ E 相同。 -/
theorem p1_energy_depends_on_z
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g g' : Face → ℝ) (u u' : Cell → ℝ) (m m' : MIdx → ℝ)
    (h : zOf eps g u m = zOf eps g' u' m') :
    Efun W eps g u m = Efun W eps g' u' m' := by
  simp only [Efun, h]

/-- 逐面撕开：`r_K = ε_{Kσ}F̂_σ + Σ_{τ≠σ} ε_{Kτ}F̂_τ`。 -/
theorem p1_resid_erase
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ)
    (K : Cell) (σ : Face) :
    rvec W eps g u m K
      = eps K σ * fhat W eps g u m σ
        + ∑ τ ∈ (Finset.univ : Finset Face).erase σ, eps K τ * fhat W eps g u m τ :=
  (Finset.add_sum_erase (s := (Finset.univ : Finset Face))
    (fun τ : Face => eps K τ * fhat W eps g u m τ) (Finset.mem_univ σ)).symm

/-- **两端反号（恒等式级）**：内部面 σ = K|L 两端贡献互为相反数、同一数 F̂_σ 两端共享。 -/
theorem p1_two_end_antisym
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ)
    (K L : Cell) (σ : Face) (hK : eps K σ = 1) (hL : eps L σ = -1) :
    (rvec W eps g u m K - ∑ τ ∈ (Finset.univ : Finset Face).erase σ,
        eps K τ * fhat W eps g u m τ)
      = -(rvec W eps g u m L - ∑ τ ∈ (Finset.univ : Finset Face).erase σ,
          eps L τ * fhat W eps g u m τ) := by
  rw [p1_resid_erase W eps g u m K σ, p1_resid_erase W eps g u m L σ, hK, hL]
  ring

/-- 面贡献守恒：两端贡献之和为 0（交换只经共享面变量）。 -/
theorem p1_two_end_sum_zero
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ)
    (K L : Cell) (σ : Face) (hL : eps L σ = - eps K σ) :
    eps K σ * fhat W eps g u m σ + eps L σ * fhat W eps g u m σ = 0 := by
  rw [hL]
  ring

/-- **边界面单侧项**：σ 单侧只邻 K ⇒ σ 的贡献只进 K 的方程（其余胞为 0）。 -/
theorem p1_boundary_single_sided
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ)
    (K L : Cell) (σ : Face)
    (hbd : eps K σ = -1 ∧ ∀ M : Cell, M ≠ K → eps M σ = 0) (hL : L ≠ K) :
    eps L σ * fhat W eps g u m σ = 0 := by
  rw [hbd.2 L hL, zero_mul]

/-- 全局守恒恒等式：`Σ_K r_K = Σ_σ (Σ_K ε_{Kσ}) F̂_σ`。 -/
theorem p1_sum_resid
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) :
    ∑ K : Cell, rvec W eps g u m K
      = ∑ σ : Face, (∑ K : Cell, eps K σ) * fhat W eps g u m σ := by
  simp only [rvec, DT]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => (Finset.sum_mul _ _ _).symm

/-- **无源相容**：闭网格（每面 Σ_K ε_{Kσ} = 0，周期/Neumann）⇒ Σ_K r_K = 0。 -/
theorem p1_conservation
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ)
    (hzero : ∀ σ : Face, ∑ K : Cell, eps K σ = 0) :
    ∑ K : Cell, rvec W eps g u m K = 0 := by
  rw [p1_sum_resid W eps g u m]
  exact Finset.sum_eq_zero fun σ _ => by rw [hzero σ, zero_mul]

/-- z 的加法展开（u 方向）：`z(u+w,m) = z(u,m) + z(w,0)（g=0 侧）`。 -/
theorem zOf_add_w (eps : Cell → Face → ℝ) (g : Face → ℝ) (u w : Cell → ℝ) (m : MIdx → ℝ) :
    zOf eps g (u + w) m = zOf eps g u m + zOf eps 0 w 0 := by
  funext i
  rcases i with σ | j
  · show Dh eps (u + w) σ + g σ = (Dh eps u σ + g σ) + (Dh eps w σ + 0)
    have hD : Dh eps (u + w) σ = Dh eps u σ + Dh eps w σ := by
      simp only [Dh, Pi.add_apply, mul_add]
      rw [Finset.sum_add_distrib]
    rw [hD, add_zero]
    ring
  · show m j = m j + 0
    ring

/-- z 的加法展开（m 方向）：`z(u,m+v) = z(u,m) + z(0,v)（g=0 侧）`。 -/
theorem zOf_add_m (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m v : MIdx → ℝ) :
    zOf eps g u (m + v) = zOf eps g u m + zOf eps 0 0 v := by
  funext i
  rcases i with σ | j
  · show Dh eps u σ + g σ = (Dh eps u σ + g σ) + (Dh eps 0 σ + 0)
    have hD : Dh eps (0 : Cell → ℝ) σ = 0 := by
      simp only [Dh, Pi.zero_apply, mul_zero]
      exact Finset.sum_const_zero
    rw [hD, add_zero, add_zero]
  · show m j + v j = m j + v j
    ring

/-- ½ 归一引理（变异目标：2⁻¹ 换 3⁻¹ 此处即红）。 -/
theorem half_shift (a b c : ℝ) :
    (2:ℝ)⁻¹ * (a + b + b + c) = (2:ℝ)⁻¹ * a + b + (2:ℝ)⁻¹ * c := by
  have hb : (2:ℝ)⁻¹ * b + (2:ℝ)⁻¹ * b = b := by
    rw [← two_mul, ← mul_assoc, mul_comm 2 (2:ℝ)⁻¹]
    rw [inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_mul]
  linarith

/-- **φ = ∂E/∂z**：一阶展开 `E_z(z+w) = E_z(z) + φ·w + E_z(w)`（对称 W 承重）。 -/
theorem p1_grad_z (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (hWsym : ∀ i j : Sum Face MIdx, W i j = W j i) (z w : Sum Face MIdx → ℝ) :
    Ez W (z + w) = Ez W z + phiZ W z ⬝ᵥ w + Ez W w := by
  have key : IsGradZ W z (phiZ W z) := by
    intro v
    simp only [Ez, phiZ]
    have hm : W *ᵥ (z + v) = W *ᵥ z + W *ᵥ v := Matrix.mulVec_add W z v
    rw [hm]
    have h1 : (z + v) ⬝ᵥ (W *ᵥ z + W *ᵥ v)
        = z ⬝ᵥ (W *ᵥ z) + z ⬝ᵥ (W *ᵥ v) + v ⬝ᵥ (W *ᵥ z) + v ⬝ᵥ (W *ᵥ v) := by
      rw [dotProduct_add, dotProduct_add_left, dotProduct_add_left]
      ring
    rw [h1]
    have hsym : z ⬝ᵥ (W *ᵥ v) = (W *ᵥ z) ⬝ᵥ v := dot_mulVec_sym hWsym z v
    have hsym2 : v ⬝ᵥ (W *ᵥ z) = (W *ᵥ z) ⬝ᵥ v := dotProduct_comm _ _
    rw [hsym, hsym2]
    exact half_shift (z ⬝ᵥ (W *ᵥ z)) ((W *ᵥ z) ⬝ᵥ v) (v ⬝ᵥ (W *ᵥ v))
  exact key w

/-- **r = ∇_u E**（一阶展开；`r = D_hᵀ F̂` 的链式法则层——与装配恒等式合成完整链条）。 -/
theorem p1_grad_E (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ)
    (hWsym : ∀ i j : Sum Face MIdx, W i j = W j i) :
    IsGradU W eps g u m (rasm W eps g u m) := by
  intro w
  have hz := zOf_add_w eps g u w m
  have hE := p1_grad_z W hWsym (zOf eps g u m) (zOf eps 0 w 0)
  simp only [Efun]
  rw [hz, hE]
  have hcross : phiZ W (zOf eps g u m) ⬝ᵥ zOf eps 0 w 0
      = rvec W eps g u m ⬝ᵥ w := by
    have hz0 : zOf eps 0 w 0
        = Sum.elim (fun τ : Face => Dh eps w τ) (fun _ : MIdx => (0:ℝ)) := by
      funext t
      rcases t with τ | k
      · show zOf eps 0 w 0 (Sum.inl τ) = Dh eps w τ
        rw [show zOf eps 0 w 0 (Sum.inl τ) = Dh eps w τ + 0 from rfl, add_zero]
      · show zOf eps 0 w 0 (Sum.inr k) = 0
        rfl
    rw [hz0]
    simp only [dotProduct, rvec, DT]
    rw [sum_split (fun i : Sum Face MIdx => phiZ W (zOf eps g u m) i
      * Sum.elim (fun τ : Face => Dh eps w τ) (fun _ : MIdx => (0:ℝ)) i)]
    have hm0 : (∑ b : MIdx, phiZ W (zOf eps g u m) (Sum.inr b)
        * Sum.elim (fun τ : Face => Dh eps w τ) (fun _ : MIdx => (0:ℝ)) (Sum.inr b)) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        rw [show Sum.elim (fun τ : Face => Dh eps w τ)
          (fun _ : MIdx => (0:ℝ)) (Sum.inr b) = (0:ℝ) from rfl]
        ring
    rw [hm0, add_zero]
    have hstep : (∑ a : Face,
          phiZ W (zOf eps g u m) (Sum.inl a)
            * Sum.elim (fun τ : Face => Dh eps w τ) (fun _ : MIdx => (0:ℝ)) (Sum.inl a))
        = ∑ σ : Face, fhat W eps g u m σ * Dh eps w σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [show phiZ W (zOf eps g u m) (Sum.inl σ) = fhat W eps g u m σ from
        p1_phi_face W eps g u m σ]
      rw [show Sum.elim (fun τ : Face => Dh eps w τ)
        (fun _ : MIdx => (0:ℝ)) (Sum.inl σ) = Dh eps w σ from rfl]
    rw [hstep]
    have hstep2 : (∑ σ : Face, fhat W eps g u m σ * Dh eps w σ)
        = ∑ σ : Face, ∑ K : Cell, fhat W eps g u m σ * (eps K σ * w K) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [show Dh eps w σ = ∑ K : Cell, eps K σ * w K from rfl, Finset.mul_sum]
    rw [hstep2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hcross]
  rw [p1_r_eq_DT_fhat W eps g u m]

/-- **ψ = ∇_m E**（矩方向一阶展开；φ 的矩块）。 -/
theorem p1_grad_m (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m v : MIdx → ℝ)
    (hWsym : ∀ i j : Sum Face MIdx, W i j = W j i) :
    Efun W eps g u (m + v)
      = Efun W eps g u m + psi W eps g u m ⬝ᵥ v + Ez W (zOf eps 0 0 v) := by
  have hz := zOf_add_m eps g u m v
  have hE := p1_grad_z W hWsym (zOf eps g u m) (zOf eps 0 0 v)
  simp only [Efun]
  rw [hz, hE]
  have hcross : phiZ W (zOf eps g u m) ⬝ᵥ zOf eps 0 0 v = psi W eps g u m ⬝ᵥ v := by
    have hz0 : zOf eps 0 0 v = Sum.elim (fun _ : Face => (0:ℝ)) v := by
      funext t
      rcases t with τ | k
      · show zOf eps 0 0 v (Sum.inl τ) = 0
        rw [show zOf eps 0 0 v (Sum.inl τ) = Dh eps 0 τ + 0 from rfl]
        rw [show Dh eps (0 : Cell → ℝ) τ = 0 by
          simp only [Dh, Pi.zero_apply, mul_zero]
          exact Finset.sum_const_zero, add_zero]
      · show zOf eps 0 0 v (Sum.inr k) = v k
        rfl
    rw [hz0]
    simp only [dotProduct, psi]
    rw [sum_split (fun i : Sum Face MIdx => phiZ W (zOf eps g u m) i
      * Sum.elim (fun _ : Face => (0:ℝ)) v i)]
    have hm0 : (∑ a : Face, phiZ W (zOf eps g u m) (Sum.inl a)
        * Sum.elim (fun _ : Face => (0:ℝ)) v (Sum.inl a)) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [show Sum.elim (fun _ : Face => (0:ℝ)) v (Sum.inl a) = (0:ℝ) from rfl]
        ring
    rw [hm0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Sum.elim (fun _ : Face => (0:ℝ)) v (Sum.inr j) = v j from rfl]
    rw [show phiZ W (zOf eps g u m) (Sum.inr j) = phi W eps g u m (Sum.inr j) from rfl]
  rw [hcross]

/-- **梯度唯一性**：一阶展开刻画的 r 唯一。 -/
theorem p1_grad_unique (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ)
    (r r' : Cell → ℝ)
    (h : IsGradU W eps g u m r) (h' : IsGradU W eps g u m r') : r = r' := by
  have hkey : ∀ w : Cell → ℝ, r ⬝ᵥ w = r' ⬝ᵥ w := by
    intro w
    have h1 := h w
    have h2 := h' w
    have h3 : Efun W eps g u m + r ⬝ᵥ w + Efun W eps 0 w 0
        = Efun W eps g u m + r' ⬝ᵥ w + Efun W eps 0 w 0 := h1.symm.trans h2
    exact add_left_cancel (add_right_cancel h3)
  have heq (f : Cell → ℝ) (K : Cell) :
      f ⬝ᵥ (fun L : Cell => if L = K then (1:ℝ) else 0) = f K := by
    have hterm : ∀ L : Cell, f L * (if L = K then (1:ℝ) else 0)
        = if L = K then f L else 0 := by
      intro L
      by_cases hh : L = K <;> simp [hh]
    simp only [dotProduct]
    rw [Finset.sum_congr rfl fun L _ => hterm L]
    rw [Finset.sum_ite_eq']
    simp
  funext K
  have hk := hkey (fun L : Cell => if L = K then (1:ℝ) else 0)
  rw [heq r K, heq r' K] at hk
  exact hk

/-- **配对恒等式**：`E = ½ z ⬝ᵥ φ`（契约「φ = ∂E/∂z」的读法；因子化情形即 E = ½ zᵀWz）。 -/
theorem p1_energy_pairing
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (g : Face → ℝ) (u : Cell → ℝ) (m : MIdx → ℝ) :
    Efun W eps g u m = (2:ℝ)⁻¹ * (zOf eps g u m ⬝ᵥ phi W eps g u m) :=
  rfl

/-! ## 2. P2：ker A_h = ker G_h = 常数（binder 显式）+ 联合稳定证书 -/

/-- 面形状（闭网格/内部面口径，周期/Neumann）：每面恰两胞、ε = +1/−1、其余 0。 -/
def FaceTwo (eps : Cell → Face → ℝ) : Prop :=
  ∀ σ : Face, ∃ (K L : Cell), K ≠ L ∧ eps K σ = 1 ∧ eps L σ = -1 ∧
    ∀ M : Cell, M ≠ K → M ≠ L → eps M σ = 0

/-- 面形状（一般网格）：每面要么两胞反号 ±1，要么单侧 −1（Dirichlet 边界）。 -/
def FaceShape (eps : Cell → Face → ℝ) : Prop :=
  ∀ σ : Face, (∃ (K L : Cell), K ≠ L ∧ eps K σ = 1 ∧ eps L σ = -1 ∧
      ∀ M : Cell, M ≠ K → M ≠ L → eps M σ = 0)
    ∨ IsBd eps σ

/-- 面邻接（共享一个两胞面的胞相邻）。 -/
def Adj (eps : Cell → Face → ℝ) (K L : Cell) : Prop :=
  K ≠ L ∧ ∃ σ : Face, eps K σ ≠ 0 ∧ eps L σ ≠ 0

theorem sum_two (eps : Cell → Face → ℝ) {K L : Cell} {σ : Face}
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

theorem sum_one (eps : Cell → Face → ℝ) {K : Cell} {σ : Face} (hK : eps K σ = -1)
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

/-- 核传播：FaceShape + D_h u = 0 ⇒ 邻接胞同值（面形状代数，严格弱于结论）。 -/
theorem uK_eq_uL_of_kerD (eps : Cell → Face → ℝ) (hshape : FaceShape eps)
    {u : Cell → ℝ} (hD : Dh eps u = 0)
    {A B : Cell} (hadj : Adj eps A B) : u A = u B := by
  obtain ⟨hne, σ, hA, hB⟩ := hadj
  rcases hshape σ with h2 | h1
  · obtain ⟨K, L, hKL, hK, hL, hrest⟩ := h2
    have hKLsum : u K - u L = 0 := by
      have hsum0 : (∑ M : Cell, eps M σ * u M) = 0 := by
        have hthis := congrFun hD σ
        simpa only [Dh, Pi.zero_apply] using hthis
      rw [sum_two eps hK hL hKL hrest u] at hsum0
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

/-- ker D_h 的连通传播（FaceShape + 连通 binder）：`D_h u = 0 ⇒ u 逐胞同值`。 -/
theorem kerD_imp_const (eps : Cell → Face → ℝ) (hshape : FaceShape eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    {u : Cell → ℝ} (hD : Dh eps u = 0) : ∀ K L : Cell, u K = u L := by
  intro K L
  have hstep : ∀ A B : Cell, Relation.ReflTransGen (Adj eps) A B → u A = u B := by
    intro A B h
    induction h with
    | refl => rfl
    | tail hgen hstp ih => exact ih.trans (uK_eq_uL_of_kerD eps hshape hD hstp)
  exact hstep K L (hconn K L)

/-- **ker G_h = 常数**（闭网格：FaceTwo + 连通 binder；跳跃映射的拓扑事实）。 -/
theorem p2_kerD_eq_const (eps : Cell → Face → ℝ) (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (u : Cell → ℝ) : Dh eps u = 0 ↔ ∀ K L : Cell, u K = u L := by
  have hshape : FaceShape eps := fun σ => Or.inl (hface σ)
  constructor
  · exact kerD_imp_const eps hshape hconn
  · intro hc
    funext σ
    obtain ⟨K, L, hKL, hK, hL, hrest⟩ := hface σ
    have hall : (∑ M : Cell, eps M σ * u M) = u K - u L := sum_two eps hK hL hKL hrest u
    have hz : (∑ M : Cell, eps M σ * u M) = 0 := by
      rw [hall, hc K L, sub_self]
    simpa only [Dh, Pi.zero_apply] using hz

/-- G 的面行读出：`(G x)_{inl σ} = D_h (x∘inl)_σ`。 -/
theorem Gmat_apply_inl (eps : Cell → Face → ℝ) (x : Sum Cell MIdx → ℝ) (σ : Face) :
    (Gmat eps *ᵥ x) (Sum.inl σ) = Dh eps (fun K : Cell => x (Sum.inl K)) σ := by
  simp only [Matrix.mulVec_apply_eq_sum, Dh]
  rw [sum_split (fun k : Sum Cell MIdx => Gmat eps (Sum.inl σ) k * x k)]
  have hz : (∑ b : MIdx, Gmat eps (Sum.inl σ) (Sum.inr b) * x (Sum.inr b)) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [show Gmat eps (Sum.inl σ) (Sum.inr b) = (0:ℝ) from rfl]
    ring
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [show Gmat eps (Sum.inl σ) (Sum.inl K) = eps K σ from rfl]

/-- G 的矩行读出：`(G x)_{inr j} = x_{inr j}`。 -/
theorem Gmat_apply_inr (eps : Cell → Face → ℝ) (x : Sum Cell MIdx → ℝ) (j : MIdx) :
    (Gmat eps *ᵥ x) (Sum.inr j) = x (Sum.inr j) := by
  simp only [Matrix.mulVec_apply_eq_sum]
  rw [sum_split (fun k : Sum Cell MIdx => Gmat eps (Sum.inr j) k * x k)]
  have hz : (∑ a : Cell, Gmat eps (Sum.inr j) (Sum.inl a) * x (Sum.inl a)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show Gmat eps (Sum.inr j) (Sum.inl a) = (0:ℝ) from rfl]
    ring
  rw [hz, zero_add]
  rw [Finset.sum_eq_single j]
  · show Gmat eps (Sum.inr j) (Sum.inr j) * x (Sum.inr j) = x (Sum.inr j)
    simp [Gmat]
  · intro k' _ hk'
    have hjk : ¬ (j = k') := fun e => hk' e.symm
    show Gmat eps (Sum.inr j) (Sum.inr k') * x (Sum.inr k') = 0
    simp [Gmat, hjk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **二次型读法**：`xᵀ A_h x = (G x)ᵀ W (G x)`（契约 `A_h = GᵀWG` 逐字）。 -/
theorem p2_qA_eq_zWz (eps : Cell → Face → ℝ)
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ) (x : Sum Cell MIdx → ℝ) :
    x ⬝ᵥ (Ah eps W *ᵥ x) = (Gmat eps *ᵥ x) ⬝ᵥ (W *ᵥ (Gmat eps *ᵥ x)) := by
  have h1 : Ah eps W *ᵥ x = (Gmat eps)ᵀ *ᵥ (W *ᵥ (Gmat eps *ᵥ x)) := by
    simp only [Ah]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, dotProduct_mulVec_transpose']

/-- 对称读法：W 对称 ⇒ A_h 的双线性型对称（契约「对称 = W 对称」）。 -/
theorem p2_Ah_sym (eps : Cell → Face → ℝ)
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (hWsym : ∀ i j : Sum Face MIdx, W i j = W j i)
    (x y : Sum Cell MIdx → ℝ) :
    x ⬝ᵥ (Ah eps W *ᵥ y) = y ⬝ᵥ (Ah eps W *ᵥ x) := by
  have hx : x ⬝ᵥ (Ah eps W *ᵥ y)
      = (Gmat eps *ᵥ x) ⬝ᵥ (W *ᵥ (Gmat eps *ᵥ y)) := by
    have h1 : Ah eps W *ᵥ y = (Gmat eps)ᵀ *ᵥ (W *ᵥ (Gmat eps *ᵥ y)) := by
      simp only [Ah]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, dotProduct_mulVec_transpose']
  have hy : y ⬝ᵥ (Ah eps W *ᵥ x)
      = (Gmat eps *ᵥ y) ⬝ᵥ (W *ᵥ (Gmat eps *ᵥ x)) := by
    have h1 : Ah eps W *ᵥ x = (Gmat eps)ᵀ *ᵥ (W *ᵥ (Gmat eps *ᵥ x)) := by
      simp only [Ah]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, dotProduct_mulVec_transpose']
  rw [hx, hy]
  exact (dot_mulVec_sym hWsym (Gmat eps *ᵥ x) (Gmat eps *ᵥ y)).trans
    (dotProduct_comm _ _)

/-- **W 半正定 ⇒ A_h 半正定**（契约「半正定 = W 半正定」）。 -/
theorem p2_psd (eps : Cell → Face → ℝ)
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (hWpsd : ∀ z : Sum Face MIdx → ℝ, 0 ≤ z ⬝ᵥ (W *ᵥ z))
    (x : Sum Cell MIdx → ℝ) : 0 ≤ x ⬝ᵥ (Ah eps W *ᵥ x) := by
  rw [p2_qA_eq_zWz]
  exact hWpsd _

/-- **W 分解半正定（r3g-2 特有）**：`W = W_int + W_∂`、两块各 ⪰0 ⇒ W ⪰0
（W_∂ ⪰0 是能量项级约束；M12 变异对象）。 -/
theorem p2_psd_decomp
    (W Wi Wb : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (hWadd : ∀ i j : Sum Face MIdx, W i j = Wi i j + Wb i j)
    (hWipos : ∀ z : Sum Face MIdx → ℝ, 0 ≤ z ⬝ᵥ (Wi *ᵥ z))
    (hWbpos : ∀ z : Sum Face MIdx → ℝ, 0 ≤ z ⬝ᵥ (Wb *ᵥ z))
    (z : Sum Face MIdx → ℝ) : 0 ≤ z ⬝ᵥ (W *ᵥ z) := by
  have hmul : W *ᵥ z = Wi *ᵥ z + Wb *ᵥ z := by
    funext i
    simp only [Matrix.mulVec_apply_eq_sum, Pi.add_apply]
    have h : ∀ j : Sum Face MIdx, W i j * z j = Wi i j * z j + Wb i j * z j := by
      intro j
      rw [hWadd i j]
      ring
    rw [Finset.sum_congr rfl fun j _ => h j]
    rw [Finset.sum_add_distrib]
  rw [hmul, dotProduct_add]
  exact add_nonneg (hWipos z) (hWbpos z)

/-- **联合稳定证书（r3g-2 特有）**：`W ⪰ t·W_0`、t>0、W_0 ≻ 0 ⇒ W ≻ 0
（W_∂⪰0 单独不给正定——正定由联合证书承担）。 -/
theorem p2_posdef_joint_cert
    (W W₀ : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ) (t : ℝ)
    (ht : 0 < t) (hcert : ∀ z : Sum Face MIdx → ℝ,
      t * (z ⬝ᵥ (W₀ *ᵥ z)) ≤ z ⬝ᵥ (W *ᵥ z))
    (hW0pd : ∀ z : Sum Face MIdx → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (W₀ *ᵥ z))
    (z : Sum Face MIdx → ℝ) (hz : z ≠ 0) : 0 < z ⬝ᵥ (W *ᵥ z) := by
  have h0 : 0 < t * (z ⬝ᵥ (W₀ *ᵥ z)) := mul_pos ht (hW0pd z hz)
  exact lt_of_lt_of_le h0 (hcert z)

/-- **ker A_h = ker G_h**（W ≻ 0 binder = SPD 口径；因子化是承重前提）。 -/
theorem p2_kerA_eq_kerG (eps : Cell → Face → ℝ)
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (hWpd : ∀ z : Sum Face MIdx → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (W *ᵥ z))
    (x : Sum Cell MIdx → ℝ) :
    x ⬝ᵥ (Ah eps W *ᵥ x) = 0 ↔ Gmat eps *ᵥ x = 0 := by
  constructor
  · intro h
    rw [p2_qA_eq_zWz] at h
    by_contra hnz
    have hpos : 0 < (Gmat eps *ᵥ x) ⬝ᵥ (W *ᵥ (Gmat eps *ᵥ x)) :=
      hWpd (Gmat eps *ᵥ x) hnz
    linarith
  · intro h
    rw [p2_qA_eq_zWz, h, Matrix.mulVec_zero, dotProduct_zero]

/-- G 的核刻画（一般网格）：`G x = 0 ↔ D_h(x∘inl) = 0 ∧ x∘inr = 0`。 -/
theorem p2_kerG_char (eps : Cell → Face → ℝ) (x : Sum Cell MIdx → ℝ) :
    Gmat eps *ᵥ x = 0 ↔
      (Dh eps (fun K : Cell => x (Sum.inl K)) = 0 ∧ ∀ j : MIdx, x (Sum.inr j) = 0) := by
  constructor
  · intro h
    constructor
    · funext σ
      rw [← Gmat_apply_inl eps x σ, h]
      simp only [Pi.zero_apply]
    · intro j
      rw [← Gmat_apply_inr eps x j, h]
      simp only [Pi.zero_apply]
  · intro ⟨hD, hm⟩
    funext i
    rcases i with σ | j
    · rw [Gmat_apply_inl eps x σ, hD]
      simp only [Pi.zero_apply]
    · rw [Gmat_apply_inr eps x j, hm j]
      simp only [Pi.zero_apply]

/-- **ker G = {(c, 0)}**（闭网格：FaceTwo + 连通 binder；周期/Neumann 口径的常数核）。 -/
theorem p2_kerG_eq_const (eps : Cell → Face → ℝ) (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (K0 : Cell) (x : Sum Cell MIdx → ℝ) :
    Gmat eps *ᵥ x = 0 ↔
      ∃ c : ℝ, x = Sum.elim (fun _ : Cell => c) (fun _ : MIdx => (0:ℝ)) := by
  constructor
  · intro h
    obtain ⟨hD, hm⟩ := (p2_kerG_char eps x).mp h
    refine ⟨x (Sum.inl K0), ?_⟩
    funext i
    rcases i with σ | j
    · show x (Sum.inl σ) = x (Sum.inl K0)
      exact kerD_imp_const eps (fun τ => Or.inl (hface τ)) hconn hD σ K0
    · show x (Sum.inr j) = 0
      exact hm j
  · rintro ⟨c, rfl⟩
    apply (p2_kerG_char eps _).mpr
    constructor
    · have hconst : ∀ K L : Cell, (fun _ : Cell => c) K = (fun _ : Cell => c) L :=
        fun K L => rfl
      exact (p2_kerD_eq_const eps hface hconn (fun _ : Cell => c)).mpr hconst
    · intro j
      rfl

/-- **Dirichlet 零核**：单侧边界面行 ⇒ ker G = 0（`ĝ − ū_K = 0` 齐次侧强制常数 = 0）。 -/
theorem p2_kerG_zero_dirichlet (eps : Cell → Face → ℝ)
    (hshape : FaceShape eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (hbd : ∃ (K : Cell) (σ : Face), eps K σ = -1 ∧ ∀ M : Cell, M ≠ K → eps M σ = 0)
    (x : Sum Cell MIdx → ℝ) : Gmat eps *ᵥ x = 0 → x = 0 := by
  intro h
  obtain ⟨hD, hm⟩ := (p2_kerG_char eps x).mp h
  obtain ⟨K, σ, hK, hrest⟩ := hbd
  have hsum : (∑ M : Cell, eps M σ * x (Sum.inl M)) = 0 := by
    have hthis := congrFun hD σ
    simpa only [Dh, Pi.zero_apply] using hthis
  have hone : (∑ M : Cell, eps M σ * x (Sum.inl M)) = - x (Sum.inl K) :=
    sum_one eps hK hrest _
  have hxK : x (Sum.inl K) = 0 := by
    rw [hone] at hsum
    linarith
  have hconst : ∀ L : Cell, x (Sum.inl L) = x (Sum.inl K) :=
    fun L => kerD_imp_const eps hshape hconn hD L K
  funext i
  rcases i with L | j
  · rw [hconst L, hxK]
    simp only [Pi.zero_apply]
  · exact hm j

/-- **P2 主链条：ker A_h = ker G_h = 常数**（周期/Neumann 口径；
binder：hWpd + hface + hconn + 胞基点 K0）。 -/
theorem p2_kernel_char (eps : Cell → Face → ℝ)
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (hWpd : ∀ z : Sum Face MIdx → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (W *ᵥ z))
    (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (K0 : Cell) (x : Sum Cell MIdx → ℝ) :
    x ⬝ᵥ (Ah eps W *ᵥ x) = 0 ↔
      ∃ c : ℝ, x = Sum.elim (fun _ : Cell => c) (fun _ : MIdx => (0:ℝ)) := by
  rw [p2_kerA_eq_kerG eps W hWpd]
  exact p2_kerG_eq_const eps hface hconn K0 x

/-- **Dirichlet SPD**（「Dirichlet…才谈 SPD」的口径：零核 ⇒ 严格正定）。 -/
theorem p2_dirichlet_spd (eps : Cell → Face → ℝ)
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (hWpd : ∀ z : Sum Face MIdx → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (W *ᵥ z))
    (hshape : FaceShape eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (hbd : ∃ (K : Cell) (σ : Face), eps K σ = -1 ∧ ∀ M : Cell, M ≠ K → eps M σ = 0)
    (x : Sum Cell MIdx → ℝ) : x ⬝ᵥ (Ah eps W *ᵥ x) = 0 → x = 0 := by
  intro h
  have hker : Gmat eps *ᵥ x = 0 := (p2_kerA_eq_kerG eps W hWpd x).mp h
  exact p2_kerG_zero_dirichlet eps hshape hconn hbd x hker

/-- **零均值商空间 SPD**（binder 同主链条）：mean(u) = 0 ∧ A_h x = 0 ⇒ x = 0。 -/
theorem p2_zero_mean_spd (eps : Cell → Face → ℝ)
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (hWpd : ∀ z : Sum Face MIdx → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (W *ᵥ z))
    (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (K0 : Cell) (x : Sum Cell MIdx → ℝ) (hmean : ∑ K : Cell, x (Sum.inl K) = 0)
    (hker : x ⬝ᵥ (Ah eps W *ᵥ x) = 0) : x = 0 := by
  have hG : Gmat eps *ᵥ x = 0 := (p2_kerA_eq_kerG eps W hWpd x).mp hker
  obtain ⟨c, hc⟩ := (p2_kerG_eq_const eps hface hconn K0 x).mp hG
  subst hc
  have hmean2 : (∑ K : Cell,
      Sum.elim (fun _ : Cell => c) (fun _ : MIdx => (0:ℝ)) (Sum.inl K))
      = ∑ K : Cell, c := Finset.sum_congr rfl fun K _ => rfl
  rw [hmean2] at hmean
  have hcard : (∑ K : Cell, c) = (Fintype.card Cell : ℝ) * c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hcard] at hmean
  have hcardpos : 0 < Fintype.card Cell := Fintype.card_pos_iff.mpr ⟨K0⟩
  have hc0 : c = 0 := by
    by_contra hcn
    have hne : (Fintype.card Cell : ℝ) * c ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hcardpos.ne') hcn
    exact hne hmean
  funext i
  rcases i with K | j
  · show Sum.elim (fun _ : Cell => c) (fun _ : MIdx => (0:ℝ)) (Sum.inl K) = 0
    simp [hc0]
  · show Sum.elim (fun _ : Cell => c) (fun _ : MIdx => (0:ℝ)) (Sum.inr j) = 0
    rfl

/-- **均匀稳定（广义特征值口径，禁裸欧氏 λ_min）**：
`W ⪰ t·W_0 ⇒ A_h ⪰ t·A_0`（binder `hstab`；c₀ = inf t* 于形状紧集是数值波对象）。 -/
theorem p2_stability_transfer
    (eps : Cell → Face → ℝ)
    (W W₀ : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ) (t : ℝ)
    (hstab : ∀ z : Sum Face MIdx → ℝ, t * (z ⬝ᵥ (W₀ *ᵥ z)) ≤ z ⬝ᵥ (W *ᵥ z))
    (x : Sum Cell MIdx → ℝ) :
    t * (x ⬝ᵥ (A0 eps W₀ *ᵥ x)) ≤ x ⬝ᵥ (Ah eps W *ᵥ x) := by
  have h0 : x ⬝ᵥ (A0 eps W₀ *ᵥ x)
      = (Gmat eps *ᵥ x) ⬝ᵥ (W₀ *ᵥ (Gmat eps *ᵥ x)) := by
    have h1 : A0 eps W₀ *ᵥ x = (Gmat eps)ᵀ *ᵥ (W₀ *ᵥ (Gmat eps *ᵥ x)) := by
      simp only [A0]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, dotProduct_mulVec_transpose']
  rw [h0, p2_qA_eq_zWz]
  exact hstab _

/-! ## 3. P3：复现（三分立；P3c-b 边界通量精确 = 本变体强制主张/死线） -/

variable {J : Type*} [Fintype J]

/-- 组合数据（p = Σ_j c_j p_j）：ĝ/u̅/m 同线性组合（RHS 对 p 线性是定义读法）。 -/
def gcomb (c : J → ℝ) (gs : J → Face → ℝ) : Face → ℝ :=
  fun σ : Face => ∑ j : J, c j * gs j σ

/-- 组合数据的胞平均。 -/
def ucomb (c : J → ℝ) (us : J → Cell → ℝ) : Cell → ℝ :=
  fun K : Cell => ∑ j : J, c j * us j K

/-- 组合数据的矩。 -/
def mcomb (c : J → ℝ) (ms : J → MIdx → ℝ) : MIdx → ℝ :=
  fun k : MIdx => ∑ j : J, c j * ms j k

/-- z 对组合数据线性：`z(comb) = Σ_j c_j·z_j`。 -/
theorem zOf_comb (eps : Cell → Face → ℝ) (c : J → ℝ)
    (gs : J → Face → ℝ) (us : J → Cell → ℝ) (ms : J → MIdx → ℝ) :
    zOf eps (gcomb c gs) (ucomb c us) (mcomb c ms)
      = fun i : Sum Face MIdx => ∑ j : J, c j * zOf eps (gs j) (us j) (ms j) i := by
  funext i
  rcases i with σ | k
  · show Dh eps (ucomb c us) σ + gcomb c gs σ
      = ∑ j : J, c j * (Dh eps (us j) σ + gs j σ)
    have hD : Dh eps (ucomb c us) σ = ∑ j : J, c j * Dh eps (us j) σ := by
      simp only [Dh, ucomb]
      have h1 : (∑ K : Cell, eps K σ * ∑ j : J, c j * us j K)
          = ∑ K : Cell, ∑ j : J, eps K σ * (c j * us j K) :=
        Finset.sum_congr rfl fun K _ => Finset.mul_sum _ _ _
      have h2 : (∑ K : Cell, ∑ j : J, eps K σ * (c j * us j K))
          = ∑ j : J, ∑ K : Cell, eps K σ * (c j * us j K) := Finset.sum_comm
      rw [h1, h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      show (∑ K : Cell, eps K σ * (c j * us j K)) = c j * ∑ K : Cell, eps K σ * us j K
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      ring
    rw [hD]
    have hsum : (∑ j : J, c j * Dh eps (us j) σ) + gcomb c gs σ
        = ∑ j : J, c j * (Dh eps (us j) σ + gs j σ) := by
      simp only [gcomb]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add]
    rw [hsum]
  · show mcomb c ms k = ∑ j : J, c j * ms j k
    rfl

/-- 点积对双侧求和组合的展开（P3a 的代数核心）。 -/
theorem dot_sum_both (c d : J → ℝ) (us vs : J → Sum Face MIdx → ℝ) :
    (fun i : Sum Face MIdx => ∑ j : J, c j * us j i)
      ⬝ᵥ (fun i : Sum Face MIdx => ∑ l : J, d l * vs l i)
      = ∑ j : J, ∑ l : J, c j * d l * (us j ⬝ᵥ vs l) := by
  simp only [dotProduct]
  have h1 : (∑ i : Sum Face MIdx,
        (∑ j : J, c j * us j i) * (∑ l : J, d l * vs l i))
      = ∑ i : Sum Face MIdx, ∑ j : J, ∑ l : J,
          (c j * us j i) * (d l * vs l i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have h2 : (∑ i : Sum Face MIdx, ∑ j : J, ∑ l : J,
        (c j * us j i) * (d l * vs l i))
      = ∑ j : J, ∑ l : J, ∑ i : Sum Face MIdx,
          (c j * us j i) * (d l * vs l i) :=
    calc (∑ i : Sum Face MIdx, ∑ j : J, ∑ l : J, (c j * us j i) * (d l * vs l i))
        = (∑ j : J, ∑ i : Sum Face MIdx, ∑ l : J, (c j * us j i) * (d l * vs l i)) :=
          Finset.sum_comm ..
      _ = (∑ j : J, ∑ l : J, ∑ i : Sum Face MIdx, (c j * us j i) * (d l * vs l i)) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm ..
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  have hterm : ∀ i : Sum Face MIdx,
      (c j * us j i) * (d l * vs l i) = (c j * d l) * (us j i * vs l i) := by
    intro i
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  exact (Finset.mul_sum _ _ _).symm

/-- mulVec 对求和组合的线性。 -/
theorem mulVec_sum_pointwise {n : Type*} [Fintype n]
    (W : Matrix n (Sum Face MIdx) ℝ) (d : J → ℝ) (vs : J → Sum Face MIdx → ℝ) :
    W *ᵥ (fun i : Sum Face MIdx => ∑ l : J, d l * vs l i)
      = fun k : n => ∑ l : J, d l * (W *ᵥ vs l) k := by
  funext k
  simp only [Matrix.mulVec_apply_eq_sum]
  have h1 : (∑ i : Sum Face MIdx, W k i * ∑ l : J, d l * vs l i)
      = ∑ i : Sum Face MIdx, ∑ l : J, W k i * (d l * vs l i) :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have h2 : (∑ i : Sum Face MIdx, ∑ l : J, W k i * (d l * vs l i))
      = ∑ l : J, ∑ i : Sum Face MIdx, W k i * (d l * vs l i) := Finset.sum_comm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **F̂ 对组合数据线性**：`F̂(Σ c_j·data_j) = Σ c_j·F̂(data_j)`。 -/
theorem fhat_comb
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ) (c : J → ℝ)
    (gs : J → Face → ℝ) (us : J → Cell → ℝ) (ms : J → MIdx → ℝ) :
    fhat W eps (gcomb c gs) (ucomb c us) (mcomb c ms)
      = fun σ : Face => ∑ j : J, c j * fhat W eps (gs j) (us j) (ms j) σ := by
  funext σ
  have hz := zOf_comb eps c gs us ms
  rw [← p1_fhat_explicit W eps (gcomb c gs) (ucomb c us) (mcomb c ms)]
  rw [hz]
  simp only [fhatZ]
  have h1 : (∑ i : Sum Face MIdx,
        W (Sum.inl σ) i * ∑ j : J, c j * zOf eps (gs j) (us j) (ms j) i)
      = ∑ i : Sum Face MIdx, ∑ j : J,
          W (Sum.inl σ) i * (c j * zOf eps (gs j) (us j) (ms j) i) :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have h2 : (∑ i : Sum Face MIdx, ∑ j : J,
        W (Sum.inl σ) i * (c j * zOf eps (gs j) (us j) (ms j) i))
      = ∑ j : J, ∑ i : Sum Face MIdx,
          W (Sum.inl σ) i * (c j * zOf eps (gs j) (us j) (ms j) i) := Finset.sum_comm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← p1_fhat_explicit W eps (gs j) (us j) (ms j)]
  show (∑ i : Sum Face MIdx, W (Sum.inl σ) i * (c j * zOf eps (gs j) (us j) (ms j) i))
    = c j * fhatZ W (zOf eps (gs j) (us j) (ms j)) σ
  rw [show fhatZ W (zOf eps (gs j) (us j) (ms j)) σ
      = ∑ i : Sum Face MIdx, W (Sum.inl σ) i * zOf eps (gs j) (us j) (ms j) i from rfl]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **D_hᵀ 对组合数据线性**：`r(Σ c_j·data_j) = Σ c_j·r(data_j)`。 -/
theorem DT_sum (eps : Cell → Face → ℝ) (c : J → ℝ) (fs : J → Face → ℝ) :
    DT eps (fun σ : Face => ∑ j : J, c j * fs j σ)
      = fun K : Cell => ∑ j : J, c j * DT eps (fs j) K := by
  funext K
  simp only [DT]
  have h1 : (∑ σ : Face, eps K σ * ∑ j : J, c j * fs j σ)
      = ∑ σ : Face, ∑ j : J, eps K σ * (c j * fs j σ) :=
    Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
  have h2 : (∑ σ : Face, ∑ j : J, eps K σ * (c j * fs j σ))
      = ∑ j : J, ∑ σ : Face, eps K σ * (c j * fs j σ) := Finset.sum_comm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (∑ σ : Face, eps K σ * (c j * fs j σ)) = c j * ∑ σ : Face, eps K σ * fs j σ
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- **P3a 能量精确（强制 R_a，含边界份额）**：基上行精确 ⇒ 任意组合 p,q 能量精确
（`a(p,q) = Σ c_j d_l a(p_j,p_l)`）。 -/
theorem p3a_energy_exact
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ)
    (gs : J → Face → ℝ) (us : J → Cell → ℝ) (ms : J → MIdx → ℝ)
    (aform : J → J → ℝ)
    (hRa : ∀ j l : J, zOf eps (gs j) (us j) (ms j) ⬝ᵥ (W *ᵥ zOf eps (gs l) (us l) (ms l))
      = aform j l)
    (c d : J → ℝ) :
    zOf eps (gcomb c gs) (ucomb c us) (mcomb c ms)
        ⬝ᵥ (W *ᵥ zOf eps (gcomb d gs) (ucomb d us) (mcomb d ms))
      = ∑ j : J, ∑ l : J, c j * d l * aform j l := by
  rw [zOf_comb eps c gs us ms, zOf_comb eps d gs us ms]
  have hmul : W *ᵥ (fun i : Sum Face MIdx => ∑ l : J, d l * zOf eps (gs l) (us l) (ms l) i)
      = fun k : Sum Face MIdx => ∑ l : J, d l * (W *ᵥ zOf eps (gs l) (us l) (ms l)) k :=
    mulVec_sum_pointwise W d _
  rw [hmul, dot_sum_both]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
    rw [hRa j l]

/-- **P3b 残差平衡（强制 R_b）**：基上行精确 ⇒ 组合残差 = 荷载组合。 -/
theorem p3b_residual_exact
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ)
    (gs : J → Face → ℝ) (us : J → Cell → ℝ) (ms : J → MIdx → ℝ)
    (load : J → Cell → ℝ)
    (hRb : ∀ j : J, rasm W eps (gs j) (us j) (ms j) = load j)
    (c : J → ℝ) :
    rasm W eps (gcomb c gs) (ucomb c us) (mcomb c ms)
      = fun K : Cell => ∑ j : J, c j * load j K := by
  rw [p1_r_eq_DT_fhat W eps (gcomb c gs) (ucomb c us) (mcomb c ms)]
  simp only [rvec]
  rw [fhat_comb]
  rw [DT_sum]
  funext K
  refine Finset.sum_congr rfl fun j _ => ?_
  show c j * rvec W eps (gs j) (us j) (ms j) K = c j * load j K
  rw [show rvec W eps (gs j) (us j) (ms j) K = rasm W eps (gs j) (us j) (ms j) K from
    (p1_r_eq_DT_fhat W eps (gs j) (us j) (ms j)).symm]
  rw [congrFun (hRb j) K]

/-- **P3c-b 边界通量精确（强制主张，本变体死线）**：基上行精确 ⇒ 一切组合
`F̂_σ(z_p) = ∫_σ λ∇p·n` 于边界面（逐面可红；R_c^∂ 可行性 = Farkas 死线属数值波）。 -/
theorem p3c_b_boundary_flux_exact
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ)
    (gs : J → Face → ℝ) (us : J → Cell → ℝ) (ms : J → MIdx → ℝ)
    (fluxB : J → Face → ℝ)
    (hRc : ∀ j : J, ∀ σ : Face, IsBd eps σ →
      fhat W eps (gs j) (us j) (ms j) σ = fluxB j σ)
    (c : J → ℝ) (σ : Face) (hσ : IsBd eps σ) :
    fhat W eps (gcomb c gs) (ucomb c us) (mcomb c ms) σ
      = ∑ j : J, c j * fluxB j σ := by
  rw [fhat_comb]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hRc j σ hσ]

/-- **复现定理（三分立合取）**：R_a + R_b + R_c^∂ 行组精确 ⇒ 组合 p 的
能量/残差/边界通量三线同时精确（可逆性 binder `hinj` 由数值波唯一性检验承担）。 -/
theorem p3_reproduction
    (W : Matrix (Sum Face MIdx) (Sum Face MIdx) ℝ)
    (eps : Cell → Face → ℝ)
    (gs : J → Face → ℝ) (us : J → Cell → ℝ) (ms : J → MIdx → ℝ)
    (aform : J → J → ℝ) (load : J → Cell → ℝ) (fluxB : J → Face → ℝ)
    (hRa : ∀ j l : J, zOf eps (gs j) (us j) (ms j) ⬝ᵥ (W *ᵥ zOf eps (gs l) (us l) (ms l))
      = aform j l)
    (hRb : ∀ j : J, rasm W eps (gs j) (us j) (ms j) = load j)
    (hRc : ∀ j : J, ∀ σ : Face, IsBd eps σ →
      fhat W eps (gs j) (us j) (ms j) σ = fluxB j σ)
    (c d : J → ℝ) :
    (zOf eps (gcomb c gs) (ucomb c us) (mcomb c ms)
        ⬝ᵥ (W *ᵥ zOf eps (gcomb d gs) (ucomb d us) (mcomb d ms))
        = ∑ j : J, ∑ l : J, c j * d l * aform j l)
      ∧ (rasm W eps (gcomb c gs) (ucomb c us) (mcomb c ms)
        = fun K : Cell => ∑ j : J, c j * load j K)
      ∧ ∀ σ : Face, IsBd eps σ →
        fhat W eps (gcomb c gs) (ucomb c us) (mcomb c ms) σ
          = ∑ j : J, c j * fluxB j σ := by
  refine ⟨?_, ?_, ?_⟩
  · exact p3a_energy_exact W eps gs us ms aform hRa c d
  · exact p3b_residual_exact W eps gs us ms load hRb c
  · intro σ hσ
    exact p3c_b_boundary_flux_exact W eps gs us ms fluxB hRc c σ hσ

/-! ## 4. P4：零手调参数（两阶段凸规划的唯一性；W_0^∂ 单侧定标是几何定义） -/

/-- 加权最小范数目标 `q(γ) = γᵀ W γ`（阶段二目标的抽象化；W 为规范权重，正定是 binder）。 -/
def qobj {Idx : Type*} [Fintype Idx] (W : Matrix Idx Idx ℝ) (γ : Idx → ℝ) : ℝ :=
  γ ⬝ᵥ (W *ᵥ γ)

/-- q 的加法展开（双线性，无需 W 对称）。 -/
theorem qobj_add {Idx : Type*} [Fintype Idx] (W : Matrix Idx Idx ℝ) (γ1 γ2 : Idx → ℝ) :
    qobj W (γ1 + γ2) = qobj W γ1 + qobj W γ2
      + (γ1 ⬝ᵥ (W *ᵥ γ2)) + (γ2 ⬝ᵥ (W *ᵥ γ1)) := by
  simp only [qobj]
  rw [Matrix.mulVec_add, dotProduct_add, dotProduct_add_left, dotProduct_add_left]
  abel

/-- 逐点缩放抽出。 -/
theorem mulVec_pointwise_scale {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (s : ℝ) (v : n → ℝ) :
    M *ᵥ (fun i : n => s * v i) = fun k : m => s * ((M *ᵥ v) k) := by
  funext k
  simp only [Matrix.mulVec_apply, dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- 点积右侧逐点缩放抽出。 -/
theorem dotProduct_scale_right' {n : Type*} [Fintype n] (u v : n → ℝ) (s : ℝ) :
    u ⬝ᵥ (fun i : n => s * v i) = s * (u ⬝ᵥ v) := by
  simp only [dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- 点积左侧逐点缩放抽出。 -/
theorem dotProduct_scale_left' {n : Type*} [Fintype n] (u v : n → ℝ) (s : ℝ) :
    (fun i : n => s * u i) ⬝ᵥ v = s * (u ⬝ᵥ v) := by
  simp only [dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- q 的逐点缩放抽出：`q(fun i => s * v i) = s * s * q v`（s 作原子，无域运算）。 -/
theorem qobj_scale2 {Idx : Type*} [Fintype Idx] (W : Matrix Idx Idx ℝ) (s : ℝ) (v : Idx → ℝ) :
    qobj W (fun i : Idx => s * v i) = s * s * qobj W v := by
  simp only [qobj]
  have hm : W *ᵥ (fun i : Idx => s * v i) = fun i : Idx => s * ((W *ᵥ v) i) :=
    mulVec_pointwise_scale W s v
  rw [hm]
  have hterm : ∀ i : Idx, (s * v i) * (s * ((W *ᵥ v) i))
      = (s * s) * (v i * ((W *ᵥ v) i)) := fun i => by ring
  simp only [dotProduct]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [← Finset.mul_sum]

/-- 沿方向 v 的直线展开（仿射可行集上的二次行为）。 -/
theorem qobj_line_expand {Idx : Type*} [Fintype Idx] (W : Matrix Idx Idx ℝ)
    (γ v : Idx → ℝ) (s : ℝ) :
    qobj W (γ + fun i : Idx => s * v i)
      = qobj W γ + s * ((γ ⬝ᵥ (W *ᵥ v)) + (v ⬝ᵥ (W *ᵥ γ))) + s * s * qobj W v := by
  rw [qobj_add W γ (fun i : Idx => s * v i)]
  rw [qobj_scale2 W s v]
  rw [show γ ⬝ᵥ (W *ᵥ (fun i : Idx => s * v i)) = s * (γ ⬝ᵥ (W *ᵥ v)) by
    rw [mulVec_pointwise_scale W s v, dotProduct_scale_right']]
  rw [show (fun i : Idx => s * v i) ⬝ᵥ (W *ᵥ γ) = s * (v ⬝ᵥ (W *ᵥ γ)) by
    rw [dotProduct_scale_left']]
  ring

/-- 仿射可行集 `S = {γ | M γ = b}` 对逐点直线封闭（线性等式组）。 -/
theorem p4_affine_line_feasible {Idx m : Type*} [Fintype Idx] [Fintype m]
    (M : Matrix m Idx ℝ) (b : m → ℝ) (γ1 γ2 : Idx → ℝ)
    (h1 : M *ᵥ γ1 = b) (h2 : M *ᵥ γ2 = b) (s : ℝ) :
    M *ᵥ (γ1 + fun i : Idx => s * (γ2 i - γ1 i)) = b := by
  rw [Matrix.mulVec_add, h1]
  have hm : M *ᵥ (fun i : Idx => s * (γ2 i - γ1 i))
      = fun k : m => s * ((M *ᵥ γ2) k - (M *ᵥ γ1) k) := by
    rw [mulVec_pointwise_scale M s (fun i : Idx => γ2 i - γ1 i)]
    rw [show M *ᵥ (fun i : Idx => γ2 i - γ1 i)
        = fun k : m => (M *ᵥ γ2) k - (M *ᵥ γ1) k by
      funext k
      simp only [Matrix.mulVec_apply_eq_sum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring]
  rw [hm, h1, h2]
  funext k
  simp

/-- **P4 主定理：加权最小范数解唯一**（W.PosDef 严格凸 + 可行集仿射）
⇒ 阶段二 `argmin ‖(W_0^∂)^{-1/2}(W_∂−W_0^∂)(W_0^∂)^{-1/2}‖_F²` 唯一、无手调参数；
若验证逼出常数 ⇒ P4≠∅ 复审（F7）。 -/
theorem p4_least_norm_unique {Idx : Type*} [Fintype Idx]
    (W : Matrix Idx Idx ℝ) (hW : W.PosDef) {m : Type*} [Fintype m]
    (M : Matrix m Idx ℝ) (b : m → ℝ) (γ1 γ2 : Idx → ℝ)
    (hfeas1 : M *ᵥ γ1 = b) (hfeas2 : M *ᵥ γ2 = b)
    (hmin1 : ∀ γ : Idx → ℝ, M *ᵥ γ = b → qobj W γ1 ≤ qobj W γ)
    (hmin2 : ∀ γ : Idx → ℝ, M *ᵥ γ = b → qobj W γ2 ≤ qobj W γ) :
    γ1 = γ2 := by
  by_contra hne
  set v : Idx → ℝ := fun i => γ2 i - γ1 i
  have hvne : v ≠ 0 := by
    intro h0
    apply hne
    funext i
    have := congrFun h0 i
    simp only [Pi.zero_apply] at this
    linarith
  have hpos : 0 < qobj W v := by
    simpa [qobj] using hW.dotProduct_mulVec_pos (x := v) hvne
  have hL1 : γ1 + (fun i : Idx => (1:ℝ) * v i) = γ2 := by
    funext i
    show γ1 i + (1:ℝ) * v i = γ2 i
    simp only [v]
    ring
  have heq : qobj W γ1 = qobj W γ2 := le_antisymm (hmin1 γ2 hfeas2) (hmin2 γ1 hfeas1)
  have hex1 := qobj_line_expand W γ1 v 1
  rw [hL1] at hex1
  simp only [one_mul] at hex1
  have hcross : (γ1 ⬝ᵥ (W *ᵥ v)) + (v ⬝ᵥ (W *ᵥ γ1)) = - qobj W v := by
    linarith
  have hfeas_half : M *ᵥ (γ1 + fun i : Idx => (2:ℝ)⁻¹ * v i) = b :=
    p4_affine_line_feasible M b γ1 γ2 hfeas1 hfeas2 (2:ℝ)⁻¹
  have hex2 := qobj_line_expand W γ1 v (2:ℝ)⁻¹
  have hge : qobj W γ1 ≤ qobj W (γ1 + fun i : Idx => (2:ℝ)⁻¹ * v i) :=
    hmin1 _ hfeas_half
  rw [hex2] at hge
  rw [hcross] at hge
  have hcleared : (4:ℝ) * ((2:ℝ)⁻¹ * - qobj W v
      + ((2:ℝ)⁻¹ * (2:ℝ)⁻¹) * qobj W v) = - qobj W v := by
    field_simp [show (2:ℝ) ≠ 0 by norm_num] <;> ring
  have hnonneg : (0:ℝ) ≤ (4:ℝ)
      * ((2:ℝ)⁻¹ * - qobj W v + ((2:ℝ)⁻¹ * (2:ℝ)⁻¹) * qobj W v) := by
    have h4 : (0:ℝ) ≤ (4:ℝ) := by norm_num
    exact mul_nonneg h4 (by linarith)
  rw [hcleared] at hnonneg
  linarith

/-- **P4 阶段二唯一性（r3g-2 边界先行程序）**：边界能量项 W_∂ 的阶段二目标
严格凸（权重 PosDef）+ 行组可行集仿射 ⇒ 唯一解（零手调参数的结构保证）。 -/
theorem p4_stage2_unique {Idx : Type*} [Fintype Idx]
    (Wq : Matrix Idx Idx ℝ) (hWq : Wq.PosDef) {m : Type*} [Fintype m]
    (M : Matrix m Idx ℝ) (b : m → ℝ) (w1 w2 : Idx → ℝ)
    (hfeas1 : M *ᵥ w1 = b) (hfeas2 : M *ᵥ w2 = b)
    (hmin1 : ∀ w : Idx → ℝ, M *ᵥ w = b → qobj Wq w1 ≤ qobj Wq w)
    (hmin2 : ∀ w : Idx → ℝ, M *ᵥ w = b → qobj Wq w2 ≤ qobj Wq w) :
    w1 = w2 :=
  p4_least_norm_unique Wq hWq M b w1 w2 hfeas1 hfeas2 hmin1 hmin2

/-! ## 5. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeR3G2.p1_z_eq_Gh
#print axioms ProbeR3G2.p1_fhatZ_single_value
#print axioms ProbeR3G2.p1_fhat_explicit
#print axioms ProbeR3G2.p1_phi_face
#print axioms ProbeR3G2.p1_fhat_single_value
#print axioms ProbeR3G2.p1_r_eq_DT_fhat
#print axioms ProbeR3G2.p1_r_eq_GhT_phi
#print axioms ProbeR3G2.p1_fhat_depends_on_z
#print axioms ProbeR3G2.p1_energy_depends_on_z
#print axioms ProbeR3G2.p1_resid_erase
#print axioms ProbeR3G2.p1_two_end_antisym
#print axioms ProbeR3G2.p1_two_end_sum_zero
#print axioms ProbeR3G2.p1_boundary_single_sided
#print axioms ProbeR3G2.p1_sum_resid
#print axioms ProbeR3G2.p1_conservation
#print axioms ProbeR3G2.p1_grad_z
#print axioms ProbeR3G2.p1_grad_E
#print axioms ProbeR3G2.p1_grad_m
#print axioms ProbeR3G2.p1_grad_unique
#print axioms ProbeR3G2.p1_energy_pairing
#print axioms ProbeR3G2.p2_qA_eq_zWz
#print axioms ProbeR3G2.p2_Ah_sym
#print axioms ProbeR3G2.p2_psd
#print axioms ProbeR3G2.p2_psd_decomp
#print axioms ProbeR3G2.p2_posdef_joint_cert
#print axioms ProbeR3G2.p2_kerA_eq_kerG
#print axioms ProbeR3G2.p2_kerG_char
#print axioms ProbeR3G2.p2_kerG_eq_const
#print axioms ProbeR3G2.p2_kerG_zero_dirichlet
#print axioms ProbeR3G2.p2_kernel_char
#print axioms ProbeR3G2.p2_dirichlet_spd
#print axioms ProbeR3G2.p2_zero_mean_spd
#print axioms ProbeR3G2.p2_stability_transfer
#print axioms ProbeR3G2.zOf_comb
#print axioms ProbeR3G2.dot_sum_both
#print axioms ProbeR3G2.mulVec_sum_pointwise
#print axioms ProbeR3G2.fhat_comb
#print axioms ProbeR3G2.DT_sum
#print axioms ProbeR3G2.p3a_energy_exact
#print axioms ProbeR3G2.p3b_residual_exact
#print axioms ProbeR3G2.p3c_b_boundary_flux_exact
#print axioms ProbeR3G2.p3_reproduction
#print axioms ProbeR3G2.p4_least_norm_unique
#print axioms ProbeR3G2.p4_stage2_unique

end ProbeR3G2

/-!
## 6. 变异测试记录（规则 8：断言必须能变红，且指对位置）

**常数变异（计划）**：`Ez` 的 `(2:ℝ)⁻¹`（E = ½ zᵀWz 的 1/2）→ `(3:ℝ)⁻¹` ⇒
`half_shift`、`p1_grad_z`、`p1_grad_E`、`p1_grad_m`、`p1_energy_pairing` 变红
（一阶展开的 2·(1/2) 归一与配对 ½ z⬝ᵥφ 同时失效，指对位置 = Ez 的能量定标常数）。
结果见 mutation-test.log。
-/
