import Mathlib

open scoped Matrix

/-!
# probe/energy/fe-2/probe.lean —— 5×5 通量系数几何规则化（P1–P4，契约口径）

候选规格 `probe/energy/fe-2/spec.md`。契约口径（全程一致，**禁用「F = ∂E/∂u」**）：
**z = G_h u**（有向面变量）· **φ = ∂E/∂z**（面共轭，本候选 `φ := −F̂`）·
**r = ∇_u E = G_hᵀ φ**（单元残差）·
**P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂**（面局部单值、两端反号、边界面单侧项）——
链式法则本身不给出这个分解。
SPD 口径：A_h = G_hᵀ W_h G_h；对称 = W_h 对称，半正定 = W_h 半正定；
严格正定须核刻画 ker A_h = ker G_h = 常数（周期/Neumann = PSD + 常数核；
Dirichlet/零均值商空间上才谈 SPD）。均匀稳定 = 对参考离散 Gram 的广义特征值下界，
禁拿裸欧氏 λ_min 代替。

## 数学论证（规则 1：先脱离 Lean 写清，再形式化；与 spec mathSketch 衔接）

**离散对象（一般有限网格：胞 `Cell`、面 `Face`、关联符号 `ε_{Kσ} ∈ {−1,0,+1}`）。**
`(D_h u)_σ = Σ_K ε_{Kσ}ū_K`（面跳跃行）；`G_h := −D_h`、`z = G_h u`；
`(D_hᵀ f)_K = Σ_σ ε_{Kσ}f_σ`（incidence 转置）。fe-2 的系数 `γ_σ(K')`
（= Γ(局部几何,Λ) 的求值——规则化 = 它是几何显式函数，良定性属数值波 F1）
构成面 stencil 行：**显式构造** `F̂_σ(ū) = Σ_{K'∈S_σ} γ_{K'}(σ) ū_{K'}`
（每面一个数、单值、线性、只依赖 stencil 胞 S_σ）。装配矩阵
`A_{KK'} = Σ_σ ε_{Kσ}γ_{K'}(σ)`（spec 主公式），`r := (A ū)_K = Σ_{K'}A_{KK'}ū_{K'}`
（= spec 逐胞方程 `Σ_{σ∈∂K} ε_{Kσ}F_σ`）。

**P1（incidence 分解，结构恒等式，先做）。**
① `r = D_hᵀ F̂`（`p1_r_eq_DhT_fhat`）：交换求和序 `Σ_{K'}Σ_σ ε_{Kσ}γ_{K'}ū_{K'} =
Σ_σ ε_{Kσ}Σ_{K'}γ_{K'}ū_{K'}`——装配残差逐面单值分解；这是装配结构的恒等式，
链式法则不给这个。② 两端反号：面 σ 的贡献 `ε_{Kσ}F̂_σ` 以 `+F̂_σ/−F̂_σ` 进 K|L
两端（同一数两端共享，`p1_two_end_antisym`/`p1_two_end_sum_zero`）；边界面单侧项
只进一胞（`p1_boundary_single_sided`）；面局部单值（`p1_fhat_local`：只依赖 stencil 胞）。
③ 链式法则层：`φ := −F̂` ⇒ `r = G_hᵀ φ`（`p1_r_eq_GhT_phi`，G_h = −D_h 两处负号相消）；
配对恒等式 `E = ½ ūᵀA ū = ½ z ⬝ᵥ φ`（`p1_energy_pairing`，零假设——逐项：
`uᵀAu = uᵀD_hᵀF̂ = (D_hu)ᵀF̂ = −zᵀF̂ = zᵀφ`）。因子化情形（F̂ = Wz）此式还原
`φ = Wz = ∂E/∂z`；一般 5×5 stencil 的 F̂ 不是 z 的函数（spec 面-面交叉项），
配对式是契约「φ = ∂E/∂z」在本候选的正确读法。④「对称即势」：A = Aᵀ
（F2 承重约束，binder `hsym`）⇒ 一阶展开 `E(u+w) = E(u) + 〈r,w〉 + E(w)`
（`p1_grad_E`）且梯度唯一（`p1_grad_unique`）⇒ `r = ∇_u E`。对称不是链式法则免费的。

**P2（核刻画，binder 显式）。** 守恒行 `hcons : Σ_{K'}γ_{K'}(σ) = 0`（p≡1 约束行）
⇒ `F̂(1) = 0` ⇒ `A·1 = 0`（`p2_const_in_kerA`，常数在核——构造级）。
但 **hcons 单独不够**（`p2_hcons_alone_not_sufficient`：γ≡0 满足 hcons 而核是全空间
——正性必须来自别处）。ker A_h = ker G_h 须契约 SPD 口径的 W 因子化
（binder `hfact : F̂ = W(D_hu)` + `hWpd : W ≻ 0`）：`uᵀAu = (D_hu)ᵀW(D_hu) = 0
↔ D_hu = 0`（`p2_kerA_eq_kerG`）。**因子化恰是承重前提**：最小范数规则给出的
5×5 Γ 是否满足 `Γ = W∘G_h`（从而 A = G_hᵀW_hG_h）是 F3 雾区
（spec：「最小范数规则不自动保 SPD」），本探针不证、如实标注 binder。
ker G_h = 常数 = 跳跃映射的拓扑事实（FaceTwo + 连通 binder，`p2_kerD_eq_const`）；
合成 `p2_kernel_char`；零均值商空间 SPD（`p2_zero_mean_spd`）；周期/Neumann 口径 =
PSD + 常数核（不写 SPD，`p2_psd` + `p2_kernel_char`）。均匀稳定 = 广义特征值转移
`W ⪰ c·W_ref ⇒ A_h ⪰ c·A_ref`（`p2_stability_transfer`，禁裸欧氏 λ_min）。

**P3（复现；约束行 1–6 直接编码）。** P₂ 基 `p = (1,x,y,x²,xy,y²)` 的胞平均
`ū_{K'}(p_j)`（纯几何）与 RHS `b_j = −∫_σ Λ∇p_j·n ds` 构成约束行 `M_σ γ_σ = b_σ`。
通量对数据线性 ⇒ 基上成立 ⇒ 一切 `p = Σ_j c_j p_j ∈ P₂` 成立
（`p3_p2_flux_exact`：`F_σ(ū_p) = Σ_j c_j b_j = −∫_σ Λ∇p·n ds`——
RHS 对 p 线性是定义读法）。**p≡1 行就是守恒行**（`p3_p1_row_is_conservation`：
ū(1) = 1、b(1) = −∫Λ∇1·n = 0 ⇒ Σγ = 0），把 P3 与 P2 的 A·1 = 0 接通。
变系数 Λ/界面非对齐是雾区（cell 平均不含 Λ∇p 信息，spec consistency 同判）；
P₃+ 复现不在承诺内。

**P4（零手调参数；最小范数截面唯一）。** `q(γ) = γᵀWγ` 严格凸（W.PosDef binder）
+ 可行集 `{Mγ = b}` 仿射（线性等式组）⇒ 加权最小范数解**唯一**
（`p4_least_norm_unique`）——γ = Γ(geom,Λ) 是单值截面、伪逆无参数；
若 SPD 红灯逼出 Tikhonov α 则 α 入表、F4 复审（spec P4）。

## binder 账本（规则 5；binder 即条件定理，不许当无条件 pass）
`hcons`（守恒行 Σγ = 0，构造满足）· `hsym`（A 对称 = F2 承重约束，雾区①）·
`hfact` + `hWpd`（A = G_hᵀW_hG_h 因子化 + W ≻ 0 = SPD 口径，F3 主战场）·
`hface`/`hconn`（FaceTwo + 面邻接连通）· `hrow`（P₂ 约束行 M_σγ_σ = b_σ）·
`hW`（P4 权重正定）。均严格弱于各自结论。
不证（如实标注）：①纯局部 Γ 对一般网格的对称良定性（spec 预期死法①）；
②最小范数 Γ 的 W 因子化 / 核维数 = 1（F3）；③连续 Λ / 界面非对齐；
④扰动轨收敛半径 ε₀。
变异测试（规则 8）：Eu 的 1/2 常数 → 1/3 ⇒ p1_grad_E、p1_energy_pairing 变红，
见 mutation-test.log。
-/

namespace ProbeFe2

/-! ## 0. 网格数据、装配与显式面通量（契约 z/G_h/φ/r/D_h 全在此钉死） -/

variable {Cell Face : Type*} [Fintype Cell] [Fintype Face]
  [DecidableEq Cell] [DecidableEq Face]

/-- 面关联符号 ε_{Kσ}；`(D_h u)_σ = Σ_K ε_{Kσ} ū_K`（面跳跃行，D_h）。 -/
def Dh (eps : Cell → Face → ℝ) (u : Cell → ℝ) : Face → ℝ :=
  fun σ => ∑ K : Cell, eps K σ * u K

/-- incidence 转置 `(D_hᵀ f)_K = Σ_σ ε_{Kσ} f_σ`（面通量 → 单元残差）。 -/
def DT (eps : Cell → Face → ℝ) (f : Face → ℝ) : Cell → ℝ :=
  fun K => ∑ σ : Face, eps K σ * f σ

/-- 梯度算子 `G_h := −D_h`。 -/
def Gh (eps : Cell → Face → ℝ) (u : Cell → ℝ) : Face → ℝ := fun σ => - Dh eps u σ

/-- 有向面变量 `z = G_h u`（契约）。 -/
def z (eps : Cell → Face → ℝ) (u : Cell → ℝ) : Face → ℝ := Gh eps u

/-- **显式构造的面通量** `F̂_σ(ū) = Σ_{K'} γ_{K'}(σ) ū_{K'}`
（fe-2 主公式：每面一个数、单值、线性；γ = Γ(局部几何,Λ) 的求值）。 -/
def fhat (gam : Face → Cell → ℝ) (u : Cell → ℝ) : Face → ℝ :=
  fun σ => ∑ K : Cell, gam σ K * u K

/-- 面共轭 `φ := −F̂`（契约 `F̂ = −φ`；配对恒等式 `E = ½ z ⬝ᵥ φ` 见
`p1_energy_pairing`；因子化情形还原 `φ = W z = ∂E/∂z`）。 -/
def phi (gam : Face → Cell → ℝ) (u : Cell → ℝ) : Face → ℝ := fun σ => - fhat gam u σ

/-- 装配矩阵 `A_{KK'} = Σ_σ ε_{Kσ} γ_{K'}(σ)`（spec 主公式）。 -/
def Amat (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ) : Matrix Cell Cell ℝ :=
  fun K K' => ∑ σ : Face, eps K σ * gam σ K'

/-- 单元残差 `r := (A ū)_K = Σ_{K'} A_{KK'} ū_{K'}`
（= spec 逐胞方程 `(Au)_K = Σ_{σ∈∂K} ε_{Kσ}F_σ`；契约 r = ∇_u E = G_hᵀφ）。 -/
def rvec (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ) (u : Cell → ℝ) : Cell → ℝ :=
  fun K => ∑ K' : Cell, Amat eps gam K K' * u K'

/-- 能量 `E = ½ ūᵀ A ū`（隐式存在：「对称即势」，见 `p1_grad_E`）。 -/
noncomputable def Eu (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ) (u : Cell → ℝ) : ℝ :=
  (2:ℝ)⁻¹ * (u ⬝ᵥ rvec eps gam u)

/-- `r = ∇_u E` 的一阶展开刻画（独立定义，不预设分解；余项恰是 E(w)）。 -/
def IsGradE (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ) (u r : Cell → ℝ) : Prop :=
  ∀ w : Cell → ℝ, Eu eps gam (u + w) = Eu eps gam u + r ⬝ᵥ w + Eu eps gam w

/-- 加权最小范数目标 `q(γ) = γᵀ W γ`（P4；W 为规范权重，正定是 binder）。 -/
def qobj {Idx : Type*} [Fintype Idx] (W : Matrix Idx Idx ℝ) (γ : Idx → ℝ) : ℝ :=
  γ ⬝ᵥ (W *ᵥ γ)

/-! ## 0b. 和式/点积小引理（避开 kabstract 键配坑） -/

/-- `(u+v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w`（Mathlib 只带右侧分配）。 -/
theorem dotProduct_add_left {m : Type*} [Fintype m] (u v w : m → ℝ) :
    (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w := by
  rw [dotProduct_comm, dotProduct_add, dotProduct_comm u w, dotProduct_comm v w]

/-- 逐点常数缩放的 mulVec 抽出：`M *ᵥ (fun i => s * v i) = fun k => s * ((M *ᵥ v) k)`。 -/
theorem mulVec_pointwise_scale {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (s : ℝ) (v : n → ℝ) :
    M *ᵥ (fun i : n => s * v i) = fun k : m => s * ((M *ᵥ v) k) := by
  funext k
  simp only [Matrix.mulVec_apply, dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- 逐点差的 mulVec 抽出：`M *ᵥ (fun i => v i - w i) = fun k => (M*v) k - (M*w) k`。 -/
theorem mulVec_pointwise_sub {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v w : n → ℝ) :
    M *ᵥ (fun i : n => v i - w i) = fun k : m => (M *ᵥ v) k - (M *ᵥ w) k := by
  funext k
  simp only [Matrix.mulVec_apply, dotProduct]
  rw [← Finset.sum_sub_distrib]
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

/-- 伴随恒等式 `⟨D_hᵀ f, u⟩ = ⟨f, D_h u⟩`（r = D_hᵀF̂ 读法的形式来源）。 -/
theorem DT_dot_eq (eps : Cell → Face → ℝ) (f : Face → ℝ) (u : Cell → ℝ) :
    DT eps f ⬝ᵥ u = f ⬝ᵥ Dh eps u := by
  have h1 : DT eps f ⬝ᵥ u = ∑ K : Cell, ∑ σ : Face, (eps K σ * f σ) * u K := by
    simp only [DT, dotProduct, Finset.sum_mul]
  have h2 : f ⬝ᵥ Dh eps u = ∑ σ : Face, ∑ K : Cell, f σ * (eps K σ * u K) := by
    simp only [Dh, dotProduct, Finset.mul_sum]
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun K _ => by ring

/-! ## 1. P1：r = D_hᵀ F̂ incidence 分解（结构恒等式，先做） -/

/-- 契约：z = G_h u 逐字。 -/
theorem p1_z_eq_Gh (eps : Cell → Face → ℝ) (u : Cell → ℝ) : z eps u = Gh eps u := rfl

/-- 面单值公式（显式构造的读出）：`F̂_σ = Σ_{K'} γ_{K'}(σ) ū_{K'}`。 -/
theorem p1_fhat_single_value (gam : Face → Cell → ℝ) (u : Cell → ℝ) (σ : Face) :
    fhat gam u σ = ∑ K : Cell, gam σ K * u K := rfl

/-- **P1 主恒等式：r = D_hᵀ F̂**——装配残差 = incidence 转置的显式面通量
（交换求和序；面局部单值、两端共享同一 `F̂_σ` 公式）。 -/
theorem p1_r_eq_DhT_fhat (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ) (u : Cell → ℝ) :
    rvec eps gam u = DT eps (fhat gam u) := by
  funext K
  simp only [rvec, DT, fhat]
  have h1 : (∑ K' : Cell, Amat eps gam K K' * u K')
      = ∑ K' : Cell, ∑ σ : Face, eps K σ * gam σ K' * u K' := by
    refine Finset.sum_congr rfl fun K' _ => ?_
    show (∑ σ : Face, eps K σ * gam σ K') * u K'
      = ∑ σ : Face, (eps K σ * gam σ K') * u K'
    exact Finset.sum_mul _ _ _
  have h2 : (∑ K' : Cell, ∑ σ : Face, eps K σ * gam σ K' * u K')
      = ∑ σ : Face, ∑ K' : Cell, eps K σ * gam σ K' * u K' := Finset.sum_comm
  have h3 : (∑ σ : Face, ∑ K' : Cell, eps K σ * gam σ K' * u K')
      = ∑ σ : Face, eps K σ * ∑ K' : Cell, gam σ K' * u K' :=
    Finset.sum_congr rfl fun σ _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K' _ => mul_assoc ..
  rw [h1, h2, h3]

/-- 契约链式法则读法：`r = G_hᵀ φ`（φ = −F̂、G_h = −D_h 两处负号相消）。 -/
theorem p1_r_eq_GhT_phi (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ) (u : Cell → ℝ) :
    rvec eps gam u = fun K : Cell => ∑ σ : Face, (- eps K σ) * phi gam u σ := by
  rw [p1_r_eq_DhT_fhat]
  funext K
  simp only [DT, phi]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- z 与 φ 的负号读法：`z = −D_h u`、`φ = −F̂`（逐字）。 -/
theorem p1_neg_forms (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ) (u : Cell → ℝ) :
    z eps u = - Dh eps u ∧ phi gam u = - fhat gam u := ⟨rfl, rfl⟩

/-- **配对恒等式：`E = ½ z ⬝ᵥ φ`**（零假设；契约「φ = ∂E/∂z」在本候选的读法——
因子化情形 F̂ = W z 还原 `φ = W z = ∂E/∂z`）。 -/
theorem p1_energy_pairing (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ) (u : Cell → ℝ) :
    Eu eps gam u = (2:ℝ)⁻¹ * (z eps u ⬝ᵥ phi gam u) := by
  simp only [Eu]
  congr 1
  have h : u ⬝ᵥ rvec eps gam u = z eps u ⬝ᵥ phi gam u := by
    rw [p1_r_eq_DhT_fhat, dotProduct_comm, DT_dot_eq]
    show fhat gam u ⬝ᵥ Dh eps u = z eps u ⬝ᵥ phi gam u
    rw [show z eps u = - Dh eps u from rfl, show phi gam u = - fhat gam u from rfl]
    show fhat gam u ⬝ᵥ Dh eps u = - Dh eps u ⬝ᵥ - fhat gam u
    rw [neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]
  exact h

/-- 面单值面函数（局部性）：`F̂_σ` 只依赖 stencil 胞上的 ū（支撑外系数为 0 不贡献）。 -/
theorem p1_fhat_local (gam : Face → Cell → ℝ) (u v : Cell → ℝ) (σ : Face)
    (h : ∀ K : Cell, gam σ K ≠ 0 → u K = v K) : fhat gam u σ = fhat gam v σ := by
  simp only [fhat]
  exact Finset.sum_congr rfl fun K _ => by
    by_cases hg : gam σ K = 0
    · rw [hg, zero_mul, zero_mul]
    · rw [h K hg]

/-- 逐面撕开：`r_K = ε_{Kσ}F̂_σ + Σ_{τ≠σ} ε_{Kτ}F̂_τ`（单个面的贡献可显式读出）。 -/
theorem p1_resid_erase (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (u : Cell → ℝ) (K : Cell) (σ : Face) :
    rvec eps gam u K
      = eps K σ * fhat gam u σ
        + ∑ τ ∈ (Finset.univ : Finset Face).erase σ, eps K τ * fhat gam u τ := by
  rw [p1_r_eq_DhT_fhat]
  exact (Finset.add_sum_erase (s := (Finset.univ : Finset Face))
    (fun τ : Face => eps K τ * fhat gam u τ) (Finset.mem_univ σ)).symm

/-- **两端反号（恒等式级）**：内部面 σ = K|L 两端贡献互为相反数、同一数 F̂_σ 两端共享。 -/
theorem p1_two_end_antisym (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (u : Cell → ℝ) (K L : Cell) (σ : Face)
    (hK : eps K σ = 1) (hL : eps L σ = -1) :
    (rvec eps gam u K - ∑ τ ∈ (Finset.univ : Finset Face).erase σ, eps K τ * fhat gam u τ)
      = -(rvec eps gam u L
          - ∑ τ ∈ (Finset.univ : Finset Face).erase σ, eps L τ * fhat gam u τ) := by
  rw [p1_resid_erase eps gam u K σ, p1_resid_erase eps gam u L σ, hK, hL]
  ring

/-- 面贡献守恒：两端贡献之和为 0（交换只经共享面变量）。 -/
theorem p1_two_end_sum_zero (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (u : Cell → ℝ) (K L : Cell) (σ : Face) (hL : eps L σ = - eps K σ) :
    eps K σ * fhat gam u σ + eps L σ * fhat gam u σ = 0 := by
  rw [hL]
  ring

/-- **边界面单侧项**：σ 单侧只邻 K ⇒ σ 的贡献只进 K 的方程（其余胞为 0）。 -/
theorem p1_boundary_single_sided (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (u : Cell → ℝ) (K L : Cell) (σ : Face)
    (hbd : eps K σ = -1 ∧ ∀ M : Cell, M ≠ K → eps M σ = 0) (hL : L ≠ K) :
    eps L σ * fhat gam u σ = 0 := by
  rw [(hbd.2 L hL), zero_mul]

/-- 全局守恒恒等式：`Σ_K r_K = Σ_σ (Σ_K ε_{Kσ}) F̂_σ`。 -/
theorem p1_sum_resid (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ) (u : Cell → ℝ) :
    ∑ K : Cell, rvec eps gam u K
      = ∑ σ : Face, (∑ K : Cell, eps K σ) * fhat gam u σ := by
  rw [p1_r_eq_DhT_fhat]
  simp only [DT]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => (Finset.sum_mul _ _ _).symm

/-- **无源相容**：闭网格（每面 Σ_K ε_{Kσ} = 0，周期/Neumann）⇒ Σ_K r_K = 0。 -/
theorem p1_conservation (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (u : Cell → ℝ) (hzero : ∀ σ : Face, ∑ K : Cell, eps K σ = 0) :
    ∑ K : Cell, rvec eps gam u K = 0 := by
  rw [p1_sum_resid]
  exact Finset.sum_eq_zero fun σ _ => by rw [hzero σ, zero_mul]

/-- **对称即势**（A = Aᵀ 是承重一步，binder `hsym`）：
`E(u+w) = E(u) + 〈r,w〉 + E(w)` ⇒ `r = ∇_u E` 的一阶展开。 -/
theorem p1_grad_E (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (hsym : ∀ K K' : Cell, Amat eps gam K K' = Amat eps gam K' K)
    (u w : Cell → ℝ) :
    Eu eps gam (u + w) = Eu eps gam u + (rvec eps gam u ⬝ᵥ w) + Eu eps gam w := by
  simp only [Eu]
  have hr : rvec eps gam (u + w) = rvec eps gam u + rvec eps gam w := by
    funext K
    simp only [rvec, Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib]
  have hsym' : u ⬝ᵥ rvec eps gam w = w ⬝ᵥ rvec eps gam u := by
    have hL : u ⬝ᵥ rvec eps gam w
        = ∑ K : Cell, ∑ K' : Cell, u K * (Amat eps gam K K' * w K') := by
      simp only [dotProduct, rvec]
      exact Finset.sum_congr rfl fun K _ => Finset.mul_sum _ _ _
    have hR : w ⬝ᵥ rvec eps gam u
        = ∑ K : Cell, ∑ K' : Cell, u K * (Amat eps gam K K' * w K') := by
      have h0 : w ⬝ᵥ rvec eps gam u
          = ∑ K' : Cell, ∑ K : Cell, w K' * (Amat eps gam K' K * u K) := by
        simp only [dotProduct, rvec]
        exact Finset.sum_congr rfl fun K' _ => Finset.mul_sum _ _ _
      rw [h0, Finset.sum_comm]
      exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun K' _ => by
        rw [(hsym K K').symm]
        ring
    rw [hL, hR]
  rw [hr, dotProduct_add, dotProduct_add_left, dotProduct_add_left]
  rw [hsym', dotProduct_comm (rvec eps gam u) w]
  ring

/-- **梯度唯一性**：一阶展开刻画的 r 唯一（`IsGradE r ∧ IsGradE r' ⇒ r = r'`）。 -/
theorem p1_grad_unique (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (u r r' : Cell → ℝ)
    (h : IsGradE eps gam u r) (h' : IsGradE eps gam u r') : r = r' := by
  have hkey : ∀ w : Cell → ℝ, r ⬝ᵥ w = r' ⬝ᵥ w := by
    intro w
    have h1 := h w
    have h2 := h' w
    have h3 : Eu eps gam u + r ⬝ᵥ w + Eu eps gam w
        = Eu eps gam u + r' ⬝ᵥ w + Eu eps gam w := h1.symm.trans h2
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

/-! ## 2. P2：ker A_h = ker G_h = 常数（binder 显式；周期 = PSD + 常数核） -/

/-- 面形状（闭网格/内部面口径，周期/Neumann）：每面恰两胞、ε = +1/−1、其余 0。 -/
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

/-- **ker G_h = 常数**（闭网格：FaceTwo + 连通 binder；跳跃映射的拓扑事实）。 -/
theorem p2_kerD_eq_const (eps : Cell → Face → ℝ) (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (u : Cell → ℝ) : Dh eps u = 0 ↔ ∀ K L : Cell, u K = u L := by
  have hshape : FaceShape eps := fun σ => Or.inl (hface σ)
  constructor
  · intro hD K L
    have hstep : ∀ A B : Cell, Relation.ReflTransGen (Adj eps) A B → u A = u B := by
      intro A B h
      induction h with
      | refl => rfl
      | tail hgen hstp ih => exact ih.trans (uK_eq_uL_of_kerD eps hshape hD hstp)
    exact hstep K L (hconn K L)
  · intro hc
    funext σ
    obtain ⟨K, L, hKL, hK, hL, hrest⟩ := hface σ
    have hall : (∑ M : Cell, eps M σ * u M) = u K - u L := sum_two eps hK hL hKL hrest u
    have hz : (∑ M : Cell, eps M σ * u M) = 0 := by
      rw [hall, hc K L, sub_self]
    simpa only [Dh, Pi.zero_apply] using hz

/-- G_h = −D_h ⇒ 同核（逐字）。 -/
theorem p2_kerG_eq_kerD (eps : Cell → Face → ℝ) (u : Cell → ℝ) :
    Gh eps u = 0 ↔ Dh eps u = 0 := by
  have hg : Gh eps u = - Dh eps u := rfl
  constructor
  · intro h
    rw [hg] at h
    exact neg_eq_zero.mp h
  · intro h
    rw [hg, h, neg_zero]

/-- **守恒行 ⇒ 常数在核**（构造级：hcons = p≡1 约束行 ⇒ F̂(1) = 0 ⇒ A·1 = 0）。 -/
theorem p2_const_in_kerA (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (hcons : ∀ σ : Face, ∑ K : Cell, gam σ K = 0) :
    rvec eps gam (fun _ : Cell => (1:ℝ)) = 0 := by
  have hf : fhat gam (fun _ : Cell => (1:ℝ)) = 0 := by
    funext σ
    simp only [fhat]
    rw [Finset.sum_congr rfl fun K _ => mul_one (gam σ K)]
    exact hcons σ
  rw [p1_r_eq_DhT_fhat, hf]
  funext K
  simp only [DT, Pi.zero_apply]
  exact Finset.sum_eq_zero fun σ _ => by rw [mul_zero]

/-- **hcons 单独不够**（binder 负载验证）：γ ≡ 0 满足守恒行而 A = 0、核是全空间
——正性必须来自 W 因子化/SPD 约束，不是守恒行免费的。 -/
theorem p2_hcons_alone_not_sufficient (eps : Cell → Face → ℝ) :
    ∃ gam : Face → Cell → ℝ, (∀ σ : Face, ∑ K : Cell, gam σ K = 0)
      ∧ ∀ u : Cell → ℝ, rvec eps gam u = 0 := by
  refine ⟨fun _ _ => 0, fun σ => ?_, fun u => ?_⟩
  · simp
  · funext K
    simp [rvec, Amat]

/-- 二次型读法：`uᵀ A_h u = (D_h u)ᵀ W (D_h u)`（binder `hfact`：F̂ = W(D_h u)，
即契约 SPD 口径 `A_h = G_hᵀ W_h G_h` 的逐字因子化；零假设不要 W 对称）。 -/
theorem p2_qA_eq_dot (W : (Face → ℝ) →ₗ[ℝ] (Face → ℝ))
    (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (hfact : ∀ u : Cell → ℝ, fhat gam u = W (Dh eps u)) (u : Cell → ℝ) :
    u ⬝ᵥ rvec eps gam u = Dh eps u ⬝ᵥ W (Dh eps u) := by
  rw [p1_r_eq_DhT_fhat, dotProduct_comm, DT_dot_eq, hfact u, dotProduct_comm]

/-- **W 半正定 ⇒ A_h 半正定**（周期/Neumann 口径的 PSD 侧，binder `hWpos`+`hfact`）。 -/
theorem p2_psd (W : (Face → ℝ) →ₗ[ℝ] (Face → ℝ))
    (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (hfact : ∀ u : Cell → ℝ, fhat gam u = W (Dh eps u))
    (hWpos : ∀ v : Face → ℝ, 0 ≤ v ⬝ᵥ W v) (u : Cell → ℝ) :
    0 ≤ u ⬝ᵥ rvec eps gam u := by
  rw [p2_qA_eq_dot W eps gam hfact]
  exact hWpos (Dh eps u)

/-- **ker A_h = ker G_h**（binder `hWpd` + `hfact`：W 因子化 + W ≻ 0 = SPD 口径；
因子化是承重前提——最小范数 Γ 是否满足它是 F3 雾区）。 -/
theorem p2_kerA_eq_kerG (W : (Face → ℝ) →ₗ[ℝ] (Face → ℝ))
    (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (hWpd : ∀ v : Face → ℝ, v ≠ 0 → 0 < v ⬝ᵥ W v)
    (hfact : ∀ u : Cell → ℝ, fhat gam u = W (Dh eps u))
    (u : Cell → ℝ) : rvec eps gam u = 0 ↔ Gh eps u = 0 := by
  constructor
  · intro h
    have hq := p2_qA_eq_dot W eps gam hfact u
    rw [h, dotProduct_zero] at hq
    have hD : Dh eps u = 0 := by
      by_contra hnz
      have hpos : 0 < Dh eps u ⬝ᵥ W (Dh eps u) := hWpd (Dh eps u) hnz
      linarith
    exact (p2_kerG_eq_kerD eps u).mpr hD
  · intro h
    have hD : Dh eps u = 0 := (p2_kerG_eq_kerD eps u).mp h
    have hf : fhat gam u = 0 := by rw [hfact u, hD, map_zero]
    rw [p1_r_eq_DhT_fhat, hf]
    funext K
    simp only [DT, Pi.zero_apply]
    exact Finset.sum_eq_zero fun σ _ => by rw [mul_zero]

/-- **P2 主链条：ker A_h = ker G_h = 常数**（周期/Neumann 口径；
binder：hWpd + hfact（SPD 口径因子化）+ hface + hconn + hcons + 胞基点 K0）。 -/
theorem p2_kernel_char (W : (Face → ℝ) →ₗ[ℝ] (Face → ℝ))
    (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (hWpd : ∀ v : Face → ℝ, v ≠ 0 → 0 < v ⬝ᵥ W v)
    (hfact : ∀ u : Cell → ℝ, fhat gam u = W (Dh eps u))
    (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (hcons : ∀ σ : Face, ∑ K : Cell, gam σ K = 0)
    (K0 : Cell) (u : Cell → ℝ) :
    rvec eps gam u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · intro h
    have hG : Gh eps u = 0 := (p2_kerA_eq_kerG W eps gam hWpd hfact u).mp h
    have hD : Dh eps u = 0 := (p2_kerG_eq_kerD eps u).mp hG
    have hconst : ∀ K L : Cell, u K = u L := (p2_kerD_eq_const eps hface hconn u).mp hD
    exact ⟨u K0, funext fun K => hconst K K0⟩
  · rintro ⟨c, rfl⟩
    have hrow : ∀ K : Cell, ∑ K' : Cell, Amat eps gam K K' = 0 := by
      intro K
      have ha : (∑ K' : Cell, Amat eps gam K K')
          = ∑ K' : Cell, ∑ σ : Face, eps K σ * gam σ K' :=
        Finset.sum_congr rfl fun K' _ => rfl
      have hb : (∑ K' : Cell, ∑ σ : Face, eps K σ * gam σ K')
          = ∑ σ : Face, ∑ K' : Cell, eps K σ * gam σ K' := Finset.sum_comm
      have hc : (∑ σ : Face, ∑ K' : Cell, eps K σ * gam σ K') = 0 :=
        Finset.sum_eq_zero fun σ _ => by
          rw [← Finset.mul_sum, hcons σ, mul_zero]
      rw [ha, hb, hc]
    funext K
    simp only [rvec, Pi.zero_apply]
    have hterm : (∑ K' : Cell, Amat eps gam K K' * c)
        = c * ∑ K' : Cell, Amat eps gam K K' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K' _ => by ring
    rw [hterm, hrow K, mul_zero]

/-- **零均值商空间 SPD**（binder 同主链条）：mean(u) = 0 ∧ A_h u = 0 ⇒ u = 0。 -/
theorem p2_zero_mean_spd (W : (Face → ℝ) →ₗ[ℝ] (Face → ℝ))
    (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ)
    (hWpd : ∀ v : Face → ℝ, v ≠ 0 → 0 < v ⬝ᵥ W v)
    (hfact : ∀ u : Cell → ℝ, fhat gam u = W (Dh eps u))
    (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (u : Cell → ℝ) (hmean : ∑ K : Cell, u K = 0) (hker : rvec eps gam u = 0) : u = 0 := by
  have hG : Gh eps u = 0 := (p2_kerA_eq_kerG W eps gam hWpd hfact u).mp hker
  have hD : Dh eps u = 0 := (p2_kerG_eq_kerD eps u).mp hG
  have hconst : ∀ K L : Cell, u K = u L := (p2_kerD_eq_const eps hface hconn u).mp hD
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

/-- **均匀稳定（广义特征值口径，禁裸欧氏 λ_min）**：
`W ⪰ c·W_ref ⇒ A_h ⪰ c·A_ref`（binder `hstab` + `hfact`；c 与 h 无关是数值波对象）。 -/
theorem p2_stability_transfer (W Wref : (Face → ℝ) →ₗ[ℝ] (Face → ℝ))
    (eps : Cell → Face → ℝ) (gam : Face → Cell → ℝ) (c : ℝ)
    (hfact : ∀ u : Cell → ℝ, fhat gam u = W (Dh eps u))
    (hstab : ∀ v : Face → ℝ, c * (v ⬝ᵥ Wref v) ≤ v ⬝ᵥ W v)
    (u : Cell → ℝ) :
    c * (Dh eps u ⬝ᵥ Wref (Dh eps u)) ≤ u ⬝ᵥ rvec eps gam u := by
  rw [p2_qA_eq_dot W eps gam hfact u]
  exact hstab (Dh eps u)

/-! ## 3. P3：复现（约束行 1–6 直接编码 ⇒ 逐面 P₂ 精确） -/

/-- P₂ 约束行 `M_σ γ_σ = b_σ`（行 1–6 = 基 p = (1,x,y,x²,xy,y²)）：
`Σ_{K'} γ_{K'}(σ) ū_{K'}(p_j) = b_j(σ)`，其中 ū 为胞平均（纯几何）、
`b_j = −∫_σ Λ∇p_j·n ds`（σ 顶点坐标与 Λ 显式）。 -/
def constraintRow (gam : Face → Cell → ℝ)
    (ubar : Face → Cell → Fin 6 → ℝ) (rhs : Face → Fin 6 → ℝ) : Prop :=
  ∀ σ : Face, ∀ j : Fin 6, ∑ K : Cell, gam σ K * ubar σ K j = rhs σ j

/-- **P3 逐面 P₂ 复现**：约束行对基成立 ⇒ 对一切 `p = Σ_j c_j p_j ∈ P₂` 成立——
`F_σ(ū_p) = Σ_j c_j b_j = −∫_σ Λ∇p·n ds`（RHS 对 p 线性是定义读法）。 -/
theorem p3_p2_flux_exact (gam : Face → Cell → ℝ)
    (ubar : Face → Cell → Fin 6 → ℝ) (rhs : Face → Fin 6 → ℝ)
    (hrow : constraintRow gam ubar rhs) (c : Fin 6 → ℝ) (σ : Face) :
    (∑ K : Cell, gam σ K * (∑ j : Fin 6, c j * ubar σ K j))
      = ∑ j : Fin 6, c j * rhs σ j := by
  have h1 : (∑ K : Cell, gam σ K * (∑ j : Fin 6, c j * ubar σ K j))
      = ∑ K : Cell, ∑ j : Fin 6, gam σ K * (c j * ubar σ K j) :=
    Finset.sum_congr rfl fun K _ => Finset.mul_sum _ _ _
  have h2 : (∑ K : Cell, ∑ j : Fin 6, gam σ K * (c j * ubar σ K j))
      = ∑ j : Fin 6, ∑ K : Cell, gam σ K * (c j * ubar σ K j) := Finset.sum_comm
  have h3 : (∑ j : Fin 6, ∑ K : Cell, gam σ K * (c j * ubar σ K j))
      = ∑ j : Fin 6, c j * rhs σ j :=
    Finset.sum_congr rfl fun j _ => by
      have hterm : ∀ K : Cell, gam σ K * (c j * ubar σ K j)
          = c j * (gam σ K * ubar σ K j) := fun K => by ring
      rw [Finset.sum_congr rfl fun K _ => hterm K, ← Finset.mul_sum, hrow σ j]
  rw [h1, h2, h3]

/-- **P3→P2 桥**：p≡1 行（j = 0；胞平均 ū(1) = 1、RHS = −∫_σ Λ∇1·n = 0）
就是守恒行 Σγ = 0（与 `p2_const_in_kerA` 接通）。 -/
theorem p3_p1_row_is_conservation (gam : Face → Cell → ℝ)
    (ubar : Face → Cell → Fin 6 → ℝ) (rhs : Face → Fin 6 → ℝ)
    (h1 : ∀ σ : Face, ∀ K : Cell, ubar σ K 0 = 1)
    (hr0 : ∀ σ : Face, rhs σ 0 = 0)
    (hrow : constraintRow gam ubar rhs) :
    ∀ σ : Face, ∑ K : Cell, gam σ K = 0 := by
  intro σ
  have hterm : ∀ K : Cell, gam σ K * ubar σ K 0 = gam σ K := fun K => by rw [h1 σ K, mul_one]
  have h := hrow σ 0
  rw [Finset.sum_congr rfl fun K _ => hterm K, hr0 σ] at h
  exact h

/-! ## 4. P4：零手调参数（加权最小范数截面唯一） -/

/-- q 的加法展开（双线性，无需 W 对称）。 -/
theorem qobj_add {Idx : Type*} [Fintype Idx] (W : Matrix Idx Idx ℝ) (γ1 γ2 : Idx → ℝ) :
    qobj W (γ1 + γ2) = qobj W γ1 + qobj W γ2
      + (γ1 ⬝ᵥ (W *ᵥ γ2)) + (γ2 ⬝ᵥ (W *ᵥ γ1)) := by
  simp only [qobj]
  rw [Matrix.mulVec_add, dotProduct_add, dotProduct_add_left, dotProduct_add_left]
  abel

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

/-- 沿方向 v 的直线展开（仿射可行集上的二次行为）：
`q(γ + s·v) = q γ + s·((γᵀWv) + (vᵀWγ)) + s²·q v`（s 作原子）。 -/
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
    rw [mulVec_pointwise_sub M γ2 γ1]
  rw [hm, h1, h2]
  funext k
  simp

/-- **P4 主定理：加权最小范数解唯一**（W.PosDef 严格凸 + 可行集仿射）
⇒ γ = Γ(geom,Λ) 是单值截面、伪逆无手调参数。 -/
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
  -- 交叉项：s = 1 的可行点是 γ2，两条最小性给出 q γ1 = q γ2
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
  -- s = 2⁻¹ 的可行点不比 γ1 好 ⇒ 0 ≤ 2⁻¹·cross + (2⁻¹)²·q v
  have hfeas_half : M *ᵥ (γ1 + fun i : Idx => (2:ℝ)⁻¹ * v i) = b :=
    p4_affine_line_feasible M b γ1 γ2 hfeas1 hfeas2 (2:ℝ)⁻¹
  have hex2 := qobj_line_expand W γ1 v (2:ℝ)⁻¹
  have hge : qobj W γ1 ≤ qobj W (γ1 + fun i : Idx => (2:ℝ)⁻¹ * v i) :=
    hmin1 _ hfeas_half
  rw [hex2] at hge
  rw [hcross] at hge
  -- 清分母：4·(2⁻¹·(−q) + (2⁻¹)²·q) = −q ⇒ q v ≤ 0，与 W ≻ 0 矛盾
  have hcleared : (4:ℝ) * ((2:ℝ)⁻¹ * - qobj W v
      + ((2:ℝ)⁻¹ * (2:ℝ)⁻¹) * qobj W v) = - qobj W v := by
    field_simp [show (2:ℝ) ≠ 0 by norm_num] <;> ring
  have hnonneg : (0:ℝ) ≤ (4:ℝ)
      * ((2:ℝ)⁻¹ * - qobj W v + ((2:ℝ)⁻¹ * (2:ℝ)⁻¹) * qobj W v) := by
    have h4 : (0:ℝ) ≤ (4:ℝ) := by norm_num
    exact mul_nonneg h4 (by linarith)
  rw [hcleared] at hnonneg
  linarith

/-! ## 5. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeFe2.p1_z_eq_Gh
#print axioms ProbeFe2.p1_fhat_single_value
#print axioms ProbeFe2.p1_r_eq_DhT_fhat
#print axioms ProbeFe2.p1_r_eq_GhT_phi
#print axioms ProbeFe2.p1_neg_forms
#print axioms ProbeFe2.p1_energy_pairing
#print axioms ProbeFe2.p1_fhat_local
#print axioms ProbeFe2.p1_resid_erase
#print axioms ProbeFe2.p1_two_end_antisym
#print axioms ProbeFe2.p1_two_end_sum_zero
#print axioms ProbeFe2.p1_boundary_single_sided
#print axioms ProbeFe2.p1_sum_resid
#print axioms ProbeFe2.p1_conservation
#print axioms ProbeFe2.p1_grad_E
#print axioms ProbeFe2.p1_grad_unique
#print axioms ProbeFe2.p2_const_in_kerA
#print axioms ProbeFe2.p2_hcons_alone_not_sufficient
#print axioms ProbeFe2.p2_qA_eq_dot
#print axioms ProbeFe2.p2_psd
#print axioms ProbeFe2.p2_kerA_eq_kerG
#print axioms ProbeFe2.p2_kerD_eq_const
#print axioms ProbeFe2.p2_kerG_eq_kerD
#print axioms ProbeFe2.p2_kernel_char
#print axioms ProbeFe2.p2_zero_mean_spd
#print axioms ProbeFe2.p2_stability_transfer
#print axioms ProbeFe2.p3_p2_flux_exact
#print axioms ProbeFe2.p3_p1_row_is_conservation
#print axioms ProbeFe2.qobj_add
#print axioms ProbeFe2.qobj_scale2
#print axioms ProbeFe2.qobj_line_expand
#print axioms ProbeFe2.p4_affine_line_feasible
#print axioms ProbeFe2.p4_least_norm_unique

end ProbeFe2

/-!
## 6. 变异测试记录（规则 8：断言必须能变红，且指对位置）

**常数变异 KILLED ✓**：`Eu` 的 `(2:ℝ)⁻¹`（E = ½ ūᵀAū 的 1/2）→ `(3:ℝ)⁻¹` ⇒
`p1_grad_E` 与 `p1_energy_pairing` 变红（一阶展开的 2·(1/2) 归一与配对 ½ z⬝ᵥφ 同时失效，
残余 goal 逐字显示 1/3 与 1/2 的系数差，指对位置 = Eu 的能量定标常数）。
已改回，复跑 exit 0、axioms 仅三公理。详见 probe/energy/fe-2/mutation-test.log。
-/
