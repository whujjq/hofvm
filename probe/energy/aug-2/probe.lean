import Mathlib

open scoped Matrix

/-!
# probe/energy/aug-2/probe.lean —— LS 恢复能量（面支撑拟合缺陷）+ 凸稳定项，静态凝聚

候选规格 `probe/energy/aug-2/spec.md`；数学论证补全 `probe/energy/aug-2/proof-sketch.md`（规则 1 先行）。
契约口径（全程一致，禁用「F = ∂E/∂u」旧口径）：
**z = G_h u**（有向面变量 δ）· **φ = ∂E/∂z**（面共轭，包络定理收缩式）· **r = ∇_u E = G_hᵀφ**（单元残差）。
**P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂**（面局部单值、两端反号、边界面单侧项）——
链式法则本身不给出这个分解：静态凝聚 z* 的一阶变分（FOC）消去 dz*/du 项（包络定理）才给出显式 F̂。
SPD 口径：A_h = G_hᵀ W_h G_h；对称 = W_h 对称，半正定 = W_h 半正定；
严格正定须核刻画 **ker A_h = ker G_h = 常数**（周期/Neumann = PSD + 常数核；Dirichlet/零均值商空间才谈 SPD）。
均匀稳定 = 对参考离散 H1/Gram 的广义特征值下界对 h 一致——禁拿裸欧氏 λ_min 代替（本探针只证
Loewner ⇒ 广义 Rayleigh 商界的通用形态 `p2_stability_generalized`；h 一致下界未证，雾区 F-4 如实）。

**aug-2 实际方程（spec energy/fluxRule 逐字，非简化替身；k=1，k≥2 高阶矩同构）**：

Ê(ū,g) = Σ_K ½|K| g_Kᵀ Λ_K g_K + Σ_σ ½ w_σ D_σ(ū,g)² + Σ_K ½ g_Kᵀ H_K g_K，
D_σ(ū,g) = δ_σ − ḡ_σ·d_σ，δ_σ = ū_{K'} − ū_K = (G_h ū)_σ，ḡ_σ = ½(g_K + g_{K'})，
d_σ = x_{K'} − x_K，w_σ = ω̂ Λ_σ h_σ^{−2}（P4 定标律），Λ_K ≻ 0，H_K ≻ 0（k=1 可微量 Tikhonov）。
静态凝聚 z*(ū) = A_zz⁻¹Bū；E(ū) = Ê(ū,z*(ū))；F_σ = w_σ D_σ(z*)（spec fluxRule）。

## 数学论证（规则 1；全文见 proof-sketch.md）

1. **极化双线性型**：D_σ 对 (ū,g) 线性 ⇒ Ê 二次型，极化 B（Λ,H 对称化写法）⇒
   `Ehat_add`：Ê(u+v,g+g') = Ê(u,g) + B + Ê(v,g')（P1 唯一引擎）。
2. **包络定理（P1 核心）**：z* 的 FOC（B((u,z*u),(0,w))=0）+ 可加（z*(u+v)=z*u+z*v）
   ⇒ E(u+v) = E(u) + Σ_σ F̂_σ δ_σ(v) + E(v) = E(u) + (D_hᵀ F̂(u))·v + E(v)；
   F̂_σ = w_σ D_σ(z*) 单值（每面一个数）、经 δ_σ 唯一 ū 通道 ⇒ 两端反号、边界面单侧。
   反事实（spec §4/M1）：胞支撑缺陷 ⇒ 面分解破 ⇒ P1 死（Schur 对称 ≠ 面局部）。
3. **P2**：A_zz ≻ 0 无条件（Λ ≻ 0、|K|>0 控 g 核 ⇒ 凝聚合法）；E(ū)=0 ⇒ g=0 ⇒ δ=0
   ⇒（网格连通，ZMod 平移归纳）ū=常数；反向 FOC 自检 ⇒ **ker A_h = ker G_h = 常数**；
   Hessian 对称 = 极化对称（Schur 对称是能量的输出）；零均值商空间 SPD。
4. **P3 复现（受约束极限）**：仿射场 D_σ=0（任意网格，hd: d=x_{K'}−x_K）；
   E–L 两方程 ⟺ 网格恒等式 Σ_σ |σ| d⊗n̂ = 2|K|I（`p3_hgeom_iff`，雾区 F-2 的机器化形态）。
5. **P4**：w_σ = ω̂Λ_σ h_σ^{−2} 定标律恒等式；结构定理对任意正权重一致（无 h 调参）；
   ω̂ 归一未证（F-1）、κ(S)=O(w̄)（F-4）如实。

## binder 账本（规则 5：每条严格弱于结论）
`hvol/hw/hlam/hH`（数据正性）· `gstar` FOC + 可加（= A_zz⁻¹Bu 的性质；A_zz≻0 已证 ⇒
两条自动成立，未构造的只是全局逆）· `hd`（d_σ=x_{K'}−x_K 几何一致性）·
`hgeom`（Σ|σ|d⊗n̂=2|K|I；p3_hgeom_iff 证明它 ⟺ 复现本身——无洗白）· `hclosed`（Σ|σ|n̂=0）。
变异测试：`fluxScale`（=1）→ 2 ⇒ `p1_r_eq_DhT_fhat` 变红（mutation-test.log）。
-/

namespace ProbeAug2

/-! ## 0. 网格基座：2D 周期张量网格（与 fe-1/anq-1 同基座） -/

variable {nx ny : ℕ}

/-- 胞：周期张量网格的胞平均索引 -/
abbrev Cell (nx ny : ℕ) := ZMod nx × ZMod ny
/-- x-面 (i+1/2,j) 认同于 (i,j) -/
abbrev XFace (nx ny : ℕ) := ZMod nx × ZMod ny
/-- y-面 (i,j+1/2) 认同于 (i,j) -/
abbrev YFace (nx ny : ℕ) := ZMod nx × ZMod ny
/-- 全部面 = x-面 ⊕ y-面 -/
abbrev Face (nx ny : ℕ) := XFace nx ny ⊕ YFace nx ny

/-- 面的 src 端（K，n̂ 由 K 指向 K'） -/
def src : Face nx ny → Cell nx ny
  | Sum.inl x => x
  | Sum.inr y => y

/-- 面的 tgt 端（K'） -/
def tgt : Face nx ny → Cell nx ny
  | Sum.inl x => (x.1 + 1, x.2)
  | Sum.inr y => (y.1, y.2 + 1)

/-- 关联矩阵 D_h：(D_h u)_σ = u(tgt σ) − u(src σ) = ū_{K'} − ū_K = δ_σ -/
def Dh : Matrix (Face nx ny) (Cell nx ny) ℝ :=
  fun f c => (if tgt f = c then (1:ℝ) else 0) - (if src f = c then (1:ℝ) else 0)

/-- 有向面变量算子 G_h（契约 z = G_h u）：aug-2 中 u 只经 δ 通道进能量 ⇒ G_h = D_h -/
def Gh : Matrix (Face nx ny) (Cell nx ny) ℝ := Dh

/-- 契约：G_h = D_h 逐字（aug-2 的 u-依赖只经面缺陷 δ） -/
theorem p1_Gh_eq_Dh : Gh (nx := nx) (ny := ny) = Dh := rfl

variable [NeZero nx] [NeZero ny]

/-! ## 0b. 几何/物性数据（实际方程系数；显式参数，fe-1 的 GK 同款） -/

/-- aug-2 几何/物性数据：vol=|K|、xpos=x_K、dvec=d_σ、w=w_σ、lam=Λ_K、stab=H_K -/
structure Geom (Cell Face : Type*) where
  /-- 胞体积 |K| -/
  vol : Cell → ℝ
  /-- 胞坐标 x_K -/
  xpos : Cell → Fin 2 → ℝ
  /-- 面向量 d_σ = x_{K'} − x_K -/
  dvec : Face → Fin 2 → ℝ
  /-- LS 拟合权重 w_σ = ω̂ Λ_σ h_σ^{−2}（P4） -/
  w : Face → ℝ
  /-- 物性 Λ_K ≻ 0 -/
  lam : Cell → Matrix (Fin 2) (Fin 2) ℝ
  /-- 凸稳定项 H_K ≻ 0（k=1 可微量 Tikhonov；k≥2 控高阶矩核） -/
  stab : Cell → Matrix (Fin 2) (Fin 2) ℝ

/-- 恢复矩（辅助变量 z_aux = g_K ∈ ℝ²，k=1；k≥2 高阶矩同构） -/
abbrev Rec (nx ny : ℕ) := Cell nx ny → Fin 2 → ℝ

variable (G : Geom (Cell nx ny) (Face nx ny))

/-- 面均值 ḡ_σ = ½(g_K + g_{K'}) -/
noncomputable def gbar (g : Rec nx ny) (f : Face nx ny) : Fin 2 → ℝ :=
  fun j => (g (src f) j + g (tgt f) j) / 2

/-- LS 恢复拟合缺陷 D_σ = δ_σ − ḡ_σ·d_σ（面支撑：每面一个标量） -/
noncomputable def Dsigma (u : Cell nx ny → ℝ) (g : Rec nx ny) (f : Face nx ny) : ℝ :=
  (Gh *ᵥ u) f - gbar g f ⬝ᵥ G.dvec f

/-- 极化分量：物理梯度能交叉项 B_Λ(g,g')（Λ 对称化写法） -/
noncomputable def Blam (g g' : Rec nx ny) : ℝ :=
  ∑ c, (1/2 : ℝ) * G.vol c
    * (((G.lam c *ᵥ g c) ⬝ᵥ g' c) + ((G.lam c *ᵥ g' c) ⬝ᵥ g c))

/-- 极化分量：面缺陷交叉项 B_D((u,g),(v,g')) -/
noncomputable def Bdef (u : Cell nx ny → ℝ) (g : Rec nx ny) (v : Cell nx ny → ℝ)
    (g' : Rec nx ny) : ℝ :=
  ∑ f, G.w f * Dsigma G u g f * Dsigma G v g' f

/-- 极化分量：凸稳定项交叉项 B_H(g,g') -/
noncomputable def Bstab (g g' : Rec nx ny) : ℝ :=
  ∑ c, (1/2 : ℝ)
    * (((G.stab c *ᵥ g c) ⬝ᵥ g' c) + ((G.stab c *ᵥ g' c) ⬝ᵥ g c))

/-- 极化双线性型 B((u,g),(v,g'))（P1 唯一引擎） -/
noncomputable def Bform (u : Cell nx ny → ℝ) (g : Rec nx ny) (v : Cell nx ny → ℝ)
    (g' : Rec nx ny) : ℝ :=
  Blam G g g' + Bdef G u g v g' + Bstab G g g'

/-- 能量分量：物理梯度能 Σ_K ½|K| g_Kᵀ Λ_K g_K -/
noncomputable def Elam (g : Rec nx ny) : ℝ :=
  ∑ c, (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ g c) ⬝ᵥ g c)

/-- 能量分量：LS 恢复拟合缺陷 Σ_σ ½ w_σ D_σ² -/
noncomputable def Edef (u : Cell nx ny → ℝ) (g : Rec nx ny) : ℝ :=
  ∑ f, (1/2 : ℝ) * G.w f * (Dsigma G u g f)^2

/-- 能量分量：凸稳定项 Σ_K ½ g_Kᵀ H_K g_K -/
noncomputable def Estab (g : Rec nx ny) : ℝ :=
  ∑ c, (1/2 : ℝ) * ((G.stab c *ᵥ g c) ⬝ᵥ g c)

/-- 增广能量 Ê(ū,g)（spec energy 逐字，k=1） -/
noncomputable def Ehat (u : Cell nx ny → ℝ) (g : Rec nx ny) : ℝ :=
  Elam G g + Edef G u g + Estab G g

/-! ## 0c. 和式/点积小引理（fe-1 同款，避 kabstract 键配坑） -/

/-- ite 塌缩（a = x 形） -/
lemma sum_ite_const {α : Type} [Fintype α] [DecidableEq α] (a : α) (g : α → ℝ) :
    ∑ x, (if a = x then g x else 0) = g a := by
  rw [Finset.sum_ite_eq]
  simp

/-- ite 塌缩（x = a 形） -/
lemma sum_ite_const' {α : Type} [Fintype α] [DecidableEq α] (a : α) (g : α → ℝ) :
    ∑ x, (if x = a then g x else 0) = g a := by
  rw [Finset.sum_ite_eq']
  simp

/-- D_h 行作用：∑_c D_h f c · u c = u(tgt f) − u(src f) = δ_σ -/
lemma sum_Dh_apply (f : Face nx ny) (u : Cell nx ny → ℝ) :
    ∑ c, Dh f c * u c = u (tgt f) - u (src f) := by
  have h1 : ∀ c, Dh f c * u c
      = (if tgt f = c then u c else 0) - (if src f = c then u c else 0) := by
    intro c
    by_cases ht : tgt f = c <;> by_cases hs : src f = c <;> simp [Dh, ht, hs]
  calc ∑ c, Dh f c * u c
      = ∑ c, ((if tgt f = c then u c else 0) - (if src f = c then u c else 0)) :=
        Finset.sum_congr rfl (fun c _ => h1 c)
    _ = (∑ c, (if tgt f = c then u c else 0)) - ∑ c, (if src f = c then u c else 0) :=
        Finset.sum_sub_distrib _ _
    _ = u (tgt f) - u (src f) := by rw [sum_ite_const, sum_ite_const]

/-- 每面关联符号和为零（守恒的组合源头） -/
lemma sum_Dh_zero (f : Face nx ny) : ∑ c, Dh f c = 0 := by
  have h := sum_Dh_apply f (fun _ => (1:ℝ))
  simp only [mul_one] at h
  simpa using h

/-- mulVec 逐项展开 -/
lemma mulVec_apply' {m m' : Type} [Fintype m] [Fintype m']
    (M : Matrix m m' ℝ) (v : m' → ℝ) (i : m) : (M *ᵥ v) i = ∑ j, M i j * v j := by
  rw [Matrix.mulVec_apply, dotProduct]
  exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.row_apply])

/-- 转置 mulVec 逐项展开：(Mᵀ *ᵥ v) i = ∑ j, M j i * v j -/
lemma transpose_mulVec_apply' {m m' : Type} [Fintype m] [Fintype m']
    (M : Matrix m m' ℝ) (v : m → ℝ) (i : m') :
    (Matrix.transpose M *ᵥ v) i = ∑ j, M j i * v j := by
  rw [Matrix.mulVec_apply, dotProduct]
  exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.row_apply, Matrix.transpose_apply])

/-- u ⬝ᵥ (Mᵀ *ᵥ w) = (M *ᵥ u) ⬝ᵥ w -/
lemma dotProduct_mulVec_transpose {m m' : Type} [Fintype m] [Fintype m']
    (M : Matrix m m' ℝ) (u : m' → ℝ) (w : m → ℝ) :
    u ⬝ᵥ (Mᵀ *ᵥ w) = (M *ᵥ u) ⬝ᵥ w := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- δ 通道逐项：(G_h u) f = u(tgt f) − u(src f) -/
lemma Gh_apply (f : Face nx ny) (u : Cell nx ny → ℝ) :
    (Gh *ᵥ u) f = u (tgt f) - u (src f) := by
  rw [p1_Gh_eq_Dh, mulVec_apply', sum_Dh_apply]

/-- ḡ 可加 -/
lemma gbar_add (g g' : Rec nx ny) (f : Face nx ny) :
    gbar (g + g') f = gbar g f + gbar g' f := by
  funext j
  simp only [gbar, Pi.add_apply]
  ring

/-- 缺陷可加（D 对 (u,g) 线性） -/
lemma Dsigma_add (u v : Cell nx ny → ℝ) (g g' : Rec nx ny) (f : Face nx ny) :
    Dsigma G (u + v) (g + g') f = Dsigma G u g f + Dsigma G v g' f := by
  simp only [Dsigma, gbar_add, Matrix.mulVec_add, Pi.add_apply, add_dotProduct,
    dotProduct_add]
  ring

/-- 零恢复：D_σ(v,0) = δ_σ(v) -/
lemma Dsigma_zero_right (v : Cell nx ny → ℝ) (f : Face nx ny) :
    Dsigma G v 0 f = (Gh *ᵥ v) f := by
  simp [Dsigma, gbar]

/-- 零均值场：D_σ(0,g) = −ḡ_σ·d_σ -/
lemma Dsigma_zero_left (g : Rec nx ny) (f : Face nx ny) :
    Dsigma G 0 g f = -(gbar g f ⬝ᵥ G.dvec f) := by
  simp [Dsigma, Gh_apply]

/-! ## 0d. 极化恒等式（P1 唯一引擎） -/

/-- Blam 极化展开 -/
lemma Elam_add (g g' : Rec nx ny) :
    Elam G (g + g') = Elam G g + Blam G g g' + Elam G g' := by
  have hterm : ∀ c, (G.lam c *ᵥ (g c + g' c)) ⬝ᵥ (g c + g' c)
      = ((G.lam c *ᵥ g c) ⬝ᵥ g c)
        + (((G.lam c *ᵥ g c) ⬝ᵥ g' c) + ((G.lam c *ᵥ g' c) ⬝ᵥ g c))
        + ((G.lam c *ᵥ g' c) ⬝ᵥ g' c) := by
    intro c
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  have hkey : ∀ c, (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ (g c + g' c)) ⬝ᵥ (g c + g' c))
      = (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ g c) ⬝ᵥ g c)
        + (1/2 : ℝ) * G.vol c
          * (((G.lam c *ᵥ g c) ⬝ᵥ g' c) + ((G.lam c *ᵥ g' c) ⬝ᵥ g c))
        + (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ g' c) ⬝ᵥ g' c) := by
    intro c
    rw [hterm c]
    ring
  simp only [Elam, Blam, Pi.add_apply]
  calc ∑ c, (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ (g c + g' c)) ⬝ᵥ (g c + g' c))
      = ∑ c, ((1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ g c) ⬝ᵥ g c)
        + (1/2 : ℝ) * G.vol c
          * (((G.lam c *ᵥ g c) ⬝ᵥ g' c) + ((G.lam c *ᵥ g' c) ⬝ᵥ g c))
        + (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ g' c) ⬝ᵥ g' c)) :=
        Finset.sum_congr rfl (fun c _ => hkey c)
    _ = (∑ c, (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ g c) ⬝ᵥ g c))
        + (∑ c, (1/2 : ℝ) * G.vol c
            * (((G.lam c *ᵥ g c) ⬝ᵥ g' c) + ((G.lam c *ᵥ g' c) ⬝ᵥ g c)))
        + (∑ c, (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ g' c) ⬝ᵥ g' c)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- Estab 极化展开 -/
lemma Estab_add (g g' : Rec nx ny) :
    Estab G (g + g') = Estab G g + Bstab G g g' + Estab G g' := by
  have hterm : ∀ c, (G.stab c *ᵥ (g c + g' c)) ⬝ᵥ (g c + g' c)
      = ((G.stab c *ᵥ g c) ⬝ᵥ g c)
        + (((G.stab c *ᵥ g c) ⬝ᵥ g' c) + ((G.stab c *ᵥ g' c) ⬝ᵥ g c))
        + ((G.stab c *ᵥ g' c) ⬝ᵥ g' c) := by
    intro c
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  have hkey : ∀ c, (1/2 : ℝ) * ((G.stab c *ᵥ (g c + g' c)) ⬝ᵥ (g c + g' c))
      = (1/2 : ℝ) * ((G.stab c *ᵥ g c) ⬝ᵥ g c)
        + (1/2 : ℝ) * (((G.stab c *ᵥ g c) ⬝ᵥ g' c) + ((G.stab c *ᵥ g' c) ⬝ᵥ g c))
        + (1/2 : ℝ) * ((G.stab c *ᵥ g' c) ⬝ᵥ g' c) := by
    intro c
    rw [hterm c]
    ring
  simp only [Estab, Bstab, Pi.add_apply]
  calc ∑ c, (1/2 : ℝ) * ((G.stab c *ᵥ (g c + g' c)) ⬝ᵥ (g c + g' c))
      = ∑ c, ((1/2 : ℝ) * ((G.stab c *ᵥ g c) ⬝ᵥ g c)
        + (1/2 : ℝ) * (((G.stab c *ᵥ g c) ⬝ᵥ g' c) + ((G.stab c *ᵥ g' c) ⬝ᵥ g c))
        + (1/2 : ℝ) * ((G.stab c *ᵥ g' c) ⬝ᵥ g' c)) :=
        Finset.sum_congr rfl (fun c _ => hkey c)
    _ = (∑ c, (1/2 : ℝ) * ((G.stab c *ᵥ g c) ⬝ᵥ g c))
        + (∑ c, (1/2 : ℝ)
            * (((G.stab c *ᵥ g c) ⬝ᵥ g' c) + ((G.stab c *ᵥ g' c) ⬝ᵥ g c)))
        + (∑ c, (1/2 : ℝ) * ((G.stab c *ᵥ g' c) ⬝ᵥ g' c)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- Edef 极化展开 -/
lemma Edef_add (u v : Cell nx ny → ℝ) (g g' : Rec nx ny) :
    Edef G (u + v) (g + g') = Edef G u g + Bdef G u g v g' + Edef G v g' := by
  have hterm : ∀ f, (Dsigma G (u + v) (g + g') f)^2
      = (Dsigma G u g f)^2 + 2 * (Dsigma G u g f * Dsigma G v g' f)
        + (Dsigma G v g' f)^2 := by
    intro f
    rw [Dsigma_add]
    ring
  have hkey : ∀ f, (1/2 : ℝ) * G.w f * (Dsigma G (u + v) (g + g') f)^2
      = (1/2 : ℝ) * G.w f * (Dsigma G u g f)^2
        + G.w f * Dsigma G u g f * Dsigma G v g' f
        + (1/2 : ℝ) * G.w f * (Dsigma G v g' f)^2 := by
    intro f
    rw [hterm f]
    ring
  simp only [Edef, Bdef]
  calc ∑ f, (1/2 : ℝ) * G.w f * (Dsigma G (u + v) (g + g') f)^2
      = ∑ f, ((1/2 : ℝ) * G.w f * (Dsigma G u g f)^2
        + G.w f * Dsigma G u g f * Dsigma G v g' f
        + (1/2 : ℝ) * G.w f * (Dsigma G v g' f)^2) :=
        Finset.sum_congr rfl (fun f _ => hkey f)
    _ = (∑ f, (1/2 : ℝ) * G.w f * (Dsigma G u g f)^2)
        + (∑ f, G.w f * Dsigma G u g f * Dsigma G v g' f)
        + (∑ f, (1/2 : ℝ) * G.w f * (Dsigma G v g' f)^2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- **极化双线性骨架**：Ê(u+v,g+g') = Ê(u,g) + B((u,g),(v,g')) + Ê(v,g') -/
theorem Ehat_add (u v : Cell nx ny → ℝ) (g g' : Rec nx ny) :
    Ehat G (u + v) (g + g') = Ehat G u g + Bform G u g v g' + Ehat G v g' := by
  simp only [Ehat, Bform, Elam_add, Edef_add, Estab_add]
  abel

/-- Blam 零右元 -/
lemma Blam_zero_right (g : Rec nx ny) : Blam G g 0 = 0 := by
  simp [Blam, dotProduct, Matrix.mulVec_zero]

/-- Bstab 零右元 -/
lemma Bstab_zero_right (g : Rec nx ny) : Bstab G g 0 = 0 := by
  simp [Bstab, dotProduct, Matrix.mulVec_zero]

/-- Bdef 分裂：B_D((u,g),(v,g')) = B_D((u,g),(v,0)) + B_D((u,g),(0,g')) -/
lemma Bdef_split (u : Cell nx ny → ℝ) (g : Rec nx ny) (v : Cell nx ny → ℝ) (g' : Rec nx ny) :
    Bdef G u g v g' = Bdef G u g v 0 + Bdef G u g 0 g' := by
  have hd : ∀ f, Dsigma G v 0 f + Dsigma G 0 g' f = Dsigma G v g' f := by
    intro f
    have h := Dsigma_add G v 0 0 g' f
    simpa [add_zero, zero_add] using h.symm
  simp only [Bdef]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun f _ => by rw [← hd f]; ring)

/-- B 分裂：B((u,g),(v,g')) = B((u,g),(v,0)) + B((u,g),(0,g')) -/
lemma Bform_split (u : Cell nx ny → ℝ) (g : Rec nx ny) (v : Cell nx ny → ℝ) (g' : Rec nx ny) :
    Bform G u g v g' = Bform G u g v 0 + Bform G u g 0 g' := by
  simp only [Bform]
  rw [Bdef_split]
  simp only [Blam_zero_right, Bstab_zero_right, add_zero]
  abel

/-- B 面缺陷读出：B((u,g),(v,0)) = Σ_σ w_σ D_σ(u,g) δ_σ(v) -/
lemma Bform_defect (u : Cell nx ny → ℝ) (g : Rec nx ny) (v : Cell nx ny → ℝ) :
    Bform G u g v 0 = ∑ f, G.w f * Dsigma G u g f * Dsigma G v 0 f := by
  simp [Bform, Bdef, Blam_zero_right, Bstab_zero_right]

/-! ## 1. P1：r = D_hᵀ F̂ incidence 分解（结构恒等式，先做） -/

/-- 通量常数（**变异测试点**：1 → 2 使 `p1_r_eq_DhT_fhat` 变红） -/
def fluxScale : ℝ := 1

variable (gstar : (Cell nx ny → ℝ) → Rec nx ny)

/-- 面共轭 φ_σ = ∂E/∂z_σ（包络定理收缩式：w_σ D_σ(z*)；变异点 fluxScale） -/
noncomputable def phi (u : Cell nx ny → ℝ) : Face nx ny → ℝ :=
  fun f => fluxScale * G.w f * Dsigma G u (gstar u) f

/-- 显式面通量 F̂ = φ（spec fluxRule F_σ = w_σ D_σ(z*)；面局部单值；**F̂ ≠ ∂E/∂u**） -/
noncomputable def fhat (u : Cell nx ny → ℝ) : Face nx ny → ℝ := phi G gstar u

/-- F̂ 显式公式（spec fluxRule 逐字） -/
theorem p1_flux_formula (u : Cell nx ny → ℝ) (f : Face nx ny) :
    fhat G gstar u f = fluxScale * G.w f * Dsigma G u (gstar u) f := rfl

/-- 单位胞场 -/
def ek (K : Cell nx ny) : Cell nx ny → ℝ := fun c => if c = K then (1:ℝ) else 0

/-- 凝聚能量 E(ū) = Ê(ū, z*(ū))（静态凝聚；包络定理载体） -/
noncomputable def E (u : Cell nx ny → ℝ) : ℝ := Ehat G u (gstar u)

/-- 单元残差 r = ∇_u E（有限差分梯度；E 二次 ⇒ 良定） -/
noncomputable def r (u : Cell nx ny → ℝ) : Cell nx ny → ℝ :=
  fun K => E G gstar (u + ek K) - E G gstar u - E G gstar (ek K)

/-- 单位向量点积（w ⬝ᵥ ek K = w K） -/
lemma dotProduct_ek' (w : Cell nx ny → ℝ) (K : Cell nx ny) : w ⬝ᵥ ek K = w K := by
  have h : ∀ c : Cell nx ny, w c * ek K c = (if c = K then w c else 0) := by
    intro c
    by_cases hc : c = K <;> simp [ek, hc]
  calc w ⬝ᵥ ek K = ∑ c, w c * ek K c := by simp only [dotProduct]
    _ = ∑ c, (if c = K then w c else 0) := Finset.sum_congr rfl (fun c _ => h c)
    _ = w K := sum_ite_const' K w

/-! ## 1a. 凝聚映射 binder（= A_zz⁻¹Bū 的两条性质；A_zz≻0 见 p2_Azz_pos） -/

/- FOC：z*(u) 是 Ê(u,·) 的驻点（z 向一阶变分为零；包络定理消项的来源） -/
variable (hgfoc : ∀ (u : Cell nx ny → ℝ) (w : Rec nx ny),
    Bform G u (gstar u) 0 w = 0)

/- 可加：z*(u+v) = z*(u) + z*(v)（A_zz⁻¹B 是线性映射） -/
variable (hgadd : ∀ u v : Cell nx ny → ℝ, gstar (u + v) = gstar u + gstar v)

include hgfoc hgadd in
/-- **P1 一阶变分（包络定理离散形态）**：
E(u+v) = E(u) + (D_hᵀ F̂(u))·v + E(v) —— 显式 F̂、逐面分解、无非面局部项 -/
theorem p1_first_variation (u v : Cell nx ny → ℝ) :
    E G gstar (u + v) = E G gstar u + ((Dh ᵀ *ᵥ fhat G gstar u) ⬝ᵥ v) + E G gstar v := by
  have hfs : fluxScale = 1 := rfl
  have hadd := hgadd u v
  simp only [E, hadd, Ehat_add]
  have hsplit := Bform_split G u (gstar u) v (gstar v)
  rw [hsplit, hgfoc u (gstar v), add_zero]
  have hz : ∀ f, Dsigma G v 0 f = (Dh *ᵥ v) f := by
    intro f
    rw [Dsigma_zero_right, p1_Gh_eq_Dh]
  have hdef : Bform G u (gstar u) v 0
      = ∑ f, G.w f * Dsigma G u (gstar u) f * Dsigma G v 0 f :=
    Bform_defect G u (gstar u) v
  rw [hdef]
  have hsum : (∑ f, G.w f * Dsigma G u (gstar u) f * Dsigma G v 0 f)
      = (Dh ᵀ *ᵥ fhat G gstar u) ⬝ᵥ v := by
    rw [dotProduct_comm, dotProduct_mulVec_transpose, dotProduct_comm]
    simp only [dotProduct, fhat, phi, hfs, one_mul]
    exact Finset.sum_congr rfl (fun f _ => by rw [hz f])
  rw [hsum]

include hgfoc hgadd in
/-- 契约 P1 核心：**r = D_hᵀ F̂**（F̂ 显式、面局部单值；链式法则之外由包络定理给出） -/
theorem p1_r_eq_DhT_fhat (u : Cell nx ny → ℝ) :
    r G gstar u = Dh ᵀ *ᵥ fhat G gstar u := by
  funext K
  have hfv := p1_first_variation G gstar hgfoc hgadd u (ek K)
  have hdot : (Dh ᵀ *ᵥ fhat G gstar u) K = (Dh ᵀ *ᵥ fhat G gstar u) ⬝ᵥ ek K := by
    rw [dotProduct_ek']
  simp only [r]
  rw [hdot]
  linarith [hfv]

include hgfoc hgadd in
/-- 契约③r = G_hᵀ φ（同一恒等式的契约形；φ = F̂） -/
theorem p1_r_eq_GhT_phi (u : Cell nx ny → ℝ) :
    r G gstar u = Gh ᵀ *ᵥ phi G gstar u := by
  have h := p1_r_eq_DhT_fhat G gstar hgfoc hgadd u
  simp only [fhat] at h
  rw [p1_Gh_eq_Dh]
  exact h

/-- 契约③两端反号：D_h 行在 tgt 端 +1、src 端 −1、其余 0（src ≠ tgt 时） -/
theorem p1_two_end_antisym (f : Face nx ny) (hne : src f ≠ tgt f) :
    Dh f (tgt f) = 1 ∧ Dh f (src f) = -1 ∧ ∀ c, c ≠ src f → c ≠ tgt f → Dh f c = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · show (if tgt f = tgt f then (1:ℝ) else 0) - (if src f = tgt f then 1 else 0) = 1
    rw [if_pos rfl, if_neg hne]
    norm_num
  · show (if tgt f = src f then (1:ℝ) else 0) - (if src f = src f then 1 else 0) = -1
    rw [if_neg hne.symm, if_pos rfl]
    norm_num
  · intro c hc1 hc2
    show (if tgt f = c then (1:ℝ) else 0) - (if src f = c then 1 else 0) = 0
    rw [if_neg hc2.symm, if_neg hc1.symm]
    norm_num

/-- 契约③同一 F̂_σ 进两端反号：Dh f (src f) · F̂_σ = − Dh f (tgt f) · F̂_σ -/
theorem p1_end_opposite (f : Face nx ny) (hne : src f ≠ tgt f) (u : Cell nx ny → ℝ) :
    Dh f (src f) * fhat G gstar u f = -(Dh f (tgt f) * fhat G gstar u f) := by
  obtain ⟨htgt, hsrc, _⟩ := p1_two_end_antisym f hne
  rw [hsrc, htgt]
  ring

include hgfoc hgadd in
/-- 契约③逐胞通量平衡（面局部单值：每面恰一个数，按 D_h 符号进各胞） -/
theorem p1_cell_balance (u : Cell nx ny → ℝ) (c : Cell nx ny) :
    r G gstar u c = ∑ f, Dh f c * fhat G gstar u f := by
  rw [p1_r_eq_DhT_fhat G gstar hgfoc hgadd u]
  exact transpose_mulVec_apply' Dh (fhat G gstar u) c

include hgfoc hgadd in
/-- 契约 P1 守恒（望远镜）：1ᵀ r = 0（逐面求和两胞相消） -/
theorem p1_sum_zero (u : Cell nx ny → ℝ) : ∑ c, r G gstar u c = 0 := by
  rw [p1_r_eq_DhT_fhat G gstar hgfoc hgadd u]
  have hrow : ∀ c, (Dh ᵀ *ᵥ fhat G gstar u) c
      = ∑ f, Dh f c * fhat G gstar u f :=
    fun c => transpose_mulVec_apply' Dh (fhat G gstar u) c
  simp only [hrow]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_Dh_zero, zero_mul, Finset.sum_const_zero]

/-! ## 1b. P1 ④：边界面单侧项（1D 开链影子：边界行单非零） -/

/-- 1D 开链面算子：面 k 连接胞 k−1 与 k（k = 0 与 k = m 为边界面，单侧） -/
def Ghb (m : ℕ) : Matrix (Fin (m+1)) (Fin m) ℝ :=
  fun k c => (if (k.val = c.val) then (1:ℝ) else 0) + (if (k.val = c.val + 1) then (-1:ℝ) else 0)

/-- 边界面行 = 单侧 stencil（左边界：单非零 +1 于胞 0） -/
theorem p1b_boundary_row_zero (m : ℕ) (c : Fin m) :
    Ghb m 0 c = if (c.val = 0) then (1:ℝ) else 0 := by
  have h0 : ((0 : Fin (m+1)).val : ℕ) = 0 := by simp
  have hne : (0:ℕ) ≠ c.val + 1 := by omega
  rw [Ghb, h0]
  by_cases hc : c.val = 0
  · rw [if_neg hne, if_pos hc.symm, if_pos hc]
    norm_num
  · rw [if_neg (fun hh => hc hh.symm), if_neg hne, if_neg hc]
    norm_num

/-- 边界面行 = 单侧 stencil（右边界：单非零 −1 于胞 m−1） -/
theorem p1b_boundary_row_last (m : ℕ) (c : Fin m) :
    Ghb m (Fin.last m) c = if (c.val + 1 = m) then (-1:ℝ) else 0 := by
  have hlast : ((Fin.last m).val : ℕ) = m := by simp
  have hne : m ≠ c.val := by
    intro h
    exact absurd h (ne_of_lt c.isLt).symm
  rw [Ghb, hlast]
  by_cases hc : c.val + 1 = m
  · rw [if_neg hne, if_pos hc.symm, if_pos hc]
    norm_num
  · rw [if_neg hne, if_neg (fun hh => hc hh.symm), if_neg hc]
    norm_num

/-- 契约④单侧项：左边界行至多一个非零元（F̂_b 单侧进一个胞） -/
theorem p1b_boundary_single (m : ℕ) (c c' : Fin m) :
    Ghb m 0 c ≠ 0 → Ghb m 0 c' ≠ 0 → c = c' := by
  intro h1 h2
  rw [p1b_boundary_row_zero] at h1 h2
  by_cases hc : c.val = 0 <;> by_cases hc' : c'.val = 0
  · exact Fin.eq_of_val_eq (hc.trans hc'.symm)
  · exact absurd h2 (by simp [hc'])
  · exact absurd h1 (by simp [hc])
  · exact absurd h1 (by simp [hc])

/-! ## 2. P2：ker A_h = ker G_h = 常数（binder 显式） -/

variable (hvol : ∀ c : Cell nx ny, 0 < G.vol c) (hw : ∀ f : Face nx ny, 0 < G.w f)
variable (hlam : ∀ c : Cell nx ny, (G.lam c).PosDef)
variable (hH : ∀ c : Cell nx ny, (G.stab c).PosDef)

/-- 二次型非负（A 半正定）：0 ≤ (A x)·x -/
lemma quad_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosSemidef) (x : Fin 2 → ℝ) :
    0 ≤ (A *ᵥ x) ⬝ᵥ x := by
  have h := hA.dotProduct_mulVec_nonneg x
  rw [dotProduct_comm] at h
  exact h

/-- 二次型严格正（A 正定、x ≠ 0）：0 < (A x)·x -/
lemma quad_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < (A *ᵥ x) ⬝ᵥ x := by
  have h := hA.dotProduct_mulVec_pos hx
  rw [dotProduct_comm] at h
  exact h

include hvol hlam in
/-- 梯度能被项非负 -/
lemma elam_term_nonneg (c : Cell nx ny) (g : Rec nx ny) :
    0 ≤ (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ g c) ⬝ᵥ g c) :=
  mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hvol c)))
    (quad_nonneg (hlam c).posSemidef (g c))

include hw in
/-- 面缺陷项非负 -/
lemma edef_term_nonneg (f : Face nx ny) (u : Cell nx ny → ℝ) (g : Rec nx ny) :
    0 ≤ (1/2 : ℝ) * G.w f * (Dsigma G u g f)^2 :=
  mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hw f))) (sq_nonneg _)

include hH in
/-- 稳定项非负 -/
lemma estab_term_nonneg (c : Cell nx ny) (g : Rec nx ny) :
    0 ≤ (1/2 : ℝ) * ((G.stab c *ᵥ g c) ⬝ᵥ g c) :=
  mul_nonneg (by norm_num) (quad_nonneg (hH c).posSemidef (g c))

include hvol hlam in
/-- 梯度能被项严格正（g c ≠ 0） -/
lemma elam_term_pos (c : Cell nx ny) (g : Fin 2 → ℝ) (hg : g ≠ 0) :
    0 < (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ g) ⬝ᵥ g) :=
  mul_pos (mul_pos (by norm_num) (hvol c)) (quad_pos (hlam c) hg)

include hvol hlam in
/-- Elam 非负 -/
lemma Elam_nonneg (g : Rec nx ny) : 0 ≤ Elam G g :=
  Finset.sum_nonneg fun c _ => elam_term_nonneg G hvol hlam c g

include hw in
/-- Edef 非负 -/
lemma Edef_nonneg (u : Cell nx ny → ℝ) (g : Rec nx ny) : 0 ≤ Edef G u g :=
  Finset.sum_nonneg fun f _ => edef_term_nonneg G hw f u g

include hH in
/-- Estab 非负 -/
lemma Estab_nonneg (g : Rec nx ny) : 0 ≤ Estab G g :=
  Finset.sum_nonneg fun c _ => estab_term_nonneg G hH c g

include hvol hw hlam hH in
/-- **A_zz ≻ 0 无条件**（辅助核正定 ⇒ 静态凝聚合法；k=1 梯度能已控 g 核） -/
theorem p2_Azz_pos (g : Rec nx ny) (hg : g ≠ 0) : 0 < Ehat G 0 g := by
  obtain ⟨c0, hc0⟩ := not_forall.mp (fun h => hg (funext h))
  have hle : (1/2 : ℝ) * G.vol c0 * ((G.lam c0 *ᵥ g c0) ⬝ᵥ g c0)
      ≤ ∑ c, (1/2 : ℝ) * G.vol c * ((G.lam c *ᵥ g c) ⬝ᵥ g c) :=
    Finset.single_le_sum (fun c _ => elam_term_nonneg G hvol hlam c g) (Finset.mem_univ c0)
  have hElam : 0 < Elam G g :=
    lt_of_lt_of_le (elam_term_pos G hvol hlam c0 (g c0) hc0) hle
  have hEdef : 0 ≤ Edef G 0 g := Edef_nonneg G hw 0 g
  have hEstab : 0 ≤ Estab G g := Estab_nonneg G hH g
  simp only [Ehat]
  linarith

include hvol hw hlam hH in
/-- **Ehat = 0 ↔ g = 0 ∧ G_h u = 0**（平方和结构：核论证一步到位） -/
theorem p2_Ehat_zero_iff (u : Cell nx ny → ℝ) (g : Rec nx ny) :
    Ehat G u g = 0 ↔ g = 0 ∧ Gh *ᵥ u = 0 := by
  constructor
  · intro h
    have hElam : 0 ≤ Elam G g := Elam_nonneg G hvol hlam g
    have hEdef : 0 ≤ Edef G u g := Edef_nonneg G hw u g
    have hEstab : 0 ≤ Estab G g := Estab_nonneg G hH g
    simp only [Ehat] at h
    have hElam0 : Elam G g = 0 := by linarith
    have hEdef0 : Edef G u g = 0 := by linarith
    have hg0 : ∀ c : Cell nx ny, g c = 0 := by
      intro c
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg
        (fun c' _ => elam_term_nonneg G hvol hlam c' g)).mp hElam0
      have hz := hsum c (Finset.mem_univ c)
      by_contra hne
      have hpos := elam_term_pos G hvol hlam c (g c) hne
      linarith
    have hg : g = 0 := funext hg0
    have hz : ∀ f : Face nx ny, Dsigma G u g f = 0 := by
      intro f
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg
        (fun f' _ => edef_term_nonneg G hw f' u g)).mp hEdef0
      have hp := hsum f (Finset.mem_univ f)
      have hsq : (Dsigma G u g f)^2 = 0 := by
        by_contra hne
        have hpos : 0 < (1/2 : ℝ) * G.w f * (Dsigma G u g f)^2 :=
          mul_pos (mul_pos (by norm_num) (hw f)) (sq_pos_of_ne_zero hne)
        linarith
      exact sq_eq_zero_iff.mp hsq
    have hG : Gh *ᵥ u = 0 := by
      funext f
      have h := hz f
      rw [hg, Dsigma_zero_right] at h
      exact h
    exact ⟨hg, hG⟩
  · rintro ⟨hg, hG⟩
    have hd : ∀ f : Face nx ny, Dsigma G u 0 f = 0 := by
      intro f
      rw [Dsigma_zero_right]
      exact congrFun hG f
    simp [Ehat, Elam, Edef, Estab, hg, hd]

/-- ZMod 平移归纳：v(i+1) = v i ⇒ v = 常数 -/
lemma const_of_shift {n : ℕ} [NeZero n] (v : ZMod n → ℝ) (hv : ∀ i, v (i + 1) = v i) :
    v = fun _ => v 0 := by
  funext i
  have key : ∀ k : ℕ, v (k : ZMod n) = v 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcast : ((k + 1 : ℕ) : ZMod n) = (k : ZMod n) + 1 := by push_cast; rfl
      rw [hcast, hv, ih]
  rw [← ZMod.natCast_zmod_val i]
  exact key i.val

/-- 2D 平移归纳：x 向与 y 向平移不变 ⇒ 全局常数 -/
lemma const2_of_shift (u : Cell nx ny → ℝ)
    (hx : ∀ c : Cell nx ny, u (c.1 + 1, c.2) = u c)
    (hy : ∀ c : Cell nx ny, u (c.1, c.2 + 1) = u c) :
    u = fun _ => u (0, 0) := by
  funext c
  have h1 : (fun i : ZMod nx => u (i, c.2)) = fun _ => u (0, c.2) :=
    const_of_shift _ (fun i => hx (i, c.2))
  have h2 : (fun j : ZMod ny => u (0, j)) = fun _ => u (0, 0) :=
    const_of_shift _ (fun j => hy (0, j))
  have e1 := congrFun h1 c.1
  have e2 := congrFun h2 c.2
  exact e1.trans e2

/-- 构造级核刻画：**ker G_h = 常数**（z = 0 ⇒ 逐行/列平移不变 ⇒ 全局常数；网格连通） -/
theorem p2_kerGh_eq_const (u : Cell nx ny → ℝ) :
    Gh *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · intro h
    have hshift : ∀ f : Face nx ny, u (tgt f) = u (src f) := by
      intro f
      have hf : (Gh *ᵥ u) f = 0 := by simpa using congrFun h f
      rw [Gh_apply] at hf
      linarith
    have hxshift : ∀ (i : ZMod nx) (j : ZMod ny), u (i + 1, j) = u (i, j) :=
      fun i j => hshift (Sum.inl (i, j))
    have hyshift : ∀ (i : ZMod nx) (j : ZMod ny), u (i, j + 1) = u (i, j) :=
      fun i j => hshift (Sum.inr (i, j))
    refine ⟨u (0, 0), ?_⟩
    exact const2_of_shift (u := u) (fun c => hxshift c.1 c.2) (fun c => hyshift c.1 c.2)
  · rintro ⟨c, rfl⟩
    funext f
    rw [Gh_apply]
    simp

include hgfoc hgadd hvol hw hlam hH in
/-- 契约形 P2：**ker A_h = ker G_h**（A_h = G_hᵀ W̄ G_h；凝聚后 E = 0 ↔ G_h u = 0） -/
theorem p2_kerA_eq_kerGh (u : Cell nx ny → ℝ) :
    E G gstar u = 0 ↔ Gh *ᵥ u = 0 := by
  constructor
  · intro h
    exact ((p2_Ehat_zero_iff G hvol hw hlam hH u (gstar u)).mp h).2
  · intro hG
    have hz : gstar u = 0 := by
      have hfo := hgfoc u (gstar u)
      have hd : ∀ f : Face nx ny, Dsigma G u (gstar u) f = Dsigma G 0 (gstar u) f := by
        intro f
        have h1 : (Gh *ᵥ u) f = 0 := congrFun hG f
        have h2 : (Gh *ᵥ (0 : Cell nx ny → ℝ)) f = 0 := by simp
        simp only [Dsigma, h1, h2]
      have hBdef : Bdef G u (gstar u) 0 (gstar u)
          = ∑ f, G.w f * (Dsigma G u (gstar u) f)^2 := by
        simp only [Bdef]
        exact Finset.sum_congr rfl (fun f _ => by rw [hd f]; ring)
      have hBlam : Blam G (gstar u) (gstar u)
          = ∑ c, G.vol c * ((G.lam c *ᵥ gstar u c) ⬝ᵥ gstar u c) := by
        simp only [Blam]
        exact Finset.sum_congr rfl (fun c _ => by ring)
      have hBstab : Bstab G (gstar u) (gstar u)
          = ∑ c, ((G.stab c *ᵥ gstar u c) ⬝ᵥ gstar u c) := by
        simp only [Bstab]
        exact Finset.sum_congr rfl (fun c _ => by ring)
      have hnonneg : 0 ≤ ∑ f, G.w f * (Dsigma G u (gstar u) f)^2 := by
        apply Finset.sum_nonneg
        intro f _
        exact mul_nonneg (le_of_lt (hw f)) (sq_nonneg _)
      have hnonneg2 : 0 ≤ ∑ c, G.vol c * ((G.lam c *ᵥ gstar u c) ⬝ᵥ gstar u c) := by
        apply Finset.sum_nonneg
        intro c _
        exact mul_nonneg (le_of_lt (hvol c))
          (quad_nonneg (hlam c).posSemidef (gstar u c))
      have hnonneg3 : 0 ≤ ∑ c, ((G.stab c *ᵥ gstar u c) ⬝ᵥ gstar u c) := by
        apply Finset.sum_nonneg
        intro c _
        exact quad_nonneg (hH c).posSemidef (gstar u c)
      rw [Bform, hBdef, hBlam, hBstab] at hfo
      have hBlam0 : (∑ c, G.vol c * ((G.lam c *ᵥ gstar u c) ⬝ᵥ gstar u c)) = 0 := by
        linarith
      have hg0 : ∀ c : Cell nx ny, gstar u c = 0 := by
        intro c
        have hnonnegc : ∀ c' : Cell nx ny,
            0 ≤ G.vol c' * ((G.lam c' *ᵥ gstar u c') ⬝ᵥ gstar u c') := fun c' =>
          mul_nonneg (le_of_lt (hvol c'))
            (quad_nonneg (hlam c').posSemidef (gstar u c'))
        have hsum := (Finset.sum_eq_zero_iff_of_nonneg
          (fun c' _ => hnonnegc c')).mp hBlam0
        have hz' := hsum c (Finset.mem_univ c)
        by_contra hne
        have hpos : 0 < G.vol c * ((G.lam c *ᵥ gstar u c) ⬝ᵥ gstar u c) :=
          mul_pos (hvol c) (quad_pos (hlam c) hne)
        linarith
      exact funext hg0
    rw [E, hz]
    exact (p2_Ehat_zero_iff G hvol hw hlam hH u 0).mpr ⟨rfl, hG⟩

include hgfoc hgadd hvol hw hlam hH in
/-- 合成核刻画：**ker A_h = ker G_h = 常数**（周期 = PSD + 常数核） -/
theorem p2_kerA_eq_const (u : Cell nx ny → ℝ) :
    E G gstar u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  rw [p2_kerA_eq_kerGh G gstar hgfoc hgadd hvol hw hlam hH]
  exact p2_kerGh_eq_const u

include hgfoc hgadd in
/-- Schur 对称 = 能量的输出：Hessian 对称 r(u)·v = r(v)·u（W̄ 对称） -/
theorem p2_hessian_symm (u v : Cell nx ny → ℝ) :
    r G gstar u ⬝ᵥ v = r G gstar v ⬝ᵥ u := by
  rw [p1_r_eq_DhT_fhat G gstar hgfoc hgadd u, p1_r_eq_DhT_fhat G gstar hgfoc hgadd v]
  have h1 := p1_first_variation G gstar hgfoc hgadd u v
  have h2 := p1_first_variation G gstar hgfoc hgadd v u
  rw [add_comm v u] at h2
  linarith

include hvol hw hlam hH in
/-- A_h 半正定：Ê(ū,g) ≥ 0（W̄ 半正定） -/
theorem p2_psd (g : Rec nx ny) (u : Cell nx ny → ℝ) : 0 ≤ Ehat G u g := by
  have hElam : 0 ≤ Elam G g := Elam_nonneg G hvol hlam g
  have hEdef : 0 ≤ Edef G u g := Edef_nonneg G hw u g
  have hEstab : 0 ≤ Estab G g := Estab_nonneg G hH g
  simp only [Ehat]
  linarith

include hgfoc hgadd hvol hw hlam hH in
/-- 零均值商空间 SPD：Σ ū = 0 ∧ E = 0 ⇒ ū = 0（Dirichlet/零均值才谈严格正定） -/
theorem p2_zero_mean_spd (u : Cell nx ny → ℝ)
    (hsum : ∑ c : Cell nx ny, u c = 0) (hE : E G gstar u = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := (p2_kerA_eq_const G gstar hgfoc hgadd hvol hw hlam hH u).mp hE
  have hs := hsum
  rw [hc] at hs
  have hcard : (Fintype.card (Cell nx ny) : ℝ) * c = 0 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hs
  have hne : (Fintype.card (Cell nx ny) : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card (Cell nx ny) :=
      Fintype.card_pos_iff.mpr ⟨((0 : ZMod nx), (0 : ZMod ny))⟩
    exact_mod_cast hpos.ne'
  have hc0 : c = 0 := (mul_eq_zero.mp hcard).resolve_left hne
  rw [hc, hc0]
  funext x
  rfl

/-- 双和展开：v ⬝ᵥ (M *ᵥ v) = Σ_i Σ_j v i * M i j * v j -/
lemma dotProduct_mulVec_exp {m : Type} [Fintype m] (v : m → ℝ) (M : Matrix m m ℝ) :
    v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, v i * M i j * v j := by
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Finset.mul_sum, mul_assoc]

/-- 均匀稳定（广义特征值口径，禁裸 λ_min）：Loewner 序 binder ⇒ 广义 Rayleigh 商界。
h 一致下界 α>0 由 binder 承载（雾区 F-4：κ(S)=O(w̄)；罚极限与良条件互斥） -/
theorem p2_stability_generalized
    {m : Type} [Fintype m]
    (Wh Hh : Matrix m m ℝ) (α β : ℝ)
    (hlo : Matrix.PosSemidef (Wh - α • Hh)) (hhi : Matrix.PosSemidef (β • Hh - Wh))
    (v : m → ℝ) :
    α * (v ⬝ᵥ (Hh *ᵥ v)) ≤ v ⬝ᵥ (Wh *ᵥ v) ∧ v ⬝ᵥ (Wh *ᵥ v) ≤ β * (v ⬝ᵥ (Hh *ᵥ v)) := by
  have key1 : v ⬝ᵥ ((Wh - α • Hh) *ᵥ v) = v ⬝ᵥ (Wh *ᵥ v) - α * (v ⬝ᵥ (Hh *ᵥ v)) := by
    rw [dotProduct_mulVec_exp v (Wh - α • Hh), dotProduct_mulVec_exp v Wh,
      dotProduct_mulVec_exp v Hh]
    have hentry : ∀ i j : m, (Wh - α • Hh) i j = Wh i j - α * Hh i j := by
      intro i j
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i j : m, v i * ((Wh - α • Hh) i j) * v j
        = v i * Wh i j * v j - α * (v i * Hh i j * v j) := by
      intro i j
      rw [hentry]
      ring
    have hstep : (∑ i, ∑ j, v i * ((Wh - α • Hh) i j) * v j)
        = ∑ i, ∑ j, (v i * Wh i j * v j - α * (v i * Hh i j * v j)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm i j))
    rw [hstep]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have key2 : v ⬝ᵥ ((β • Hh - Wh) *ᵥ v) = β * (v ⬝ᵥ (Hh *ᵥ v)) - v ⬝ᵥ (Wh *ᵥ v) := by
    rw [dotProduct_mulVec_exp v (β • Hh - Wh), dotProduct_mulVec_exp v Hh,
      dotProduct_mulVec_exp v Wh]
    have hentry : ∀ i j : m, (β • Hh - Wh) i j = β * Hh i j - Wh i j := by
      intro i j
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i j : m, v i * ((β • Hh - Wh) i j) * v j
        = β * (v i * Hh i j * v j) - v i * Wh i j * v j := by
      intro i j
      rw [hentry]
      ring
    have hstep : (∑ i, ∑ j, v i * ((β • Hh - Wh) i j) * v j)
        = ∑ i, ∑ j, (β * (v i * Hh i j * v j) - v i * Wh i j * v j) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm i j))
    rw [hstep]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : 0 ≤ v ⬝ᵥ (Wh *ᵥ v) - α * (v ⬝ᵥ (Hh *ᵥ v)) := by
    rw [← key1]
    exact hlo.dotProduct_mulVec_nonneg v
  have h2 : 0 ≤ β * (v ⬝ᵥ (Hh *ᵥ v)) - v ⬝ᵥ (Wh *ᵥ v) := by
    rw [← key2]
    exact hhi.dotProduct_mulVec_nonneg v
  constructor <;> linarith

/-! ## 3. P3：复现定理（受约束极限 patch test） -/

variable (hd : ∀ f : Face nx ny, G.dvec f = G.xpos (tgt f) - G.xpos (src f))

include hd in
/-- **仿射缺陷恒零**（任意网格）：u 仿射、g = ∇u ⇒ D_σ = δ_σ − ∇u·d_σ = 0（spec P3 第一条） -/
theorem p3_affine_defect_zero (u0 : ℝ) (p : Fin 2 → ℝ) (f : Face nx ny) :
    Dsigma G (fun c => u0 + p ⬝ᵥ G.xpos c) (fun _ => p) f = 0 := by
  have hbar : gbar (fun _ => p) f = p := by
    funext j
    simp only [gbar]
    ring
  simp only [Dsigma, Gh_apply, hbar, hd f, dotProduct_sub]
  ring

/-! ## 3b. 单胞受约束极限 E–L 方程 ⟺ 网格恒等式（雾区 F-2 机器化） -/

section PatchTest

variable {n : ℕ}
variable (area : Fin n → ℝ) (nrm : Fin n → Fin 2 → ℝ) (d : Fin n → Fin 2 → ℝ)
variable (vol : ℝ) (lam : Matrix (Fin 2) (Fin 2) ℝ)

/-- 受约束极限通量（乘子）λ_i(p) = |σ_i| n̂_i·Λ p（spec §5：F_σ = λ_σ） -/
def fluxMult (p : Fin 2 → ℝ) (i : Fin n) : ℝ :=
  area i * (nrm i ⬝ᵥ (lam *ᵥ p))

/-- 网格恒等式 Σ_σ |σ| d⊗n̂ = κ|K|I 的收缩形：Σ_i (|σ_i| (n̂_i·q)) d_i = (κ vol) · q -/
def GeomId (κ : ℝ) : Prop :=
  ∀ q : Fin 2 → ℝ, ∑ i, (area i * (nrm i ⬝ᵥ q)) • d i = (κ * vol) • q

include lam in
/-- **P3 g-方程**：hgeom ⇒ |K|Λp = ½ Σ λ_i d_i（受约束极限 E–L 第一方程） -/
theorem p3_el_g (hgeom : GeomId area nrm d vol 2) (p : Fin 2 → ℝ) :
    ∑ i, ((1/2 : ℝ) * fluxMult area nrm lam p i) • d i = vol • (lam *ᵥ p) := by
  have h := hgeom (lam *ᵥ p)
  have hsum : (∑ i, ((1/2 : ℝ) * fluxMult area nrm lam p i) • d i)
      = (1/2 : ℝ) • (∑ i, (area i * (nrm i ⬝ᵥ (lam *ᵥ p))) • d i) := by
    simp only [fluxMult]
    calc ∑ i, ((1/2 : ℝ) * (area i * (nrm i ⬝ᵥ (lam *ᵥ p)))) • d i
        = ∑ i, (1/2 : ℝ) • ((area i * (nrm i ⬝ᵥ (lam *ᵥ p))) • d i) :=
          Finset.sum_congr rfl (fun i _ => by rw [← smul_smul])
      _ = (1/2 : ℝ) • ∑ i, (area i * (nrm i ⬝ᵥ (lam *ᵥ p))) • d i := by
          rw [← Finset.smul_sum]
  rw [hsum, h, smul_smul]
  rw [show ((1/2 : ℝ) * (2 * vol)) = vol by ring]

/-- **P3 u-方程**：hclosed ⇒ Σ λ_i = 0（受约束极限 E–L 第二方程；闭曲面） -/
theorem p3_el_u (hclosed : ∑ i, area i • nrm i = 0) (p : Fin 2 → ℝ) :
    ∑ i, fluxMult area nrm lam p i = 0 := by
  have hstep : ∑ i, fluxMult area nrm lam p i
      = (∑ i, area i • nrm i) ⬝ᵥ (lam *ᵥ p) := by
    simp only [fluxMult]
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl
      (fun i _ => by rw [smul_dotProduct, smul_eq_mul])
  rw [hstep, hclosed]
  simp

/-- **P3 复现定理**（受约束极限）：仿射态（g=∇u=p，F=λ）两 E–L 方程同时满足（hgeom + hclosed） -/
theorem p3_reproduction (hgeom : GeomId area nrm d vol 2)
    (hclosed : ∑ i, area i • nrm i = 0) (p : Fin 2 → ℝ) :
    (∑ i, ((1/2 : ℝ) * fluxMult area nrm lam p i) • d i = vol • (lam *ᵥ p))
      ∧ (∑ i, fluxMult area nrm lam p i = 0) :=
  ⟨p3_el_g area nrm d vol lam hgeom p, p3_el_u area nrm lam hclosed p⟩

/-- **sharp 等价（F-2 机器化）**：复现对一切 Λ,p 成立 ⇒ 网格恒等式（取 Λ = I） -/
theorem p3_hgeom_of_el (hel : ∀ (lam' : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ),
    ∑ i, ((1/2 : ℝ) * fluxMult area nrm lam' p i) • d i = vol • (lam' *ᵥ p)) :
    GeomId area nrm d vol 2 := by
  intro q
  have h1 := hel 1 q
  have h1' : (∑ i, ((1/2 : ℝ) * fluxMult area nrm 1 q i) • d i) = vol • q := by
    rw [h1, Matrix.one_mulVec]
  have h2 : (∑ i, (area i * (nrm i ⬝ᵥ q)) • d i)
      = (2 : ℝ) • (∑ i, ((1/2 : ℝ) * fluxMult area nrm 1 q i) • d i) := by
    simp only [fluxMult, Matrix.one_mulVec]
    calc ∑ i, (area i * (nrm i ⬝ᵥ q)) • d i
        = ∑ i, (2 : ℝ) • (((1/2 : ℝ) * (area i * (nrm i ⬝ᵥ q))) • d i) :=
          Finset.sum_congr rfl (fun i _ => by
            have hi : (2 : ℝ) • (((1/2 : ℝ) * (area i * (nrm i ⬝ᵥ q))) • d i)
                = (area i * (nrm i ⬝ᵥ q)) • d i := by
              rw [smul_smul]
              congr 1
              ring
            exact hi.symm)
      _ = (2 : ℝ) • ∑ i, (((1/2 : ℝ) * (area i * (nrm i ⬝ᵥ q))) • d i) := by
          rw [← Finset.smul_sum]
  rw [h2, h1', smul_smul]

/-- **P3 等价定理**：hgeom ⟺ 两 E–L 方程对一切 Λ,p 成立（复现 ⟺ 网格恒等式） -/
theorem p3_hgeom_iff :
    GeomId area nrm d vol 2 ↔
      ∀ (lam' : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ),
        ∑ i, ((1/2 : ℝ) * fluxMult area nrm lam' p i) • d i = vol • (lam' *ᵥ p) :=
  ⟨fun hgeom lam' p => p3_el_g area nrm d vol lam' hgeom p,
    fun hel => p3_hgeom_of_el area nrm d vol hel⟩

end PatchTest

/-! ## 4. P4：定标律（无手调参数结构；h-定标 = 唯一“参数对”） -/

/-- P4 定标律（spec parameters）：w_σ = ω̂ Λ_σ h_σ^{−2} -/
noncomputable def w_of (om lam h : ℝ) : ℝ := om * lam * h^(-2:ℤ)

/-- 定标律恒等式：w h² = ω̂Λ（h^{-2} 幂次由密度计数定出；ω̂ 归一未证，雾区 F-1） -/
theorem p4_weight_scaling (om lam h : ℝ) (hh : 0 < h) :
    w_of om lam h * h^2 = om * lam := by
  have hz : h^(-2:ℤ) * h^2 = 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hh.ne')
  simp only [w_of]
  calc om * lam * h^(-2:ℤ) * h^2 = om * lam * (h^(-2:ℤ) * h^2) := by ring
    _ = om * lam * 1 := by rw [hz]
    _ = om * lam := by ring

/-! ## 5. 公理审计（#print axioms 仅标准三公理） -/

#print axioms p1_first_variation
#print axioms p1_r_eq_DhT_fhat
#print axioms p1_r_eq_GhT_phi
#print axioms p1_end_opposite
#print axioms p1_cell_balance
#print axioms p1_sum_zero
#print axioms p1b_boundary_single
#print axioms p2_Azz_pos
#print axioms p2_Ehat_zero_iff
#print axioms p2_kerGh_eq_const
#print axioms p2_kerA_eq_kerGh
#print axioms p2_kerA_eq_const
#print axioms p2_hessian_symm
#print axioms p2_psd
#print axioms p2_zero_mean_spd
#print axioms p2_stability_generalized
#print axioms p3_affine_defect_zero
#print axioms p3_el_g
#print axioms p3_el_u
#print axioms p3_reproduction
#print axioms p3_hgeom_iff
#print axioms p4_weight_scaling

end ProbeAug2
