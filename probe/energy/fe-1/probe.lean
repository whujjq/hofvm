import Mathlib

open scoped Matrix

/-!
# probe/energy/fe-1/probe.lean —— 面矩 enrichment 能量（P2-exact Gram + 面-面交叉项）

候选规格 `probe/energy/fe-1/spec.md`；数学论证 `probe/energy/fe-1/proof-sketch.md`。
契约口径（全程一致，禁用「F = ∂E/∂u」旧口径）：
**z = G_h u**（有向面变量）· **φ = ∂E/∂z**（面共轭，显式收缩式构造）· **r = ∇_u E = G_hᵀφ**（单元残差）。
**P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂**（面局部单值、两端反号、边界面单侧项）——
链式法则本身不给出这个分解。**F̂ = −φ|跳跃，F̂ ≠ ∂E/∂u**。
SPD 口径：A_h = G_hᵀ W_h G_h；对称 = W_h 对称，半正定 = W_h 半正定；
严格正定须核刻画 ker A_h = ker G_h = 常数（周期 = PSD + 常数核；零均值商空间才谈 SPD）。
均匀稳定 = 对参考离散 H1/Gram 的广义特征值下界（Loewner → 广义 Rayleigh），禁裸欧氏 λ_min。

**fe-1 实际方程（spec energy 节逐字，非简化替身）**：E(ū, m) = ½ Σ_K E_K，
E_K = Σ_{σ,τ ∈ E_K} ξ_{K,σ}ᵀ G^K_{στ} ξ_{K,τ}，ξ_{K,σ} = (ε_{Kσ} j_σ, m_σ) ∈ ℝ³（k=2 面矩组），
G^K_{στ} = ∫_K (∇φ_{K,σ})ᵀΛ(∇φ_{K,τ}) dx 为**局部** Gram 块（σ ≠ τ = 面-面交叉项）。
Lean 例化：局部面指标 lface（每胞 4 面）× 分量 Comp = Option (Fin 2)（none=跳跃、some r=面矩）；
局部 Gram 块 `GK c : Matrix (Fin 4 × Comp) (Fin 4 × Comp) ℝ`（12×12 局部空间，非全空间替身）；
sgnL 只给跳跃分量带 ε（面矩两侧同号共享，取向翻转进 ε 结构）。

## 数学论证（规则 1；全文见 proof-sketch.md）

**P1**：E 对 u 的依赖只经 j = G_h u（m 独立）⇒ r = G_hᵀφ^j；F̂ := −φ^j，G_h = −D_h ⇒
r = D_hᵀ F̂ 逐字。两端反号 = D_h 行符号结构；逐胞 = FV 通量差；1ᵀr = 0；
边界面单侧（1D 开链影子 Ghb）；面矩驻值 φ(f, some r) = 0 = 逐面平衡。
**P2**：binder hGK（unisolvency + Λ ≻ 0 ⇒ 局部 Gram 正定）⇒ E = 0 ↔ ∀K ξ_K = 0
⇒（关联覆盖 + 退化面 j=0 自动）j = 0 ∧ m = 0 ⇒（连通，ZMod 平移归纳）u 常数
⇒ ker(全能量) = {(常数, 0)}（核维数 1）；契约形 ker A_h = ker G_h（binder hW : W_h.PosDef）；
零均值商空间 SPD；均匀稳定 = Loewner binder → 广义 Rayleigh 商界。
**P3**：交叉项显式展开（δ²ū δ²v̄ = j₊j'₊ + j₋j'₋ − j₊j'₋ − j₋j'₊，系数 −1/(12h)）+
逐胞精确 ∫_{胞} p'q' = (u₊−u₋)(v₊−v₋)/(4h) + (δ²u)(δ²v)/(12h)（误差恒零）+ 全局求和 = ∫。
**P4**：γ = 1/12 由对一切 p,q ∈ P₂ 精确唯一强制（零自由参数）。

变异测试：`a1d := a1dGen (1/12)` 的常数 1/12 → 1/20 ⇒ p3_a1d_reproduction 变红（mutation-test.log）。
-/

namespace ProbeFe1

/-! ## 0. 2D Cartesian 周期张量网格：胞/面/关联矩阵（与 anq-1 同基座） -/

variable {nx ny : ℕ}

/-- 胞：周期张量网格的胞平均索引 -/
abbrev Cell (nx ny : ℕ) := ZMod nx × ZMod ny
/-- x-面 (i+1/2,j) 认同于 (i,j) -/
abbrev XFace (nx ny : ℕ) := ZMod nx × ZMod ny
/-- y-面 (i,j+1/2) 认同于 (i,j) -/
abbrev YFace (nx ny : ℕ) := ZMod nx × ZMod ny
/-- 全部面 = x-面 ⊕ y-面 -/
abbrev Face (nx ny : ℕ) := XFace nx ny ⊕ YFace nx ny

def src : Face nx ny → Cell nx ny
  | Sum.inl x => x
  | Sum.inr y => y

/-- 面的 tgt 端（ε = −1 侧） -/
def tgt : Face nx ny → Cell nx ny
  | Sum.inl x => (x.1 + 1, x.2)
  | Sum.inr y => (y.1, y.2 + 1)

/-- 关联矩阵 D_h：D_h f c = ε_{cf} = [src f = c] − [tgt f = c] -/
def Dh : Matrix (Face nx ny) (Cell nx ny) ℝ :=
  fun f c => (if src f = c then (1:ℝ) else 0) - (if tgt f = c then (1:ℝ) else 0)

/-- 有向面变量算子 G_h := −D_h（z = G_h u） -/
def Gh : Matrix (Face nx ny) (Cell nx ny) ℝ := -Dh

variable [NeZero nx] [NeZero ny]

/-! ## 0b. 面数据空间（fe-1 enrichment：跳跃 + k=2 面矩） -/

/-- 面数据分量：none = 跳跃 j，some r = 面矩 m^r（k = 2） -/
abbrev Comp := Option (Fin 2)
/-- 全局面数据空间：每面 1+k = 3 分量（fe-1 面矩 enrichment） -/
abbrev FD (nx ny : ℕ) := Face nx ny × Comp
/-- 面矩组（独立局部变量，hybrid/HDG 型；两侧同号共享） -/
abbrev Mom (nx ny : ℕ) := Face nx ny → Fin 2 → ℝ

/-- 有向面变量 z = (j, m)：跳跃 j = G_h u（由胞平均决定），面矩 m 独立 -/
def zfd (u : Cell nx ny → ℝ) (m : Mom nx ny) : FD nx ny → ℝ :=
  fun fd => fd.2.elim ((Gh *ᵥ u) fd.1) (fun r => m fd.1 r)

/-- 胞 c 的 4 个局部面（fe-1 的 E_K 面集）：x⁻、x⁺、y⁻、y⁺ -/
def lface : Cell nx ny → Fin 4 → Face nx ny := fun c i =>
  if i = 0 then Sum.inl (c.1 - 1, c.2)
  else if i = 1 then Sum.inl c
  else if i = 2 then Sum.inr (c.1, c.2 - 1)
  else Sum.inr c

/-- 单元侧关联符号 ε_{cσ} = [tgt σ = c] − [src σ = c] = G_h σ c -/
def eps (c : Cell nx ny) (f : Face nx ny) : ℝ := Gh f c

/-- 局部面数据符号：跳跃分量带 ε（两端反号进 ε 结构），面矩分量同号共享 -/
def sgnL (c : Cell nx ny) (i : Fin 4 × Comp) : ℝ :=
  i.2.elim (Gh (lface c i.1) c) (fun _ => (1:ℝ))

/-- 单元局部面数据 ξ_{K,σ} = (ε_{Kσ} j_σ, m_σ)：fe-1 能量的实际变量 -/
def lkv (c : Cell nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny) : (Fin 4 × Comp) → ℝ :=
  fun i => sgnL c i * zfd u m (lface c i.1, i.2)

/-- 局部 Gram 块 G^K_{στ} = ∫_K (∇φ_{K,σ})ᵀ Λ (∇φ_{K,τ}) dx 的离散载体（12×12 局部空间）：
σ ≠ τ 的面-面交叉项 = 非对角块；unisolvency + Λ ≻ 0 ⇒ PosDef（P2 binder） -/
abbrev Gram (nx ny : ℕ) := Cell nx ny → Matrix (Fin 4 × Comp) (Fin 4 × Comp) ℝ

/-- fe-1 总能量 E(ū,m) = ½ Σ_K E_K，E_K = Σ_{σ,τ∈E_K} ξ_{K,σ}ᵀ G^K_{στ} ξ_{K,τ}（含面-面交叉项） -/
noncomputable def Eu (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny) : ℝ :=
  (1/2 : ℝ) * ∑ c : Cell nx ny, (lkv c u m) ⬝ᵥ (GK c *ᵥ lkv c u m)

/-- 面共轭 φ = ∂E/∂z 的显式收缩式（不借 ∂ 记号冒充）：
φ(fd) = Σ_c Σ_i [(lface c i.1, i.2) = fd] · sgnL c i · (GK c · ξ_c) i
（E 对 z(fd) 的偏导；对称块下即梯度） -/
noncomputable def phi (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny) : FD nx ny → ℝ :=
  fun fd => ∑ c : Cell nx ny, ∑ i : Fin 4 × Comp,
    (if (lface c i.1, i.2) = fd then sgnL c i * (GK c *ᵥ lkv c u m) i else 0)

/-- φ 的跳跃分量（面共轭作用于 j 方向） -/
noncomputable def phiJ (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny) : Face nx ny → ℝ :=
  fun f => phi GK u m (f, none)

/-- 面通量 F̂ := −φ|跳跃（面局部单值：每面一个数、两端共享同一公式；**F̂ ≠ ∂E/∂u**） -/
noncomputable def fhat (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny) : Face nx ny → ℝ :=
  - phiJ GK u m

/-- 单元残差 r = ∇_u E = G_hᵀ φ -/
noncomputable def rvec (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny) : Cell nx ny → ℝ :=
  Gh ᵀ *ᵥ phiJ GK u m

/-- 装配算子 A_h = G_hᵀ W_h G_h 的链式作用形（绕 CStarMatrix 矩阵乘实例坑，anq-1 教训） -/
def Ah (Wh : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : Cell nx ny → ℝ :=
  Gh ᵀ *ᵥ (Wh *ᵥ (Gh *ᵥ u))

/-- 面矩驻值条件（spec fluxRule：G^r_σ := ∂E/∂m^r_σ = 0） -/
noncomputable def momentStationary (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny) : Prop :=
  ∀ f : Face nx ny, ∀ r : Fin 2, phi GK u m (f, some r) = 0

/-! ## 0c. 和式/点积小引理（anq-1 同款，避 kabstract 键配坑） -/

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

/-- D_h 行作用：∑_c D_h f c · u c = u(src f) − u(tgt f) -/
lemma sum_Dh_apply (f : Face nx ny) (u : Cell nx ny → ℝ) :
    ∑ c, Dh f c * u c = u (src f) - u (tgt f) := by
  have h1 : ∀ c, Dh f c * u c
      = (if src f = c then u c else 0) - (if tgt f = c then u c else 0) := by
    intro c
    by_cases hs : src f = c <;> by_cases ht : tgt f = c <;> simp [Dh, hs, ht]
  calc ∑ c, Dh f c * u c
      = ∑ c, ((if src f = c then u c else 0) - (if tgt f = c then u c else 0)) :=
        Finset.sum_congr rfl (fun c _ => h1 c)
    _ = (∑ c, (if src f = c then u c else 0)) - ∑ c, (if tgt f = c then u c else 0) :=
        Finset.sum_sub_distrib _ _
    _ = u (src f) - u (tgt f) := by rw [sum_ite_const, sum_ite_const]

/-- 每面关联符号和为零（守恒的组合源头） -/
lemma sum_Dh_zero (f : Face nx ny) : ∑ c, Dh f c = 0 := by
  have h := sum_Dh_apply f (fun _ => (1:ℝ))
  simp only [mul_one] at h
  simpa using h

lemma dotProduct_zero_right' {m : Type} [Fintype m] (v : m → ℝ) : v ⬝ᵥ (0 : m → ℝ) = 0 := by
  simp [dotProduct]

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

/-- 契约：G_h = −D_h 逐字 -/
theorem p1_Gh_eq_neg_Dh : Gh (nx := nx) (ny := ny) = -Dh := rfl

/-- z 的跳跃分量逐项：z(u,m)(f, none) = u(tgt f) − u(src f) -/
lemma zfd_none_apply (u : Cell nx ny → ℝ) (m : Mom nx ny) (f : Face nx ny) :
    zfd u m (f, none) = u (tgt f) - u (src f) := by
  show (Gh *ᵥ u) f = _
  have h1 : (Dh *ᵥ u) f = u (src f) - u (tgt f) := by
    rw [mulVec_apply', sum_Dh_apply]
  have h2 : (Gh *ᵥ u) f = -((Dh *ᵥ u) f) := by
    rw [p1_Gh_eq_neg_Dh, Matrix.neg_mulVec, Pi.neg_apply]
  rw [h2, h1]
  ring

/-! ## 1. P1：r = D_hᵀ F̂ incidence 分解（结构恒等式，先做） -/

/-- 契约：z = G_h u（跳跃分量；面矩分量为独立局部变量） -/
theorem p1_z_eq_Gh_mulVec (u : Cell nx ny → ℝ) (m : Mom nx ny) :
    (fun f => zfd u m (f, none)) = Gh *ᵥ u := by
  funext f
  rfl

/-- 契约 P1 核心：r = D_hᵀ F̂（F̂ = −φ|跳跃，显式、面局部单值；G_h = −D_h 结构） -/
theorem p1_r_eq_DhT_fhat (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny) :
    rvec GK u m = Dh ᵀ *ᵥ fhat GK u m := by
  simp only [rvec, fhat, phiJ, p1_Gh_eq_neg_Dh, Matrix.transpose_neg, Matrix.neg_mulVec,
    Matrix.mulVec_neg]

/-- 契约③两端反号：D_h 行在 src 端 +1、tgt 端 −1、其余 0（src ≠ tgt 时） -/
theorem p1_two_end_antisym (f : Face nx ny) (hne : src f ≠ tgt f) :
    Dh f (src f) = 1 ∧ Dh f (tgt f) = -1 ∧ ∀ c, c ≠ src f → c ≠ tgt f → Dh f c = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · show (if src f = src f then (1:ℝ) else 0) - (if tgt f = src f then 1 else 0) = 1
    rw [if_pos rfl, if_neg hne.symm]
    norm_num
  · show (if src f = tgt f then (1:ℝ) else 0) - (if tgt f = tgt f then 1 else 0) = -1
    rw [if_neg hne, if_pos rfl]
    norm_num
  · intro c hc1 hc2
    show (if src f = c then (1:ℝ) else 0) - (if tgt f = c then 1 else 0) = 0
    rw [if_neg hc1.symm, if_neg hc2.symm]
    norm_num

/-- ε 在两端：ε_{tgt f, f} = +1、ε_{src f, f} = −1（src ≠ tgt） -/
lemma Gh_apply_tgt (f : Face nx ny) (hne : src f ≠ tgt f) : Gh f (tgt f) = 1 := by
  have h := (p1_two_end_antisym f hne).2.1
  show -Dh f (tgt f) = 1
  rw [h]
  first | rfl | ring

lemma Gh_apply_src (f : Face nx ny) (hne : src f ≠ tgt f) : Gh f (src f) = -1 := by
  have h := (p1_two_end_antisym f hne).1
  show -Dh f (src f) = -1
  rw [h]

/-- FV 通量差恒等式（对任意面场 F）：(D_hᵀ F)(c) = 出面 − 入面 逐胞 -/
theorem p1_cell_balance_dh (F : Face nx ny → ℝ) (c : Cell nx ny) :
    (Dh ᵀ *ᵥ F) c
      = F (Sum.inl c) - F (Sum.inl (c.1 - 1, c.2))
        + F (Sum.inr c) - F (Sum.inr (c.1, c.2 - 1)) := by
  have hrow : (Dh ᵀ *ᵥ F) c = ∑ f, Dh f c * F f :=
    transpose_mulVec_apply' Dh F c
  rw [hrow, Fintype.sum_sum_type]
  have hx : (∑ x : XFace nx ny, Dh (Sum.inl x) c * F (Sum.inl x))
      = F (Sum.inl c) - F (Sum.inl (c.1 - 1, c.2)) := by
    have hsplit : ∀ x : XFace nx ny,
        Dh (Sum.inl x) c * F (Sum.inl x)
          = (if x = c then F (Sum.inl x) else 0)
            - (if (x.1 + 1, x.2) = c then F (Sum.inl x) else 0) := by
      intro x
      by_cases hx0 : x = c <;> by_cases hx1 : (x.1 + 1, x.2) = c <;>
        simp_all [Dh, src, tgt]
    rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_sub_distrib]
    have h1 : (∑ x : XFace nx ny, (if x = c then F (Sum.inl x) else 0))
        = F (Sum.inl c) := sum_ite_const' c _
    have h2 : (∑ x : XFace nx ny, (if (x.1 + 1, x.2) = c then F (Sum.inl x) else 0))
        = F (Sum.inl (c.1 - 1, c.2)) := by
      let e : XFace nx ny ≃ XFace nx ny :=
        (Equiv.addRight (1 : ZMod nx)).prodCongr (Equiv.refl (ZMod ny))
      have he : ∀ y : XFace nx ny, e y = (y.1 + 1, y.2) := fun _ => rfl
      have hconv : ∀ x : XFace nx ny,
          (if (x.1 + 1, x.2) = c then F (Sum.inl x) else 0)
            = (if e x = c then F (Sum.inl ((e x).1 - 1, (e x).2)) else 0) := by
        intro x
        have key : ((x.1 + 1) - 1, x.2) = x := Prod.ext (by abel) rfl
        rw [he]
        by_cases hx1 : (x.1 + 1, x.2) = c
        · simp [hx1, key]
        · simp [hx1]
      have hsum := Fintype.sum_equiv e
        (fun x : XFace nx ny => (if (x.1 + 1, x.2) = c then F (Sum.inl x) else 0))
        (fun y : XFace nx ny => (if y = c then F (Sum.inl ((y).1 - 1, (y).2)) else 0))
        (fun x => hconv x)
      rw [hsum]
      exact sum_ite_const' c _
    rw [h1, h2]
  have hy : (∑ y : YFace nx ny, Dh (Sum.inr y) c * F (Sum.inr y))
      = F (Sum.inr c) - F (Sum.inr (c.1, c.2 - 1)) := by
    have hsplit : ∀ y : YFace nx ny,
        Dh (Sum.inr y) c * F (Sum.inr y)
          = (if y = c then F (Sum.inr y) else 0)
            - (if (y.1, y.2 + 1) = c then F (Sum.inr y) else 0) := by
      intro y
      by_cases hy0 : y = c <;> by_cases hy1 : (y.1, y.2 + 1) = c <;>
        simp_all [Dh, src, tgt]
    rw [Finset.sum_congr rfl (fun y _ => hsplit y), Finset.sum_sub_distrib]
    have h1 : (∑ y : YFace nx ny, (if y = c then F (Sum.inr y) else 0))
        = F (Sum.inr c) := sum_ite_const' c _
    have h2 : (∑ y : YFace nx ny, (if (y.1, y.2 + 1) = c then F (Sum.inr y) else 0))
        = F (Sum.inr (c.1, c.2 - 1)) := by
      let e : YFace nx ny ≃ YFace nx ny :=
        (Equiv.refl (ZMod nx)).prodCongr (Equiv.addRight (1 : ZMod ny))
      have he : ∀ y : YFace nx ny, e y = (y.1, y.2 + 1) := fun _ => rfl
      have hconv : ∀ y : YFace nx ny,
          (if (y.1, y.2 + 1) = c then F (Sum.inr y) else 0)
            = (if e y = c then F (Sum.inr ((e y).1, (e y).2 - 1)) else 0) := by
        intro y
        have key : (y.1, (y.2 + 1) - 1) = y := Prod.ext rfl (by abel)
        rw [he]
        by_cases hy1 : (y.1, y.2 + 1) = c
        · simp [hy1, key]
        · simp [hy1]
      have hsum := Fintype.sum_equiv e
        (fun y : YFace nx ny => (if (y.1, y.2 + 1) = c then F (Sum.inr y) else 0))
        (fun y' : YFace nx ny => (if y' = c then F (Sum.inr ((y').1, (y').2 - 1)) else 0))
        (fun y => hconv y)
      rw [hsum]
      exact sum_ite_const' c _
    rw [h1, h2]
  rw [hx, hy]
  abel

/-- 契约③逐胞展开 = 有限体积通量差形式（面局部单值、出面 +F̂、入面 −F̂） -/
theorem p1_cell_balance (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny)
    (c : Cell nx ny) :
    rvec GK u m c
      = fhat GK u m (Sum.inl c) - fhat GK u m (Sum.inl (c.1 - 1, c.2))
        + fhat GK u m (Sum.inr c) - fhat GK u m (Sum.inr (c.1, c.2 - 1)) := by
  rw [p1_r_eq_DhT_fhat]
  exact p1_cell_balance_dh (fhat GK u m) c

/-- 契约 P1 守恒：1ᵀ r = 0（无源相容） -/
theorem p1_sum_zero_dh (F : Face nx ny → ℝ) : ∑ c, (Dh ᵀ *ᵥ F) c = 0 := by
  have hrow : ∀ c, (Dh ᵀ *ᵥ F) c = ∑ f, Dh f c * F f :=
    fun c => transpose_mulVec_apply' Dh F c
  simp only [hrow]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_Dh_zero, zero_mul, Finset.sum_const_zero]

theorem p1_sum_zero (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny) :
    ∑ c, rvec GK u m c = 0 := by
  rw [p1_r_eq_DhT_fhat]
  exact p1_sum_zero_dh (fhat GK u m)

/-- 面矩驻值 = 逐面平衡（spec conservation 条 3）：∂E/∂m^r_σ 即 φ 的面矩分量 =
两侧胞局部 Gram 导数之和（收缩式显式读出） -/
theorem p1_moment_balance (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny)
    (f : Face nx ny) (r : Fin 2) :
    phi GK u m (f, some r)
      = ∑ c : Cell nx ny, ∑ i : Fin 4 × Comp,
        (if (lface c i.1, i.2) = (f, some r) then sgnL c i * (GK c *ᵥ lkv c u m) i else 0) := rfl

/-- 面矩驻值条件与面共轭一致：G^r_σ := ∂E/∂m^r_σ = 0 ↔ φ(f, some r) = 0 -/
theorem p1_moment_stationary_iff (GK : Gram nx ny) (u : Cell nx ny → ℝ) (m : Mom nx ny) :
    momentStationary GK u m ↔ ∀ f r, phi GK u m (f, some r) = 0 := Iff.rfl

/-! ## 1b. P1 ④：边界面单侧项（1D 开链影子：边界行单非零、ĝ 进荷载侧） -/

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

/-- 契约④单侧项：左边界行至多一个非零元（F̂_σ 单侧进 K） -/
theorem p1b_boundary_single (m : ℕ) (c c' : Fin m) :
    Ghb m 0 c ≠ 0 → Ghb m 0 c' ≠ 0 → c = c' := by
  intro h1 h2
  rw [p1b_boundary_row_zero] at h1 h2
  by_cases hc : c.val = 0 <;> by_cases hc' : c'.val = 0
  · exact Fin.eq_of_val_eq (hc.trans hc'.symm)
  · exact absurd h2 (by simp [hc'])
  · exact absurd h1 (by simp [hc])
  · exact absurd h1 (by simp [hc])

/-- 契约④荷载侧：r = A u − GᵀW ĝ（ĝ 贡献入荷载侧，边界反应通量显式可读） -/
theorem p1b_load_split (m : ℕ) (Wb : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (u : Fin m → ℝ) (ghat : Fin (m+1) → ℝ) :
    ((Matrix.transpose (Ghb m)) *ᵥ (Wb *ᵥ (Ghb m *ᵥ u - ghat)))
      = ((Matrix.transpose (Ghb m) * Wb * Ghb m) *ᵥ u)
        - (Matrix.transpose (Ghb m)) *ᵥ (Wb *ᵥ ghat) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
  congr 1 <;> first | rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] | rfl


/-! ## 2. P2：ker A_h = ker G_h = 常数（binder 显式；unisolvency 承担核） -/

/- P2 binder：局部 Gram 块正定——unisolvency（面矩组对 P₂ 模常数唯一决定）+ Λ ≻ 0 的离散侧 -/
variable {GK : Gram nx ny} (hGK : ∀ c : Cell nx ny, (GK c).PosDef)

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

/-- 构造级核刻画：ker G_h = 常数（z = 0 ⇒ 逐行/列平移不变 ⇒ 全局常数；网格连通） -/
theorem p2_kerGh_eq_const (u : Cell nx ny → ℝ) :
    Gh *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · intro h
    have hshift : ∀ f : Face nx ny, u (tgt f) = u (src f) := by
      intro f
      have hf : (Gh *ᵥ u) f = 0 := by simpa using congrFun h f
      have hz : (Gh *ᵥ u) f = u (tgt f) - u (src f) := by
        have h1 : (Dh *ᵥ u) f = u (src f) - u (tgt f) := by
          rw [mulVec_apply', sum_Dh_apply]
        have h2 : (Gh *ᵥ u) f = -((Dh *ᵥ u) f) := by
          rw [p1_Gh_eq_neg_Dh, Matrix.neg_mulVec, Pi.neg_apply]
        rw [h2, h1]
        ring
      rw [hz] at hf
      linarith
    have hxshift : ∀ (i : ZMod nx) (j : ZMod ny), u (i + 1, j) = u (i, j) :=
      fun i j => hshift (Sum.inl (i, j))
    have hyshift : ∀ (i : ZMod nx) (j : ZMod ny), u (i, j + 1) = u (i, j) :=
      fun i j => hshift (Sum.inr (i, j))
    refine ⟨u (0, 0), ?_⟩
    exact const2_of_shift (u := u) (fun c => hxshift c.1 c.2) (fun c => hyshift c.1 c.2)
  · rintro ⟨c, rfl⟩
    funext f
    have h1 : (Dh *ᵥ (fun _ : Cell nx ny => c)) f = 0 := by
      rw [mulVec_apply', sum_Dh_apply]
      simp
    have h2 : (Gh *ᵥ (fun _ : Cell nx ny => c)) f
        = -((Dh *ᵥ (fun _ : Cell nx ny => c)) f) := by
      rw [p1_Gh_eq_neg_Dh, Matrix.neg_mulVec, Pi.neg_apply]
    rw [h2, h1]
    simp

/- W 半正定 ⇒ E ≥ 0（fe-1：hGK ⇒ 每胞局部 Gram 正定 ⇒ 每项非负） -/
include hGK in
theorem p2_psd (u : Cell nx ny → ℝ) (m : Mom nx ny) : 0 ≤ Eu GK u m := by
  simp only [Eu]
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun c _ => ((hGK c).posSemidef).dotProduct_mulVec_nonneg _)

/- 局部 Gram 正定 ⇒ 二次型 = 0 ↔ 局部数据 = 0 -/
include hGK in
lemma quad_zero_iff_lkv_zero (c : Cell nx ny) (w : Fin 4 × Comp → ℝ) :
    w ⬝ᵥ (GK c *ᵥ w) = 0 ↔ w = 0 := by
  constructor
  · intro h
    by_contra hne
    have hq : (0:ℝ) < w ⬝ᵥ (GK c *ᵥ w) := (hGK c).dotProduct_mulVec_pos hne
    linarith
  · rintro rfl
    simp

/- E = 0 ↔ 每胞局部数据 ξ_K = 0（半正定和 + 局部 Gram 正定） -/
include hGK in
lemma Eu_zero_iff_lkv_zero (u : Cell nx ny → ℝ) (m : Mom nx ny) :
    Eu GK u m = 0 ↔ ∀ c : Cell nx ny, lkv c u m = 0 := by
  have hnonneg : ∀ c : Cell nx ny, 0 ≤ lkv c u m ⬝ᵥ (GK c *ᵥ lkv c u m) :=
    fun c => ((hGK c).posSemidef).dotProduct_mulVec_nonneg _
  have h12 : ((1:ℝ)/2) ≠ 0 := by norm_num
  constructor
  · intro h
    have hsum : ∑ c : Cell nx ny, lkv c u m ⬝ᵥ (GK c *ᵥ lkv c u m) = 0 := by
      simp only [Eu] at h
      exact (mul_eq_zero.mp h).resolve_left h12
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (c : Cell nx ny) _ => hnonneg c)).mp hsum
    intro c
    exact (quad_zero_iff_lkv_zero hGK c (lkv c u m)).mp (h2 c (Finset.mem_univ c))
  · intro h
    have hall : ∀ c : Cell nx ny, lkv c u m ⬝ᵥ (GK c *ᵥ lkv c u m) = 0 := by
      intro c
      simp [h]
    simp only [Eu, hall, Finset.sum_const_zero, mul_zero]

/-- 关联覆盖（fe-1 局部性判据）：每面是其 src 胞的局部面 -/
lemma lface_src (f : Face nx ny) : ∃ i : Fin 4, lface (src f) i = f := by
  cases f with
  | inl x => exact ⟨1, rfl⟩
  | inr y => exact ⟨3, rfl⟩

/-- 关联覆盖：每面是其 tgt 胞的局部面 -/
lemma lface_tgt (f : Face nx ny) : ∃ i : Fin 4, lface (tgt f) i = f := by
  cases f with
  | inl x => exact ⟨0, by simp [lface, tgt]⟩
  | inr y => exact ⟨2, by simp [lface, tgt]⟩

/-- 退化面（src = tgt，周期小网格）：j_f = 0 自动 -/
lemma zfd_none_of_src_eq_tgt (u : Cell nx ny → ℝ) (m : Mom nx ny) (f : Face nx ny)
    (h : src f = tgt f) : zfd u m (f, none) = 0 := by
  rw [zfd_none_apply, h, sub_self]

/-- 局部数据全零 ⇒ z = 0（关联覆盖 + ε = ±1 非零 + 退化面自动） -/
lemma zfd_zero_of_lkv_zero (u : Cell nx ny → ℝ) (m : Mom nx ny)
    (h : ∀ c : Cell nx ny, lkv c u m = 0) : zfd u m = 0 := by
  funext fd
  rcases fd with ⟨f, comp⟩
  cases comp with
  | none =>
    by_cases heq : src f = tgt f
    · exact zfd_none_of_src_eq_tgt u m f heq
    · obtain ⟨i, hi⟩ := lface_tgt f
      have hcell := congrFun (h (tgt f)) (i, none)
      simp only [lkv] at hcell
      rw [hi] at hcell
      have hsg : sgnL (tgt f) (i, none) = Gh (lface (tgt f) i) (tgt f) := rfl
      rw [hsg, hi, Gh_apply_tgt f heq, one_mul] at hcell
      exact hcell
  | some r =>
    obtain ⟨i, hi⟩ := lface_src f
    have hcell := congrFun (h (src f)) (i, some r)
    simp only [lkv] at hcell
    rw [hi] at hcell
    have hsg : sgnL (src f) (i, some r) = (1:ℝ) := rfl
    rw [hsg, one_mul] at hcell
    exact hcell

/- P2 主定理（ker 全能量 = 常数）：E = 0 ↔ u 常数 ∧ m = 0
（binder hGK = unisolvency + Λ ≻ 0；核维数 = 1） -/
include hGK in
theorem p2_full_energy_kernel (u : Cell nx ny → ℝ) (m : Mom nx ny) :
    Eu GK u m = 0 ↔ (∃ c : ℝ, u = fun _ => c) ∧ (∀ f : Face nx ny, ∀ r : Fin 2, m f r = 0) := by
  constructor
  · intro h
    have hl : ∀ c : Cell nx ny, lkv c u m = 0 := (Eu_zero_iff_lkv_zero hGK u m).mp h
    have hz : zfd u m = 0 := zfd_zero_of_lkv_zero u m hl
    have hG0 : Gh *ᵥ u = 0 := by
      rw [← p1_z_eq_Gh_mulVec u m]
      funext f
      exact congrFun hz (f, none)
    have hm : ∀ f : Face nx ny, ∀ r : Fin 2, m f r = 0 := by
      intro f r
      have h2 : zfd u m (f, some r) = 0 := congrFun hz (f, some r)
      show m f r = 0
      exact h2
    exact ⟨(p2_kerGh_eq_const u).mp hG0, hm⟩
  · rintro ⟨⟨c, hc⟩, hm⟩
    have hz : zfd u m = 0 := by
      funext fd
      rcases fd with ⟨f, comp⟩
      cases comp with
      | none =>
        rw [zfd_none_apply, hc]
        simp
      | some r =>
        exact hm f r
    have hl : ∀ c' : Cell nx ny, lkv c' u m = 0 := by
      intro c'
      funext i
      simp only [lkv, hz, Pi.zero_apply, mul_zero]
    exact (Eu_zero_iff_lkv_zero hGK u m).mpr hl

/-- 二次型恒等式：uᵀ A_h u = (G_h u)ᵀ W_h (G_h u) -/
lemma quad_eq (Wh : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) :
    u ⬝ᵥ Ah Wh u = (Gh *ᵥ u) ⬝ᵥ (Wh *ᵥ (Gh *ᵥ u)) :=
  dotProduct_mulVec_transpose Gh u (Wh *ᵥ (Gh *ᵥ u))

/-- 契约形 P2：ker A_h = ker G_h（A_h = G_hᵀ W_h G_h；binder hW : W_h.PosDef） -/
theorem p2_kerA_eq_kerG (Wh : Matrix (Face nx ny) (Face nx ny) ℝ) (hW : Wh.PosDef)
    (u : Cell nx ny → ℝ) : Ah Wh u = 0 ↔ Gh *ᵥ u = 0 := by
  constructor
  · intro h
    by_contra hne
    have hq : (0:ℝ) < (Gh *ᵥ u) ⬝ᵥ (Wh *ᵥ (Gh *ᵥ u)) := by
      simpa using hW.dotProduct_mulVec_pos (x := Gh *ᵥ u) hne
    have key := quad_eq Wh u
    rw [h, dotProduct_zero_right'] at key
    linarith
  · intro h
    simp [Ah, h]

/-- 合成核刻画：ker A_h = 常数（binder hW；周期 = PSD + 常数核的严格正定侧） -/
theorem p2_kernel_char
    (Wh : Matrix (Face nx ny) (Face nx ny) ℝ) (hW : Wh.PosDef) (u : Cell nx ny → ℝ) :
    Ah Wh u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  rw [p2_kerA_eq_kerG Wh hW]
  exact p2_kerGh_eq_const u

/- 凝聚后核：min_m E(u,m) = 0 ↔ u 常数（凝聚 ker A = {0}，零均值空间） -/
include hGK in
theorem p2_condensed_kernel (u : Cell nx ny → ℝ) :
    (∃ m : Mom nx ny, Eu GK u m = 0) ↔ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · rintro ⟨m, hm⟩
    exact ((p2_full_energy_kernel hGK u m).mp hm).1
  · rintro ⟨c, hc⟩
    exact ⟨fun _ _ => 0, (p2_full_energy_kernel hGK u (fun _ _ => 0)).mpr
      ⟨⟨c, hc⟩, fun _ _ => rfl⟩⟩

/- 零均值商空间 SPD（Dirichlet/零均值才谈严格正定）：Σ ū = 0 且 E = 0 ⇒ ū = 0 ∧ m = 0 -/
include hGK in
theorem p2_zero_mean_spd (u : Cell nx ny → ℝ) (m : Mom nx ny)
    (hsum : ∑ c : Cell nx ny, u c = 0) (hE : Eu GK u m = 0) :
    u = 0 ∧ ∀ f : Face nx ny, ∀ r : Fin 2, m f r = 0 := by
  obtain ⟨⟨c, hc⟩, hm⟩ := (p2_full_energy_kernel hGK u m).mp hE
  have hs := hsum
  rw [hc] at hs
  have hcard : (Fintype.card (Cell nx ny) : ℝ) * c = 0 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hs
  have hne : (Fintype.card (Cell nx ny) : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card (Cell nx ny) :=
      Fintype.card_pos_iff.mpr ⟨((0 : ZMod nx), (0 : ZMod ny))⟩
    exact_mod_cast hpos.ne'
  have hc0 : c = 0 := (mul_eq_zero.mp hcard).resolve_left hne
  refine ⟨?_, hm⟩
  rw [hc, hc0]
  funext x
  rfl

/- 双和展开：v ⬝ᵥ (M *ᵥ v) = Σ_i Σ_j v i * M i j * v j -/
lemma dotProduct_mulVec_exp {m : Type} [Fintype m] (v : m → ℝ) (M : Matrix m m ℝ) :
    v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, v i * M i j * v j := by
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Finset.mul_sum, mul_assoc]

/-- 均匀稳定（广义特征值口径，禁裸 λ_min）：Loewner 序 binder ⇒ 对参考离散 H1/Gram 的
广义 Rayleigh 商界；h 一致下界 α > 0 由 binder 承载 -/
theorem p2_stability_generalized
    (Wh Hh : Matrix (Face nx ny) (Face nx ny) ℝ) (α β : ℝ)
    (hlo : Matrix.PosSemidef (Wh - α • Hh)) (hhi : Matrix.PosSemidef (β • Hh - Wh))
    (v : Face nx ny → ℝ) :
    α * (v ⬝ᵥ (Hh *ᵥ v)) ≤ v ⬝ᵥ (Wh *ᵥ v) ∧ v ⬝ᵥ (Wh *ᵥ v) ≤ β * (v ⬝ᵥ (Hh *ᵥ v)) := by
  have key1 : v ⬝ᵥ ((Wh - α • Hh) *ᵥ v) = v ⬝ᵥ (Wh *ᵥ v) - α * (v ⬝ᵥ (Hh *ᵥ v)) := by
    rw [dotProduct_mulVec_exp v (Wh - α • Hh), dotProduct_mulVec_exp v Wh,
      dotProduct_mulVec_exp v Hh]
    have hentry : ∀ i j : Face nx ny, (Wh - α • Hh) i j = Wh i j - α * Hh i j := by
      intro i j
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i j : Face nx ny, v i * ((Wh - α • Hh) i j) * v j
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
    have hentry : ∀ i j : Face nx ny, (β • Hh - Wh) i j = β * Hh i j - Wh i j := by
      intro i j
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i j : Face nx ny, v i * ((β • Hh - Wh) i j) * v j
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

/-! ## 3. P3：复现定理（1D 闭式锚点逐字：面-面交叉项 + 逐胞精确） -/

/-- 交叉项显式展开（spec 加粗式）：δ²ū = j₊ − j₋ ⇒
(δ²ū)(δ²v̄) = j₊j'₊ + j₋j'₋ − **j₊j'₋** − **j₋j'₊**（粗体 = 面-面交叉项） -/
theorem p3_cross_expand (jp jm qp qm : ℝ) :
    (jp - jm) * (qp - qm) = jp*qp + jm*qm - jp*qm - jm*qp := by ring

/-- 交叉项系数显式（spec：系数 −1/(12h)）：
(δ²ū)(δ²v̄)/(12h) = (1/(12h))[j₊j'₊ + j₋j'₋] − (1/(12h))[j₊j'₋ + j₋j'₊] -/
theorem p3_cross_terms_coeff (h : ℝ) (jp jm qp qm : ℝ) :
    ((jp - jm) * (qp - qm)) / (12 * h)
      = (jp*qp + jm*qm) / (12*h) - (jp*qm + jm*qp) / (12*h) := by
  have hnum : (jp*qp + jm*qm) - (jp*qm + jm*qp) = (jp - jm) * (qp - qm) := by ring
  rw [← sub_div, hnum]

/-- 积分可加（exact 式，避 kabstract） -/
lemma integral_add2 {μ : MeasureTheory.Measure ℝ} (f g : ℝ → ℝ) (a b : ℝ)
    (hf : IntervalIntegrable f μ a b) (hg : IntervalIntegrable g μ a b) :
    ∫ t in a..b, f t + g t ∂μ = (∫ t in a..b, f t ∂μ) + ∫ t in a..b, g t ∂μ :=
  intervalIntegral.integral_add hf hg

/-- 常数提取（exact 式） -/
lemma integral_const_mul2 {μ : MeasureTheory.Measure ℝ} (r : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    ∫ t in a..b, r * f t ∂μ = r * ∫ t in a..b, f t ∂μ :=
  intervalIntegral.integral_const_mul r f

/-- 常数积分 -/
lemma integral_const2 (c : ℝ) (a b : ℝ) :
    ∫ t in a..b, c = (b - a) * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]

/-- 逐胞精确积分（被积 deg ≤ 2）：∫_{x−h/2}^{x+h/2} p'q' = h·p'(x)q'(x) + (h³/12)·p''q'' -/
theorem p3_cell_integral_exact (b c b' c' x h : ℝ) :
    ∫ t in (x - h/2)..(x + h/2), (b + 2*c*t) * (b' + 2*c'*t)
      = h * (b + 2*c*x) * (b' + 2*c'*x) + (h^3/12) * (2*c) * (2*c') := by
  have hexp : (fun t : ℝ => (b + 2*c*t) * (b' + 2*c'*t))
      = fun t => (b*b' + (2*(b*c' + b'*c))*t) + (4*c*c')*t^2 := by
    funext t
    ring
  rw [hexp]
  have hiA : IntervalIntegrable (fun t : ℝ => b*b' + (2*(b*c' + b'*c))*t)
      MeasureTheory.volume (x - h/2) (x + h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hiB : IntervalIntegrable (fun t : ℝ => (4*c*c')*t^2)
      MeasureTheory.volume (x - h/2) (x + h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have h1 : ∫ t in (x - h/2)..(x + h/2), (b*b' + (2*(b*c' + b'*c))*t) + (4*c*c')*t^2
      = (∫ t in (x - h/2)..(x + h/2), (b*b' + (2*(b*c' + b'*c))*t))
        + ∫ t in (x - h/2)..(x + h/2), ((4*c*c')*t^2) :=
    integral_add2 (fun t => b*b' + (2*(b*c' + b'*c))*t) (fun t => (4*c*c')*t^2)
      (x - h/2) (x + h/2) hiA hiB
  rw [h1]
  have hiC : IntervalIntegrable (fun _ : ℝ => b*b')
      MeasureTheory.volume (x - h/2) (x + h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hiD : IntervalIntegrable (fun t : ℝ => (2*(b*c' + b'*c))*t)
      MeasureTheory.volume (x - h/2) (x + h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have h2 : ∫ t in (x - h/2)..(x + h/2), (b*b' + (2*(b*c' + b'*c))*t)
      = (∫ t in (x - h/2)..(x + h/2), b*b')
        + ∫ t in (x - h/2)..(x + h/2), ((2*(b*c' + b'*c))*t) :=
    integral_add2 (fun _ => b*b') (fun t => (2*(b*c' + b'*c))*t)
      (x - h/2) (x + h/2) hiC hiD
  rw [h2]
  have hconst : ∫ t in (x - h/2)..(x + h/2), b*b' = h * (b*b') := by
    rw [integral_const2]
    ring
  have hp1 : ∫ t in (x - h/2)..(x + h/2), t = ((x + h/2)^2 - (x - h/2)^2)/2 := by
    have htmp : ∫ t in (x - h/2)..(x + h/2), t^1
        = ((x + h/2)^(1+1) - (x - h/2)^(1+1)) / ((1+1 : ℕ)) := by
      exact_mod_cast integral_pow (n := 1) (a := x - h/2) (b := x + h/2)
    simpa [pow_one] using htmp
  have hp2 : ∫ t in (x - h/2)..(x + h/2), t^2 = ((x + h/2)^3 - (x - h/2)^3)/3 := by
    have htmp : ∫ t in (x - h/2)..(x + h/2), t^2
        = ((x + h/2)^(2+1) - (x - h/2)^(2+1)) / ((2+1 : ℕ)) := by
      exact_mod_cast integral_pow (n := 2) (a := x - h/2) (b := x + h/2)
    rw [htmp]
    norm_num
  have h1st : ∫ t in (x - h/2)..(x + h/2), ((2*(b*c' + b'*c))*t)
      = (2*(b*c' + b'*c)) * (((x + h/2)^2 - (x - h/2)^2)/2) := by
    rw [integral_const_mul2, hp1]
  have h2nd : ∫ t in (x - h/2)..(x + h/2), ((4*c*c')*t^2)
      = (4*c*c') * (((x + h/2)^3 - (x - h/2)^3)/3) := by
    rw [integral_const_mul2, hp2]
  rw [hconst, h1st, h2nd]
  field_simp
  ring

/-- P3 复现（逐胞精确，spec 1D 闭式锚点逐字）：p,q ∈ P₂，u± = p(x±h)、u₀ = p(x)：
∫_{胞} p'q' = (u₊−u₋)(v₊−v₋)/(4h) + (δ²u)(δ²v)/(12h)——误差恒零 -/
theorem p3_cell_reproduction (h x : ℝ) (hh : h ≠ 0) (a b c a' b' c' : ℝ) :
    ∫ t in (x - h/2)..(x + h/2), (b + 2*c*t) * (b' + 2*c'*t)
      = (((a + b*(x+h) + c*(x+h)^2) - (a + b*(x-h) + c*(x-h)^2))
         * ((a' + b'*(x+h) + c'*(x+h)^2) - (a' + b'*(x-h) + c'*(x-h)^2))) / (4*h)
        + (((a + b*(x+h) + c*(x+h)^2) - 2*(a + b*x + c*x^2) + (a + b*(x-h) + c*(x-h)^2))
         * ((a' + b'*(x+h) + c'*(x+h)^2) - 2*(a' + b'*x + c'*x^2) + (a' + b'*(x-h) + c'*(x-h)^2)))
          / (12*h) := by
  have hjump : ∀ (A B C x h : ℝ), (A + B*(x+h) + C*(x+h)^2) - (A + B*(x-h) + C*(x-h)^2)
      = 2*h*(B + 2*C*x) := by
    intro A B C x h
    ring
  have hlap : ∀ (A B C x h : ℝ),
      (A + B*(x+h) + C*(x+h)^2) - 2*(A + B*x + C*x^2) + (A + B*(x-h) + C*(x-h)^2)
      = (2*C)*h^2 := by
    intro A B C x h
    ring
  rw [hjump a b c x h, hjump a' b' c' x h, hlap a b c x h, hlap a' b' c' x h,
    p3_cell_integral_exact b c b' c' x h]
  field_simp [hh]
  ring

/-- fe-1 1D 锚双线性型（op1-hunt 反例 B 逐字；γ = 1/12 时 = spec 锚点）：
a_h(u,v) = Σ_i [(u₊−u₋)(v₊−v₋)/(4h) + (γ/h)(δ²u)(δ²v)]；
第二项以面跳跃展开即面-面交叉项（p3_cross_terms_coeff） -/
noncomputable def a1dGen (γ : ℝ) (h : ℝ) (u v : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((u (i+1) - u (i-1)) * (v (i+1) - v (i-1))) / (4*h)
    + γ/h * ((u (i+1) - 2*u i + u (i-1)) * (v (i+1) - 2*v i + v (i-1)))

/-- 规范锚：γ = 1/12（变异测试点 M1；由 p4_cross_coeff_unique 唯一强制） -/
noncomputable def a1d (h : ℝ) (u v : ℕ → ℝ) (i : ℕ) : ℝ := a1dGen (1/12) h u v i

/-- 胞心序列：p 在第 k 个胞心 (k−1/2)h 处的值（p = a + bx + cx²） -/
noncomputable def pseq (h a b c : ℝ) : ℕ → ℝ :=
  fun k => a + b*(((k:ℝ) - 1/2)*h) + c*(((k:ℝ) - 1/2)*h)^2

/-- P3 复现（a1d 形式）：规范锚在胞 n 上对 p,q ∈ P₂ 逐胞精确 -/
theorem p3_a1d_reproduction (n : ℕ) (h : ℝ) (hh : h ≠ 0) (a b c a' b' c' : ℝ) :
    a1d h (pseq h a b c) (pseq h a' b' c') (n+1)
      = ∫ t in ((n:ℝ)*h)..(((n:ℝ)+1)*h), (b + 2*c*t) * (b' + 2*c'*t) := by
  have hu2 : pseq h a b c (n + 1 + 1) = a + b*(((n:ℝ)+1/2)*h + h) + c*(((n:ℝ)+1/2)*h + h)^2 := by
    simp only [pseq]; push_cast; ring
  have hu1 : pseq h a b c (n+1) = a + b*(((n:ℝ)+1/2)*h) + c*(((n:ℝ)+1/2)*h)^2 := by
    simp only [pseq]; push_cast; ring
  have hu0 : pseq h a b c n = a + b*(((n:ℝ)+1/2)*h - h) + c*(((n:ℝ)+1/2)*h - h)^2 := by
    simp only [pseq]; push_cast; ring
  have hv2 : pseq h a' b' c' (n + 1 + 1) = a' + b'*(((n:ℝ)+1/2)*h + h) + c'*(((n:ℝ)+1/2)*h + h)^2 := by
    simp only [pseq]; push_cast; ring
  have hv1 : pseq h a' b' c' (n+1) = a' + b'*(((n:ℝ)+1/2)*h) + c'*(((n:ℝ)+1/2)*h)^2 := by
    simp only [pseq]; push_cast; ring
  have hv0 : pseq h a' b' c' n = a' + b'*(((n:ℝ)+1/2)*h - h) + c'*(((n:ℝ)+1/2)*h - h)^2 := by
    simp only [pseq]; push_cast; ring
  simp only [a1d, a1dGen]
  simp only [Nat.add_sub_cancel]
  rw [hu2, hu1, hu0, hv2, hv1, hv0]
  rw [show ((n:ℝ)*h) = (((n:ℝ)+1/2)*h) - h/2 by ring,
      show (((n:ℝ)+1)*h) = (((n:ℝ)+1/2)*h) + h/2 by ring]
  rw [p3_cell_reproduction h (((n:ℝ)+1/2)*h) hh a b c a' b' c']
  all_goals field_simp [hh]
  all_goals ring

/-- P3 复现（全局）：Σ_N 胞 = ∫_0^{Nh} p'q'（误差恒零；区间可加） -/
theorem p3_reproduction_global (N : ℕ) (h : ℝ) (hh : h ≠ 0) (a b c a' b' c' : ℝ) :
    ∑ i ∈ Finset.Ico 1 (N+1), a1d h (pseq h a b c) (pseq h a' b' c') i
      = ∫ t in 0..(N:ℝ)*h, (b + 2*c*t) * (b' + 2*c'*t) := by
  induction N with
  | zero =>
    simp [intervalIntegral.integral_same]
  | succ N ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1)]
    rw [p3_a1d_reproduction N h hh a b c a' b' c', ih]
    have hi1 : IntervalIntegrable (fun t : ℝ => (b + 2*c*t) * (b' + 2*c'*t))
        MeasureTheory.volume 0 ((N:ℝ)*h) :=
      Continuous.intervalIntegrable (by continuity) _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => (b + 2*c*t) * (b' + 2*c'*t))
        MeasureTheory.volume ((N:ℝ)*h) (((N:ℝ)+1)*h) :=
      Continuous.intervalIntegrable (by continuity) _ _
    have hglue : (∫ t in 0..((N:ℝ)*h), (b + 2*c*t) * (b' + 2*c'*t))
        + ∫ t in ((N:ℝ)*h)..((((N:ℝ)+1)*h)), (b + 2*c*t) * (b' + 2*c'*t)
        = ∫ t in 0..((((N:ℝ)+1)*h)), (b + 2*c*t) * (b' + 2*c'*t) :=
      intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hcast : (((N + 1 : ℕ) : ℝ) * h) = ((N:ℝ)+1)*h := by norm_num
    rw [hcast]
    exact hglue

/-! ## 4. P4：零自由参数（交叉系数 γ = 1/12 由精确再现唯一强制） -/

/-- P4：对一切 p,q ∈ P₂ 逐胞精确再现 ⇒ γ = 1/12（唯一强制、零手调自由度；
op1-hunt 反例 B 对账） -/
theorem p4_cross_coeff_unique (γ : ℝ)
    (hγ : ∀ (a b c a' b' c' x h : ℝ), h ≠ 0 →
      a1dGen γ h
        (fun k : ℕ => a + b*(x + ((k:ℝ) - 1)*h) + c*(x + ((k:ℝ) - 1)*h)^2)
        (fun k : ℕ => a' + b'*(x + ((k:ℝ) - 1)*h) + c'*(x + ((k:ℝ) - 1)*h)^2) 1
        = ∫ t in (x - h/2)..(x + h/2), (b + 2*c*t) * (b' + 2*c'*t)) :
    γ = 1/12 := by
  -- 取 p = q = x²（a=b=0,c=1），x = 0，h = 1：u± = 1、u₀ = 0 ⇒ LHS = 4γ；∫_{−1/2}^{1/2}(2t)² = 1/3
  have hh1 : (1:ℝ) ≠ 0 := by norm_num
  have hinst := hγ 0 0 1 0 0 1 0 1 hh1
  have hL : a1dGen γ 1
      (fun k : ℕ => 0 + 0*(((0:ℝ) + ((k:ℝ) - 1)*1)) + 1*(((0:ℝ) + ((k:ℝ) - 1)*1))^2)
      (fun k : ℕ => 0 + 0*(((0:ℝ) + ((k:ℝ) - 1)*1)) + 1*(((0:ℝ) + ((k:ℝ) - 1)*1))^2) 1
      = 4 * γ := by
    simp only [a1dGen]
    norm_num
    all_goals ring
  have hR : ∫ t in ((0:ℝ) - 1/2)..((0:ℝ) + 1/2), ((0:ℝ) + 2*1*t) * ((0:ℝ) + 2*1*t) = 1/3 := by
    rw [p3_cell_integral_exact 0 1 0 1 0 1]
    norm_num
  have hfin : 4 * γ = 1/3 := by
    have key := hL.symm.trans hinst
    rw [hR] at key
    exact key
  have h4 : γ = 1/12 := by
    have := hfin
    field_simp at this
    linarith
  exact h4

end ProbeFe1

/-! ## 5. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeFe1.p1_Gh_eq_neg_Dh
#print axioms ProbeFe1.p1_z_eq_Gh_mulVec
#print axioms ProbeFe1.p1_r_eq_DhT_fhat
#print axioms ProbeFe1.p1_two_end_antisym
#print axioms ProbeFe1.p1_cell_balance
#print axioms ProbeFe1.p1_sum_zero
#print axioms ProbeFe1.p1_moment_balance
#print axioms ProbeFe1.p1b_boundary_row_zero
#print axioms ProbeFe1.p1b_boundary_row_last
#print axioms ProbeFe1.p1b_boundary_single
#print axioms ProbeFe1.p1b_load_split
#print axioms ProbeFe1.p2_psd
#print axioms ProbeFe1.p2_full_energy_kernel
#print axioms ProbeFe1.p2_kerGh_eq_const
#print axioms ProbeFe1.p2_kerA_eq_kerG
#print axioms ProbeFe1.p2_kernel_char
#print axioms ProbeFe1.p2_condensed_kernel
#print axioms ProbeFe1.p2_zero_mean_spd
#print axioms ProbeFe1.p2_stability_generalized
#print axioms ProbeFe1.p3_cross_expand
#print axioms ProbeFe1.p3_cross_terms_coeff
#print axioms ProbeFe1.p3_cell_integral_exact
#print axioms ProbeFe1.p3_cell_reproduction
#print axioms ProbeFe1.p3_a1d_reproduction
#print axioms ProbeFe1.p3_reproduction_global
#print axioms ProbeFe1.p4_cross_coeff_unique
