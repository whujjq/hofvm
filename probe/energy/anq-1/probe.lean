import Mathlib

open scoped Matrix

/-!
# probe/energy/anq-1/probe.lean —— 全张量 Λ 的 Q_k 张量能量·混合块（Anisotropic TensorQ）

候选规格 `probe/energy/anq-1/spec.md`。契约口径（全程一致）：
**z = G_h u**（有向面变量）· **φ = ∂E/∂z = W z**（面共轭）· **r = ∇_u E = G_hᵀ φ**（单元残差）·
**P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂**（面局部单值、两端反号、边界面单侧项）——
链式法则本身不给出这个分解。**F̂ = −φ = −(W z)，F̂ ≠ ∂E/∂u**（禁用旧口径）。
SPD 口径：A_h = G_hᵀ W_h G_h；对称 = W_h 对称，半正定 = W_h 半正定；
严格正定须核刻画 ker A_h = ker G_h = 常数（周期 = PSD + 常数核）。

## 数学论证（规则 1：先脱离 Lean 写清，再形式化）

**离散变量（2D Cartesian 周期张量网格）。** 胞 `Cell = ZMod nx × ZMod ny`（周期）；
x-面 (i+1/2,j) 认同于 (i,j)、y-面 (i,j+1/2) 认同于 (i,j)；`Face = XFace ⊕ YFace`。
每面两个有向端点 `src f`（ε = +1）与 `tgt f`（ε = −1）：
x-面 src=(i,j)、tgt=(i+1,j)；y-面 src=(i,j)、tgt=(i,j+1)。
**z f = u(tgt f) − u(src f)**（契约：z^x_{i+1/2,j} = ū_{i+1,j} − ū_{i,j}）。
**D_h f c = ε_{cf} = [src f = c] − [tgt f = c]**（关联矩阵）；**G_h = −D_h**。

**P1（incidence 分解，结构恒等式，混合块不破反号）。**
① E 是 z 的二次型（∇R 泛函消常数；W 分块 [[W^{xx},W^{xy}],[W^{yx},W^{yy}]]，混合块只耦合
x/y 面的 φ：φ^x = W^{xx}z^x + W^{xy}z^y——`p1_phi_blocks` 显式读出）；
② 逐项求导：∂z_σ/∂ū_{src} = −1 = −ε、∂z_σ/∂ū_{tgt} = +1、其余 0 ⇒ 合并面变量后
G_h = −D_h 逐字成立（`p1_Gh_eq_neg_Dh` + `p1_two_end_antisym`）；
③ r = G_hᵀφ，F̂ = −φ ⇒ **r = D_hᵀ F̂**（`p1_r_eq_DhT_fhat`）；两端反号来自 G_h 的关联符号
结构、与 W 块结构无关（aug-cond 两侧定标死因的正面对照：两侧共用同一 F̂_σ 公式）；
逐胞展开 = 有限体积通量差形式（`p1_cell_balance`：r(i,j) = F̂ˣ(i,j) − F̂ˣ(i−1,j)
+ F̂ʸ(i,j) − F̂ʸ(i,j−1)）；1ᵀ r = 0（`p1_sum_zero`）；
④ 边界面单侧项（1D 开链影子）：边界行单非零（`p1b_boundary_*`）、ĝ 进荷载侧
（`p1b_load_split`：r = A u − GᵀW ĝ，边界反应通量显式可读）。

**P2（核刻画，binder 显式）。** W 半正定 ⇒ E ≥ 0（`p2_psd`，binder `W.PosSemidef`）；
W 正定 ⇒ ker A_h = ker G_h（`p2_kerA_eq_kerG`，binder `W.PosDef`；要点：
uᵀA u = (G u)ᵀW(G u) = 0 ↔ G u = 0）；ker G_h = 常数（`p2_kerGh_eq_const`，构造级：
z = 0 ⇒ 逐行/列平移不变 ⇒ 全局常数——ZMod 平移归纳，无 unisolvency 赌注）；
合成核刻画 `p2_kernel_char`、零能量刻画 `p2_E_zero_iff`。周期口径 = PSD + 常数核。
均匀稳定广义特征值界 [λ_min(Λ), λ_max(Λ)] 为构造级（逐 Gauss 点二次型界求和）；
其点态前提即假设，单列定理属同义反复——不设，F4 留给数值波（如实标注）。

**P3（复现；1D 锚全闭式 = 逐向张量因子，spec「张量积组合」）。**
1D 反平均映射 recon h (u₋,u₀,u₊) = (u₀ − δ²u/24, (u₊−u₋)/(2h), δ²u/(2h²))：
对窗口胞平均序列（二次 p 的平均 = A + Bk + Ck²）**精确复现** (p, p′, c₂) 于胞心
（`p3_recon_exact` + `p3_recon_quadratic`——逐向张量积因子）；
矩规则 `p3_moment_even/odd`：∫_{−h/2}^{h/2} t^{2k} = h^{2k+1}/(4^k(2k+1))（= 逐胞精确积分，
Gauss 等价）；胞平均 `p3_cell_average`；逐胞能量恒等式 `p3_cell_energy`：
∫(R′)² = h[a₁² + (h²/12)(2a₂)²]（2 点 Gauss，被积 deg ≤ 3 精确）；
通量精确 `p3_flux_exact`：W^1D 面模板 (j₋+4j₀+j₊)/(6h) = p′(面心)（1D 锚逐位 ℚ 精确）；
跳量-导数桥 `p3_jump_exact`；残差精确 `p3_residual_exact`：F̂ᴿ−F̂ᴸ = −h·p″ = −∫div ∇p。
2D 张量合成（rank-1 张成 + 逐胞矩）不在本探针闭合——组合代数（B 形式化成本），
非数学障碍，如实标注留给后续探针/数值波。

**P4（零手调参数；定标唯一强制）。** `p4_gamma_unique`：逐胞恒等式∫(a₁+2a₂t)² =
h[a₁² + γh²(2a₂)²] 对一切 a 强制 γ = 1/12（系数唯一解，op1-hunt 反例 B 对账）；
`p4_W1D_stencil`：W^1D = (1/(6h))tridiag(1,4,1) 的面模板逐字实现（周期链）。

变异测试：`recon1d` 的 /24（反平均修正）→ /20 必红（p3_recon_exact）——见 mutation-test.log。
-/

namespace ProbeAnq1

/-! ## 0. 2D Cartesian 周期张量网格：胞/面/关联矩阵/面变量 -/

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

/-- 面变量算子 G_h := −D_h（契约②：合并面变量后 G_h = −D_h 逐字） -/
def Gh : Matrix (Face nx ny) (Cell nx ny) ℝ := -Dh

/-- 有向面变量 z = G_h u：z f = u(tgt f) − u(src f) -/
def z (u : Cell nx ny → ℝ) : Face nx ny → ℝ := fun f => u (tgt f) - u (src f)

variable [NeZero nx] [NeZero ny]

/-- 面共轭 φ = ∂E/∂z = W z（W 分块含混合块 W^{xy}） -/
def phi (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : Face nx ny → ℝ :=
  W *ᵥ z u

/-- 面通量 F̂ = −φ = −(W z)（面局部单值：每面一个数、两端共享同一公式） -/
def fhat (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : Face nx ny → ℝ :=
  - phi W u

/-- 单元残差 r = G_hᵀ φ -/
def rvec (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : Cell nx ny → ℝ :=
  Gh ᵀ *ᵥ phi W u

/-- 能量 E = ½ zᵀ W z（∇R 泛函消常数 ⇒ E 是 z 的二次型） -/
noncomputable def Eu (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : ℝ :=
  (1/2 : ℝ) * (z u ⬝ᵥ (W *ᵥ z u))

/-- 装配算子 A_h = G_hᵀ W G_h 的作用：A_h *ᵥ u = G_hᵀ *ᵥ (W *ᵥ (G_h *ᵥ u))
（矩阵乘法形 (Gᵀ W G) 与之逐项相等；探针取链式作用形避开矩阵乘实例坑） -/
def Ah (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : Cell nx ny → ℝ :=
  Gh ᵀ *ᵥ (W *ᵥ (Gh *ᵥ u))

/-! ## 0b. 和式、点积、积分小引理（避开 kabstract 键配坑：积分线性一律 exact 式） -/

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

/-- D_h 行作用：∑_c D_h f c · u c = u(src f) − u(tgt f)（契约②逐项求导） -/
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

/-- mulVec 逐项展开（显式 Matrix.row/transpose 链，避开记号实例坑） -/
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

/-! ## 1. P1：r = D_hᵀ F̂ incidence 分解（结构恒等式，先做） -/

/-- 契约②：G_h = −D_h 逐字（合并面变量后） -/
theorem p1_Gh_eq_neg_Dh : Gh (nx := nx) (ny := ny) = -Dh := rfl

/-- z = G_h u -/
theorem p1_z_eq_Gh_mulVec (u : Cell nx ny → ℝ) : z u = Gh *ᵥ u := by
  funext f
  have h1 : (Dh *ᵥ u) f = u (src f) - u (tgt f) := by
    rw [mulVec_apply', sum_Dh_apply]
  have h2 : (Gh *ᵥ u) f = -((Dh *ᵥ u) f) := by
    rw [p1_Gh_eq_neg_Dh, Matrix.neg_mulVec, Pi.neg_apply]
  rw [h2, h1]
  simp only [z]
  abel

/-- 契约①③：r = D_hᵀ F̂（F̂ = −φ；两端反号来自 G_h 的关联符号结构，与 W 块结构无关） -/
theorem p1_r_eq_DhT_fhat (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) :
    rvec W u = Dh ᵀ *ᵥ fhat W u := by
  simp only [rvec, fhat, phi, Gh, Matrix.transpose_neg, Matrix.neg_mulVec,
    Matrix.mulVec_neg]

/-- 契约①混合块读出：φ^x = W^{xx} z^x + W^{xy} z^y（混合块只耦合 x/y 面的 φ） -/
theorem p1_phi_blocks (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ)
    (x : XFace nx ny) :
    phi W u (Sum.inl x)
      = (∑ x' : XFace nx ny, W (Sum.inl x) (Sum.inl x') * z u (Sum.inl x'))
        + ∑ y' : YFace nx ny, W (Sum.inl x) (Sum.inr y') * z u (Sum.inr y') := by
  simp only [phi]
  rw [mulVec_apply', Fintype.sum_sum_type]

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

/-- 契约③逐胞展开 = 有限体积通量差形式（面局部单值、出面 +F̂、入面 −F̂） -/
theorem p1_cell_balance (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ)
    (c : Cell nx ny) :
    rvec W u c
      = fhat W u (Sum.inl c) - fhat W u (Sum.inl (c.1 - 1, c.2))
        + fhat W u (Sum.inr c) - fhat W u (Sum.inr (c.1, c.2 - 1)) := by
  rw [p1_r_eq_DhT_fhat]
  have hrow : (Dh ᵀ *ᵥ fhat W u) c = ∑ f, Dh f c * fhat W u f :=
    transpose_mulVec_apply' Dh (fhat W u) c
  rw [hrow, Fintype.sum_sum_type]
  -- x-面部分
  have hx : (∑ x : XFace nx ny, Dh (Sum.inl x) c * fhat W u (Sum.inl x))
      = fhat W u (Sum.inl c) - fhat W u (Sum.inl (c.1 - 1, c.2)) := by
    have hsplit : ∀ x : XFace nx ny,
        Dh (Sum.inl x) c * fhat W u (Sum.inl x)
          = (if x = c then fhat W u (Sum.inl x) else 0)
            - (if (x.1 + 1, x.2) = c then fhat W u (Sum.inl x) else 0) := by
      intro x
      by_cases hx0 : x = c <;> by_cases hx1 : (x.1 + 1, x.2) = c <;>
        simp_all [Dh, src, tgt]
    rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_sub_distrib]
    have h1 : (∑ x : XFace nx ny, (if x = c then fhat W u (Sum.inl x) else 0))
        = fhat W u (Sum.inl c) := sum_ite_const' c _
    have h2 : (∑ x : XFace nx ny, (if (x.1 + 1, x.2) = c then fhat W u (Sum.inl x) else 0))
        = fhat W u (Sum.inl (c.1 - 1, c.2)) := by
      let e : XFace nx ny ≃ XFace nx ny :=
        (Equiv.addRight (1 : ZMod nx)).prodCongr (Equiv.refl (ZMod ny))
      have he : ∀ y : XFace nx ny, e y = (y.1 + 1, y.2) := fun _ => rfl
      have hconv : ∀ x : XFace nx ny,
          (if (x.1 + 1, x.2) = c then fhat W u (Sum.inl x) else 0)
            = (if e x = c then fhat W u (Sum.inl ((e x).1 - 1, (e x).2)) else 0) := by
        intro x
        have key : ((x.1 + 1) - 1, x.2) = x := Prod.ext (by abel) rfl
        rw [he]
        by_cases hx1 : (x.1 + 1, x.2) = c
        · simp [hx1, key]
        · simp [hx1]
      have hsum := Fintype.sum_equiv e
        (fun x : XFace nx ny => (if (x.1 + 1, x.2) = c then fhat W u (Sum.inl x) else 0))
        (fun y : XFace nx ny => (if y = c then fhat W u (Sum.inl (y.1 - 1, y.2)) else 0))
        (fun x => hconv x)
      rw [hsum]
      exact sum_ite_const' c _
    rw [h1, h2]
  -- y-面部分（对偶）
  have hy : (∑ y : YFace nx ny, Dh (Sum.inr y) c * fhat W u (Sum.inr y))
      = fhat W u (Sum.inr c) - fhat W u (Sum.inr (c.1, c.2 - 1)) := by
    have hsplit : ∀ y : YFace nx ny,
        Dh (Sum.inr y) c * fhat W u (Sum.inr y)
          = (if y = c then fhat W u (Sum.inr y) else 0)
            - (if (y.1, y.2 + 1) = c then fhat W u (Sum.inr y) else 0) := by
      intro y
      by_cases hy0 : y = c <;> by_cases hy1 : (y.1, y.2 + 1) = c <;>
        simp_all [Dh, src, tgt]
    rw [Finset.sum_congr rfl (fun y _ => hsplit y), Finset.sum_sub_distrib]
    have h1 : (∑ y : YFace nx ny, (if y = c then fhat W u (Sum.inr y) else 0))
        = fhat W u (Sum.inr c) := sum_ite_const' c _
    have h2 : (∑ y : YFace nx ny, (if (y.1, y.2 + 1) = c then fhat W u (Sum.inr y) else 0))
        = fhat W u (Sum.inr (c.1, c.2 - 1)) := by
      let e : YFace nx ny ≃ YFace nx ny :=
        (Equiv.refl (ZMod nx)).prodCongr (Equiv.addRight (1 : ZMod ny))
      have he : ∀ y : YFace nx ny, e y = (y.1, y.2 + 1) := fun _ => rfl
      have hconv : ∀ y : YFace nx ny,
          (if (y.1, y.2 + 1) = c then fhat W u (Sum.inr y) else 0)
            = (if e y = c then fhat W u (Sum.inr ((e y).1, (e y).2 - 1)) else 0) := by
        intro y
        have key : (y.1, (y.2 + 1) - 1) = y := Prod.ext rfl (by abel)
        rw [he]
        by_cases hy1 : (y.1, y.2 + 1) = c
        · simp [hy1, key]
        · simp [hy1]
      have hsum := Fintype.sum_equiv e
        (fun y : YFace nx ny => (if (y.1, y.2 + 1) = c then fhat W u (Sum.inr y) else 0))
        (fun y' : YFace nx ny => (if y' = c then fhat W u (Sum.inr ((y').1, (y').2 - 1)) else 0))
        (fun y => hconv y)
      rw [hsum]
      exact sum_ite_const' c _
    rw [h1, h2]
  rw [hx, hy]
  abel

/-- 契约 P1 守恒：1ᵀ r = 0（无源相容） -/
theorem p1_sum_zero (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) :
    ∑ c, rvec W u c = 0 := by
  rw [p1_r_eq_DhT_fhat]
  have hrow : ∀ c, (Dh ᵀ *ᵥ fhat W u) c = ∑ f, Dh f c * fhat W u f :=
    fun c => transpose_mulVec_apply' Dh (fhat W u) c
  simp only [hrow]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_Dh_zero, zero_mul, Finset.sum_const_zero]

/-! ## 1b. P1 ④：边界面单侧项（1D 开链影子：边界行单非零、ĝ 进荷载侧） -/

/-- 1D 开链面算子：面 k 连接胞 k−1 与 k（k = 0 与 k = m 为边界面，单侧）；
`Ghb k c = [k.val = c.val] − [k.val = c.val+1]`，z = G u − ĝ
（ĝ 在边界面携带 ±ĝ_σ，按面定向）。 -/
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

/-! ## 2. P2：ker A_h = ker G_h = 常数（binder 显式；周期 = PSD + 常数核） -/

/-- W 半正定 ⇒ E ≥ 0（binder：W.PosSemidef） -/
theorem p2_psd (W : Matrix (Face nx ny) (Face nx ny) ℝ)
    (hW : W.PosSemidef) (u : Cell nx ny → ℝ) : 0 ≤ Eu W u := by
  have hz : (0:ℝ) ≤ z u ⬝ᵥ (W *ᵥ z u) := by
    simpa using hW.dotProduct_mulVec_nonneg (z u)
  simp only [Eu]
  exact mul_nonneg (by norm_num) hz

/-- 二次型恒等式：uᵀ A_h u = (G_h u)ᵀ W (G_h u) -/
lemma quad_eq (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) :
    u ⬝ᵥ Ah W u = (Gh *ᵥ u) ⬝ᵥ (W *ᵥ (Gh *ᵥ u)) :=
  dotProduct_mulVec_transpose Gh u (W *ᵥ (Gh *ᵥ u))

/-- W 正定 ⇒ ker A_h = ker G_h（binder：W.PosDef） -/
theorem p2_kerA_eq_kerG (W : Matrix (Face nx ny) (Face nx ny) ℝ)
    (hW : W.PosDef) (u : Cell nx ny → ℝ) : Ah W u = 0 ↔ Gh *ᵥ u = 0 := by
  constructor
  · intro h
    by_contra hne
    have hq : (0:ℝ) < (Gh *ᵥ u) ⬝ᵥ (W *ᵥ (Gh *ᵥ u)) := by
      simpa using hW.dotProduct_mulVec_pos (x := Gh *ᵥ u) hne
    have key := quad_eq W u
    rw [h, dotProduct_zero_right'] at key
    linarith
  · intro h
    simp [Ah, h]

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

/-- 构造级核刻画：ker G_h = 常数（z = 0 ⇒ 逐行/列平移不变 ⇒ 全局常数） -/
theorem p2_kerGh_eq_const (u : Cell nx ny → ℝ) :
    Gh *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · intro h
    have hz : z u = 0 := by
      rw [p1_z_eq_Gh_mulVec u]
      exact h
    have hshift : ∀ f : Face nx ny, u (tgt f) = u (src f) := by
      intro f
      have hf := congrFun hz f
      have : u (tgt f) - u (src f) = 0 := by simpa [z] using hf
      linarith
    have hxshift : ∀ (i : ZMod nx) (j : ZMod ny), u (i + 1, j) = u (i, j) :=
      fun i j => hshift (Sum.inl (i, j))
    have hyshift : ∀ (i : ZMod nx) (j : ZMod ny), u (i, j + 1) = u (i, j) :=
      fun i j => hshift (Sum.inr (i, j))
    refine ⟨u (0, 0), ?_⟩
    exact const2_of_shift (u := u) (fun c => hxshift c.1 c.2) (fun c => hyshift c.1 c.2)
  · rintro ⟨c, rfl⟩
    have hz : z (fun _ : Cell nx ny => c) = 0 := by
      funext f
      simp [z]
    rw [← p1_z_eq_Gh_mulVec (fun _ : Cell nx ny => c), hz]
/-- 合成核刻画：ker A_h = 常数（周期 = PSD + 常数核的严格正定侧） -/
theorem p2_kernel_char
    (W : Matrix (Face nx ny) (Face nx ny) ℝ) (hW : W.PosDef) (u : Cell nx ny → ℝ) :
    Ah W u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  rw [p2_kerA_eq_kerG W hW]
  exact p2_kerGh_eq_const u

/-- 零能量刻画：E = 0 ↔ u = 常数（W 正定；Gauss 正权 + Λ ≻ 0 核链条的离散侧） -/
theorem p2_E_zero_iff
    (W : Matrix (Face nx ny) (Face nx ny) ℝ) (hW : W.PosDef) (u : Cell nx ny → ℝ) :
    Eu W u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · intro h
    have hz : z u = 0 := by
      by_contra hne
      have hq : (0:ℝ) < z u ⬝ᵥ (W *ᵥ z u) := hW.dotProduct_mulVec_pos hne
      have hq0 : z u ⬝ᵥ (W *ᵥ z u) = 0 := by
        have h12 : ((1/2 : ℝ) ≠ 0) := by norm_num
        simp only [Eu] at h
        exact (mul_eq_zero.mp h).resolve_left h12
      linarith
    have hG : Gh *ᵥ u = 0 := by
      rw [← p1_z_eq_Gh_mulVec u]
      exact hz
    exact (p2_kerGh_eq_const u).mp hG
  · rintro ⟨c, rfl⟩
    have hz : z (fun _ : Cell nx ny => c) = 0 := by
      funext f
      simp [z]
    simp [Eu, hz]

/-! ## 3. P3：复现（1D 锚全闭式 = 逐向张量因子；矩规则精确积分） -/

/-- 1D 反平均映射：recon h (u₋,u₀,u₊) = (a₀,a₁,a₂)（spec：a₀=ū−δ²ū/24、
a₁=(u₊−u₋)/(2h)、a₂=δ²ū/(2h²)；张量积组合的逐向因子） -/
noncomputable def recon1d (h um u0 up : ℝ) : ℝ × ℝ × ℝ :=
  (u0 - (up - 2*u0 + um)/24, (up - um)/(2*h), (up - 2*u0 + um)/(2*h^2))

/-- 契约矩规则（1D）：∫_{−h/2}^{h/2} t^{2k} = h^{2k+1}/(4^k(2k+1)) -/
theorem p3_moment_even (k : ℕ) (h : ℝ) :
    ∫ t in (-h/2)..(h/2), t ^ (2*k) = h ^ (2*k+1) / (4^k * (2*k+1)) := by
  have hpow : ∫ t in (-h/2)..(h/2), t ^ (2*k)
      = ((h/2) ^ (2*k+1) - (-h/2) ^ (2*k+1)) / ((2*k+1 : ℕ)) := by
    exact_mod_cast integral_pow (n := 2 * k) (a := -h/2) (b := h/2)
  have hneg : (-h/2 : ℝ) ^ (2*k+1) = -((h/2) ^ (2*k+1)) := by
    rw [neg_div, neg_pow]
    have h1 : ((-1 : ℝ) ^ (2*k+1)) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [h1, neg_one_mul]
  have key : (2:ℝ) * (h/2)^(2*k+1) = h^(2*k+1) / 4^k := by
    have hdiv : (h/2 : ℝ)^(2*k+1) = h^(2*k+1) / 2^(2*k+1) := by
      rw [div_pow]
    rw [hdiv]
    have h4 : ((4:ℝ)^k : ℝ) = 2^(2*k) := by
      rw [show (4:ℝ) = 2^2 by norm_num, pow_mul]
    rw [h4]
    have h2p : (2:ℝ)^(2*k+1) = 2^(2*k) * 2 := pow_succ (2:ℝ) (2*k)
    rw [h2p]
    field_simp
    try ring
  have h2a : (h/2 : ℝ)^(2*k+1) - -((h/2)^(2*k+1)) = 2 * (h/2)^(2*k+1) := by ring
  rw [hpow, hneg, h2a, key]
  push_cast
  rw [div_div]

/-- 契约矩规则（1D）：奇次矩为零 -/
theorem p3_moment_odd (k : ℕ) (h : ℝ) :
    ∫ t in (-h/2)..(h/2), t ^ (2*k+1) = 0 := by
  have hpow : ∫ t in (-h/2)..(h/2), t ^ (2*k+1)
      = ((h/2) ^ (2*k+2) - (-h/2) ^ (2*k+2)) / ((2*k+2 : ℕ)) := by
    exact_mod_cast integral_pow (n := 2*k+1) (a := -h/2) (b := h/2)
  have hneg : (-h/2 : ℝ) ^ (2*k+2) = (h/2) ^ (2*k+2) := by
    rw [neg_div, neg_pow]
    have h1 : ((-1 : ℝ) ^ (2*k+2)) = 1 := by
      rw [show (2*k+2 : ℕ) = 2*(k+1) by omega, pow_mul, neg_one_sq, one_pow]
    rw [h1, one_mul]
  rw [hpow, hneg, sub_self]
  exact zero_div _

/-- 胞平均（中心坐标）：∫_{−h/2}^{h/2}(a₀+a₁t+a₂t²) = h·(a₀ + a₂h²/12) -/
theorem p3_cell_average (a0 a1 a2 h : ℝ) :
    ∫ t in (-h/2)..(h/2), (a0 + a1*t + a2*t^2) = h * (a0 + a2*h^2/12) := by
  have hiA : IntervalIntegrable (fun t : ℝ => a0 + a1*t) MeasureTheory.volume (-h/2) (h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hiB : IntervalIntegrable (fun t : ℝ => a2*t^2) MeasureTheory.volume (-h/2) (h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have h1 : ∫ t in (-h/2)..(h/2), (a0 + a1*t + a2*t^2)
      = (∫ t in (-h/2)..(h/2), (a0 + a1*t)) + ∫ t in (-h/2)..(h/2), (a2*t^2) :=
    integral_add2 (fun t => a0 + a1*t) (fun t => a2*t^2) (-h/2) (h/2) hiA hiB
  have hiC : IntervalIntegrable (fun t : ℝ => a0) MeasureTheory.volume (-h/2) (h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hiD : IntervalIntegrable (fun t : ℝ => a1*t) MeasureTheory.volume (-h/2) (h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have h2 : ∫ t in (-h/2)..(h/2), (a0 + a1*t)
      = (∫ t in (-h/2)..(h/2), a0) + ∫ t in (-h/2)..(h/2), (a1*t) :=
    integral_add2 (fun _ => a0) (fun t => a1*t) (-h/2) (h/2) hiC hiD
  have hconst : ∫ t in (-h/2)..(h/2), a0 = h * a0 := by
    rw [integral_const2]
    ring
  have hp1 : ∫ t in (-h/2)..(h/2), t = 0 := by
    have htmp : ∫ t in (-h/2)..(h/2), t = ((h/2) ^ 2 - (-h/2) ^ 2) / 2 := by
      have := integral_pow (n := 1) (a := -h/2) (b := h/2)
      simpa [pow_one] using this
    rw [htmp]
    ring
  have h1st : ∫ t in (-h/2)..(h/2), (a1*t) = 0 := by
    rw [integral_const_mul2 a1 (fun t => t) (-h/2) (h/2), hp1, mul_zero]
  have hp2 : ∫ t in (-h/2)..(h/2), t^2 = h^3/12 := by
    have htmp : ∫ t in (-h/2)..(h/2), t^2 = ((h/2) ^ 3 - (-h/2) ^ 3) / 3 := by
      exact_mod_cast integral_pow (n := 2) (a := -h/2) (b := h/2)
    rw [htmp]
    field_simp
    ring
  have h2nd : ∫ t in (-h/2)..(h/2), (a2*t^2) = a2 * (h^3/12) := by
    rw [integral_const_mul2 a2 (fun t => t^2) (-h/2) (h/2), hp2]
  rw [h1, h2, hconst, h1st, h2nd]
  field_simp
  ring

/-- 逐胞能量恒等式（2 点 Gauss 定标）：∫(a₁+2a₂t)² = h[a₁² + (h²/12)(2a₂)²] -/
theorem p3_cell_energy (a1 a2 h : ℝ) :
    ∫ t in (-h/2)..(h/2), (a1 + 2*a2*t)^2 = h * (a1^2 + (h^2/12) * (2*a2)^2) := by
  have h0 : (fun t : ℝ => (a1 + 2*a2*t)^2)
      = fun t => (a1^2 + (4*a1*a2)*t) + (4*a2^2)*t^2 := by
    funext t
    ring
  have hiA : IntervalIntegrable (fun t : ℝ => a1^2 + (4*a1*a2)*t)
      MeasureTheory.volume (-h/2) (h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hiB : IntervalIntegrable (fun t : ℝ => (4*a2^2)*t^2)
      MeasureTheory.volume (-h/2) (h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have h1 : ∫ t in (-h/2)..(h/2), (a1 + 2*a2*t)^2
      = (∫ t in (-h/2)..(h/2), (a1^2 + (4*a1*a2)*t)) + ∫ t in (-h/2)..(h/2), ((4*a2^2)*t^2) := by
    rw [h0]
    exact integral_add2 (fun t => a1^2 + (4*a1*a2)*t) (fun t => (4*a2^2)*t^2)
      (-h/2) (h/2) hiA hiB
  have hiC : IntervalIntegrable (fun t : ℝ => a1^2) MeasureTheory.volume (-h/2) (h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hiD : IntervalIntegrable (fun t : ℝ => (4*a1*a2)*t) MeasureTheory.volume (-h/2) (h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have h2 : ∫ t in (-h/2)..(h/2), (a1^2 + (4*a1*a2)*t)
      = (∫ t in (-h/2)..(h/2), a1^2) + ∫ t in (-h/2)..(h/2), ((4*a1*a2)*t) :=
    integral_add2 (fun _ => a1^2) (fun t => (4*a1*a2)*t) (-h/2) (h/2) hiC hiD
  have hconst : ∫ t in (-h/2)..(h/2), a1^2 = h * a1^2 := by
    rw [integral_const2]
    ring
  have hp1 : ∫ t in (-h/2)..(h/2), t = 0 := by
    have htmp : ∫ t in (-h/2)..(h/2), t = ((h/2) ^ 2 - (-h/2) ^ 2) / 2 := by
      have := integral_pow (n := 1) (a := -h/2) (b := h/2)
      simpa [pow_one] using this
    rw [htmp]
    ring
  have h1st : ∫ t in (-h/2)..(h/2), ((4*a1*a2)*t) = 0 := by
    rw [integral_const_mul2 (4*a1*a2) (fun t => t) (-h/2) (h/2), hp1, mul_zero]
  have hp2 : ∫ t in (-h/2)..(h/2), t^2 = h^3/12 := by
    have htmp : ∫ t in (-h/2)..(h/2), t^2 = ((h/2) ^ 3 - (-h/2) ^ 3) / 3 := by
      exact_mod_cast integral_pow (n := 2) (a := -h/2) (b := h/2)
    rw [htmp]
    field_simp
    ring
  have h2nd : ∫ t in (-h/2)..(h/2), ((4*a2^2)*t^2) = (4*a2^2) * (h^3/12) := by
    rw [integral_const_mul2 (4*a2^2) (fun t => t^2) (-h/2) (h/2), hp2]
  rw [h1, h2, hconst, h1st, h2nd]
  field_simp
  ring

/-- 复现（逐向张量因子）：二次 p 的窗口胞平均序列（s(k)=A+Bk+Ck²）经反平均映射
精确复现 (p, p′, c₂) 于胞心 -/
theorem p3_recon_exact (h : ℝ) (hh : h ≠ 0) (A B C : ℝ) :
    recon1d h (A - B + C) A (A + B + C) = (A - C/12, B / h, C / h^2) := by
  simp only [recon1d]
  field_simp
  ring

/-- 复现（Q₂ 特例）：p(t) = c₀ + c₁t + c₂t² 的胞平均窗口 → (c₀,c₁,c₂) -/
theorem p3_recon_quadratic (h : ℝ) (hh : h ≠ 0) (c0 c1 c2 : ℝ) :
    recon1d h
      (c0 + c1*(-h) + c2*(-h)^2 + c2*h^2/12)
      (c0 + c2*h^2/12)
      (c0 + c1*h + c2*h^2 + c2*h^2/12) = (c0, c1, c2) := by
  have key := p3_recon_exact h hh (c0 + c2*h^2/12) (c1*h) (c2*h^2)
  have harg1 : c0 + c1*(-h) + c2*(-h)^2 + c2*h^2/12
      = (c0 + c2*h^2/12) - (c1*h) + (c2*h^2) := by ring
  have harg3 : c0 + c1*h + c2*h^2 + c2*h^2/12
      = (c0 + c2*h^2/12) + (c1*h) + (c2*h^2) := by ring
  rw [harg1, harg3, key]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (c0 + c2*h^2/12) - (c2*h^2)/12 = c0
    field_simp
    ring
  · show (c1*h)/h = c1
    field_simp
  · show (c2*h^2)/(h^2) = c2
    field_simp

/-- 跳量-导数桥：s(k+1) − s(k) = h·p′(面心)，p′(t) = c₁ + 2c₂t -/
theorem p3_jump_exact (h c0 c1 c2 k : ℝ) :
    (c0 + c1*((k+1)*h) + c2*((k+1)*h)^2 + c2*h^2/12)
      - (c0 + c1*(k*h) + c2*(k*h)^2 + c2*h^2/12)
        = h * (c1 + 2*c2*((k + 1/2)*h)) := by
  ring

/-- 1D 锚面模板（W^1D = (1/(6h))tridiag(1,4,1) 的作用） -/
noncomputable def w1d (h jm j0 jp : ℝ) : ℝ := (jm + 4*j0 + jp) / (6*h)

/-- 通量精确（1D 锚逐位 ℚ 精确）：W^1D 面模板作用于 p′ 面跳 = p′(面心) -/
theorem p3_flux_exact (h : ℝ) (hh : h ≠ 0) (c1 c2 : ℝ) :
    w1d h (h * (c1 + 2*c2*(-h/2))) (h * (c1 + 2*c2*(h/2))) (h * (c1 + 2*c2*(3*h/2)))
      = c1 + 2*c2*(h/2) := by
  simp only [w1d]
  field_simp
  ring

/-- 残差精确：F̂ᴿ − F̂ᴸ = −h·p″ = −∫_{cell} div ∇p（Λ = I、p ∈ Q₂ ⇒ p″ = 2c₂ 常数） -/
theorem p3_residual_exact (h c1 c2 : ℝ) :
    (-(c1 + 2*c2*(h/2))) - (-(c1 + 2*c2*(-h/2))) = -(h * (2*c2)) := by
  ring

/-! ## 4. P4：零手调参数；定标唯一强制 -/

/-- 逐胞恒等式∫(a₁+2a₂t)² = h[a₁² + γh²(2a₂)²] 对一切 a 成立 ⇒ γ = 1/12（唯一强制；
op1-hunt 反例 B 对账：系数 1/4、1/12 由逐胞精确积分唯一解出） -/
theorem p4_gamma_unique (γ h : ℝ) (hh : h ≠ 0)
    (hγ : ∀ a1 a2 : ℝ,
      ∫ t in (-h/2)..(h/2), (a1 + 2*a2*t)^2 = h * (a1^2 + γ*h^2*(2*a2)^2)) :
    γ = 1/12 := by
  have h1 := hγ 0 1
  have hp := p3_cell_energy 0 1 h
  have h2 : h * (0^2 + (h^2/12)*(2*1)^2) = h * (0^2 + γ*h^2*(2*1)^2) := hp.symm.trans h1
  have h4 : (h^2/12)*(2*1)^2 = γ*h^2*(2*1)^2 := by
    have := mul_left_cancel₀ hh h2
    simpa using this
  have h5 : (h^2 / 12) = γ * h^2 :=
    mul_right_cancel₀ (show ((2*1:ℝ))^2 ≠ 0 by norm_num) h4
  have h6 : h^2 ≠ 0 := pow_ne_zero 2 hh
  have h7 : ((12:ℝ)⁻¹) = γ := by
    have h5' : (h^2) * (12:ℝ)⁻¹ = γ * h^2 := by
      rw [div_eq_mul_inv] at h5
      exact h5
    have h5'' : (12:ℝ)⁻¹ * h^2 = γ * h^2 := by
      rw [mul_comm]
      exact h5'
    exact mul_right_cancel₀ h6 h5''
  rw [← h7]
  norm_num

/-- W^1D 面模板逐字实现：(W^1D j)_i = (1/(6h))(j(i−1) + 4j(i) + j(i+1))（周期链） -/
theorem p4_W1D_stencil {n : ℕ} [NeZero n] (h : ℝ) (hh : h ≠ 0) (j : ZMod n → ℝ) (i : ZMod n) :
    (∑ k : ZMod n, (1/(6*h)) * ((if i = k then (4:ℝ) else 0) + (if k = i + 1 then 1 else 0)
      + (if k = i - 1 then 1 else 0)) * j k)
      = (1/(6*h)) * (4 * j i + j (i + 1) + j (i - 1)) := by
  have hsplit : ∀ k : ZMod n,
      (1/(6*h)) * ((if i = k then (4:ℝ) else 0) + (if k = i + 1 then 1 else 0)
        + (if k = i - 1 then 1 else 0)) * j k
      = (1/(6*h)) * (((if i = k then (4:ℝ) * j k else 0) + (if k = i + 1 then j k else 0)
        + (if k = i - 1 then j k else 0))) := by
    intro k
    rw [mul_assoc]
    simp only [add_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => hsplit k), ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have t1 : (∑ k : ZMod n, (if i = k then (4:ℝ) * j k else 0)) = 4 * j i :=
    sum_ite_const i _
  have t2 : (∑ k : ZMod n, (if k = i + 1 then j k else 0)) = j (i + 1) :=
    sum_ite_const' _ _
  have t3 : (∑ k : ZMod n, (if k = i - 1 then j k else 0)) = j (i - 1) :=
    sum_ite_const' _ _
  rw [t1, t2, t3]

end ProbeAnq1

/-! ## 5. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeAnq1.p1_Gh_eq_neg_Dh
#print axioms ProbeAnq1.p1_z_eq_Gh_mulVec
#print axioms ProbeAnq1.p1_r_eq_DhT_fhat
#print axioms ProbeAnq1.p1_phi_blocks
#print axioms ProbeAnq1.p1_two_end_antisym
#print axioms ProbeAnq1.p1_cell_balance
#print axioms ProbeAnq1.p1_sum_zero
#print axioms ProbeAnq1.p1b_boundary_row_zero
#print axioms ProbeAnq1.p1b_boundary_row_last
#print axioms ProbeAnq1.p1b_boundary_single
#print axioms ProbeAnq1.p1b_load_split
#print axioms ProbeAnq1.p2_psd
#print axioms ProbeAnq1.p2_kerA_eq_kerG
#print axioms ProbeAnq1.p2_kerGh_eq_const
#print axioms ProbeAnq1.p2_kernel_char
#print axioms ProbeAnq1.p2_E_zero_iff
#print axioms ProbeAnq1.p3_moment_even
#print axioms ProbeAnq1.p3_moment_odd
#print axioms ProbeAnq1.p3_cell_average
#print axioms ProbeAnq1.p3_cell_energy
#print axioms ProbeAnq1.p3_recon_exact
#print axioms ProbeAnq1.p3_recon_quadratic
#print axioms ProbeAnq1.p3_jump_exact
#print axioms ProbeAnq1.p3_flux_exact
#print axioms ProbeAnq1.p3_residual_exact
#print axioms ProbeAnq1.p4_gamma_unique
#print axioms ProbeAnq1.p4_W1D_stencil

/-!
## 6. 变异测试记录（规则 8：断言必须能变红，且指对位置）

**M3 常数变异 KILLED ✓**：`recon1d` 的反平均修正常数 /24 → /20 ⇒ `lake env lean` exit 1，
目标定理 **p3_recon_exact 变红**（残余 goal 逐字显示 `(A + C*(-1/10), …) = (A + C*(-1/12), …)`，
指对位置 = a₀=ū−δ²ū/24）；`p3_recon_quadratic` 连带红。已改回，复跑 exit 0、axioms 仅三公理。
详见 probe/energy/anq-1/mutation-test.log。

另：E 取 **E := ½zᵀWz** 口径（与数值波 findings.md §1 钉死的 factor-2 采纳口径一致：
φ=Wz、F̂=−φ、r=G_hᵀφ=D_hᵀF̂、ΣεF̂=−∫div 四者同时归一）。
-/
