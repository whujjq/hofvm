import Mathlib

open scoped Matrix

/-!
# probe/energy/r3t-1/probe.lean —— 全张量 Λ 的 Q_k 张量能量·边界重设计（r3t-1，anq-1 正统接班）

候选规格 `probe/energy/r3t-1/spec.md`。契约口径（全程一致，禁用「F=∂E/∂u」）：
**z = G_h u**（有向面变量）· **φ = ∂E/∂z = W z**（面共轭）· **r = ∇_u E = G_hᵀ φ**（单元残差）·
**P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂**（面局部单值、两端反号、边界面单侧项）。
**E := ½ zᵀ W z**（½ 口径已钉死 = 定理陈述的一部分，`p1_grad_E_half` 钉链式法则；
M7 变异锚 `p1_grad_E_full`：全量口径梯度 = 2Wz）。
SPD 口径：A_h = G_hᵀ W_h G_h；对称 = W_h 对称，半正定 = W_h 半正定；
严格正定只在 Dirichlet/零均值商空间谈（`p2_dirichlet_spd`；周期 = PSD + 常数核，不称 SPD）。
均匀稳定 = 对参考离散 Gram 的广义特征值下界（`p2_gen_eig_scale`，1D 标量 Λ 锚），
**禁裸欧氏 λ_min**。

## 数学论证（规则 1：完整论证见 proof-sketch.md，此处留锚）

**继承 anq-1（逐字，已证）**：周期 2D 张量网格关联矩阵层（G_h = −D_h、r = D_hᵀ F̂、
两端反号、逐胞通量差、1ᵀr=0）、核链条（ker A_h = ker G_h = 常数）、1D 锚矩规则/
反平均映射/逐胞能量/W^1D 面模板/γ=1/12 唯一。

**r3t-1 新增（本探针的正面主张）**：
1. **½ 口径链式法则**：E(z+tv) = E(z) + t(Wz)·v + ½t²(v·Wv)（W 对称）⇒ φ = ∂E/∂z = Wz
   （`p1_grad_E_half`）；全量口径变分线性项 = 2(Wz)·v（`p1_grad_E_full`，M7 锚）。
2. **D2 边界半权重机制（1D 闭式，spec §BOUNDARY 主战场）**：跳变量逐胞能量
   eWinJ(h,zl,zr) = ½h[a₁² + (h²/3)a₂²]，a₁=(zl+zr)/2h、a₂=(zr−zl)/2h²；
   边界槽单侧共轭 = ½(a₁ − a₂h/3)（`p1b_d2_boundary_half`，与 anq-1 findings §4.2
   oracle 逐字相符）；内部面两半凑满 = p′(面心)（`p1_interior_pair_half/exact`）；
   ×2 后残差 (2/3)a₂h（`p1b_d2_rescale_defect`）⇒ q_σ(ĝ) 项结构上必需 ⇒
   P1-boundary 判词「定义级」的数学根据。
3. **P2 边界侧**：1D 开链 ker G_h = {0}（`p2_kerGh_open_zero`）⇒ Dirichlet 严格正定
   （`p2_dirichlet_spd`）；广义特征值精确恒等（`p2_gen_eig_scale`，与 h/N 无关）。
4. **P3 复现**：1D 锚全链端到端（`p3_repro_1d`：Q₂ 胞平均 → 跳=h·p′(面) → W^1D 面模板
   = p′(面心) → F̂=−a·p′ → r = −a·2c₂h = −∫div(Λ∇p)）；2D 常张量 Λ 含混合块复现代数
   （`p3_repro_2d_cond`：通量精确性显式 binder，混合项 2b·p_{xy} 逐位在场）。
5. **P4**：B1 边界定标常数 = 2 唯一（`p4_b1_scale_unique`，权重账 c·½=1 强制）。

**探针边界（如实标注）**：2D 张量积 Q_k 全装配 W（rank-1 张成 + 双变量矩）不在本探针
闭合（组合代数，B 形式化成本；anq-1 同款）；k≥3 求积 deg≥2k 的 −1/2800 反例 = 数值波 F7；
B2 边界能量项可行性（ℚ 满秩/Farkas）= 候选侧义务 F6d；2D 张量 Λ 均匀稳定 bracket = 数值波 F5。
-/

namespace ProbeR3t1

/-! ## 0. 2D Cartesian 周期张量网格：胞/面/关联矩阵/面变量（anq-1 继承） -/

variable {nx ny : ℕ}

/-- 胞：周期张量网格的胞平均索引 -/
abbrev Cell (nx ny : ℕ) := ZMod nx × ZMod ny
/-- x-面 (i+1/2,j) 认同于 (i,j) -/
abbrev XFace (nx ny : ℕ) := ZMod nx × ZMod ny
/-- y-面 (i,j+1/2) 认同于 (i,j) -/
abbrev YFace (nx ny : ℕ) := ZMod nx × ZMod ny
/-- 全部面 = x-面 ⊕ y-面 -/
abbrev Face (nx ny : ℕ) := XFace nx ny ⊕ YFace nx ny

/-- 面的 src 端（ε = +1 侧） -/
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

/-- 面共轭 φ = ∂E/∂z = W z（W 分块含混合块 W^{xy}；½ 口径见 p1_grad_E_half） -/
def phi (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : Face nx ny → ℝ :=
  W *ᵥ z u

/-- 面通量 F̂ = −φ = −(W z)（面局部单值：每面一个数、两端共享同一公式） -/
def fhat (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : Face nx ny → ℝ :=
  - phi W u

/-- 单元残差 r = G_hᵀ φ -/
def rvec (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : Cell nx ny → ℝ :=
  Gh ᵀ *ᵥ phi W u

/-- 能量 E = ½ zᵀ W z（½ 口径全链自洽：φ = Wz、F̂ = −φ、r = D_hᵀ F̂） -/
noncomputable def Eu (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : ℝ :=
  (1/2 : ℝ) * (z u ⬝ᵥ (W *ᵥ z u))

/-- 面空间能量泛函（½ 口径；p1_grad_E_half 的陈述载体） -/
noncomputable def Eface (W : Matrix (Face nx ny) (Face nx ny) ℝ) (w : Face nx ny → ℝ) : ℝ :=
  (1/2 : ℝ) * (w ⬝ᵥ (W *ᵥ w))

/-- 全量口径能量（M7 变异锚：梯度 = 2Wz） -/
noncomputable def EfaceFull (W : Matrix (Face nx ny) (Face nx ny) ℝ) (w : Face nx ny → ℝ) : ℝ :=
  w ⬝ᵥ (W *ᵥ w)

/-- 装配算子 A_h = G_hᵀ W G_h 的作用（链式作用形） -/
def Ah (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) : Cell nx ny → ℝ :=
  Gh ᵀ *ᵥ (W *ᵥ (Gh *ᵥ u))

/-! ## 0b. 和式、点积小引理（避开 kabstract 键配坑：一律 exact 式） -/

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

/-- ite 按 Fin.val 键塌缩（Fin 重键） -/
lemma sum_ite_val {m : ℕ} (f : Fin m → ℝ) (v : ℕ) (hv : v < m) :
    ∑ c : Fin m, (if v = c.val then f c else 0) = f ⟨v, hv⟩ := by
  have h1 : ∀ c : Fin m, (if v = c.val then f c else 0)
      = (if (⟨v, hv⟩ : Fin m) = c then f c else 0) := by
    intro c
    by_cases hc : (⟨v, hv⟩ : Fin m) = c
    · subst hc
      show (if v = (⟨v, hv⟩ : Fin m).val then f ⟨v, hv⟩ else 0)
        = (if (⟨v, hv⟩ : Fin m) = ⟨v, hv⟩ then f ⟨v, hv⟩ else 0)
      simp
    · have hne : v ≠ c.val := fun h => hc (Fin.eq_of_val_eq h)
      rw [if_neg hne, if_neg hc]
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_ite_eq]
  simp

/-- ite 按 Fin.val+1 键塌缩 -/
lemma sum_ite_val_succ {m : ℕ} (f : Fin m → ℝ) (v : ℕ) (hv : v < m + 1) (hv0 : 0 < v) :
    ∑ c : Fin m, (if v = c.val + 1 then f c else 0) = f ⟨v - 1, by omega⟩ := by
  have h1 : ∀ c : Fin m, (if v = c.val + 1 then f c else 0)
      = (if v - 1 = c.val then f c else 0) := by
    intro c
    by_cases hc : v = c.val + 1
    · have h2 : v - 1 = c.val := by omega
      rw [if_pos hc, if_pos h2]
    · have h2 : v - 1 ≠ c.val := fun h => hc (by omega)
      rw [if_neg hc, if_neg h2]
  rw [Finset.sum_congr rfl (fun c _ => h1 c)]
  exact sum_ite_val f (v - 1) (by omega)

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

/-- mulVec 对右向量可加 -/
lemma mulVec_add' {m m' : Type} [Fintype m] [Fintype m']
    (M : Matrix m m' ℝ) (v w : m' → ℝ) : M *ᵥ (v + w) = M *ᵥ v + M *ᵥ w := by
  funext i
  rw [mulVec_apply']
  simp only [Pi.add_apply]
  rw [mulVec_apply', mulVec_apply']
  simp only [mul_add, Finset.sum_add_distrib]

/-- mulVec 对右向量数乘：M *ᵥ (t • v) = t • (M *ᵥ v) -/
lemma mulVec_smul' {m m' : Type} [Fintype m] [Fintype m']
    (M : Matrix m m' ℝ) (t : ℝ) (v : m' → ℝ) : M *ᵥ (t • v) = t • (M *ᵥ v) := by
  funext i
  rw [mulVec_apply']
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mulVec_apply']
  have hpt : ∀ j, M i j * (t * v j) = t * (M i j * v j) := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.mul_sum]

/-- (t • M) *ᵥ v = t • (M *ᵥ v) -/
lemma smul_mulVec' {m m' : Type} [Fintype m] [Fintype m']
    (t : ℝ) (M : Matrix m m' ℝ) (v : m' → ℝ) : (t • M) *ᵥ v = t • (M *ᵥ v) := by
  funext i
  show (∑ j, (t * M i j) * v j) = t * (∑ j, M i j * v j)
  have hpt : ∀ j, (t * M i j) * v j = t * (M i j * v j) := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.mul_sum]

/-- 点积右可加 -/
lemma dotProduct_add' {m : Type} [Fintype m] (u v w : m → ℝ) :
    u ⬝ᵥ (v + w) = u ⬝ᵥ v + u ⬝ᵥ w := by
  show (∑ j, u j * (v j + w j)) = (∑ j, u j * v j) + ∑ j, u j * w j
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- 点积左可加 -/
lemma dotProduct_add_left' {m : Type} [Fintype m] (u v w : m → ℝ) :
    (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w := by
  show (∑ j, (u j + v j) * w j) = (∑ j, u j * w j) + ∑ j, v j * w j
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- 点积右数乘 -/
lemma dotProduct_smul_right' {m : Type} [Fintype m] (t : ℝ) (u v : m → ℝ) :
    u ⬝ᵥ (t • v) = t * (u ⬝ᵥ v) := by
  show (∑ j, u j * (t * v j)) = t * (∑ j, u j * v j)
  have hpt : ∀ j, u j * (t * v j) = t * (u j * v j) := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.mul_sum]

/-- 点积左数乘 -/
lemma dotProduct_smul_left' {m : Type} [Fintype m] (t : ℝ) (u v : m → ℝ) :
    (t • u) ⬝ᵥ v = t * (u ⬝ᵥ v) := by
  show (∑ j, (t * u j) * v j) = t * (∑ j, u j * v j)
  have hpt : ∀ j, (t * u j) * v j = t * (u j * v j) := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.mul_sum]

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

/-! ## 1. P1：r = D_hᵀ F̂ incidence 分解（结构恒等式） -/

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

/-- **½ 口径链式法则（r3t-1 钉死）**：E = ½zᵀWz、W 对称 ⇒
E(z+tv) = E(z) + t(Wz)·v + ½t²(v·Wv) ⇒ φ = ∂E/∂z = Wz。 -/
theorem p1_grad_E_half (W : Matrix (Face nx ny) (Face nx ny) ℝ) (hW : W.IsSymm)
    (w v : Face nx ny → ℝ) (t : ℝ) :
    Eface W (w + t • v) = Eface W w + t * ((W *ᵥ w) ⬝ᵥ v) + (t^2/2) * (v ⬝ᵥ (W *ᵥ v)) := by
  have hWe : W.transpose = W := hW
  have hsum : W *ᵥ (w + t • v) = W *ᵥ w + t • (W *ᵥ v) := by
    rw [mulVec_add', mulVec_smul']
  have hcross : w ⬝ᵥ (W *ᵥ v) = (W *ᵥ w) ⬝ᵥ v := by
    have h := dotProduct_mulVec_transpose W w v
    rw [hWe] at h
    exact h
  have hcross2 : v ⬝ᵥ (W *ᵥ w) = (W *ᵥ w) ⬝ᵥ v := dotProduct_comm v (W *ᵥ w)
  have hexp : (w + t • v) ⬝ᵥ (W *ᵥ w + t • (W *ᵥ v))
      = w ⬝ᵥ (W *ᵥ w) + t * (w ⬝ᵥ (W *ᵥ v)) + t * (v ⬝ᵥ (W *ᵥ w))
        + t^2 * (v ⬝ᵥ (W *ᵥ v)) := by
    simp only [dotProduct_add', dotProduct_add_left', dotProduct_smul_right',
      dotProduct_smul_left']
    ring
  simp only [Eface]
  rw [hsum, hexp, hcross, hcross2]
  ring

/-- **M7 变异锚**：全量口径 E'=zᵀWz 的变分线性项 = 2(Wz)·v ⇒ 梯度 = 2Wz、F̂=−2p′，
与全部锚数字差 2（判红口径）。 -/
theorem p1_grad_E_full (W : Matrix (Face nx ny) (Face nx ny) ℝ) (hW : W.IsSymm)
    (w v : Face nx ny → ℝ) (t : ℝ) :
    EfaceFull W (w + t • v)
      = EfaceFull W w + t * ((2:ℝ) * ((W *ᵥ w) ⬝ᵥ v)) + t^2 * (v ⬝ᵥ (W *ᵥ v)) := by
  have hWe : W.transpose = W := hW
  have hsum : W *ᵥ (w + t • v) = W *ᵥ w + t • (W *ᵥ v) := by
    rw [mulVec_add', mulVec_smul']
  have hcross : w ⬝ᵥ (W *ᵥ v) = (W *ᵥ w) ⬝ᵥ v := by
    have h := dotProduct_mulVec_transpose W w v
    rw [hWe] at h
    exact h
  have hcross2 : v ⬝ᵥ (W *ᵥ w) = (W *ᵥ w) ⬝ᵥ v := dotProduct_comm v (W *ᵥ w)
  have hexp : (w + t • v) ⬝ᵥ (W *ᵥ w + t • (W *ᵥ v))
      = w ⬝ᵥ (W *ᵥ w) + t * (w ⬝ᵥ (W *ᵥ v)) + t * (v ⬝ᵥ (W *ᵥ w))
        + t^2 * (v ⬝ᵥ (W *ᵥ v)) := by
    simp only [dotProduct_add', dotProduct_add_left', dotProduct_smul_right',
      dotProduct_smul_left']
    ring
  simp only [EfaceFull]
  rw [hsum, hexp, hcross, hcross2]
  ring

/-- 两口径差 2 倍的恒等式（M7 锚：E'=2E） -/
theorem p1_half_convention (W : Matrix (Face nx ny) (Face nx ny) ℝ) (w : Face nx ny → ℝ) :
    EfaceFull W w = 2 * Eface W w := by
  simp only [EfaceFull, Eface]
  ring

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

/-- 契约③两端反号：D_h 行在 src 端 +1、tgt 端 −1、其余 0（面局部单值、恒等式级反号） -/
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

/-- 契约③逐胞展开 = 有限体积通量差形式（出面 +F̂、入面 −F̂） -/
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
        (fun y : XFace nx ny => (if y = c then fhat W u (Sum.inl ((y.1 - 1), y.2)) else 0))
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
        (fun y' : YFace nx ny => (if y' = c then fhat W u (Sum.inr (y'.1, y'.2 - 1)) else 0))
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

/-! ## 1b. P1 ④：边界面单侧项（1D 开链；边界面只属一胞 ⇒ 单侧项） -/

/-- 1D 开链面算子：面 k 连接胞 k−1 与 k（k = 0 与 k = m 为边界面，单侧）；
`Ghb k c = [k.val = c.val] − [k.val = c.val+1]`，z = G u − ĝ
（ĝ_σ = 面槽数据 (1/|σ|)∫_σ g ds；窗口 ghost 胞平均 g_{K*} 另立数据——D1 修复 = 两类
数据在类型上永不认同）。 -/
def Ghb (m : ℕ) : Matrix (Fin (m+1)) (Fin m) ℝ :=
  fun k c => (if (k.val = c.val) then (1:ℝ) else 0) + (if (k.val = c.val + 1) then (-1:ℝ) else 0)

/-- 开链行逐项展开 -/
lemma ghb_mulVec_apply (m : ℕ) (k : Fin (m+1)) (u : Fin m → ℝ) :
    (Ghb m *ᵥ u) k
      = ∑ c : Fin m,
          ((if k.val = c.val then (1:ℝ) else 0) + (if k.val = c.val + 1 then (-1:ℝ) else 0)) * u c := by
  rw [mulVec_apply']
  exact Finset.sum_congr rfl (fun c _ => rfl)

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

/-! ## 1c. D2 边界半权重机制（r3t-1 新增，spec §BOUNDARY 主战场的闭式形式化） -/

/-- 1D 反平均映射：recon h (u₋,u₀,u₊) = (a₀,a₁,a₂)（spec：a₀=ū−δ²ū/24、
a₁=(u₊−u₋)/(2h)、a₂=δ²ū/(2h²)；张量积组合的逐向因子） -/
noncomputable def recon1d (h um u0 up : ℝ) : ℝ × ℝ × ℝ :=
  (u0 - (up - 2*u0 + um)/24, (up - um)/(2*h), (up - 2*u0 + um)/(2*h^2))

/-- 逐胞能量（跳变量形；Q₂ 反平均映射下 a₁=(zl+zr)/2h、a₂=(zr−zl)/2h²）：
eWinJ = ½h[a₁² + (h²/3)a₂²] = ½∫(a₁+2a₂t)²（2 点 Gauss 精确） -/
noncomputable def eWinJ (h zl zr : ℝ) : ℝ :=
  (1/2) * h * (((zl + zr) / (2 * h))^2 + (h^2 / 3) * ((zr - zl) / (2 * h^2))^2)

/-- 跳变量形与 1D 锚反平均系数的对接：eWinJ 的 (a₁,a₂) = recon1d 的 (a₁,a₂) -/
theorem eWinJ_eq_recon (h um u0 up : ℝ) (hh : h ≠ 0) :
    eWinJ h (u0 - um) (up - u0)
      = (1/2) * h * (((recon1d h um u0 up).2.1)^2
        + (h^2 / 3) * ((recon1d h um u0 up).2.2)^2) := by
  simp only [eWinJ, recon1d]
  field_simp
  ring

/-- **D2 机制（1D 闭式）**：边界槽 z_σ = ū₀ − ĝ 是胞 0 的 zl；eWinJ 对 z_σ 的单侧共轭
= ½(a₁ − a₂h/3)（anq-1 findings §4.2 oracle 逐字）。边界面只属一胞 ⇒ 只有半份。 -/
theorem p1b_d2_boundary_half (h zl zr s : ℝ) (hh : h ≠ 0) :
    eWinJ h (zl + s) zr
      = eWinJ h zl zr
        + s * ((1/2) * ((zl + zr) / (2 * h) - ((zr - zl) / (2 * h^2)) * h / 3))
        + s^2 / (6 * h) := by
  simp only [eWinJ]
  field_simp
  ring

/-- **内部面两半凑满（机制）**：共享面跳同时移两窗（zrL+s、zlR+s）；
两侧单侧系数之和 = ½(a₁ᴸ+a₁ᴿ) + (h/6)(a₂ᴸ−a₂ᴿ)（Q₂ 数据下 = p′(面心)，见下条）。
「内部面两胞各半恰好凑满，边界无此凑法」的代数本体。 -/
theorem p1_interior_pair_half (h zlL zrL zlR zrR s : ℝ) (hh : h ≠ 0) :
    eWinJ h zlL (zrL + s) + eWinJ h (zlR + s) zrR
      = eWinJ h zlL zrL + eWinJ h zlR zrR
        + s * ((1/2) * ((zlL + zrL) / (2 * h) + ((zrL - zlL) / (2 * h^2)) * h / 3)
              + (1/2) * ((zlR + zrR) / (2 * h) - ((zrR - zlR) / (2 * h^2)) * h / 3))
        + s^2 / (3 * h) := by
  simp only [eWinJ]
  field_simp
  ring

/-- 内部面精确（Q₂ 数据）：跳 z(f) = h·p′(f) 三连 ⇒ 两侧系数之和 = p′(面心)，
内部面通量恒等式级精确（P3c 的 1D 因子）。 -/
theorem p1_interior_pair_exact (h c1 c2 x : ℝ) (hh : h ≠ 0) :
    (1/2) * ((h * (c1 + 2 * c2 * (x - h)) + h * (c1 + 2 * c2 * x)) / (2 * h)
        + ((h * (c1 + 2 * c2 * x) - h * (c1 + 2 * c2 * (x - h))) / (2 * h^2)) * h / 3)
      + (1/2) * ((h * (c1 + 2 * c2 * x) + h * (c1 + 2 * c2 * (x + h))) / (2 * h)
        - ((h * (c1 + 2 * c2 * (x + h)) - h * (c1 + 2 * c2 * x)) / (2 * h^2)) * h / 3)
      = c1 + 2 * c2 * x := by
  field_simp
  ring

/-- **D2 定标残差**：边界单侧 ×2 后仍差 (2/3)a₂h（精确单侧通量 p′(t=−h/2) = a₁ − a₂h）。
⇒ B1 的 q_σ(ĝ) 项结构上必需 ⇒ P1-boundary 判词「定义级」的数学根据。 -/
theorem p1b_d2_rescale_defect (a1 a2 h : ℝ) :
    2 * ((1/2) * (a1 - a2 * h / 3)) - (a1 - a2 * h) = (2/3) * a2 * h := by
  ring

/-- 开链行塌缩：中段行（0 < k.val < m）= 两端反号对 -/
lemma ghb_rowMid (m : ℕ) (u : Fin m → ℝ) (k : Fin (m+1))
    (hk0 : 0 < k.val) (hk1 : k.val < m) :
    (Ghb m *ᵥ u) k = u ⟨k.val, hk1⟩ - u ⟨k.val - 1, by omega⟩ := by
  rw [ghb_mulVec_apply]
  have hs : ∀ c : Fin m,
      ((if k.val = c.val then (1:ℝ) else 0) + (if k.val = c.val + 1 then (-1:ℝ) else 0)) * u c
        = (if k.val = c.val then u c else 0) - (if k.val = c.val + 1 then u c else 0) := by
    intro c
    by_cases h1 : k.val = c.val
    · by_cases h2 : k.val = c.val + 1
      · exact absurd (h1.symm.trans h2) (by omega)
      · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]
        norm_num
    · by_cases h2 : k.val = c.val + 1
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        norm_num
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        norm_num
  rw [Finset.sum_congr rfl (fun c _ => hs c), Finset.sum_sub_distrib]
  rw [sum_ite_val u k.val hk1, sum_ite_val_succ u k.val (by omega) hk0]

/-- 开链行塌缩：左边界行 = 单侧 u₀ -/
lemma ghb_row0 (m : ℕ) (hm : 0 < m) (u : Fin m → ℝ) : (Ghb m *ᵥ u) 0 = u ⟨0, hm⟩ := by
  rw [ghb_mulVec_apply]
  show ∑ c : Fin m,
      ((if (0:ℕ) = c.val then (1:ℝ) else 0) + (if (0:ℕ) = c.val + 1 then (-1:ℝ) else 0)) * u c
      = u ⟨0, hm⟩
  have hs : ∀ c : Fin m,
      ((if (0 : ℕ) = c.val then (1:ℝ) else 0) + (if (0:ℕ) = c.val + 1 then (-1:ℝ) else 0)) * u c
        = (if (0:ℕ) = c.val then u c else 0) := by
    intro c
    have h2 : ¬((0:ℕ) = c.val + 1) := by omega
    rw [if_neg h2]
    by_cases h1 : (0:ℕ) = c.val
    · rw [if_pos h1, if_pos h1]
      norm_num
    · rw [if_neg h1, if_neg h1]
      norm_num
  rw [Finset.sum_congr rfl (fun c _ => hs c)]
  exact sum_ite_val u 0 hm

/-- 开链行塌缩：右边界行 = 单侧 −u_{m−1} -/
lemma ghb_rowLast (m : ℕ) (hm : 0 < m) (u : Fin m → ℝ) :
    (Ghb m *ᵥ u) (Fin.last m) = -u ⟨m-1, by omega⟩ := by
  rw [ghb_mulVec_apply]
  show ∑ c : Fin m,
      ((if m = c.val then (1:ℝ) else 0) + (if m = c.val + 1 then (-1:ℝ) else 0)) * u c
      = -u ⟨m-1, by omega⟩
  have hs : ∀ c : Fin m,
      ((if m = c.val then (1:ℝ) else 0) + (if m = c.val + 1 then (-1:ℝ) else 0)) * u c
        = (if m = c.val + 1 then -u c else 0) := by
    intro c
    have h1 : ¬(m = c.val) := ne_of_gt c.isLt
    rw [if_neg h1]
    by_cases h2 : m = c.val + 1
    · rw [if_pos h2, if_pos h2]
      norm_num
    · rw [if_neg h2, if_neg h2]
      norm_num
  rw [Finset.sum_congr rfl (fun c _ => hs c)]
  have key := sum_ite_val_succ (m := m) (fun c => -u c) m (by omega) hm
  simpa using key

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

/-- 合成核刻画：ker A_h = 常数（周期 = PSD + 常数核的严格正定侧；binder：W.PosDef） -/
theorem p2_kernel_char
    (W : Matrix (Face nx ny) (Face nx ny) ℝ) (hW : W.PosDef) (u : Cell nx ny → ℝ) :
    Ah W u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  rw [p2_kerA_eq_kerG W hW]
  exact p2_kerGh_eq_const u

/-- 零能量刻画：E = 0 ↔ u = 常数（binder：W.PosDef） -/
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

/-- **Dirichlet 侧（开链）**：ker G_h = {0}（z=0 ⇒ ū₀=0、逐跳相等 ⇒ u=0）。
SPD 只在此口径谈（周期侧只称 PSD + 常数核）。 -/
theorem p2_kerGh_open_zero (m : ℕ) (hm : 0 < m) (u : Fin m → ℝ) :
    Ghb m *ᵥ u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hrow : ∀ k : Fin (m+1), (Ghb m *ᵥ u) k = 0 := fun k => congrFun h k
    have h0 : u ⟨0, hm⟩ = 0 := by
      have h := hrow 0
      rw [ghb_row0 m hm u] at h
      exact h
    have hchain : ∀ (i : ℕ) (hi : i < m), u ⟨i, hi⟩ = u ⟨0, hm⟩ := by
      intro i
      induction i with
      | zero => intro hi; rfl
      | succ i ih =>
        intro hi
        have hi' : i < m := Nat.lt_of_le_of_lt (Nat.le_succ i) hi
        have hi1 : i + 1 < m + 1 := Nat.lt_succ_of_lt hi
        have hk0 : (0 : ℕ) < (⟨i+1, hi1⟩ : Fin (m+1)).val := by simp
        have hk1 : (⟨i+1, hi1⟩ : Fin (m+1)).val < m := by simpa using hi
        have key : u ⟨i+1, hi⟩ - u ⟨i, hi'⟩ = 0 :=
          (ghb_rowMid m u ⟨i+1, hi1⟩ hk0 hk1).symm.trans (hrow ⟨i+1, hi1⟩)
        have ih' : u ⟨i, hi'⟩ = u ⟨0, hm⟩ := ih hi'
        linarith
    funext c
    have h1 : u c = u ⟨c.val, c.isLt⟩ := rfl
    have h2 : u ⟨c.val, c.isLt⟩ = u ⟨0, hm⟩ := hchain c.val c.isLt
    rw [h1, h2, h0]
    simp
  · intro h
    subst h
    simp

/-- **Dirichlet 严格正定**（binder：Wb.PosDef）：开链上 u ≠ 0 ⇒ uᵀA_h u > 0。
与周期侧对照：「Dirichlet/零均值商空间上才谈 SPD」的 Dirichlet 半边。 -/
theorem p2_dirichlet_spd (m : ℕ) (hm : 0 < m) (Wb : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hW : Wb.PosDef) (u : Fin m → ℝ) (hu : u ≠ 0) :
    0 < u ⬝ᵥ ((Ghb m) ᵀ *ᵥ (Wb *ᵥ (Ghb m *ᵥ u))) := by
  have hne : Ghb m *ᵥ u ≠ 0 := fun h => hu ((p2_kerGh_open_zero m hm u).mp h)
  have hq : (0:ℝ) < (Ghb m *ᵥ u) ⬝ᵥ (Wb *ᵥ (Ghb m *ᵥ u)) := by
    simpa using hW.dotProduct_mulVec_pos (x := Ghb m *ᵥ u) hne
  have key := dotProduct_mulVec_transpose (Ghb m) u (Wb *ᵥ (Ghb m *ᵥ u))
  rw [key]
  exact hq

/-- A_{tW} = t·A_W（标量 Λ 缩放） -/
theorem p2_Ah_scale (t : ℝ) (W : Matrix (Face nx ny) (Face nx ny) ℝ) (u : Cell nx ny → ℝ) :
    Ah (t • W) u = t • Ah W u := by
  simp only [Ah]
  rw [smul_mulVec', mulVec_smul']

/-- **均匀稳定（1D 标量 Λ 锚）**：A_{tW} = t·A_W ⇒ 广义特征值比 ≡ t = λ_min(Λ) = λ_max(Λ)，
与 h/N 无关（禁裸欧氏 λ_min——这里给的是对参考 Gram 的广义 Rayleigh 商精确恒等）。
2D 张量 Λ 的 [λ_min,λ_max] bracket = 数值波 F5，不在本探针（binder：W.PosSemidef）。 -/
theorem p2_gen_eig_scale (t : ℝ) (ht : 0 < t) (W : Matrix (Face nx ny) (Face nx ny) ℝ)
    (hW : W.PosSemidef) (u : Cell nx ny → ℝ) :
    u ⬝ᵥ Ah (t • W) u = t * (u ⬝ᵥ Ah W u) ∧ 0 ≤ u ⬝ᵥ Ah W u := by
  constructor
  · rw [p2_Ah_scale, dotProduct_smul_right']
  · have hq := quad_eq W u
    rw [hq]
    simpa using hW.dotProduct_mulVec_nonneg (Gh *ᵥ u)

/-! ## 3. P3：复现（1D 锚全链 + 2D 常张量 Λ 条件版） -/

/-- 契约矩规则（1D）：∫_{−h/2}^{h/2} t^{2k} = h^{2k+1}/(4^k(2k+1))（deg ≥ 2k 族规则的精确积分侧） -/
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

/-- 通量精确（一般面位）：跳 z(f)=h·p′(f) 三连 → 面模板 = p′(面心) -/
theorem p3_flux_face (h : ℝ) (hh : h ≠ 0) (c1 c2 x : ℝ) :
    w1d h (h * (c1 + 2*c2*(x - h))) (h * (c1 + 2*c2*x)) (h * (c1 + 2*c2*(x + h)))
      = c1 + 2*c2*x := by
  simp only [w1d]
  field_simp
  ring

/-- 残差精确：F̂ᴿ − F̂ᴸ = −h·p″ = −∫_{cell} div ∇p（Λ = I、p ∈ Q₂ ⇒ p″ = 2c₂ 常数） -/
theorem p3_residual_exact (h c1 c2 : ℝ) :
    (-(c1 + 2*c2*(h/2))) - (-(c1 + 2*c2*(-h/2))) = -(h * (2*c2)) := by
  ring

/-- Q₂ 胞平均（中心 y）：ū(y) = p(y) + c₂h²/12 -/
noncomputable def pbar (c0 c1 c2 h : ℝ) (y : ℝ) : ℝ := c0 + c1*y + c2*y^2 + c2*h^2/12

/-- **P3 复现定理（1D 锚全链，无条件）**：Q₂ 制造数据 p = c₀+c₁x+c₂x² 的胞平均 →
窗口跳 = h·p′(面)（跳-导数桥）→ W^1D 面模板 = p′(面心)（通量精确）→
F̂ = −φ = −a·p′（**½ 口径锚：F̂ = −p′，不是 −2p′**；M7 变异差 2）→
残差 r = F̂ᴿ − F̂ᴸ = −a·2c₂h = −∫_K div(Λ∇p)（Λ = a 常数）。制造解离散精确复现。 -/
theorem p3_repro_1d (h c0 c1 c2 x a : ℝ) (hh : h ≠ 0) :
    (-(a * (w1d h
          (pbar c0 c1 c2 h x - pbar c0 c1 c2 h (x - h))
          (pbar c0 c1 c2 h (x + h) - pbar c0 c1 c2 h x)
          (pbar c0 c1 c2 h (x + 2*h) - pbar c0 c1 c2 h (x + h)))))
      - (-(a * (w1d h
          (pbar c0 c1 c2 h (x - h) - pbar c0 c1 c2 h (x - 2*h))
          (pbar c0 c1 c2 h x - pbar c0 c1 c2 h (x - h))
          (pbar c0 c1 c2 h (x + h) - pbar c0 c1 c2 h x))))
      = -(a * (2*c2) * h) := by
  simp only [pbar, w1d]
  field_simp
  ring

/-! ## 3b. P3 复现（2D 常张量 Λ，条件版：通量精确性显式 binder） -/

/-- Q₂ 显式多项式 p(x,y) = k₀+k₁x+k₂y+k₃x²+k₄xy+k₅y² -/
def polyQ2 (k0 k1 k2 k3 k4 k5 x y : ℝ) : ℝ :=
  k0 + k1*x + k2*y + k3*x^2 + k4*x*y + k5*y^2

/-- ∂p/∂x = k₁ + 2k₃x + k₄y -/
def polyQ2_x (k1 k3 k4 x y : ℝ) : ℝ := k1 + 2*k3*x + k4*y

/-- ∂p/∂y = k₂ + k₄x + 2k₅y -/
def polyQ2_y (k2 k4 k5 x y : ℝ) : ℝ := k2 + k4*x + 2*k5*y

/-- x-面通量精确读数（面积分）：X = −h_y(a·p_x + b·p_y)|面心 -/
def fluxX_exact (a b hy k1 k2 k3 k4 k5 : ℝ) (x y : ℝ) : ℝ :=
  -(hy * (a * polyQ2_x k1 k3 k4 x y + b * polyQ2_y k2 k4 k5 x y))

/-- y-面通量精确读数（面积分）：Y = −h_x(b·p_x + c·p_y)|面心 -/
def fluxY_exact (b c hx k1 k2 k3 k4 k5 : ℝ) (x y : ℝ) : ℝ :=
  -(hx * (b * polyQ2_x k1 k3 k4 x y + c * polyQ2_y k2 k4 k5 x y))

/-- **P3 复现定理（2D 常张量 Λ=[[a,b],[b,c]]，条件版）**：binder = 面通量精确
（fX = X 精确读数、fY = Y 精确读数——P3c 水位的引理化，兑现靠重构+求积 = 数值波 F1/F2）。
结论：逐胞守恒账 r = X(x+h_x/2) − X(x−h_x/2) + Y(y+h_y/2) − Y(y−h_y/2)
= −h_xh_y(a·2k₃ + 2b·k₄ + c·2k₅) = −∫_K div(Λ∇p)，**混合块项 2b·p_{xy} 逐位在场**。
不洗白：这是条件定理（binder），不是无条件 pass。 -/
theorem p3_repro_2d_cond (a b c hx hy k1 k2 k3 k4 k5 x y : ℝ)
    (fX fY : ℝ → ℝ → ℝ)
    (hX : ∀ x y, fX x y = fluxX_exact a b hy k1 k2 k3 k4 k5 x y)
    (hY : ∀ x y, fY x y = fluxY_exact b c hx k1 k2 k3 k4 k5 x y) :
    fX (x + hx/2) y - fX (x - hx/2) y + fY x (y + hy/2) - fY x (y - hy/2)
      = -(hx * hy * (a * (2*k3) + 2 * b * k4 + c * (2*k5))) := by
  rw [hX (x + hx/2) y, hX (x - hx/2) y, hY x (y + hy/2), hY x (y - hy/2)]
  simp only [fluxX_exact, fluxY_exact, polyQ2_x, polyQ2_y]
  ring

/-! ## 4. P4：零手调参数；定标唯一强制 -/

/-- 逐胞恒等式∫(a₁+2a₂t)² = h[a₁² + γh²(2a₂)²] 对一切 a 成立 ⇒ γ = 1/12（唯一强制） -/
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

/-- **B1 边界定标常数唯一**：权重账 Σ_K w_Kσ = ½（边界）vs 1（内部）⇒ c·½ = 1 ⇒ c = 2 唯一
（「−2 即 D2 的 ½ 逆」；不是手调参数，是装配权重的唯一解）。 -/
theorem p4_b1_scale_unique (c : ℝ) (hc : ∀ x : ℝ, c * (1/2) * x = x) : c = 2 := by
  have h1 : c * (1/2) = 1 := by
    have := hc 1
    simpa using this
  calc c = c * 1 := by ring
    _ = c * ((1/2 : ℝ) * 2) := by ring
    _ = (c * (1/2)) * 2 := by ring
    _ = 1 * 2 := by rw [h1]
    _ = 2 := by ring

end ProbeR3t1

/-! ## 5. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeR3t1.p1_Gh_eq_neg_Dh
#print axioms ProbeR3t1.p1_z_eq_Gh_mulVec
#print axioms ProbeR3t1.p1_grad_E_half
#print axioms ProbeR3t1.p1_grad_E_full
#print axioms ProbeR3t1.p1_half_convention
#print axioms ProbeR3t1.p1_r_eq_DhT_fhat
#print axioms ProbeR3t1.p1_phi_blocks
#print axioms ProbeR3t1.p1_two_end_antisym
#print axioms ProbeR3t1.p1_cell_balance
#print axioms ProbeR3t1.p1_sum_zero
#print axioms ProbeR3t1.p1b_boundary_row_zero
#print axioms ProbeR3t1.p1b_boundary_row_last
#print axioms ProbeR3t1.p1b_boundary_single
#print axioms ProbeR3t1.p1b_load_split
#print axioms ProbeR3t1.p1b_d2_boundary_half
#print axioms ProbeR3t1.p1_interior_pair_half
#print axioms ProbeR3t1.p1_interior_pair_exact
#print axioms ProbeR3t1.p1b_d2_rescale_defect
#print axioms ProbeR3t1.p2_psd
#print axioms ProbeR3t1.p2_kerA_eq_kerG
#print axioms ProbeR3t1.p2_kerGh_eq_const
#print axioms ProbeR3t1.p2_kernel_char
#print axioms ProbeR3t1.p2_E_zero_iff
#print axioms ProbeR3t1.p2_kerGh_open_zero
#print axioms ProbeR3t1.p2_dirichlet_spd
#print axioms ProbeR3t1.p2_Ah_scale
#print axioms ProbeR3t1.p2_gen_eig_scale
#print axioms ProbeR3t1.p3_moment_even
#print axioms ProbeR3t1.p3_moment_odd
#print axioms ProbeR3t1.p3_cell_average
#print axioms ProbeR3t1.p3_cell_energy
#print axioms ProbeR3t1.p3_recon_exact
#print axioms ProbeR3t1.p3_recon_quadratic
#print axioms ProbeR3t1.p3_jump_exact
#print axioms ProbeR3t1.p3_flux_exact
#print axioms ProbeR3t1.p3_flux_face
#print axioms ProbeR3t1.p3_residual_exact
#print axioms ProbeR3t1.p3_repro_1d
#print axioms ProbeR3t1.p3_repro_2d_cond
#print axioms ProbeR3t1.p4_gamma_unique
#print axioms ProbeR3t1.p4_W1D_stencil
#print axioms ProbeR3t1.p4_b1_scale_unique
#print axioms ProbeR3t1.eWinJ_eq_recon

/-!
## 6. 变异测试记录（规则 8：断言必须能变红，且指对位置）

**M-D2 常数变异 KILLED ✓**：eWinJ 的 (h²/3) → (h²/4) ⇒ `p1b_d2_boundary_half` 变红
（残余 goal 显示 1/3 vs 1/4 系数失配，指对位置 = 横质量 (h²/3) 定标）；
`p1_interior_pair_half` 连带红。已改回，复跑 exit 0、axioms 仅三公理。
详见 probe/energy/r3t-1/mutation-test.log。

M7 镜像在场：`p1_grad_E_full` 钉全量口径变分线性项 = 2(Wz)·v（E'=zᵀWz ⇒ 梯度 2Wz、
F̂=−2p′，与锚数字差 2——½ 是口径不是修辞）。
-/
