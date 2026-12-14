import Mathlib

open scoped Matrix

/-!
# probe/energy/r3g-1/probe.lean —— incidence-coupled Gram 能量·基线版（r3g-1）

候选规格 `research/energy/candidates/r3g-1/spec.md`；数学论证 `mathSketch.md`（规则 1 先行）。
契约口径（全程一致，**禁用「F = ∂E/∂u」**）：
**z = G_h u**（有向面变量）· **φ = ∂E/∂z**（面共轭）· **r = ∇_u E = G_hᵀ φ**（单元残差）·
**P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂**（面局部单值、两端反号、边界面单侧项）。
SPD 口径：A_h = G_hᵀ W_h G_h；对称 = W_h 对称，半正定 = W_h 半正定（二次型口径）；
严格正定须核刻画 ker A_h = ker G_h = 常数（周期/Neumann = PSD + 常数核；
Dirichlet/零均值商空间上才谈 SPD）。

## 实际方程（spec energy/fluxRule 逐字，非简化替身）

z = [Dū; m]：z_face = D_h ū + ĝ（内部面行 ū_L − ū_K，边界面行 ĝ_σ − ū_K，**G_h = D_h 逐字**）；
E = ½ zᵀ W_h z（**½ 钉死**；W_h = [[H,C],[Cᵀ,M]]）；**F̂ := ∂E/∂(Dū) = (φ)_face = H z_face + C m**
（每面一个数——面局部单值）；ψ = (φ)_moment = Cᵀ z_face + M m；φ = W_h z；
**r_mean = ∇_ū E = D_hᵀ F̂**（r 以中心差分定义、二次精确 ⇒ incidence 分解是定理而非定义）。
边界反应通量 R_σ := −F̂_σ。

## binder 账本（条件定理如实上报）
`hHsymm`（W_h 对称的面块 H ᵀ = H）· `hWpsd`/`hWpd`（W_h 半正定/正定，二次型口径）·
`hnt`（内部面 src ≠ tgt）· `hnb`（无 Dirichlet 行，周期/Neumann）·
`hconn`（网格图连通，ReflTransGen 邻接闭包）· `hdircov`（Dirichlet 覆盖：每胞有边界面入射）·
`hP3b`（P3b 行精确 = 复现前提）。均匀稳定证书不进本探针（D 类缺口，not-run）。
-/

namespace ProbeR3g1

/-! ## 0. 基础工具（hke-2 已验证同款 + r3g-1 新增） -/

/-- 单位基向量 e_i -/
def evec {Cell : Type} [DecidableEq Cell] (i : Cell) : Cell → ℝ :=
  fun j => if j = i then (1:ℝ) else 0

/-- Bool 二分（避免 `cases h : b` 的泛化坑） -/
theorem eq_false_or_eq_true' (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

/-- mulVec 逐项展开：(M *ᵥ v) i = Σ_j M i j * v j -/
theorem vec_row_apply {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) (i : m) : (M *ᵥ v) i = ∑ j, M i j * v j := by
  rw [Matrix.mulVec_apply, dotProduct]
  exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.row_apply])

/-- 转置 mulVec 逐项展开：(Mᵀ *ᵥ v) i = Σ_j M j i * v j -/
theorem transpose_mulVec_apply' {m m' : Type} [Fintype m] [Fintype m']
    (M : Matrix m m' ℝ) (v : m → ℝ) (i : m') :
    (Matrix.transpose M *ᵥ v) i = ∑ j, M j i * v j := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.transpose_apply, Matrix.row_apply]

/-- Σ_i (if a = i then g i else 0) = g a -/
theorem sum_ite_single {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (g : ι → ℝ) :
    (∑ i : ι, (if a = i then g i else 0)) = g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Σ_i (if i = a then g i else 0) = g a -/
theorem sum_ite_single' {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (g : ι → ℝ) :
    (∑ i : ι, (if i = a then g i else 0)) = g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [if_neg hb]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- x ⬝ᵥ e_c = x c -/
theorem dotProduct_evec {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (x : Cell → ℝ) (c : Cell) : x ⬝ᵥ evec c = x c := by
  simp only [dotProduct]
  have hpt : ∀ i : Cell, x i * evec c i = (if i = c then x i else 0) := by
    intro i
    by_cases hi : i = c <;> simp [evec, hi]
  rw [Finset.sum_congr rfl (fun i _ => hpt i)]
  exact sum_ite_single' c x

theorem dotProduct_smul_right' {n : Type} [Fintype n] (x y : n → ℝ) (c : ℝ) :
    x ⬝ᵥ (c • y) = c * (x ⬝ᵥ y) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  have hpt : ∀ i : n, x i * (c * y i) = c * (x i * y i) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.mul_sum]

theorem dotProduct_smul_left' {n : Type} [Fintype n] (c : ℝ) (x y : n → ℝ) :
    (c • x) ⬝ᵥ y = c * (x ⬝ᵥ y) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  have hpt : ∀ i : n, c * x i * y i = c * (x i * y i) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.mul_sum]

theorem dotProduct_add_right' {n : Type} [Fintype n] (x y z : n → ℝ) :
    x ⬝ᵥ (y + z) = x ⬝ᵥ y + x ⬝ᵥ z := by
  simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotProduct_add_left' {n : Type} [Fintype n] (x y z : n → ℝ) :
    (x + y) ⬝ᵥ z = x ⬝ᵥ z + y ⬝ᵥ z := by
  simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotProduct_zero_right' {n : Type} [Fintype n] (x : n → ℝ) :
    x ⬝ᵥ (0 : n → ℝ) = 0 := by
  simp [dotProduct]

/-- u ⬝ᵥ (Mᵀ *ᵥ w) = (M *ᵥ u) ⬝ᵥ w -/
theorem dotProduct_mulVec_transpose {m m' : Type} [Fintype m] [Fintype m']
    (M : Matrix m m' ℝ) (u : m' → ℝ) (w : m → ℝ) :
    u ⬝ᵥ (Mᵀ *ᵥ w) = (M *ᵥ u) ⬝ᵥ w := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

theorem mulVec_smul_right {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (c : ℝ) (v : n → ℝ) :
    M *ᵥ (c • v) = c • (M *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hpt : ∀ j : n, M.row i j * (c * v j) = c * (M.row i j * v j) := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.mul_sum]

theorem mulVec_smul_left {m n : Type} [Fintype m] [Fintype n]
    (c : ℝ) (M : Matrix m n ℝ) (v : n → ℝ) :
    (c • M) *ᵥ v = c • (M *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hpt : ∀ j : n, (c • M).row i j * v j = c * (M.row i j * v j) := fun j => by
    simp [Matrix.row_apply, mul_assoc]
  rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.mul_sum]

theorem transpose_smul' {m n : Type} (c : ℝ) (A : Matrix m n ℝ) :
    (c • A) ᵀ = c • (A ᵀ) := by
  rfl

/-- Pi 代数（差分重组）：(a + c) − (b + d) = (a − b) + (c − d) -/
theorem pi_sub_add_sub {n : Type} (a b c d : n → ℝ) :
    (a + c) - (b + d) = (a - b) + (c - d) := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-! ## 1. 有向面关联：D_h / G_h / z（契约口径） -/

/-- 有向面关联：内部面 f 从 src f 指向 tgt f；isB = Dirichlet 边界面标志；
ghat = 边界面平均 g（ghost 读法，只经 z 进能量）。 -/
structure Incid (Cell Face : Type*) where
  /-- 面起点（边界面的唯一邻胞） -/
  src : Face → Cell
  /-- 面终点（边界面不使用） -/
  tgt : Face → Cell
  /-- Dirichlet 边界面标志 -/
  isB : Face → Bool
  /-- 边界面平均 g -/
  ghat : Face → ℝ

namespace Incid

variable {Cell Face : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Face]

/-- **D_h 行**：内部面 e_tgt − e_src、边界面 −e_src（z = D_h ū + ĝ 逐字；G_h = D_h） -/
def dhM (t : Incid Cell Face) : Matrix Face Cell ℝ :=
  fun f c => (if t.src f = c then (-1:ℝ) else 0)
    + (if t.isB f = true then (0:ℝ) else if t.tgt f = c then (1:ℝ) else 0)

/-- 契约：G_h = D_h（r3g-1 边界 ghost 约定使 z = Dū 逐字统一） -/
def ghM (t : Incid Cell Face) : Matrix Face Cell ℝ := t.dhM

/-- 边界行 ĝ 仿射项：g f = if isB f then ĝ f else 0 -/
def gvec (t : Incid Cell Face) : Face → ℝ :=
  fun f => if t.isB f = true then t.ghat f else 0

/-- 有向面变量 z_face = D_h ū + ĝ：内部面 ū_L − ū_K、边界面 ĝ_σ − ū_K -/
def zface (t : Incid Cell Face) (u : Cell → ℝ) : Face → ℝ :=
  fun f => if t.isB f = true then t.ghat f - u (t.src f) else u (t.tgt f) - u (t.src f)

/-- D_h 行作用（一般式）：(D_h u)_f = −u(src) + [内部面] u(tgt) -/
theorem dhM_mulVec_apply (t : Incid Cell Face) (u : Cell → ℝ) (f : Face) :
    (t.dhM *ᵥ u) f = - u (t.src f) + (if t.isB f = true then (0:ℝ) else u (t.tgt f)) := by
  rw [vec_row_apply]
  have h1 : ∀ c : Cell, t.dhM f c * u c
      = (if t.src f = c then - u c else 0)
        + (if t.isB f = true then 0 else if t.tgt f = c then u c else 0) := by
    intro c
    rcases eq_false_or_eq_true' (t.isB f) with hc | hc
    <;> by_cases hs : t.src f = c <;> by_cases ht : t.tgt f = c
    <;> simp [dhM, hc, hs, ht]
  calc ∑ c, t.dhM f c * u c
      = ∑ c, ((if t.src f = c then - u c else 0)
          + (if t.isB f = true then 0 else if t.tgt f = c then u c else 0)) :=
        Finset.sum_congr rfl (fun c _ => h1 c)
    _ = (∑ c, (if t.src f = c then - u c else 0))
        + ∑ c, (if t.isB f = true then 0 else if t.tgt f = c then u c else 0) :=
        Finset.sum_add_distrib
    _ = - u (t.src f) + ∑ c, (if t.isB f = true then 0 else if t.tgt f = c then u c else 0) := by
        rw [sum_ite_single]
    _ = - u (t.src f) + (if t.isB f = true then 0 else u (t.tgt f)) := by
        rcases eq_false_or_eq_true' (t.isB f) with hc | hc <;> simp [hc, sum_ite_single]

/-- 契约①：z = G_h u（+边界 ĝ 仿射项），G_h = D_h -/
theorem zface_eq (t : Incid Cell Face) (u : Cell → ℝ) :
    t.zface u = t.dhM *ᵥ u + t.gvec := by
  funext f
  simp only [Pi.add_apply]
  rw [dhM_mulVec_apply]
  rcases eq_false_or_eq_true' (t.isB f) with hc | hc
  <;> simp [zface, gvec, hc]
  <;> ring

/-- **内部面两端系数**：src 端 −1（两端反号的关联源头） -/
theorem dhM_interior_src (t : Incid Cell Face) (f : Face) (hb : t.isB f = false)
    (hnt : t.src f ≠ t.tgt f) : t.dhM f (t.src f) = -1 := by
  by_cases ht : t.tgt f = t.src f
  · exact absurd ht (Ne.symm hnt)
  · simp [dhM, hb, ht]

/-- **内部面两端系数**：tgt 端 +1 -/
theorem dhM_interior_tgt (t : Incid Cell Face) (f : Face) (hb : t.isB f = false)
    (hnt : t.src f ≠ t.tgt f) : t.dhM f (t.tgt f) = 1 := by
  by_cases hs : t.src f = t.tgt f
  · exact absurd hs hnt
  · simp [dhM, hb, hs]

/-- 内部面其余列系数为 0 -/
theorem dhM_interior_other (t : Incid Cell Face) (f : Face) (hb : t.isB f = false)
    (c : Cell) (hcs : c ≠ t.src f) (hct : c ≠ t.tgt f) : t.dhM f c = 0 := by
  by_cases hs : t.src f = c
  · exact absurd hs (Ne.symm hcs)
  · by_cases ht : t.tgt f = c
    · exact absurd ht (Ne.symm hct)
    · simp [dhM, hb, hs, ht]

/-- **边界面单侧系数**：唯一邻胞端 −1 -/
theorem dhM_bdry_src (t : Incid Cell Face) (f : Face) (hb : t.isB f = true) :
    t.dhM f (t.src f) = -1 := by
  simp [dhM, hb]

/-- 边界面其余列系数为 0（单侧：只进 K 方程） -/
theorem dhM_bdry_other (t : Incid Cell Face) (f : Face) (hb : t.isB f = true)
    (c : Cell) (hc : c ≠ t.src f) : t.dhM f c = 0 := by
  by_cases hs : t.src f = c
  · exact absurd hs (Ne.symm hc)
  · simp [dhM, hb, hs]

/-- **D_h 行和**：内部面 0（两端反号自动消）、边界面 −1 -/
theorem dhM_row_sum (t : Incid Cell Face) (f : Face) :
    ∑ c : Cell, t.dhM f c = if t.isB f = true then (-1:ℝ) else 0 := by
  have h : ∀ c : Cell, t.dhM f c
      = (if t.src f = c then (-1:ℝ) else 0)
        + (if t.isB f = true then (0:ℝ) else if t.tgt f = c then (1:ℝ) else 0) :=
    fun _ => rfl
  rw [Finset.sum_congr rfl (fun c _ => h c), Finset.sum_add_distrib]
  rw [sum_ite_single]
  rcases eq_false_or_eq_true' (t.isB f) with hc | hc <;> simp [hc, sum_ite_single]

end Incid

open Incid

/-! ## 2. Gram 能量层（W_h 块、E、F̂、ψ、r；实际方程，非简化替身） -/

/-- W_h 块结构 [[H,C],[Cᵀ,M]] -/
structure Wh (Face MIdx : Type) where
  /-- 面-面块 -/
  H : Matrix Face Face ℝ
  /-- 面-矩块 -/
  C : Matrix Face MIdx ℝ
  /-- 矩-矩块 -/
  M : Matrix MIdx MIdx ℝ

namespace Wh

/-- W_h 尺度化（P4 缩放不变用） -/
def scale {Face MIdx : Type} (W : Wh Face MIdx) (lam : ℝ) : Wh Face MIdx :=
  ⟨lam • W.H, lam • W.C, lam • W.M⟩

end Wh

variable {Cell Face MIdx : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Face]
  [DecidableEq Face] [Fintype MIdx]

/-- W_h 二次型 qW(zf,m) = zf⋅(H zf + C m) + m⋅(Cᵀ zf + M m)（= zᵀW_h z） -/
def qW (W : Wh Face MIdx) (zf : Face → ℝ) (mm : MIdx → ℝ) : ℝ :=
  zf ⬝ᵥ (W.H *ᵥ zf + W.C *ᵥ mm) + mm ⬝ᵥ (W.Cᵀ *ᵥ zf + W.M *ᵥ mm)

/-- **能量 E := ½ zᵀ W_h z**（z = [D_h ū + ĝ; m]；**½ 钉死**，anq-1 factor-2 教训） -/
noncomputable def E (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) : ℝ :=
  (1/2 : ℝ) * qW W (t.zface u) m

/-- **显式构造 F̂ := ∂E/∂(Dū) = (φ)_face = H z_face + C m**（每面一个数） -/
def fhat (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) : Face → ℝ :=
  W.H *ᵥ t.zface u + W.C *ᵥ m

/-- ψ := (φ)_moment = Cᵀ z_face + M m -/
def psi (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) : MIdx → ℝ :=
  W.Cᵀ *ᵥ t.zface u + W.M *ᵥ m

/-- 边界反应通量 R_σ := −F̂_σ（外向物理通量，显式符号读法） -/
def reactFlux (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) : Face → ℝ :=
  - fhat t W u m

/-- incidence 分解形残差：r = D_hᵀ F̂ -/
def rDecomp (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) : Cell → ℝ :=
  t.dhM ᵀ *ᵥ fhat t W u m

/-- 梯度（中心差分；二次多项式精确）：r_c = (E(ū+e_c,m) − E(ū−e_c,m))/2 -/
noncomputable def rvec (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) (c : Cell) : ℝ :=
  (E t W (u + evec c) m - E t W (u - evec c) m) / 2

/-- 增量方向二次项 q_H(v) = ½ (D_h v)⋅(H D_h v) -/
noncomputable def qh (t : Incid Cell Face) (W : Wh Face MIdx) (v : Cell → ℝ) : ℝ :=
  (1/2 : ℝ) * ((t.dhM *ᵥ v) ⬝ᵥ (W.H *ᵥ (t.dhM *ᵥ v)))

/-- 齐次算子 A_h = G_hᵀ W_h G_h 的块作用（无 ĝ） -/
def avec (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) : (Cell → ℝ) × (MIdx → ℝ) :=
  (t.dhM ᵀ *ᵥ (W.H *ᵥ (t.dhM *ᵥ u) + W.C *ᵥ m),
    W.Cᵀ *ᵥ (t.dhM *ᵥ u) + W.M *ᵥ m)

/-- A_h 二次型（= xᵀ A_h x = qW(D_h ū, m)） -/
def qA (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) : ℝ :=
  qW W (t.dhM *ᵥ u) m

/-- 能量变量 z = [z_face; m]（Sum 索引） -/
def zfun (t : Incid Cell Face) (u : Cell → ℝ) (m : MIdx → ℝ) : Face ⊕ MIdx → ℝ :=
  Sum.elim (t.zface u) m

/-- 块矩阵 W_h = [[H,C],[Cᵀ,M]]（φ = W_h z 的字面形） -/
def whM (W : Wh Face MIdx) : Matrix (Face ⊕ MIdx) (Face ⊕ MIdx) ℝ :=
  Matrix.fromBlocks W.H W.C W.Cᵀ W.M

/-! ## 3. P1：显式构造 F̂ 并证 r = D_hᵀ F̂（incidence 分解结构恒等式） -/

/-- 契约①：z = G_h u（+ ĝ 仿射项），G_h = D_h -/
theorem p1_z_eq_Gh_mulVec (t : Incid Cell Face) (u : Cell → ℝ) :
    t.zface u = t.ghM *ᵥ u + t.gvec :=
  t.zface_eq u

/-- 契约②：G_h = D_h 逐字 -/
theorem p1_Gh_eq_Dh (t : Incid Cell Face) : t.ghM = t.dhM := rfl

/-- 显式构造：F̂ = H z_face + C m（面局部单值：每面一个数） -/
theorem p1_fhat_explicit (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) :
    fhat t W u m = W.H *ᵥ t.zface u + W.C *ᵥ m := rfl

/-- 契约③：φ = W_h z 的面分量 = F̂ -/
theorem p1_phi_face (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) (f : Face) :
    (whM W *ᵥ zfun t u m) (Sum.inl f) = fhat t W u m f := by
  simp only [whM, zfun, fhat, vec_row_apply]
  rw [Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr]
  rw [← vec_row_apply, ← vec_row_apply]
  rfl

/-- 契约③：φ = W_h z 的矩分量 = ψ -/
theorem p1_phi_moment (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) (k : MIdx) :
    (whM W *ᵥ zfun t u m) (Sum.inr k) = psi t W u m k := by
  simp only [whM, zfun, psi, vec_row_apply]
  rw [Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr]
  rw [← vec_row_apply, ← vec_row_apply]
  rfl

/-- z_face 对 (ū, s·v) 的仿射展开（ĝ 在增量中抵消） -/
theorem zface_smul_add (t : Incid Cell Face) (u v : Cell → ℝ) (s : ℝ) :
    t.zface (u + s • v) = t.zface u + s • (t.dhM *ᵥ v) := by
  rw [t.zface_eq, t.zface_eq, Matrix.mulVec_add, mulVec_smul_right]
  simp only [add_assoc, add_left_comm, add_comm]

/-- qW 交叉展开（P1 发动机之一；H 对称）：
qW(zf + dv, m) = qW(zf,m) + 2·((H zf + C m)⋅dv) + dv⋅(H dv) -/
theorem qW_cross (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (zf dv : Face → ℝ) (mm : MIdx → ℝ) :
    qW W (zf + dv) mm
      = qW W zf mm + 2 * ((W.H *ᵥ zf + W.C *ᵥ mm) ⬝ᵥ dv) + (dv ⬝ᵥ (W.H *ᵥ dv)) := by
  have h1 : (W.H *ᵥ zf) ⬝ᵥ dv = zf ⬝ᵥ (W.H *ᵥ dv) := by
    have h := dotProduct_mulVec_transpose W.H zf dv
    rw [hH] at h
    exact h.symm
  have h2 : (W.C *ᵥ mm) ⬝ᵥ dv = mm ⬝ᵥ (W.Cᵀ *ᵥ dv) :=
    (dotProduct_mulVec_transpose W.C mm dv).symm
  have hd1 : dv ⬝ᵥ (W.H *ᵥ zf) = (W.H *ᵥ zf) ⬝ᵥ dv := dotProduct_comm _ _
  have hd2 : dv ⬝ᵥ (W.C *ᵥ mm) = (W.C *ᵥ mm) ⬝ᵥ dv := dotProduct_comm _ _
  simp only [qW, Matrix.mulVec_add, dotProduct_add_right', dotProduct_add_left']
  rw [hd1, hd2, h1, h2]
  ring

/-- qW 沿 s·dv 的二项展开：s 系数 = 2·F̂⋅(D_h v)，s² 系数 = dv⋅(H dv) -/
theorem qW_expand (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (zf dv : Face → ℝ) (mm : MIdx → ℝ) (s : ℝ) :
    qW W (zf + s • dv) mm
      = qW W zf mm + s * (2 * ((W.H *ᵥ zf + W.C *ᵥ mm) ⬝ᵥ dv))
        + s ^ 2 * (dv ⬝ᵥ (W.H *ᵥ dv)) := by
  rw [qW_cross W hH zf (s • dv) mm]
  have hA : ((W.H *ᵥ zf + W.C *ᵥ mm) ⬝ᵥ (s • dv))
      = s * ((W.H *ᵥ zf + W.C *ᵥ mm) ⬝ᵥ dv) :=
    dotProduct_smul_right' (W.H *ᵥ zf + W.C *ᵥ mm) dv s
  have hB : (s • dv) ⬝ᵥ (W.H *ᵥ (s • dv))
      = s ^ 2 * (dv ⬝ᵥ (W.H *ᵥ dv)) := by
    rw [mulVec_smul_right, dotProduct_smul_left', dotProduct_smul_right']
    ring
  rw [hA, hB]
  ring

/-- **P1 梯度恒等式**：E(ū + s v, m) = E(ū,m) + s·(r ⋅ v) + s²·q_H(v)，
其中 r = D_hᵀ F̂ —— 这是「r = ∇_ū E」的有限差分精确形式 -/
theorem p1_grad_polar (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (t : Incid Cell Face) (u v : Cell → ℝ) (m : MIdx → ℝ) (s : ℝ) :
    E t W (u + s • v) m
      = E t W u m + s * (rDecomp t W u m ⬝ᵥ v) + s ^ 2 * qh t W v := by
  have hz : t.zface (u + s • v) = t.zface u + s • (t.dhM *ᵥ v) := zface_smul_add t u v s
  have hq := qW_expand W hH (t.zface u) (t.dhM *ᵥ v) m s
  have hr : rDecomp t W u m ⬝ᵥ v
      = (W.H *ᵥ t.zface u + W.C *ᵥ m) ⬝ᵥ (t.dhM *ᵥ v) := by
    simp only [rDecomp]
    rw [dotProduct_comm (t.dhM ᵀ *ᵥ fhat t W u m) v,
      dotProduct_mulVec_transpose t.dhM v (fhat t W u m), dotProduct_comm]
    rfl
  simp only [E, hz, hq, qh]
  rw [hr]
  ring

/-- **P1 核心：r = D_hᵀ F̂**（r 以中心差分定义、二次精确 ⇒ 恒等式是定理非定义） -/
theorem p1_r_eq_DhT_fhat (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (t : Incid Cell Face) (u : Cell → ℝ) (m : MIdx → ℝ) :
    rvec t W u m = t.dhM ᵀ *ᵥ fhat t W u m := by
  funext c
  simp only [rvec]
  have hpos : E t W (u + evec c) m
      = E t W u m + (rDecomp t W u m ⬝ᵥ evec c) + qh t W (evec c) := by
    have h := p1_grad_polar W hH t u (evec c) m 1
    simp only [one_smul, one_mul, one_pow] at h
    exact h
  have hneg : E t W (u - evec c) m
      = E t W u m - (rDecomp t W u m ⬝ᵥ evec c) + qh t W (evec c) := by
    have h := p1_grad_polar W hH t u (evec c) m (-1)
    rw [neg_one_smul] at h
    rw [sub_eq_add_neg]
    rw [h]
    ring
  have hsub : E t W (u + evec c) m - E t W (u - evec c) m
      = 2 * (rDecomp t W u m ⬝ᵥ evec c) := by
    rw [hpos, hneg]
    ring
  rw [hsub, dotProduct_evec]
  exact mul_div_cancel_left₀ (rDecomp t W u m c) (by norm_num)

/-- 链式法则层：r = G_hᵀ φ（G_h = D_h，φ_face = F̂） -/
theorem p1_r_eq_GhT_phi (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (t : Incid Cell Face) (u : Cell → ℝ) (m : MIdx → ℝ) :
    rvec t W u m = t.ghM ᵀ *ᵥ fhat t W u m := by
  rw [p1_r_eq_DhT_fhat W hH t u m]
  rfl

/-- **incidence 分解**：r = Σ_σ F̂_σ · (D_h 行 σ)ᵀ —— 每面一个标量、面局部单值 -/
theorem p1_r_decomp (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (t : Incid Cell Face) (u : Cell → ℝ) (m : MIdx → ℝ) :
    rvec t W u m = ∑ f : Face, (fhat t W u m f) • (fun c : Cell => t.dhM f c) := by
  rw [p1_r_eq_DhT_fhat W hH t u m]
  funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [transpose_mulVec_apply']
  refine Finset.sum_congr rfl (fun f _ => mul_comm _ _)

/-- 逐胞守恒式（有限体积通量差形式）：r_K = Σ_σ D_h(σ,K) F̂_σ -/
theorem p1_cell_balance (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (t : Incid Cell Face) (u : Cell → ℝ) (m : MIdx → ℝ) (c : Cell) :
    rvec t W u m c = ∑ f : Face, t.dhM f c * fhat t W u m f := by
  rw [p1_r_eq_DhT_fhat W hH t u m]
  exact transpose_mulVec_apply' t.dhM (fhat t W u m) c

/-- **两端反号**（内部面 σ=K|L）：K 端 −F̂_σ、L 端 +F̂_σ —— 同一数、两端反号（恒等式级） -/
theorem p1_two_end_antisym (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) (f : Face)
    (hb : t.isB f = false) (hnt : t.src f ≠ t.tgt f) :
    t.dhM f (t.src f) * fhat t W u m f = - fhat t W u m f
      ∧ t.dhM f (t.tgt f) * fhat t W u m f = fhat t W u m f
      ∧ t.dhM f (t.src f) * fhat t W u m f
        = - (t.dhM f (t.tgt f) * fhat t W u m f) := by
  rw [dhM_interior_src t f hb hnt, dhM_interior_tgt t f hb hnt]
  constructor
  · ring
  · constructor <;> ring

/-- **边界面单侧项**（σ⊂∂K）：只进 K 行、贡献 −F̂_σ；R_σ = −F̂_σ 显式可读 -/
theorem p1_boundary_one_sided (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) (f : Face) (hb : t.isB f = true) :
    t.dhM f (t.src f) * fhat t W u m f = reactFlux t W u m f
      ∧ ∀ c : Cell, c ≠ t.src f → t.dhM f c * fhat t W u m f = 0 := by
  constructor
  · rw [dhM_bdry_src t f hb]
    simp [reactFlux]
  · intro c hc
    rw [dhM_bdry_other t f hb c hc]
    ring

/-- **边界面单侧项（单面胞推论）**：若 K 只入射边界面 f0、无内部面指向 K，
则 r_K = −F̂_f0 = R_f0（单侧、一个数、只进 K 方程） -/
theorem p1b_boundary_single_face_cell (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (t : Incid Cell Face) (u : Cell → ℝ) (m : MIdx → ℝ) (K : Cell) (f0 : Face)
    (hb0 : t.isB f0 = true) (hs0 : t.src f0 = K)
    (hs : ∀ f : Face, t.src f = K → f = f0)
    (ht : ∀ f : Face, t.isB f = false → t.tgt f ≠ K) :
    rvec t W u m K = reactFlux t W u m f0 := by
  have hpoint : ∀ f : Face, t.dhM f K * fhat t W u m f
      = (if f = f0 then - fhat t W u m f else 0) := by
    intro f
    by_cases hf : f = f0
    · rw [hf, ← hs0, dhM_bdry_src t f0 hb0]
      simp
    · have hsrc_ne : t.src f ≠ K := by
        intro hK
        exact hf (hs f hK)
      rcases eq_false_or_eq_true' (t.isB f) with hb | hb
      · by_cases htg : t.tgt f = K
        · exact absurd htg (ht f hb)
        · have hne_src : K ≠ t.src f := Ne.symm hsrc_ne
          have hne_tgt : K ≠ t.tgt f := Ne.symm htg
          rw [dhM_interior_other t f hb K hne_src hne_tgt, if_neg hf]
          ring
      · rw [dhM_bdry_other t f hb K (Ne.symm hsrc_ne), if_neg hf]
        ring
  rw [p1_cell_balance W hH t u m K,
    Finset.sum_congr rfl (fun f _ => hpoint f), sum_ite_single']
  simp [reactFlux]

/-- **全局平衡**：1ᵀ r = −Σ_{σ⊂∂Ω} F̂_σ = Σ_∂ R_σ（精确恒等） -/
theorem p1_global_balance (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (t : Incid Cell Face) (u : Cell → ℝ) (m : MIdx → ℝ) :
    ∑ c : Cell, rvec t W u m c
      = ∑ f : Face, (if t.isB f = true then reactFlux t W u m f else 0) := by
  have h1 : ∀ c : Cell, rvec t W u m c = ∑ f : Face, t.dhM f c * fhat t W u m f :=
    p1_cell_balance W hH t u m
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Face, (∑ c : Cell, t.dhM f c * fhat t W u m f)
      = fhat t W u m f * ∑ c : Cell, t.dhM f c := by
    intro f
    rw [← Finset.sum_mul, mul_comm]
  simp only [h2, dhM_row_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rcases eq_false_or_eq_true' (t.isB f) with hc | hc <;> simp [hc, reactFlux]

/-! ## 4. P2：ker A_h = ker G_h = 常数（binder 显式；SPD 口径分清） -/

/-- xᵀ A_h x = qW(D_h ū, m)（**无需 W 对称**） -/
theorem p2_qA_eq_xAx (t : Incid Cell Face) (W : Wh Face MIdx)
    (u : Cell → ℝ) (m : MIdx → ℝ) :
    u ⬝ᵥ (avec t W u m).1 + m ⬝ᵥ (avec t W u m).2 = qA t W u m := by
  simp only [avec, qA, qW, dotProduct_mulVec_transpose]

/-- **半正定**（contract：W_h 半正定 ⇒ A_h 半正定，二次型口径） -/
theorem p2_psd (W : Wh Face MIdx)
    (hWpsd : ∀ (zf : Face → ℝ) (mm : MIdx → ℝ), 0 ≤ qW W zf mm)
    (t : Incid Cell Face) (u : Cell → ℝ) (m : MIdx → ℝ) : 0 ≤ qA t W u m :=
  hWpsd _ _

/-- **ker A_h = ker G_h**（contract 字面；W_h 正定 binder） -/
theorem p2_kerA_eq_kerG (W : Wh Face MIdx)
    (hWpd : ∀ (zf : Face → ℝ) (mm : MIdx → ℝ), qW W zf mm = 0 → zf = 0 ∧ mm = 0)
    (t : Incid Cell Face) (u : Cell → ℝ) (m : MIdx → ℝ) :
    avec t W u m = (0, 0) ↔ t.dhM *ᵥ u = 0 ∧ m = 0 := by
  constructor
  · intro h
    have hxAx : u ⬝ᵥ (avec t W u m).1 + m ⬝ᵥ (avec t W u m).2 = 0 := by
      rw [h]
      simp [dotProduct]
    rw [p2_qA_eq_xAx t W u m] at hxAx
    exact hWpd (t.dhM *ᵥ u) m hxAx
  · rintro ⟨hu, hm⟩
    simp [avec, hu, hm, Matrix.mulVec_zero]

/-- ker G_h 逐行刻画：内部面跳跃为零、边界面邻胞值为零 -/
theorem p2_kerG_char (t : Incid Cell Face) (u : Cell → ℝ) :
    t.dhM *ᵥ u = 0 ↔ (∀ f : Face, t.isB f = false → u (t.tgt f) = u (t.src f))
      ∧ (∀ f : Face, t.isB f = true → u (t.src f) = 0) := by
  constructor
  · intro h
    have hp : ∀ f : Face, (t.dhM *ᵥ u) f = 0 := fun f => congrFun h f
    constructor
    · intro f hf
      have hpf := hp f
      rw [dhM_mulVec_apply] at hpf
      simp [hf] at hpf
      linarith
    · intro f hf
      have hpf := hp f
      rw [dhM_mulVec_apply] at hpf
      simp [hf] at hpf
      linarith
  · rintro ⟨hj, hb⟩
    funext f
    rw [dhM_mulVec_apply]
    rcases eq_false_or_eq_true' (t.isB f) with hc | hc
    · simp [hc, hj f hc]
    · simp [hc, hb f hc]

/-- 网格图邻接（连通性 binder 的载体） -/
def adj (t : Incid Cell Face) (A B : Cell) : Prop :=
  ∃ f : Face, (t.src f = A ∧ t.tgt f = B) ∨ (t.src f = B ∧ t.tgt f = A)

/-- **ker G_h = 常数**（周期/Neumann：无边界行 + 图连通 ⇒ 跳跃全零 = 场常值；
连通性是拓扑 binder，非常数结论洗白） -/
theorem p2_kerG_const (t : Incid Cell Face) (hnb : ∀ f : Face, t.isB f = false)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (adj t) K L)
    (u : Cell → ℝ) :
    t.dhM *ᵥ u = 0 ↔ ∀ K L : Cell, u K = u L := by
  constructor
  · intro h
    have hchar := (p2_kerG_char t u).mp h
    have step : ∀ {A B : Cell}, adj t A B → u A = u B := by
      rintro A B ⟨f, h | h⟩
      · obtain ⟨hs, ht⟩ := h
        rw [← hs, ← ht]
        exact (hchar.1 f (hnb f)).symm
      · obtain ⟨hs, ht⟩ := h
        rw [← hs, ← ht]
        exact hchar.1 f (hnb f)
    intro K L
    have hgen : ∀ X : Cell, Relation.ReflTransGen (adj t) K X → u K = u X := by
      intro X hx
      induction hx with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (step hbc)
    exact hgen L (hconn K L)
  · intro h
    have hchar : (∀ f : Face, t.isB f = false → u (t.tgt f) = u (t.src f))
        ∧ (∀ f : Face, t.isB f = true → u (t.src f) = 0) := by
      constructor
      · intro f _hf
        exact h (t.tgt f) (t.src f)
      · intro f hf
        simp [hnb f] at hf
    exact (p2_kerG_char t u).mpr hchar

/-- **ker A_h = ker G_h = 常数**（周期/Neumann 口径：PSD + 常数核，不写 SPD） -/
theorem p2_kerA_const (W : Wh Face MIdx)
    (hWpd : ∀ (zf : Face → ℝ) (mm : MIdx → ℝ), qW W zf mm = 0 → zf = 0 ∧ mm = 0)
    (t : Incid Cell Face) (hnb : ∀ f : Face, t.isB f = false)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (adj t) K L)
    (u : Cell → ℝ) (m : MIdx → ℝ) :
    avec t W u m = (0, 0) ↔ (∀ K L : Cell, u K = u L) ∧ m = 0 := by
  rw [p2_kerA_eq_kerG W hWpd t u m]
  constructor
  · rintro ⟨hu, hm⟩
    exact ⟨(p2_kerG_const t hnb hconn u).mp hu, hm⟩
  · rintro ⟨hc, hm⟩
    exact ⟨(p2_kerG_const t hnb hconn u).mpr hc, hm⟩

/-- 常数模 ∈ ker A_h（周期/Neumann 无条件半边） -/
theorem p2_const_in_kerA (W : Wh Face MIdx) (t : Incid Cell Face)
    (hnb : ∀ f : Face, t.isB f = false) (c : ℝ) :
    avec t W (fun _ => c) 0 = (0, 0) := by
  have hker : t.dhM *ᵥ (fun _ : Cell => c) = 0 := by
    apply (p2_kerG_char t (fun _ => c)).mpr
    constructor
    · intro f _hf
      rfl
    · intro f hf
      simp [hnb f] at hf
  simp [avec, hker, Matrix.mulVec_zero]

/-- Dirichlet 覆盖（每胞至少一个边界面入射）⇒ ker G_h = 0 -/
theorem p2_kerG_zero (t : Incid Cell Face)
    (hdircov : ∀ K : Cell, ∃ f : Face, t.isB f = true ∧ t.src f = K)
    (u : Cell → ℝ) : t.dhM *ᵥ u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hchar := (p2_kerG_char t u).mp h
    funext K
    obtain ⟨f, hb, hs⟩ := hdircov K
    rw [← hs]
    exact hchar.2 f hb
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- **Dirichlet：ker A_h = 0**（ĝ=0 齐次口径） -/
theorem p2_kerA_zero_dirichlet (W : Wh Face MIdx)
    (hWpd : ∀ (zf : Face → ℝ) (mm : MIdx → ℝ), qW W zf mm = 0 → zf = 0 ∧ mm = 0)
    (t : Incid Cell Face) (hdircov : ∀ K : Cell, ∃ f : Face, t.isB f = true ∧ t.src f = K)
    (u : Cell → ℝ) (m : MIdx → ℝ) :
    avec t W u m = (0, 0) ↔ u = 0 ∧ m = 0 := by
  rw [p2_kerA_eq_kerG W hWpd t u m]
  constructor
  · rintro ⟨hu, hm⟩
    exact ⟨(p2_kerG_zero t hdircov u).mp hu, hm⟩
  · rintro ⟨hu, hm⟩
    exact ⟨(p2_kerG_zero t hdircov u).mpr hu, hm⟩

/-- **Dirichlet：A_h 严格正定**（SPD 只在 Dirichlet/零均值商空间上谈） -/
theorem p2_spd_dirichlet (W : Wh Face MIdx)
    (hWpsd : ∀ (zf : Face → ℝ) (mm : MIdx → ℝ), 0 ≤ qW W zf mm)
    (hWpd : ∀ (zf : Face → ℝ) (mm : MIdx → ℝ), qW W zf mm = 0 → zf = 0 ∧ mm = 0)
    (t : Incid Cell Face) (hdircov : ∀ K : Cell, ∃ f : Face, t.isB f = true ∧ t.src f = K)
    (u : Cell → ℝ) (m : MIdx → ℝ) :
    0 < qA t W u m ↔ (u ≠ 0 ∨ m ≠ 0) := by
  constructor
  · intro h
    by_cases hu : u = 0
    · by_cases hm : m = 0
      · subst hu
        subst hm
        simp [qA, qW, Matrix.mulVec_zero, dotProduct] at h
      · exact Or.inr hm
    · exact Or.inl hu
  · intro h
    have hle : 0 ≤ qA t W u m := hWpsd _ _
    have hne : qA t W u m ≠ 0 := by
      intro hz
      obtain ⟨hu, hm⟩ := hWpd (t.dhM *ᵥ u) m hz
      have : u = 0 ∧ m = 0 := ⟨(p2_kerG_zero t hdircov u).mp hu, hm⟩
      rcases h with h | h
      · exact h this.1
      · exact h this.2
    exact lt_of_le_of_ne hle hne.symm

/-- **零均值商空间**：周期 + Σū = 0 ⇒ 常数模被杀 ⇒ ker = 0（商空间 SPD 读法） -/
theorem p2_kerA_meanzero_zero [Nonempty Cell] (W : Wh Face MIdx)
    (hWpd : ∀ (zf : Face → ℝ) (mm : MIdx → ℝ), qW W zf mm = 0 → zf = 0 ∧ mm = 0)
    (t : Incid Cell Face) (hnb : ∀ f : Face, t.isB f = false)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (adj t) K L)
    (u : Cell → ℝ) (m : MIdx → ℝ) (husum : ∑ c : Cell, u c = 0) :
    avec t W u m = (0, 0) ↔ u = 0 ∧ m = 0 := by
  constructor
  · intro h
    obtain ⟨hc, hm⟩ := (p2_kerA_const W hWpd t hnb hconn u m).mp h
    have K0 : Cell := Classical.choice inferInstance
    have hK : ∀ K : Cell, u K = u K0 := fun K => hc K K0
    have hcard : (Fintype.card Cell : ℝ) * u K0 = 0 := by
      have hsum : (∑ c : Cell, u c) = ∑ c : Cell, u K0 :=
        Finset.sum_congr rfl (fun c _ => hK c)
      rw [← husum, hsum]
      simp [Finset.sum_const]
    have hcard_ne : (Fintype.card Cell : ℝ) ≠ 0 := by
      have hpos : 0 < Fintype.card Cell := Fintype.card_pos_iff.mpr inferInstance
      exact_mod_cast (ne_of_gt hpos)
    have hK0 : u K0 = 0 := by
      rcases mul_eq_zero.mp hcard with h | h
      · exact absurd h hcard_ne
      · exact h
    have huz : u = 0 := by
      funext K
      simp [hK, hK0]
    exact ⟨huz, hm⟩
  · rintro ⟨hu, hm⟩
    subst hu
    subst hm
    simp [avec, Matrix.mulVec_zero]

/-! ## 5. P3：复现定理（P3b 行精确 ⇒ 复现；binder 显式） -/

/-- z_face 差分线性（ĝ 在差分中抵消） -/
theorem zface_sub (t : Incid Cell Face) (u v : Cell → ℝ) :
    t.zface u - t.zface v = t.dhM *ᵥ (u - v) := by
  rw [t.zface_eq u, t.zface_eq v]
  rw [pi_sub_add_sub (t.dhM *ᵥ u) (t.dhM *ᵥ v) t.gvec t.gvec,
    sub_self, add_zero, Matrix.mulVec_sub t.dhM u v]

/-- r = D_hᵀ F̂ 对 (ū,m) 差分线性：r(ū,m) − r(ū_p,m_p) = (A(ū−ū_p, m−m_p))_ū -/
theorem rDecomp_sub (t : Incid Cell Face) (W : Wh Face MIdx)
    (u u_p : Cell → ℝ) (m m_p : MIdx → ℝ) :
    rDecomp t W u m - rDecomp t W u_p m_p
      = (avec t W (u - u_p) (m - m_p)).1 := by
  have hstep : (W.H *ᵥ t.zface u + W.C *ᵥ m) - (W.H *ᵥ t.zface u_p + W.C *ᵥ m_p)
      = (W.H *ᵥ t.zface u - W.H *ᵥ t.zface u_p) + (W.C *ᵥ m - W.C *ᵥ m_p) :=
    pi_sub_add_sub (W.H *ᵥ t.zface u) (W.H *ᵥ t.zface u_p) (W.C *ᵥ m) (W.C *ᵥ m_p)
  have hinner : (W.H *ᵥ t.zface u + W.C *ᵥ m) - (W.H *ᵥ t.zface u_p + W.C *ᵥ m_p)
      = W.H *ᵥ (t.dhM *ᵥ (u - u_p)) + W.C *ᵥ (m - m_p) := by
    rw [hstep, ← Matrix.mulVec_sub W.H (t.zface u) (t.zface u_p),
      ← Matrix.mulVec_sub W.C m m_p, zface_sub t u u_p]
  have hf : fhat t W u m - fhat t W u_p m_p
      = W.H *ᵥ (t.dhM *ᵥ (u - u_p)) + W.C *ᵥ (m - m_p) := hinner
  simp only [rDecomp]
  rw [← Matrix.mulVec_sub (t.dhM ᵀ) (fhat t W u m) (fhat t W u_p m_p), hf]
  rfl

/-- ψ 对 (ū,m) 差分线性 -/
theorem psi_sub (t : Incid Cell Face) (W : Wh Face MIdx)
    (u u_p : Cell → ℝ) (m m_p : MIdx → ℝ) :
    psi t W u m - psi t W u_p m_p = (avec t W (u - u_p) (m - m_p)).2 := by
  have hstep : (W.Cᵀ *ᵥ t.zface u + W.M *ᵥ m) - (W.Cᵀ *ᵥ t.zface u_p + W.M *ᵥ m_p)
      = (W.Cᵀ *ᵥ t.zface u - W.Cᵀ *ᵥ t.zface u_p) + (W.M *ᵥ m - W.M *ᵥ m_p) :=
    pi_sub_add_sub (W.Cᵀ *ᵥ t.zface u) (W.Cᵀ *ᵥ t.zface u_p) (W.M *ᵥ m) (W.M *ᵥ m_p)
  have h : (W.Cᵀ *ᵥ t.zface u + W.M *ᵥ m) - (W.Cᵀ *ᵥ t.zface u_p + W.M *ᵥ m_p)
      = W.Cᵀ *ᵥ (t.dhM *ᵥ (u - u_p)) + W.M *ᵥ (m - m_p) := by
    rw [hstep, ← Matrix.mulVec_sub W.Cᵀ (t.zface u) (t.zface u_p),
      ← Matrix.mulVec_sub W.M m m_p, zface_sub t u u_p]
  exact h

/-- rvec（中心差分）差分线性（经 P1 恒等式） -/
theorem rvec_sub (W : Wh Face MIdx) (hH : W.H ᵀ = W.H) (t : Incid Cell Face)
    (u u_p : Cell → ℝ) (m m_p : MIdx → ℝ) :
    rvec t W u m - rvec t W u_p m_p = (avec t W (u - u_p) (m - m_p)).1 := by
  rw [p1_r_eq_DhT_fhat W hH t u m, p1_r_eq_DhT_fhat W hH t u_p m_p]
  exact rDecomp_sub t W u u_p m m_p

/-- **P3 复现定理（Dirichlet 唯一复现）**：P3b 行精确（binder hP3b）+ 离散系统解
⇒ (ū,m) = (ū_p,m_p)。复现是 P3b + 核刻画的推论、单列可红 -/
theorem p3_repro_unique_dirichlet (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (hWpd : ∀ (zf : Face → ℝ) (mm : MIdx → ℝ), qW W zf mm = 0 → zf = 0 ∧ mm = 0)
    (t : Incid Cell Face) (hdircov : ∀ K : Cell, ∃ f : Face, t.isB f = true ∧ t.src f = K)
    (u_p : Cell → ℝ) (m_p : MIdx → ℝ) (b : Cell → ℝ) (ell : MIdx → ℝ)
    (hP3b : rvec t W u_p m_p = b ∧ psi t W u_p m_p = ell)
    (u : Cell → ℝ) (m : MIdx → ℝ)
    (hsol : rvec t W u m = b ∧ psi t W u m = ell) :
    u = u_p ∧ m = m_p := by
  have hd0 : rvec t W u m - rvec t W u_p m_p = 0 := by
    rw [hsol.1, hP3b.1, sub_self]
  have hm0 : psi t W u m - psi t W u_p m_p = 0 := by
    rw [hsol.2, hP3b.2, sub_self]
  have h1 : (avec t W (u - u_p) (m - m_p)).1 = 0 :=
    (rvec_sub W hH t u u_p m m_p).symm.trans hd0
  have h2 : (avec t W (u - u_p) (m - m_p)).2 = 0 :=
    (psi_sub t W u u_p m m_p).symm.trans hm0
  have hA : avec t W (u - u_p) (m - m_p) = (0, 0) := Prod.ext h1 h2
  obtain ⟨hDu, hdm⟩ := (p2_kerA_eq_kerG W hWpd t (u - u_p) (m - m_p)).mp hA
  exact ⟨sub_eq_zero.mp ((p2_kerG_zero t hdircov (u - u_p)).mp hDu), sub_eq_zero.mp hdm⟩

/-- **P3 复现定理（周期：复现模常数）**：常数核下解唯一到加性常数 -/
theorem p3_repro_mod_const_periodic [Nonempty Cell] (W : Wh Face MIdx)
    (hH : W.H ᵀ = W.H)
    (hWpd : ∀ (zf : Face → ℝ) (mm : MIdx → ℝ), qW W zf mm = 0 → zf = 0 ∧ mm = 0)
    (t : Incid Cell Face) (hnb : ∀ f : Face, t.isB f = false)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (adj t) K L)
    (u_p : Cell → ℝ) (m_p : MIdx → ℝ) (b : Cell → ℝ) (ell : MIdx → ℝ)
    (hP3b : rvec t W u_p m_p = b ∧ psi t W u_p m_p = ell)
    (u : Cell → ℝ) (m : MIdx → ℝ)
    (hsol : rvec t W u m = b ∧ psi t W u m = ell) :
    (∃ c : ℝ, u = u_p + fun _ => c) ∧ m = m_p := by
  have hd0 : rvec t W u m - rvec t W u_p m_p = 0 := by
    rw [hsol.1, hP3b.1, sub_self]
  have hm0 : psi t W u m - psi t W u_p m_p = 0 := by
    rw [hsol.2, hP3b.2, sub_self]
  have h1 : (avec t W (u - u_p) (m - m_p)).1 = 0 :=
    (rvec_sub W hH t u u_p m m_p).symm.trans hd0
  have h2 : (avec t W (u - u_p) (m - m_p)).2 = 0 :=
    (psi_sub t W u u_p m m_p).symm.trans hm0
  have hA : avec t W (u - u_p) (m - m_p) = (0, 0) := Prod.ext h1 h2
  obtain ⟨hDu, hdm⟩ := (p2_kerA_eq_kerG W hWpd t (u - u_p) (m - m_p)).mp hA
  have hconst : ∀ K L : Cell, (u - u_p) K = (u - u_p) L :=
    (p2_kerG_const t hnb hconn (u - u_p)).mp hDu
  have K0 : Cell := Classical.choice inferInstance
  refine ⟨⟨(u - u_p) K0, ?_⟩, sub_eq_zero.mp hdm⟩
  funext K
  have hK := hconst K K0
  simp only [Pi.sub_apply, Pi.add_apply] at hK ⊢
  linarith

/-! ## 6. P4：P4 = ∅ 的定理化（结构定理无自由倍数） -/

/-- W_h 尺度化下二次型齐次 -/
theorem qW_scale (W : Wh Face MIdx) (lam : ℝ) (zf : Face → ℝ) (mm : MIdx → ℝ) :
    qW (W.scale lam) zf mm = lam * qW W zf mm := by
  simp only [qW, Wh.scale]
  rw [mulVec_smul_left, mulVec_smul_left, mulVec_smul_left, transpose_smul' lam W.C,
    mulVec_smul_left]
  simp only [dotProduct_add_right', dotProduct_smul_right']
  ring

/-- P4：W → λW ⇒ E → λE（无自由倍数） -/
theorem p4_E_scale (t : Incid Cell Face) (W : Wh Face MIdx) (lam : ℝ)
    (u : Cell → ℝ) (m : MIdx → ℝ) :
    E t (W.scale lam) u m = lam * E t W u m := by
  simp only [E, qW_scale]
  ring

/-- P4：W → λW ⇒ F̂ → λF̂ -/
theorem p4_fhat_scale (t : Incid Cell Face) (W : Wh Face MIdx) (lam : ℝ)
    (u : Cell → ℝ) (m : MIdx → ℝ) :
    fhat t (W.scale lam) u m = lam • fhat t W u m := by
  simp only [fhat, Wh.scale, mulVec_smul_left, ← smul_add]

/-- P4：W → λW ⇒ r → λr（P1 分解随之缩放，恒等式形态不变） -/
theorem p4_rDecomp_scale (t : Incid Cell Face) (W : Wh Face MIdx) (lam : ℝ)
    (u : Cell → ℝ) (m : MIdx → ℝ) :
    rDecomp t (W.scale lam) u m = lam • rDecomp t W u m := by
  simp only [rDecomp, p4_fhat_scale t W lam u m, mulVec_smul_right]

/-- P4：W → λW ⇒ 梯度 r → λr -/
theorem p4_rvec_scale (t : Incid Cell Face) (W : Wh Face MIdx) (lam : ℝ)
    (u : Cell → ℝ) (m : MIdx → ℝ) :
    rvec t (W.scale lam) u m = lam • rvec t W u m := by
  funext c
  simp only [rvec, p4_E_scale t W lam (u + evec c) m, p4_E_scale t W lam (u - evec c) m,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- P4：λ ≠ 0 时 ker(λA_h) = ker A_h（核刻画无自由倍数） -/
theorem p4_ker_scale (t : Incid Cell Face) (W : Wh Face MIdx) (lam : ℝ) (hlam : lam ≠ 0)
    (u : Cell → ℝ) (m : MIdx → ℝ) :
    avec t (W.scale lam) u m = (0, 0) ↔ avec t W u m = (0, 0) := by
  have hA : avec t (W.scale lam) u m
      = (lam • (avec t W u m).1, lam • (avec t W u m).2) := by
    simp only [avec, Wh.scale]
    rw [mulVec_smul_left, mulVec_smul_left, mulVec_smul_left, transpose_smul' lam W.C,
      mulVec_smul_left, ← smul_add, ← smul_add, mulVec_smul_right]
  constructor
  · intro h
    rw [hA] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    have g1 : (avec t W u m).1 = 0 := by
      funext K
      have hK := congrFun h1 K
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hK
      rcases mul_eq_zero.mp hK with h | h
      · exact absurd h hlam
      · exact h
    have g2 : (avec t W u m).2 = 0 := by
      funext K
      have hK := congrFun h2 K
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hK
      rcases mul_eq_zero.mp hK with h | h
      · exact absurd h hlam
      · exact h
    exact Prod.ext g1 g2
  · intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    rw [hA]
    simp [h1, h2]

/-- **P4 梯度唯一**：梯度恒等式钉死 r 唯一（无自由倍数——anq-1 factor-2 教训的正面对应） -/
theorem p4_grad_unique (W : Wh Face MIdx) (hH : W.H ᵀ = W.H)
    (t : Incid Cell Face) (u : Cell → ℝ) (m : MIdx → ℝ) (r' : Cell → ℝ)
    (h : ∀ (v : Cell → ℝ) (s : ℝ),
      E t W (u + s • v) m = E t W u m + s * (r' ⬝ᵥ v) + s ^ 2 * qh t W v) :
    r' = rvec t W u m := by
  funext c
  have h1 := h (evec c) 1
  simp only [one_smul, one_mul, one_pow] at h1
  have h2 : E t W (u + evec c) m
      = E t W u m + (rDecomp t W u m ⬝ᵥ evec c) + qh t W (evec c) := by
    have := p1_grad_polar W hH t u (evec c) m 1
    simp only [one_smul, one_mul, one_pow] at this
    exact this
  have heq : r' ⬝ᵥ evec c = rDecomp t W u m ⬝ᵥ evec c := by
    have h3 := h1.symm.trans h2
    linarith
  rw [dotProduct_evec, dotProduct_evec] at heq
  rw [p1_r_eq_DhT_fhat W hH t u m]
  exact heq

/-! ## 7. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeR3g1.eq_false_or_eq_true'
#print axioms ProbeR3g1.vec_row_apply
#print axioms ProbeR3g1.transpose_mulVec_apply'
#print axioms ProbeR3g1.sum_ite_single
#print axioms ProbeR3g1.sum_ite_single'
#print axioms ProbeR3g1.dotProduct_evec
#print axioms ProbeR3g1.dotProduct_mulVec_transpose
#print axioms ProbeR3g1.mulVec_smul_right
#print axioms ProbeR3g1.mulVec_smul_left
#print axioms ProbeR3g1.pi_sub_add_sub
#print axioms ProbeR3g1.Incid.dhM_mulVec_apply
#print axioms ProbeR3g1.Incid.zface_eq
#print axioms ProbeR3g1.Incid.dhM_interior_src
#print axioms ProbeR3g1.Incid.dhM_interior_tgt
#print axioms ProbeR3g1.Incid.dhM_interior_other
#print axioms ProbeR3g1.Incid.dhM_bdry_src
#print axioms ProbeR3g1.Incid.dhM_bdry_other
#print axioms ProbeR3g1.Incid.dhM_row_sum
#print axioms ProbeR3g1.p1_z_eq_Gh_mulVec
#print axioms ProbeR3g1.p1_Gh_eq_Dh
#print axioms ProbeR3g1.p1_fhat_explicit
#print axioms ProbeR3g1.p1_phi_face
#print axioms ProbeR3g1.p1_phi_moment
#print axioms ProbeR3g1.zface_smul_add
#print axioms ProbeR3g1.qW_cross
#print axioms ProbeR3g1.qW_expand
#print axioms ProbeR3g1.p1_grad_polar
#print axioms ProbeR3g1.p1_r_eq_DhT_fhat
#print axioms ProbeR3g1.p1_r_eq_GhT_phi
#print axioms ProbeR3g1.p1_r_decomp
#print axioms ProbeR3g1.p1_cell_balance
#print axioms ProbeR3g1.p1_two_end_antisym
#print axioms ProbeR3g1.p1_boundary_one_sided
#print axioms ProbeR3g1.p1b_boundary_single_face_cell
#print axioms ProbeR3g1.p1_global_balance
#print axioms ProbeR3g1.p2_qA_eq_xAx
#print axioms ProbeR3g1.p2_psd
#print axioms ProbeR3g1.p2_kerA_eq_kerG
#print axioms ProbeR3g1.p2_kerG_char
#print axioms ProbeR3g1.p2_kerG_const
#print axioms ProbeR3g1.p2_kerA_const
#print axioms ProbeR3g1.p2_const_in_kerA
#print axioms ProbeR3g1.p2_kerG_zero
#print axioms ProbeR3g1.p2_kerA_zero_dirichlet
#print axioms ProbeR3g1.p2_spd_dirichlet
#print axioms ProbeR3g1.p2_kerA_meanzero_zero
#print axioms ProbeR3g1.zface_sub
#print axioms ProbeR3g1.rDecomp_sub
#print axioms ProbeR3g1.psi_sub
#print axioms ProbeR3g1.rvec_sub
#print axioms ProbeR3g1.p3_repro_unique_dirichlet
#print axioms ProbeR3g1.p3_repro_mod_const_periodic
#print axioms ProbeR3g1.qW_scale
#print axioms ProbeR3g1.p4_E_scale
#print axioms ProbeR3g1.p4_fhat_scale
#print axioms ProbeR3g1.p4_rDecomp_scale
#print axioms ProbeR3g1.p4_rvec_scale
#print axioms ProbeR3g1.p4_ker_scale
#print axioms ProbeR3g1.p4_grad_unique

end ProbeR3g1
