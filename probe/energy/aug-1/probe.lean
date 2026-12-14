import Mathlib
open scoped Matrix
noncomputable section

/-!
# probe/energy/aug-1/probe.lean —— aug-1：SIPG 破碎空间增广能量 + 静态凝聚（P1–P4 形式化）

候选规格 `probe/energy/aug-1/spec.md`。本文件形式化**候选实际方程**（直边面上精确面积分的
显式二次型），不用简化替身。P1–P4 全部为显式 binder 假设下的条件定理。

## 数学论证（规则 1：mathSketch，先脱离 Lean 补全）

**口径精化（对 spec 的一处修正，非简化）**：spec §energy 称"直边面上 `∫_σ[v]ds=|σ|[ū]_σ`"。
对 `v|_K=ū_K+g_K·(x−x_K)` 的真迹跳 `[v](x)=v_K(x)−v_{K'}(x)`，其实
`∫_σ[v]ds=|σ|[v](x̄_σ)`（中点值），`∫_σ[v]²ds=|σ|[v](x̄_σ)²+|σ|³(∂_t[v])²/12`——
`g_K·(x̄_σ−x_K)` 项一般不抵消。spec 自身的 P3（仿射 v=u ⇒ [v]=0）与 falsifiable #2
只有在 `[v]`=迹跳时成立（均值跳 `ū_K−ū_K'` 对仿射场非零），故本探针取**迹跳 + 精确面积分**口径：
单值面通量中 `(ū_K−ū_K')` 读作 `[v]_σ`（中点迹跳）。F̂_σ=(η_σ|σ|/h_σ)[v]_σ−|σ|{Λ∇v·n}_σ
与 spec fluxRule 形状一致（含 ½n̂·Λ(g_K+g_K')）。二阶矩项 (η/h)(|σ|³/12)(∂_t[v])² 只进 A_gg，
不进 F̂（∂/∂ū_K 只经 [v] 中点值）。

**§1 增广能量（显式二次型）。** 变量 (ū,g)；面量（直边精确）
`j_σ=[v](x̄_σ)=G_hū|_σ+gshift_σ(g)−bd_σ`，`s_σ=∂_t[v]=⟨g_L−g_R,t̂⟩−bds_σ`，
`m_σ={Λ∇v·n}=½n̂·(Λ_Lg_L+Λ_Rg_R)`（边界面单侧 `m=n̂·Λ_Lg_L`，镜像约定）。
`Ê(ū,g)=Σ_K ½|K|⟨g_K,Λ_Kg_K⟩+Σ_σ[(η_σ/h_σ)(½|σ|j²+|σ|³s²/24)−|σ|m j]`。

**§2 P1（r=D_h^T F̂，面局部单值、两端反号、边界面单侧）。** Ê 对 ū 的依赖只经
z=G_h ū（线性面跳）+ 常数边值：一阶变分 `dform((ū,g),(ū',0))=Σ_σ F̂_σ·(G_hū')_σ`，
`F̂_σ=(η_σ|σ|/h_σ)j_σ−|σ|m_σ=∂e_σ/∂z_σ=φ_σ`（面共轭）。取 ū'=e_K 得
`r_K=Σ_σ ε_{K,σ}F̂_σ=(D_h^T F̂)_K`，ε 由 `G_h e_K=ε` 给出：左端 +F̂、右端 −F̂（**恒等层**两胞反号，
非解上——对比 wg-stab 的 F̂_{K,σ} 胞依赖、恒等层反号被证否）、边界面仅 +F̂ 单侧项。
望远镜守恒 `Σ_K r_K=Σ_{∂面}F̂`。凝聚包络：g* 驻值 ⇒ Ê(ū+δ,g*(ū+δ)) 的一阶项恰 `Σ_K δ_K r_K`
（二次型精确包络展开）。

**§3 P2（ker A_h = ker G_h = 常数）。** A_h=Hessian（radical 口径，对称 ⇒ 算子核=型核）。
平方配方：`2Ê=X+J+S₂−2T`，X=Σ|K|⟨g,Λg⟩，J=Σ(η|σ|/h)j²，S₂=Σ(η/h)(|σ|³/12)s²，T=Σ|σ|mj。
Young（a=(η/h)|σ|, b=(h/η)|σ|, ab=|σ|²=c²）：`2|σ||m||j|≤(η|σ|/h)j²+(h|σ|/η)m²`
⇒ `2T≤J+M`，M=Σ(h/η)|σ|m²。离散迹不等式（binder htrace = η_σ≥η̂·C_inv 的实现）
`M≤μX, μ<1` ⇒ `2Ê≥X+S₂−M≥(1−μ)X≥0`（W_h 半正定）；Ê=0 ⇒ X=S₂=0 ⇒ g=0（Λ≻0）
⇒ m=0 ⇒ T=0 ⇒ J=0 ⇒ j=0 每面。连通（hjump_rigid）⇒ ū=常数。radical=span{(1,0)}=ker G_h。
**核维数恰 1** 由 radical ⇔ {常数} 给出（非仅 B1=0）。Dirichlet（有边界面）⇒ 常数模被边界罚杀
⇒ radical=0 ⇒ 严格正定（零均值商空间版同理）。

**§4 P3（仿射复现）。** u 仿射、Λ 常数：`ū_K=u₀+g₀·x_K, g_K=g₀` ⇒ j=s=0（内面迹跳≡0；
边界面取 bd=仿射迹）、`F̂_σ=−|σ|n̂·Λ₀g₀`=精确面通量（falsifiable #2 口径）。
g-驻值需多边形矩恒等式（binder hmoment）`Σ_σ ε|σ|(n̂·q)(x̄_σ−x_K)=|K|q` ⇒ ∂_gÊ=0 ⇒ g*=g₀
（A_gg≻0 唯一，p3_gstar_unique）。残差 `r_K=Σ_σ εF̂=−q·Σ_σ ε|σ|n̂=0`（binder hclosed）——
仿射场零源残差恰 0，静态凝聚不破坏复现。

**§5 P4（参数）。** P1/P3 为恒等式，对任意 η_σ>0 成立（无阈值，p4_p1_p3_no_threshold）；
P2 需阈值 η_σ≥η̂·C_inv（以 htrace+μ<1 承载，p4_p2_threshold）。η̂≥1 是真实自由参数
（spec 已诚实标注 P4 非空）；阈值随网格漂移（F-B）不在探针内。

## binder 账本（规则 5：逐条严格弱于结论）
hLam_sym / hLam_pd（Λ 对称正定）· hvol_pos / hlen_pos / heta_pos / hh_pos（几何正性）·
htrace + hmu（离散迹不等式 = η≥η̂C_inv 的实现；只管面平均通量 vs 破碎梯度能，不含核结论）·
hjump_rigid（网格连通：G_h 之核=常数，拓扑性质）· hmoment / hclosed（闭直边胞的矩/散度恒等式，
纯多边形几何）· hLam_const + hbd_affine（P3 仿射数据）· hWF（面非自环）。
`#print axioms` 末尾统一核验；0 sorry/admit/自定义 axiom。
-/

/-! ## 0. 向量点积（自持，避开 Matrix 记号作用域坑） -/

/-- ℝ^d 点积。 -/
def dot {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ i, a i * b i

theorem dot_add_left {d : ℕ} (a b c : Fin d → ℝ) : dot (a + b) c = dot a c + dot b c := by
  simp only [dot, Pi.add_apply, add_mul]
  exact Finset.sum_add_distrib

theorem dot_add_right {d : ℕ} (a b c : Fin d → ℝ) : dot a (b + c) = dot a b + dot a c := by
  simp only [dot, Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

theorem dot_sub_left {d : ℕ} (a b c : Fin d → ℝ) : dot (a - b) c = dot a c - dot b c := by
  simp only [dot, Pi.sub_apply, sub_mul]
  rw [Finset.sum_sub_distrib]

theorem dot_comm {d : ℕ} (a b : Fin d → ℝ) : dot a b = dot b a :=
  Finset.sum_congr rfl fun i _ => by ring

theorem dot_sub_right {d : ℕ} (a b c : Fin d → ℝ) : dot a (b - c) = dot a b - dot a c := by
  rw [dot_comm, dot_sub_left, dot_comm b a, dot_comm c a]

theorem dot_smul_left {d : ℕ} (r : ℝ) (a b : Fin d → ℝ) : dot (r • a) b = r * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem dot_smul_right {d : ℕ} (r : ℝ) (a b : Fin d → ℝ) : dot a (r • b) = r * dot a b := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_neg_left {d : ℕ} (a b : Fin d → ℝ) : dot (-a) b = - dot a b := by
  simp only [dot, Pi.neg_apply, neg_mul]
  rw [Finset.sum_neg_distrib]

theorem dot_neg_right {d : ℕ} (a b : Fin d → ℝ) : dot a (-b) = - dot a b := by
  rw [dot_comm, dot_neg_left, dot_comm]

theorem dot_comm_old_removed {d : ℕ} (a b : Fin d → ℝ) : dot a b = dot b a :=
  Finset.sum_congr rfl fun i _ => by ring

theorem dot_zero_left {d : ℕ} (b : Fin d → ℝ) : dot 0 b = 0 := by
  simp [dot]

theorem dot_zero_right {d : ℕ} (a : Fin d → ℝ) : dot a 0 = 0 := by
  simp [dot]

theorem dot_self_nonneg {d : ℕ} (a : Fin d → ℝ) : 0 ≤ dot a a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem dot_sum_left {d : ℕ} {ι : Type*} [Fintype ι] (w : ι → Fin d → ℝ) (b : Fin d → ℝ) :
    dot (∑ i, w i) b = ∑ i, dot (w i) b := by
  simp only [dot, Finset.sum_apply]
  have h : ∀ j : Fin d, (∑ i, w i j) * b j = ∑ i, w i j * b j := fun j => by rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]

theorem dot_sum_smul_right {d : ℕ} {ι : Type*} [Fintype ι] (a : Fin d → ℝ) (c : ι → ℝ)
    (v : ι → Fin d → ℝ) : dot a (∑ i, (c i) • v i) = ∑ i, c i * dot a (v i) := by
  rw [dot_comm, dot_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_smul_left, dot_comm]

/-- Young 不等式（无平方根形）：`a*b=c^2, 0<a ⇒ 2cxy ≤ a x² + b y²`。 -/
theorem young2 {a b c : ℝ} (x y : ℝ) (ha : 0 < a) (hab : a * b = c ^ 2) :
    2 * c * x * y ≤ a * x ^ 2 + b * y ^ 2 := by
  have key : (a * x - c * y) ^ 2 + (a * b - c ^ 2) * y ^ 2
      = a * (a * x ^ 2 + b * y ^ 2 - 2 * c * x * y) := by ring
  have hsq : 0 ≤ (a * x - c * y) ^ 2 + (a * b - c ^ 2) * y ^ 2 := by
    rw [hab, sub_self, zero_mul, add_zero]
    exact sq_nonneg _
  have h2 : 0 ≤ a * (a * x ^ 2 + b * y ^ 2 - 2 * c * x * y) := by linarith [key, hsq]
  have h3 : 0 ≤ a * x ^ 2 + b * y ^ 2 - 2 * c * x * y := by nlinarith [h2, ha]
  linarith

/-- Option 侧值（默认 0）。 -/
def oppVal {Cell : Type*} (r : Option Cell) (f : Cell → ℝ) : ℝ := r.elim 0 f

theorem oppVal_add {Cell : Type*} (r : Option Cell) (f g : Cell → ℝ) :
    oppVal r (fun K => f K + g K) = oppVal r f + oppVal r g := by
  cases r with
  | none => simp [oppVal]
  | some K => simp [oppVal, Pi.add_apply]

theorem oppVal_add_fun {Cell : Type*} (r : Option Cell) (f g : Cell → ℝ) :
    oppVal r (f + g) = oppVal r f + oppVal r g := by
  cases r with
  | none => simp [oppVal]
  | some K => simp [oppVal, Pi.add_apply]

theorem oppVal_zero {Cell : Type*} (r : Option Cell) : oppVal r (0 : Cell → ℝ) = 0 := by
  cases r <;> simp [oppVal]

theorem oppVal_zero_fn {Cell : Type*} (r : Option Cell) :
    oppVal r (fun _ => (0 : ℝ)) = 0 := by
  cases r <;> simp [oppVal]

theorem oppVal_neg {Cell : Type*} (r : Option Cell) (f : Cell → ℝ) :
    oppVal r (fun K => - f K) = - oppVal r f := by
  cases r <;> simp [oppVal]

/-- 单点基 `single K`（Dirac）。 -/
def single {Cell : Type*} [DecidableEq Cell] (K : Cell) : Cell → ℝ :=
  fun K' => if K' = K then (1:ℝ) else 0

theorem oppVal_single {Cell : Type*} [DecidableEq Cell] (r : Option Cell) (K : Cell) :
    oppVal r (single K) = if r = some K then (1:ℝ) else 0 := by
  rcases h : r with - | R
  · simp [oppVal, h]
  · have h1 : oppVal (some R) (single K) = single K R := rfl
    have h2 : single K R = (if R = K then (1:ℝ) else 0) := rfl
    rw [h1, h2]
    by_cases hk : R = K <;> simp [hk]

/-- Option 侧向量值（默认 0）。 -/
def oppVec {Cell : Type*} {d : ℕ} (r : Option Cell) (f : Cell → Fin d → ℝ) : Fin d → ℝ :=
  r.elim 0 f

theorem oppVec_zero {Cell : Type*} {d : ℕ} (r : Option Cell) :
    oppVec r (0 : Cell → Fin d → ℝ) = 0 := by
  cases r <;> simp [oppVec]

theorem oppVec_zero_fn {Cell : Type*} {d : ℕ} (r : Option Cell) :
    oppVec r (fun _ => (0 : Fin d → ℝ)) = 0 := by
  cases r <;> simp [oppVec]

theorem oppVec_neg {Cell : Type*} {d : ℕ} (r : Option Cell) (f : Cell → Fin d → ℝ) :
    oppVec r (-f) = - oppVec r f := by
  cases r with
  | none => simp [oppVec]
  | some K => simp [oppVec, Pi.neg_apply]

/-- Option 侧向量值（默认任意 `deflt`）。 -/
def oppVecD {Cell : Type*} {d : ℕ} (r : Option Cell) (deflt : Fin d → ℝ)
    (f : Cell → Fin d → ℝ) : Fin d → ℝ := r.elim deflt f

theorem oppVecD_add {Cell : Type*} {d : ℕ} (r : Option Cell) (a b : Fin d → ℝ)
    (f g : Cell → Fin d → ℝ) :
    oppVecD r (a + b) (f + g) = oppVecD r a f + oppVecD r b g := by
  cases r with
  | none => simp [oppVecD]
  | some K => simp [oppVecD, Pi.add_apply]

theorem oppVecD_same {Cell : Type*} {d : ℕ} (r : Option Cell) (a : Fin d → ℝ) :
    oppVecD r a (fun _ => a) = a := by
  cases r <;> simp [oppVecD]

theorem oppVecD_neg {Cell : Type*} {d : ℕ} (r : Option Cell) (a : Fin d → ℝ)
    (f : Cell → Fin d → ℝ) :
    oppVecD r (-a) (fun K => - f K) = - oppVecD r a f := by
  cases r <;> simp [oppVecD]

theorem sum_ite_left {Cell : Type*} [Fintype Cell] [DecidableEq Cell] (l : Cell)
    (f : Cell → ℝ) : ∑ K : Cell, (if l = K then f K else 0) = f l := by
  rw [Finset.sum_ite_eq]
  simp

theorem sum_ite_some {Cell : Type*} [Fintype Cell] [DecidableEq Cell] (r : Option Cell)
    (f : Cell → ℝ) : ∑ K : Cell, (if r = some K then f K else 0) = oppVal r f := by
  cases r with
  | none => simp [oppVal]
  | some R =>
    simp only [oppVal]
    rw [show (∑ K : Cell, (if some R = some K then f K else 0))
        = ∑ K : Cell, (if R = K then f K else 0) from
        Finset.sum_congr rfl (fun K _ => by simp)]
    exact sum_ite_left R f

/-! ## 2. aug-1 离散数据与面量 -/

/-- aug-1 网格 + 材料 + 罚参数数据。面有向：左胞 `left σ` → 右胞 `right σ`；
`right σ = none` 为边界面（Dirichlet 迹 = 仿射面元 `bdc σ + bds σ·t̂·(x−x̄_σ)`）。 -/
structure AugSys (Cell : Type*) (Face : Type*) (d : ℕ) where
  /-- 面左胞 -/
  left : Face → Cell
  /-- 面右胞；`none` = 边界面 -/
  right : Face → Option Cell
  /-- 胞重心 x_K -/
  ctr : Cell → Fin d → ℝ
  /-- 面中点 x̄_σ -/
  mid : Face → Fin d → ℝ
  /-- 单位法向 n̂_σ（左→右） -/
  nrm : Face → Fin d → ℝ
  /-- 单位切向 t̂_σ -/
  tan : Face → Fin d → ℝ
  /-- 面长 |σ| -/
  len : Face → ℝ
  /-- 胞间距 h_σ -/
  hdist : Face → ℝ
  /-- 胞体积 |K| -/
  vol : Cell → ℝ
  /-- 罚参数 η_σ -/
  eta : Face → ℝ
  /-- 边界迹常数值（边界面） -/
  bdc : Face → ℝ
  /-- 边界迹切向斜率（边界面） -/
  bds : Face → ℝ
  /-- 电导 Λ_K -/
  Lam : Cell → Matrix (Fin d) (Fin d) ℝ

namespace AugSys

variable {Cell : Type*} {Face : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Face] {d : ℕ}

/-- Λ_K 作用。 -/
def lamv (S : AugSys Cell Face d) (K : Cell) (v : Fin d → ℝ) : Fin d → ℝ := S.Lam K *ᵥ v

theorem lamv_add (S : AugSys Cell Face d) (K : Cell) (a b : Fin d → ℝ) :
    S.lamv K (a + b) = S.lamv K a + S.lamv K b := by
  simp [lamv, Matrix.mulVec_add]

theorem lamv_zero (S : AugSys Cell Face d) (K : Cell) : S.lamv K 0 = 0 := by
  simp [lamv]

theorem lamv_neg (S : AugSys Cell Face d) (K : Cell) (v : Fin d → ℝ) :
    S.lamv K (-v) = - S.lamv K v := by
  simp [lamv, Matrix.mulVec_neg]

/-- Λ 正定 ⇒ `⟨v,Λv⟩ ≥ 0`。 -/
theorem dot_lamv_nonneg (S : AugSys Cell Face d)
    (hpd : ∀ K : Cell, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dot v (S.lamv K v))
    (K : Cell) (v : Fin d → ℝ) : 0 ≤ dot v (S.lamv K v) := by
  by_cases hv : v = 0
  · subst hv
    simp [lamv_zero, dot_zero_left]
  · exact le_of_lt (hpd K v hv)

/-- 有向面变量 `z = G_h u` 的面跳算子（线性）：`(G_h u)_σ = u_{left σ} − u_{right σ}`，
边界面单侧 `u_{left σ}`。 -/
def Gh (S : AugSys Cell Face d) (u : Cell → ℝ) : Face → ℝ :=
  fun σ => u (S.left σ) - oppVal (S.right σ) u

theorem gh_add (S : AugSys Cell Face d) (u v : Cell → ℝ) :
    S.Gh (u + v) = S.Gh u + S.Gh v := by
  funext σ
  simp only [Gh, Pi.add_apply]
  rw [oppVal_add_fun]
  ring

theorem gh_zero (S : AugSys Cell Face d) : S.Gh 0 = 0 := by
  funext σ
  simp [Gh, oppVal_zero]

/-- 面跳的 g 部分：`⟨g_L, x̄_σ−x_L⟩ − ⟨g_R, x̄_σ−x_R⟩`（边界面无右项）。 -/
def gshift (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) : ℝ :=
  dot (g (S.left σ)) (S.mid σ - S.ctr (S.left σ))
    - oppVal (S.right σ) (fun K => dot (g K) (S.mid σ - S.ctr K))

theorem gshift_add (S : AugSys Cell Face d) (σ : Face) (g g' : Cell → Fin d → ℝ) :
    S.gshift σ (g + g') = S.gshift σ g + S.gshift σ g' := by
  simp only [gshift, Pi.add_apply, dot_add_left]
  rw [oppVal_add]
  ring

theorem gshift_zero (S : AugSys Cell Face d) (σ : Face) : S.gshift σ 0 = 0 := by
  simp [gshift, Pi.zero_apply, dot_zero_left, oppVal_zero_fn]

theorem gshift_neg (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) :
    S.gshift σ (-g) = - S.gshift σ g := by
  simp only [gshift, Pi.neg_apply, dot_neg_left]
  rw [oppVal_neg]
  ring

/-- 零均值迹跳的切向导数分子：`g_L − g_R`（边界面 `g_L`）。 -/
def gradJump (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) : Fin d → ℝ :=
  g (S.left σ) - oppVec (S.right σ) g

theorem gradJump_zero (S : AugSys Cell Face d) (σ : Face) : S.gradJump σ 0 = 0 := by
  simp [gradJump, oppVec_zero]

theorem gradJump_neg (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) :
    S.gradJump σ (-g) = - S.gradJump σ g := by
  simp only [gradJump, Pi.neg_apply]
  rw [oppVec_neg]
  ring

theorem gradJump_add (S : AugSys Cell Face d) (σ : Face) (g g' : Cell → Fin d → ℝ) :
    S.gradJump σ (g + g') = S.gradJump σ g + S.gradJump σ g' := by
  simp only [gradJump, Pi.add_apply]
  rcases h : S.right σ with - | R
  · simp [oppVec, h]
  · simp [oppVec, h]
    abel

/-- 跳的切向斜率（齐次部分）。 -/
def slope0 (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) : ℝ :=
  dot (S.gradJump σ g) (S.tan σ)

theorem slope0_add (S : AugSys Cell Face d) (σ : Face) (g g' : Cell → Fin d → ℝ) :
    S.slope0 σ (g + g') = S.slope0 σ g + S.slope0 σ g' := by
  simp only [slope0, gradJump_add, dot_add_left]

theorem slope0_zero (S : AugSys Cell Face d) (σ : Face) : S.slope0 σ 0 = 0 := by
  simp [slope0, gradJump_zero, dot_zero_left]

theorem slope0_neg (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) :
    S.slope0 σ (-g) = - S.slope0 σ g := by
  simp only [slope0, gradJump_neg, dot_neg_left]

/-- 面平均通量 `m_σ={Λ∇v·n}_σ=½n̂·(Λ_L g_L+Λ_R g_R)`（边界面单侧 `n̂·Λ_L g_L`，镜像约定）。 -/
def mirror (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) : Fin d → ℝ :=
  oppVecD (S.right σ) (S.lamv (S.left σ) (g (S.left σ)))
    (fun K => S.lamv K (g K))

theorem mirror_add (S : AugSys Cell Face d) (σ : Face) (g g' : Cell → Fin d → ℝ) :
    S.mirror σ (g + g') = S.mirror σ g + S.mirror σ g' := by
  simp only [mirror, Pi.add_apply, lamv_add]
  rcases h : S.right σ with - | R
  · simp [oppVecD, h, lamv_add]
  · simp [oppVecD, h, lamv_add]

theorem mirror_zero (S : AugSys Cell Face d) (σ : Face) : S.mirror σ 0 = 0 := by
  simp only [mirror]
  rcases S.right σ with - | R
  · simp [oppVecD, lamv_zero, Pi.zero_apply]
  · simp [oppVecD, lamv_zero, Pi.zero_apply]

theorem mirror_neg (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) :
    S.mirror σ (-g) = - S.mirror σ g := by
  simp only [mirror, Pi.neg_apply, lamv_neg]
  rw [oppVecD_neg]

def avgFlux (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) : ℝ :=
  (2:ℝ)⁻¹ * dot (S.nrm σ) (S.lamv (S.left σ) (g (S.left σ)) + S.mirror σ g)

theorem avgFlux_add (S : AugSys Cell Face d) (σ : Face) (g g' : Cell → Fin d → ℝ) :
    S.avgFlux σ (g + g') = S.avgFlux σ g + S.avgFlux σ g' := by
  simp only [avgFlux, Pi.add_apply, lamv_add, mirror_add, dot_add_left, dot_add_right]
  ring

theorem avgFlux_zero (S : AugSys Cell Face d) (σ : Face) : S.avgFlux σ 0 = 0 := by
  simp [avgFlux, lamv_zero, mirror_zero, dot_zero_right, Pi.zero_apply]

theorem avgFlux_neg (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) :
    S.avgFlux σ (-g) = - S.avgFlux σ g := by
  simp only [avgFlux, Pi.neg_apply, lamv_neg, mirror_neg]
  rw [show -S.lamv (S.left σ) (g (S.left σ)) + -S.mirror σ g
      = - (S.lamv (S.left σ) (g (S.left σ)) + S.mirror σ g) by ring]
  rw [dot_neg_right]
  ring

/-- 边界迹常数项（内面 0；边界面取 Dirichlet 数据）。 -/
def bdTerm (S : AugSys Cell Face d) (σ : Face) : ℝ :=
  (S.right σ).elim (S.bdc σ) (fun _ => (0:ℝ))

/-- 边界迹切向斜率（内面 0）。 -/
def bdSlope (S : AugSys Cell Face d) (σ : Face) : ℝ :=
  (S.right σ).elim (S.bds σ) (fun _ => (0:ℝ))

/-- 齐次面跳（z 部分 + g 部分）：`j⁰_σ = (G_h u)_σ + gshift_σ(g)`。 -/
def jump0 (S : AugSys Cell Face d) (σ : Face) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : ℝ :=
  S.Gh u σ + S.gshift σ g

theorem jump0_add (S : AugSys Cell Face d) (σ : Face) (u v : Cell → ℝ)
    (g g' : Cell → Fin d → ℝ) :
    S.jump0 σ (u + v) (g + g') = S.jump0 σ u g + S.jump0 σ v g' := by
  simp only [jump0, gh_add, Pi.add_apply, gshift_add]
  ring

theorem jump0_zero (S : AugSys Cell Face d) (σ : Face) :
    S.jump0 σ 0 0 = 0 := by
  simp [jump0, gshift_zero, gh_zero]

/-- 全面跳（含 Dirichlet 迹）：`j_σ = j⁰_σ − bd_σ`。 -/
def jump (S : AugSys Cell Face d) (σ : Face) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : ℝ :=
  S.jump0 σ u g - S.bdTerm σ

theorem jump_shift (S : AugSys Cell Face d) (σ : Face) (u v : Cell → ℝ)
    (g g' : Cell → Fin d → ℝ) :
    S.jump σ (u + v) (g + g') = S.jump σ u g + S.jump0 σ v g' := by
  simp only [jump, jump0_add]
  ring

/-- 全跳切向斜率（含边界迹斜率）。 -/
def slope (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) : ℝ :=
  S.slope0 σ g - S.bdSlope σ

theorem slope_shift (S : AugSys Cell Face d) (σ : Face) (g g' : Cell → Fin d → ℝ) :
    S.slope σ (g + g') = S.slope σ g + S.slope0 σ g' := by
  simp only [slope, slope0_add]
  ring

/-! ## 3. 能量：面元精确二次型与一阶变分骨架 -/

/-- 面元二次型 `q_σ(j,s,m) = (η/h)(½|σ|j² + |σ|³s²/24) − |σ|m j`
（= `∫_σ (η/h)½[v]² − ∫_σ {Λ∇v·n}[v]` 在直边仿射迹上的精确积分）。 -/
def faceQ (S : AugSys Cell Face d) (σ : Face) (j s m : ℝ) : ℝ :=
  (S.eta σ / S.hdist σ) * ((2:ℝ)⁻¹ * S.len σ * j ^ 2 + (24:ℝ)⁻¹ * S.len σ ^ 3 * s ^ 2)
    - S.len σ * m * j

/-- 面元一阶变分（配对）核 `dq = 2·(η/h)(½|σ|j j' + |σ|³s s'/24) − |σ|(m j' + m' j)`。 -/
noncomputable def dfaceQ (S : AugSys Cell Face d) (σ : Face) (j s m j' s' m' : ℝ) : ℝ :=
  (S.eta σ / S.hdist σ) * S.len σ * j * j'
    + (S.eta σ / S.hdist σ) * (2 * (24:ℝ)⁻¹) * S.len σ ^ 3 * s * s'
    - S.len σ * (m * j' + m' * j)

theorem faceQ_shift (S : AugSys Cell Face d) (σ : Face) (j s m j' s' m' : ℝ) :
    S.faceQ σ (j + j') (s + s') (m + m')
      = S.faceQ σ j s m + S.dfaceQ σ j s m j' s' m' + S.faceQ σ j' s' m' := by
  simp only [faceQ, dfaceQ]
  ring

theorem faceQ_neg (S : AugSys Cell Face d) (σ : Face) (j s m : ℝ) :
    S.faceQ σ (-j) (-s) (-m) = S.faceQ σ j s m := by
  simp only [faceQ]
  ring

/-- 胞元二次型。 -/
def cellE (S : AugSys Cell Face d) (K : Cell) (g : Cell → Fin d → ℝ) : ℝ :=
  (2:ℝ)⁻¹ * S.vol K * dot (g K) (S.lamv K (g K))

/-- 胞元一阶变分核。 -/
def dCell (S : AugSys Cell Face d) (K : Cell) (g g' : Cell → Fin d → ℝ) : ℝ :=
  (2:ℝ)⁻¹ * S.vol K * (dot (g K) (S.lamv K (g' K)) + dot (g' K) (S.lamv K (g K)))

theorem cellE_shift (S : AugSys Cell Face d) (K : Cell) (g g' : Cell → Fin d → ℝ) :
    S.cellE K (g + g') = S.cellE K g + S.dCell K g g' + S.cellE K g' := by
  simp only [cellE, dCell, Pi.add_apply, lamv_add, dot_add_left, dot_add_right]
  ring

/-- 全面能量（含 Dirichlet 迹）`Ê(ū,g)`。 -/
def faceE (S : AugSys Cell Face d) (σ : Face) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : ℝ :=
  S.faceQ σ (S.jump σ u g) (S.slope σ g) (S.avgFlux σ g)

/-- 齐次面能量（边界数据置 0，二次型本体）。 -/
def faceE0 (S : AugSys Cell Face d) (σ : Face) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : ℝ :=
  S.faceQ σ (S.jump0 σ u g) (S.slope0 σ g) (S.avgFlux σ g)

def Ehat (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : ℝ :=
  ∑ K : Cell, S.cellE K g + ∑ σ : Face, S.faceE σ u g

def Ehat0 (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : ℝ :=
  ∑ K : Cell, S.cellE K g + ∑ σ : Face, S.faceE0 σ u g

/-- 一阶变分配对核 `dform((u,g),(u',g'))`（对第二槽线性）。 -/
def dface (S : AugSys Cell Face d) (σ : Face)
    (u : Cell → ℝ) (g : Cell → Fin d → ℝ) (u' : Cell → ℝ) (g' : Cell → Fin d → ℝ) : ℝ :=
  S.dfaceQ σ (S.jump σ u g) (S.slope σ g) (S.avgFlux σ g)
    (S.jump0 σ u' g') (S.slope0 σ g') (S.avgFlux σ g')

def dform (S : AugSys Cell Face d)
    (u : Cell → ℝ) (g : Cell → Fin d → ℝ) (u' : Cell → ℝ) (g' : Cell → Fin d → ℝ) : ℝ :=
  ∑ K : Cell, S.dCell K g g' + ∑ σ : Face, S.dface σ u g u' g'

/-- **能量平移展开**（一阶变分 + 齐次二次余项）：
`Ê(u+u', g+g') = Ê(u,g) + dform((u,g),(u',g')) + Ê₀(u',g')`。 -/
theorem ehat_shift (S : AugSys Cell Face d) (u v : Cell → ℝ) (g g' : Cell → Fin d → ℝ) :
    S.Ehat (u + v) (g + g') = S.Ehat u g + S.dform u g v g' + S.Ehat0 v g' := by
  simp only [Ehat, Ehat0, dform]
  have hcell : ∀ K : Cell, S.cellE K (g + g') = S.cellE K g + S.dCell K g g' + S.cellE K g' :=
    fun K => S.cellE_shift K g g'
  have hface : ∀ σ : Face,
      S.faceE σ (u + v) (g + g') = S.faceE σ u g + S.dface σ u g v g' + S.faceE0 σ v g' := by
    intro σ
    simp only [faceE, faceE0, dface]
    rw [S.jump_shift σ u v g g', S.slope_shift σ g g', S.avgFlux_add σ g g']
    exact S.faceQ_shift σ (S.jump σ u g) (S.slope σ g) (S.avgFlux σ g)
      (S.jump0 σ v g') (S.slope0 σ g') (S.avgFlux σ g')
  rw [Finset.sum_congr rfl (fun K _ => hcell K),
    Finset.sum_congr rfl (fun σ _ => hface σ)]
  simp only [Finset.sum_add_distrib]
  ring

/-- dform 对第二槽可加。 -/
theorem dform_add_snd (S : AugSys Cell Face d) (u g u₁ g₁ u₂ g₂) :
    S.dform u g (u₁ + u₂) (g₁ + g₂) = S.dform u g u₁ g₁ + S.dform u g u₂ g₂ := by
  simp only [dform]
  have hc : ∀ K : Cell, S.dCell K g (g₁ + g₂) = S.dCell K g g₁ + S.dCell K g g₂ := by
    intro K
    simp only [dCell, Pi.add_apply, lamv_add, dot_add_left, dot_add_right]
    ring
  have hf : ∀ σ : Face,
      S.dface σ u g (u₁ + u₂) (g₁ + g₂) = S.dface σ u g u₁ g₁ + S.dface σ u g u₂ g₂ := by
    intro σ
    simp only [dface]
    rw [S.jump0_add σ u₁ u₂ g₁ g₂, S.slope0_add σ g₁ g₂, S.avgFlux_add σ g₁ g₂]
    simp only [dfaceQ]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hc x), Finset.sum_congr rfl (fun x _ => hf x)]
  simp only [Finset.sum_add_distrib]
  ring

/-! ## 4. P1：r = D_h^T F̂（面局部单值、两端反号、边界面单侧） -/

/-- 单值面通量（面共轭 `φ_σ = ∂e_σ/∂z_σ`）：
`F̂_σ = (η_σ|σ|/h_σ)[v]_σ − |σ|{Λ∇v·n}_σ`（spec fluxRule，`[v]` 为中点迹跳）。 -/
def Fhat (S : AugSys Cell Face d) (σ : Face) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : ℝ :=
  (S.eta σ / S.hdist σ) * S.len σ * S.jump σ u g - S.len σ * S.avgFlux σ g

/-- 面共轭 φ（契约口径：`φ = ∂E/∂z`，`z = G_h u`）。 -/
def phiOf (S : AugSys Cell Face d) (σ : Face) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : ℝ :=
  S.Fhat σ u g

/-- 面-胞关联符号 `ε_{K,σ} = [K=left σ] − [K=right σ]`（= `G_h e_K` 之面分量）。 -/
def eps (S : AugSys Cell Face d) (σ : Face) (K : Cell) : ℝ :=
  (if S.left σ = K then (1:ℝ) else 0) - (if S.right σ = some K then (1:ℝ) else 0)

/-- `D_h^T`：面通量 → 胞残差（incidence 转置作用）。 -/
def DhT (S : AugSys Cell Face d) (F : Face → ℝ) : Cell → ℝ :=
  fun K => ∑ σ : Face, S.eps σ K * F σ

/-- 单元残差 `r = ∇_ū E`（一阶变分坐标：`r_K = dform((u,g),(e_K,0))`）。 -/
def rOf (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : Cell → ℝ :=
  fun K => S.dform u g (single K) (0 : Cell → Fin d → ℝ)

/-- `G_h e_K = ε_{·,K}`（P1 分解的组合引理）。 -/
theorem gh_single (S : AugSys Cell Face d) (K : Cell) :
    S.Gh (single K) = fun σ => S.eps σ K := by
  funext σ
  simp only [Gh, eps]
  have h1 : single K (S.left σ) = (if S.left σ = K then (1:ℝ) else 0) := rfl
  rw [h1, oppVal_single]

/-- **P1 核心（面局部分解）**：一阶变分逐面成对——
`dform((u,g),(u',0)) = Σ_σ φ_σ·(G_h u')_σ`，`φ_σ = F̂_σ`。链式法则之外的结构恒等式。 -/
theorem p1_dform_flux (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ)
    (u' : Cell → ℝ) :
    S.dform u g u' 0 = ∑ σ : Face, S.Fhat σ u g * S.Gh u' σ := by
  have hcell : ∀ K : Cell, S.dCell K g (0 : Cell → Fin d → ℝ) = 0 := by
    intro K
    simp [dCell, lamv_zero, dot_zero_left, dot_zero_right]
  have hg0 : ∀ σ : Face, S.gshift σ (0 : Cell → Fin d → ℝ) = 0 := fun σ => S.gshift_zero σ
  have hface : ∀ σ : Face,
      S.dface σ u g u' 0 = S.Fhat σ u g * S.Gh u' σ := by
    intro σ
    simp only [dface, Fhat]
    have hj : S.jump0 σ u' (0 : Cell → Fin d → ℝ) = S.Gh u' σ := by
      simp only [jump0, hg0, add_zero]
    have hs : S.slope0 σ (0 : Cell → Fin d → ℝ) = 0 := S.slope0_zero σ
    have hm : S.avgFlux σ (0 : Cell → Fin d → ℝ) = 0 := S.avgFlux_zero σ
    rw [hj, hs, hm]
    simp only [dfaceQ]
    ring
  simp only [dform]
  rw [Finset.sum_congr rfl (fun x _ => hcell x), Finset.sum_congr rfl (fun x _ => hface x)]
  rw [show (∑ x : Cell, (0:ℝ)) = 0 from Finset.sum_eq_zero fun x _ => rfl, zero_add]

/-- **P1 主定理（契约口径）**：`r = D_h^T F̂`——
`r_K = Σ_σ ε_{K,σ} F̂_σ`，面局部单值、两端反号、边界面单侧。 -/
theorem p1_r_eq_DhT_fhat (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) :
    S.rOf u g = S.DhT (fun σ => S.Fhat σ u g) := by
  funext K
  simp only [rOf, DhT]
  have h := S.p1_dform_flux u g (single K)
  rw [S.gh_single K] at h
  simp only [] at h
  refine Eq.trans h ?_
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- 坐标配对：`dform((u,g),(u',0)) = Σ_K u'_K r_K`。 -/
theorem p1_pairing_coord (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ)
    (u' : Cell → ℝ) :
    S.dform u g u' 0 = ∑ K : Cell, u' K * S.rOf u g K := by
  have hgh : ∀ σ : Face, S.Gh u' σ = ∑ K : Cell, u' K * S.eps σ K := by
    intro σ
    simp only [Gh, eps]
    have ha : (∑ K : Cell, u' K * (if S.left σ = K then (1:ℝ) else 0)) = u' (S.left σ) := by
      have hterm : ∀ K : Cell, u' K * (if S.left σ = K then (1:ℝ) else 0)
          = (if S.left σ = K then u' K else 0) := fun K => by rw [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_congr rfl (fun x _ => hterm x), sum_ite_left]
    have hb : (∑ K : Cell, u' K * (if S.right σ = some K then (1:ℝ) else 0))
        = oppVal (S.right σ) u' := by
      have hterm : ∀ K : Cell, u' K * (if S.right σ = some K then (1:ℝ) else 0)
          = (if S.right σ = some K then u' K else 0) := fun K => by rw [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_congr rfl (fun x _ => hterm x), sum_ite_some]
    rw [Finset.sum_congr rfl (fun K _ => mul_sub (u' K) _ _), Finset.sum_sub_distrib,
      ha, hb]
  have h1 := S.p1_dform_flux u g u'
  have h2 : (∑ K : Cell, u' K * S.rOf u g K)
      = ∑ K : Cell, u' K * (∑ σ : Face, S.eps σ K * S.Fhat σ u g) := by
    refine Finset.sum_congr rfl fun K _ => ?_
    simp only [S.p1_r_eq_DhT_fhat, DhT]
  rw [h1, h2]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hgh σ]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ => by ring

/-- 两端反号（恒等层）：内面 `σ = L|L'` 贡献 `+F̂_σ` 进 L 方程、`−F̂_σ` 进 L' 方程。 -/
theorem p1_two_sided_antisym (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ)
    (σ : Face) (L : Cell) (hWF : S.right σ ≠ some (S.left σ)) (hR : S.right σ = some L) :
    S.eps σ (S.left σ) * S.Fhat σ u g = S.Fhat σ u g
      ∧ S.eps σ L * S.Fhat σ u g = - S.Fhat σ u g := by
  have hne : L ≠ S.left σ := by
    intro h
    rw [h] at hR
    exact hWF hR
  have hleft : S.eps σ (S.left σ) = 1 := by
    simp [eps, hWF]
  have hright : S.eps σ L = -1 := by
    have hnl : ¬ (S.left σ = L) := fun hh => hne hh.symm
    simp [eps, hnl, hR]
  constructor
  · rw [hleft]
    ring
  · rw [hright]
    ring

/-- 边界面单侧项：只进 `left σ` 方程，系数 `+F̂_σ`，其余胞无贡献。 -/
theorem p1_boundary_one_sided (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ)
    (σ : Face) (hB : S.right σ = none) :
    S.eps σ (S.left σ) * S.Fhat σ u g = S.Fhat σ u g
      ∧ ∀ K : Cell, K ≠ S.left σ → S.eps σ K * S.Fhat σ u g = 0 := by
  have hleft : S.eps σ (S.left σ) = 1 := by simp [eps, hB]
  constructor
  · rw [hleft]
    ring
  · intro K hK
    have hnl : ¬ (S.left σ = K) := fun hh => hK hh.symm
    have hzero : S.eps σ K = 0 := by simp [eps, hnl, hB]
    rw [hzero]
    ring


/-- 望远镜守恒：内面精确抵消，`Σ_K r_K = Σ_{边界面} F̂_σ`。 -/
theorem p1_global_conservation (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) :
    ∑ K : Cell, S.rOf u g K
      = ∑ σ : Face, (if S.right σ = none then S.Fhat σ u g else 0) := by
  have h1 : ∑ K : Cell, S.rOf u g K
      = ∑ K : Cell, ∑ σ : Face, S.eps σ K * S.Fhat σ u g := by
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [S.p1_r_eq_DhT_fhat]
    rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsum : ∑ K : Cell, S.eps σ K * S.Fhat σ u g
      = (∑ K : Cell, (if S.left σ = K then S.Fhat σ u g else 0))
        - ∑ K : Cell, (if S.right σ = some K then S.Fhat σ u g else 0) := by
    simp only [eps]
    rw [Finset.sum_congr rfl (fun K _ => sub_mul _ _ _), Finset.sum_sub_distrib]
    have ha : (∑ K : Cell, (if S.left σ = K then (1:ℝ) else 0) * S.Fhat σ u g)
        = ∑ K : Cell, if S.left σ = K then S.Fhat σ u g else 0 :=
      Finset.sum_congr rfl fun K _ => by rw [mul_comm, mul_ite, mul_one, mul_zero]
    have hb : (∑ K : Cell, (if S.right σ = some K then (1:ℝ) else 0) * S.Fhat σ u g)
        = ∑ K : Cell, if S.right σ = some K then S.Fhat σ u g else 0 :=
      Finset.sum_congr rfl fun K _ => by rw [mul_comm, mul_ite, mul_one, mul_zero]
    rw [ha, hb]
  rw [hsum, sum_ite_left, sum_ite_some]
  rcases h : S.right σ with - | R
  · simp [oppVal, h]
  · simp [oppVal, h]

/-- 凝聚包络（二次型精确展开）：g* 驻值 ⇒
`Ê(ū+δ, g*(ū+δ)) = Ê(ū,g*) + Σ_K δ_K r_K + Ê₀(δ, g*(ū+δ)−g*)`——
一阶项恰 `r·δ`，静态凝聚不改 P1 分解。 -/
theorem p1_envelope (S : AugSys Cell Face d) (gStar : (Cell → ℝ) → (Cell → Fin d → ℝ))
    (hFoc : ∀ u : Cell → ℝ, ∀ g' : Cell → Fin d → ℝ,
      S.dform u (gStar u) 0 g' = 0)
    (u δ : Cell → ℝ) :
    S.Ehat (u + δ) (gStar (u + δ))
      = S.Ehat u (gStar u) + ∑ K : Cell, δ K * S.rOf u (gStar u) K
        + S.Ehat0 δ (gStar (u + δ) - gStar u) := by
  have hsh := S.ehat_shift u δ (gStar u) (gStar (u + δ) - gStar u)
  have hadd : gStar u + (gStar (u + δ) - gStar u) = gStar (u + δ) := by abel
  rw [hadd] at hsh
  have hsplit : S.dform u (gStar u) δ (gStar (u + δ) - gStar u)
      = S.dform u (gStar u) δ 0 := by
    have h := S.dform_add_snd u (gStar u) δ 0 0 (gStar (u + δ) - gStar u)
    rw [add_zero, zero_add] at h
    rw [hFoc u (gStar (u + δ) - gStar u), add_zero] at h
    exact h
  rw [hsplit] at hsh
  rw [hsh, S.p1_pairing_coord u (gStar u) δ]

/-! ## 5. P2：ker A_h = ker G_h = 常数（radical 口径） -/

/-- X = Σ_K |K|⟨g_K,Λ_Kg_K⟩（胞梯度能）。 -/
def Xsum (S : AugSys Cell Face d) (g : Cell → Fin d → ℝ) : ℝ :=
  ∑ K : Cell, S.vol K * dot (g K) (S.lamv K (g K))

/-- J = Σ_σ (η_σ|σ|/h_σ) j²（面跳罚，齐次）。 -/
def Jsum (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : ℝ :=
  ∑ σ : Face, (S.eta σ / S.hdist σ) * S.len σ * (S.jump0 σ u g) ^ 2

/-- S₂ = Σ_σ (η_σ/h_σ)(|σ|³/12) s²（二阶矩项）。 -/
def Ssum (S : AugSys Cell Face d) (g : Cell → Fin d → ℝ) : ℝ :=
  ∑ σ : Face, (S.eta σ / S.hdist σ) * (2 * (24:ℝ)⁻¹) * S.len σ ^ 3 * (S.slope0 σ g) ^ 2

/-- T = Σ_σ |σ| m j（一致性交叉项）。 -/
def Tsum (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : ℝ :=
  ∑ σ : Face, S.len σ * (S.avgFlux σ g) * (S.jump0 σ u g)

/-- M = Σ_σ (h_σ/η_σ)|σ| m²（交叉项 Young 的余量）。 -/
def Msum (S : AugSys Cell Face d) (g : Cell → Fin d → ℝ) : ℝ :=
  ∑ σ : Face, (S.hdist σ / S.eta σ) * S.len σ * (S.avgFlux σ g) ^ 2

/-- 2Ê₀ = X + J + S₂ − 2T（平方配方起点）。 -/
theorem two_ehat0 (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) :
    2 * S.Ehat0 u g = S.Xsum g + S.Jsum u g + S.Ssum g - 2 * S.Tsum u g := by
  simp only [Ehat0, Xsum, Jsum, Ssum, Tsum, faceE0]
  have hcell : ∀ K : Cell,
      2 * S.cellE K g = S.vol K * dot (g K) (S.lamv K (g K)) := by
    intro K
    simp only [cellE]
    ring
  have hface : ∀ σ : Face,
      2 * S.faceQ σ (S.jump0 σ u g) (S.slope0 σ g) (S.avgFlux σ g)
        = (S.eta σ / S.hdist σ) * S.len σ * (S.jump0 σ u g) ^ 2
          + (S.eta σ / S.hdist σ) * (2 * (24:ℝ)⁻¹) * S.len σ ^ 3 * (S.slope0 σ g) ^ 2
          - 2 * (S.len σ * (S.avgFlux σ g) * (S.jump0 σ u g)) := by
    intro σ
    simp only [faceQ]
    ring
  rw [mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_congr rfl (fun x _ => hcell x), Finset.sum_congr rfl (fun x _ => hface x)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  ring

/-- Young 余量合计：`2T ≤ J + M`。 -/
theorem two_Tsum_le (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ)
    (heta : ∀ σ : Face, 0 < S.eta σ) (hh : ∀ σ : Face, 0 < S.hdist σ)
    (hlen : ∀ σ : Face, 0 < S.len σ) :
    2 * S.Tsum u g ≤ S.Jsum u g + S.Msum g := by
  simp only [Tsum, Jsum, Msum]
  have hy : ∀ σ : Face,
      2 * (S.len σ * (S.avgFlux σ g) * (S.jump0 σ u g))
        ≤ (S.eta σ / S.hdist σ) * S.len σ * (S.jump0 σ u g) ^ 2
          + (S.hdist σ / S.eta σ) * S.len σ * (S.avgFlux σ g) ^ 2 := by
    intro σ
    have h1 := heta σ
    have h2 := hh σ
    have h3 := hlen σ
    have ha : 0 < (S.eta σ / S.hdist σ) * S.len σ := by positivity
    have hab : ((S.eta σ / S.hdist σ) * S.len σ) * ((S.hdist σ / S.eta σ) * S.len σ)
        = S.len σ ^ 2 := by
      have he : S.eta σ ≠ 0 := by positivity
      have hd : S.hdist σ ≠ 0 := by positivity
      field_simp [he, hd]
    have h := young2 (S.jump0 σ u g) (S.avgFlux σ g) ha hab
    have hcomm : 2 * S.len σ * (S.jump0 σ u g) * (S.avgFlux σ g)
        = 2 * (S.len σ * (S.avgFlux σ g) * (S.jump0 σ u g)) := by ring
    rw [← hcomm]
    exact h
  rw [Finset.mul_sum]
  have hsum : (∑ σ : Face, 2 * (S.len σ * (S.avgFlux σ g) * (S.jump0 σ u g)))
      ≤ (∑ σ : Face, (S.eta σ / S.hdist σ) * S.len σ * (S.jump0 σ u g) ^ 2)
        + ∑ σ : Face, (S.hdist σ / S.eta σ) * S.len σ * (S.avgFlux σ g) ^ 2 := by
    have := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hy σ
    rw [Finset.sum_add_distrib] at this
    exact this
  exact hsum

/-- **P2 半正定（平方配方 + 离散迹不等式）**：`0 ≤ Ê₀`。 -/
theorem p2_ehat0_psd (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ)
    (heta : ∀ σ : Face, 0 < S.eta σ) (hh : ∀ σ : Face, 0 < S.hdist σ)
    (hlen : ∀ σ : Face, 0 < S.len σ) (hvol : ∀ K : Cell, 0 < S.vol K)
    (hpd : ∀ K : Cell, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dot v (S.lamv K v))
    (htrace : S.Msum g ≤ mu * S.Xsum g) (hmu : mu < 1) : 0 ≤ S.Ehat0 u g := by
  have hT := S.two_Tsum_le u g heta hh hlen
  have h2 := S.two_ehat0 u g
  have hX : 0 ≤ S.Xsum g := by
    simp only [Xsum]
    exact Finset.sum_nonneg fun K _ =>
      mul_nonneg (le_of_lt (hvol K)) (S.dot_lamv_nonneg hpd K (g K))
  have hJ : 0 ≤ S.Jsum u g := by
    simp only [Jsum]
    exact Finset.sum_nonneg fun σ _ => by
      have h1 := heta σ; have h2 := hh σ; have h3 := hlen σ
      positivity
  have hS2 : 0 ≤ S.Ssum g := by
    simp only [Ssum]
    exact Finset.sum_nonneg fun σ _ => by
      have h1 := heta σ; have h2 := hh σ; have h3 := hlen σ
      positivity
  have hM : 0 ≤ S.Msum g := by
    simp only [Msum]
    exact Finset.sum_nonneg fun σ _ => by
      have h1 := heta σ; have h2 := hh σ; have h3 := hlen σ
      positivity
  have hXbound : 0 ≤ S.Xsum g - S.Msum g := by nlinarith [htrace]
  nlinarith

/-- **P2 零能刻画**：`Ê₀(u,g)=0 ⇒ g=0 ∧ 每面 j⁰_σ=0`。 -/
theorem p2_ehat0_zero (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ)
    (heta : ∀ σ : Face, 0 < S.eta σ) (hh : ∀ σ : Face, 0 < S.hdist σ)
    (hlen : ∀ σ : Face, 0 < S.len σ) (hvol : ∀ K : Cell, 0 < S.vol K)
    (hpd : ∀ K : Cell, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dot v (S.lamv K v))
    (htrace : S.Msum g ≤ mu * S.Xsum g) (hmu : mu < 1)
    (h0 : S.Ehat0 u g = 0) : g = 0 ∧ ∀ σ : Face, S.jump0 σ u g = 0 := by
  have hT := S.two_Tsum_le u g heta hh hlen
  have h2 := S.two_ehat0 u g
  have hX : 0 ≤ S.Xsum g := by
    simp only [Xsum]
    exact Finset.sum_nonneg fun K _ =>
      mul_nonneg (le_of_lt (hvol K)) (S.dot_lamv_nonneg hpd K (g K))
  have hS2 : 0 ≤ S.Ssum g := by
    simp only [Ssum]
    exact Finset.sum_nonneg fun σ _ => by
      have h1 := heta σ; have h2 := hh σ; have h3 := hlen σ
      positivity
  have hM : 0 ≤ S.Msum g := by
    simp only [Msum]
    exact Finset.sum_nonneg fun σ _ => by
      have h1 := heta σ; have h2 := hh σ; have h3 := hlen σ
      positivity
  have hJ : 0 ≤ S.Jsum u g := by
    simp only [Jsum]
    exact Finset.sum_nonneg fun σ _ => by
      have h1 := heta σ; have h2 := hh σ; have h3 := hlen σ
      positivity
  -- 0 = 2E = X + J + S2 − 2T ≤ X + J + S2 − ...：X + S2 ≤ M ≤ mu X
  have hchain : S.Xsum g + S.Ssum g ≤ S.Msum g := by
    nlinarith
  have hchain2 : S.Xsum g + S.Ssum g ≤ mu * S.Xsum g := by nlinarith
  have hX0 : S.Xsum g = 0 := by nlinarith
  have hS20 : S.Ssum g = 0 := by nlinarith
  -- X = 0 ⇒ 每胞 ⟨g_K,Λ_K g_K⟩ = 0 ⇒ g_K = 0
  have hg : g = 0 := by
    have hterm : ∀ K : Cell, S.vol K * dot (g K) (S.lamv K (g K)) = 0 := by
      simp only [Xsum] at hX0
      have := Finset.sum_eq_zero_iff_of_nonneg
        (fun K _ => mul_nonneg (le_of_lt (hvol K)) (S.dot_lamv_nonneg hpd K (g K)))
        |>.mp hX0
      intro K
      exact this K (Finset.mem_univ K)
    funext K
    by_contra hk
    have hpos := hpd K (g K) hk
    have hvolK := hvol K
    have hge : 0 < S.vol K * dot (g K) (S.lamv K (g K)) := by positivity
    exact absurd hge (not_lt.mpr (le_of_eq (hterm K)))
  -- g = 0 ⇒ m = 0 ⇒ T = 0 ⇒ J = 0 ⇒ j = 0
  have hm : ∀ σ : Face, S.avgFlux σ g = 0 := by
    intro σ
    rw [hg]
    exact S.avgFlux_zero σ
  have hT0 : S.Tsum u g = 0 := by
    simp only [Tsum]
    exact Finset.sum_eq_zero fun σ _ => by rw [hm σ]; ring
  have hJ0 : S.Jsum u g = 0 := by nlinarith
  have hj : ∀ σ : Face, S.jump0 σ u g = 0 := by
    intro σ
    have hterm : ∀ τ : Face,
        (S.eta τ / S.hdist τ) * S.len τ * (S.jump0 τ u g) ^ 2 = 0 := by
      simp only [Jsum] at hJ0
      have := Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => by
        have h1 := heta τ; have h2 := hh τ; have h3 := hlen τ
        positivity) |>.mp hJ0
      intro τ
      exact this τ (Finset.mem_univ τ)
    have h1 := heta σ
    have h2 := hh σ
    have h3 := hlen σ
    have hcoef : 0 < (S.eta σ / S.hdist σ) * S.len σ := by positivity
    have hj2 : S.jump0 σ u g ^ 2 = 0 := by
      nlinarith [hterm σ, sq_nonneg (S.jump0 σ u g)]
    exact sq_eq_zero_iff.mp hj2
  exact ⟨hg, hj⟩

/-- **P2-Agg ≻ 0（辅助变量核平凡）**：`Ê₀(0,g)=0 ⇒ g=0`，即 A_gg 正定、凝聚合法。 -/
theorem p2_agg_posdef (S : AugSys Cell Face d) (g : Cell → Fin d → ℝ)
    (heta : ∀ σ : Face, 0 < S.eta σ) (hh : ∀ σ : Face, 0 < S.hdist σ)
    (hlen : ∀ σ : Face, 0 < S.len σ) (hvol : ∀ K : Cell, 0 < S.vol K)
    (hpd : ∀ K : Cell, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dot v (S.lamv K v))
    (htrace : S.Msum g ≤ mu * S.Xsum g) (hmu : mu < 1)
    (h0 : S.Ehat0 0 g = 0) : g = 0 :=
  (S.p2_ehat0_zero 0 g heta hh hlen hvol hpd htrace hmu h0).1

/-- 网格连通（binder）：齐次跳算子之核 = 常数。 -/
def JumpRigid (S : AugSys Cell Face d) : Prop :=
  ∀ c : Cell → ℝ, (∀ σ : Face, S.Gh c σ = 0) → ∃ t : ℝ, c = fun _ => t

/-- 非自环（binder）。 -/
def WF (S : AugSys Cell Face d) : Prop :=
  ∀ σ : Face, S.right σ ≠ some (S.left σ)

/-- **P2 ker G_h = 常数**（连通性 binder 之直接形态）。 -/
theorem p2_ker_Gh (S : AugSys Cell Face d) (hrigid : S.JumpRigid)
    (u : Cell → ℝ) (h : ∀ σ : Face, S.Gh u σ = 0) : ∃ t : ℝ, u = fun _ => t :=
  hrigid u h

/-- 齐次双线性型（Hessian 形式）：面元全齐次槽（边界数据不进 Hessian）。 -/
def bface0 (S : AugSys Cell Face d) (σ : Face)
    (u : Cell → ℝ) (g : Cell → Fin d → ℝ) (u' : Cell → ℝ) (g' : Cell → Fin d → ℝ) : ℝ :=
  S.dfaceQ σ (S.jump0 σ u g) (S.slope0 σ g) (S.avgFlux σ g)
    (S.jump0 σ u' g') (S.slope0 σ g') (S.avgFlux σ g')

def bform0 (S : AugSys Cell Face d)
    (u : Cell → ℝ) (g : Cell → Fin d → ℝ) (u' : Cell → ℝ) (g' : Cell → Fin d → ℝ) : ℝ :=
  ∑ K : Cell, S.dCell K g g' + ∑ σ : Face, S.bface0 σ u g u' g'

/-- 对角恒等式：`bform0((u,g),(u,g)) = 2·Ê₀(u,g)`（radical ⇔ 零能的桥）。 -/
theorem bform0_diag (S : AugSys Cell Face d) (u : Cell → ℝ) (g : Cell → Fin d → ℝ) :
    S.bform0 u g u g = 2 * S.Ehat0 u g := by
  have hcell : ∀ K : Cell, S.dCell K g g = 2 * S.cellE K g := by
    intro K
    simp only [dCell, cellE]
    ring
  have hface : ∀ σ : Face, S.bface0 σ u g u g = 2 * S.faceE0 σ u g := by
    intro σ
    simp only [bface0, faceE0, dfaceQ, faceQ]
    ring
  simp only [bform0, Ehat0]
  rw [Finset.sum_congr rfl (fun x _ => hcell x), Finset.sum_congr rfl (fun x _ => hface x)]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]

/-- **P2 主定理（周期/Neumann 口径）**：`ker A_h = ker G_h = span{常数}`——
radical 恰为 `{(c, 0)}`，维数 1（非仅 B1=0）。 -/
theorem p2_kerAh_eq_constants (S : AugSys Cell Face d)
    (heta : ∀ σ : Face, 0 < S.eta σ) (hh : ∀ σ : Face, 0 < S.hdist σ)
    (hlen : ∀ σ : Face, 0 < S.len σ) (hvol : ∀ K : Cell, 0 < S.vol K)
    (hpd : ∀ K : Cell, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dot v (S.lamv K v))
    (htrace : ∀ g : Cell → Fin d → ℝ, S.Msum g ≤ mu * S.Xsum g) (hmu : mu < 1)
    (hrigid : S.JumpRigid) (hNoBdry : ∀ σ : Face, ∃ R : Cell, S.right σ = some R)
    (u : Cell → ℝ) (g : Cell → Fin d → ℝ) :
    (∀ u' g', S.bform0 u g u' g' = 0) ↔ (g = 0 ∧ ∃ c : ℝ, u = fun _ => c) := by
  constructor
  · intro hrad
    have hdiag : S.bform0 u g u g = 0 := hrad u g
    have hzero : S.Ehat0 u g = 0 := by
      have := S.bform0_diag u g
      linarith
    have hz := S.p2_ehat0_zero u g heta hh hlen hvol hpd (htrace g) hmu hzero
    refine ⟨hz.1, ?_⟩
    have hgh : ∀ σ : Face, S.Gh u σ = 0 := by
      intro σ
      have := hz.2 σ
      rw [hz.1] at this
      simpa [jump0, gshift_zero] using this
    exact hrigid u hgh
  · rintro ⟨hg, ⟨c, hc⟩⟩
    subst hc
    rw [hg]
    intro u' g'
    have hcell : ∀ K : Cell, S.dCell K (0 : Cell → Fin d → ℝ) g' = 0 := by
      intro K
      simp [dCell, lamv_zero, dot_zero_left, dot_zero_right]
    have hface : ∀ σ : Face, S.bface0 σ (fun _ => c) 0 u' g' = 0 := by
      intro σ
      obtain ⟨R, hR⟩ := hNoBdry σ
      have hgh : S.Gh (fun _ => c) σ = 0 := by
        simp [Gh, oppVal, hR]
      have hj : S.jump0 σ (fun _ => c) 0 = 0 := by
        simp only [jump0, gshift_zero, hgh, add_zero]
      have hs : S.slope0 σ (0 : Cell → Fin d → ℝ) = 0 := S.slope0_zero σ
      have hm : S.avgFlux σ (0 : Cell → Fin d → ℝ) = 0 := S.avgFlux_zero σ
      simp only [bface0]
      rw [hj, hs, hm]
      simp only [dfaceQ]
      ring
    simp only [bform0]
    rw [Finset.sum_congr rfl (fun x _ => hcell x), Finset.sum_congr rfl (fun x _ => hface x)]
    simp only [Finset.sum_const, smul_zero, add_zero]

/-- **P2-Dirichlet**：存在边界面 ⇒ 常数模被边界罚杀，radical 平凡（严格正定/零均值商空间口径）。 -/
theorem p2_kerAh_dirichlet (S : AugSys Cell Face d)
    (heta : ∀ σ : Face, 0 < S.eta σ) (hh : ∀ σ : Face, 0 < S.hdist σ)
    (hlen : ∀ σ : Face, 0 < S.len σ) (hvol : ∀ K : Cell, 0 < S.vol K)
    (hpd : ∀ K : Cell, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dot v (S.lamv K v))
    (htrace : ∀ g : Cell → Fin d → ℝ, S.Msum g ≤ mu * S.Xsum g) (hmu : mu < 1)
    (hrigid : S.JumpRigid) (hBdry : ∃ σ : Face, S.right σ = none)
    (hbd0 : ∀ σ : Face, S.right σ = none → S.bdc σ = 0 ∧ S.bds σ = 0)
    (u : Cell → ℝ) (g : Cell → Fin d → ℝ)
    (hrad : ∀ u' g', S.bform0 u g u' g' = 0) : u = 0 ∧ g = 0 := by
  have hdiag : S.bform0 u g u g = 0 := hrad u g
  have hzero : S.Ehat0 u g = 0 := by
    have := S.bform0_diag u g
    linarith
  have hz := S.p2_ehat0_zero u g heta hh hlen hvol hpd (htrace g) hmu hzero
  have hgh : ∀ σ : Face, S.Gh u σ = 0 := by
    intro σ
    have := hz.2 σ
    rw [hz.1] at this
    simpa [jump0, gshift_zero] using this
  obtain ⟨t, ht⟩ := hrigid u hgh
  obtain ⟨β, hβ⟩ := hBdry
  have hβ' : S.Gh u β = 0 := hgh β
  have hval : u (S.left β) = 0 := by
    have htmp : S.Gh u β = 0 := hgh β
    simp [Gh, oppVal, hβ] at htmp
    exact htmp
  have ht0 : t = 0 := by
    rw [ht] at hval
    simpa using hval
  refine ⟨?_, hz.1⟩
  rw [ht, ht0]
  funext K
  simp

/-- **P2 核等式（契约口径）**：`ker A_h = ker G_h = span{1}`（hNoBdry 下）。 -/
theorem p2_kerAh_eq_kerGh (S : AugSys Cell Face d)
    (heta : ∀ σ : Face, 0 < S.eta σ) (hh : ∀ σ : Face, 0 < S.hdist σ)
    (hlen : ∀ σ : Face, 0 < S.len σ) (hvol : ∀ K : Cell, 0 < S.vol K)
    (hpd : ∀ K : Cell, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dot v (S.lamv K v))
    (htrace : ∀ g : Cell → Fin d → ℝ, S.Msum g ≤ mu * S.Xsum g) (hmu : mu < 1)
    (hrigid : S.JumpRigid) (hNoBdry : ∀ σ : Face, ∃ R : Cell, S.right σ = some R)
    (u : Cell → ℝ) :
    (∀ u' g', S.bform0 u 0 u' g' = 0) ↔ (∀ σ : Face, S.Gh u σ = 0) := by
  constructor
  · intro h
    have h2 := S.p2_kerAh_eq_constants heta hh hlen hvol hpd htrace hmu hrigid hNoBdry u 0
    obtain ⟨c, hc⟩ := h2.mp h |>.2
    intro σ
    rw [hc]
    rcases hNoBdry σ with ⟨R, hR⟩
    simp [Gh, oppVal, hR]
  · intro hgh
    have h2 := S.p2_kerAh_eq_constants heta hh hlen hvol hpd htrace hmu hrigid hNoBdry u 0
    have hg0 : (0 : Cell → Fin d → ℝ) = 0 := rfl
    refine h2.mpr ⟨rfl, ?_⟩
    exact hrigid u hgh

/-! ## 6. P3：仿射复现（patch test + 零源残差） -/

/-- P3 仿射数据：`u_aff(K)=u₀+g₀·(x_K−x₀)`、`g≡g₀`、Λ 常数。 -/
def uaff (S : AugSys Cell Face d) (u0 : ℝ) (g0 : Fin d → ℝ) : Cell → ℝ :=
  fun K => u0 + dot g0 (S.ctr K)

theorem uaff_left (S : AugSys Cell Face d) (u0 : ℝ) (g0 : Fin d → ℝ) (K : Cell) :
    S.uaff u0 g0 K = u0 + dot g0 (S.ctr K) := rfl

/-- 面跳的 g 部分展开成 `Σ_K ε_{K,σ}⟨g_K, x̄_σ−x_K⟩`（P3 矩恒等式入口）。 -/
theorem gshift_eq_sum (S : AugSys Cell Face d) (σ : Face) (g : Cell → Fin d → ℝ) :
    S.gshift σ g = ∑ K : Cell, S.eps σ K * dot (g K) (S.mid σ - S.ctr K) := by
  simp only [gshift, eps]
  rw [Finset.sum_congr rfl (fun K _ => sub_mul _ _ _), Finset.sum_sub_distrib]
  have ha : (∑ K : Cell, (if S.left σ = K then (1:ℝ) else 0)
      * dot (g K) (S.mid σ - S.ctr K)) = dot (g (S.left σ)) (S.mid σ - S.ctr (S.left σ)) := by
    conv_rhs => rw [← sum_ite_left (S.left σ) (fun K => dot (g K) (S.mid σ - S.ctr K))]
    exact Finset.sum_congr rfl fun K _ => by rw [mul_comm, mul_ite, mul_one, mul_zero]
  have hb : (∑ K : Cell, (if S.right σ = some K then (1:ℝ) else 0)
      * dot (g K) (S.mid σ - S.ctr K))
      = oppVal (S.right σ) (fun K => dot (g K) (S.mid σ - S.ctr K)) := by
    conv_rhs => rw [← sum_ite_some (S.right σ) (fun K => dot (g K) (S.mid σ - S.ctr K))]
    exact Finset.sum_congr rfl fun K _ => by rw [mul_comm, mul_ite, mul_one, mul_zero]
  rw [ha, hb]

theorem p3_affine_jump_zero (S : AugSys Cell Face d) (u0 : ℝ) (g0 : Fin d → ℝ)
    (hbd : ∀ σ : Face, S.right σ = none →
      S.bdc σ = u0 + dot g0 (S.mid σ) ∧ S.bds σ = dot g0 (S.tan σ)) :
    ∀ σ : Face, S.jump σ (S.uaff u0 g0) (fun _ => g0) = 0 := by
  intro σ
  rcases h : S.right σ with - | R
  · have hbd' := hbd σ h
    simp only [jump, jump0]
    rw [show S.Gh (S.uaff u0 g0) σ = S.uaff u0 g0 (S.left σ) by simp [Gh, oppVal, h]]
    rw [show S.gshift σ (fun _ => g0) = dot g0 (S.mid σ - S.ctr (S.left σ)) by
      simp [gshift, oppVal, h]]
    simp only [uaff]
    rw [show S.bdTerm σ = S.bdc σ by simp [bdTerm, h]]
    rw [hbd'.1, dot_sub_right]
    ring
  · simp only [jump, jump0]
    rw [show S.Gh (S.uaff u0 g0) σ = S.uaff u0 g0 (S.left σ) - S.uaff u0 g0 R by
      simp [Gh, oppVal, h]]
    rw [show S.gshift σ (fun _ => g0)
        = dot g0 (S.mid σ - S.ctr (S.left σ)) - dot g0 (S.mid σ - S.ctr R) by
      simp [gshift, oppVal, h]]
    simp only [uaff]
    rw [show S.bdTerm σ = (0:ℝ) by simp [bdTerm, h]]
    rw [dot_sub_right, dot_sub_right]
    ring

theorem p3_affine_slope_zero (S : AugSys Cell Face d) (u0 : ℝ) (g0 : Fin d → ℝ)
    (hbd : ∀ σ : Face, S.right σ = none →
      S.bdc σ = u0 + dot g0 (S.mid σ) ∧ S.bds σ = dot g0 (S.tan σ)) :
    ∀ σ : Face, S.slope σ (fun _ => g0) = 0 := by
  intro σ
  rcases h : S.right σ with - | R
  · have hbd' := hbd σ h
    simp only [slope]
    rw [show S.slope0 σ (fun _ => g0) = dot g0 (S.tan σ) by
      simp [slope0, gradJump, oppVec, h]]
    rw [show S.bdSlope σ = S.bds σ by simp [bdSlope, h]]
    rw [hbd'.2]
    ring
  · simp only [slope]
    rw [show S.slope0 σ (fun _ => g0) = (0:ℝ) by
      simp [slope0, gradJump, oppVec, h, dot_zero_left]]
    rw [show S.bdSlope σ = (0:ℝ) by simp [bdSlope, h]]
    ring

theorem p3_affine_avg (S : AugSys Cell Face d) (g0 : Fin d → ℝ) (Lam0 : Matrix (Fin d) (Fin d) ℝ)
    (hLam : ∀ K : Cell, ∀ v : Fin d → ℝ, S.Lam K *ᵥ v = Lam0 *ᵥ v) :
    ∀ σ : Face, S.avgFlux σ (fun _ => g0) = dot (S.nrm σ) (Lam0 *ᵥ g0) := by
  intro σ
  rcases h : S.right σ with - | R
  · simp only [avgFlux]
    rw [show S.mirror σ (fun _ => g0) = S.lamv (S.left σ) g0 by simp [mirror, oppVecD, h]]
    rw [show S.lamv (S.left σ) g0 = Lam0 *ᵥ g0 by simp [lamv, hLam]]
    rw [dot_add_right]
    ring
  · simp only [avgFlux]
    rw [show S.mirror σ (fun _ => g0) = S.lamv R g0 by simp [mirror, oppVecD, h]]
    rw [show S.lamv (S.left σ) g0 = Lam0 *ᵥ g0 by simp [lamv, hLam],
      show S.lamv R g0 = Lam0 *ᵥ g0 by simp [lamv, hLam]]
    rw [dot_add_right]
    ring

/-- **P3 patch test（falsifiable #2 口径）**：仿射态上面通量 = 精确面通量
`F̂_σ = −|σ| n̂·Λ₀∇u`。 -/
theorem p3_affine_flux (S : AugSys Cell Face d) (u0 : ℝ) (g0 : Fin d → ℝ)
    (Lam0 : Matrix (Fin d) (Fin d) ℝ)
    (hLam : ∀ K : Cell, ∀ v : Fin d → ℝ, S.Lam K *ᵥ v = Lam0 *ᵥ v)
    (hbd : ∀ σ : Face, S.right σ = none →
      S.bdc σ = u0 + dot g0 (S.mid σ) ∧ S.bds σ = dot g0 (S.tan σ)) :
    ∀ σ : Face, S.Fhat σ (S.uaff u0 g0) (fun _ => g0)
      = - S.len σ * dot (S.nrm σ) (Lam0 *ᵥ g0) := by
  intro σ
  simp only [Fhat]
  rw [S.p3_affine_jump_zero u0 g0 hbd σ, S.p3_affine_avg g0 Lam0 hLam σ]
  ring

/-- **P3 g-驻值（矩恒等式 hmoment）**：仿射态上 `∂_g Ê = 0`。 -/
theorem p3_affine_foc (S : AugSys Cell Face d) (u0 : ℝ) (g0 : Fin d → ℝ)
    (Lam0 : Matrix (Fin d) (Fin d) ℝ)
    (hLam : ∀ K : Cell, ∀ v : Fin d → ℝ, S.Lam K *ᵥ v = Lam0 *ᵥ v)
    (hsym : ∀ K : Cell, ∀ a b : Fin d → ℝ, dot a (S.lamv K b) = dot b (S.lamv K a))
    (hbd : ∀ σ : Face, S.right σ = none →
      S.bdc σ = u0 + dot g0 (S.mid σ) ∧ S.bds σ = dot g0 (S.tan σ))
    (hmoment : ∀ K : Cell, ∀ q : Fin d → ℝ,
      ∑ σ : Face, (S.eps σ K * (S.len σ * dot (S.nrm σ) q)) • (S.mid σ - S.ctr K)
        = S.vol K • q) :
    ∀ g' : Cell → Fin d → ℝ, S.dform (S.uaff u0 g0) (fun _ => g0) 0 g' = 0 := by
  intro g'
  set q := Lam0 *ᵥ g0 with hq
  have havg : ∀ σ : Face, S.avgFlux σ (fun _ => g0) = dot (S.nrm σ) q := by
    intro σ
    rw [S.p3_affine_avg g0 Lam0 hLam σ, hq]
  have hj0 : ∀ σ : Face,
      S.jump0 σ 0 g' = S.gshift σ g' := by
    intro σ
    simp [jump0, gh_zero]
  have hcell : ∀ K : Cell,
      S.dCell K (fun _ => g0) g' = S.vol K * dot (g' K) q := by
    intro K
    simp only [dCell]
    have h1 : dot g0 (S.lamv K (g' K)) = dot (g' K) q := by
      rw [hsym K g0 (g' K)]
      simp only [lamv]
      rw [hLam K g0, hq]
    have h2 : dot (g' K) (S.lamv K g0) = dot (g' K) q := by
      simp only [lamv]
      rw [hLam K g0, hq]
    rw [h1, h2]
    ring
  have hface : ∀ σ : Face,
      S.dface σ (S.uaff u0 g0) (fun _ => g0) 0 g'
        = - S.len σ * (dot (S.nrm σ) q) * S.gshift σ g' := by
    intro σ
    simp only [dface]
    have hj : S.jump σ (S.uaff u0 g0) (fun _ => g0) = 0 :=
      S.p3_affine_jump_zero u0 g0 hbd σ
    have hs : S.slope σ (fun _ => g0) = 0 := S.p3_affine_slope_zero u0 g0 hbd σ
    rw [hj, hs, havg σ, hj0 σ]
    simp only [dfaceQ]
    ring
  simp only [dform]
  rw [Finset.sum_congr rfl (fun x _ => hcell x), Finset.sum_congr rfl (fun x _ => hface x)]
  -- Σ_K |K|⟨g'_K,q⟩ − Σ_σ |σ|⟨n̂,q⟩·gshift_σ(g') = 0（hmoment）
  have hswap : (∑ σ : Face, - S.len σ * dot (S.nrm σ) q * S.gshift σ g')
      = - ∑ K : Cell, dot (g' K) (∑ σ : Face,
          (S.eps σ K * (S.len σ * dot (S.nrm σ) q)) • (S.mid σ - S.ctr K)) := by
    have hneg' : ∀ σ : Face, - S.len σ * dot (S.nrm σ) q * S.gshift σ g'
        = - (S.len σ * dot (S.nrm σ) q * S.gshift σ g') := fun σ => by ring
    rw [Finset.sum_congr rfl (fun σ _ => hneg' σ), Finset.sum_neg_distrib]
    refine congrArg Neg.neg ?_
    simp only [S.gshift_eq_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [dot_sum_smul_right]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [hswap]
  simp only [hmoment]
  simp only [dot_smul_right]
  ring

/-- **P3 零源残差**：`r = D_h^T F̂ = 0`（仿射场、零源、相容求积；hclosed）。 -/
theorem p3_residual_zero (S : AugSys Cell Face d) (u0 : ℝ) (g0 : Fin d → ℝ)
    (Lam0 : Matrix (Fin d) (Fin d) ℝ)
    (hLam : ∀ K : Cell, ∀ v : Fin d → ℝ, S.Lam K *ᵥ v = Lam0 *ᵥ v)
    (hbd : ∀ σ : Face, S.right σ = none →
      S.bdc σ = u0 + dot g0 (S.mid σ) ∧ S.bds σ = dot g0 (S.tan σ))
    (hclosed : ∀ K : Cell, ∑ σ : Face, (S.eps σ K * S.len σ) • S.nrm σ = 0) :
    S.rOf (S.uaff u0 g0) (fun _ => g0) = 0 := by
  funext K
  rw [S.p1_r_eq_DhT_fhat]
  simp only [DhT]
  rw [Finset.sum_congr rfl (fun σ _ =>
    congrArg (fun t : ℝ => S.eps σ K * t) (S.p3_affine_flux u0 g0 Lam0 hLam hbd σ))]
  have hterm : ∀ σ : Face,
      S.eps σ K * (- S.len σ * dot (S.nrm σ) (Lam0 *ᵥ g0))
        = - (S.eps σ K * (S.len σ * dot (S.nrm σ) (Lam0 *ᵥ g0))) := fun σ => by ring
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_neg_distrib]
  have h : (∑ σ : Face, S.eps σ K * (S.len σ * dot (S.nrm σ) (Lam0 *ᵥ g0)))
      = dot (∑ σ : Face, (S.eps σ K * S.len σ) • S.nrm σ) (Lam0 *ᵥ g0) := by
    have hterm2 : ∀ σ : Face,
        S.eps σ K * (S.len σ * dot (S.nrm σ) (Lam0 *ᵥ g0))
          = (S.eps σ K * S.len σ) * dot (S.nrm σ) (Lam0 *ᵥ g0) := fun σ => by ring
    rw [Finset.sum_congr rfl (fun σ _ => hterm2 σ), dot_sum_left]
    exact Finset.sum_congr rfl fun σ _ => by rw [dot_smul_left]
  rw [h, hclosed, dot_zero_left, neg_zero, Pi.zero_apply]

/-- **P3 凝聚解唯一**：驻值点唯一 = 仿射态 `g*=g₀`（A_gg ≻ 0）。 -/
theorem p3_gstar_unique (S : AugSys Cell Face d) (u0 : ℝ) (g0 : Fin d → ℝ)
    (heta : ∀ σ : Face, 0 < S.eta σ) (hh : ∀ σ : Face, 0 < S.hdist σ)
    (hlen : ∀ σ : Face, 0 < S.len σ) (hvol : ∀ K : Cell, 0 < S.vol K)
    (hpd : ∀ K : Cell, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dot v (S.lamv K v))
    (htrace : ∀ g : Cell → Fin d → ℝ, S.Msum g ≤ mu * S.Xsum g) (hmu : mu < 1)
    (hFoc1 : ∀ g' : Cell → Fin d → ℝ,
      S.dform (S.uaff u0 g0) (fun _ => g0) 0 g' = 0)
    (gStar : Cell → Fin d → ℝ)
    (hFoc2 : ∀ g' : Cell → Fin d → ℝ,
      S.dform (S.uaff u0 g0) gStar 0 g' = 0) :
    gStar = fun _ => g0 := by
  have hΔ : ∀ Δ : Cell → Fin d → ℝ, S.Ehat0 0 Δ = 0 → Δ = 0 :=
    fun Δ => S.p2_agg_posdef Δ heta hh hlen hvol hpd (htrace Δ) hmu
  set Δ := gStar - fun _ => g0 with hΔdef
  have hkey : S.Ehat0 0 Δ = 0 := by
    have h1 := S.ehat_shift (S.uaff u0 g0) (0 : Cell → ℝ) (fun _ => g0) Δ
    have h2 := S.ehat_shift (S.uaff u0 g0) (0 : Cell → ℝ) gStar (-Δ)
    have h1' : S.Ehat (S.uaff u0 g0 + 0) ((fun _ => g0) + Δ)
        = S.Ehat (S.uaff u0 g0) (fun _ => g0)
          + S.dform (S.uaff u0 g0) (fun _ => g0) 0 Δ + S.Ehat0 0 Δ := h1
    have hsum : (fun _ : Cell => g0) + Δ = gStar := by
      rw [hΔdef]
      funext K
      simp
    rw [add_zero, hsum] at h1'
    have h2' : S.Ehat (S.uaff u0 g0 + 0) (gStar + -Δ)
        = S.Ehat (S.uaff u0 g0) gStar
          + S.dform (S.uaff u0 g0) gStar 0 (-Δ) + S.Ehat0 0 (-Δ) := h2
    have hsum2 : gStar + -Δ = fun _ => g0 := by
      rw [hΔdef]
      funext K
      simp
    rw [add_zero, hsum2] at h2'
    have hneg : S.Ehat0 0 (-Δ) = S.Ehat0 0 Δ := by
      simp only [Ehat0]
      have hc : ∀ K : Cell, S.cellE K (-Δ) = S.cellE K Δ := by
        intro K
        simp only [cellE, Pi.neg_apply, lamv_neg, dot_neg_left, dot_neg_right, neg_neg]
      have hf : ∀ σ : Face, S.faceE0 σ 0 (-Δ) = S.faceE0 σ 0 Δ := by
        intro σ
        simp only [faceE0]
        have hj : S.jump0 σ 0 (-Δ) = - S.jump0 σ 0 Δ := by
          simp only [jump0, gh_zero, Pi.zero_apply, zero_add, gshift_neg]
        have hs : S.slope0 σ (-Δ) = - S.slope0 σ Δ := S.slope0_neg σ Δ
        have hm : S.avgFlux σ (-Δ) = - S.avgFlux σ Δ := S.avgFlux_neg σ Δ
        rw [hj, hs, hm]
        exact S.faceQ_neg σ _ _ _
      rw [Finset.sum_congr rfl (fun x _ => hc x), Finset.sum_congr rfl (fun x _ => hf x)]
    rw [hFoc1 Δ] at h1'
    rw [hFoc2 (-Δ)] at h2'
    rw [add_zero] at h1'
    rw [add_zero] at h2'
    rw [hneg] at h2'
    nlinarith [h1', h2']
  have hΔ0 : Δ = 0 := hΔ Δ hkey
  rw [hΔdef] at hΔ0
  funext K
  have hK := congrFun hΔ0 K
  simp only [Pi.sub_apply, Pi.zero_apply] at hK
  exact sub_eq_zero.mp hK

/-! ## 7. P4：参数结构 -/

/-- **P4**：P1 与 P3 为恒等式，对任意正罚参数 η_σ 成立（无阈值）。 -/
theorem p4_p1_p3_no_threshold (S : AugSys Cell Face d)
    (heta : ∀ σ : Face, 0 < S.eta σ)
    (u : Cell → ℝ) (g : Cell → Fin d → ℝ) :
    S.rOf u g = S.DhT (fun σ => S.Fhat σ u g) := by
  exact S.p1_r_eq_DhT_fhat u g

/-- **P4**：P2 的阈值条件 = 离散迹不等式（`η_σ ≥ η̂·C_inv` 的实现）+ μ<1；
η̂≥1 为真实自由参数（spec 诚实标注 P4 非空），此处以 htrace 形式承载。 -/
theorem p4_p2_threshold (S : AugSys Cell Face d)
    (heta : ∀ σ : Face, 0 < S.eta σ) (hh : ∀ σ : Face, 0 < S.hdist σ)
    (hlen : ∀ σ : Face, 0 < S.len σ) (hvol : ∀ K : Cell, 0 < S.vol K)
    (hpd : ∀ K : Cell, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dot v (S.lamv K v))
    (htrace : ∀ g : Cell → Fin d → ℝ, S.Msum g ≤ mu * S.Xsum g) (hmu : mu < 1)
    (u : Cell → ℝ) (g : Cell → Fin d → ℝ) : 0 ≤ S.Ehat0 u g :=
  S.p2_ehat0_psd u g heta hh hlen hvol hpd (htrace g) hmu

end AugSys

/-! ## 8. 公理核验（仅标准三项） -/

#print axioms AugSys.p1_r_eq_DhT_fhat
#print axioms AugSys.p1_two_sided_antisym
#print axioms AugSys.p1_boundary_one_sided
#print axioms AugSys.p1_global_conservation
#print axioms AugSys.p1_envelope
#print axioms AugSys.p2_ehat0_psd
#print axioms AugSys.p2_ehat0_zero
#print axioms AugSys.p2_kerAh_eq_constants
#print axioms AugSys.p2_kerAh_dirichlet
#print axioms AugSys.p2_kerAh_eq_kerGh
#print axioms AugSys.p3_affine_flux
#print axioms AugSys.p3_affine_foc
#print axioms AugSys.p3_residual_zero
#print axioms AugSys.p3_gstar_unique
#print axioms AugSys.p4_p2_threshold

end
