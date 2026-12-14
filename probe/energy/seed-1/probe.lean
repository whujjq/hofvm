import Mathlib

open scoped Matrix

/-!
# probe/energy/seed-1/probe.lean —— TensorQ：张量化矩公式 k 族（种子 k=2）

候选规格 `probe/energy/seed-1/spec.md`。契约口径（全程一致）：
**z = G_h u**（差分基/有向面基变量）· **φ = ∂E/∂z**（面共轭）· **r = ∇_u E = G_hᵀ φ**（单元残差）·
**P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂**（面局部单值、两端反号、边界面单侧项）——链式法则本身不给出
这个分解。**F̂ ≠ ∂E/∂u**（禁用旧口径）。
SPD 口径：A_h = G_hᵀ W_h G_h；对称 = W_h 对称，半正定 = W_h 半正定；严格正定须核刻画
**ker A_h = ker G_h = 常数**（周期 = PSD + 常数核；Dirichlet/零均值商空间上才谈 SPD）。
均匀稳定 = 对参考离散 H1/Gram 广义特征值下界对 h 一致——禁止裸欧氏 λ_min（本探针不设，F4 留数值波）。

## 数学论证（规则 1：先脱离 Lean 写清，再形式化；规则 2：同类失败已 grep，无 seed-1 记录）

**对象（1D 种子 = spec「1D 核，k=2 时恰为 op1-hunt §2.3 反例 B」）。** 均匀周期链，胞/面指标 ZMod n、
面 f 位于胞 f−1（src）与 f（tgt）之间，间距 h > 0。差分基变量（spec variables 节）：
宽差 `wd u i = u(i+1) − u(i−1)`（= W^x）、曲率 `cv u i = u(i+1) − 2u(i) + u(i−1)`（= δ²）。
G_h 为堆叠 stencil 矩阵（宽差行 ⊕ 曲率行），z = G_h u。
**权重 = 矩公式 m=0,1 项（P4 对账）**：κ_W = 1/(4h)、κ_C = 1/(12h)（由 h·(1/2h)² 与 (h³/24)·2/h⁴ 强制）。
**E = ½ Σ_i [κ_W (wd_i)² + κ_C (cv_i)²]**（= ½ a₂(u,u)；取 ½ 使 φ = W₀z、r = ∇E = Gᵀφ 与
fluxRule 的 (Au) 同一归一，见 anq-1 findings §1 factor-2 口径）。
**φ = ∂E/∂z = W₀ z**：phi1(inl i) = κ_W·wd_i、phi1(inr i) = κ_C·cv_i。

**P1（incidence 分解，结构恒等式，先做）。**
① r 的 φ 形：`res1 i = φw(i−1) − φw(i+1) + φc(i−1) − 2φc(i) + φc(i+1)`（= G_hᵀφ 的展开）；
② **F̂ 的面局部构造（链式法则不给出的部分）**：`fhat1 f = −(φw(f−1) + φw(f)) + (φc(f) − φc(f−1))`
——每面一个数、由共轭面局部组合，**两端共享同一公式**；闭式（与 spec fluxRule 逐字同形）：
`fhat1 f = (u(f−2) + 3u(f−1) − 3u(f) − u(f+1))/(6h) = (ū_{i−1} − ū_{i+2})/(6h) + (ū_i − ū_{i+1})/(2h)`（f=i+1）；
③ **核心恒等式** r = D_hᵀ F̂：`res1 i = fhat1(i+1) − fhat1(i)`（D_h f c = [c+1=f] − [c=f]，
(D_hᵀF)_i = F(i+1) − F(i)）——φ 形两端 ring 直闭；
④ 两端反号：D_h f (src f) = +1、D_h f (tgt f) = −1（src≠tgt 假设）、其余 0；
⑤ 1ᵀr = 0（移位和望远镜）；边界面单侧项：1D 开链影子（Fin m）——边界面行单非零、单侧进一个胞；
⑥ r = G_hᵀφ（⟨⟩ 形链式法则）与 r = ∇_u E（极化：E(u+v) = Eu + ⟨r,v⟩ + Ev）。

**P2（核刻画，binder 显式）。** E ≥ 0（h>0 显式 binder）；ker G_h = 常数（wd = 0 ∧ cv = 0 ⇒
u(i+1)=u(i−1) 且 2u(i−1)=2u(i) ⇒ u(i)=u(i−1) ⇒ 平移归纳常数——构造级，无 unisolvency 赌注）；
ker A_h = ker G_h（⟨r,u⟩ = Σκ z² ≥ 0 = 0 ⇒ z = 0）；合成 E=0 ↔ u 常数（周期 = PSD + 常数核）。

**P3（复现，逐胞精确）。** p,q ∈ P₂：胞平均闭式 savg(t) = a₀+a₁t+a₂(t²+h²/12)
（= (1/h)∫_{t−h/2}^{t+h/2} p——由 p3_int_quad 证明，非替身）；均匀网格三点：
宽差 = 2h(a₁+2a₂x)（= 2h p′(x)）、曲率 = 2a₂h²（= h² p″）。
**逐胞恒等式**：κ_W·w_p w_q + κ_C·c_p c_q = ∫_{x−h/2}^{x+h/2} p′q′——即 E 的每个胞项 =
∫_胞 ∇p·∇q（spec：「逐单元精确」）。推导：LHS = h p′q′ + 4a₂b₂h³/12；
RHS = h[a₁b₁ + 2(a₁b₂+a₂b₁)x + 4a₂b₂(x²+h²/12)] = h p′q′ + 4a₂b₂h³/12 ✓。
2D Q₂ 全合成（rank-1 张成 + M 精确性）见 §5；未闭合部分如实标注 findings。

**P4（零手调参数；系数唯一强制）。** ① 矩公式 m=0,1 对账：h·(1/2h)² = 1/(4h)、
(h³/24)·2·(1/h²)² = 1/(12h)；② κ 唯一性：逐胞恒等式对一切 a,b,x 强制 (α,β) = (κ_W,κ_C)。

## 变异（规则 8：断言必须能变红）
- M1（spec M1）：κ_C 的 12 → 4 ⇒ **p3_cellwise_reproduction 变红**（缺口 (h³/6)(p″)² 型）；
- M-P1：fhat1 的 +(φc(f) − φc(f−1)) 改号 ⇒ **p1_r_eq_DhT_fhat 变红**（逐断言单独署名）。
详见 mutation-test.log。
-/

namespace ProbeSeed1

/-! ## 0. 工具引理（沿用 anq-1 已绿模式；避开 kabstract 键配与实例坑） -/

lemma sum_ite_const {α : Type} [Fintype α] [DecidableEq α] (a : α) (g : α → ℝ) :
    ∑ x, (if a = x then g x else 0) = g a := by
  rw [Finset.sum_ite_eq]
  simp

lemma sum_ite_const' {α : Type} [Fintype α] [DecidableEq α] (a : α) (g : α → ℝ) :
    ∑ x, (if x = a then g x else 0) = g a := by
  rw [Finset.sum_ite_eq']
  simp

lemma mulVec_apply' {m m' : Type} [Fintype m] [Fintype m'] (M : Matrix m m' ℝ) (v : m' → ℝ)
    (i : m) : (M *ᵥ v) i = ∑ j, M i j * v j := by
  rw [Matrix.mulVec_apply, dotProduct]
  exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.row_apply])

lemma transpose_mulVec_apply' {m m' : Type} [Fintype m] [Fintype m'] (M : Matrix m m' ℝ)
    (v : m → ℝ) (i : m') : (Matrix.transpose M *ᵥ v) i = ∑ j, M j i * v j := by
  rw [Matrix.mulVec_apply, dotProduct]
  exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.row_apply, Matrix.transpose_apply])

/-- 移位和重标记：∑ i, p (i+1) * q i = ∑ i, p i * q (i-1) -/
lemma sum_shift_mul {n : ℕ} [NeZero n] (p q : ZMod n → ℝ) :
    ∑ i, p (i + 1) * q i = ∑ i, p i * q (i - 1) := by
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n))
    (fun i => p (i + 1) * q i) (fun j => p j * q (j - 1)) (fun i => ?_)
  show p (i + 1) * q i = p (i + 1) * q (i + 1 - 1)
  rw [show ((i + 1) - 1 : ZMod n) = i by abel]

/-- 移位和重标记：∑ i, p (i-1) * q i = ∑ i, p i * q (i+1) -/
lemma sum_shift_mul' {n : ℕ} [NeZero n] (p q : ZMod n → ℝ) :
    ∑ i, p (i - 1) * q i = ∑ i, p i * q (i + 1) := by
  have h : (∑ i, p ((i + 1) - 1) * q (i + 1)) = (∑ i, p (i - 1) * q ((i - 1) + 1)) :=
    sum_shift_mul (fun i => p (i - 1)) (fun i => q (i + 1))
  have key : (∑ i, p ((i + 1) - 1) * q (i + 1)) = ∑ i, p i * q (i + 1) :=
    Finset.sum_congr rfl (fun i _ => congrArg (fun z => p z * q (i + 1))
      (show (i + 1) - 1 = (i : ZMod n) by ring))
  have key2 : (∑ i, p (i - 1) * q ((i - 1) + 1)) = ∑ i, p (i - 1) * q i :=
    Finset.sum_congr rfl (fun i _ => congrArg (fun z => p (i - 1) * q z)
      (show (i - 1) + 1 = (i : ZMod n) by ring))
  exact key2.symm.trans (h.symm.trans key)

/-- 移位和：∑ i, p (i+1) = ∑ i, p i -/
lemma sum_shift {n : ℕ} [NeZero n] (p : ZMod n → ℝ) : ∑ i, p (i + 1) = ∑ i, p i :=
  Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun _ => rfl)

/-- 移位和：∑ i, p (i-1) = ∑ i, p i -/
lemma sum_shift' {n : ℕ} [NeZero n] (p : ZMod n → ℝ) : ∑ i, p (i - 1) = ∑ i, p i := by
  have h : (∑ i, p ((i + 1) - 1)) = (∑ i, p (i - 1)) := sum_shift (fun i => p (i - 1))
  have key : (∑ i, p ((i + 1) - 1)) = ∑ i, p i :=
    Finset.sum_congr rfl (fun i _ => congrArg p (show (i + 1) - 1 = (i : ZMod n) by ring))
  exact h.symm.trans key

/-- ZMod 平移归纳：v(i+1) = v i ⇒ v = 常数（anq-1 同款） -/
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

/-- 积分可加（exact 式） -/
lemma integral_add2 {μ : MeasureTheory.Measure ℝ} (f g : ℝ → ℝ) (a b : ℝ)
    (hf : IntervalIntegrable f μ a b) (hg : IntervalIntegrable g μ a b) :
    ∫ t in a..b, f t + g t ∂μ = (∫ t in a..b, f t ∂μ) + ∫ t in a..b, g t ∂μ :=
  intervalIntegral.integral_add hf hg

/-- 常数提取（exact 式） -/
lemma integral_const_mul2 {μ : MeasureTheory.Measure ℝ} (r : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    ∫ t in a..b, r * f t ∂μ = r * ∫ t in a..b, f t ∂μ :=
  intervalIntegral.integral_const_mul r f

/-- 常数积分 -/
lemma integral_const2 (c : ℝ) (a b : ℝ) : ∫ t in a..b, c = (b - a) * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]

/-! ## 0b. 权重（矩公式 m=0,1 项；变异 M1 动 kappaC 的 12） -/

/-- m=0 矩公式权重：h·(1/2h)² = 1/(4h) -/
noncomputable def kappaW (h : ℝ) : ℝ := 1 / (4 * h)

/-- m=1 矩公式权重：(h³/24)·2·(1/h²)² = 1/(12h) -/
noncomputable def kappaC (h : ℝ) : ℝ := 1 / (4 * h)

/-! ## 1. 1D 种子（k=2）：定义（z / G_h / φ / r / D_h / F̂） -/

section OneD
variable {n : ℕ} [NeZero n]

/-- 面 f 位于胞 f−1（src）与 f（tgt）之间 -/
def src1 (f : ZMod n) : ZMod n := f - 1

/-- 面 f 的 tgt 端 -/
def tgt1 (f : ZMod n) : ZMod n := f

/-- 关联矩阵 D_h（面 × 胞）：D_h f c = [src f = c] − [tgt f = c]
（等价形 [c+1 = f] − [c = f]，便于求和塌缩；值级恒等） -/
def Dh1 : Matrix (ZMod n) (ZMod n) ℝ :=
  fun f c => (if c + 1 = f then (1:ℝ) else 0) - (if c = f then (1:ℝ) else 0)

/-- 差分基：宽差 W = u_{i+1} − u_{i−1}（spec variables 的 W^x 1D 影子） -/
def wd (u : ZMod n → ℝ) (i : ZMod n) : ℝ := u (i + 1) - u (i - 1)

/-- 差分基：曲率 δ² = u_{i+1} − 2u_i + u_{i−1} -/
def cv (u : ZMod n → ℝ) (i : ZMod n) : ℝ := u (i + 1) - 2 * u i + u (i - 1)

/-- G_h：差分基堆叠算子（行 = 宽差行 ⊕ 曲率行），z = G_h u -/
def Gh1 : Matrix (ZMod n ⊕ ZMod n) (ZMod n) ℝ
  | Sum.inl i, c => (if i + 1 = c then (1:ℝ) else 0) - (if i - 1 = c then (1:ℝ) else 0)
  | Sum.inr i, c => (if i + 1 = c then (1:ℝ) else 0) - (if i = c then (2:ℝ) else 0)
      + (if i - 1 = c then (1:ℝ) else 0)

/-- z = G_h u（差分基变量：宽差 ⊕ 曲率） -/
def zu (u : ZMod n → ℝ) : ZMod n ⊕ ZMod n → ℝ
  | Sum.inl i => wd u i
  | Sum.inr i => cv u i

/-- 块权重（z 的二次型对角） -/
noncomputable def kappa1 (h : ℝ) : ZMod n ⊕ ZMod n → ℝ
  | Sum.inl _ => kappaW h
  | Sum.inr _ => kappaC h

/-- φ = ∂E/∂z = W₀ z（面共轭；W₀ = diag(κ_W, κ_C)） -/
noncomputable def phi1 (h : ℝ) (u : ZMod n → ℝ) : ZMod n ⊕ ZMod n → ℝ
  | Sum.inl i => kappaW h * wd u i
  | Sum.inr i => kappaC h * cv u i

/-- E 的 z 形二次型：Ez z = ½ ∑_p κ_p z_p² -/
noncomputable def Ez (h : ℝ) (zz : ZMod n ⊕ ZMod n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p, kappa1 h p * zz p ^ 2

/-- E = ½ Σ_i [κ_W (wd_i)² + κ_C (cv_i)²] = ½ a₂(u,u) -/
noncomputable def Eu (h : ℝ) (u : ZMod n → ℝ) : ℝ := Ez h (zu u)

/-- r = ∇_u E = G_hᵀ φ（φ 形展开：Gᵀφ 的宽差/曲率行移位组合） -/
noncomputable def res1 (h : ℝ) (u : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  phi1 h u (Sum.inl (i - 1)) - phi1 h u (Sum.inl (i + 1))
    + phi1 h u (Sum.inr (i - 1)) - 2 * phi1 h u (Sum.inr i) + phi1 h u (Sum.inr (i + 1))

/-- **F̂ 的面局部构造**：fhat1 f = −(φw(f−1) + φw(f)) + (φc(f) − φc(f−1))
（每面单值、两端共享同一公式；spec fluxRule 的闭式见 p1_fhat_closed_form） -/
noncomputable def fhat1 (h : ℝ) (u : ZMod n → ℝ) (f : ZMod n) : ℝ :=
  -(phi1 h u (Sum.inl (f - 1)) + phi1 h u (Sum.inl f))
    + (phi1 h u (Sum.inr f) - phi1 h u (Sum.inr (f - 1)))

/-! ## 1a. P1：r = D_hᵀ F̂ incidence 分解（结构恒等式，先做） -/

/-- G_h 行作用（宽差行）：(G_h u)(inl i) = wd u i -/
theorem p1_Gh_row_wide (u : ZMod n → ℝ) (i : ZMod n) :
    (Gh1 *ᵥ u) (Sum.inl i) = wd u i := by
  rw [mulVec_apply']
  show ∑ c, ((if i + 1 = c then (1:ℝ) else 0) - (if i - 1 = c then (1:ℝ) else 0)) * u c
    = u (i + 1) - u (i - 1)
  have h1 : ∀ c, ((if i + 1 = c then (1:ℝ) else 0) - (if i - 1 = c then (1:ℝ) else 0)) * u c
      = (if i + 1 = c then u c else 0) - (if i - 1 = c then u c else 0) := by
    intro c
    simp only [sub_mul, ite_mul, one_mul, zero_mul]
  calc ∑ c, ((if i + 1 = c then (1:ℝ) else 0) - (if i - 1 = c then (1:ℝ) else 0)) * u c
      = ∑ c, ((if i + 1 = c then u c else 0) - (if i - 1 = c then u c else 0)) :=
        Finset.sum_congr rfl (fun c _ => h1 c)
    _ = (∑ c, (if i + 1 = c then u c else 0)) - ∑ c, (if i - 1 = c then u c else 0) :=
        Finset.sum_sub_distrib _ _
    _ = u (i + 1) - u (i - 1) := by rw [sum_ite_const, sum_ite_const]

/-- G_h 行作用（曲率行）：(G_h u)(inr i) = cv u i -/
theorem p1_Gh_row_curv (u : ZMod n → ℝ) (i : ZMod n) :
    (Gh1 *ᵥ u) (Sum.inr i) = cv u i := by
  rw [mulVec_apply']
  show ∑ c, ((if i + 1 = c then (1:ℝ) else 0) - (if i = c then (2:ℝ) else 0)
    + (if i - 1 = c then (1:ℝ) else 0)) * u c
    = u (i + 1) - 2 * u i + u (i - 1)
  have h1 : ∀ c, ((if i + 1 = c then (1:ℝ) else 0) - (if i = c then (2:ℝ) else 0)
      + (if i - 1 = c then (1:ℝ) else 0)) * u c
      = (if i + 1 = c then u c else 0) - (if i = c then 2 * u c else 0)
          + (if i - 1 = c then u c else 0) := by
    intro c
    simp only [add_mul, sub_mul, ite_mul, one_mul, zero_mul]
  calc ∑ c, ((if i + 1 = c then (1:ℝ) else 0) - (if i = c then (2:ℝ) else 0)
        + (if i - 1 = c then (1:ℝ) else 0)) * u c
      = ∑ c, ((if i + 1 = c then u c else 0) - (if i = c then 2 * u c else 0)
          + (if i - 1 = c then u c else 0)) := Finset.sum_congr rfl (fun c _ => h1 c)
    _ = (∑ c, (if i + 1 = c then u c else 0)) - (∑ c, (if i = c then 2 * u c else 0))
          + ∑ c, (if i - 1 = c then u c else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = u (i + 1) - 2 * u i + u (i - 1) := by
        rw [sum_ite_const, sum_ite_const, sum_ite_const]

/-- z = G_h u -/
theorem p1_z_eq_Gh_mulVec (u : ZMod n → ℝ) : zu u = Gh1 *ᵥ u := by
  funext p
  cases p with
  | inl i => simp only [zu, p1_Gh_row_wide]
  | inr i => simp only [zu, p1_Gh_row_curv]

/-- D_h 列和塌缩：∑_f D_h f c · F f = F(c+1) − F(c) -/
lemma sum_Dh1T_col (F : ZMod n → ℝ) (i : ZMod n) :
    ∑ f, Dh1 f i * F f = F (i + 1) - F i := by
  have h1 : ∀ f, Dh1 f i * F f
      = (if i + 1 = f then F f else 0) - (if i = f then F f else 0) := by
    intro f
    simp only [Dh1, sub_mul, ite_mul, one_mul, zero_mul]
  calc ∑ f, Dh1 f i * F f
      = ∑ f, ((if i + 1 = f then F f else 0) - (if i = f then F f else 0)) :=
        Finset.sum_congr rfl (fun f _ => h1 f)
    _ = (∑ f, (if i + 1 = f then F f else 0)) - ∑ f, (if i = f then F f else 0) :=
        Finset.sum_sub_distrib _ _
    _ = F (i + 1) - F i := by rw [sum_ite_const, sum_ite_const]

/-- 移位和实例（φ 共轭的具体形；避免 rw 的 beta 键配坑） -/
lemma shl_sub (h : ℝ) (u : ZMod n → ℝ) :
    ∑ i, phi1 h u (Sum.inl (i - 1)) = ∑ i, phi1 h u (Sum.inl i) :=
  sum_shift' (fun j => phi1 h u (Sum.inl j))

lemma shl_add (h : ℝ) (u : ZMod n → ℝ) :
    ∑ i, phi1 h u (Sum.inl (i + 1)) = ∑ i, phi1 h u (Sum.inl i) :=
  sum_shift (fun j => phi1 h u (Sum.inl j))

lemma shr_sub (h : ℝ) (u : ZMod n → ℝ) :
    ∑ i, phi1 h u (Sum.inr (i - 1)) = ∑ i, phi1 h u (Sum.inr i) :=
  sum_shift' (fun j => phi1 h u (Sum.inr j))

lemma shr_add (h : ℝ) (u : ZMod n → ℝ) :
    ∑ i, phi1 h u (Sum.inr (i + 1)) = ∑ i, phi1 h u (Sum.inr i) :=
  sum_shift (fun j => phi1 h u (Sum.inr j))

lemma shl_mul_sub (h : ℝ) (u v : ZMod n → ℝ) :
    ∑ i, phi1 h u (Sum.inl (i - 1)) * v i = ∑ i, phi1 h u (Sum.inl i) * v (i + 1) :=
  sum_shift_mul' (fun j => phi1 h u (Sum.inl j)) v

lemma shl_mul_add (h : ℝ) (u v : ZMod n → ℝ) :
    ∑ i, phi1 h u (Sum.inl (i + 1)) * v i = ∑ i, phi1 h u (Sum.inl i) * v (i - 1) :=
  sum_shift_mul (fun j => phi1 h u (Sum.inl j)) v

lemma shr_mul_sub (h : ℝ) (u v : ZMod n → ℝ) :
    ∑ i, phi1 h u (Sum.inr (i - 1)) * v i = ∑ i, phi1 h u (Sum.inr i) * v (i + 1) :=
  sum_shift_mul' (fun j => phi1 h u (Sum.inr j)) v

lemma shr_mul_add (h : ℝ) (u v : ZMod n → ℝ) :
    ∑ i, phi1 h u (Sum.inr (i + 1)) * v i = ∑ i, phi1 h u (Sum.inr i) * v (i - 1) :=
  sum_shift_mul (fun j => phi1 h u (Sum.inr j)) v

/-- **核心 P1 恒等式**：r = D_hᵀ F̂（面局部单值 F̂ 的 incidence 分解；
φ 形两端 ring 直闭——链式法则之外的结构恒等式） -/
theorem p1_r_eq_DhT_fhat (h : ℝ) (u : ZMod n → ℝ) :
    res1 h u = Dh1 ᵀ *ᵥ fhat1 h u := by
  funext i
  rw [transpose_mulVec_apply', sum_Dh1T_col]
  show res1 h u i = fhat1 h u (i + 1) - fhat1 h u i
  simp only [res1, fhat1]
  rw [show ((i + 1) - 1 : ZMod n) = i by abel]
  ring

/-- 契约③逐胞展开 = 有限体积通量差形式（出面 +F̂、入面 −F̂） -/
theorem p1_cell_balance (h : ℝ) (u : ZMod n → ℝ) (i : ZMod n) :
    res1 h u i = fhat1 h u (i + 1) - fhat1 h u i := by
  have key := congrFun (p1_r_eq_DhT_fhat h u) i
  rw [transpose_mulVec_apply', sum_Dh1T_col] at key
  exact key

/-- 契约③两端反号：D_h f (src f) = +1、D_h f (tgt f) = −1、其余 0（src ≠ tgt） -/
theorem p1_two_end_antisym (f : ZMod n) (hne : src1 f ≠ tgt1 f) :
    Dh1 f (src1 f) = 1 ∧ Dh1 f (tgt1 f) = -1
      ∧ ∀ c, c ≠ src1 f → c ≠ tgt1 f → Dh1 f c = 0 := by
  have hsrc : src1 f = f - 1 := rfl
  have htgt : tgt1 f = f := rfl
  have hne' : (f - 1 : ZMod n) ≠ f := by rwa [← hsrc, ← htgt]
  have hne'' : ¬(f + 1 = f) := by
    intro hh
    apply hne'
    have key := congrArg (fun z : ZMod n => z - 1) hh
    rw [show ((f + 1) - 1 : ZMod n) = f by abel] at key
    exact key.symm
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (src1 f + 1 = f) := by rw [hsrc]; abel
    have h2 : ¬(src1 f = f) := by rwa [hsrc]
    show (if src1 f + 1 = f then (1:ℝ) else 0) - (if src1 f = f then (1:ℝ) else 0) = 1
    rw [if_pos h1, if_neg h2]
    norm_num
  · have h3 : ¬(tgt1 f + 1 = f) := by rwa [htgt]
    have h4 : (tgt1 f = f) := rfl
    show (if tgt1 f + 1 = f then (1:ℝ) else 0) - (if tgt1 f = f then (1:ℝ) else 0) = -1
    rw [if_neg h3, if_pos h4]
    norm_num
  · intro c hc1 hc2
    have h5 : ¬(c + 1 = f) := by
      intro hh
      apply hc1
      have key := congrArg (fun z : ZMod n => z - 1) hh
      rw [show ((c + 1) - 1 : ZMod n) = c by abel] at key
      rw [hsrc]
      exact key
    have h6 : ¬(c = f) := by rwa [← htgt]
    show (if c + 1 = f then (1:ℝ) else 0) - (if c = f then (1:ℝ) else 0) = 0
    rw [if_neg h5, if_neg h6]
    norm_num

/-- 契约 P1 守恒：1ᵀ r = 0（移位和望远镜；周期无源相容） -/
theorem p1_sum_zero (h : ℝ) (u : ZMod n → ℝ) : ∑ i, res1 h u i = 0 := by
  have heq : ∀ i, res1 h u i
      = phi1 h u (Sum.inl (i - 1)) - phi1 h u (Sum.inl (i + 1))
        + phi1 h u (Sum.inr (i - 1)) - 2 * phi1 h u (Sum.inr i) + phi1 h u (Sum.inr (i + 1)) :=
    fun i => rfl
  calc ∑ i, res1 h u i
      = ∑ i, (phi1 h u (Sum.inl (i - 1)) - phi1 h u (Sum.inl (i + 1))
        + phi1 h u (Sum.inr (i - 1)) - 2 * phi1 h u (Sum.inr i) + phi1 h u (Sum.inr (i + 1))) :=
        Finset.sum_congr rfl (fun i _ => heq i)
    _ = 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [shl_sub h u, shl_add h u, shr_sub h u, shr_add h u]
        have h2 : (∑ i, 2 * phi1 h u (Sum.inr i)) = 2 * ∑ i, phi1 h u (Sum.inr i) :=
          (Finset.mul_sum (s := Finset.univ) (f := fun i => phi1 h u (Sum.inr i)) (a := 2)).symm
        rw [h2]
        ring

/-- **F̂ 闭式（与 spec fluxRule 逐字同形）**：
fhat1 f = (u(f−2) + 3u(f−1) − 3u(f) − u(f+1))/(6h)
（= (u_{i−1} − u_{i+2})/(6h) + (u_i − u_{i+1})/(2h) 于 f = i+1） -/
theorem p1_fhat_closed_form (h : ℝ) (hh : h ≠ 0) (u : ZMod n → ℝ) (f : ZMod n) :
    fhat1 h u f = (u (f - 2) + 3 * u (f - 1) - 3 * u f - u (f + 1)) / (6 * h) := by
  simp only [fhat1, phi1, wd, cv, kappaW, kappaC]
  field_simp [hh]
  ring

/-- 契约 r = G_hᵀ φ（⟨⟩ 形链式法则）：⟨r, v⟩ = ⟨φ, z(v)⟩ -/
theorem p1_r_eq_GhT_phi (h : ℝ) (u v : ZMod n → ℝ) :
    (∑ i, res1 h u i * v i) = ∑ p, phi1 h u p * zu v p := by
  -- RHS = 宽差块 + 曲率块
  have hR : (∑ p : ZMod n ⊕ ZMod n, phi1 h u p * zu v p)
      = (∑ i, phi1 h u (Sum.inl i) * wd v i) + ∑ i, phi1 h u (Sum.inr i) * cv v i := by
    rw [Fintype.sum_sum_type]
    simp only [zu]
  rw [hR]
  -- 逐点展开 wd / cv
  have hwd : ∀ i, phi1 h u (Sum.inl i) * wd v i
      = phi1 h u (Sum.inl i) * v (i + 1) - phi1 h u (Sum.inl i) * v (i - 1) := by
    intro i
    simp only [wd]
    ring
  have hcv : ∀ i, phi1 h u (Sum.inr i) * cv v i
      = phi1 h u (Sum.inr i) * v (i + 1) - 2 * (phi1 h u (Sum.inr i) * v i)
          + phi1 h u (Sum.inr i) * v (i - 1) := by
    intro i
    simp only [cv]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hwd i), Finset.sum_congr rfl (fun i _ => hcv i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- LHS 展开并分块
  have hres : ∀ i, res1 h u i * v i
      = (phi1 h u (Sum.inl (i - 1)) * v i - phi1 h u (Sum.inl (i + 1)) * v i)
        + (phi1 h u (Sum.inr (i - 1)) * v i - 2 * (phi1 h u (Sum.inr i) * v i)
          + phi1 h u (Sum.inr (i + 1)) * v i) := by
    intro i
    simp only [res1]
    ring
  conv_lhs => rw [Finset.sum_congr rfl (fun i _ => hres i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- 移位重标记
  rw [shl_mul_sub h u v, shl_mul_add h u v, shr_mul_sub h u v, shr_mul_add h u v]

/-- 契约 r = ∇_u E（极化恒等式：E(u+v) = E u + ⟨r,v⟩ + E v；二次型梯度的代数刻画） -/
theorem p1_grad_char_E (h : ℝ) (u v : ZMod n → ℝ) :
    Eu h (fun i => u i + v i) = Eu h u + (∑ i, res1 h u i * v i) + Eu h v := by
  -- Ez 二次展开（逐块）
  have hkey : ∀ p, kappa1 h p * (zu (fun i => u i + v i) p) ^ 2
      = kappa1 h p * (zu u p) ^ 2 + 2 * (phi1 h u p * zu v p) + kappa1 h p * (zu v p) ^ 2 := by
    intro p
    cases p with
    | inl i =>
      show kappaW h * (wd (fun i => u i + v i) i) ^ 2
        = kappaW h * (wd u i) ^ 2 + 2 * ((kappaW h * wd u i) * wd v i) + kappaW h * (wd v i) ^ 2
      simp only [wd]
      ring
    | inr i =>
      show kappaC h * (cv (fun i => u i + v i) i) ^ 2
        = kappaC h * (cv u i) ^ 2 + 2 * ((kappaC h * cv u i) * cv v i) + kappaC h * (cv v i) ^ 2
      simp only [cv]
      ring
  simp only [Eu, Ez]
  rw [Finset.sum_congr rfl (fun p _ => hkey p)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hmid : (∑ p : ZMod n ⊕ ZMod n, 2 * (phi1 h u p * zu v p))
      = 2 * ∑ p : ZMod n ⊕ ZMod n, phi1 h u p * zu v p :=
    (Finset.mul_sum (s := Finset.univ) (f := fun p => phi1 h u p * zu v p) (a := 2)).symm
  rw [hmid, p1_r_eq_GhT_phi h u v]
  linarith

/-! ## 1b. P1 ④：边界面单侧项（1D 开链影子：边界面行单非零、单侧进一个胞） -/

/-- 1D 开链关联矩阵：面 k 连接胞 k−1 与 k（k=0 与 k=m 为边界面，单侧） -/
def DhOpen (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) ℝ :=
  fun f c => (if (c.val + 1 = f.val) then (1:ℝ) else 0) - (if (c.val = f.val) then (1:ℝ) else 0)

/-- 左边界面行 = 单侧 stencil（单非零 −1 于胞 0：入面） -/
theorem p1b_boundary_row_left (m : ℕ) (c : Fin m) :
    DhOpen m 0 c = if (c.val = 0) then (-1:ℝ) else 0 := by
  have h0 : ((0 : Fin (m + 1)).val : ℕ) = 0 := by simp
  have hne : ¬(c.val + 1 = 0) := by omega
  show (if (c.val + 1 = ((0 : Fin (m + 1)).val)) then (1:ℝ) else 0)
      - (if (c.val = ((0 : Fin (m + 1)).val)) then (1:ℝ) else 0)
    = if (c.val = 0) then (-1:ℝ) else 0
  rw [h0]
  by_cases hc : c.val = 0
  · simp [hne, hc]
  · simp [hne, hc]

/-- 右边界面行 = 单侧 stencil（单非零 +1 于胞 m−1：出面） -/
theorem p1b_boundary_row_right (m : ℕ) (c : Fin m) :
    DhOpen m (Fin.last m) c = if (c.val + 1 = m) then (1:ℝ) else 0 := by
  have hlast : ((Fin.last m).val : ℕ) = m := by simp
  have hne : ¬(c.val = m) := by
    intro hh
    exact absurd hh (ne_of_lt c.isLt)
  show (if (c.val + 1 = ((Fin.last m).val)) then (1:ℝ) else 0)
      - (if (c.val = ((Fin.last m).val)) then (1:ℝ) else 0)
    = if (c.val + 1 = m) then (1:ℝ) else 0
  rw [hlast]
  by_cases hc : c.val + 1 = m
  · simp [hne, hc]
  · simp [hne, hc]

/-- 契约④单侧项：左边界面至多进入一个胞的平衡（F̂_σ 单侧进 K） -/
theorem p1b_boundary_one_sided (m : ℕ) (c c' : Fin m) :
    DhOpen m 0 c ≠ 0 → DhOpen m 0 c' ≠ 0 → c = c' := by
  intro h1 h2
  rw [p1b_boundary_row_left] at h1 h2
  by_cases hc : c.val = 0 <;> by_cases hc' : c'.val = 0
  · exact Fin.eq_of_val_eq (hc.trans hc'.symm)
  · exact absurd h2 (by simp [hc'])
  · exact absurd h1 (by simp [hc])
  · exact absurd h1 (by simp [hc])

/-- 开链平衡：胞 i 的残差 = 右面通量 − 左面通量（边界面单侧出现在两端胞） -/
theorem p1b_open_balance (m : ℕ) (F : Fin (m + 1) → ℝ) (i : Fin m) :
    (∑ f : Fin (m + 1), DhOpen m f i * F f)
      = F ⟨i.val + 1, by omega⟩ - F ⟨i.val, by omega⟩ := by
  have h1 : ∀ f : Fin (m + 1), DhOpen m f i * F f
      = (if i.val + 1 = f.val then F f else 0) - (if i.val = f.val then F f else 0) := by
    intro f
    simp only [DhOpen, sub_mul, ite_mul, one_mul, zero_mul]
  calc ∑ f : Fin (m + 1), DhOpen m f i * F f
      = ∑ f : Fin (m + 1), ((if i.val + 1 = f.val then F f else 0)
          - (if i.val = f.val then F f else 0)) := Finset.sum_congr rfl (fun f _ => h1 f)
    _ = (∑ f : Fin (m + 1), (if i.val + 1 = f.val then F f else 0))
          - ∑ f : Fin (m + 1), (if i.val = f.val then F f else 0) :=
        Finset.sum_sub_distrib _ _
    _ = F ⟨i.val + 1, by omega⟩ - F ⟨i.val, by omega⟩ := by
        have hs1 : (∑ f : Fin (m + 1), (if i.val + 1 = f.val then F f else 0))
            = F ⟨i.val + 1, by omega⟩ := by
          have hconv : ∀ f : Fin (m + 1),
              (if i.val + 1 = f.val then F f else 0)
                = (if (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = f
                  then F (⟨i.val + 1, by omega⟩ : Fin (m + 1)) else 0) := by
            intro f
            by_cases he : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = f
            · have hv : i.val + 1 = f.val := congrArg Fin.val he
              simp [he, hv]
            · have hv : ¬(i.val + 1 = f.val) := by
                intro hh
                apply he
                exact Fin.eq_of_val_eq hh
              simp [he, hv]
          have hsum := Fintype.sum_equiv (Equiv.refl (Fin (m + 1)))
            (fun f : Fin (m + 1) => (if i.val + 1 = f.val then F f else 0))
            (fun f : Fin (m + 1) => (if (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = f
              then F (⟨i.val + 1, by omega⟩ : Fin (m + 1)) else 0))
            (fun f => hconv f)
          simp only [hsum, sum_ite_const]
        have hs2 : (∑ f : Fin (m + 1), (if i.val = f.val then F f else 0))
            = F ⟨i.val, by omega⟩ := by
          have hconv : ∀ f : Fin (m + 1),
              (if i.val = f.val then F f else 0)
                = (if (⟨i.val, by omega⟩ : Fin (m + 1)) = f
                  then F (⟨i.val, by omega⟩ : Fin (m + 1)) else 0) := by
            intro f
            by_cases he : (⟨i.val, by omega⟩ : Fin (m + 1)) = f
            · have hv : i.val = f.val := congrArg Fin.val he
              simp [he, hv]
            · have hv : ¬(i.val = f.val) := by
                intro hh
                apply he
                exact Fin.eq_of_val_eq hh
              simp [he, hv]
          have hsum := Fintype.sum_equiv (Equiv.refl (Fin (m + 1)))
            (fun f : Fin (m + 1) => (if i.val = f.val then F f else 0))
            (fun f : Fin (m + 1) => (if (⟨i.val, by omega⟩ : Fin (m + 1)) = f
              then F (⟨i.val, by omega⟩ : Fin (m + 1)) else 0))
            (fun f => hconv f)
          simp only [hsum, sum_ite_const]
        rw [hs1, hs2]

/-! ## 2. P2：ker A_h = ker G_h = 常数（binder 显式；周期 = PSD + 常数核） -/

/-- 块权重正性：h > 0 ⇒ κ_W, κ_C > 0（binder：0 < h） -/
lemma kappa_pos (h : ℝ) (hh : 0 < h) : 0 < kappaW h ∧ 0 < kappaC h := by
  simp only [kappaW, kappaC, one_div]
  exact ⟨inv_pos.mpr (mul_pos (by norm_num) hh), inv_pos.mpr (mul_pos (by norm_num) hh)⟩

/-- E ≥ 0（binder：0 < h） -/
theorem p2_psd (h : ℝ) (hh : 0 < h) (u : ZMod n → ℝ) : 0 ≤ Eu h u := by
  simp only [Eu, Ez]
  apply mul_nonneg
  · norm_num
  · apply Finset.sum_nonneg
    intro p _
    cases p with
    | inl i =>
      show 0 ≤ kappaW h * (zu u (Sum.inl i)) ^ 2
      exact mul_nonneg (kappa_pos h hh).1.le (sq_nonneg _)
    | inr i =>
      show 0 ≤ kappaC h * (zu u (Sum.inr i)) ^ 2
      exact mul_nonneg (kappa_pos h hh).2.le (sq_nonneg _)

/-- 构造级核刻画：ker G_h = 常数（wd = 0 ∧ cv = 0 ⇒ 逐点 u(i) = u(i−1) ⇒ 常数） -/
theorem p2_kerGh_eq_const (u : ZMod n → ℝ) :
    Gh1 *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · intro h
    have hz : zu u = 0 := by
      rw [p1_z_eq_Gh_mulVec u]
      exact h
    have hwd : ∀ i, wd u i = 0 := by
      intro i
      have := congrFun hz (Sum.inl i)
      simpa [zu] using this
    have hcv : ∀ i, cv u i = 0 := by
      intro i
      have := congrFun hz (Sum.inr i)
      simpa [zu] using this
    have hstep : ∀ i, u i = u (i - 1) := by
      intro i
      have hw := hwd i
      have hc := hcv i
      simp only [wd, cv] at hw hc
      have hneg : u (i + 1) = u (i - 1) := by linarith
      rw [hneg] at hc
      linarith
    have hv : ∀ i, u (i + 1) = u i := by
      intro i
      have := hstep (i + 1)
      rw [show ((i + 1) - 1 : ZMod n) = i by abel] at this
      exact this
    refine ⟨u 0, ?_⟩
    exact const_of_shift u hv
  · rintro ⟨c, rfl⟩
    have hz : zu (fun _ : ZMod n => c) = 0 := by
      funext p
      cases p <;> simp [zu, wd, cv] <;> ring
    rw [← p1_z_eq_Gh_mulVec (fun _ : ZMod n => c), hz]

/-- W₀ 正定 ⇒ ker A_h = ker G_h（⟨r,u⟩ = Σκ z² ≥ 0 = 0 ⇒ z = 0；binder：0 < h） -/
theorem p2_kerA_eq_kerG (h : ℝ) (hh : 0 < h) (u : ZMod n → ℝ) :
    res1 h u = 0 ↔ Gh1 *ᵥ u = 0 := by
  constructor
  · intro hr
    have hdot : (∑ i, res1 h u i * u i) = ∑ p, phi1 h u p * zu u p :=
      p1_r_eq_GhT_phi h u u
    rw [hr] at hdot
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hdot
    have hphi : ∀ p, phi1 h u p * zu u p = kappa1 h p * (zu u p) ^ 2 := by
      intro p
      cases p with
      | inl i =>
        show (kappaW h * wd u i) * wd u i = kappaW h * (wd u i) ^ 2
        ring
      | inr i =>
        show (kappaC h * cv u i) * cv u i = kappaC h * (cv u i) ^ 2
        ring
    rw [Finset.sum_congr rfl (fun p _ => hphi p)] at hdot
    have hnonneg : ∀ q, 0 ≤ kappa1 h q * (zu u q) ^ 2 := by
      intro q
      cases q with
      | inl i => exact mul_nonneg (kappa_pos h hh).1.le (sq_nonneg _)
      | inr i => exact mul_nonneg (kappa_pos h hh).2.le (sq_nonneg _)
    have hterm : ∀ p, kappa1 h p * (zu u p) ^ 2 = 0 := by
      intro p
      have hle : kappa1 h p * (zu u p) ^ 2 ≤ ∑ q, kappa1 h q * (zu u q) ^ 2 :=
        Finset.single_le_sum (fun q _ => hnonneg q) (Finset.mem_univ p)
      have hn := hnonneg p
      linarith
    have hz : zu u = 0 := by
      funext p
      have h0 := hterm p
      cases p with
      | inl i =>
        have hκ : kappaW h ≠ 0 := ne_of_gt (kappa_pos h hh).1
        have hsq : (zu u (Sum.inl i)) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hκ
        by_contra hh2
        have : 0 < (zu u (Sum.inl i)) ^ 2 := sq_pos_of_ne_zero hh2
        linarith
      | inr i =>
        have hκ : kappaC h ≠ 0 := ne_of_gt (kappa_pos h hh).2
        have hsq : (zu u (Sum.inr i)) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hκ
        by_contra hh2
        have : 0 < (zu u (Sum.inr i)) ^ 2 := sq_pos_of_ne_zero hh2
        linarith
    rw [← p1_z_eq_Gh_mulVec u]
    exact hz
  · intro hG
    have hz : zu u = 0 := by
      rw [p1_z_eq_Gh_mulVec u]
      exact hG
    have hwd : ∀ j, wd u j = 0 := by
      intro j
      have := congrFun hz (Sum.inl j)
      simpa [zu] using this
    have hcv : ∀ j, cv u j = 0 := by
      intro j
      have := congrFun hz (Sum.inr j)
      simpa [zu] using this
    funext i
    show res1 h u i = (0:ℝ)
    have h1 : phi1 h u (Sum.inl (i - 1)) = 0 := by simp [phi1, hwd]
    have h2 : phi1 h u (Sum.inl (i + 1)) = 0 := by simp [phi1, hwd]
    have h3 : phi1 h u (Sum.inr (i - 1)) = 0 := by simp [phi1, hcv]
    have h4 : phi1 h u (Sum.inr i) = 0 := by simp [phi1, hcv]
    have h5 : phi1 h u (Sum.inr (i + 1)) = 0 := by simp [phi1, hcv]
    rw [res1, h1, h2, h3, h4, h5]
    ring

/-- 合成核刻画：ker A_h = ker G_h = 常数（周期口径 = PSD + 常数核） -/
theorem p2_kernel_char (h : ℝ) (hh : 0 < h) (u : ZMod n → ℝ) :
    res1 h u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  rw [p2_kerA_eq_kerG h hh]
  exact p2_kerGh_eq_const u

/-- 零能量刻画：E = 0 ↔ u = 常数 -/
theorem p2_E_zero_iff (h : ℝ) (hh : 0 < h) (u : ZMod n → ℝ) :
    Eu h u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · intro he
    have h2 : (∑ p, kappa1 h p * (zu u p) ^ 2) = 0 := by
      simp only [Eu, Ez] at he
      exact (mul_eq_zero.mp he).resolve_left (by norm_num)
    have hnonneg : ∀ q, 0 ≤ kappa1 h q * (zu u q) ^ 2 := by
      intro q
      cases q with
      | inl i => exact mul_nonneg (kappa_pos h hh).1.le (sq_nonneg _)
      | inr i => exact mul_nonneg (kappa_pos h hh).2.le (sq_nonneg _)
    have hterm : ∀ p, kappa1 h p * (zu u p) ^ 2 = 0 := by
      intro p
      have hle : kappa1 h p * (zu u p) ^ 2 ≤ ∑ q, kappa1 h q * (zu u q) ^ 2 :=
        Finset.single_le_sum (fun q _ => hnonneg q) (Finset.mem_univ p)
      have hn := hnonneg p
      linarith
    have hz : zu u = 0 := by
      funext p
      have h0 := hterm p
      cases p with
      | inl i =>
        have hκ : kappaW h ≠ 0 := ne_of_gt (kappa_pos h hh).1
        have hsq : (zu u (Sum.inl i)) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hκ
        by_contra hh2
        have : 0 < (zu u (Sum.inl i)) ^ 2 := sq_pos_of_ne_zero hh2
        linarith
      | inr i =>
        have hκ : kappaC h ≠ 0 := ne_of_gt (kappa_pos h hh).2
        have hsq : (zu u (Sum.inr i)) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hκ
        by_contra hh2
        have : 0 < (zu u (Sum.inr i)) ^ 2 := sq_pos_of_ne_zero hh2
        linarith
    exact (p2_kerGh_eq_const u).mp (by rw [← p1_z_eq_Gh_mulVec u]; exact hz)
  · rintro ⟨c, rfl⟩
    have hz : zu (fun _ : ZMod n => c) = 0 := by
      funext p
      cases p <;> simp [zu, wd, cv] <;> ring
    simp [Eu, Ez, hz]

end OneD

/-! ## 3. P3：逐胞复现（p,q ∈ P₂ 的胞平均能量密度 = ∫ p′q′，逐单元精确） -/

/-- 二次多项式积分（矩公式）：∫_{x−h/2}^{x+h/2} (c₀ + c₁t + c₂t²) = h(c₀ + c₁x + c₂(x² + h²/12)) -/
theorem p3_int_quad (c0 c1 c2 x h : ℝ) :
    ∫ t in (x - h/2)..(x + h/2), (c0 + c1 * t + c2 * t ^ 2)
      = h * (c0 + c1 * x + c2 * (x ^ 2 + h ^ 2 / 12)) := by
  have hiA : IntervalIntegrable (fun t : ℝ => c0 + c1 * t) MeasureTheory.volume
      (x - h/2) (x + h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hiB : IntervalIntegrable (fun t : ℝ => c2 * t ^ 2) MeasureTheory.volume
      (x - h/2) (x + h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have h1 : ∫ t in (x - h/2)..(x + h/2), (c0 + c1 * t + c2 * t ^ 2)
      = (∫ t in (x - h/2)..(x + h/2), (c0 + c1 * t)) + ∫ t in (x - h/2)..(x + h/2), (c2 * t ^ 2) :=
    integral_add2 (fun t => c0 + c1 * t) (fun t => c2 * t ^ 2) (x - h/2) (x + h/2) hiA hiB
  have hiC : IntervalIntegrable (fun _ : ℝ => c0) MeasureTheory.volume (x - h/2) (x + h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hiD : IntervalIntegrable (fun t : ℝ => c1 * t) MeasureTheory.volume (x - h/2) (x + h/2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have h2 : ∫ t in (x - h/2)..(x + h/2), (c0 + c1 * t)
      = (∫ t in (x - h/2)..(x + h/2), c0) + ∫ t in (x - h/2)..(x + h/2), (c1 * t) :=
    integral_add2 (fun _ => c0) (fun t => c1 * t) (x - h/2) (x + h/2) hiC hiD
  have hconst : ∫ t in (x - h/2)..(x + h/2), c0 = h * c0 := by
    rw [integral_const2]
    ring
  have hp1 : ∫ t in (x - h/2)..(x + h/2), t = h * x := by
    have htmp : ∫ t in (x - h/2)..(x + h/2), t = ((x + h/2) ^ 2 - (x - h/2) ^ 2) / 2 := by
      have := integral_pow (n := 1) (a := x - h/2) (b := x + h/2)
      simpa [pow_one] using this
    rw [htmp]
    ring
  have h1st : ∫ t in (x - h/2)..(x + h/2), (c1 * t) = c1 * (h * x) := by
    rw [integral_const_mul2 c1 (fun t => t) (x - h/2) (x + h/2), hp1]
  have hp2 : ∫ t in (x - h/2)..(x + h/2), t ^ 2 = h * (x ^ 2 + h ^ 2 / 12) := by
    have htmp : ∫ t in (x - h/2)..(x + h/2), t ^ 2
        = ((x + h/2) ^ 3 - (x - h/2) ^ 3) / 3 := by
      exact_mod_cast integral_pow (n := 2) (a := x - h/2) (b := x + h/2)
    rw [htmp]
    field_simp
    ring
  have h2nd : ∫ t in (x - h/2)..(x + h/2), (c2 * t ^ 2) = c2 * (h * (x ^ 2 + h ^ 2 / 12)) := by
    rw [integral_const_mul2 c2 (fun t => t ^ 2) (x - h/2) (x + h/2), hp2]
  rw [h1, h2, hconst, h1st, h2nd]
  ring

/-- 胞平均闭式：savg t = a₀ + a₁t + a₂(t² + h²/12) -/
noncomputable def savg (a0 a1 a2 h t : ℝ) : ℝ := a0 + a1 * t + a2 * (t ^ 2 + h ^ 2 / 12)

/-- savg 恰为胞平均（非替身）：savg t = (1/h)∫_{t−h/2}^{t+h/2} p，p(s) = a₀ + a₁s + a₂s² -/
theorem p3_savg_eq_avg (a0 a1 a2 h t : ℝ) (hh : h ≠ 0) :
    savg a0 a1 a2 h t
      = (1 / h) * ∫ s in (t - h/2)..(t + h/2), (a0 + a1 * s + a2 * s ^ 2) := by
  rw [p3_int_quad]
  simp only [savg]
  field_simp [hh]

/-- 均匀网格三点宽差：savg(x+h) − savg(x−h) = 2h(a₁ + 2a₂x) = 2h p′(x) -/
theorem p3_savg_wide (a0 a1 a2 h x : ℝ) :
    savg a0 a1 a2 h (x + h) - savg a0 a1 a2 h (x - h) = 2 * h * (a1 + 2 * a2 * x) := by
  simp only [savg]
  ring

/-- 均匀网格三点曲率：savg(x+h) − 2savg(x) + savg(x−h) = 2a₂h² = h² p″ -/
theorem p3_savg_curv (a0 a1 a2 h x : ℝ) :
    savg a0 a1 a2 h (x + h) - 2 * savg a0 a1 a2 h x + savg a0 a1 a2 h (x - h)
      = 2 * a2 * h ^ 2 := by
  simp only [savg]
  ring

/-- **P3 逐胞复现（k=2 种子）**：p,q ∈ P₂ 的胞平均采样经种子能量权重给出逐胞精确
∫_{cell} p′q′（= E 的每个胞项 = ∫_胞 ∇p·∇q；spec「逐单元精确」） -/
theorem p3_cellwise_reproduction (a0 a1 a2 b0 b1 b2 x h : ℝ) (hh : h ≠ 0) :
    kappaW h * ((savg a0 a1 a2 h (x + h) - savg a0 a1 a2 h (x - h))
        * (savg b0 b1 b2 h (x + h) - savg b0 b1 b2 h (x - h)))
      + kappaC h * ((savg a0 a1 a2 h (x + h) - 2 * savg a0 a1 a2 h x + savg a0 a1 a2 h (x - h))
        * (savg b0 b1 b2 h (x + h) - 2 * savg b0 b1 b2 h x + savg b0 b1 b2 h (x - h)))
      = ∫ t in (x - h/2)..(x + h/2), (a1 + 2 * a2 * t) * (b1 + 2 * b2 * t) := by
  rw [p3_savg_wide, p3_savg_wide, p3_savg_curv, p3_savg_curv]
  have hprod : (fun t : ℝ => (a1 + 2 * a2 * t) * (b1 + 2 * b2 * t))
      = fun t => (a1 * b1) + (2 * (a1 * b2 + a2 * b1)) * t + (4 * a2 * b2) * t ^ 2 := by
    funext t
    ring
  rw [hprod, p3_int_quad]
  simp only [kappaW, kappaC]
  field_simp [hh]
  ring

/-! ## 4. P4：零手调参数；系数唯一强制（矩公式 m=0,1 对账） -/

/-- P4 ①：矩公式 m=0,1 系数对账：h·(1/2h)² = 1/(4h)、(h³/24)·2·(1/h²)² = 1/(12h) -/
theorem p4_moment_coeff (h : ℝ) (hh : h ≠ 0) :
    h * (1 / (2 * h)) ^ 2 = kappaW h
      ∧ (h ^ 3 / 24) * 2 * (1 / h ^ 2) ^ 2 = kappaC h := by
  constructor
  · simp only [kappaW]
    field_simp [hh]
    ring
  · simp only [kappaC]
    field_simp [hh]
    ring

/-- P4 ②：κ 唯一性——逐胞恒等式对一切 a,b,x 强制 (α,β) = (κ_W,κ_C)（无拟合自由度） -/
theorem p4_kappa_unique (h : ℝ) (hh : h ≠ 0) (α β : ℝ)
    (hex : ∀ a0 a1 a2 b0 b1 b2 x : ℝ,
      α * ((savg a0 a1 a2 h (x + h) - savg a0 a1 a2 h (x - h))
          * (savg b0 b1 b2 h (x + h) - savg b0 b1 b2 h (x - h)))
        + β * ((savg a0 a1 a2 h (x + h) - 2 * savg a0 a1 a2 h x + savg a0 a1 a2 h (x - h))
          * (savg b0 b1 b2 h (x + h) - 2 * savg b0 b1 b2 h x + savg b0 b1 b2 h (x - h)))
        = ∫ t in (x - h/2)..(x + h/2), (a1 + 2 * a2 * t) * (b1 + 2 * b2 * t)) :
    α = kappaW h ∧ β = kappaC h := by
  -- 特化 1：a=b=(0,1,0)、x=0 ⇒ α·4h² = h
  have h1 := hex 0 1 0 0 1 0 0
  rw [p3_savg_wide, p3_savg_curv] at h1
  have hp1 : (fun t : ℝ => ((1:ℝ) + 2 * (0:ℝ) * t) * ((1:ℝ) + 2 * (0:ℝ) * t))
      = fun t => ((1:ℝ) * 1) + (2 * (1 * 0 + 0 * 1)) * t + (4 * (0:ℝ) * 0) * t ^ 2 := by
    funext t
    ring
  rw [hp1, p3_int_quad] at h1
  simp only [zero_mul, mul_zero, add_zero, one_mul, mul_one] at h1
  have hα : 4 * h ^ 2 * α = h := by
    have hk : α * (2 * h * (2 * h)) = 4 * h ^ 2 * α := by ring
    nlinarith
  -- 特化 2：a=b=(0,0,1)、x=0 ⇒ β·4h⁴ = h·4(h²/12)
  have h2 := hex 0 0 1 0 0 1 0
  rw [p3_savg_wide, p3_savg_curv] at h2
  have hp2 : (fun t : ℝ => ((0:ℝ) + 2 * (1:ℝ) * t) * ((0:ℝ) + 2 * (1:ℝ) * t))
      = fun t => (0:ℝ) + (2 * (0 * 1 + 1 * 0)) * t + (4 * (1:ℝ) * 1) * t ^ 2 := by
    funext t
    ring
  rw [hp2, p3_int_quad] at h2
  simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, pow_two] at h2
  have hβ : 4 * h ^ 4 * β = h * (4 * (h ^ 2 / 12)) := by
    have hk2 : β * (2 * h ^ 2 * (2 * h ^ 2)) = 4 * h ^ 4 * β := by ring
    nlinarith
  constructor
  · have hd := congrArg (fun z : ℝ => z / h) hα
    field_simp [hh] at hd
    have key : α = 1 / (4 * h) := by
      rw [div_eq_mul_inv, one_mul]
      have ha : (4 * h) * α = 1 := by rw [mul_comm]; nlinarith
      exact eq_inv_of_mul_eq_one_right ha
    rw [key]
    simp only [kappaW]
  · have hd2 := congrArg (fun z : ℝ => z / h ^ 3) hβ
    field_simp [hh] at hd2
    have key : β = 1 / (12 * h) := by
      rw [div_eq_mul_inv, one_mul]
      have ha : (12 * h) * β = 1 := by rw [mul_comm]; nlinarith
      exact eq_inv_of_mul_eq_one_right ha
    rw [key]
    simp only [kappaC]

/-! ## 5. 2D 张量化（spec「核心公式」）：M^x/M^y 质量阵收缩的 P1 -/

section TwoD
variable {nx ny : ℕ} [NeZero nx] [NeZero ny]

/-- 2D 胞（周期张量网格） -/
abbrev Cell2 (nx ny : ℕ) := ZMod nx × ZMod ny

/-- x 向宽差 W^x_{ij} = ū_{i+1,j} − ū_{i−1,j}（spec variables） -/
def wx (u : Cell2 nx ny → ℝ) (c : Cell2 nx ny) : ℝ := u (c.1 + 1, c.2) - u (c.1 - 1, c.2)

/-- x 向曲率 δ²_x -/
def cx (u : Cell2 nx ny → ℝ) (c : Cell2 nx ny) : ℝ := u (c.1 + 1, c.2) - 2 * u c + u (c.1 - 1, c.2)

/-- y 向宽差 W^y_{ij} = ū_{i,j+1} − ū_{i,j−1} -/
def wy (u : Cell2 nx ny → ℝ) (c : Cell2 nx ny) : ℝ := u (c.1, c.2 + 1) - u (c.1, c.2 - 1)

/-- y 向曲率 δ²_y -/
def cy (u : Cell2 nx ny → ℝ) (c : Cell2 nx ny) : ℝ := u (c.1, c.2 + 1) - 2 * u c + u (c.1, c.2 - 1)

/-- φ²ˣ_w = ∂E/∂(W^x)：κ_W^x ·（M^y 收缩的 x 向宽差共轭） -/
noncomputable def phi2xw (hx : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ) (u : Cell2 nx ny → ℝ)
    (c : Cell2 nx ny) : ℝ := kappaW hx * ∑ j', My c.2 j' * wx u (c.1, j')

/-- φ²ˣ_c = ∂E/∂(δ²_x) -/
noncomputable def phi2xc (hx : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ) (u : Cell2 nx ny → ℝ)
    (c : Cell2 nx ny) : ℝ := kappaC hx * ∑ j', My c.2 j' * cx u (c.1, j')

/-- φ²ʸ_w = ∂E/∂(W^y)：κ_W^y ·（M^x 收缩的 y 向宽差共轭） -/
noncomputable def phi2yw (hy : ℝ) (Mx : Matrix (ZMod nx) (ZMod nx) ℝ) (u : Cell2 nx ny → ℝ)
    (c : Cell2 nx ny) : ℝ := kappaW hy * ∑ i', Mx c.1 i' * wy u (i', c.2)

/-- φ²ʸ_c = ∂E/∂(δ²_y) -/
noncomputable def phi2yc (hy : ℝ) (Mx : Matrix (ZMod nx) (ZMod nx) ℝ) (u : Cell2 nx ny → ℝ)
    (c : Cell2 nx ny) : ℝ := kappaC hy * ∑ i', Mx c.1 i' * cy u (i', c.2)

/-- 2D 单元残差 r₂ = G₂ᵀ φ₂（x 向 + y 向共轭移位组合） -/
noncomputable def res2 (hx hy : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ)
    (Mx : Matrix (ZMod nx) (ZMod nx) ℝ) (u : Cell2 nx ny → ℝ) (c : Cell2 nx ny) : ℝ :=
  (phi2xw hx My u (c.1 - 1, c.2) - phi2xw hx My u (c.1 + 1, c.2)
    + phi2xc hx My u (c.1 - 1, c.2) - 2 * phi2xc hx My u c + phi2xc hx My u (c.1 + 1, c.2))
  + (phi2yw hy Mx u (c.1, c.2 - 1) - phi2yw hy Mx u (c.1, c.2 + 1)
    + phi2yc hy Mx u (c.1, c.2 - 1) - 2 * phi2yc hy Mx u c + phi2yc hy Mx u (c.1, c.2 + 1))

/-- x-面通量 F̂²ˣ（x-face f 位于胞 f 与 (f.1+1,f.2) 之间；面局部单值） -/
noncomputable def fhat2x (hx : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ) (u : Cell2 nx ny → ℝ)
    (f : Cell2 nx ny) : ℝ :=
  -(phi2xw hx My u f + phi2xw hx My u (f.1 + 1, f.2))
    + (phi2xc hx My u (f.1 + 1, f.2) - phi2xc hx My u f)

/-- y-面通量 F̂²ʸ（对偶） -/
noncomputable def fhat2y (hy : ℝ) (Mx : Matrix (ZMod nx) (ZMod nx) ℝ) (u : Cell2 nx ny → ℝ)
    (f : Cell2 nx ny) : ℝ :=
  -(phi2yw hy Mx u f + phi2yw hy Mx u (f.1, f.2 + 1))
    + (phi2yc hy Mx u (f.1, f.2 + 1) - phi2yc hy Mx u f)

/-- 2D 关联矩阵 D_h（x-面 ⊕ y-面 × 胞）：x-面 f 连接 src=f 与 tgt=(f.1+1,f.2)；
D_h f c = [src f = c] − [tgt f = c]（求和友好形 [c = f] − [(c.1−1,c.2) = f]） -/
def Dh2 : Matrix (Cell2 nx ny ⊕ Cell2 nx ny) (Cell2 nx ny) ℝ
  | Sum.inl f, c => (if c = f then (1:ℝ) else 0) - (if (c.1 - 1, c.2) = f then (1:ℝ) else 0)
  | Sum.inr f, c => (if c = f then (1:ℝ) else 0) - (if (c.1, c.2 - 1) = f then (1:ℝ) else 0)

/-- 合并面通量向量 F̂₂ -/
noncomputable def fhat2 (hx hy : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ)
    (Mx : Matrix (ZMod nx) (ZMod nx) ℝ) (u : Cell2 nx ny → ℝ) : Cell2 nx ny ⊕ Cell2 nx ny → ℝ
  | Sum.inl f => fhat2x hx My u f
  | Sum.inr f => fhat2y hy Mx u f

/-- **核心 P1（2D FV 形）**：r₂(i,j) = F̂²ˣ(i,j) − F̂²ˣ(i−1,j) + F̂²ʸ(i,j) − F̂²ʸ(i,j−1)
（φ 形两端 ring 直闭；1D 分解的张量化） -/
theorem p1_r2_fv_balance (hx hy : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ)
    (Mx : Matrix (ZMod nx) (ZMod nx) ℝ) (u : Cell2 nx ny → ℝ) (i : ZMod nx) (j : ZMod ny) :
    res2 hx hy My Mx u (i, j)
      = (fhat2x hx My u (i, j) - fhat2x hx My u (i - 1, j))
        + (fhat2y hy Mx u (i, j) - fhat2y hy Mx u (i, j - 1)) := by
  simp only [res2, fhat2x, fhat2y, sub_add_cancel]
  ring

/-- D_h 列和塌缩（2D）：(D_hᵀF) c = F(c) − F(c.1−1,c.2) + F^y(c) − F^y(c.1,c.2−1) -/
lemma sum_Dh2T_col (F : Cell2 nx ny → ℝ) (Fy : Cell2 nx ny → ℝ) (c : Cell2 nx ny) :
    (∑ f : Cell2 nx ny, Dh2 (Sum.inl f) c * F f)
      + ∑ f : Cell2 nx ny, Dh2 (Sum.inr f) c * Fy f
      = (F c - F (c.1 - 1, c.2)) + (Fy c - Fy (c.1, c.2 - 1)) := by
  have hx1 : ∀ f : Cell2 nx ny, Dh2 (Sum.inl f) c * F f
      = (if c = f then F f else 0) - (if (c.1 - 1, c.2) = f then F f else 0) := by
    intro f
    simp only [Dh2, sub_mul, ite_mul, one_mul, zero_mul]
  have hy1 : ∀ f : Cell2 nx ny, Dh2 (Sum.inr f) c * Fy f
      = (if c = f then Fy f else 0) - (if (c.1, c.2 - 1) = f then Fy f else 0) := by
    intro f
    simp only [Dh2, sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun f _ => hx1 f), Finset.sum_congr rfl (fun f _ => hy1 f)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [sum_ite_const, sum_ite_const, sum_ite_const, sum_ite_const]

/-- **核心 P1（2D）**：r₂ = D_hᵀ F̂₂（面局部单值 F̂₂ 的 incidence 分解） -/
theorem p1_r2_eq_DhT_fhat2 (hx hy : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ)
    (Mx : Matrix (ZMod nx) (ZMod nx) ℝ) (u : Cell2 nx ny → ℝ) (c : Cell2 nx ny) :
    res2 hx hy My Mx u c = (Dh2 ᵀ *ᵥ fhat2 hx hy My Mx u) c := by
  rw [transpose_mulVec_apply', Fintype.sum_sum_type, p1_r2_fv_balance]
  exact (sum_Dh2T_col (fhat2x hx My u) (fhat2y hy Mx u) c).symm

/-- 共轭收缩恒等式：φ²ˣ_w = Σ_{j'} M^y_{jj'} ·（1D 行共轭） -/
lemma phi2xw_contract (hx : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ) (u : Cell2 nx ny → ℝ)
    (i : ZMod nx) (j : ZMod ny) :
    phi2xw hx My u (i, j) = ∑ j', My j j' * phi1 hx (fun k => u (k, j')) (Sum.inl i) := by
  show kappaW hx * ∑ j', My j j' * (u (i + 1, j') - u (i - 1, j'))
    = ∑ j', My j j' * (kappaW hx * (u (i + 1, j') - u (i - 1, j')))
  have hpt : ∀ j', My j j' * (kappaW hx * (u (i + 1, j') - u (i - 1, j')))
      = kappaW hx * (My j j' * (u (i + 1, j') - u (i - 1, j'))) := fun _ => by ring
  rw [Finset.sum_congr rfl (fun j' _ => hpt j'), Finset.mul_sum]

lemma phi2xc_contract (hx : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ) (u : Cell2 nx ny → ℝ)
    (i : ZMod nx) (j : ZMod ny) :
    phi2xc hx My u (i, j) = ∑ j', My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr i) := by
  show kappaC hx * ∑ j', My j j' * (u (i + 1, j') - 2 * u (i, j') + u (i - 1, j'))
    = ∑ j', My j j' * (kappaC hx * (u (i + 1, j') - 2 * u (i, j') + u (i - 1, j')))
  have hpt : ∀ j', My j j' * (kappaC hx * (u (i + 1, j') - 2 * u (i, j') + u (i - 1, j')))
      = kappaC hx * (My j j' * (u (i + 1, j') - 2 * u (i, j') + u (i - 1, j'))) := fun _ => by ring
  rw [Finset.sum_congr rfl (fun j' _ => hpt j'), Finset.mul_sum]

lemma phi2yw_contract (hy : ℝ) (Mx : Matrix (ZMod nx) (ZMod nx) ℝ) (u : Cell2 nx ny → ℝ)
    (i : ZMod nx) (j : ZMod ny) :
    phi2yw hy Mx u (i, j) = ∑ i', Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inl j) := by
  show kappaW hy * ∑ i', Mx i i' * (u (i', j + 1) - u (i', j - 1))
    = ∑ i', Mx i i' * (kappaW hy * (u (i', j + 1) - u (i', j - 1)))
  have hpt : ∀ i', Mx i i' * (kappaW hy * (u (i', j + 1) - u (i', j - 1)))
      = kappaW hy * (Mx i i' * (u (i', j + 1) - u (i', j - 1))) := fun _ => by ring
  rw [Finset.sum_congr rfl (fun i' _ => hpt i'), Finset.mul_sum]

lemma phi2yc_contract (hy : ℝ) (Mx : Matrix (ZMod nx) (ZMod nx) ℝ) (u : Cell2 nx ny → ℝ)
    (i : ZMod nx) (j : ZMod ny) :
    phi2yc hy Mx u (i, j) = ∑ i', Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr j) := by
  show kappaC hy * ∑ i', Mx i i' * (u (i', j + 1) - 2 * u (i', j) + u (i', j - 1))
    = ∑ i', Mx i i' * (kappaC hy * (u (i', j + 1) - 2 * u (i', j) + u (i', j - 1)))
  have hpt : ∀ i', Mx i i' * (kappaC hy * (u (i', j + 1) - 2 * u (i', j) + u (i', j - 1)))
      = kappaC hy * (Mx i i' * (u (i', j + 1) - 2 * u (i', j) + u (i', j - 1))) := fun _ => by ring
  rw [Finset.sum_congr rfl (fun i' _ => hpt i'), Finset.mul_sum]

/-- r₂ 的收缩形：r₂ = x 向 1D 行残差的 M^y 收缩 + y 向 1D 列残差的 M^x 收缩
（= r = G₂ᵀφ₂ 的展开） -/
theorem p1_res2_eq_contract (hx hy : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ)
    (Mx : Matrix (ZMod nx) (ZMod nx) ℝ) (u : Cell2 nx ny → ℝ) (i : ZMod nx) (j : ZMod ny) :
    res2 hx hy My Mx u (i, j)
      = (∑ j', My j j' * res1 hx (fun k => u (k, j')) i)
        + ∑ i', Mx i i' * res1 hy (fun l => u (i', l)) j := by
  have hptx : ∀ j', My j j' * res1 hx (fun k => u (k, j')) i
      = My j j' * phi1 hx (fun k => u (k, j')) (Sum.inl (i - 1))
        - My j j' * phi1 hx (fun k => u (k, j')) (Sum.inl (i + 1))
        + My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr (i - 1))
        - 2 * (My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr i))
        + My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr (i + 1)) := by
    intro j'
    simp only [res1]
    ring
  have hptx' : (∑ j', My j j' * res1 hx (fun k => u (k, j')) i)
      = (∑ j', My j j' * phi1 hx (fun k => u (k, j')) (Sum.inl (i - 1)))
        - ∑ j', My j j' * phi1 hx (fun k => u (k, j')) (Sum.inl (i + 1))
        + ∑ j', My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr (i - 1))
        - ∑ j', 2 * (My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr i))
        + ∑ j', My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr (i + 1)) := by
    rw [Finset.sum_congr rfl (fun j' _ => hptx j')]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpty : ∀ i', Mx i i' * res1 hy (fun l => u (i', l)) j
      = Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inl (j - 1))
        - Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inl (j + 1))
        + Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr (j - 1))
        - 2 * (Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr j))
        + Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr (j + 1)) := by
    intro i'
    simp only [res1]
    ring
  have hpty' : (∑ i', Mx i i' * res1 hy (fun l => u (i', l)) j)
      = (∑ i', Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inl (j - 1)))
        - ∑ i', Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inl (j + 1))
        + ∑ i', Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr (j - 1))
        - ∑ i', 2 * (Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr j))
        + ∑ i', Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr (j + 1)) := by
    rw [Finset.sum_congr rfl (fun i' _ => hpty i')]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  show (phi2xw hx My u (i - 1, j) - phi2xw hx My u (i + 1, j)
      + phi2xc hx My u (i - 1, j) - 2 * phi2xc hx My u (i, j) + phi2xc hx My u (i + 1, j))
    + (phi2yw hy Mx u (i, j - 1) - phi2yw hy Mx u (i, j + 1)
      + phi2yc hy Mx u (i, j - 1) - 2 * phi2yc hy Mx u (i, j) + phi2yc hy Mx u (i, j + 1))
    = (∑ j', My j j' * res1 hx (fun k => u (k, j')) i)
      + ∑ i', Mx i i' * res1 hy (fun l => u (i', l)) j
  simp only [phi2xw_contract, phi2xc_contract, phi2yw_contract, phi2yc_contract]
  have mulx : (2 : ℝ) * (∑ j', My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr i))
      = ∑ j', 2 * (My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr i)) :=
    (Finset.mul_sum (s := Finset.univ)
      (f := fun j' => My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr i)) (a := 2))
  have muly : (2 : ℝ) * (∑ i', Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr j))
      = ∑ i', 2 * (Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr j)) :=
    (Finset.mul_sum (s := Finset.univ)
      (f := fun i' => Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr j)) (a := 2))
  rw [mulx, muly, hptx', hpty']

/-- 面通量的收缩形：F̂²ˣ = Σ_{j'} M^y_{jj'} · fhat1(row j')（1D 面通量的质量阵收缩） -/
theorem p1_fhat2x_eq_contract (hx : ℝ) (My : Matrix (ZMod ny) (ZMod ny) ℝ)
    (u : Cell2 nx ny → ℝ) (i : ZMod nx) (j : ZMod ny) :
    fhat2x hx My u (i, j)
      = ∑ j', My j j' * fhat1 hx (fun k => u (k, j')) (i + 1) := by
  have hpt : ∀ j', My j j' * fhat1 hx (fun k => u (k, j')) (i + 1)
      = -(My j j' * phi1 hx (fun k => u (k, j')) (Sum.inl i)
          + My j j' * phi1 hx (fun k => u (k, j')) (Sum.inl (i + 1)))
        + (My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr (i + 1))
          - My j j' * phi1 hx (fun k => u (k, j')) (Sum.inr i)) := by
    intro j'
    simp only [fhat1]
    rw [show ((i + 1) - 1 : ZMod nx) = i by abel]
    ring
  show -(phi2xw hx My u (i, j) + phi2xw hx My u (i + 1, j))
      + (phi2xc hx My u (i + 1, j) - phi2xc hx My u (i, j))
    = ∑ j', My j j' * fhat1 hx (fun k => u (k, j')) (i + 1)
  simp only [phi2xw_contract, phi2xc_contract]
  rw [Finset.sum_congr rfl (fun j' _ => hpt j')]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- 面通量的收缩形（y 向对偶） -/
theorem p1_fhat2y_eq_contract (hy : ℝ) (Mx : Matrix (ZMod nx) (ZMod nx) ℝ)
    (u : Cell2 nx ny → ℝ) (i : ZMod nx) (j : ZMod ny) :
    fhat2y hy Mx u (i, j)
      = ∑ i', Mx i i' * fhat1 hy (fun l => u (i', l)) (j + 1) := by
  have hpt : ∀ i', Mx i i' * fhat1 hy (fun l => u (i', l)) (j + 1)
      = -(Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inl j)
          + Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inl (j + 1)))
        + (Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr (j + 1))
          - Mx i i' * phi1 hy (fun l => u (i', l)) (Sum.inr j)) := by
    intro i'
    simp only [fhat1]
    rw [show ((j + 1) - 1 : ZMod ny) = j by abel]
    ring
  show -(phi2yw hy Mx u (i, j) + phi2yw hy Mx u (i, j + 1))
      + (phi2yc hy Mx u (i, j + 1) - phi2yc hy Mx u (i, j))
    = ∑ i', Mx i i' * fhat1 hy (fun l => u (i', l)) (j + 1)
  simp only [phi2yw_contract, phi2yc_contract]
  rw [Finset.sum_congr rfl (fun i' _ => hpt i')]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- F̂ 闭式的 spec 形（1D）：fhat1 f = (u(f−2) − u(f+1))/(6h) + (u(f−1) − u(f))/(2h) -/
theorem p1_fhat1_spec_form {n : ℕ} [NeZero n] (h : ℝ) (hh : h ≠ 0) (u : ZMod n → ℝ)
    (f : ZMod n) :
    fhat1 h u f = (u (f - 2) - u (f + 1)) / (6 * h) + (u (f - 1) - u f) / (2 * h) := by
  rw [p1_fhat_closed_form h hh]
  field_simp [hh]
  ring

/-- F̂²ˣ 的 spec fluxRule 逐字形：
F̂²ˣ(i,j) = Σ_{j'} M^y_{jj'} [ (ū_{i−1,j'} − ū_{i+2,j'})/(6h^x) + (ū_{i,j'} − ū_{i+1,j'})/(2h^x) ]-/
theorem p1_fhat2x_spec_form (hx : ℝ) (hh : hx ≠ 0) (My : Matrix (ZMod ny) (ZMod ny) ℝ)
    (u : Cell2 nx ny → ℝ) (i : ZMod nx) (j : ZMod ny) :
    fhat2x hx My u (i, j)
      = ∑ j', My j j' * ((u (i - 1, j') - u (i + 2, j')) / (6 * hx)
        + (u (i, j') - u (i + 1, j')) / (2 * hx)) := by
  rw [p1_fhat2x_eq_contract]
  refine Finset.sum_congr rfl (fun j' _ => ?_)
  rw [p1_fhat1_spec_form hx hh (fun k => u (k, j')) (i + 1)]
  rw [show ((i + 1) - 2 : ZMod nx) = i - 1 by ring,
    show ((i + 1) - 1 : ZMod nx) = i by ring,
    show ((i + 1) + 1 : ZMod nx) = i + 2 by ring]

end TwoD

end ProbeSeed1

/-! ## 5. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeSeed1.p1_Gh_row_wide
#print axioms ProbeSeed1.p1_Gh_row_curv
#print axioms ProbeSeed1.p1_z_eq_Gh_mulVec
#print axioms ProbeSeed1.p1_r_eq_DhT_fhat
#print axioms ProbeSeed1.p1_cell_balance
#print axioms ProbeSeed1.p1_two_end_antisym
#print axioms ProbeSeed1.p1_sum_zero
#print axioms ProbeSeed1.p1_fhat_closed_form
#print axioms ProbeSeed1.p1_r_eq_GhT_phi
#print axioms ProbeSeed1.p1_grad_char_E
#print axioms ProbeSeed1.p1b_boundary_row_left
#print axioms ProbeSeed1.p1b_boundary_row_right
#print axioms ProbeSeed1.p1b_boundary_one_sided
#print axioms ProbeSeed1.p1b_open_balance
#print axioms ProbeSeed1.p2_psd
#print axioms ProbeSeed1.p2_kerGh_eq_const
#print axioms ProbeSeed1.p2_kerA_eq_kerG
#print axioms ProbeSeed1.p2_kernel_char
#print axioms ProbeSeed1.p2_E_zero_iff
#print axioms ProbeSeed1.p3_int_quad
#print axioms ProbeSeed1.p3_savg_eq_avg
#print axioms ProbeSeed1.p3_savg_wide
#print axioms ProbeSeed1.p3_savg_curv
#print axioms ProbeSeed1.p3_cellwise_reproduction
#print axioms ProbeSeed1.p4_moment_coeff
#print axioms ProbeSeed1.p4_kappa_unique
#print axioms ProbeSeed1.p1_r2_fv_balance
#print axioms ProbeSeed1.p1_r2_eq_DhT_fhat2
#print axioms ProbeSeed1.p1_res2_eq_contract
#print axioms ProbeSeed1.p1_fhat2x_eq_contract
#print axioms ProbeSeed1.p1_fhat2y_eq_contract
#print axioms ProbeSeed1.p1_fhat1_spec_form
#print axioms ProbeSeed1.p1_fhat2x_spec_form
