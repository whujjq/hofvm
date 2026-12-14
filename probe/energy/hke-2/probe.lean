import Mathlib

open scoped Matrix

/-!
# probe/energy/hke-2/probe.lean —— 环三角形 patch-LSQ 升阶能量（顶点 patch 加权最小二乘）

候选规格 `probe/energy/hke-2/spec.md`；形式化口径见 `mathSketch.md`（规则 1 先行）。
契约口径（全程一致，禁用「F=∂E/∂u」）：
**z = G_h u**（有向面变量）· **φ = ∂E/∂z**（面共轭）· **r = ∇_u E = G_hᵀ φ**（单元残差）·
**P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂**（面局部单值、两端反号、边界面单侧项）。
SPD 口径：A_h = G_hᵀ W_h G_h；对称 = Λ 对称，半正定 = Λ 半正定（二次型口径）+ ω>0；
严格正定须核刻画 ker A_h = ker G_h = 常数（binder 显式）。

## 数学论证（规则 1 全文见 mathSketch.md）

**实际方程（非简化替身）。** 全局未知 u : Node → ℝ（**仅顶点值**）。每胞 patch LSQ：
设计矩阵 V_K(i,a)=φ_a(x_i)、权重 w_K（支撑 = patch）、Gram G_K = Σᵢ V w V（逐项二重和，
不引入矩阵乘法 `*`——避 anq-1 记录的 CStarMatrix 实例坑）、**正规方程**
G_K c_K(u) = Σᵢ V_K(i,·) w_K(i) u(i)（LSQ argmin 的 FOC）；poisedness（设计矩阵列满秩）
= 数据 binder：Gram 双侧逆 ginv（hginv/hginv'）。求积梯度样本 g_{Kq}(u) = D_{Kq} c_K(u)。
E = Σ_K ½ Σ_q ω_{Kq} gᵀΛg（spec §2 逐字）。

**面集（诚实声明）。** B_K 在 P_K×P_K 稠密 ⇒ 该能量的真实有向面 = patch 耦合对
`Face = Node × Node`（src=a，tgt=b），z_{ab} = u_b − u_a（spec §1 记账量 δ 的推广）。
网格边面是其真子集，其上分解非典范（p1_fhat_nonunique）。canonical cell-面分解
F_{K,σ} = −F_{L,σ} 为**反例**（refute，A 类；方向：patch 顶点 d ∉ K 改变 E_K 而 K 的
面变量不变 ⇒ 无 cell-面分解），留给证反代理。

**P1。** 极化 `E(u+v)=E(u)+rform(u,v)+E(v)`（Λ 对称）⇒ r_c = rform(u,e_c)。
构造 **F̂(a,b) = ½ A_{ab} z_{ab}**（A_{ab}=rform(e_a,e_b)）：
`(D_hᵀF̂)(c) = Σ_b A_{cb}(u_b−u_c) = (Au)_c − u_c Σ_b A_{cb} = r_c`（A 对称 + 行和为零
——行和为零来自常数复现）。两端反号 F̂(b,a) = −F̂(a,b)；边界面单侧项 = 关联展开
一般式（单入射面 ⇒ 单侧项 `p1b_boundary_one_sided`）；Σ_c r_c = 0（全局守恒）；
**分解非唯一**（F̂+t 仍解，spec §5「任何人为分解都不唯一」定理化）。

**P2。** E = ½Σω gᵀΛg ≥ 0（Λ PSD + ω>0 逐项）。ker A = ker G（Λ PD：非负和归零 ⇒
逐项 g=0）；ker G_h（配对跳跃）= 常数（完全配对集平凡）；常数 ∈ ker A（常数复现）；
**ker A = 常数 = 承重 binder `hjoint`**（联合零模，spec §6.1 明言未证——不许当无条件 pass）。

**P3。** LSQ 复现：u|_patch = V a ⇒ rhs(u) = rhs(Va) = G a ⇒ c = a ⇒ g_{Kq} = D_{Kq}a 精确
⇒ E_K = 求积层精确能量。前提仅：数据来自基 + poised。权重值不进一致性（P4/G6）。

**P4。** 权重缩放不变（w→λw、ginv→λ⁻¹ginv ⇒ c 不变）；复现对任意权重值；
结构定理无自由倍数。（ρ=1.5/Wendland 为运行规范，非格式参数。）

## binder 账本（规则 5；假设全部 variable binder，条件定理如实上报）
`hLam`（Λ 对称）· `hLamPSD`/`hLamPD`（Λ 半正定/正定，二次型口径 = contract「W_h 半正定」）·
`hom`（ω>0）· `hwsupp`（w 支撑 = patch）· `hconstbasis`（基含常数且其梯度为零——
任何 P_k 基的实际性质）· `hjoint`（联合零模 = 常数——**承重未证断言**，spec §6.1）。
poisedness 进 PatchLSQ 数据（ginv 双侧逆）。均匀稳定（广义特征值 h 一致下界）**不进
本探针**（D 类缺口；契约禁裸欧氏 λ_min 顶替——如实标注 not-run）。
-/

namespace ProbeHke2

/-! ## 0. 单位向量、关联结构、D_h / G_h / z（契约口径） -/

/-- 单位基向量 e_i -/
def evec {Node : Type} [DecidableEq Node] (i : Node) : Node → ℝ :=
  fun j => if j = i then (1:ℝ) else 0

theorem evec_same {Node : Type} [DecidableEq Node] (i : Node) : evec i i = 1 := by
  simp [evec]

theorem evec_ne {Node : Type} [DecidableEq Node] {i j : Node} (h : j ≠ i) : evec i j = 0 := by
  simp [evec, h]

/-- 基展开：u = Σᵢ u i • e_i -/
theorem sum_evec {Node : Type} [Fintype Node] [DecidableEq Node] (u : Node → ℝ) :
    u = ∑ i, u i • evec i := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [evec_same]
    ring
  · intro b _ hb
    rw [evec_ne (Ne.symm hb)]
    ring
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Σᵢ e_i = 常数 1（全局守恒用） -/
theorem sum_evec_one {Node : Type} [Fintype Node] [DecidableEq Node] :
    (∑ i : Node, evec i) = fun _ => (1:ℝ) := by
  funext j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · rw [evec_same]
  · intro b _ hb
    rw [evec_ne (Ne.symm hb)]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- 有向面关联：面 f 从 src f 指向 tgt f -/
structure Incid (Node Face : Type*) where
  /-- 面起点 -/
  src : Face → Node
  /-- 面终点 -/
  tgt : Face → Node

namespace Incid

variable {Node Face : Type} [Fintype Node] [DecidableEq Node] [Fintype Face] [DecidableEq Face]

/-- 关联矩阵 D_h：D_h f c = [src f = c] − [tgt f = c] -/
def dhM (t : Incid Node Face) : Matrix Face Node ℝ :=
  fun f c => (if t.src f = c then (1:ℝ) else 0) - (if t.tgt f = c then (1:ℝ) else 0)

/-- 面差分算子 G_h := −D_h（契约：z = G_h u 有向面变量） -/
def ghM (t : Incid Node Face) : Matrix Face Node ℝ := -t.dhM

/-- 有向面变量 z = G_h u：z f = u(tgt f) − u(src f) -/
def zOf (t : Incid Node Face) (u : Node → ℝ) : Face → ℝ :=
  fun f => u (t.tgt f) - u (t.src f)

theorem ghM_eq_neg_dhM (t : Incid Node Face) : t.ghM = -t.dhM := rfl

/-- D_h 行作用：Σ_c D_h f c · u c = u(src f) − u(tgt f) -/
theorem dhM_row (t : Incid Node Face) (f : Face) (u : Node → ℝ) :
    ∑ c, t.dhM f c * u c = u (t.src f) - u (t.tgt f) := by
  have h1 : ∀ c, t.dhM f c * u c
      = (if t.src f = c then u c else 0) - (if t.tgt f = c then u c else 0) := by
    intro c
    by_cases hs : t.src f = c <;> by_cases ht : t.tgt f = c
    <;> simp [dhM, hs, ht, sub_mul, one_mul, zero_mul]
  calc ∑ c, t.dhM f c * u c
      = ∑ c, ((if t.src f = c then u c else 0) - (if t.tgt f = c then u c else 0)) :=
        Finset.sum_congr rfl (fun c _ => h1 c)
    _ = (∑ c, (if t.src f = c then u c else 0)) - ∑ c, (if t.tgt f = c then u c else 0) :=
        Finset.sum_sub_distrib _ _
    _ = u (t.src f) - u (t.tgt f) := by
        rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
        <;> simp

/-- 每面关联符号和为零（守恒的组合源头） -/
theorem dhM_row_sum_zero (t : Incid Node Face) (f : Face) : ∑ c, t.dhM f c = 0 := by
  have h := t.dhM_row f (fun _ => (1:ℝ))
  simp only [mul_one] at h
  simpa using h

/-- 契约①：z = G_h u 逐字（G_h = −D_h） -/
theorem zOf_eq_ghM_mulVec (t : Incid Node Face) (u : Node → ℝ) :
    t.zOf u = t.ghM *ᵥ u := by
  funext f
  rw [Matrix.mulVec_apply]
  have h1 : ∀ c, t.ghM f c * u c
      = (if t.tgt f = c then u c else 0) - (if t.src f = c then u c else 0) := by
    intro c
    by_cases hs : t.src f = c <;> by_cases ht : t.tgt f = c
    <;> simp [ghM, dhM, hs, ht, sub_mul, one_mul, zero_mul, neg_sub]
  calc t.zOf u f
      = u (t.tgt f) - u (t.src f) := rfl
    _ = (∑ c, (if t.tgt f = c then u c else 0)) - ∑ c, (if t.src f = c then u c else 0) := by
        rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
        <;> simp
    _ = ∑ c, ((if t.tgt f = c then u c else 0) - (if t.src f = c then u c else 0)) :=
        (Finset.sum_sub_distrib _ _).symm
    _ = ∑ c, t.ghM f c * u c := Finset.sum_congr rfl (fun c _ => (h1 c).symm)

/-- 转置 mulVec 逐项展开：(Mᵀ *ᵥ v) i = Σ_j M j i * v j（anq-1 同款） -/
theorem transpose_mulVec_apply' {m m' : Type} [Fintype m] [Fintype m']
    (M : Matrix m m' ℝ) (v : m → ℝ) (i : m') :
    (Matrix.transpose M *ᵥ v) i = ∑ j, M j i * v j := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.transpose_apply, Matrix.row_apply]

/-- **边界面单侧项（一般式）**：若 c 只作为唯一面 f0 的起点入射、且从不作为终点入射
（开边界悬挂端），则 (D_hᵀ F)(c) = F f0——单侧项，无配对相消。 -/
theorem p1b_boundary_one_sided (t : Incid Node Face) (F : Face → ℝ)
    (c : Node) (f0 : Face) (hs : ∀ f, t.src f = c ↔ f = f0) (ht : ∀ f, t.tgt f ≠ c) :
    (t.dhM ᵀ *ᵥ F) c = F f0 := by
  rw [transpose_mulVec_apply']
  have h1 : ∀ f, t.dhM f c * F f
      = (if t.src f = c then F f else 0) - (if t.tgt f = c then F f else 0) := by
    intro f
    by_cases hsrc : t.src f = c <;> by_cases htgt : t.tgt f = c
    <;> simp [dhM, hsrc, htgt, sub_mul, one_mul, zero_mul]
  calc ∑ f, t.dhM f c * F f
      = ∑ f, ((if t.src f = c then F f else 0) - (if t.tgt f = c then F f else 0)) :=
        Finset.sum_congr rfl (fun f _ => h1 f)
    _ = (∑ f, (if t.src f = c then F f else 0)) - ∑ f, (if t.tgt f = c then F f else 0) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ f, (if f = f0 then F f else 0)) - 0 := by
        congr 1
        · apply Finset.sum_congr rfl
          intro f _
          simp only [hs f]
        · apply Finset.sum_eq_zero
          intro f _
          rw [if_neg (ht f)]
    _ = F f0 - 0 := by
        rw [Finset.sum_ite_eq']
        simp
    _ = F f0 := by ring

end Incid

/-! ## 1. patch LSQ 系统数据（实际方程层，非简化替身） -/

/-- Gram 矩阵 G_K = VᵀWV（逐项二重和——不引入矩阵乘法，避 CStarMatrix 实例坑） -/
def gramOf {Node Cell BIdx : Type} [Fintype Node]
    (V : Cell → Matrix Node BIdx ℝ) (w : Cell → Node → ℝ) (K : Cell) :
    Matrix BIdx BIdx ℝ :=
  fun a b => ∑ i : Node, V K i a * w K i * V K i b

/-- hke-2 的 patch LSQ 系统数据（spec §1–2 实际方程）：
设计矩阵 V、权重 w（支撑=patch）、基梯度 gradB（求积点几何）、求积 ω/Λ、
Gram 双侧逆 ginv（poisedness：设计矩阵列满秩 ⇒ Gram 可逆）。
LSQ 系数 = 正规方程解 `c_K(u) = ginv_K · (Vᵀ(w ⊙ u))`。 -/
structure PatchLSQ (Node Cell BIdx Q : Type) [Fintype Node] [Fintype BIdx] where
  /-- 胞 K 的两环 patch 顶点集 -/
  patch : Cell → Finset Node
  /-- 设计矩阵 V_K(i,a) = φ_a(x_i) -/
  V : Cell → Matrix Node BIdx ℝ
  /-- 加权 LSQ 权重 w_K(i)（支撑 = patch） -/
  w : Cell → Node → ℝ
  /-- 基梯度 D_{Kq}(d,a) = ∂_d φ_a(x_{Kq})（真实几何数据） -/
  gradB : Cell → Q → Matrix (Fin 2) BIdx ℝ
  /-- 求积权重 ω_{Kq} -/
  omega : Cell → Q → ℝ
  /-- 逐点采样 Λ(x_{Kq}) -/
  Lam : Cell → Q → Matrix (Fin 2) (Fin 2) ℝ
  /-- Gram 双侧逆（poised：设计矩阵列满秩 ⇒ Gram 可逆） -/
  ginv : Cell → Matrix BIdx BIdx ℝ
  /-- ginv 是 gram 的左逆（正规方程解存在） -/
  hginv : ∀ (K : Cell) (v : BIdx → ℝ),
    ginv K *ᵥ (gramOf V w K *ᵥ v) = v
  /-- ginv 是 gram 的右逆（正规方程解唯一） -/
  hginv' : ∀ (K : Cell) (v : BIdx → ℝ),
    gramOf V w K *ᵥ (ginv K *ᵥ v) = v

namespace PatchLSQ

variable {Node Cell BIdx Q : Type} [Fintype Node] [DecidableEq Node]
  [Fintype Cell] [DecidableEq Cell] [Fintype BIdx] [Fintype Q] [DecidableEq Q]

/-- Gram 矩阵 G_K = Σᵢ V(i,a) w(i) V(i,b) -/
def gram (S : PatchLSQ Node Cell BIdx Q) (K : Cell) : Matrix BIdx BIdx ℝ :=
  gramOf S.V S.w K

/-- 正规方程右端 (Vᵀ(w ⊙ u))_a = Σᵢ V(i,a) w(i) u(i) -/
def rhs (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (u : Node → ℝ) : BIdx → ℝ :=
  fun a => ∑ i, S.V K i a * S.w K i * u i

/-- LSQ 系数 c_K(u) = G_K⁻¹ · (Vᵀ(w ⊙ u))（正规方程解） -/
def cOf (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (u : Node → ℝ) : BIdx → ℝ :=
  S.ginv K *ᵥ S.rhs K u

/-- 求积点重构梯度样本 g_{Kq}(u) = D_{Kq} c_K(u) ∈ ℝ² -/
def gradAt (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (q : Q) (u : Node → ℝ) : Fin 2 → ℝ :=
  S.gradB K q *ᵥ S.cOf K u

/-- 对称双线性型 rform(u,v) = Σ_{Kq} ω_{Kq} g_{Kq}(u)ᵀ Λ_{Kq} g_{Kq}(v) -/
def rform (S : PatchLSQ Node Cell BIdx Q) (u v : Node → ℝ) : ℝ :=
  ∑ K : Cell, ∑ q : Q,
    S.omega K q * (S.gradAt K q u ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q v))

/-- 单元能量 eK（spec §2 逐字：环三角形凸平方和） -/
noncomputable def eK (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (u : Node → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ q : Q,
    S.omega K q * (S.gradAt K q u ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q u))

/-- 全局能量 E(u) = ½ rform(u,u)（先能量后矩阵的 SM-VFVM 纪律） -/
noncomputable def E (S : PatchLSQ Node Cell BIdx Q) (u : Node → ℝ) : ℝ :=
  (1/2 : ℝ) * S.rform u u

/-- 残差（顶点方程）r_c(u) = ∇_u E 的第 c 分量 = rform(u, e_c) -/
def rvec (S : PatchLSQ Node Cell BIdx Q) (u : Node → ℝ) : Node → ℝ :=
  fun c => S.rform u (evec c)

/-- 装配刚度 A_{ab} = rform(e_a, e_b)（Hessian 逐项 = A_h） -/
def Amat (S : PatchLSQ Node Cell BIdx Q) : Matrix Node Node ℝ :=
  fun a b => S.rform (evec a) (evec b)

/-! ## 2. 线性引理（cOf / gradAt / rform 对 u 线性；逐项证明避实例坑） -/

theorem rhs_add (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (u v : Node → ℝ) :
    S.rhs K (u + v) = S.rhs K u + S.rhs K v := by
  funext a
  simp only [rhs, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem rhs_smul (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (c : ℝ) (u : Node → ℝ) :
    S.rhs K (c • u) = c • S.rhs K u := by
  funext a
  simp only [rhs, Pi.smul_apply, smul_eq_mul]
  have hpt : ∀ i : Node, S.V K i a * S.w K i * (c * u i)
      = c * (S.V K i a * S.w K i * u i) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.mul_sum]

theorem rhs_zero (S : PatchLSQ Node Cell BIdx Q) (K : Cell) :
    S.rhs K 0 = 0 := by
  funext a
  simp [rhs]

/-- mulVec 逐项展开：(M *ᵥ v) i = Σ_j M i j * v j（anq-1 同款） -/
theorem vec_row_apply {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) (i : m) : (M *ᵥ v) i = ∑ j, M i j * v j := by
  rw [Matrix.mulVec_apply, dotProduct]
  exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.row_apply])

/-- 左提标量出和：Σᵢ c * f i = c * Σᵢ f i（第一原理，避引理名赌注） -/
theorem sum_mul_left {ι : Type} [DecidableEq ι] (c : ℝ) (f : ι → ℝ) (s : Finset ι) :
    (∑ i ∈ s, c * f i) = c * ∑ i ∈ s, f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add, ih]

/-- 双重和交换（带权外积形）：Σ_x (Σ_i g i x) * d x = Σ_i Σ_x g i x * d x -/
theorem sum_prod_swap {α β : Type} [Fintype α] [Fintype β]
    (g : α → β → ℝ) (d : β → ℝ) :
    (∑ x : β, (∑ i : α, g i x) * d x) = ∑ i : α, ∑ x : β, g i x * d x := by
  have h : ∀ x : β, (∑ i : α, g i x) * d x = ∑ i : α, g i x * d x :=
    fun x => by rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun x _ => h x)]
  exact Finset.sum_comm

/-- Gram 矩阵作用 = 正规方程右端作用于多项式数据（代数恒等） -/
theorem gram_mulVec (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (a : BIdx → ℝ) :
    S.gram K *ᵥ a = S.rhs K (S.V K *ᵥ a) := by
  funext b
  have hrow : ∀ x : BIdx, S.gram K b x = ∑ i : Node, S.V K i b * S.w K i * S.V K i x :=
    fun x => rfl
  show (∑ x : BIdx, S.gram K b x * a x) = ∑ i : Node, S.V K i b * S.w K i * (S.V K *ᵥ a) i
  have hpt : ∀ x : BIdx, S.gram K b x * a x
      = (∑ i : Node, S.V K i b * S.w K i * S.V K i x) * a x := fun x => by rw [hrow x]
  rw [Finset.sum_congr rfl (fun x _ => hpt x)]
  rw [sum_prod_swap]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hpt : ∀ x : BIdx, S.V K i b * S.w K i * S.V K i x * a x
      = S.V K i b * S.w K i * (S.V K i x * a x) := fun x => by ring
  rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]
  rw [← vec_row_apply (S.V K) a i]

/-- mulVec 对标量乘法的分配（逐项） -/
theorem mulVec_smul_right {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (c : ℝ) (v : n → ℝ) :
    M *ᵥ (c • v) = c • (M *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hpt : ∀ j : n, M.row i j * (c * v j) = c * (M.row i j * v j) := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.mul_sum]

/-- mulVec 对第一因子标量乘法（逐项） -/
theorem mulVec_smul_left {m n : Type} [Fintype m] [Fintype n]
    (c : ℝ) (M : Matrix m n ℝ) (v : n → ℝ) :
    (c • M) *ᵥ v = c • (M *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hpt : ∀ j : n, (c • M).row i j * v j = c * (M.row i j * v j) := fun j => by
    simp [Matrix.row_apply, mul_assoc]
  rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.mul_sum]

theorem cOf_add (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (u v : Node → ℝ) :
    S.cOf K (u + v) = S.cOf K u + S.cOf K v := by
  simp only [cOf, rhs_add, Matrix.mulVec_add]

theorem cOf_smul (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (c : ℝ) (u : Node → ℝ) :
    S.cOf K (c • u) = c • S.cOf K u := by
  simp only [cOf, rhs_smul, mulVec_smul_right]

theorem cOf_zero (S : PatchLSQ Node Cell BIdx Q) (K : Cell) :
    S.cOf K 0 = 0 := by
  simp [cOf, rhs_zero, Matrix.mulVec_zero]

theorem gradAt_add (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (q : Q) (u v : Node → ℝ) :
    S.gradAt K q (u + v) = S.gradAt K q u + S.gradAt K q v := by
  simp only [gradAt, cOf_add, Matrix.mulVec_add]

theorem gradAt_smul (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (q : Q) (c : ℝ) (u : Node → ℝ) :
    S.gradAt K q (c • u) = c • S.gradAt K q u := by
  simp only [gradAt, cOf_smul, mulVec_smul_right]

theorem gradAt_zero (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (q : Q) :
    S.gradAt K q 0 = 0 := by
  simp [gradAt, cOf_zero, Matrix.mulVec_zero]

/-- dotProduct 右分配（逐项） -/
theorem dotProduct_smul_right' {n : Type} [Fintype n] (x y : n → ℝ) (c : ℝ) :
    x ⬝ᵥ (c • y) = c * (x ⬝ᵥ y) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  have hpt : ∀ i : n, x i * (c * y i) = c * (x i * y i) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.mul_sum]

theorem dotProduct_add_right' {n : Type} [Fintype n] (x y z : n → ℝ) :
    x ⬝ᵥ (y + z) = x ⬝ᵥ y + x ⬝ᵥ z := by
  simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotProduct_zero_right' {n : Type} [Fintype n] (x : n → ℝ) :
    x ⬝ᵥ (0 : n → ℝ) = 0 := by
  simp [dotProduct]

/-- u ⬝ᵥ (Mᵀ *ᵥ w) = (M *ᵥ u) ⬝ᵥ w（anq-1 同款） -/
theorem dotProduct_mulVec_transpose {m m' : Type} [Fintype m] [Fintype m']
    (M : Matrix m m' ℝ) (u : m' → ℝ) (w : m → ℝ) :
    u ⬝ᵥ (Mᵀ *ᵥ w) = (M *ᵥ u) ⬝ᵥ w := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

theorem rform_add_right (S : PatchLSQ Node Cell BIdx Q) (u v w : Node → ℝ) :
    S.rform u (v + w) = S.rform u v + S.rform u w := by
  simp only [rform, gradAt_add, Matrix.mulVec_add, dotProduct_add_right', mul_add]
  rw [Finset.sum_congr rfl (fun K _ => Finset.sum_add_distrib)]
  exact Finset.sum_add_distrib

theorem rform_smul_right (S : PatchLSQ Node Cell BIdx Q) (u : Node → ℝ) (c : ℝ) (v : Node → ℝ) :
    S.rform u (c • v) = c * S.rform u v := by
  simp only [rform, gradAt_smul, mulVec_smul_right, dotProduct_smul_right']
  have hpt : ∀ (K : Cell) (q : Q),
      S.omega K q * (c * (S.gradAt K q u ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q v)))
      = c * (S.omega K q * (S.gradAt K q u ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q v))) :=
    fun K q => by ring
  rw [Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun q _ => hpt K q))]
  rw [Finset.sum_congr rfl (fun K _ => sum_mul_left c
    (fun q : Q => S.omega K q * (S.gradAt K q u ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q v))) Finset.univ)]
  exact sum_mul_left c _ Finset.univ

theorem rform_zero_right (S : PatchLSQ Node Cell BIdx Q) (u : Node → ℝ) :
    S.rform u 0 = 0 := by
  simp only [rform, gradAt_zero, Matrix.mulVec_zero, dotProduct_zero_right', mul_zero]
  simp

/-- rform 对第二变元的求和交换（Finset 归纳，避引理名赌注） -/
theorem rform_sum_right (S : PatchLSQ Node Cell BIdx Q) (u : Node → ℝ)
    (g : Node → (Node → ℝ)) (s : Finset Node) :
    S.rform u (∑ i ∈ s, g i) = ∑ i ∈ s, S.rform u (g i) := by
  induction s using Finset.induction with
  | empty => simp [rform_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, rform_add_right, ih]

/-- rform 第二变元的基展开：rform(u,v) = Σᵢ v(i) · rform(u, e_i) -/
theorem rform_apply_right (S : PatchLSQ Node Cell BIdx Q) (u v : Node → ℝ) :
    S.rform u v = ∑ i, v i * S.rform u (evec i) := by
  conv_lhs => rw [sum_evec v]
  rw [rform_sum_right]
  exact Finset.sum_congr rfl (fun i _ => S.rform_smul_right u (v i) (evec i))

/-- 装配刚度 = rform 的基矩阵（第二变元展开） -/
theorem rform_unit_left (S : PatchLSQ Node Cell BIdx Q) (c : Node) (u : Node → ℝ) :
    S.rform (evec c) u = ∑ b, S.Amat c b * u b := by
  rw [rform_apply_right]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  show u b * S.rform (evec c) (evec b) = S.rform (evec c) (evec b) * u b
  rw [mul_comm]

/-- rform 自型 = rvec 加权和（P2 用） -/
theorem rform_self_eq (S : PatchLSQ Node Cell BIdx Q) (u : Node → ℝ) :
    S.rform u u = ∑ i, u i * S.rvec u i := by
  rw [rform_apply_right]
  rfl

/-- Λ 对称 ⇒ rform 对称 -/
theorem rform_symm (S : PatchLSQ Node Cell BIdx Q)
    (hLam : ∀ (K : Cell) (q : Q), (S.Lam K q)ᵀ = S.Lam K q)
    (u v : Node → ℝ) : S.rform u v = S.rform v u := by
  have hdot : ∀ (K : Cell) (q : Q),
      S.gradAt K q u ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q v)
        = S.gradAt K q v ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q u) := by
    intro K q
    have hA : (S.Lam K q)ᵀ = S.Lam K q := hLam K q
    have h1 : S.gradAt K q u ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q v)
        = S.gradAt K q u ⬝ᵥ (((S.Lam K q)ᵀ)ᵀ *ᵥ S.gradAt K q v) := by
      rw [Matrix.transpose_transpose]
    rw [h1, dotProduct_mulVec_transpose]
    rw [hA]
    exact dotProduct_comm _ _
  simp only [rform]
  exact Finset.sum_congr rfl (fun K _ =>
    Finset.sum_congr rfl (fun q _ => by rw [hdot K q]))

/-- Λ 对称 ⇒ rform 第一变元可加 -/
theorem rform_add_left (S : PatchLSQ Node Cell BIdx Q)
    (hLam : ∀ (K : Cell) (q : Q), (S.Lam K q)ᵀ = S.Lam K q)
    (a b w : Node → ℝ) : S.rform (a + b) w = S.rform a w + S.rform b w := by
  rw [S.rform_symm hLam (a + b) w, S.rform_add_right w a b,
    S.rform_symm hLam w a, S.rform_symm hLam w b]

/-- **极化恒等式（P1 发动机）**：E(u+v) = E(u) + rform(u,v) + E(v)——
∂E/∂u_c = rform(u,e_c) 的有限差分精确形式（链式法则层） -/
theorem p1_grad_polar (S : PatchLSQ Node Cell BIdx Q)
    (hLam : ∀ (K : Cell) (q : Q), (S.Lam K q)ᵀ = S.Lam K q)
    (u v : Node → ℝ) : S.E (u + v) = S.E u + S.rform u v + S.E v := by
  have h1 : S.rform (u + v) (u + v)
      = S.rform u u + 2 * S.rform u v + S.rform v v := by
    rw [S.rform_add_left hLam u v (u + v), S.rform_add_right u u v, S.rform_add_right v u v,
      S.rform_symm hLam v u]
    ring
  simp only [E]
  rw [h1]
  ring

/-! ## 3. 常数复现（行和为零 + 常数出核的源头） -/

/-- 常数数据的 LSQ 系数 = 基中常数多项式的系数（hconstbasis + hwsupp） -/
theorem cOf_one (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (K : Cell) :
    ∃ a0 : BIdx → ℝ, S.cOf K (fun _ => 1) = a0
      ∧ (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1)
      ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0) := by
  obtain ⟨a0, ha0, hgrad⟩ := hconstbasis K
  refine ⟨a0, ?_, ha0, hgrad⟩
  have h1 : S.rhs K (fun _ => 1) = S.rhs K (S.V K *ᵥ a0) := by
    funext b
    simp only [rhs]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ S.patch K
    · rw [ha0 i hi]
    · rw [hwsupp K i hi]
      ring
  calc S.cOf K (fun _ => 1)
      = S.ginv K *ᵥ S.rhs K (fun _ => 1) := rfl
    _ = S.ginv K *ᵥ (S.gram K *ᵥ a0) := by rw [h1, S.gram_mulVec K a0]
    _ = a0 := by
        have h3 : S.ginv K *ᵥ (gramOf S.V S.w K *ᵥ a0) = a0 := S.hginv K a0
        simpa [gram] using h3

/-- 常数数据的重构梯度为零（常数复现） -/
theorem gradAt_one (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (K : Cell) (q : Q) :
    S.gradAt K q (fun _ => 1) = 0 := by
  obtain ⟨a0, ha0, _, hgrad⟩ := S.cOf_one hwsupp hconstbasis K
  simp only [gradAt, ha0]
  exact hgrad q

/-- 任意常数场的重构梯度为零 -/
theorem gradAt_const (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (K : Cell) (q : Q) (c : ℝ) :
    S.gradAt K q (fun _ => c) = 0 := by
  have h : (fun _ : Node => c) = c • (fun _ : Node => (1:ℝ)) := by
    funext i
    simp [smul_eq_mul]
  rw [h, gradAt_smul, S.gradAt_one hwsupp hconstbasis, smul_zero]

/-- 常数变元的 rform 归零：rform(v, 1) = 0 -/
theorem rform_one_right (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (v : Node → ℝ) :
    S.rform v (fun _ => 1) = 0 := by
  simp only [rform]
  refine Finset.sum_eq_zero (fun K _ => ?_)
  refine Finset.sum_eq_zero (fun q _ => ?_)
  rw [S.gradAt_one hwsupp hconstbasis]
  simp [dotProduct, Matrix.mulVec_zero]

/-- **行和为零**：Σ_b A_{ab} = 0（= A·1 = 0，常数出核的刚度形式） -/
theorem row_sum_zero (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (a : Node) :
    ∑ b, S.Amat a b = 0 := by
  have h2 : S.rform (evec a) (fun _ => (1:ℝ)) = ∑ b, S.Amat a b := by
    rw [S.rform_unit_left a (fun _ => (1:ℝ))]
    exact Finset.sum_congr rfl (fun b _ => by simp)
  rw [← h2]
  exact S.rform_one_right hwsupp hconstbasis (evec a)

/-! ## 4. P1：incidence 分解 r = D_hᵀ F̂（核心结构恒等式） -/

/-- hke-2 的面集：patch 耦合对（B_K 在 P_K×P_K 稠密 ⇒ 耦合对是该能量的真实有向面）。
完全配对集无边界面；边界面单侧项 = `Incid.p1b_boundary_one_sided` 一般式。 -/
def pairIncid : Incid Node (Node × Node) := ⟨Prod.fst, Prod.snd⟩

/-- 面通量 F̂ = ½ A z（显式构造：面局部单值，每面一个数、两端共享同一公式） -/
noncomputable def fhat (S : PatchLSQ Node Cell BIdx Q) (u : Node → ℝ) : Node × Node → ℝ :=
  fun p => (1/2 : ℝ) * S.Amat p.1 p.2 * (u p.2 - u p.1)

/-- 面共轭 φ = ∂E/∂z = −F̂（契约：F̂ = −φ，F̂ ≠ ∂E/∂u） -/
noncomputable def phi (S : PatchLSQ Node Cell BIdx Q) (u : Node → ℝ) : Node × Node → ℝ :=
  fun p => - S.fhat u p

/-- 完全配对集的 D_hᵀ 作用展开：(D_hᵀ F)(c) = Σ_b F(c,b) − Σ_b F(b,c) -/
theorem dhT_pair_apply (F : Node × Node → ℝ) (c : Node) :
    (pairIncid.dhM ᵀ *ᵥ F) c = (∑ b, F (c, b)) - ∑ b, F (b, c) := by
  rw [Incid.transpose_mulVec_apply']
  have h1 : ∀ p : Node × Node,
      pairIncid.dhM p c * F p
        = (if p.1 = c then F p else 0) - (if p.2 = c then F p else 0) := by
    intro p
    by_cases hs : p.1 = c <;> by_cases ht : p.2 = c
    <;> simp [Incid.dhM, pairIncid, hs, ht, sub_mul, one_mul, zero_mul]
  calc ∑ p, pairIncid.dhM p c * F p
      = ∑ p, ((if p.1 = c then F p else 0) - (if p.2 = c then F p else 0)) :=
        Finset.sum_congr rfl (fun p _ => h1 p)
    _ = (∑ p, (if p.1 = c then F p else 0)) - ∑ p, (if p.2 = c then F p else 0) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ a, ∑ b, (if a = c then F (a, b) else 0))
        - ∑ a, ∑ b, (if b = c then F (a, b) else 0) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    _ = (∑ b, F (c, b)) - ∑ b, F (b, c) := by
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_ite_eq']
          simp
        · refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_ite_eq']
          simp

/-- Λ 对称 ⇒ A 对称（Hessian 逐项） -/
theorem amat_symm (S : PatchLSQ Node Cell BIdx Q)
    (hLam : ∀ (K : Cell) (q : Q), (S.Lam K q)ᵀ = S.Lam K q)
    (a b : Node) : S.Amat a b = S.Amat b a :=
  S.rform_symm hLam (evec a) (evec b)

/-- **P1 核心：r = D_hᵀ F̂**（面局部单值、两端反号来自关联结构）。
F̂(a,b) = ½ A_{ab} z_{ab}；用 A 对称 + 行和为零（常数复现）。 -/
theorem p1_r_eq_DhT_fhat (S : PatchLSQ Node Cell BIdx Q)
    (hLam : ∀ (K : Cell) (q : Q), (S.Lam K q)ᵀ = S.Lam K q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (u : Node → ℝ) :
    (pairIncid.dhM ᵀ *ᵥ S.fhat u) = S.rvec u := by
  have hsymm : ∀ a b : Node, S.Amat a b = S.Amat b a := S.amat_symm hLam
  have hrow : ∀ a : Node, ∑ b, S.Amat a b = 0 := S.row_sum_zero hwsupp hconstbasis
  funext c
  rw [dhT_pair_apply]
  have hf : ∀ a b : Node, S.fhat u (a, b) = (1/2 : ℝ) * S.Amat a b * (u b - u a) :=
    fun a b => rfl
  simp only [hf]
  have hrew : (∑ b, (1/2 : ℝ) * S.Amat b c * (u c - u b))
      = - (∑ b, (1/2 : ℝ) * S.Amat c b * (u b - u c)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hsymm b c]
    ring
  rw [hrew, sub_neg_eq_add, ← Finset.sum_add_distrib]
  have hsum : (∑ b : Node, ((1/2 : ℝ) * S.Amat c b * (u b - u c)
      + (1/2 : ℝ) * S.Amat c b * (u b - u c))) = ∑ b : Node, S.Amat c b * (u b - u c) :=
    Finset.sum_congr rfl (fun b _ => by ring)
  rw [hsum]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  rw [hrow c, zero_mul, sub_zero]
  rw [← S.rform_unit_left c u]
  exact S.rform_symm hLam (evec c) u

/-- 两端反号：F̂(b,a) = −F̂(a,b)（A 对称 + z 反对称；面局部单值共享同一公式） -/
theorem p1_fhat_two_end_antisym (S : PatchLSQ Node Cell BIdx Q)
    (hLam : ∀ (K : Cell) (q : Q), (S.Lam K q)ᵀ = S.Lam K q)
    (u : Node → ℝ) (a b : Node) :
    S.fhat u (b, a) = - S.fhat u (a, b) := by
  have hsymm : S.Amat a b = S.Amat b a := S.amat_symm hLam a b
  simp only [fhat]
  rw [hsymm]
  ring

/-- φ = −F̂（契约：F̂ = −φ；禁「F = ∂E/∂u」口径） -/
theorem p1_fhat_eq_neg_phi (S : PatchLSQ Node Cell BIdx Q) (u : Node → ℝ) :
    S.fhat u = - S.phi u := by
  funext p
  simp [phi]

/-- 链式法则层：r = G_hᵀ φ（φ = ∂E/∂z = −½Az） -/
theorem p1_r_eq_GhT_phi (S : PatchLSQ Node Cell BIdx Q)
    (hLam : ∀ (K : Cell) (q : Q), (S.Lam K q)ᵀ = S.Lam K q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (u : Node → ℝ) :
    (pairIncid.ghM ᵀ *ᵥ S.phi u) = S.rvec u := by
  have h1 : (pairIncid.dhM ᵀ *ᵥ S.fhat u) = S.rvec u :=
    S.p1_r_eq_DhT_fhat hLam hwsupp hconstbasis u
  have hg : (pairIncid (Node := Node)).ghM = -(pairIncid (Node := Node)).dhM := rfl
  have hphi : S.phi u = - S.fhat u := rfl
  rw [hg, hphi]
  simp only [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  exact h1

/-- 契约②：G_h = −D_h 逐字 -/
theorem p1_Gh_eq_neg_Dh : (pairIncid (Node := Node)).ghM = -(pairIncid (Node := Node)).dhM := rfl

/-- 契约①：z = G_h u 逐字 -/
theorem p1_z_eq_Gh_mulVec (u : Node → ℝ) :
    (pairIncid (Node := Node)).zOf u = (pairIncid (Node := Node)).ghM *ᵥ u :=
  Incid.zOf_eq_ghM_mulVec (pairIncid (Node := Node)) u

/-- 逐胞展开（有限体积通量差形式）：r_c = Σ_f D_h(f,c) F̂(f) -/
theorem p1_cell_balance (S : PatchLSQ Node Cell BIdx Q)
    (hLam : ∀ (K : Cell) (q : Q), (S.Lam K q)ᵀ = S.Lam K q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (u : Node → ℝ) (c : Node) :
    S.rvec u c = ∑ f : Node × Node, pairIncid.dhM f c * S.fhat u f := by
  have h1 : (pairIncid.dhM ᵀ *ᵥ S.fhat u) = S.rvec u :=
    S.p1_r_eq_DhT_fhat hLam hwsupp hconstbasis u
  have h2 := congrFun h1 c
  rw [Incid.transpose_mulVec_apply'] at h2
  exact h2.symm

/-- **全局守恒（telescoping）**：Σ_c r_c = 0（= spec §5 G3：1ᵀr = 0） -/
theorem p1_sum_zero (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (u : Node → ℝ) :
    ∑ c, S.rvec u c = 0 := by
  have h1 : S.rform u (∑ c : Node, evec c) = ∑ c, S.rform u (evec c) :=
    S.rform_sum_right u evec Finset.univ
  calc ∑ c, S.rvec u c
      = ∑ c, S.rform u (evec c) := rfl
    _ = S.rform u (∑ c : Node, evec c) := h1.symm
    _ = S.rform u (fun _ => (1:ℝ)) := by rw [sum_evec_one]
    _ = 0 := S.rform_one_right hwsupp hconstbasis u

/-- 构造对称（spec §5 G4）：A = Aᵀ（Hessian 逐项可见） -/
theorem p1_Ah_symm (S : PatchLSQ Node Cell BIdx Q)
    (hLam : ∀ (K : Cell) (q : Q), (S.Lam K q)ᵀ = S.Lam K q) :
    S.Amat ᵀ = S.Amat := by
  funext a b
  simp only [Matrix.transpose_apply]
  exact (S.amat_symm hLam a b).symm

/-- **分解非唯一**（spec §5「任何人为分解都不唯一」定理化）：F̂ + t 仍是解
（D_hᵀ(1) = 0：每面在 src/tgt 各计一次、完全配对抵消） -/
theorem p1_fhat_nonunique (S : PatchLSQ Node Cell BIdx Q)
    (hLam : ∀ (K : Cell) (q : Q), (S.Lam K q)ᵀ = S.Lam K q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (u : Node → ℝ) (t : ℝ) :
    (pairIncid.dhM ᵀ *ᵥ (S.fhat u + fun _ => t)) = S.rvec u := by
  have h1 : (pairIncid.dhM ᵀ *ᵥ S.fhat u) = S.rvec u :=
    S.p1_r_eq_DhT_fhat hLam hwsupp hconstbasis u
  have hconst : (pairIncid.dhM ᵀ *ᵥ (fun _ : Node × Node => t)) = 0 := by
    funext c
    rw [Incid.transpose_mulVec_apply']
    have h2 : ∀ p : Node × Node,
        pairIncid.dhM p c * t
          = ((if p.1 = c then t else 0) - (if p.2 = c then t else 0)) := by
      rintro ⟨pa, pb⟩
      by_cases hs : pa = c <;> by_cases ht : pb = c
      <;> simp [Incid.dhM, pairIncid, hs, ht, sub_mul, one_mul, zero_mul]
    calc ∑ p, pairIncid.dhM p c * t
        = ∑ p, ((if p.1 = c then t else 0) - (if p.2 = c then t else 0)) :=
          Finset.sum_congr rfl (fun p _ => h2 p)
      _ = (∑ p : Node × Node, (if p.1 = c then t else 0)) - ∑ p : Node × Node, (if p.2 = c then t else 0) :=
          Finset.sum_sub_distrib _ _
      _ = (∑ a : Node, ∑ b : Node, (if a = c then t else 0))
          - ∑ a : Node, ∑ b : Node, (if b = c then t else 0) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      _ = (∑ b : Node, t) - ∑ b : Node, t := by
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [Finset.sum_ite_eq']
            simp
          · refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_ite_eq']
            simp
      _ = 0 := by ring
  rw [Matrix.mulVec_add, hconst, add_zero]
  exact h1

/-! ## 5. P2：核刻画（ker A_h = ker G_h = 常数；binder 显式） -/

/-- 非负和归零逐项归零 -/
theorem sum_nonneg_eq_zero {ι : Type} [Fintype ι] {f : ι → ℝ}
    (h : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 0) : ∀ i, f i = 0 := by
  intro i
  have hle : f i ≤ ∑ j, f j := Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)
  rw [hs] at hle
  exact le_antisymm hle (h i)

/-- 二次型非负（hLamPD 的非负半边：x = 0 显然、x ≠ 0 走正定） -/
theorem quad_nonneg (S : PatchLSQ Node Cell BIdx Q)
    (hLamPD : ∀ (K : Cell) (q : Q) (x : Fin 2 → ℝ), x ≠ 0 → 0 < x ⬝ᵥ (S.Lam K q *ᵥ x))
    (K : Cell) (q : Q) (x : Fin 2 → ℝ) : 0 ≤ x ⬝ᵥ (S.Lam K q *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx
    simp [Matrix.mulVec_zero, dotProduct_zero_right']
  · exact le_of_lt (hLamPD K q x hx)

/-- **半正定（contract：半正定 = W_h 半正定，二次型口径）**：rform ≥ 0 -/
theorem rform_nonneg (S : PatchLSQ Node Cell BIdx Q)
    (hLamPSD : ∀ (K : Cell) (q : Q) (x : Fin 2 → ℝ), 0 ≤ x ⬝ᵥ (S.Lam K q *ᵥ x))
    (hom : ∀ (K : Cell) (q : Q), 0 < S.omega K q)
    (u : Node → ℝ) : 0 ≤ S.rform u u := by
  simp only [rform]
  apply Finset.sum_nonneg
  intro K _
  apply Finset.sum_nonneg
  intro q _
  exact mul_nonneg (le_of_lt (hom K q)) (hLamPSD K q (S.gradAt K q u))

theorem p2_psd (S : PatchLSQ Node Cell BIdx Q)
    (hLamPSD : ∀ (K : Cell) (q : Q) (x : Fin 2 → ℝ), 0 ≤ x ⬝ᵥ (S.Lam K q *ᵥ x))
    (hom : ∀ (K : Cell) (q : Q), 0 < S.omega K q)
    (u : Node → ℝ) : 0 ≤ S.E u := by
  simp only [E]
  exact mul_nonneg (by norm_num) (S.rform_nonneg hLamPSD hom u)

/-- 核心：rform(u,u) = 0 ↔ 全部重构梯度样本为零（Λ 正定 + ω>0） -/
theorem rform_self_zero_iff (S : PatchLSQ Node Cell BIdx Q)
    (hLamPD : ∀ (K : Cell) (q : Q) (x : Fin 2 → ℝ), x ≠ 0 → 0 < x ⬝ᵥ (S.Lam K q *ᵥ x))
    (hom : ∀ (K : Cell) (q : Q), 0 < S.omega K q)
    (u : Node → ℝ) :
    S.rform u u = 0 ↔ ∀ (K : Cell) (q : Q), S.gradAt K q u = 0 := by
  constructor
  · intro h
    have hterm : ∀ (K : Cell) (q : Q),
        0 ≤ S.omega K q * (S.gradAt K q u ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q u)) := by
      intro K q
      exact mul_nonneg (le_of_lt (hom K q)) (S.quad_nonneg hLamPD K q (S.gradAt K q u))
    have hK : ∀ K : Cell, ∑ q : Q,
        S.omega K q * (S.gradAt K q u ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q u)) = 0 := by
      apply sum_nonneg_eq_zero (fun K => Finset.sum_nonneg (fun q _ => hterm K q))
      simpa [rform] using h
    intro K q
    have hq := sum_nonneg_eq_zero (fun q' => hterm K q') (hK K) q
    have homega : S.omega K q ≠ 0 := ne_of_gt (hom K q)
    have hquad : S.gradAt K q u ⬝ᵥ (S.Lam K q *ᵥ S.gradAt K q u) = 0 := by
      rw [mul_eq_zero] at hq
      cases hq with
      | inl hh => exact absurd hh homega
      | inr hh => exact hh
    by_contra hg
    have hpos := hLamPD K q (S.gradAt K q u) hg
    rw [hquad] at hpos
    exact lt_irrefl 0 hpos
  · intro h
    simp only [rform]
    refine Finset.sum_eq_zero (fun K _ => ?_)
    refine Finset.sum_eq_zero (fun q _ => ?_)
    rw [h K q]
    simp [dotProduct]

/-- **ker A_h = ker G_h**（contract 字面）：r(u) = 0 ↔ 全部 g_{Kq}(u) = 0 -/
theorem p2_kerA_eq_kerG (S : PatchLSQ Node Cell BIdx Q)
    (hLamPD : ∀ (K : Cell) (q : Q) (x : Fin 2 → ℝ), x ≠ 0 → 0 < x ⬝ᵥ (S.Lam K q *ᵥ x))
    (hom : ∀ (K : Cell) (q : Q), 0 < S.omega K q)
    (u : Node → ℝ) :
    S.rvec u = 0 ↔ ∀ (K : Cell) (q : Q), S.gradAt K q u = 0 := by
  constructor
  · intro h
    have h1 : S.rform u u = 0 := by
      rw [S.rform_self_eq u, h]
      simp
    exact (S.rform_self_zero_iff hLamPD hom u).mp h1
  · intro h
    funext c
    simp only [rvec, rform]
    refine Finset.sum_eq_zero (fun K _ => ?_)
    refine Finset.sum_eq_zero (fun q _ => ?_)
    rw [h K q]
    simp [dotProduct]

theorem p2_E_zero_iff (S : PatchLSQ Node Cell BIdx Q)
    (hLamPD : ∀ (K : Cell) (q : Q) (x : Fin 2 → ℝ), x ≠ 0 → 0 < x ⬝ᵥ (S.Lam K q *ᵥ x))
    (hom : ∀ (K : Cell) (q : Q), 0 < S.omega K q)
    (u : Node → ℝ) :
    S.E u = 0 ↔ ∀ (K : Cell) (q : Q), S.gradAt K q u = 0 := by
  simp only [E]
  constructor
  · intro h
    have h1 : S.rform u u = 0 := by
      rw [mul_eq_zero] at h
      cases h with
      | inl hh => exact absurd hh (by norm_num)
      | inr hh => exact hh
    exact (S.rform_self_zero_iff hLamPD hom u).mp h1
  · intro h
    rw [(S.rform_self_zero_iff hLamPD hom u).mpr h]
    ring

/-- **ker G_h = 常数**（完全配对集：z = 0 ↔ 全场同值；无连通性赌注） -/
theorem p2_kerGh_eq_const (u : Node → ℝ) :
    pairIncid.zOf u = 0 ↔ ∀ i j : Node, u i = u j := by
  constructor
  · intro h i j
    have h0 := congrFun h (i, j)
    simp only [Incid.zOf, pairIncid, Pi.zero_apply] at h0
    exact (sub_eq_zero.mp h0).symm
  · intro h
    funext p
    show u p.2 - u p.1 = 0
    rw [h p.2 p.1]
    ring

/-- 常数场是核元（常数复现；无条件半边） -/
theorem p2_const_in_kerA (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (c : ℝ) : S.rvec (fun _ => c) = 0 := by
  funext a
  simp only [rvec, rform]
  refine Finset.sum_eq_zero (fun K _ => ?_)
  refine Finset.sum_eq_zero (fun q _ => ?_)
  rw [S.gradAt_const hwsupp hconstbasis K q c]
  simp [dotProduct]

/-- **ker A_h = 常数（承重 binder `hjoint`）**：条件定理——spec §6.1 联合零模未证断言，
不许当无条件 pass。hjoint：全部重构梯度样本为零 ⇒ 数据全场同值（unisolvency/零模刚性）。 -/
theorem p2_kernel_char (S : PatchLSQ Node Cell BIdx Q)
    (hLamPD : ∀ (K : Cell) (q : Q) (x : Fin 2 → ℝ), x ≠ 0 → 0 < x ⬝ᵥ (S.Lam K q *ᵥ x))
    (hom : ∀ (K : Cell) (q : Q), 0 < S.omega K q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (hjoint : ∀ u : Node → ℝ, (∀ (K : Cell) (q : Q), S.gradAt K q u = 0) → ∀ i j : Node, u i = u j)
    (u : Node → ℝ) :
    S.rvec u = 0 ↔ ∀ i j : Node, u i = u j := by
  constructor
  · intro h
    exact hjoint u ((S.p2_kerA_eq_kerG hLamPD hom u).mp h)
  · intro h
    funext c
    have hu : u = fun _ => u c := funext (fun i => h i c)
    rw [hu]
    exact congrFun (S.p2_const_in_kerA hwsupp hconstbasis (u c)) c

/-- **contract 字面：ker A_h = ker G_h**（hjoint 下；两刻画链合） -/
theorem p2_kerA_eq_kerGh (S : PatchLSQ Node Cell BIdx Q)
    (hLamPD : ∀ (K : Cell) (q : Q) (x : Fin 2 → ℝ), x ≠ 0 → 0 < x ⬝ᵥ (S.Lam K q *ᵥ x))
    (hom : ∀ (K : Cell) (q : Q), 0 < S.omega K q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (hconstbasis : ∀ K : Cell, ∃ a0 : BIdx → ℝ,
      (∀ i ∈ S.patch K, (S.V K *ᵥ a0) i = 1) ∧ (∀ q : Q, S.gradB K q *ᵥ a0 = 0))
    (hjoint : ∀ u : Node → ℝ, (∀ (K : Cell) (q : Q), S.gradAt K q u = 0) → ∀ i j : Node, u i = u j)
    (u : Node → ℝ) :
    S.rvec u = 0 ↔ pairIncid.zOf u = 0 := by
  rw [S.p2_kernel_char hLamPD hom hwsupp hconstbasis hjoint u, p2_kerGh_eq_const]

/-! ## 6. P3：LSQ 复现（多项式精确；权重不进一致性） -/

/-- **LSQ 正规方程（实际方程）**：G_K c_K(u) = Vᵀ(w ⊙ u)（gram_mulVec 见 §2） -/
theorem lsq_normal_eq (S : PatchLSQ Node Cell BIdx Q) (K : Cell) (u : Node → ℝ) :
    S.gram K *ᵥ S.cOf K u = S.rhs K u := by
  have h : gramOf S.V S.w K *ᵥ (S.ginv K *ᵥ S.rhs K u) = S.rhs K u := S.hginv' K (S.rhs K u)
  simpa [gram, cOf] using h

/-- **LSQ 复现引理（P3 核心）**：u|_patch = V a ⇒ c_K(u) = a（前提仅：数据来自基 + poised；
权重值不进一致性） -/
theorem p3_repro_coeff (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (K : Cell) (u : Node → ℝ) (a : BIdx → ℝ)
    (hu : ∀ i ∈ S.patch K, u i = (S.V K *ᵥ a) i) :
    S.cOf K u = a := by
  have hr : S.rhs K u = S.rhs K (S.V K *ᵥ a) := by
    funext b
    simp only [rhs]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ S.patch K
    · rw [hu i hi]
    · rw [hwsupp K i hi]
      ring
  have hg : S.gram K *ᵥ a = S.rhs K (S.V K *ᵥ a) := S.gram_mulVec K a
  calc S.cOf K u
      = S.ginv K *ᵥ S.rhs K u := rfl
    _ = S.ginv K *ᵥ (S.gram K *ᵥ a) := by rw [hr, hg]
    _ = a := by
        have h2 : S.ginv K *ᵥ (gramOf S.V S.w K *ᵥ a) = a := S.hginv K a
        simpa [gram] using h2

/-- 复现 ⇒ 重构梯度样本 = 多项式真梯度 -/
theorem p3_repro_grad (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (K : Cell) (q : Q) (u : Node → ℝ) (a : BIdx → ℝ)
    (hu : ∀ i ∈ S.patch K, u i = (S.V K *ᵥ a) i) :
    S.gradAt K q u = S.gradB K q *ᵥ a := by
  simp only [gradAt, S.p3_repro_coeff hwsupp K u a hu]

/-- 复现 ⇒ E_K = 求积层精确能量（积分层需 deg Q ≥ 2(k−1)+deg Λ 求积精确——D 类缺口，
如实标注，不在本探针） -/
theorem p3_repro_energy (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (K : Cell) (u : Node → ℝ) (a : BIdx → ℝ)
    (hu : ∀ i ∈ S.patch K, u i = (S.V K *ᵥ a) i) :
    S.eK K u = (1/2 : ℝ) * ∑ q : Q,
      S.omega K q * ((S.gradB K q *ᵥ a) ⬝ᵥ (S.Lam K q *ᵥ (S.gradB K q *ᵥ a))) := by
  simp only [eK]
  congr 1
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [S.p3_repro_grad hwsupp K q u a hu]

/-! ## 7. P4：权重不进一致性（无手调参数；scale 不变性） -/

/-- **P4（G6）**：复现对任意权重值成立——hypotheses 不含 w 的正值性/形状；
权重只进 σ_min（条件数），不进一致性。 -/
theorem p4_repro_any_weights (S : PatchLSQ Node Cell BIdx Q)
    (hwsupp : ∀ (K : Cell) (i : Node), i ∉ S.patch K → S.w K i = 0)
    (K : Cell) (u : Node → ℝ) (a : BIdx → ℝ)
    (hu : ∀ i ∈ S.patch K, u i = (S.V K *ᵥ a) i) :
    S.cOf K u = a :=
  S.p3_repro_coeff hwsupp K u a hu

/-- **P4：权重缩放不变**——w → λw、ginv → λ⁻¹ginv ⇒ LSQ 系数不变
（权重形状/半径是条件数参数、不是精度参数的定理化） -/
theorem p4_weight_scale_invariant (S : PatchLSQ Node Cell BIdx Q)
    (K : Cell) (lam : ℝ) (hlam : lam ≠ 0) (u : Node → ℝ) :
    ((lam⁻¹) • S.ginv K) *ᵥ (fun a => ∑ i, S.V K i a * (lam * S.w K i) * u i) = S.cOf K u := by
  have hscal : (fun a => ∑ i, S.V K i a * (lam * S.w K i) * u i) = lam • S.rhs K u := by
    funext a
    simp only [rhs, Pi.smul_apply, smul_eq_mul]
    have hpt : ∀ i : Node, S.V K i a * (lam * S.w K i) * u i
        = lam * (S.V K i a * S.w K i * u i) := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.mul_sum]
  have hginv : ((lam⁻¹) • S.ginv K) *ᵥ (lam • S.rhs K u)
      = ((lam⁻¹) * lam) • (S.ginv K *ᵥ S.rhs K u) := by
    rw [mulVec_smul_right]
    have h2 : ((lam⁻¹) • S.ginv K) *ᵥ S.rhs K u = (lam⁻¹) • (S.ginv K *ᵥ S.rhs K u) :=
      mulVec_smul_left (lam⁻¹) (S.ginv K) (S.rhs K u)
    rw [h2, smul_smul, mul_comm lam (lam⁻¹)]
  rw [hscal, hginv]
  have h1 : ((lam⁻¹) * lam : ℝ) = 1 := inv_mul_cancel₀ hlam
  rw [h1, one_smul]
  rfl

end PatchLSQ

/-! ## 8. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeHke2.sum_evec
#print axioms ProbeHke2.sum_evec_one
#print axioms ProbeHke2.Incid.dhM_row
#print axioms ProbeHke2.Incid.dhM_row_sum_zero
#print axioms ProbeHke2.Incid.zOf_eq_ghM_mulVec
#print axioms ProbeHke2.Incid.p1b_boundary_one_sided
#print axioms ProbeHke2.PatchLSQ.p1_grad_polar
#print axioms ProbeHke2.PatchLSQ.p1_r_eq_DhT_fhat
#print axioms ProbeHke2.PatchLSQ.p1_fhat_two_end_antisym
#print axioms ProbeHke2.PatchLSQ.p1_r_eq_GhT_phi
#print axioms ProbeHke2.PatchLSQ.p1_Gh_eq_neg_Dh
#print axioms ProbeHke2.PatchLSQ.p1_z_eq_Gh_mulVec
#print axioms ProbeHke2.PatchLSQ.p1_cell_balance
#print axioms ProbeHke2.PatchLSQ.p1_sum_zero
#print axioms ProbeHke2.PatchLSQ.p1_Ah_symm
#print axioms ProbeHke2.PatchLSQ.p1_fhat_nonunique
#print axioms ProbeHke2.PatchLSQ.p2_psd
#print axioms ProbeHke2.PatchLSQ.p2_kerA_eq_kerG
#print axioms ProbeHke2.PatchLSQ.p2_kerGh_eq_const
#print axioms ProbeHke2.PatchLSQ.p2_const_in_kerA
#print axioms ProbeHke2.PatchLSQ.p2_kernel_char
#print axioms ProbeHke2.PatchLSQ.p2_kerA_eq_kerGh
#print axioms ProbeHke2.PatchLSQ.p2_E_zero_iff
#print axioms ProbeHke2.PatchLSQ.lsq_normal_eq
#print axioms ProbeHke2.PatchLSQ.p3_repro_coeff
#print axioms ProbeHke2.PatchLSQ.p3_repro_grad
#print axioms ProbeHke2.PatchLSQ.p3_repro_energy
#print axioms ProbeHke2.PatchLSQ.p4_repro_any_weights
#print axioms ProbeHke2.PatchLSQ.p4_weight_scale_invariant

/-!
## 9. 变异测试与判定记录

**P1-10（canonical cell-面分解 F_{K,σ} = −F_{L,σ}）= 反例（refute，A 类）**：
patch LSQ 的 E_K 依赖两环 patch 顶点 d ∉ K ⇒ ∂E_K/∂u_d ≠ 0 而 K 的面变量不变
⇒ 逐胞面通量分解不存在；全局分解存在但非唯一（`p1_fhat_nonunique` 已证）。
反例方向（留给证反代理）：最小实例 = 三角形 K（3 顶点）+ 一环邻胞顶点 d，k=1 LSQ
（V = [1,x,y] 设计矩阵、正权重、Λ=I、两点以上求积），取 u ≡ 0 与 u' = e_d：
K 的面变量 z|_{faces(K)} 相同（皆 0），但 E_K(u') > 0 ⇒ E_K 不经 K 的面变量分解。

变异测试记录见 `mutation-test.log`（fhat 常数 ½ → ⅓ ⇒ p1_r_eq_DhT_fhat 变红）。
-/
