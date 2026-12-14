import Mathlib

/-!
# probe/energy/mim-2/probe.lean —— SpecGram-k2（可判定谱界 MFD Gram 能量）P1–P4 形式化验证

候选规格 `probe/energy/mim-2/spec.md`；脱离 Lean 的数学论证 `proof-sketch.md`（规则 1 先行）。
契约口径（全程一致，**禁用「F = ∂E/∂u」旧口径**）：
**z = G_h u（有向面变量）· φ = ∂E/∂z（面共轭）· r = ∇_u E = G_h^T φ（单元残差）·
P1 = 显式构造 F̂ 并证 r = D_h^T F̂（面局部单值、两端反号、边界面单侧项）**——
链式法则本身不给出这个分解。SPD 口径：A_h = G_h^T W_h G_h；对称 = W 对称、半正定 = W 半正定；
严格正定须核刻画 ker A_h = ker G_h = 常数（周期/Neumann = PSD + 常数核；零均值商空间才谈 SPD）。
均匀稳定 = 对参考离散 H1/Gram 的广义特征值下界，**禁裸欧氏 λ_min**——本探针对象是 P4
可判定谱界证书（σ_* M_K ⪯ A_K ⪯ σ^* M_K 的 1^⊥ 合同正定，广义 Rayleigh 口径见证）。

**mim-2 实际方程（spec energy 节字面，非简化替身）**：
`E(u) = ½ Σ_K U_Kᵀ [N_K + S_{τ_K}] U_K`（`Eu`）；`U_K` = 面基矩（每面 u⁰ 均值 + u¹ 一阶中心矩）；
`N_K = G_Kᵀ M_{1,K} G_K`（`N`；G_K = 对 P₂(K) 精确的矩匹配梯度 `G = gradD · R`，LS 重建）；
`S_τ = τ·S_0`（`STau`），`S_0 = Gram_{L²(∂K)}(Π_{C_K^⊥}) = Πᵀ M_K Π`（`S0`；M_K = 面矩 L²(∂K) Gram）；
`A_K(τ) = N_K + S_τ`（`A`）；`τ_K = argmax`（`IsTauChoice`：有理网格 `Tspec` = {2^j : j = −10..10}
上最大化 certified σ_*、平手取小）；`certified = Pᵀ(A − σ_* M)P ≻ 0 ∧ Pᵀ(σ^* M − A)P ≻ 0`
（`certBand`；σ_* = 1/10、σ^* = 10 显式有理常数，`R2`）。

## 契约在面基未知上的实例化（mim-1 探针同口径，显式声明）

u = 全局面基矩（Face × Fin 2）；z = G_h u = 逐胞 gather（`zOf`；gather 无符号，ε 的定向作用在
通量/胞残差层）；φ = A_K z_K（`phi`，spec fluxRule φ_{K,σ} = ((N_K+S_{τ_K})U_K)_σ 显式收缩式）；
r = G_h^T φ（`p1_fhat_eq_GhT_phi`）；**F̂（显式构造）= 单值界面通量** = 同一共享面变量两侧局部共轭的
链式合成 `Σ_{K∋σ} φ_{K,σ,j}`（`fhat`），其 = ∇_u E 由一阶变分证明（`p1_grad_E`，对称即势，binder
hsym）+ 梯度唯一（`p1_grad_unique`）；**胞残差 rCell := D_h^T F̂**（`p1_rCell_eq_DhT_fhat`，逐矩
incidence 收缩）。两端反号 = ε_{Kσ} = −ε_{Lσ} 作用在同一个数 F̂ 上（`p1_two_end_antisym`）；
边界面单侧项（`p1_boundary_single_sided`）；望远镜 Σ_K rCell = 边界项（`p1_conservation`/
`p1_telescope_closed`）。逐胞共轭 φ_{K,σ}、φ_{L,σ} 一般不相等——「单值」的严格形态是链式合成 F̂；
spec conservation 省略的两步构造在此显式化（任务书：链式法则本身不给出这个分解）。

## binder 账本（binder = 条件定理，不许当无条件 pass）

`Loc` 结构字段：hW（LS 权 Gram ≻ 0）· hMomInj（unisolvency）· hM1（P₁² Gram ≻ 0）·
hP/hPk（Π 幂等 + ker Π = C_K = im Mom 精确）· hL（M_K Gram ≻ 0）· hτ（0 < τ）。
定理级 binder：hsym（A_K 对称）· hshape/hface（ε ∈ {0,±1}、两胞反号）· hpd（局部块 PosDef，
契约 ker A_h = ker G_h 侧）· hAk（全局块 = 局部 A(τ)）· hMom0（Mom·e₀ = 常数迹 ctr）·
hprop（网格连通传播：逐胞常数迹 ⇒ 全局常数）· hexact/hq（P3 通量精确链）。均为网格/几何/
格式定义级要求，严格弱于结论。

变异测试（规则 8）：`Eu` 常数 1/2 → 1/3 ⇒ `p1_grad_E` 变红（mutation-test.log）。
域外（如实声明）：Suite 数值红灯（R2 逐胞腔判定、畸变族均匀性）· h 一致广义特征值下界 ·
k>2 升阶 · Schur 凝聚核（spec 明示可选）· LDLᵀ 分母膨胀可行性。0 `sorry`/`admit`/自定义 `axiom`。
-/

set_option maxHeartbeats 600000

namespace ProbeMim2

open Matrix

/-! ## 0. 关联层：ε 形状、D_h / D_h^T、两胞反号、边界面单侧、望远镜 -/

section Incidence

variable {Cell Face : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Face] [DecidableEq Face]

/-- 有向关联 `(D_h c)_σ = Σ_K ε_{Kσ} c_K`（契约 D_h：面 ← 胞）。 -/
def Dh (eps : Cell → Face → ℝ) (c : Cell → ℝ) : Face → ℝ := fun σ => ∑ K, eps K σ * c K

/-- incidence 转置 `(D_h^T f)_K = Σ_σ ε_{Kσ} f_σ`（契约 D_h^T：胞残差 ← 面通量）。 -/
def DT (eps : Cell → Face → ℝ) (f : Face → ℝ) : Cell → ℝ := fun K => ∑ σ, eps K σ * f σ

/-- 逐矩分量的 incidence 转置（面基矩 j ∈ Fin 2 各自携带同一 incidence）。 -/
def DT2 (eps : Cell → Face → ℝ) (f : Face × Fin 2 → ℝ) : Cell → Fin 2 → ℝ :=
  fun K j => ∑ σ : Face, eps K σ * f (σ, j)

/-- incidence 矩阵 `Dm`（K,σ ↦ ε_{Kσ}）。 -/
def Dm (eps : Cell → Face → ℝ) : Matrix Cell Face ℝ := fun K σ => eps K σ

/-- 伴随恒等式 `⟨D_h^T f, c⟩ = ⟨f, D_h c⟩`（无假设）。 -/
theorem DT_dot_eq (eps : Cell → Face → ℝ) (f : Face → ℝ) (c : Cell → ℝ) :
    DT eps f ⬝ᵥ c = f ⬝ᵥ Dh eps c := by
  have h1 : DT eps f ⬝ᵥ c = ∑ K : Cell, ∑ σ : Face, (eps K σ * f σ) * c K := by
    simp only [DT, dotProduct, Finset.sum_mul]
  have h2 : f ⬝ᵥ Dh eps c = ∑ σ : Face, ∑ K : Cell, f σ * (eps K σ * c K) := by
    simp only [Dh, dotProduct, Finset.mul_sum]
  have hswap : (∑ K : Cell, ∑ σ : Face, (eps K σ * f σ) * c K)
      = (∑ σ : Face, ∑ K : Cell, (eps K σ * f σ) * c K) := Finset.sum_comm
  rw [h1, h2, hswap]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun K _ => by ring

/-- 内部面：至少两胞共面。 -/
def Interior (eps : Cell → Face → ℝ) (σ : Face) : Prop :=
  ∃ K L : Cell, K ≠ L ∧ eps K σ ≠ 0 ∧ eps L σ ≠ 0

/-- 边界面：恰一胞持有该面（单侧项）。 -/
def Boundary (eps : Cell → Face → ℝ) (σ : Face) : Prop :=
  ∃! K : Cell, eps K σ ≠ 0

variable {eps : Cell → Face → ℝ}

-- ε 取值 ∈ {0,±1}（面法向定向约定）；两胞反号：同一面任两持有胞的定向系数互为相反数。
--（hshape/hface 为显式 binder：定理签名内可见，不走 section variable 只入签名的规则。）

/-- 一个面至多两胞持有（两胞反号 + {0,±1} 形状的推论）。 -/
theorem nonzero_at_most_two (hface : ∀ (σ : Face) (K L : Cell), K ≠ L → eps K σ ≠ 0 →
    eps L σ ≠ 0 → eps K σ = -eps L σ)
    {σ : Face} {K L M : Cell}
    (hK : eps K σ ≠ 0) (hL : eps L σ ≠ 0) (hM : eps M σ ≠ 0)
    (hKL : K ≠ L) (hKM : K ≠ M) (hLM : L ≠ M) : False := by
  have h1 : eps K σ = -eps L σ := hface σ K L hKL hK hL
  have h2 : eps K σ = -eps M σ := hface σ K M hKM hK hM
  have h3 : eps L σ = -eps M σ := hface σ L M hLM hL hM
  have h4 : eps L σ = -eps L σ := by linarith
  have h5 : eps L σ = 0 := by linarith
  exact hL h5

/-- 内部面列和为 0（成对相消，恒等式级）。 -/
theorem sum_eps_interior (hshape : ∀ (K : Cell) (σ : Face), eps K σ = 0 ∨ eps K σ = 1 ∨ eps K σ = -1)
    (hface : ∀ (σ : Face) (K L : Cell), K ≠ L → eps K σ ≠ 0 →
      eps L σ ≠ 0 → eps K σ = -eps L σ)
    {σ : Face} (h : Interior eps σ) :
    ∑ K : Cell, eps K σ = 0 := by
  obtain ⟨K, L, hKL, hK, hL⟩ := h
  have hrest : ∀ M : Cell, M ≠ K → M ≠ L → eps M σ = 0 := by
    intro M hMK hML
    by_contra hne
    exact nonzero_at_most_two hface hK hL hne hKL (Ne.symm hMK) (Ne.symm hML)
  have hsum : ∑ M : Cell, eps M σ = eps K σ + eps L σ := by
    rw [← Finset.add_sum_erase (a := K) (s := (Finset.univ : Finset Cell))
      (fun M : Cell => eps M σ) (Finset.mem_univ K)]
    rw [← Finset.add_sum_erase (a := L) (s := (Finset.univ : Finset Cell).erase K)
      (fun M : Cell => eps M σ)
      (Finset.mem_erase.mpr ⟨hKL.symm, Finset.mem_univ L⟩)]
    have hz : (∑ M ∈ ((Finset.univ : Finset Cell).erase K).erase L, eps M σ) = 0 := by
      apply Finset.sum_eq_zero
      intro M hM
      simp only [Finset.mem_erase] at hM
      rw [hrest M hM.2.1 hM.1]
    rw [← add_assoc, hz, add_zero]
  rw [hsum, hface σ K L hKL hK hL]
  ring

/-- **P1 边界面单侧项**：σ 只被 K₀ 持有 ⇒ 其余胞的通量贡献恒为 0（单侧进一胞）。 -/
theorem p1_boundary_single_sided {σ : Face} {K₀ L : Cell} {f : Face × Fin 2 → ℝ} {j : Fin 2}
    (h : ∀ K : Cell, K ≠ K₀ → eps K σ = 0) (hL : L ≠ K₀) :
    eps L σ * f (σ, j) = 0 := by
  rw [h L hL, zero_mul]

/-- **P1 两端反号（恒等式级、全自由度）**：同一数 F̂_σ 两端共享，贡献互为相反数。 -/
theorem p1_two_end_antisym (hface : ∀ (σ : Face) (K L : Cell), K ≠ L → eps K σ ≠ 0 →
    eps L σ ≠ 0 → eps K σ = -eps L σ)
    {σ : Face} {K L : Cell} {f : Face × Fin 2 → ℝ} {j : Fin 2}
    (hKL : K ≠ L) (hK : eps K σ ≠ 0) (hL : eps L σ ≠ 0) :
    eps K σ * f (σ, j) + eps L σ * f (σ, j) = 0 := by
  rw [hface σ K L hKL hK hL]
  ring

/-- **P1 望远镜（全局守恒）**：Σ_K rCell_K = Σ_σ (列和)·F̂_σ（内部面成对相消后 = 边界项）。 -/
theorem p1_conservation
    (fhat : Face × Fin 2 → ℝ) (rCell : Cell → Fin 2 → ℝ)
    (hr : ∀ K j, rCell K j = ∑ σ, eps K σ * fhat (σ, j)) (j : Fin 2) :
    ∑ K : Cell, rCell K j = ∑ σ : Face, (∑ K : Cell, eps K σ) * fhat (σ, j) := by
  simp only [hr]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => (Finset.sum_mul _ _ _).symm

/-- 闭网格（每面列和 0）⇒ Σ_K rCell_K = 0（无源相容）。 -/
theorem p1_telescope_closed
    (fhat : Face × Fin 2 → ℝ) (rCell : Cell → Fin 2 → ℝ)
    (hr : ∀ K j, rCell K j = ∑ σ, eps K σ * fhat (σ, j))
    (hzero : ∀ σ : Face, ∑ K : Cell, eps K σ = 0) (j : Fin 2) :
    ∑ K : Cell, rCell K j = 0 := by
  rw [p1_conservation fhat rCell hr j]
  exact Finset.sum_eq_zero fun σ _ => by rw [hzero σ, zero_mul]

end Incidence

/-! ## 1. 局部 mim-2 代数：矩提升、LS 重建、G_K、N_K = GᵀM₁G、S_τ = τ·ΠᵀM_KΠ、A_K(τ) -/

section LocalAlg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! 逐项小引理（rfl 级；绕矩阵乘实例坑 #34：不依赖库 `mul_apply`/`mulVec_mulVec`）。 -/

lemma entryMul {l m n : Type*} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (i : l) (j : n) : (A * B) i j = ∑ k : m, A i k * B k j := rfl

lemma entryMulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (v : n → ℝ) (i : m) :
    (M *ᵥ v) i = ∑ j : n, M i j * v j := rfl

lemma entrySMul {m n : Type*} (c : ℝ) (A : Matrix m n ℝ) (i : m) (j : n) :
    (c • A) i j = c * A i j := rfl

lemma entryTranspose {m n : Type*} (A : Matrix m n ℝ) (i : n) (j : m) : Aᵀ i j = A j i := rfl

/-- 两项矩阵乘的 mulVec 展开（逐项代数，不依赖库 rewrite；矩形版）。 -/
lemma expand_mulVec {l m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : n → ℝ) :
    (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) := by
  funext i
  simp only [entryMulVec, entryMul]
  have hl : (∑ j : n, (∑ k : m, A i k * B k j) * x j)
      = ∑ j : n, ∑ k : m, A i k * B k j * x j :=
    Finset.sum_congr rfl (fun j _ => Finset.sum_mul _ _ _)
  have hr : (∑ k : m, A i k * ∑ j : n, B k j * x j)
      = ∑ k : m, ∑ j : n, A i k * (B k j * x j) :=
    Finset.sum_congr rfl (fun k _ => Finset.mul_sum _ _ _)
  have hswap : (∑ j : n, ∑ k : m, A i k * B k j * x j)
      = (∑ k : m, ∑ j : n, A i k * B k j * x j) := Finset.sum_comm
  rw [hl, hr, hswap]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- `Mom · (c·e₀)` 的逐点形（局部小引理）。 -/
lemma mulVec_e0 (Mom : Matrix ι (Fin 6) ℝ) (c : ℝ) (i : ι) :
    (Mom *ᵥ (fun k : Fin 6 => if k = 0 then c else 0)) i = c * Mom i 0 := by
  have h : (Mom *ᵥ (fun k : Fin 6 => if k = 0 then c else 0)) i
      = ∑ k : Fin 6, Mom i k * (if k = 0 then c else 0) := by
    rw [entryMulVec]
  rw [h, Finset.sum_eq_single (0 : Fin 6)]
  · exact mul_comm _ _
  · intro b _ hb
    rw [if_neg hb, mul_zero]
  · intro habs
    exact absurd (Finset.mem_univ (0 : Fin 6)) habs

/-! ### 1.0 形式梯度 gradD（P₂ → P₁² 单项式系数；核 = span{e₀}） -/

/-- 形式梯度 `gradD : R⁶ → R⁶`：列 = P₂ 单项式 (1,x,y,x²,xy,y²)，
行 = (e₁·1, e₁·x, e₁·y, e₂·1, e₂·x, e₂·y) 的系数。 -/
def gradD : Matrix (Fin 6) (Fin 6) ℝ := fun i j =>
  if i = 0 ∧ j = 1 then 1
  else if i = 1 ∧ j = 3 then 2
  else if i = 2 ∧ j = 4 then 1
  else if i = 3 ∧ j = 2 then 1
  else if i = 4 ∧ j = 4 then 1
  else if i = 5 ∧ j = 5 then 2
  else 0

theorem gradD_mulVec (a : Fin 6 → ℝ) :
    gradD *ᵥ a = fun i =>
      if i = 0 then a 1
      else if i = 1 then 2 * a 3
      else if i = 2 then a 4
      else if i = 3 then a 2
      else if i = 4 then a 4
      else 2 * a 5 := by
  funext i
  rw [entryMulVec]
  fin_cases i <;> simp [gradD]

/-- 常数恰是 ∇ 的核：`gradD a = 0 ↔ a 1 = a 2 = a 3 = a 4 = a 5 = 0`（dim = 1）。 -/
theorem p2_grad_kernel (a : Fin 6 → ℝ) :
    gradD *ᵥ a = 0 ↔ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 := by
  rw [gradD_mulVec]
  constructor
  · intro h
    have h0 : (0 : ℝ) = a 1 := by have := congrFun h 0; simpa using this.symm
    have h1 : (0 : ℝ) = 2 * a 3 := by have := congrFun h 1; simpa using this.symm
    have h2 : (0 : ℝ) = a 4 := by have := congrFun h 2; simpa using this.symm
    have h3 : (0 : ℝ) = a 2 := by have := congrFun h 3; simpa using this.symm
    have h4 : (0 : ℝ) = a 4 := by have := congrFun h 4; simpa using this.symm
    have h5 : (0 : ℝ) = 2 * a 5 := by have := congrFun h 5; simpa using this.symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have : a 3 = 0 := by nlinarith
      linarith
    · linarith
    · have : a 5 = 0 := by nlinarith
      linarith
  · intro ⟨h1, h2, h3, h4, h5⟩
    funext i
    fin_cases i <;> simp [h1, h2, h3, h4, h5]

/-- 核的张量形式：`gradD a = 0 ↔ ∃ c, a = c • e₀`。 -/
theorem p2_grad_kernel_span (a : Fin 6 → ℝ) :
    gradD *ᵥ a = 0 ↔ ∃ c : ℝ, a = fun i => if i = 0 then c else 0 := by
  rw [p2_grad_kernel]
  constructor
  · intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨a 0, ?_⟩
    funext i
    fin_cases i <;> simp [h1, h2, h3, h4, h5]
  · intro ⟨c, hc⟩
    subst hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-! ### 1.1 局部数据捆绑（binder 显式）与 mim-2 实际方程 -/

/-- mim-2 局部数据 + 全部几何/格式 binder（binder = 条件定理的显式前提）。 -/
structure Loc (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- 矩提升 Mom：P₂ 单项式 → 面基矩 -/
  Mom : Matrix ι (Fin 6) ℝ
  /-- LS 权 Gram -/
  W : Matrix ι ι ℝ
  /-- P₁(K)² Gram -/
  M1 : Matrix (Fin 6) (Fin 6) ℝ
  /-- Π_{C_K^⊥} 投影 -/
  P : Matrix ι ι ℝ
  /-- 面矩 L²(∂K) Gram M_K -/
  L : Matrix ι ι ℝ
  /-- 稳定标度 τ（argmax 规则输出，见 P4） -/
  τ : ℝ
  /-- LS 权 Gram 正定 -/
  hW : W.PosDef
  /-- 矩提升单射（unisolvency） -/
  hMomInj : Function.Injective Mom.mulVec
  /-- P₁² Gram 正定 -/
  hM1 : M1.PosDef
  /-- Π 幂等 -/
  hP : P * P = P
  /-- ker Π = C_K = im Mom 精确 -/
  hPk : ∀ x : ι → ℝ, P *ᵥ x = 0 ↔ ∃ a, x = Mom *ᵥ a
  /-- M_K Gram 正定 -/
  hL : L.PosDef
  /-- τ > 0 -/
  hτ : 0 < τ

variable (S : Loc ι)

/-- LS 正规方程 Gram `Gm = Momᵀ W Mom`。 -/
def Gm : Matrix (Fin 6) (Fin 6) ℝ := S.Momᵀ * S.W * S.Mom

/-- Gm ≻ 0（W ≻ 0 + unisolvency ⇒ 唯一极小的来源）。 -/
theorem Gm_posDef : (Gm S).PosDef := by
  have h := S.hW.conjTranspose_mul_mul_same (B := S.Mom) S.hMomInj
  simpa only [Gm, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- 最小二乘重建 `R = Gm⁻¹ Momᵀ W`。 -/
noncomputable def R : Matrix (Fin 6) ι ℝ := (Gm S)⁻¹ * (S.Momᵀ * S.W)

/-- **P3 复现（LS 在多项式数据上零残差）**：`R · Mom = 1`。 -/
theorem p3_ls_exact : R S * S.Mom = 1 := by
  have hGmPos : (Gm S).PosDef := Gm_posDef S
  have hGmDet : IsUnit (Gm S).det :=
    Iff.mp (isUnit_iff_isUnit_det (Gm S)) hGmPos.isUnit
  have hcancel : (Gm S)⁻¹ * Gm S = 1 := Matrix.nonsing_inv_mul (Gm S) hGmDet
  calc R S * S.Mom = (Gm S)⁻¹ * (S.Momᵀ * S.W) * S.Mom := rfl
    _ = (Gm S)⁻¹ * ((S.Momᵀ * S.W) * S.Mom) := by rw [Matrix.mul_assoc]
    _ = (Gm S)⁻¹ * Gm S := rfl
    _ = 1 := hcancel

/-- 复现残差 = 0：多项式系数 a 由其矩精确恢复。 -/
theorem p3_reproduction_residual (a : Fin 6 → ℝ) :
    R S *ᵥ (S.Mom *ᵥ a) = a := by
  rw [← expand_mulVec, p3_ls_exact S, one_mulVec]

/-- 矩匹配梯度 `G_K U = ∇p_K(U)` 在 P₁(K)² 单项式基下的系数。 -/
noncomputable def G : Matrix (Fin 6) ι ℝ := gradD * R S

/-- **P3 梯度精确**：`G · Mom = gradD`（G_K 对 P₂(K) 精确）。 -/
theorem p3_grad_exact : G S * S.Mom = gradD := by
  simp only [G]
  rw [Matrix.mul_assoc, p3_ls_exact S, mul_one]

/-- 一致性 Gram `N_K = Gᵀ M₁ G`（spec energy 字面）。 -/
noncomputable def N : Matrix ι ι ℝ := (G S)ᵀ * S.M1 * G S

/-- N 的 mulVec 链式展开（结构等式）。 -/
theorem N_mulVec (x : ι → ℝ) : N S *ᵥ x = (G S)ᵀ *ᵥ (S.M1 *ᵥ (G S *ᵥ x)) := by
  simp only [N]
  rw [expand_mulVec, expand_mulVec]

/-- N_K 的核 = G_K 的核（M₁ ≻ 0）。 -/
theorem p2_kerN_eq_kerG (x : ι → ℝ) : N S *ᵥ x = 0 ↔ G S *ᵥ x = 0 := by
  have hNq : x ⬝ᵥ (N S *ᵥ x) = (G S *ᵥ x) ⬝ᵥ (S.M1 *ᵥ (G S *ᵥ x)) := by
    rw [N_mulVec S x, Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < (G S *ᵥ x) ⬝ᵥ (S.M1 *ᵥ (G S *ᵥ x)) := S.hM1.dotProduct_mulVec_pos hne
    have hz : x ⬝ᵥ (N S *ᵥ x) = 0 := by rw [h, dotProduct_zero]
    linarith
  · intro h
    rw [N_mulVec S x, h, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- 稳定项 `S_0 = Gram_{L²(∂K)}(Π_{C_K^⊥}) = Πᵀ M_K Π`（spec kernel 规范形）。 -/
noncomputable def S0 : Matrix ι ι ℝ := S.Pᵀ * S.L * S.P

/-- S_0 的 mulVec 链式展开（结构等式）。 -/
theorem S0_mulVec (x : ι → ℝ) : S0 S *ᵥ x = S.Pᵀ *ᵥ (S.L *ᵥ (S.P *ᵥ x)) := by
  simp only [S0]
  rw [expand_mulVec, expand_mulVec]

/-- **S_τ = τ · S_0**（spec：S_τ = τ·S_0）。 -/
noncomputable def STau : Matrix ι ι ℝ := S.τ • S0 S

/-- **ker S_0 = C_K = im Mom**（Gram 正定性 + ker Π 精确）。 -/
theorem p2_kerS0_eq_C (x : ι → ℝ) : S0 S *ᵥ x = 0 ↔ ∃ a, x = S.Mom *ᵥ a := by
  have hSq : x ⬝ᵥ (S0 S *ᵥ x) = (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) := by
    rw [S0_mulVec S x, Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  constructor
  · intro h
    by_contra hne
    have hPx : S.P *ᵥ x ≠ 0 := by
      intro hzz
      apply hne
      exact (S.hPk x).mp hzz
    have hpos : 0 < (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) := S.hL.dotProduct_mulVec_pos hPx
    have hz : x ⬝ᵥ (S0 S *ᵥ x) = 0 := by rw [h, dotProduct_zero]
    linarith
  · intro ⟨a, ha⟩
    subst ha
    have hPM : S.P *ᵥ (S.Mom *ᵥ a) = 0 := (S.hPk _).mpr ⟨a, rfl⟩
    rw [S0_mulVec S (S.Mom *ᵥ a), hPM, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **ker S_τ = C_K**（τ > 0；标度不改核）。 -/
theorem p2_kerSTau_eq_C (x : ι → ℝ) : STau S *ᵥ x = 0 ↔ ∃ a, x = S.Mom *ᵥ a := by
  have hsq : x ⬝ᵥ (S0 S *ᵥ x) = (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) := by
    rw [S0_mulVec S x, Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  have hst : x ⬝ᵥ (STau S *ᵥ x) = S.τ * (x ⬝ᵥ (S0 S *ᵥ x)) := by
    simp only [STau]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) := by
      refine S.hL.dotProduct_mulVec_pos ?_
      intro hzz
      apply hne
      exact (S.hPk x).mp hzz
    have hq : 0 < x ⬝ᵥ (STau S *ᵥ x) := by
      rw [hst, hsq]
      exact mul_pos S.hτ hpos
    rw [h] at hq
    simp at hq
  · intro ⟨a, ha⟩
    subst ha
    have hPM : S.P *ᵥ (S.Mom *ᵥ a) = 0 := (S.hPk _).mpr ⟨a, rfl⟩
    have hz : S0 S *ᵥ (S.Mom *ᵥ a) = 0 := by
      rw [S0_mulVec S (S.Mom *ᵥ a), hPM, Matrix.mulVec_zero, Matrix.mulVec_zero]
    simp only [STau]
    rw [Matrix.smul_mulVec, hz, smul_zero]

/-- 总局部矩阵 `A_K(τ) = N_K + S_τ`（spec energy 字面）。 -/
noncomputable def A : Matrix ι ι ℝ := N S + STau S

/-- A_K(τ) 半正定（N、S_τ 均 PSD）。 -/
theorem p2_A_psd (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (A S *ᵥ x) := by
  have hNq : x ⬝ᵥ (N S *ᵥ x) = (G S *ᵥ x) ⬝ᵥ (S.M1 *ᵥ (G S *ᵥ x)) := by
    rw [N_mulVec S x, Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  have hsq : x ⬝ᵥ (S0 S *ᵥ x) = (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) := by
    rw [S0_mulVec S x, Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  have hst : x ⬝ᵥ (STau S *ᵥ x) = S.τ * (x ⬝ᵥ (S0 S *ᵥ x)) := by
    simp only [STau]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hN : 0 ≤ x ⬝ᵥ (N S *ᵥ x) := by
    rw [hNq]
    exact S.hM1.posSemidef.dotProduct_mulVec_nonneg (G S *ᵥ x)
  have hS : 0 ≤ x ⬝ᵥ (STau S *ᵥ x) := by
    rw [hst, hsq]
    exact mul_nonneg (le_of_lt S.hτ)
      (S.hL.posSemidef.dotProduct_mulVec_nonneg (S.P *ᵥ x))
  have hsplit : x ⬝ᵥ (A S *ᵥ x) = x ⬝ᵥ (N S *ᵥ x) + x ⬝ᵥ (STau S *ᵥ x) := by
    simp only [A, Matrix.add_mulVec, dotProduct_add]
  rw [hsplit]
  exact add_nonneg hN hS

/-- **P2 核维数判据（局部，任意 τ > 0，mim-2 spec kernel 节）**：
`ker(N_K + τ S_0) = Z_K ∩ C_K = span{U(1)}`，dim = 1（Z∩C 交论证）。常数迹 `u1 = Mom·e₀`。 -/
theorem p2_kerAτ_eq_const_local {τ : ℝ} (hτ : 0 < τ) (x : ι → ℝ) :
    (N S + τ • S0 S) *ᵥ x = 0 ↔
      ∃ c : ℝ, x = fun i => c * ((S.Mom *ᵥ (fun k => if k = 0 then (1 : ℝ) else 0)) i) := by
  have hNq : x ⬝ᵥ (N S *ᵥ x) = (G S *ᵥ x) ⬝ᵥ (S.M1 *ᵥ (G S *ᵥ x)) := by
    rw [N_mulVec S x, Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  have hsq : x ⬝ᵥ (S0 S *ᵥ x) = (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) := by
    rw [S0_mulVec S x, Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  have hst : x ⬝ᵥ (τ • (S0 S *ᵥ x)) = τ * (x ⬝ᵥ (S0 S *ᵥ x)) := by
    rw [dotProduct_smul, smul_eq_mul]
  have hq : x ⬝ᵥ ((N S + τ • S0 S) *ᵥ x)
      = x ⬝ᵥ (N S *ᵥ x) + x ⬝ᵥ (τ • (S0 S *ᵥ x)) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec]
  have hnonneg : 0 ≤ (G S *ᵥ x) ⬝ᵥ (S.M1 *ᵥ (G S *ᵥ x)) :=
    S.hM1.posSemidef.dotProduct_mulVec_nonneg (G S *ᵥ x)
  have hnonneg2 : 0 ≤ (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) :=
    S.hL.posSemidef.dotProduct_mulVec_nonneg (S.P *ᵥ x)
  constructor
  · intro h
    have hdot : x ⬝ᵥ ((N S + τ • S0 S) *ᵥ x) = 0 := by rw [h, dotProduct_zero]
    rw [hq, hst, hNq, hsq] at hdot
    have hN0 : (G S *ᵥ x) ⬝ᵥ (S.M1 *ᵥ (G S *ᵥ x)) = 0 := by nlinarith [hnonneg, hnonneg2, hτ]
    have hS0z : (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) = 0 := by nlinarith [hnonneg, hτ]
    have hxG : G S *ᵥ x = 0 := by
      by_contra hne
      exact (ne_of_gt (S.hM1.dotProduct_mulVec_pos hne)) hN0
    have hxP : S.P *ᵥ x = 0 := by
      by_contra hne
      exact (ne_of_gt (S.hL.dotProduct_mulVec_pos hne)) hS0z
    obtain ⟨a, ha⟩ := (S.hPk x).mp hxP
    have hDa : gradD *ᵥ a = 0 := by
      have hGx : G S *ᵥ (S.Mom *ᵥ a) = 0 := by rw [← ha]; exact hxG
      rw [← expand_mulVec, p3_grad_exact S] at hGx
      exact hGx
    obtain ⟨c, hc⟩ := (p2_grad_kernel_span a).mp hDa
    refine ⟨c, ?_⟩
    rw [ha, hc]
    funext i
    rw [mulVec_e0 S.Mom c i, mulVec_e0 S.Mom 1 i]
    ring
  · intro ⟨c, hc⟩
    subst hc
    have hA1 : (N S + τ • S0 S) *ᵥ
        (S.Mom *ᵥ (fun k : Fin 6 => if k = 0 then (1 : ℝ) else 0)) = 0 := by
      have hGu : G S *ᵥ (S.Mom *ᵥ (fun k : Fin 6 => if k = 0 then (1 : ℝ) else 0)) = 0 := by
        rw [← expand_mulVec, p3_grad_exact S]
        exact (p2_grad_kernel _).mpr ⟨by simp, by simp, by simp, by simp, by simp⟩
      have hPu : S.P *ᵥ (S.Mom *ᵥ (fun k : Fin 6 => if k = 0 then (1 : ℝ) else 0)) = 0 :=
        (S.hPk _).mpr ⟨fun k => if k = 0 then (1 : ℝ) else 0, rfl⟩
      have hNu : N S *ᵥ (S.Mom *ᵥ (fun k => if k = 0 then (1 : ℝ) else 0)) = 0 :=
        (p2_kerN_eq_kerG S _).mpr hGu
      have hS0z : S0 S *ᵥ (S.Mom *ᵥ (fun k : Fin 6 => if k = 0 then (1 : ℝ) else 0)) = 0 := by
        rw [S0_mulVec S _, hPu, Matrix.mulVec_zero, Matrix.mulVec_zero]
      have hSu : (τ • S0 S) *ᵥ (S.Mom *ᵥ (fun k : Fin 6 => if k = 0 then (1 : ℝ) else 0)) = 0 := by
        rw [Matrix.smul_mulVec, hS0z, smul_zero]
      simp only [Matrix.add_mulVec, hNu, hSu, add_zero]
    have hz : (fun i => c * ((S.Mom *ᵥ (fun k : Fin 6 => if k = 0 then (1 : ℝ) else 0)) i))
        = c • (S.Mom *ᵥ (fun k : Fin 6 => if k = 0 then (1 : ℝ) else 0)) := by
      funext i
      simp [smul_eq_mul]
    rw [hz, Matrix.mulVec_smul, hA1, smul_zero]

/-- **P2 核维数判据（A_K(τ) = N_K + S_τ 形式）**。 -/
theorem p2_kerA_eq_const_local (x : ι → ℝ) :
    A S *ᵥ x = 0 ↔
      ∃ c : ℝ, x = fun i => c * ((S.Mom *ᵥ (fun k => if k = 0 then (1 : ℝ) else 0)) i) :=
  p2_kerAτ_eq_const_local S S.hτ x

/-- **τ 不变性（mim-2 spec kernel 节）**：τ > 0 只改补空间强度，不改核。 -/
theorem p2_kerA_tau_invariant {τ' : ℝ} (hτ' : 0 < τ') (x : ι → ℝ) :
    A S *ᵥ x = 0 ↔ (N S + τ' • S0 S) *ᵥ x = 0 := by
  rw [p2_kerA_eq_const_local S x, p2_kerAτ_eq_const_local S hτ' x]

/-- **P2 零二次型 ⇒ 核（Gram 结构给正性桥）**：`x ⬝ᵥ (A x) = 0 → A x = 0`。 -/
theorem p2_quad_zero (x : ι → ℝ) (hq : x ⬝ᵥ (A S *ᵥ x) = 0) : A S *ᵥ x = 0 := by
  have hNq : x ⬝ᵥ (N S *ᵥ x) = (G S *ᵥ x) ⬝ᵥ (S.M1 *ᵥ (G S *ᵥ x)) := by
    rw [N_mulVec S x, Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  have hsq : x ⬝ᵥ (S0 S *ᵥ x) = (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) := by
    rw [S0_mulVec S x, Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  have hst : x ⬝ᵥ (STau S *ᵥ x) = S.τ * (x ⬝ᵥ (S0 S *ᵥ x)) := by
    simp only [STau]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsplit : x ⬝ᵥ (A S *ᵥ x) = x ⬝ᵥ (N S *ᵥ x) + x ⬝ᵥ (STau S *ᵥ x) := by
    simp only [A, Matrix.add_mulVec, dotProduct_add]
  have hnonneg : 0 ≤ (G S *ᵥ x) ⬝ᵥ (S.M1 *ᵥ (G S *ᵥ x)) :=
    S.hM1.posSemidef.dotProduct_mulVec_nonneg (G S *ᵥ x)
  have hnonneg2 : 0 ≤ (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) :=
    S.hL.posSemidef.dotProduct_mulVec_nonneg (S.P *ᵥ x)
  rw [hsplit, hst, hNq, hsq] at hq
  have hN0 : (G S *ᵥ x) ⬝ᵥ (S.M1 *ᵥ (G S *ᵥ x)) = 0 := by nlinarith [hnonneg, hnonneg2, S.hτ]
  have hS0z : (S.P *ᵥ x) ⬝ᵥ (S.L *ᵥ (S.P *ᵥ x)) = 0 := by nlinarith [hnonneg, S.hτ]
  have hxG : G S *ᵥ x = 0 := by
    by_contra hne
    exact (ne_of_gt (S.hM1.dotProduct_mulVec_pos hne)) hN0
  have hxP : S.P *ᵥ x = 0 := by
    by_contra hne
    exact (ne_of_gt (S.hL.dotProduct_mulVec_pos hne)) hS0z
  have hNu : N S *ᵥ x = 0 := (p2_kerN_eq_kerG S x).mpr hxG
  have hS0z' : S0 S *ᵥ x = 0 := by
    rw [S0_mulVec S x, hxP, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hSu : STau S *ᵥ x = 0 := (p2_kerSTau_eq_C S x).mpr ((p2_kerS0_eq_C S x).mp hS0z')
  simp only [A, Matrix.add_mulVec, hNu, hSu, add_zero]

end LocalAlg

/-! ## 2. 全局链（契约）：z = G_h u、φ = A_K z_K、F̂ 显式构造、r = G_h^T φ、rCell = D_h^T F̂ -/

section Global

variable {Cell Face ι : Type*} [Fintype Cell] [DecidableEq Cell]
  [Fintype Face] [DecidableEq Face] [Fintype ι] [DecidableEq ι]
variable (Ak : Cell → Matrix ι ι ℝ) (slotOf : Cell → ι → Face × Fin 2)

/-- **z = G_h u（有向面变量）**：胞 K gather 自己各面的矩（gather 无符号；
ε 的定向作用在通量/胞残差层）。 -/
def zOf (u : Face × Fin 2 → ℝ) (K : Cell) : ι → ℝ := fun i => u (slotOf K i)

/-- **φ = ∂E/∂z（面共轭，显式收缩式）**：φ_K = A_K z_K（spec fluxRule 字面）。 -/
def phi (u : Face × Fin 2 → ℝ) (K : Cell) : ι → ℝ := Ak K *ᵥ zOf slotOf u K

/-- **F̂（显式构造，非「F = ∂E/∂u」记号）**：单值界面通量 = 同一共享面变量两侧局部共轭的
链式合成 `F̂_{σ,j} = Σ_{K∋σ} φ_{K,σ,j}`（面局部单值）。 -/
def fhat (u : Face × Fin 2 → ℝ) : Face × Fin 2 → ℝ :=
  fun fd => ∑ K : Cell, ∑ i : ι,
    (if slotOf K i = fd then phi Ak slotOf u K i else 0)

/-- 定向 gather 关联 G_h：行 = (胞,局部槽)、列 = (面,矩)，(0,1) 形。 -/
def Ghm : Matrix (Cell × ι) (Face × Fin 2) ℝ :=
  fun ci fd => if slotOf ci.1 ci.2 = fd then (1 : ℝ) else 0

/-- ite 求和塌缩（a = x 形）。 -/
lemma sum_ite_collapse {α : Type*} [Fintype α] [DecidableEq α] (a : α) (g : α → ℝ) :
    ∑ x : α, (if a = x then g x else 0) = g a := by
  have h : ∀ x : α, (if a = x then g x else 0) = (if x = a then g x else 0) := by
    intro x
    by_cases hx : x = a
    · simp [hx]
    · simp [hx, Ne.symm hx]
  rw [Finset.sum_congr rfl (fun x _ => h x)]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [if_neg hb]
  · intro habs
    exact absurd (Finset.mem_univ a) habs

/-- **r = G_h^T φ（链式法则残差）**：F̂ = 逐槽共轭的关联转置收缩。 -/
theorem p1_fhat_eq_GhT_phi (u : Face × Fin 2 → ℝ) :
    fhat Ak slotOf u =
      ((Ghm slotOf)ᵀ : Matrix (Face × Fin 2) (Cell × ι) ℝ) *ᵥ
        (fun ci => phi Ak slotOf u ci.1 ci.2) := by
  funext fd
  simp only [fhat]
  show (∑ K : Cell, ∑ i : ι, (if slotOf K i = fd then phi Ak slotOf u K i else 0))
    = ∑ ci : Cell × ι, (Ghm slotOf)ᵀ fd ci * phi Ak slotOf u ci.1 ci.2
  have hright : (∑ ci : Cell × ι, (Ghm slotOf)ᵀ fd ci * phi Ak slotOf u ci.1 ci.2)
      = ∑ ci : Cell × ι, (if slotOf ci.1 ci.2 = fd then (1 : ℝ) else 0)
          * phi Ak slotOf u ci.1 ci.2 := by
    apply Finset.sum_congr rfl
    intro ci _
    have htr : (Ghm slotOf)ᵀ fd ci = Ghm slotOf ci fd := rfl
    rw [htr]
    rfl
  rw [hright]
  have hprod : (∑ K : Cell, ∑ i : ι, (if slotOf K i = fd then phi Ak slotOf u K i else 0))
      = ∑ ci : Cell × ι, (if slotOf ci.1 ci.2 = fd then phi Ak slotOf u ci.1 ci.2 else 0) := by
    simp only [Fintype.sum_prod_type]
  rw [hprod]
  apply Finset.sum_congr rfl
  intro ci _
  by_cases he : slotOf ci.1 ci.2 = fd <;> simp [he]

/-- **面局部单值**：F̂ 只依赖各面基矩值（stencil 局部性；单值 = 每 (σ,j) 一个数）。 -/
theorem p1_fhat_local (u v : Face × Fin 2 → ℝ)
    (h : ∀ K i, u (slotOf K i) = v (slotOf K i)) :
    fhat Ak slotOf u = fhat Ak slotOf v := by
  have hz : ∀ K, zOf slotOf u K = zOf slotOf v K := by
    intro K
    funext i
    exact h K i
  funext fd
  simp only [fhat]
  apply Finset.sum_congr rfl
  intro K _
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : slotOf K i = fd
  · have hif : (if slotOf K i = fd then phi Ak slotOf u K i else 0) = phi Ak slotOf u K i :=
      if_pos he
    have hif' : (if slotOf K i = fd then phi Ak slotOf v K i else 0) = phi Ak slotOf v K i :=
      if_pos he
    rw [hif, hif']
    simp only [phi, hz K]
  · have hif : (if slotOf K i = fd then phi Ak slotOf u K i else 0) = 0 := if_neg he
    have hif' : (if slotOf K i = fd then phi Ak slotOf v K i else 0) = 0 := if_neg he
    rw [hif, hif']

/-- 对称双线性型引理：`(x+y)ᵀA(x+y) = xᵀAx + 2·xᵀAy + yᵀAy`（binder hsym）。 -/
lemma quad_expand {α : Type*} [Fintype α] (B : Matrix α α ℝ) (hB : Bᵀ = B) (x y : α → ℝ) :
    (x + y) ⬝ᵥ (B *ᵥ (x + y)) = x ⬝ᵥ (B *ᵥ x) + 2 * (x ⬝ᵥ (B *ᵥ y)) + y ⬝ᵥ (B *ᵥ y) := by
  have hswap : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    rw [← Matrix.dotProduct_transpose_mulVec B x y, hB]
  rw [Matrix.mulVec_add, dotProduct_add]
  simp only [add_dotProduct]
  rw [hswap]
  ring

/-- 双配对：`⟨F̂(u), w⟩ = Σ_K z_w,K ᵀ A_K z_u,K`（链式合成与 gather 相容）。 -/
theorem p1_fhat_pairing (u w : Face × Fin 2 → ℝ) :
    fhat Ak slotOf u ⬝ᵥ w
      = ∑ K : Cell, (zOf slotOf w K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) := by
  have h1 : fhat Ak slotOf u ⬝ᵥ w
      = ∑ fd : Face × Fin 2, ∑ K : Cell, ∑ i : ι,
          (if slotOf K i = fd then phi Ak slotOf u K i else 0) * w fd := by
    simp only [fhat, dotProduct]
    apply Finset.sum_congr rfl
    intro fd _
    simp only [Finset.sum_mul]
  have h2 : (∑ fd : Face × Fin 2, ∑ K : Cell, ∑ i : ι,
        (if slotOf K i = fd then phi Ak slotOf u K i else 0) * w fd)
      = ∑ K : Cell, ∑ i : ι, ∑ fd : Face × Fin 2,
          (if slotOf K i = fd then phi Ak slotOf u K i else 0) * w fd := by
    have step1 : (∑ fd : Face × Fin 2, ∑ K : Cell,
          ∑ i : ι, (if slotOf K i = fd then phi Ak slotOf u K i else 0) * w fd)
        = (∑ K : Cell, ∑ fd : Face × Fin 2,
          ∑ i : ι, (if slotOf K i = fd then phi Ak slotOf u K i else 0) * w fd) :=
      Finset.sum_comm
    rw [step1]
    apply Finset.sum_congr rfl
    intro K _
    exact Finset.sum_comm
  have h3 : ∀ (K : Cell) (i : ι), (∑ fd : Face × Fin 2,
        (if slotOf K i = fd then phi Ak slotOf u K i else 0) * w fd)
      = phi Ak slotOf u K i * w (slotOf K i) := by
    intro K i
    have hite : ∀ fd : Face × Fin 2,
        (if slotOf K i = fd then phi Ak slotOf u K i else 0) * w fd
          = if slotOf K i = fd then phi Ak slotOf u K i * w fd else 0 := by
      intro fd
      by_cases he : slotOf K i = fd <;> simp [he]
    rw [Finset.sum_congr rfl (fun fd _ => hite fd)]
    exact sum_ite_collapse (slotOf K i) (fun fd => phi Ak slotOf u K i * w fd)
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro K _
  simp only [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [h3 K i]
  show phi Ak slotOf u K i * w (slotOf K i)
    = zOf slotOf w K i * (Ak K *ᵥ zOf slotOf u K) i
  simp only [phi, zOf]
  exact mul_comm _ _

/-- E(u) = ½ Σ_K U_Kᵀ A_K U_K（mim-2 spec energy 字面；变异测试点 = 1/2 常数）。 -/
noncomputable def Eu (u : Face × Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ K : Cell, (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K)

/-- **P1 一阶变分（F̂ = ∇_u E；对称即势）**：E(u+w) = E(u) + ⟨F̂(u), w⟩ + E(w)。
变异测试点：`Eu` 的 1/2 常数 → 1/3 使本定理变红（mutation-test.log）。 -/
theorem p1_grad_E (hsym : ∀ K : Cell, (Ak K)ᵀ = Ak K) (u w : Face × Fin 2 → ℝ) :
    Eu Ak slotOf (u + w) = Eu Ak slotOf u + (fhat Ak slotOf u ⬝ᵥ w) + Eu Ak slotOf w := by
  have hz : ∀ K : Cell, zOf slotOf (u + w) K = zOf slotOf u K + zOf slotOf w K := by
    intro K
    funext i
    simp only [zOf, Pi.add_apply]
  have hquad : ∀ K : Cell,
      (zOf slotOf (u + w) K) ⬝ᵥ (Ak K *ᵥ zOf slotOf (u + w) K)
        = (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K)
          + 2 * ((zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf w K))
          + (zOf slotOf w K) ⬝ᵥ (Ak K *ᵥ zOf slotOf w K) := by
    intro K
    rw [hz K]
    exact quad_expand (Ak K) (hsym K) _ _
  simp only [Eu]
  rw [Finset.sum_congr rfl (fun K _ => hquad K)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hmid : (∑ K : Cell, 2 * ((zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf w K)))
      = 2 * (∑ K : Cell, (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf w K)) := by
    have hmc : (∑ K : Cell, 2 * ((zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf w K)))
        = (∑ K : Cell, ((zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf w K)) * 2) :=
      Finset.sum_congr rfl (fun K _ => by ring)
    rw [hmc, ← Finset.sum_mul]
    ring
  rw [hmid]
  have hpair : fhat Ak slotOf u ⬝ᵥ w
      = ∑ K : Cell, (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf w K) := by
    rw [p1_fhat_pairing]
    apply Finset.sum_congr rfl
    intro K _
    calc (zOf slotOf w K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K)
          = (zOf slotOf u K) ⬝ᵥ ((Ak K)ᵀ *ᵥ zOf slotOf w K) :=
            (Matrix.dotProduct_transpose_mulVec (Ak K)
              (zOf slotOf u K) (zOf slotOf w K)).symm
      _ = (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf w K) := by rw [hsym K]
  rw [hpair]
  ring

/-- **梯度唯一**：一阶变分刻画的 r 唯一。 -/
theorem p1_grad_unique (u : Face × Fin 2 → ℝ) (r r' : Face × Fin 2 → ℝ)
    (h : ∀ w, Eu Ak slotOf (u + w) = Eu Ak slotOf u + (r ⬝ᵥ w) + Eu Ak slotOf w)
    (h' : ∀ w, Eu Ak slotOf (u + w) = Eu Ak slotOf u + (r' ⬝ᵥ w) + Eu Ak slotOf w) :
    r = r' := by
  have hkey : ∀ w : Face × Fin 2 → ℝ, r ⬝ᵥ w = r' ⬝ᵥ w := by
    intro w
    have h1 := h w
    have h2 := h' w
    have h3 : Eu Ak slotOf u + (r ⬝ᵥ w) + Eu Ak slotOf w
        = Eu Ak slotOf u + (r' ⬝ᵥ w) + Eu Ak slotOf w := h1.symm.trans h2
    exact add_left_cancel (add_right_cancel h3)
  have hunit (f : Face × Fin 2 → ℝ) (fd : Face × Fin 2) :
      f ⬝ᵥ (fun l : Face × Fin 2 => if l = fd then (1 : ℝ) else 0) = f fd := by
    simp only [dotProduct]
    have hterm : ∀ l : Face × Fin 2, f l * (if l = fd then (1 : ℝ) else 0)
        = if l = fd then f l else 0 := by
      intro l
      by_cases hh : l = fd <;> simp [hh]
    rw [Finset.sum_congr rfl (fun l _ => hterm l)]
    rw [Finset.sum_eq_single fd]
    · simp
    · intro b _ hb
      rw [if_neg hb]
    · intro habs
      exact absurd (Finset.mem_univ fd) habs
  funext fd
  have hk := hkey (fun l : Face × Fin 2 => if l = fd then (1 : ℝ) else 0)
  rw [hunit r fd, hunit r' fd] at hk
  exact hk

/-- 胞残差 rCell（契约「单元残差」的 incidence 形态）：incidence 收缩式。 -/
def rCell (eps : Cell → Face → ℝ) (f : Face × Fin 2 → ℝ) : Cell → Fin 2 → ℝ :=
  DT2 eps f

/-- **P1 r = D_h^T F̂（incidence 分解，结构恒等式）**：胞残差 = incidence 矩阵作用于
显式构造的单值面通量 F̂（逐矩；两端反号/边界单侧/望远镜见 Incidence 节定理）。 -/
theorem p1_rCell_eq_DhT_fhat (eps : Cell → Face → ℝ) (u : Face × Fin 2 → ℝ)
    (K : Cell) (j : Fin 2) :
    rCell eps (fhat Ak slotOf u) K j
      = (Dm eps *ᵥ (fun σ : Face => fhat Ak slotOf u (σ, j))) K := by
  simp [rCell, DT2, Dm, Matrix.mulVec_apply, Matrix.row, dotProduct]

end Global

/-! ## 3. P2 全局核：ker A_h = ker G_h = 常数（binder 显式；周期/Neumann = PSD + 常数核） -/

section Kernel

variable {Cell Face ι : Type*} [Fintype Cell] [DecidableEq Cell]
  [Fintype Face] [DecidableEq Face] [Fintype ι] [DecidableEq ι]
variable (Ak : Cell → Matrix ι ι ℝ) (slotOf : Cell → ι → Face × Fin 2)

/-- 常数迹（全局）：`ctr(σ,j) = [j = 0]`（u⁰ ≡ c、u¹ = 0）。 -/
def ctr : Face × Fin 2 → ℝ := fun fd => if fd.2 = 0 then (1 : ℝ) else 0

/-- 契约形 **ker A_h = ker G_h**（binder hpd：局部块 PosDef）。 -/
theorem p2_kerA_eq_kerG (hpd : ∀ K : Cell, (Ak K).PosDef) (u : Face × Fin 2 → ℝ) :
    (fhat Ak slotOf u = 0 ↔ ∀ K : Cell, zOf slotOf u K = 0) := by
  constructor
  · intro h
    have hz : fhat Ak slotOf u ⬝ᵥ u = 0 := by rw [h, zero_dotProduct]
    have hpair : fhat Ak slotOf u ⬝ᵥ u
        = ∑ K : Cell, (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) :=
      p1_fhat_pairing Ak slotOf u u
    rw [hpair] at hz
    have hnonneg : ∀ K : Cell,
        0 ≤ (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) :=
      fun K => (hpd K).posSemidef.dotProduct_mulVec_nonneg _
    have hsum : ∀ K : Cell,
        (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) = 0 := by
      intro K
      by_contra hne
      have hpos : 0 < (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) :=
        lt_of_le_of_ne (hnonneg K) (Ne.symm hne)
      have hsplit : (∑ K' : Cell, (zOf slotOf u K') ⬝ᵥ (Ak K' *ᵥ zOf slotOf u K'))
          = (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K)
            + ∑ K' ∈ (Finset.univ : Finset Cell).erase K,
                (zOf slotOf u K') ⬝ᵥ (Ak K' *ᵥ zOf slotOf u K') :=
        (Finset.add_sum_erase (a := K) (s := (Finset.univ : Finset Cell))
          (fun K' : Cell => (zOf slotOf u K') ⬝ᵥ (Ak K' *ᵥ zOf slotOf u K'))
          (Finset.mem_univ K)).symm
      rw [hsplit] at hz
      have hrest : 0 ≤ ∑ K' ∈ (Finset.univ : Finset Cell).erase K,
          (zOf slotOf u K') ⬝ᵥ (Ak K' *ᵥ zOf slotOf u K') :=
        Finset.sum_nonneg fun K' _ => hnonneg K'
      linarith
    intro K
    by_contra hne
    have hpos : 0 < (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) :=
      by simpa using (hpd K).dotProduct_mulVec_pos hne
    linarith [hsum K]
  · intro h
    funext fd
    simp only [fhat]
    apply Finset.sum_eq_zero
    intro K _
    apply Finset.sum_eq_zero
    intro i _
    by_cases he : slotOf K i = fd
    · have hif : (if slotOf K i = fd then phi Ak slotOf u K i else 0) = phi Ak slotOf u K i :=
        if_pos he
      rw [hif]
      have hz : zOf slotOf u K = 0 := h K
      simp only [phi, hz, Matrix.mulVec_zero, Pi.zero_apply]
    · have hif : (if slotOf K i = fd then phi Ak slotOf u K i else 0) = 0 := if_neg he
      rw [hif]

/-- **ker G_h = 0 侧（gather 满覆盖）**：所有胞槽上的 z 为零 ⇒ 全局 u = 0。 -/
theorem p2_kerGh_zero_of_zero (hcov : ∀ fd : Face × Fin 2, ∃ K i, slotOf K i = fd)
    (u : Face × Fin 2 → ℝ) (h : ∀ K : Cell, zOf slotOf u K = 0) : u = 0 := by
  funext fd
  obtain ⟨K, i, hi⟩ := hcov fd
  have hzi : zOf slotOf u K i = 0 := by rw [h K, Pi.zero_apply]
  rw [← hi]
  simpa [zOf] using hzi

/-- **P2 全局核（mim-2 spec kernel 节）**：A_h u = 0 ⇒ 逐胞 z_K ∈ span{U(1)}（局部核判据）。 -/
theorem p2_cell_ker_global (S : Loc ι)
    (hAk : ∀ K : Cell, Ak K = A S) (u : Face × Fin 2 → ℝ)
    (h : ∀ fd : Face × Fin 2, fhat Ak slotOf u fd = 0) :
    ∀ K : Cell, ∃ c : ℝ, zOf slotOf u K
      = fun i => c * ((S.Mom *ᵥ (fun k => if k = 0 then (1 : ℝ) else 0)) i) := by
  have hpair : fhat Ak slotOf u ⬝ᵥ u
      = ∑ K : Cell, (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) :=
    p1_fhat_pairing Ak slotOf u u
  have hz : fhat Ak slotOf u = 0 := by
    funext fd
    exact h fd
  rw [hz, zero_dotProduct] at hpair
  have hnonneg : ∀ K : Cell,
      0 ≤ (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) := by
    intro K
    rw [hAk K]
    exact p2_A_psd S (zOf slotOf u K)
  have hsum : ∀ K : Cell,
      (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) = 0 := by
    intro K
    by_contra hne
    have hpos : 0 < (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) :=
      lt_of_le_of_ne (hnonneg K) (Ne.symm hne)
    have hsplit : (∑ K' : Cell, (zOf slotOf u K') ⬝ᵥ (Ak K' *ᵥ zOf slotOf u K'))
        = (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K)
          + ∑ K' ∈ (Finset.univ : Finset Cell).erase K,
              (zOf slotOf u K') ⬝ᵥ (Ak K' *ᵥ zOf slotOf u K') :=
      (Finset.add_sum_erase (a := K) (s := (Finset.univ : Finset Cell))
        (fun K' : Cell => (zOf slotOf u K') ⬝ᵥ (Ak K' *ᵥ zOf slotOf u K'))
        (Finset.mem_univ K)).symm
    rw [hsplit] at hpair
    have hrest : 0 ≤ ∑ K' ∈ (Finset.univ : Finset Cell).erase K,
        (zOf slotOf u K') ⬝ᵥ (Ak K' *ᵥ zOf slotOf u K') :=
      Finset.sum_nonneg fun K' _ => hnonneg K'
    linarith
  intro K
  have hsumK : (zOf slotOf u K) ⬝ᵥ (Ak K *ᵥ zOf slotOf u K) = 0 := hsum K
  rw [hAk K] at hsumK
  exact (p2_kerA_eq_const_local S (zOf slotOf u K)).mp
    (p2_quad_zero S (zOf slotOf u K) hsumK)

/-- **P2 常数迹在核中**（反向包含；hMom0 = Mom·e₀ 是常数迹）。 -/
theorem p2_const_in_kerA (S : Loc ι)
    (hAk : ∀ K : Cell, Ak K = A S)
    (hMom0 : ∀ K : Cell, ∀ i : ι, (S.Mom *ᵥ (fun k => if k = 0 then (1 : ℝ) else 0)) i
      = ctr (slotOf K i))
    (c : ℝ) : ∀ fd : Face × Fin 2,
      fhat Ak slotOf (fun fd => c * ctr fd) fd = 0 := by
  intro fd
  simp only [fhat]
  apply Finset.sum_eq_zero
  intro K _
  apply Finset.sum_eq_zero
  intro i _
  by_cases he : slotOf K i = fd
  · have hif : (if slotOf K i = fd then phi Ak slotOf (fun fd => c * ctr fd) K i else 0)
        = phi Ak slotOf (fun fd => c * ctr fd) K i := if_pos he
    rw [hif]
    have hz : zOf slotOf (fun fd => c * ctr fd) K
        = c • (S.Mom *ᵥ (fun k => if k = 0 then (1 : ℝ) else 0)) := by
      funext i
      simp only [zOf, Pi.smul_apply, smul_eq_mul]
      rw [hMom0 K i]
    have hker : A S *ᵥ (S.Mom *ᵥ (fun k : Fin 6 => if k = 0 then (1 : ℝ) else 0)) = 0 := by
      have hGu : G S *ᵥ (S.Mom *ᵥ (fun k : Fin 6 => if k = 0 then (1 : ℝ) else 0)) = 0 := by
        rw [← expand_mulVec, p3_grad_exact S]
        exact (p2_grad_kernel _).mpr ⟨by simp, by simp, by simp, by simp, by simp⟩
      have hPu : S.P *ᵥ (S.Mom *ᵥ (fun k : Fin 6 => if k = 0 then (1 : ℝ) else 0)) = 0 :=
        (S.hPk _).mpr ⟨fun k => if k = 0 then (1 : ℝ) else 0, rfl⟩
      have hNu : N S *ᵥ (S.Mom *ᵥ (fun k => if k = 0 then (1 : ℝ) else 0)) = 0 :=
        (p2_kerN_eq_kerG S _).mpr hGu
      have hSu : STau S *ᵥ (S.Mom *ᵥ (fun k => if k = 0 then (1 : ℝ) else 0)) = 0 :=
        (p2_kerSTau_eq_C S _).mpr ⟨fun k => if k = 0 then (1 : ℝ) else 0, rfl⟩
      simp only [A, Matrix.add_mulVec, hNu, hSu, add_zero]
    simp only [phi]
    rw [hAk K, hz, Matrix.mulVec_smul, hker, smul_zero, Pi.zero_apply]
  · have hif : (if slotOf K i = fd then phi Ak slotOf (fun fd => c * ctr fd) K i else 0)
        = 0 := if_neg he
    rw [hif]

/-- **P2 核刻画合成（binder hprop：网格连通传播）**：
ker A_h = span{常数迹}（周期/Neumann = PSD + 常数核口径；零均值商空间上才写 SPD）。 -/
theorem p2_kerA_eq_const (S : Loc ι)
    (hAk : ∀ K : Cell, Ak K = A S)
    (hMom0 : ∀ K : Cell, ∀ i : ι, (S.Mom *ᵥ (fun k => if k = 0 then (1 : ℝ) else 0)) i
      = ctr (slotOf K i))
    (hprop : ∀ u : Face × Fin 2 → ℝ, (∀ K : Cell, ∃ c : ℝ, zOf slotOf u K
        = fun i => c * ((S.Mom *ᵥ (fun k => if k = 0 then (1 : ℝ) else 0)) i)) →
          ∃ c : ℝ, u = fun fd => c * ctr fd)
    (u : Face × Fin 2 → ℝ) :
    (fhat Ak slotOf u = 0 ↔ ∃ c : ℝ, u = fun fd => c * ctr fd) := by
  constructor
  · intro h
    have hall : ∀ fd, fhat Ak slotOf u fd = 0 := fun fd => by rw [h]; rfl
    exact hprop u (p2_cell_ker_global Ak slotOf S hAk u hall)
  · intro ⟨c, hc⟩
    subst hc
    funext fd
    exact p2_const_in_kerA Ak slotOf S hAk hMom0 c fd

end Kernel

/-! ## 4. P3 复现：S_τ 湮灭 C_K、A_K|C_K = N_K|C_K、G_K 对 P₂ 精确 ⇒ 通量二次精确 -/

section Repro

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (S : Loc ι)

/-- **P3 稳定项湮灭 C_K**：v ∈ C_K（Π v = 0）⇒ S_0 v = 0（spec：S_τ|_{C_K} = 0）。 -/
theorem p3_S0_annihilates (v : ι → ℝ) (hv : S.P *ᵥ v = 0) : S0 S *ᵥ v = 0 := by
  rw [S0_mulVec S v, hv, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **P3 稳定项不扰动 P₂ 数据**：v ∈ C_K ⇒ A_K(τ) v = N_K v。 -/
theorem p3_AK_eq_NK_on_CK (v : ι → ℝ) (hv : S.P *ᵥ v = 0) :
    A S *ᵥ v = N S *ᵥ v := by
  have hst : STau S *ᵥ v = 0 := by
    simp only [STau]
    rw [Matrix.smul_mulVec, p3_S0_annihilates S v hv, smul_zero]
  simp only [A, Matrix.add_mulVec, hst, add_zero]

/-- **P3 通量二次精确（条件定理）**：P₂ 迹矩提升 qLift（Π qLift = 0）+ G_K 精确
（hexact）⇒ A_K(τ) qLift = GᵀM₁∇q = 通量矩（伴随恒等式 GᵀM₁∇q ↔ ∫_σ Λ∇q·n 为 binder）。 -/
theorem p3_flux_quadratic (qLift : ι → ℝ) (gq : Fin 6 → ℝ)
    (hexact : G S *ᵥ qLift = gq) (hq : S.P *ᵥ qLift = 0) :
    A S *ᵥ qLift = (G S)ᵀ *ᵥ (S.M1 *ᵥ gq) := by
  rw [p3_AK_eq_NK_on_CK S qLift hq]
  rw [N_mulVec S qLift, hexact]

end Repro

/-! ## 5. P4（mim-2 区分点）：可判定谱界证书 + argmax-τ 规则（零人工参数） -/

section TauRule

variable {ι : Type*} [Fintype ι]

/-- **谱界证书（R2 形状）**：`Pᵀ(A − σ_* M)P ≻ 0 ∧ Pᵀ(σ^* M − A)P ≻ 0`
（P = 1^⊥ 有理基；ℚ 上严格正定精确可判 = LDLᵀ，逐胞判定在数值通道）。 -/
def certBand {k : ℕ} (Pb : Matrix ι (Fin k) ℝ) (A M : Matrix ι ι ℝ) (σlo σhi : ℝ) : Prop :=
  (∀ v : Fin k → ℝ, v ≠ 0 → 0 < (Pb *ᵥ v) ⬝ᵥ ((A - σlo • M) *ᵥ (Pb *ᵥ v))) ∧
  (∀ v : Fin k → ℝ, v ≠ 0 → 0 < (Pb *ᵥ v) ⬝ᵥ ((σhi • M - A) *ᵥ (Pb *ᵥ v)))

/-- **R2（红灯陈述）**：σ_* = 1/10、σ^* = 10 显式有理常数，对 Suite 一切胞腔一致。
（"均匀" = 常数不随 K、δ、h 变；Suite 逐胞腔判定 = 数值通道红灯。） -/
def R2 {k : ℕ} (Pb : Matrix ι (Fin k) ℝ) (Ak Mk : Cell → Matrix ι ι ℝ)
    (Suite : Finset Cell) : Prop :=
  ∀ K ∈ Suite, certBand Pb (Ak K) (Mk K) (1 / 10 : ℝ) 10

variable {Cell : Type*}

/-- τ 网格 `T = {2^j : j = −10,…,10}`（有理网格）。 -/
noncomputable def Tspec : Finset ℝ := (Finset.range 21).image (fun j => (2 : ℝ) ^ j / 2 ^ 10)

/-- **argmax-τ 规则**：T 上最大化 certified σ_*、平手取小（规则全函数、无自由度）。 -/
def IsTauChoice (T : Finset ℝ) (score : ℝ → ℝ) (τ : ℝ) : Prop :=
  τ ∈ T ∧ ∀ τ' : ℝ, τ' ∈ T → score τ' ≤ score τ ∧ (score τ' = score τ → τ ≤ τ')

/-- **P4 唯一性（确定性）**：argmax-平手取小的选择唯一。 -/
theorem p4_tau_choice_unique (T : Finset ℝ) (score : ℝ → ℝ) (τ τ' : ℝ)
    (h : IsTauChoice T score τ) (h' : IsTauChoice T score τ') : τ = τ' := by
  have h1 : score τ' ≤ score τ := (h.2 τ' h'.1).1
  have h2 : score τ ≤ score τ' := (h'.2 τ h.1).1
  have heq : score τ = score τ' := le_antisymm h2 h1
  have hle1 : τ ≤ τ' := (h.2 τ' h'.1).2 heq.symm
  have hle2 : τ' ≤ τ := (h'.2 τ h.1).2 heq
  exact le_antisymm hle1 hle2

/-- **P4 平手取小（规则字面）**：同分时选最小 τ。 -/
theorem p4_tie_break_smallest (T : Finset ℝ) (score : ℝ → ℝ) (τ τ' : ℝ)
    (h : IsTauChoice T score τ) (h' : IsTauChoice T score τ')
    (heq : score τ = score τ') : τ ≤ τ' :=
  (h.2 τ' h'.1).2 heq.symm

/-- **P4 存在性（规则全函数）**：T 非空 ⇒ argmax-平手取小的 τ 存在。 -/
theorem p4_tau_choice_exists (T : Finset ℝ) (score : ℝ → ℝ) (hT : T.Nonempty) :
    ∃ τ : ℝ, IsTauChoice T score τ := by
  classical
  have himg : (T.image score).Nonempty := Finset.Nonempty.image hT score
  obtain ⟨τ₀, hτ₀, hτ₀val⟩ := Finset.mem_image.mp ((T.image score).max'_mem himg)
  have hmle : ∀ τ' ∈ T, score τ' ≤ (T.image score).max' himg := by
    intro τ' hτ'
    exact Finset.le_max' (T.image score) (score τ') (Finset.mem_image_of_mem score hτ')
  let Ms := T.filter (fun τ => score τ = (T.image score).max' himg)
  have hMs : Ms.Nonempty := ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀, hτ₀val⟩⟩
  refine ⟨Ms.min' hMs, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem Ms hMs)).1
  · intro τ' hτ'
    have hsc : score (Ms.min' hMs) = (T.image score).max' himg :=
      (Finset.mem_filter.mp (Finset.min'_mem Ms hMs)).2
    by_cases heq : score τ' = (T.image score).max' himg
    · have hmem : τ' ∈ Ms := Finset.mem_filter.mpr ⟨hτ', heq⟩
      refine ⟨?_, fun _ => Finset.min'_le Ms τ' hmem⟩
      rw [hsc, heq]
    · have hlt : score τ' < (T.image score).max' himg :=
        lt_of_le_of_ne (hmle τ' hτ') heq
      refine ⟨?_, ?_⟩
      · rw [hsc]
        exact le_of_lt hlt
      · intro hcon
        rw [hcon, hsc] at heq
        exact absurd rfl heq

/-- **P4 确定性/零人工参数**：规则输出唯一依赖 (T, score)；T、Σ 全程有理网格，
certified_σ_* 为 ℚ 上可判定谓词，规则无连续旋钮。 -/
theorem p4_rule_total (T : Finset ℝ) (score : ℝ → ℝ) (hT : T.Nonempty) :
    ∃! τ : ℝ, IsTauChoice T score τ := by
  obtain ⟨τ, hτ⟩ := p4_tau_choice_exists T score hT
  refine ⟨τ, hτ, ?_⟩
  intro τ' hτ'
  exact p4_tau_choice_unique T score τ' τ hτ' hτ

/-- **P4 证书 ⇒ 广义特征值下界（禁裸欧氏 λ_min）**：
certified 下界 ⇒ 对 1^⊥ 基像中非零 v：σ_*·vᵀMv < vᵀAv（广义 Rayleigh 口径）。 -/
theorem p4_certified_gen_eigen_lo {k : ℕ} (Pb : Matrix ι (Fin k) ℝ)
    (A M : Matrix ι ι ℝ) (σlo σhi : ℝ)
    (h : certBand Pb A M σlo σhi) (v : Fin k → ℝ) (hv : v ≠ 0) :
    σlo * ((Pb *ᵥ v) ⬝ᵥ (M *ᵥ (Pb *ᵥ v)))
      < (Pb *ᵥ v) ⬝ᵥ (A *ᵥ (Pb *ᵥ v)) := by
  have hlo := h.1 v hv
  have hexpand : (Pb *ᵥ v) ⬝ᵥ ((A - σlo • M) *ᵥ (Pb *ᵥ v))
      = (Pb *ᵥ v) ⬝ᵥ (A *ᵥ (Pb *ᵥ v))
        - σlo * ((Pb *ᵥ v) ⬝ᵥ (M *ᵥ (Pb *ᵥ v))) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

/-- certified 上界 ⇒ vᵀAv < σ^*·vᵀMv（同一广义 Rayleigh 口径）。 -/
theorem p4_certified_gen_eigen_hi {k : ℕ} (Pb : Matrix ι (Fin k) ℝ)
    (A M : Matrix ι ι ℝ) (σlo σhi : ℝ)
    (h : certBand Pb A M σlo σhi) (v : Fin k → ℝ) (hv : v ≠ 0) :
    (Pb *ᵥ v) ⬝ᵥ (A *ᵥ (Pb *ᵥ v))
      < σhi * ((Pb *ᵥ v) ⬝ᵥ (M *ᵥ (Pb *ᵥ v))) := by
  have hhi := h.2 v hv
  have hexpand : (Pb *ᵥ v) ⬝ᵥ ((σhi • M - A) *ᵥ (Pb *ᵥ v))
      = σhi * ((Pb *ᵥ v) ⬝ᵥ (M *ᵥ (Pb *ᵥ v)))
        - (Pb *ᵥ v) ⬝ᵥ (A *ᵥ (Pb *ᵥ v)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

end TauRule

/-! ## 6. 公理审计（仅标准三公理） -/

#print axioms gradD_mulVec
#print axioms p2_grad_kernel
#print axioms p2_grad_kernel_span
#print axioms Gm_posDef
#print axioms p3_ls_exact
#print axioms p3_reproduction_residual
#print axioms p3_grad_exact
#print axioms p2_kerN_eq_kerG
#print axioms p2_kerS0_eq_C
#print axioms p2_kerSTau_eq_C
#print axioms p2_A_psd
#print axioms p2_kerA_eq_const_local
#print axioms p2_kerA_tau_invariant
#print axioms p2_quad_zero
#print axioms p1_fhat_eq_GhT_phi
#print axioms p1_fhat_local
#print axioms p1_fhat_pairing
#print axioms p1_grad_E
#print axioms p1_grad_unique
#print axioms p1_rCell_eq_DhT_fhat
#print axioms p2_kerA_eq_kerG
#print axioms p2_kerGh_zero_of_zero
#print axioms p2_cell_ker_global
#print axioms p2_const_in_kerA
#print axioms p2_kerA_eq_const
#print axioms p3_S0_annihilates
#print axioms p3_AK_eq_NK_on_CK
#print axioms p3_flux_quadratic
#print axioms p4_tau_choice_unique
#print axioms p4_tie_break_smallest
#print axioms p4_tau_choice_exists
#print axioms p4_rule_total
#print axioms p4_certified_gen_eigen_lo
#print axioms p4_certified_gen_eigen_hi
#print axioms DT_dot_eq
#print axioms sum_eps_interior
#print axioms p1_two_end_antisym
#print axioms p1_boundary_single_sided
#print axioms p1_conservation
#print axioms p1_telescope_closed

end ProbeMim2
