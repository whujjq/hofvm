import Mathlib

/-!
# probe/energy/seed-2/probe.lean —— GeoRule-5：5×5 面通量系数几何规则化（P1–P4）

候选规格 `probe/energy/seed-2/spec.md`（mathSketch 补全见 `proof-sketch.md`）。

**合同口径（全程）**：`z = G_h u`（有向面变量）· `φ = ∂E/∂z`（面共轭）· `r = ∇_u E = G_h^T φ`（单元残差）。
P1 义务 = 显式构造 F̂ 并证 `r = D_h^T F̂`（面局部单值、两端反号、边界面单侧项）——
链式法则本身不给出这个分解（`r = G_h^T φ` 是 25 槽位共轭的散布和；坍缩为单值面通量 ×
incidence 需要 A 对称 = M_patch 系统的合同内容，见证 `p1_r_eq_DT_fhat`）。

**候选实际方程**（本文件逐字形式化，非简化替身）：
* 槽位 `Slot = Fin 25`（5×5 块），Q₂ 单项式基 `MBasis = Fin 6`；
* `C_σ[m,i] = avg_m(slotCell σ i)`（块内单元平均作用于 Q₂ 单项式，6×25）；
* `t_σ = t^ex_σ + N_σ c^sym_σ`；`t^ex = C^+ d`（最小范数伪逆，`hminnorm` 刻画）、
  `C t^ex = d`（`htEx`）、`C N = 0`（`hnull`）、`M_patch c^sym = b_patch`（`hMsolve`）、
  `M_patch` 可逆（`hMinv`，结构性假设，spec mathSketch(3)）；
* 面通量规则 `F̂_σ(ū) = t_σ·ū|_{B(σ)}`（单值）；`(Au)_K = Σ_{σ} ε_{Kσ} F̂_σ`（A = 面通量散度）；
* `E(u) = ½ūᵀAū`（= Σ_σ e_σ，`e_σ = ½(D_h u)_σ F̂_σ`，`p1_energy_eq_sum_eFace`）。

**P2 SPD 口径**：半正定 = q_A ≥ 0（`hpsd`）；严格正定只在 Dirichlet/零均值商空间谈
（`p2_zero_mean_spd`）；周期/Neumann = PSD + 常数核（`p2_periodic_psd_const_ker`）。
均匀稳定（广义特征值 h 一致下界）**不证**——裸欧氏 λ_min 禁用，属 F2 数值义务。

**P3 复现**：flux 级 Q₂ 精确（`p3_flux_exact`，矩条件 C t = d 的内容）⇒ residual 级 P₂ 精确
（`p3_residual_reproduction`）。诚实边界：连续散度定理 + Bramble–Hilbert O(h²) 不在本探针
（G4/T4 同族缺口）；变系数 Λ 只在「Λ∇p 仿射」类上精确；Λ 间断（OP-5）未覆盖。

**P4 无自由参数**：`t^ex` 最小范数解唯一（`p4_pinv_unique`）、`c^sym` 在 M_patch 单射下唯一
（`p4_corr_unique`）⇒ 规则 t 由 (geom, Λ) 闭式唯一（`p4_rule_unique`）。

## binder 账本（规则 5；binder = 条件定理）
* `hsym`（A 对称：aentry 对称 / 算子对称——M_patch 系统的合同内容）；
* `hkerT`（通量算子 T 的核刻画：F̂(u)=0 ⇒ u 常数；系数堆叠秩条件，F2『核维数≠1』对象）；
* `hdivfree`（无离散无散通量：ker D_h^T ∩ im T = {0}）；二者严格弱于结论（只谈 T/D_h 的像与核）；
* `hpsd`（q_A ≥ 0，e_σ 逐面 PSD 的几何侧，数值 F2 逐网格验证）；
* `hface`/`hconn`（面形状 + 面邻接图连通，拓扑事实）；
* 结构字段 `hminnorm`/`hnull`/`hMsolve`/`hMinv`/`hinj`/`hadjIn`/`havg_one`/`hd_zero` =
  候选定义方程与网格正则性前提（spec mathSketch(3) 分母项）。
不证：均匀稳定 h 一致下界、连续散度定理/O(h²) 截断、求积误差（T4）、Λ 间断。

变异测试：M-a `p2_slot_nullspace` 常数 19→20；M-b `phiOf` 的 (2:ℝ)⁻¹→(3:ℝ)⁻¹。
日志 `probe/energy/seed-2/mutation-test.log`。
-/

namespace ProbeSeed2

/-! ## 0. 合同记号与候选实际方程 -/

/-- 5×5 槽位（25 个）。 -/
abbrev Slot := Fin 25
/-- Q₂ 单项式基（1, x, y, x², xy, y²，6 个）。 -/
abbrev MBasis := Fin 6

/-- GeoRule-5 系统数据 = 候选实际方程的全部输入与定义方程（字段即方程）。 -/
structure Seed2 (Cell Face : Type*) where
  /-- 面关联符号 ε_{Kσ} ∈ {−1,0,+1}。 -/
  eps : Cell → Face → ℝ
  /-- 槽位映射：块 B(σ) 的 25 个单元（slotCell σ i = 槽 i 的单元）。 -/
  slotCell : Face → Slot → Cell
  /-- 单项式胞平均表：avg m K = m 在胞 K 上的平均。 -/
  avg : MBasis → Cell → ℝ
  /-- 面矩右端 d_σ = (−∫_σ Λ∇m·n)_m。 -/
  d : Face → MBasis → ℝ
  /-- 精确部分 t^ex = C⁺ d（最小范数伪逆解，闭式）。 -/
  tEx : Face → Slot → ℝ
  /-- 零空间基 N_σ（25×19）：C_σ 的零空间基（25−6=19 维）。 -/
  N : Face → Matrix Slot (Fin 19) ℝ
  /-- 对称修正 c^sym_σ = M_patch⁻¹ b_patch（闭式解）。 -/
  cSym : Face → Fin 19 → ℝ
  /-- 对称匹配局部系统矩阵 M_patch（每顶点 patch）。 -/
  Mpatch : Face → Matrix (Fin 19) (Fin 19) ℝ
  /-- 对称失配右端 b_patch（由 t^ex 失配生成）。 -/
  bpatch : Face → Fin 19 → ℝ
  /-- 定义方程：C_σ t^ex_σ = d_σ（伪逆一致性）。 -/
  htEx : ∀ σ : Face, ∀ m : MBasis, (∑ i : Slot, avg m (slotCell σ i) * tEx σ i) = d σ m
  /-- 最小范数特征：t^ex ∈ range Cᵀ（伪逆最小范数解的刻画）。 -/
  hminnorm : ∀ σ : Face, ∃ y : MBasis → ℝ, ∀ i : Slot,
    tEx σ i = ∑ m : MBasis, y m * avg m (slotCell σ i)
  /-- 定义方程：N_σ 各列 ∈ ker C_σ。 -/
  hnull : ∀ σ : Face, ∀ k : Fin 19, ∀ m : MBasis,
    (∑ i : Slot, avg m (slotCell σ i) * N σ i k) = 0
  /-- 定义方程：M_patch c^sym = b_patch。 -/
  hMsolve : ∀ σ : Face, ∀ k : Fin 19, (∑ j : Fin 19, Mpatch σ k j * cSym σ j) = bpatch σ k
  /-- 结构性假设（spec mathSketch(3)）：M_patch 可逆（正宽度网格）。 -/
  hMinv : ∀ σ : Face, Function.Injective
    (fun c : Fin 19 → ℝ => fun k : Fin 19 => ∑ j : Fin 19, Mpatch σ k j * c j)
  /-- 槽位结构性质：块内 25 单元互异。 -/
  hinj : ∀ σ : Face, Function.Injective (slotCell σ)
  /-- 槽位结构性质：块含全部相邻胞（ε_{Kσ}≠0 ⇒ K ∈ B(σ)）。 -/
  hadjIn : ∀ (K : Cell) (σ : Face), eps K σ ≠ 0 → ∃ i : Slot, slotCell σ i = K
  /-- 常数单项式胞平均 = 1（平均算子定义性质）。 -/
  havg_one : ∀ K : Cell, avg 0 K = 1
  /-- d 的常数行 = 0（∇1 = 0 ⇒ −∫_σ Λ∇1·n = 0）。 -/
  hd_zero : ∀ σ : Face, d σ 0 = 0

variable {Cell Face : Type*} [Fintype Cell] [Fintype Face] [DecidableEq Cell] [DecidableEq Face]

/-- 矩条件矩阵 `C_σ`（6×25）：(C_σ)_{m,i} = avg_m(slotCell σ i)。 -/
def C (S : Seed2 Cell Face) (σ : Face) : Matrix MBasis Slot ℝ :=
  fun m i => S.avg m (S.slotCell σ i)

/-- 面通量系数规则（候选实际方程）：`t_σ = t^ex_σ + N_σ c^sym_σ`。 -/
def tcoef (S : Seed2 Cell Face) (σ : Face) : Slot → ℝ :=
  fun i => S.tEx σ i + ∑ k : Fin 19, S.N σ i k * S.cSym σ k

/-- 面通量规则（单值）：`F̂_σ(ū) = t_σ·ū|_{B(σ)}`。 -/
def fhat (S : Seed2 Cell Face) (u : Cell → ℝ) (σ : Face) : ℝ :=
  ∑ i : Slot, tcoef S σ i * u (S.slotCell σ i)

/-- 有向面差分 `D_h`：`(D_h u)_σ = Σ_K ε_{Kσ} ū_K`。 -/
def Dh (eps : Cell → Face → ℝ) (u : Cell → ℝ) : Face → ℝ :=
  fun σ => ∑ K : Cell, eps K σ * u K

/-- incidence 转置（面通量 → 单元残差）：`(D_h^T f)_K = Σ_σ ε_{Kσ} f_σ`。 -/
def DT (eps : Cell → Face → ℝ) (f : Face → ℝ) : Cell → ℝ :=
  fun K => ∑ σ : Face, eps K σ * f σ

/-- 装配算子（A = 面通量散度）：`(A u)_K = Σ_{σ⊂∂K} F̂_σ`。 -/
def Ah (S : Seed2 Cell Face) (u : Cell → ℝ) : Cell → ℝ := DT S.eps (fhat S u)

/-- 能量 `E(u) = ½ūᵀAū`。 -/
noncomputable def energy (S : Seed2 Cell Face) (u : Cell → ℝ) : ℝ := (2:ℝ)⁻¹ * (u ⬝ᵥ Ah S u)

/-- 逐面能量 `e_σ = ½ (D_h u)_σ F̂_σ`（E = Σ_σ e_σ，`p1_energy_eq_sum_eFace`）。 -/
noncomputable def eFace (S : Seed2 Cell Face) (u : Cell → ℝ) (σ : Face) : ℝ :=
  (2:ℝ)⁻¹ * (Dh S.eps u σ * fhat S u σ)

/-- 有向面变量 `z = G_h u`：`z_σ = u|_{B(σ)}`（面基变量 = 块内单元均值，线性泛函）。 -/
def zOf (S : Seed2 Cell Face) (u : Cell → ℝ) : Face → Slot → ℝ :=
  fun σ i => u (S.slotCell σ i)

/-- 面共轭 `φ = ∂E/∂z`：`φ_{σ,i} = ½(ε_{slot(σ,i),σ} F̂_σ + t_{σ,i} (D_h u)_σ)`。 -/
noncomputable def phiOf (S : Seed2 Cell Face) (u : Cell → ℝ) : Face → Slot → ℝ :=
  fun σ i => (2:ℝ)⁻¹ * (S.eps (S.slotCell σ i) σ * fhat S u σ + tcoef S σ i * Dh S.eps u σ)

/-- 伴随 `G_h^T`：`(G_h^T φ)_K = Σ_σ Σ_i [slotCell σ i = K] φ_{σ,i}`。 -/
def GT (S : Seed2 Cell Face) (φ : Face → Slot → ℝ) : Cell → ℝ :=
  fun K => ∑ σ : Face, ∑ i : Slot, if S.slotCell σ i = K then φ σ i else 0

/-- 链式法则残差 `r = G_h^T φ`（**非** F=∂E/∂u：φ 是面共轭，F̂ 另行构造）。 -/
noncomputable def r (S : Seed2 Cell Face) (u : Cell → ℝ) : Cell → ℝ := GT S (phiOf S u)

/-- 二次型 `q_A(u) = ⟨u, A u⟩`。 -/
def qA (S : Seed2 Cell Face) (u : Cell → ℝ) : ℝ := u ⬝ᵥ Ah S u

/-- 装配矩阵元 `A_{K,L} = Σ_σ ε_{Kσ} Σ_i [slotCell σ i = L] t_{σ,i}`。 -/
def aentry (S : Seed2 Cell Face) (K L : Cell) : ℝ :=
  ∑ σ : Face, S.eps K σ * (∑ i : Slot, if S.slotCell σ i = L then tcoef S σ i else 0)

/-- 常数场刻画。 -/
def IsConst (u : Cell → ℝ) : Prop := ∃ c : ℝ, ∀ K : Cell, u K = c

/-- 梯度的一阶展开刻画（独立定义，不预设分解）：`E(u+v) = E(u) + ⟨g,v⟩ + E(v)`。 -/
def IsGrad (S : Seed2 Cell Face) (u g : Cell → ℝ) : Prop :=
  ∀ v : Cell → ℝ, energy S (u + v) = energy S u + g ⬝ᵥ v + energy S v

/-- 单胞基向量。 -/
def eK1 (K : Cell) : Cell → ℝ := fun L => if L = K then (1:ℝ) else 0

/-! ## 0b. 支撑引理 -/

theorem eK1_dotProduct (K : Cell) (v : Cell → ℝ) : eK1 K ⬝ᵥ v = v K := by
  have hterm : ∀ L : Cell, (if L = K then (1:ℝ) else 0) * v L = if L = K then v L else 0 := by
    intro L
    by_cases h : L = K <;> simp [h]
  simp only [dotProduct, eK1]
  rw [Finset.sum_congr rfl (fun L _ => hterm L)]
  simp [Finset.sum_ite_eq']

theorem v_dot_eK1 (v : Cell → ℝ) (K : Cell) : v ⬝ᵥ eK1 K = v K := by
  rw [dotProduct_comm, eK1_dotProduct]

/-- 槽位命中求和：`Σ_i [slotCell σ i = K] b(slotCell σ i)` 形。 -/
private lemma sum_ite_cell (S : Seed2 Cell Face) (σ : Face) (i : Slot) (b : Cell → ℝ) :
    (∑ L : Cell, (if S.slotCell σ i = L then b L else 0)) = b (S.slotCell σ i) := by
  classical
  simp [Finset.sum_ite_eq]

/-! ## 1. P1：r = D_h^T F̂（incidence 分解；面局部单值、两端反号、边界面单侧项） -/

theorem p1_fhat_block (S : Seed2 Cell Face) (u : Cell → ℝ) (σ : Face) :
    fhat S u σ = ∑ i : Slot, tcoef S σ i * u (S.slotCell σ i) := rfl

/-- 面单部单值：F̂_σ 只依赖 u|_{B(σ)}（单值面函数，两端共享同一数）。 -/
theorem p1_fhat_local (S : Seed2 Cell Face) (u v : Cell → ℝ) (σ : Face)
    (h : ∀ i : Slot, u (S.slotCell σ i) = v (S.slotCell σ i)) :
    fhat S u σ = fhat S v σ := by
  simp only [fhat]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

theorem p1_fhat_single_value (S : Seed2 Cell Face) (u : Cell → ℝ) (σ : Face) :
    fhat S u σ = ∑ i : Slot, tcoef S σ i * u (S.slotCell σ i) := rfl

theorem fhat_add (S : Seed2 Cell Face) (u v : Cell → ℝ) (σ : Face) :
    fhat S (u + v) σ = fhat S u σ + fhat S v σ := by
  simp only [fhat, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem fhat_smul (S : Seed2 Cell Face) (c : ℝ) (u : Cell → ℝ) (σ : Face) :
    fhat S (c • u) σ = c * fhat S u σ := by
  simp only [fhat, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Ah_add (S : Seed2 Cell Face) (u v : Cell → ℝ) :
    Ah S (u + v) = Ah S u + Ah S v := by
  funext K
  simp only [Ah, DT, Pi.add_apply]
  have hterm : ∀ σ : Face, S.eps K σ * fhat S (u + v) σ
      = S.eps K σ * fhat S u σ + S.eps K σ * fhat S v σ := by
    intro σ
    rw [fhat_add, mul_add]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_add_distrib]

theorem Ah_smul (S : Seed2 Cell Face) (c : ℝ) (u : Cell → ℝ) :
    Ah S (c • u) = c • Ah S u := by
  funext K
  simp only [Ah, DT, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ σ : Face, S.eps K σ * fhat S (c • u) σ
      = c * (S.eps K σ * fhat S u σ) := by
    intro σ
    rw [fhat_smul]
    ring
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← Finset.mul_sum]

theorem p1_energy_eq_sum_eFace (S : Seed2 Cell Face) (u : Cell → ℝ) :
    energy S u = ∑ σ : Face, eFace S u σ := by
  have h1 : (∑ K : Cell, u K * ∑ σ : Face, S.eps K σ * fhat S u σ)
      = ∑ σ : Face, (∑ K : Cell, S.eps K σ * u K) * fhat S u σ := by
    have hK : ∀ K : Cell, u K * ∑ σ : Face, S.eps K σ * fhat S u σ
        = ∑ σ : Face, u K * (S.eps K σ * fhat S u σ) := fun K => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl (fun K _ => hK K), Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hterm : ∀ K : Cell, u K * (S.eps K σ * fhat S u σ)
        = (S.eps K σ * u K) * fhat S u σ := fun K => by ring
    rw [Finset.sum_congr rfl (fun K _ => hterm K), ← Finset.sum_mul]
  simp only [energy, Ah, DT, Dh, eFace, dotProduct]
  rw [h1, Finset.mul_sum]

/-- 链式法则读法：`r = G_h^T φ`（25 槽位共轭的散布和；分解为单值通量另需 hsym）。 -/
theorem p1_r_eq_GhT_phi (S : Seed2 Cell Face) (u : Cell → ℝ) :
    r S u = GT S (phiOf S u) := rfl

private lemma sum_phi_split (S : Seed2 Cell Face) (u : Cell → ℝ) (σ : Face) (K : Cell) :
    (∑ i : Slot, if S.slotCell σ i = K then phiOf S u σ i else 0)
      = (2:ℝ)⁻¹ * ((∑ i : Slot, if S.slotCell σ i = K
            then S.eps (S.slotCell σ i) σ * fhat S u σ else 0)
          + (∑ i : Slot, if S.slotCell σ i = K then tcoef S σ i * Dh S.eps u σ else 0)) := by
  have hterm : ∀ i : Slot, (if S.slotCell σ i = K then phiOf S u σ i else 0)
      = (2:ℝ)⁻¹ * ((if S.slotCell σ i = K then S.eps (S.slotCell σ i) σ * fhat S u σ else 0)
          + (if S.slotCell σ i = K then tcoef S σ i * Dh S.eps u σ else 0)) := by
    intro i
    by_cases h : S.slotCell σ i = K
    · simp [h, phiOf]
    · simp [h]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, Finset.sum_add_distrib]

/-- 命中恒等式（hinj + hadjIn 承重）：`Σ_i [slot=K] ε_{slot} F̂_σ = ε_{Kσ} F̂_σ`。 -/
private lemma sum_ite_eps (S : Seed2 Cell Face) (u : Cell → ℝ) (σ : Face) (K : Cell) :
    (∑ i : Slot, if S.slotCell σ i = K then S.eps (S.slotCell σ i) σ * fhat S u σ else 0)
      = S.eps K σ * fhat S u σ := by
  classical
  by_cases hex : ∃ i : Slot, S.slotCell σ i = K
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hi
      have hne : S.slotCell σ i ≠ K := by
        intro hc
        exact hi (S.hinj σ (hc.trans hi₀.symm))
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  · push_neg at hex
    have heps : S.eps K σ = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := S.hadjIn K σ hne
      exact hex i hi
    rw [heps, zero_mul]
    apply Finset.sum_eq_zero
    intro i _
    simp [hex i]

private lemma sum_ite_t (S : Seed2 Cell Face) (u : Cell → ℝ) (σ : Face) (K : Cell) :
    (∑ i : Slot, if S.slotCell σ i = K then tcoef S σ i * Dh S.eps u σ else 0)
      = (∑ i : Slot, if S.slotCell σ i = K then tcoef S σ i else 0) * Dh S.eps u σ := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : S.slotCell σ i = K <;> simp [h]

/-- 通量按单元展开：`F̂_σ = Σ_L s(σ,L) ū_L`（s = 槽位部分列和）。 -/
private lemma fhat_eq (S : Seed2 Cell Face) (u : Cell → ℝ) (σ : Face) :
    fhat S u σ = ∑ L : Cell, (∑ i : Slot, if S.slotCell σ i = L then tcoef S σ i else 0) * u L := by
  classical
  have hL : (∑ L : Cell, (∑ i : Slot, if S.slotCell σ i = L then tcoef S σ i else 0) * u L)
      = ∑ L : Cell, ∑ i : Slot, (if S.slotCell σ i = L then tcoef S σ i else 0) * u L :=
    Finset.sum_congr rfl fun L _ => Finset.sum_mul _ _ _
  rw [hL, Finset.sum_comm]
  simp only [fhat]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ L : Cell, (if S.slotCell σ i = L then tcoef S σ i else 0) * u L
      = if S.slotCell σ i = L then tcoef S σ i * u L else 0 := by
    intro L
    by_cases h : S.slotCell σ i = L <;> simp [h]
  rw [Finset.sum_congr rfl (fun L _ => hterm L)]
  exact (sum_ite_cell S σ i (fun L => tcoef S σ i * u L)).symm

/-- 装配矩阵读法（L4）：`(A u)_K = Σ_L A_{K,L} u_L`。 -/
theorem Ah_eq (S : Seed2 Cell Face) (u : Cell → ℝ) (K : Cell) :
    DT S.eps (fhat S u) K = ∑ L : Cell, aentry S K L * u L := by
  have h : ∀ σ : Face, S.eps K σ * fhat S u σ
      = ∑ L : Cell, S.eps K σ
          * ((∑ i : Slot, if S.slotCell σ i = L then tcoef S σ i else 0) * u L) := by
    intro σ
    rw [fhat_eq, Finset.mul_sum]
  simp only [DT]
  rw [Finset.sum_congr rfl (fun σ _ => h σ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hterm : ∀ σ : Face,
      S.eps K σ * ((∑ i : Slot, if S.slotCell σ i = L then tcoef S σ i else 0) * u L)
      = (S.eps K σ * (∑ i : Slot, if S.slotCell σ i = L then tcoef S σ i else 0)) * u L :=
    fun σ => by ring
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← Finset.sum_mul]
  simp only [aentry]

/-- 第二项坍缩（L3）：`Σ_σ s(σ,K) (D_h u)_σ = Σ_L A_{L,K} u_L`。 -/
private lemma sum_scoef (S : Seed2 Cell Face) (K : Cell) (u : Cell → ℝ) :
    (∑ σ : Face, (∑ i : Slot, if S.slotCell σ i = K then tcoef S σ i else 0) * Dh S.eps u σ)
      = ∑ L : Cell, aentry S L K * u L := by
  have h : ∀ σ : Face, (∑ i : Slot, if S.slotCell σ i = K then tcoef S σ i else 0) * Dh S.eps u σ
      = ∑ L : Cell, ((∑ i : Slot, if S.slotCell σ i = K then tcoef S σ i else 0)
          * (S.eps L σ * u L)) := by
    intro σ
    simp only [Dh]
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun σ _ => h σ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hterm : ∀ σ : Face,
      (∑ i : Slot, if S.slotCell σ i = K then tcoef S σ i else 0) * (S.eps L σ * u L)
      = (S.eps L σ * (∑ i : Slot, if S.slotCell σ i = K then tcoef S σ i else 0)) * u L :=
    fun σ => by ring
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← Finset.sum_mul]
  simp only [aentry]

/-- **P1 合同主定理（结构恒等式）：r = D_h^T F̂**——
链式法则残差 `r = G_h^T φ` 坍缩为单值面通量 `F̂_σ = t_σ·ū|_{B(σ)}` 的 incidence 散度。
承重假设 `hsym`（A_{KL}=A_{LK}）= M_patch 对称匹配系统的合同内容；显式构造的 F̂ 不是 ∂E/∂u。 -/
theorem p1_r_eq_DT_fhat (S : Seed2 Cell Face)
    (hsym : ∀ K L : Cell, aentry S K L = aentry S L K) (u : Cell → ℝ) :
    r S u = DT S.eps (fhat S u) := by
  funext K
  have hper : ∀ σ : Face, (∑ i : Slot, if S.slotCell σ i = K then phiOf S u σ i else 0)
      = (2:ℝ)⁻¹ * (S.eps K σ * fhat S u σ
          + (∑ i : Slot, if S.slotCell σ i = K then tcoef S σ i else 0) * Dh S.eps u σ) := by
    intro σ
    rw [sum_phi_split, sum_ite_eps, sum_ite_t]
  have h2 : (∑ σ : Face, (∑ i : Slot, if S.slotCell σ i = K then tcoef S σ i else 0) * Dh S.eps u σ)
      = ∑ L : Cell, aentry S L K * u L := sum_scoef S K u
  have h3 : (∑ σ : Face, S.eps K σ * fhat S u σ) = ∑ L : Cell, aentry S K L * u L := Ah_eq S u K
  simp only [r, GT]
  rw [Finset.sum_congr rfl (fun σ _ => hper σ), ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [h3, h2, Ah_eq]
  have hsym' : (∑ L : Cell, aentry S L K * u L) = ∑ L : Cell, aentry S K L * u L :=
    Finset.sum_congr rfl fun L _ => by rw [hsym L K]
  rw [hsym']
  ring

/-- 残差逐面分解（D_h^T 读法，逐字）。 -/
theorem p1_resid_decompose (S : Seed2 Cell Face) (u : Cell → ℝ) (K : Cell) :
    DT S.eps (fhat S u) K = ∑ σ : Face, S.eps K σ * fhat S u σ := rfl

theorem p1_resid_erase (S : Seed2 Cell Face) (u : Cell → ℝ) (K : Cell) (σ : Face) :
    DT S.eps (fhat S u) K
      = S.eps K σ * fhat S u σ
        + ∑ τ ∈ (Finset.univ : Finset Face).erase σ, S.eps K τ * fhat S u τ :=
  (Finset.add_sum_erase (s := (Finset.univ : Finset Face))
    (fun τ : Face => S.eps K τ * fhat S u τ) (Finset.mem_univ σ)).symm

/-- **两端反号（恒等式级）**：内部面 σ=K|L 两端贡献互为相反数。 -/
theorem p1_two_end_antisym (S : Seed2 Cell Face) (u : Cell → ℝ) (K L : Cell) (σ : Face)
    (hK : S.eps K σ = 1) (hL : S.eps L σ = -1) :
    (DT S.eps (fhat S u) K
      - ∑ τ ∈ (Finset.univ : Finset Face).erase σ, S.eps K τ * fhat S u τ)
      = -(DT S.eps (fhat S u) L
          - ∑ τ ∈ (Finset.univ : Finset Face).erase σ, S.eps L τ * fhat S u τ) := by
  rw [p1_resid_erase S u K σ, p1_resid_erase S u L σ, hK, hL]
  ring

/-- 两胞反号（同一单值面通量，两端共享）：`F_{K,σ} = −F_{L,σ}`。 -/
theorem p1_two_end_flux_antisym (S : Seed2 Cell Face) (u : Cell → ℝ) (K L : Cell) (σ : Face)
    (hK : S.eps K σ = 1) (hL : S.eps L σ = -1) :
    S.eps K σ * fhat S u σ = -(S.eps L σ * fhat S u σ) := by
  rw [hK, hL]
  ring

/-- **边界面单侧项**：单侧面 σ 只邻 K ⇒ σ 的贡献只进 K 的方程。 -/
theorem p1_boundary_single_sided (S : Seed2 Cell Face) (u : Cell → ℝ) (K L : Cell) (σ : Face)
    (hbd : S.eps K σ = -1 ∧ ∀ M : Cell, M ≠ K → S.eps M σ = 0) (hL : L ≠ K) :
    S.eps L σ * fhat S u σ = 0 := by
  rw [(hbd.2 L hL), zero_mul]

/-- 全局守恒恒等式：`Σ_K r_K = Σ_σ (Σ_K ε_{Kσ}) F̂_σ`。 -/
theorem p1_sum_resid (S : Seed2 Cell Face) (u : Cell → ℝ) :
    ∑ K : Cell, DT S.eps (fhat S u) K
      = ∑ σ : Face, (∑ K : Cell, S.eps K σ) * fhat S u σ := by
  simp only [DT]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => (Finset.sum_mul _ _ _).symm

/-- 无源相容：闭网格（周期/Neumann，每面 Σ_K ε_{Kσ}=0）⇒ Σ_K r_K = 0。 -/
theorem p1_conservation (S : Seed2 Cell Face) (u : Cell → ℝ)
    (hzero : ∀ σ : Face, ∑ K : Cell, S.eps K σ = 0) :
    ∑ K : Cell, DT S.eps (fhat S u) K = 0 := by
  rw [p1_sum_resid]
  exact Finset.sum_eq_zero fun σ _ => by rw [hzero σ, zero_mul]

theorem p1_boundary_closure (S : Seed2 Cell Face) (u : Cell → ℝ)
    (hsum : ∀ σ : Face, ∑ K : Cell, S.eps K σ = -1) :
    ∑ K : Cell, DT S.eps (fhat S u) K = ∑ σ : Face, - fhat S u σ := by
  rw [p1_sum_resid]
  exact Finset.sum_congr rfl fun σ _ => by rw [hsum σ, neg_one_mul]

/-- 一阶展开（IsGrad 刻画）：A 对称 ⇒ `Ah u` 是 E 的梯度。 -/
theorem p1_grad (S : Seed2 Cell Face)
    (hsym : ∀ u v : Cell → ℝ, u ⬝ᵥ Ah S v = v ⬝ᵥ Ah S u) (u : Cell → ℝ) :
    IsGrad S u (Ah S u) := by
  intro v
  have hz : Ah S (u + v) = Ah S u + Ah S v := Ah_add S u v
  have hdot : (u + v) ⬝ᵥ (Ah S u + Ah S v)
      = u ⬝ᵥ Ah S u + u ⬝ᵥ Ah S v + v ⬝ᵥ Ah S u + v ⬝ᵥ Ah S v := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct]
    ring
  simp only [energy, hz, hdot]
  rw [dotProduct_comm (Ah S u) v, hsym v u]
  ring

/-- 梯度唯一性：一阶展开刻画的 g 唯一。 -/
theorem p1_grad_unique (S : Seed2 Cell Face) (u : Cell → ℝ) {g g' : Cell → ℝ}
    (h : IsGrad S u g) (h' : IsGrad S u g') : g = g' := by
  funext K
  have hkey : g ⬝ᵥ eK1 K = g' ⬝ᵥ eK1 K := by
    have h3 : energy S u + g ⬝ᵥ eK1 K + energy S (eK1 K)
        = energy S u + g' ⬝ᵥ eK1 K + energy S (eK1 K) :=
      (h (eK1 K)).symm.trans (h' (eK1 K))
    simp only [add_right_cancel_iff, add_left_cancel_iff] at h3
    exact h3
  rw [← v_dot_eK1 g K, ← v_dot_eK1 g' K, hkey]

/-- 梯度合同：任何 IsGrad 梯度 = D_h^T F̂（= r，由 p1_r_eq_DT_fhat）。 -/
theorem p1_grad_eq_resid (S : Seed2 Cell Face)
    (hsymOp : ∀ u v : Cell → ℝ, u ⬝ᵥ Ah S v = v ⬝ᵥ Ah S u)
    (hsym : ∀ K L : Cell, aentry S K L = aentry S L K)
    (u g : Cell → ℝ) (hg : IsGrad S u g) : g = DT S.eps (fhat S u) := by
  have h1 : g = Ah S u := p1_grad_unique S u hg (p1_grad S hsymOp u)
  rw [h1]
  exact rfl

/-! ## 2. P2：ker A_h = ker G_h = 常数（binder 显式；周期 = PSD + 常数核） -/

/-- 矩条件 `C_σ t_σ = d_σ`（由定义方程 htEx + hnull 推出，无额外假设）。 -/
theorem p2_moment (S : Seed2 Cell Face) (σ : Face) (m : MBasis) :
    (∑ i : Slot, C S σ m i * tcoef S σ i) = S.d σ m := by
  have hsplit : ∀ i : Slot, C S σ m i * tcoef S σ i
      = C S σ m i * S.tEx σ i
        + ∑ k : Fin 19, S.cSym σ k * (C S σ m i * S.N σ i k) := by
    intro i
    simp only [tcoef, mul_add]
    rw [Finset.mul_sum]
    have hterm : ∀ k : Fin 19, C S σ m i * (S.N σ i k * S.cSym σ k)
        = S.cSym σ k * (C S σ m i * S.N σ i k) := fun k => by ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
  have hnull' : (∑ i : Slot, ∑ k : Fin 19, S.cSym σ k * (C S σ m i * S.N σ i k)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum]
    have hk : (∑ i : Slot, C S σ m i * S.N σ i k) = 0 := by
      simpa only [C] using S.hnull σ k m
    rw [hk, mul_zero]
  rw [hnull', add_zero]
  simpa only [C] using S.htEx σ m

/-- **结构性计数（无条件，与网格无关）**：`dim ker C_σ ≥ 25 − 6 = 19`——
25 槽位 ⇒ 零空间恒 ≥19 维（零空间修正 N_σ 的结构根源）。 -/
theorem p2_slot_nullspace (S : Seed2 Cell Face) (σ : Face) :
    19 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (C S σ))) := by
  classical
  set f := Matrix.mulVecLin (C S σ)
  have hsum : Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker f)
      = Module.finrank ℝ (Slot → ℝ) := LinearMap.finrank_range_add_finrank_ker f
  have h25 : Module.finrank ℝ (Slot → ℝ) = 25 :=
    (Module.finrank_eq_card_basis (Pi.basisFun ℝ Slot)).trans (Fintype.card_fin 25)
  have h6 : Module.finrank ℝ (MBasis → ℝ) = 6 :=
    (Module.finrank_eq_card_basis (Pi.basisFun ℝ MBasis)).trans (Fintype.card_fin 6)
  have hle : Module.finrank ℝ (LinearMap.range f) ≤ 6 :=
    le_trans (Submodule.finrank_le (LinearMap.range f)) (by rw [h6])
  rw [h25] at hsum
  omega

/-- 通量系数行和为零：`Σ_i t_{σ,i} = 0`（常数单项式行：C 行 = 1、d 行 = 0）。 -/
theorem p2_const_flux_sum (S : Seed2 Cell Face) (σ : Face) : (∑ i : Slot, tcoef S σ i) = 0 := by
  have h := p2_moment S σ 0
  simp only [C] at h
  rw [S.hd_zero σ] at h
  have h2 : (∑ i : Slot, tcoef S σ i)
      = ∑ i : Slot, S.avg 0 (S.slotCell σ i) * tcoef S σ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.havg_one (S.slotCell σ i), one_mul]
  rw [h2, h]

/-- 常数场通量为零。 -/
theorem p2_const_flux_zero (S : Seed2 Cell Face) (c : ℝ) (σ : Face) :
    fhat S (fun _ => c) σ = 0 := by
  simp only [fhat]
  have h := p2_const_flux_sum S σ
  calc (∑ i : Slot, tcoef S σ i * c) = c * ∑ i : Slot, tcoef S σ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = c * 0 := by rw [h]
    _ = 0 := by ring

/-- 常数 ∈ ker（精确部分保证）：A·1 = 0、行和为零。 -/
theorem p2_const_in_ker (S : Seed2 Cell Face) (c : ℝ) : Ah S (fun _ => c) = 0 := by
  funext K
  simp only [Ah, DT, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro σ _
  rw [p2_const_flux_zero, mul_zero]

theorem p2_const_field_in_ker (S : Seed2 Cell Face) (u : Cell → ℝ) (h : IsConst u) :
    Ah S u = 0 := by
  obtain ⟨c, hc⟩ := h
  have : u = fun _ => c := funext hc
  rw [this]
  exact p2_const_in_ker S c

/-! ### P2 拓扑侧：ker G_h = 常数（G_h = −D_h；FaceTwo + 连通） -/

/-- 面形状（闭网格/内部面口径，周期/Neumann）：每面恰两胞、ε=+1/−1、其余 0。 -/
def FaceTwo (eps : Cell → Face → ℝ) : Prop :=
  ∀ σ : Face, ∃ (K L : Cell), K ≠ L ∧ eps K σ = 1 ∧ eps L σ = -1 ∧
    ∀ M : Cell, M ≠ K → M ≠ L → eps M σ = 0

/-- 面形状（一般网格）：两胞反号 ±1 或单侧 −1（Dirichlet 边界）。 -/
def FaceShape (eps : Cell → Face → ℝ) : Prop :=
  ∀ σ : Face, (∃ (K L : Cell), K ≠ L ∧ eps K σ = 1 ∧ eps L σ = -1 ∧
      ∀ M : Cell, M ≠ K → M ≠ L → eps M σ = 0)
    ∨ (∃ (K : Cell), eps K σ = -1 ∧ ∀ M : Cell, M ≠ K → eps M σ = 0)

/-- 面邻接（共享一个两胞面的胞相邻）。 -/
def Adj (eps : Cell → Face → ℝ) (K L : Cell) : Prop :=
  K ≠ L ∧ ∃ σ : Face, eps K σ ≠ 0 ∧ eps L σ ≠ 0

theorem sum_two {eps : Cell → Face → ℝ} {K L : Cell} {σ : Face}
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

theorem sum_one {eps : Cell → Face → ℝ} {K : Cell} {σ : Face} (hK : eps K σ = -1)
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

theorem uK_eq_uL_of_kerD {eps : Cell → Face → ℝ} {u : Cell → ℝ}
    (hshape : FaceShape eps) (hD : Dh eps u = 0)
    {A B : Cell} (hadj : Adj eps A B) : u A = u B := by
  obtain ⟨hne, σ, hA, hB⟩ := hadj
  rcases hshape σ with h2 | h1
  · obtain ⟨K, L, hKL, hK, hL, hrest⟩ := h2
    have hKLsum : u K - u L = 0 := by
      have hsum0 : (∑ M : Cell, eps M σ * u M) = 0 := by
        have hthis := congrFun hD σ
        simpa only [Dh, Pi.zero_apply] using hthis
      rw [sum_two hK hL hKL hrest u] at hsum0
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

/-- **ker G_h = 常数**（FaceTwo + 连通 binder；跳跃映射的拓扑事实）。 -/
theorem p2_kerDh_eq_const {eps : Cell → Face → ℝ}
    (hface : FaceTwo eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj eps) K L)
    (u : Cell → ℝ) : Dh eps u = 0 ↔ ∀ K L : Cell, u K = u L := by
  have hshape : FaceShape eps := fun σ => Or.inl (hface σ)
  constructor
  · intro hD K L
    have hstep : ∀ A B : Cell, Relation.ReflTransGen (Adj eps) A B → u A = u B := by
      intro A B h
      induction h with
      | refl => rfl
      | tail hgen hstp ih => exact ih.trans (uK_eq_uL_of_kerD hshape hD hstp)
    exact hstep K L (hconn K L)
  · intro hc
    funext σ
    obtain ⟨K, L, hKL, hK, hL, hrest⟩ := hface σ
    have hall : (∑ M : Cell, eps M σ * u M) = u K - u L := sum_two hK hL hKL hrest u
    have hz : (∑ M : Cell, eps M σ * u M) = 0 := by
      rw [hall, hc K L, sub_self]
    simpa only [Dh, Pi.zero_apply] using hz

/-- **P2 核刻画（binder 显式）：ker A_h = 常数**——
链 `Ah u = 0 →(hdivfree) F̂(u)=0 →(hkerT) u=常数`；反向 = 常数 ∈ ker。
hkerT = 通量算子 T 的核刻画（系数堆叠秩条件，F2 对象）；hdivfree = 无离散无散通量。
两者只谈 T/D_h 的像与核，严格弱于结论。 -/
theorem p2_kerA_eq_const (S : Seed2 Cell Face)
    (hdivfree : ∀ u : Cell → ℝ, Ah S u = 0 → fhat S u = 0)
    (hkerT : ∀ u : Cell → ℝ, fhat S u = 0 → IsConst u) (u : Cell → ℝ) :
    Ah S u = 0 ↔ IsConst u := by
  constructor
  · intro h
    exact hkerT u (hdivfree u h)
  · intro hc
    exact p2_const_field_in_ker S u hc

/-- **P2 合同口径：ker A_h = ker G_h = 常数**（周期/Neumann：PSD + 常数核）。 -/
theorem p2_kerA_eq_kerG (S : Seed2 Cell Face)
    (hface : FaceTwo S.eps)
    (hconn : ∀ K L : Cell, Relation.ReflTransGen (Adj S.eps) K L)
    (hdivfree : ∀ u : Cell → ℝ, Ah S u = 0 → fhat S u = 0)
    (hkerT : ∀ u : Cell → ℝ, fhat S u = 0 → IsConst u) (u : Cell → ℝ) :
    Ah S u = 0 ↔ Dh S.eps u = 0 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (p2_kerA_eq_const S hdivfree hkerT u).mp h
    have heq : u = fun _ => c := funext hc
    rw [heq]
    have hall : ∀ K L : Cell, (fun _ : Cell => c) K = (fun _ : Cell => c) L :=
      fun K L => rfl
    exact (p2_kerDh_eq_const hface hconn (fun _ : Cell => c)).mpr hall
  · intro h
    have hall : ∀ K L : Cell, u K = u L := (p2_kerDh_eq_const hface hconn u).mp h
    by_cases hn : Nonempty Cell
    · exact (p2_kerA_eq_const S hdivfree hkerT u).mpr
        ⟨u (Classical.choice hn), fun K => hall K (Classical.choice hn)⟩
    · have hf : ∀ K : Cell, False := fun K => hn ⟨K⟩
      exact (p2_kerA_eq_const S hdivfree hkerT u).mpr ⟨0, fun K => (hf K).elim⟩

/-! ### P2 SPD 口径：半正定 / 严格正定（零均值商空间） -/

private lemma qA_expand (S : Seed2 Cell Face)
    (hsym : ∀ u v : Cell → ℝ, u ⬝ᵥ Ah S v = v ⬝ᵥ Ah S u)
    (u w : Cell → ℝ) (t : ℝ) :
    qA S (u + t • w) = qA S u + 2 * t * (w ⬝ᵥ Ah S u) + t * t * qA S w := by
  have h1 : Ah S (u + t • w) = Ah S u + t • Ah S w := by
    rw [Ah_add, Ah_smul]
  have h2 : (u + t • w) ⬝ᵥ (Ah S u + t • Ah S w)
      = u ⬝ᵥ Ah S u + t * (u ⬝ᵥ Ah S w) + t * (w ⬝ᵥ Ah S u) + t * t * (w ⬝ᵥ Ah S w) := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  simp only [qA]
  rw [h1, h2, hsym u w]
  ring

/-- **PSD 口径**：`A u = 0 ↔ q_A(u) = 0`（hpsd = W_h 半正定侧；对称 + 半正定的极化）。 -/
theorem p2_psd_char (S : Seed2 Cell Face)
    (hsym : ∀ u v : Cell → ℝ, u ⬝ᵥ Ah S v = v ⬝ᵥ Ah S u)
    (hpsd : ∀ u : Cell → ℝ, 0 ≤ qA S u) (u : Cell → ℝ) :
    Ah S u = 0 ↔ qA S u = 0 := by
  constructor
  · intro h
    simp only [qA, h, dotProduct_zero]
  · intro hq
    funext K
    rw [Pi.zero_apply]
    by_contra hb
    have hbsq : ∀ t : ℝ, 0 ≤ 2 * t * ((Ah S u) K) + t * t * qA S (eK1 K) := by
      intro t
      have h0 := hpsd (u + t • eK1 K)
      have hexp : qA S (u + t • eK1 K)
          = 2 * t * ((Ah S u) K) + t * t * qA S (eK1 K) := by
        rw [qA_expand S hsym u (eK1 K) t, hq, zero_add, eK1_dotProduct]
      rw [hexp] at h0
      exact h0
    rcases eq_or_lt_of_le (hpsd (eK1 K)) with h0' | hpos
    · have h0 : qA S (eK1 K) = 0 := h0'.symm
      have hA := hbsq (-(Ah S u) K)
      rw [h0, mul_zero, add_zero] at hA
      have hzz : (Ah S u) K * (Ah S u) K = 0 := by nlinarith
      exact hb (mul_self_eq_zero.mp hzz)
    · have hB : (0:ℝ) < qA S (eK1 K) := hpos
      have hA := hbsq (-((Ah S u) K) / qA S (eK1 K))
      have hsimp : 2 * (-((Ah S u) K) / qA S (eK1 K)) * (Ah S u) K
          + (-((Ah S u) K) / qA S (eK1 K)) * (-((Ah S u) K) / qA S (eK1 K)) * qA S (eK1 K)
          = -(((Ah S u) K)^2 / qA S (eK1 K)) := by
        field_simp
        ring
      rw [hsimp] at hA
      have hnonneg : (0:ℝ) ≤ ((Ah S u) K)^2 / qA S (eK1 K) :=
        div_nonneg (sq_nonneg _) (le_of_lt hB)
      have hz2 : ((Ah S u) K)^2 / qA S (eK1 K) = 0 :=
        le_antisymm (neg_nonneg.mp hA) hnonneg
      rw [div_eq_zero_iff] at hz2
      rcases hz2 with hsq | hcontra
      · exact hb (sq_eq_zero_iff.mp hsq)
      · exact absurd hcontra (ne_of_gt hB)

/-- **零均值商空间上的严格正定**（Dirichlet/零均值口径；周期禁写 SPD）。 -/
theorem p2_zero_mean_spd (S : Seed2 Cell Face) (hne : Nonempty Cell)
    (hsym : ∀ u v : Cell → ℝ, u ⬝ᵥ Ah S v = v ⬝ᵥ Ah S u)
    (hpsd : ∀ u : Cell → ℝ, 0 ≤ qA S u)
    (hdivfree : ∀ u : Cell → ℝ, Ah S u = 0 → fhat S u = 0)
    (hkerT : ∀ u : Cell → ℝ, fhat S u = 0 → IsConst u)
    (u : Cell → ℝ) (hmean : ∑ K : Cell, u K = 0) (hne0 : u ≠ 0) :
    0 < qA S u := by
  have hle := hpsd u
  refine lt_of_le_of_ne hle (fun heq => hne0 ?_)
  have hker : Ah S u = 0 := (p2_psd_char S hsym hpsd u).mpr heq.symm
  have hc : IsConst u := (p2_kerA_eq_const S hdivfree hkerT u).mp hker
  obtain ⟨c, hc'⟩ := hc
  have hcard : (Fintype.card Cell : ℝ) * c = 0 := by
    have := hmean
    rw [show (∑ K : Cell, u K) = ∑ K : Cell, c from Finset.sum_congr rfl fun K _ => hc' K] at this
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using this
  have hpos : (0:ℝ) < Fintype.card Cell := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hne)
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hcard with h | h
    · exact absurd h (ne_of_gt hpos)
    · exact h
  funext K
  rw [Pi.zero_apply, hc' K, hc0]

/-- **周期/Neumann 口径：A_h 半正定 + ker = 常数**（陈述不得写 SPD）。 -/
theorem p2_periodic_psd_const_ker (S : Seed2 Cell Face)
    (hsym : ∀ u v : Cell → ℝ, u ⬝ᵥ Ah S v = v ⬝ᵥ Ah S u)
    (hpsd : ∀ u : Cell → ℝ, 0 ≤ qA S u)
    (hdivfree : ∀ u : Cell → ℝ, Ah S u = 0 → fhat S u = 0)
    (hkerT : ∀ u : Cell → ℝ, fhat S u = 0 → IsConst u)
    (u : Cell → ℝ) : 0 ≤ qA S u ∧ (Ah S u = 0 ↔ IsConst u) :=
  ⟨hpsd u, p2_kerA_eq_const S hdivfree hkerT u⟩

/-! ## 3. P3：复现定理（flux 级 Q₂ 精确 ⇒ residual 级 P₂ 精确） -/

/-- 制造数据：p = Σ_m a_m·m ∈ Q₂ 的胞平均 `ū_K = Σ_m a_m·avg_m K`。 -/
def polyData (S : Seed2 Cell Face) (a : MBasis → ℝ) : Cell → ℝ :=
  fun K => ∑ m : MBasis, a m * S.avg m K

/-- 精确通量泛函 `dFlux_σ(a) = Σ_m a_m d_{σ,m} = −∫_σ Λ∇p·n`（d 的定义）。 -/
def dFlux (S : Seed2 Cell Face) (a : MBasis → ℝ) (σ : Face) : ℝ :=
  ∑ m : MBasis, a m * S.d σ m

/-- **P3 flux 级复现（无条件，纯线性代数）**：Q₂ 制造数据的通量精确
`F̂_σ(polyData a) = Σ_m a_m d_{σ,m} = −∫_σ Λ∇p·n`（矩条件 C t = d 的内容）。 -/
theorem p3_flux_exact (S : Seed2 Cell Face) (a : MBasis → ℝ) (σ : Face) :
    fhat S (polyData S a) σ = dFlux S a σ := by
  have hterm : ∀ i : Slot, tcoef S σ i * polyData S a (S.slotCell σ i)
      = ∑ m : MBasis, a m * (C S σ m i * tcoef S σ i) := by
    intro i
    simp only [polyData]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by simp only [C]; ring
  simp only [fhat, dFlux]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, p2_moment]

/-- **P3 residual 级复现**：`A(polyData a) = D_h^T(dFlux a)`——
制造解的残差 = 精确通量的 incidence 散度（P1 的 F̂ 链 + flux 级复现）。 -/
theorem p3_residual_reproduction (S : Seed2 Cell Face) (a : MBasis → ℝ) :
    Ah S (polyData S a) = fun K : Cell => ∑ σ : Face, S.eps K σ * dFlux S a σ := by
  funext K
  simp only [Ah, DT]
  exact Finset.sum_congr rfl fun σ _ => by rw [p3_flux_exact]

/-! ## 4. P4：无自由参数（唯一性） -/

/-- **t^ex 唯一（最小范数解）**：C t' = d 且 t' ∈ range Cᵀ ⇒ t' = t^ex。
承重：ker C ∩ range Cᵀ = {0}（w = Cᵀv ∧ Cw=0 ⇒ ‖w‖² = vᵀCw = 0）。 -/
theorem p4_pinv_unique (S : Seed2 Cell Face) (σ : Face) (t' : Slot → ℝ)
    (ht : ∀ m : MBasis, (∑ i : Slot, C S σ m i * t' i) = S.d σ m)
    (hmin : ∃ y : MBasis → ℝ, ∀ i : Slot, t' i = ∑ m : MBasis, y m * C S σ m i) :
    t' = S.tEx σ := by
  obtain ⟨y, hy⟩ := hmin
  obtain ⟨y0, hy0⟩ := S.hminnorm σ
  have hcol : ∀ m : MBasis, (∑ i : Slot, C S σ m i * (t' i - S.tEx σ i)) = 0 := by
    intro m
    have hterm : ∀ i : Slot, C S σ m i * (t' i - S.tEx σ i)
        = C S σ m i * t' i - C S σ m i * S.tEx σ i := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, ht m]
    have hEx : (∑ i : Slot, C S σ m i * S.tEx σ i) = S.d σ m := by
      simpa only [C] using S.htEx σ m
    rw [hEx, sub_self]
  have hdif : ∀ i : Slot, t' i - S.tEx σ i = ∑ m : MBasis, (y m - y0 m) * C S σ m i := by
    intro i
    rw [hy i, hy0 i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by simp only [C]; ring
  have hww : (fun i : Slot => t' i - S.tEx σ i) ⬝ᵥ (fun i : Slot => t' i - S.tEx σ i) = 0 := by
    have hterm : ∀ i : Slot, (t' i - S.tEx σ i) * (t' i - S.tEx σ i)
        = ∑ m : MBasis, (y m - y0 m) * (C S σ m i * (t' i - S.tEx σ i)) := by
      intro i
      nth_rw 1 [hdif i]
      rw [Finset.sum_mul]
      have hterm2 : ∀ m : MBasis, ((y m - y0 m) * C S σ m i) * (t' i - S.tEx σ i)
          = (y m - y0 m) * (C S σ m i * (t' i - S.tEx σ i)) := fun m => by ring
      rw [Finset.sum_congr rfl (fun m _ => hterm2 m)]
    simp only [dotProduct]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← Finset.mul_sum, hcol m, mul_zero]
  have hvec : (fun i : Slot => t' i - S.tEx σ i) = 0 := dotProduct_self_eq_zero.mp hww
  funext i
  exact sub_eq_zero.mp (congrFun hvec i)

/-- **c^sym 唯一**：M_patch 单射（可逆）⇒ M_patch c = b_patch 的解唯一。 -/
theorem p4_corr_unique (S : Seed2 Cell Face) (σ : Face) (c' : Fin 19 → ℝ)
    (hc : ∀ k : Fin 19, (∑ j : Fin 19, S.Mpatch σ k j * c' j) = S.bpatch σ k) :
    c' = S.cSym σ := by
  refine S.hMinv σ ?_
  funext k
  show (∑ j : Fin 19, S.Mpatch σ k j * c' j) = ∑ j : Fin 19, S.Mpatch σ k j * S.cSym σ j
  rw [hc k, S.hMsolve σ k]

/-- **P4 合同结论（无拟合自由度）**：整条规则 `t = t^ex + N c^sym` 由 (geom, Λ) 闭式唯一确定。 -/
theorem p4_rule_unique (S : Seed2 Cell Face) (σ : Face) (tEx' : Slot → ℝ) (c' : Fin 19 → ℝ)
    (ht : ∀ m : MBasis, (∑ i : Slot, C S σ m i * tEx' i) = S.d σ m)
    (hmin : ∃ y : MBasis → ℝ, ∀ i : Slot, tEx' i = ∑ m : MBasis, y m * C S σ m i)
    (hc : ∀ k : Fin 19, (∑ j : Fin 19, S.Mpatch σ k j * c' j) = S.bpatch σ k) :
    (fun i : Slot => tEx' i + ∑ k : Fin 19, S.N σ i k * c' k) = tcoef S σ := by
  have h1 : tEx' = S.tEx σ := p4_pinv_unique S σ tEx' ht hmin
  have h2 : c' = S.cSym σ := p4_corr_unique S σ c' hc
  simp only [h1, h2]
  exact rfl

/-! ## 5. 公理审计 -/

#print axioms ProbeSeed2.p1_r_eq_DT_fhat
#print axioms ProbeSeed2.p1_grad_eq_resid
#print axioms ProbeSeed2.p2_kerA_eq_const
#print axioms ProbeSeed2.p2_kerA_eq_kerG
#print axioms ProbeSeed2.p2_slot_nullspace
#print axioms ProbeSeed2.p2_const_in_ker
#print axioms ProbeSeed2.p2_zero_mean_spd
#print axioms ProbeSeed2.p3_flux_exact
#print axioms ProbeSeed2.p3_residual_reproduction
#print axioms ProbeSeed2.p4_pinv_unique
#print axioms ProbeSeed2.p4_rule_unique

end ProbeSeed2
