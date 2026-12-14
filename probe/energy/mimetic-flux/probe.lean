import Mathlib

open scoped Matrix

/-!
# probe/energy/mimetic-flux/probe.lean —— mimetic/H(div) 面通量能量（守恒硬约束 + 静态凝聚）

候选规格 `probe/energy/mimetic-flux/spec.md`。能量
`E(q) = ½ Σ_K q_Kᵀ W_K q_K`，`W_K` SPD、由几何 + Λ 经矩矩阵伪逆构造（无自由常数）；
硬约束 `Bᵀ q = f`（逐胞散度 = 源）；KKT ⇒ `q = W⁻¹Bu`、凝聚 `A = BᵀW⁻¹B`、`Au = f`；
面通量规则 `F̂_{K,σ} = q_σ · (定向)`。

## 数学论证（规则 1：先脱离 Lean 写清，再形式化）

**离散变量。** 胞 `Cell`、面 `Face` 有限型；拓扑 `left/right : Face → Cell`——每面恰两个相邻胞
且两端不同（边界面按 spec §5 的 Dirichlet 消除并入 f，此处只建内面拓扑；M-fog M1 如实标注）。
定向符号 `sign K σ = +1 (K = left σ) / −1 (K = right σ) / 0`。单值面自由度 `q : Face → ℝ`
（H(div) 共形：一个面一套自由度，两胞共享）。面通量 `F̂ q K σ = sign K σ · q σ`；
离散散度 `div q K = Σ_σ F̂ q K σ`；跳/散度矩阵 `B σ K = sign K σ`，于是 `Bᵀ q = div q`
且 `(B u)_σ = u(left σ) − u(right σ)`。

**P1（守恒机制，结构恒等式）。**
(i) 两胞反对称：`F̂ q (left σ) σ + F̂ q (right σ) σ = q_σ − q_σ = 0`——单一自由度 + 定向，
守恒不是推导出来的恒等式而是定义本身；
(ii) 能量梯度 = 面通量定向和：KKT 给 `q = W⁻¹Bu`，`A = BᵀW⁻¹B`，故
`A u = Bᵀ q = div q = Σ_σ F̂ q · σ`，且 `Ê(u) = ½ uᵀAu − fᵀu` 的一阶变分
`Ê(u+v) − Ê(u) = (Au − f)ᵀv + ½ vᵀAv`（用 A 对称），所以 `∂Ê/∂u` 的胞分量逐面分解为单值通量；
(iii) 硬约束守恒：`Au = f ⇒ ∀K, Σ_σ F̂ q K σ = f K`（机器精度恒等式）；
(iv) KKT 等价刻画：`(Wq = Bu ∧ Bᵀq = f) ↔ (q = W⁻¹Bu ∧ Au = f)`；
(v) Hessian 恒等式：`Aᵀ = A`（W 对称可逆 ⇒ W⁻¹ 对称）。

**P2（核刻画 + 条件正定）。** `uᵀAu = (Bu)ᵀW⁻¹(Bu) = qᵀWq`（Legendre 恒等式）；W SPD ⇒ W⁻¹ SPD
⇒ `uᵀAu = 0 ↔ Bu = 0`，`Au = 0 ↔ Bu = 0`。`Bu = 0` 即逐面跳量为零；网格连通（面图上
`ReflTransGen adj`）⇒ `u` = 常数。故 `ker A = 常数`（无棋盘模），条件正定
`0 < uᵀAu ↔ u 非常数`。雾区 M2（λ_min 的 h 一致界）不在本探针内，如实标注。

**P3（多项式复现）。**
(a) 精确通量落在离散空间：`u ∈ P_{r+1} ⇒ q = −Λu' ∈ P_r`（1D 影子：`natDegree_derivative_le`；
d 维 `∇P_{r+1} ⊂ RT_r` 需 RT 单元理论，Mathlib/本仓均无——D 类缺口，见 verdict）；
(b) W 对 P_r×P_r 精确 ⇒ 矩复现：1D 单项式 Gram `∫₀¹ x^i x^j dx = 1/(i+j+1)`（Hilbert），且
`W c` = 重构通量 `q_c = Σ c_j x^j` 的精确矩（有限维线性性）；
(c) 硬约束 = 散度定理：FTC `q b − q a = ∫_a^b q'` 即面 DOF 定向和 = 精确 ∫div，
于是精确通量数据（含任意多项式解）在方程层面**残差恒为零**（强于名义 O(h^{r+1})）。

**P4（无手调参数）。** 可形式化影子：守恒恒等式对任意 `q` 成立、陈述中不含任何可调常数；
P1–P3 全部断言对任意 SPD 的 `W` 一致成立（`W` 由几何 + Λ 唯一定标）。

## 失败分类备忘（规则 3）
d 维 RT 复现阶（`∇P_{r+1} ⊂ RT_r` + O(h^{r+1}) 残差界）= **D 类（缺库引理）**，见 verdict。
-/

namespace ProbeMimeticFlux

/-! ## 1. 拓扑、定向符号与单值面通量（P1 结构层） -/

/-- 网格拓扑：每个面恰有两个相邻胞且两端不同（内面）。边界面经 Dirichlet 消除并入 `f`（spec §5）。 -/
structure Topo (Cell Face : Type*) where
  /-- 面的左端胞 -/
  left : Face → Cell
  /-- 面的右端胞 -/
  right : Face → Cell
  /-- 同一面的两个相邻胞不同 -/
  hne : ∀ σ : Face, left σ ≠ right σ

namespace Topo

variable {Cell Face : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Face] [DecidableEq Face]

/-- 面 σ 相对胞 K 的定向符号：+1 左端 / −1 右端 / 0 不相邻。 -/
def sign (t : Topo Cell Face) (K : Cell) (σ : Face) : ℝ :=
  if K = t.left σ then 1 else if K = t.right σ then -1 else 0

@[simp] theorem sign_left (t : Topo Cell Face) (σ : Face) : t.sign (t.left σ) σ = 1 := by
  simp [sign]

@[simp] theorem sign_right (t : Topo Cell Face) (σ : Face) : t.sign (t.right σ) σ = -1 := by
  have h : t.right σ ≠ t.left σ := (t.hne σ).symm
  simp [sign, h]

theorem sign_left_add_right (t : Topo Cell Face) (σ : Face) :
    t.sign (t.left σ) σ + t.sign (t.right σ) σ = 0 := by
  rw [t.sign_left, t.sign_right]
  ring

/-- 单值面通量：两胞共享同一自由度，法向由定向符号处理。`F̂_{K,σ} = q_σ · (定向)`。 -/
def Fhat (t : Topo Cell Face) (q : Face → ℝ) (K : Cell) (σ : Face) : ℝ := t.sign K σ * q σ

/-- 离散散度 = 面通量的定向和（散度定理的离散版）。 -/
def divq (t : Topo Cell Face) (q : Face → ℝ) (K : Cell) : ℝ := ∑ σ : Face, t.Fhat q K σ

/-- 面跳/散度矩阵：`B σ K = sign K σ`，于是 `Bᵀ q = div q`、`B u = 跨面跳量`。 -/
def B (t : Topo Cell Face) : Matrix Face Cell ℝ := fun σ K => t.sign K σ

theorem sum_sign_mul (t : Topo Cell Face) (σ : Face) (u : Cell → ℝ) :
    ∑ K : Cell, t.sign K σ * u K = u (t.left σ) - u (t.right σ) := by
  have hkey (K : Cell) : t.sign K σ * u K
      = (if K = t.left σ then u K else 0) + (if K = t.right σ then - u K else 0) := by
    by_cases h1 : K = t.left σ
    · subst h1
      simp [sign, t.hne σ]
    · by_cases h2 : K = t.right σ
      · subst h2
        simp [sign, h1]
      · simp [sign, h1, h2]
  rw [Finset.sum_congr rfl (fun K _ => hkey K), Finset.sum_add_distrib, sub_eq_add_neg]
  simp

theorem bmulVec (t : Topo Cell Face) (u : Cell → ℝ) :
    t.B *ᵥ u = fun σ => u (t.left σ) - u (t.right σ) := by
  funext σ
  show (∑ K : Cell, t.sign K σ * u K) = _
  exact t.sum_sign_mul σ u

theorem divq_eq (t : Topo Cell Face) (q : Face → ℝ) : t.Bᵀ *ᵥ q = t.divq q := by
  funext K
  show (∑ σ : Face, t.sign K σ * q σ) = _
  rfl

/-- **P1（结构恒等式）**：两胞对面通量自动反号——守恒不需要任何推导，
单一自由度 + 定向定义直接给出 `F̂_{K,σ} + F̂_{L,σ} = 0`。 -/
theorem p1_two_cell_antisym (t : Topo Cell Face) (q : Face → ℝ) (σ : Face) :
    t.Fhat q (t.left σ) σ + t.Fhat q (t.right σ) σ = 0 := by
  simp only [Fhat, t.sign_left, t.sign_right]
  ring

/-- **P1（反号的面基形式）**：共享同一面自由度的两胞通量之和为零。 -/
theorem p1_face_balance (t : Topo Cell Face) (q : Face → ℝ) (σ : Face) (K L : Cell)
    (hK : K = t.left σ) (hL : L = t.right σ) : t.Fhat q K σ + t.Fhat q L σ = 0 := by
  subst hK hL
  exact t.p1_two_cell_antisym q σ

/-- **P4（守恒硬约束 = 无手调参数）**：`Bᵀ q = f` 就是 `∀K, Σ_σ ± q_σ = f_K`——
约束本身即守恒，陈述中无自由常数、无稳定项、无罚参数，对任意网格拓扑与任意 `q` 成立。 -/
theorem p4_parameter_free_conservation (t : Topo Cell Face) (q : Face → ℝ) (f : Cell → ℝ)
    (h : t.Bᵀ *ᵥ q = f) (K : Cell) : ∑ σ : Face, t.Fhat q K σ = f K := by
  have hK := congrFun h K
  rw [t.divq_eq] at hK
  simpa [divq] using hK

end Topo

/-! ## 2. KKT / 静态凝聚：能量梯度 = 单值面通量（P1）+ Hessian 恒等式 -/

namespace Topo

section Energy

variable {Cell Face : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Face] [DecidableEq Face]
variable (t : Topo Cell Face) (W : Matrix Face Face ℝ)

/-- 凝聚矩阵（Schur 补）`A = Bᵀ W⁻¹ B`。 -/
noncomputable def A : Matrix Cell Cell ℝ := t.Bᵀ * W⁻¹ * t.B

/-- KKT 驻点通量 `q = W⁻¹ B u`（面自由度即面通量）。 -/
noncomputable def qstar (u : Cell → ℝ) : Face → ℝ := W⁻¹ *ᵥ (t.B *ᵥ u)

/-- 原变量（凝聚）能量 `Ê(u) = ½ uᵀ A u − fᵀ u`。 -/
noncomputable def eHat (u f : Cell → ℝ) : ℝ := (2 : ℝ)⁻¹ * (u ⬝ᵥ (t.A W *ᵥ u)) - f ⬝ᵥ u

/-- W 可逆（SPD ⇒ det ≠ 0）。 -/
theorem w_isUnit (hW : W.PosDef) : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det (A := W)).mp hW.isUnit

/-- KKT 第一方程 `W q = B u` 由 `q = W⁻¹Bu` 精确满足。 -/
theorem qstar_W (hW : W.PosDef) (u : Cell → ℝ) : W *ᵥ t.qstar W u = t.B *ᵥ u := by
  have h1 : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W (w_isUnit W hW)
  calc W *ᵥ t.qstar W u = (W * W⁻¹) *ᵥ (t.B *ᵥ u) := by
        simp only [qstar, ← Matrix.mulVec_mulVec]
    _ = t.B *ᵥ u := by rw [h1, Matrix.one_mulVec]

/-- 凝聚算子作用：`A u = Bᵀ q`（`q = W⁻¹Bu`）——纯矩阵代数，无需可逆性。 -/
theorem a_mulVec (u : Cell → ℝ) : t.A W *ᵥ u = t.Bᵀ *ᵥ (t.qstar W u) := by
  simp only [A, qstar, ← Matrix.mulVec_mulVec]

/-- **P1（Hessian 恒等式）**：`A = Bᵀ W⁻¹ B` 对称——"矩阵 = Hessian" 的结构断言。 -/
theorem p1_hessian_symm (hW : W.PosDef) : (t.A W)ᵀ = t.A W := by
  have hsymm : Wᵀ = W := (Matrix.isHermitian_iff_isSymm.mp hW.1).eq
  simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hsymm, Matrix.mul_assoc]

/-- P1 支撑引理：能量双线性型与对称 Hessian 一致。 -/
theorem energy_cross (hW : W.PosDef) (u v : Cell → ℝ) :
    u ⬝ᵥ (t.A W *ᵥ v) = (t.A W *ᵥ u) ⬝ᵥ v := by
  have hsymm : (t.A W)ᵀ = t.A W := t.p1_hessian_symm W hW
  calc u ⬝ᵥ (t.A W *ᵥ v) = u ⬝ᵥ ((t.A W)ᵀ *ᵥ v) := by rw [hsymm]
    _ = v ⬝ᵥ (t.A W *ᵥ u) := Matrix.dotProduct_transpose_mulVec (t.A W) u v
    _ = (t.A W *ᵥ u) ⬝ᵥ v := dotProduct_comm _ _

/-- **P1（能量梯度 = 单值面通量）**：`A u − f` 逐胞分解为面通量的定向和——
`F = ∂Ê/∂u = A u` 的面分量就是面自由度本身 `F̂_{K,σ} = q_σ·(定向)`。 -/
theorem p1_energy_gradient_face_flux (u f : Cell → ℝ) :
    t.A W *ᵥ u - f = fun K => (∑ σ : Face, t.Fhat (t.qstar W u) K σ) - f K := by
  funext K
  have h := congrFun (t.a_mulVec W u) K
  rw [t.divq_eq (t.qstar W u)] at h
  simp only [Pi.sub_apply, h, Topo.divq]

/-- **P1（一阶变分恒等式）**：`Ê(u+v) − Ê(u) = (Au − f)ᵀ v + ½ vᵀ A v`，
故 `∂Ê/∂u = Au − f`，其面分解见 `p1_energy_gradient_face_flux`。 -/
theorem p1_first_variation (hW : W.PosDef) (u v f : Cell → ℝ) :
    t.eHat W (u + v) f - t.eHat W u f
      = (t.A W *ᵥ u - f) ⬝ᵥ v + (2 : ℝ)⁻¹ * (v ⬝ᵥ (t.A W *ᵥ v)) := by
  have hmul : t.A W *ᵥ (u + v) = t.A W *ᵥ u + t.A W *ᵥ v := Matrix.mulVec_add (t.A W) u v
  have hcross : u ⬝ᵥ (t.A W *ᵥ v) = (t.A W *ᵥ u) ⬝ᵥ v := t.energy_cross W hW u v
  have hcross' : v ⬝ᵥ (t.A W *ᵥ u) = (t.A W *ᵥ u) ⬝ᵥ v := dotProduct_comm _ _
  simp only [eHat, hmul, dotProduct_add, add_dotProduct, mul_add,
    sub_dotProduct, hcross, hcross']
  ring

/-- **P1（守恒硬约束）**：凝聚解 `A u = f` 自动满足逐胞守恒
`Σ_σ F̂ q K σ = f K`——机器精度恒等式，无需求解器外的任何推导。 -/
theorem p1_conservation (u f : Cell → ℝ) (h : t.A W *ᵥ u = f) (K : Cell) :
    ∑ σ : Face, t.Fhat (t.qstar W u) K σ = f K := by
  have hgrad := congrFun (t.p1_energy_gradient_face_flux W u f) K
  have hzero : (t.A W *ᵥ u - f) K = 0 := by simp [h]
  simp only [hzero] at hgrad
  exact sub_eq_zero.mp hgrad.symm

/-- **P1（KKT 等价刻画）**：`(Wq = Bu ∧ Bᵀq = f) ↔ (q = W⁻¹Bu ∧ Au = f)`——
守恒是约束本身、通量就是面自由度本身。 -/
theorem p1_kkt_iff (hW : W.PosDef) (q : Face → ℝ) (u f : Cell → ℝ) :
    (W *ᵥ q = t.B *ᵥ u ∧ t.Bᵀ *ᵥ q = f) ↔ (q = t.qstar W u ∧ t.A W *ᵥ u = f) := by
  constructor
  · intro ⟨h1, h2⟩
    have hinj : Function.Injective W.mulVec := hW.mulVec_injective
    have hq : q = t.qstar W u := hinj (h1.trans (t.qstar_W W hW u).symm)
    refine ⟨hq, ?_⟩
    rw [← h2, hq]
    exact t.a_mulVec W u
  · intro ⟨hq, hA⟩
    subst hq
    exact ⟨t.qstar_W W hW u, (t.a_mulVec W u).symm.trans hA⟩

end Energy

/-! ## 3. 核刻画与条件正定（P2） -/

section Kernel

variable {Cell Face : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Face] [DecidableEq Face]
variable (t : Topo Cell Face) (W : Matrix Face Face ℝ)

/-- **P2（Legendre/能量恒等式）**：`uᵀ A u = (Bu)ᵀ W⁻¹ (Bu)`。 -/
theorem p2_energy_formula (u : Cell → ℝ) :
    u ⬝ᵥ (t.A W *ᵥ u) = (t.B *ᵥ u) ⬝ᵥ (W⁻¹ *ᵥ (t.B *ᵥ u)) := by
  rw [t.a_mulVec W u, Topo.qstar, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- **P2（原始能量 = 凝聚能量）**：`uᵀ A u = qᵀ W q`（`q = W⁻¹Bu`，Legendre 变换恒等式）。 -/
theorem p2_energy_eq_primal (hW : W.PosDef) (u : Cell → ℝ) :
    u ⬝ᵥ (t.A W *ᵥ u) = t.qstar W u ⬝ᵥ (W *ᵥ t.qstar W u) := by
  rw [t.p2_energy_formula W u, t.qstar_W W hW u, Topo.qstar, dotProduct_comm]

/-- **P2（核 = 跳量核）**：`A u = 0 ↔ B u = 0`（W SPD ⇒ W⁻¹ SPD）。 -/
theorem p2_kerA_eq_kerB (hW : W.PosDef) (u : Cell → ℝ) :
    t.A W *ᵥ u = 0 ↔ t.B *ᵥ u = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < (t.B *ᵥ u) ⬝ᵥ (W⁻¹ *ᵥ (t.B *ᵥ u)) := by
      simpa using hW.inv.dotProduct_mulVec_pos hne
    have hzero : (t.B *ᵥ u) ⬝ᵥ (W⁻¹ *ᵥ (t.B *ᵥ u)) = 0 := by
      rw [← t.p2_energy_formula W u, h, dotProduct_zero]
    rw [hzero] at hpos
    exact lt_irrefl _ hpos
  · intro h
    rw [t.a_mulVec W u, qstar, h, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **P2（能量正性）**：`0 < uᵀAu ↔ Bu ≠ 0`。 -/
theorem p2_energy_pos_iff (hW : W.PosDef) (u : Cell → ℝ) :
    0 < u ⬝ᵥ (t.A W *ᵥ u) ↔ t.B *ᵥ u ≠ 0 := by
  rw [t.p2_energy_formula W u]
  constructor
  · intro h hzero
    simp [hzero] at h
  · intro h
    simpa using hW.inv.dotProduct_mulVec_pos h

/-- 面图上的相邻关系（两胞共享一面）。 -/
def adj (t : Topo Cell Face) (a b : Cell) : Prop :=
  ∃ σ : Face, (t.left σ = a ∧ t.right σ = b) ∨ (t.left σ = b ∧ t.right σ = a)

/-- 网格连通：面图上任意两胞可达。 -/
def Connected (t : Topo Cell Face) : Prop := ∀ a b : Cell, Relation.ReflTransGen t.adj a b

/-- 跳量逐面为零 + 连通 ⇒ 压力为常数（无棋盘模）。 -/
theorem const_of_adj (t : Topo Cell Face) {u : Cell → ℝ}
    (hadj : ∀ a b : Cell, t.adj a b → u a = u b) {a b : Cell} :
    Relation.ReflTransGen t.adj a b → u a = u b := by
  intro h
  induction h with
  | refl => rfl
  | tail hab hbc ih => rw [ih, hadj _ _ hbc]

/-- **P2（核刻画）**：`Bu = 0 ↔ u = 常数`——连通网格上跳量为零的压力场恰为常数，
故 `ker A = 常数`，棋盘核模不存在（硬约束的红利）。 -/
theorem p2_kerB_eq_constants [Inhabited Cell] (hconn : t.Connected) (u : Cell → ℝ) :
    t.B *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · intro h
    have hjump : ∀ σ : Face, u (t.left σ) = u (t.right σ) := by
      intro σ
      have hσ : u (t.left σ) - u (t.right σ) = 0 := by
        simpa [t.bmulVec] using congrFun h σ
      exact sub_eq_zero.mp hσ
    have hadj : ∀ a b : Cell, t.adj a b → u a = u b := by
      intro a b ⟨σ, hσ⟩
      rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hjump σ
      · exact (hjump σ).symm
    refine ⟨u default, ?_⟩
    funext x
    exact (t.const_of_adj hadj (hconn default x)).symm
  · intro ⟨c, hc⟩
    subst hc
    funext σ
    simp [t.bmulVec]

/-- **P2（条件正定）**：`0 < uᵀAu ↔ u 非常数`——核恰为常数、常数模之外一致正定；
无稳定项、无罚参数。（λ_min 的 h 一致界见雾区 M2，未证。） -/
theorem p2_conditional_posdef (hW : W.PosDef) [Inhabited Cell]
    (hconn : t.Connected) (u : Cell → ℝ) :
    0 < u ⬝ᵥ (t.A W *ᵥ u) ↔ ¬ ∃ c : ℝ, u = fun _ => c := by
  rw [t.p2_energy_pos_iff W hW]
  constructor
  · intro h hexact
    exact h ((t.p2_kerB_eq_constants hconn u).2 hexact)
  · intro h hzero
    exact h ((t.p2_kerB_eq_constants hconn u).1 hzero)

end Kernel

end Topo

/-! ## 4. 多项式复现（P3） -/

section P3

/-- mimetic 质量矩阵的 1D 单项式实例：`W_ij = ∫₀¹ x^i x^j dx = 1/(i+j+1)`（Hilbert 矩阵）。 -/
noncomputable def W1 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℝ)⁻¹

/-- 单项式矩：`∫₀¹ x^m dx = 1/(m+1)`。 -/
theorem p3_pow_moment (m : ℕ) : ∫ x in (0:ℝ)..1, x ^ m = (((m + 1 : ℕ) : ℝ)⁻¹) := by
  rw [integral_pow]
  have hz : (0:ℝ) ^ (m + 1) = 0 := zero_pow (by positivity)
  rw [one_pow, hz, sub_zero, one_div, Nat.cast_succ]

/-- **P3（W 对 P_r×P_r 精确的 1D 实例）**：`∫₀¹ x^i x^j dx = 1/(i+j+1)`——
mimetic 构造的"矩残差为零"判据（spec §8.4）。 -/
theorem p3_gram_exact (i j : ℕ) :
    ∫ x in (0:ℝ)..1, x ^ i * x ^ j = (((i + j + 1 : ℕ) : ℝ)⁻¹) := by
  have h : (fun x : ℝ => x ^ i * x ^ j) = fun x => x ^ (i + j) := by
    funext x
    rw [pow_add]
  rw [h]
  exact p3_pow_moment (i + j)

/-- **P3（矩复现）**：`W c` 恰是重构通量 `q_c = Σ c_j x^j` 的精确矩——
W 的 P_r×P_r 精确性 ⇒ 离散通量的矩被精确复现（复现链的线性代数层）。 -/
theorem p3_moment_reproduction (n : ℕ) (c : Fin n → ℝ) (i : Fin n) :
    (W1 n *ᵥ c) i = ∫ x in (0:ℝ)..1, x ^ (i:ℕ) * (∑ j : Fin n, c j * x ^ (j:ℕ)) := by
  have hpoint : ∀ x : ℝ,
      x ^ (i:ℕ) * (∑ j : Fin n, c j * x ^ (j:ℕ)) = ∑ j : Fin n, c j * x ^ ((i:ℕ) + (j:ℕ)) := by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [← mul_assoc, mul_comm (x ^ (i:ℕ)) (c j), mul_assoc, ← pow_add])
  calc (W1 n *ᵥ c) i = ∑ j : Fin n, W1 n i j * c j := by
        simp [W1, Matrix.mulVec, dotProduct]
    _ = ∑ j : Fin n, c j * (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℝ)⁻¹ := by
        simp only [W1]
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    _ = ∑ j : Fin n, c j * ∫ x in (0:ℝ)..1, x ^ ((i:ℕ) + (j:ℕ)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        show c j * (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℝ)⁻¹ = c j * ∫ x in (0:ℝ)..1, x ^ ((i:ℕ) + (j:ℕ))
        rw [← p3_pow_moment]
    _ = ∑ j : Fin n, ∫ x in (0:ℝ)..1, c j * x ^ ((i:ℕ) + (j:ℕ)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [intervalIntegral.integral_const_mul]
    _ = ∫ x in (0:ℝ)..1, ∑ j : Fin n, c j * x ^ ((i:ℕ) + (j:ℕ)) := by
        exact (intervalIntegral.integral_finsetSum
          (s := Finset.univ) (f := fun (j : Fin n) (x : ℝ) => c j * x ^ ((i:ℕ) + (j:ℕ)))
          (fun j _ => (continuous_const.mul (continuous_pow ((i:ℕ) + (j:ℕ)))).intervalIntegrable
            _ _)).symm
    _ = ∫ x in (0:ℝ)..1, x ^ (i:ℕ) * (∑ j : Fin n, c j * x ^ (j:ℕ)) := by
        simp only [hpoint]

/-- **P3（硬约束 = 散度定理）**：面自由度取精确通量 `q` 时，逐胞的面 DOF 定向和
`q b − q a` 恰等于精确散度积分 `∫ q'`——离散方程对精确通量数据残差恒为零，
多项式解（乃至任意 C¹ 通量）在方程层面精确复现。 -/
theorem p3_div_reproduction (q q' : ℝ → ℝ) (a b : ℝ)
    (hd : ∀ x ∈ Set.uIcc a b, HasDerivAt q (q' x) x) (hint : IntervalIntegrable q' MeasureTheory.volume a b) :
    q b - q a = ∫ x in a..b, q' x :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm

/-- P3 支撑：面通量定向和沿胞链望远镜相消。 -/
theorem p3_telescope (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (g (k + 1) - g k) = g m - g 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- **P3（精确通量落在离散空间，1D 影子）**：`u ∈ P_{r+1} ⇒ q = u' ∈ P_r`——
`∇P_{r+1} ⊂ RT_r` 的一维版本（d 维 RT 版为 D 类缺口，见 verdict）。 -/
theorem p3_flux_degree (r : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ r + 1) :
    p.derivative.natDegree ≤ r := by
  have h := p.natDegree_derivative_le
  omega

end P3

/-! ## 5. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeMimeticFlux.Topo.p1_two_cell_antisym
#print axioms ProbeMimeticFlux.Topo.p4_parameter_free_conservation
#print axioms ProbeMimeticFlux.Topo.p1_hessian_symm
#print axioms ProbeMimeticFlux.Topo.p1_energy_gradient_face_flux
#print axioms ProbeMimeticFlux.Topo.p1_first_variation
#print axioms ProbeMimeticFlux.Topo.p1_conservation
#print axioms ProbeMimeticFlux.Topo.p1_kkt_iff
#print axioms ProbeMimeticFlux.Topo.p2_energy_formula
#print axioms ProbeMimeticFlux.Topo.p2_kerA_eq_kerB
#print axioms ProbeMimeticFlux.Topo.p2_kerB_eq_constants
#print axioms ProbeMimeticFlux.Topo.p2_conditional_posdef
#print axioms ProbeMimeticFlux.p3_gram_exact
#print axioms ProbeMimeticFlux.p3_moment_reproduction
#print axioms ProbeMimeticFlux.p3_div_reproduction
#print axioms ProbeMimeticFlux.p3_flux_degree

end ProbeMimeticFlux

/-!
## 6. 变异测试记录（规则 8：断言必须能变红，且指对位置）

| 变异 | 结果 | 变红位置 |
|---|---|---|
| `Topo.sign` 常数 `−1 → −2`（破坏两胞反号） | KILLED | `sign_right`（常数消费点）与 `sum_sign_mul`；`p1_two_cell_antisym` 公理审计出现 sorryAx |
| `p3_gram_exact` 陈述常数 `i+j+1 → i+j+2` | KILLED | `p3_gram_exact` 精确报 `1/(i+j+1) ≠ 1/(i+j+2)` |

两次变异均已改回；改回后 `lake env lean probe/energy/mimetic-flux/probe.lean` exit 0、零 sorry、
15 条 `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。
-/
