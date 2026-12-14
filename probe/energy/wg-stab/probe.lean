import Mathlib

/-!
# probe/energy/wg-stab/probe.lean —— 弱 Galerkin 弱梯度能量 + 几何定标凸稳定项（核被稳定项填掉）

候选规格 `probe/energy/wg-stab/spec.md`（含 mathSketch 补全）。能量
`E(v)=∑_K ½∫_K Λ∇_w v·∇_w v + ∑_{K,σ} ½ρ_σ∫_σ(v_K|_σ−v_{b,σ})²`，`ρ_σ=(n̂·Λn̂)/|σ|`；
逐胞精确最小静态凝聚（同 hdg-schur 纪律），全局未知 = 面单值矩 `v_b`。

## 数学论证（规则 1：已在 spec mathSketch 补全定稿，此处为形式化口径）

**抽象层（诚实标注）**：胞 DOF `w_K : Fin m`、面 DOF `u_σ : ℝ`、弱梯度矩 `g_K : Fin p`
为线性映射数据 `A_K, b_{K,σ}, c_{K,σ}` 的实例（`m=p=1` 只是影子，代数与多矩一致）；
全量 `P_k`/单纯形几何不在探针内（M5）。P3 走 1D 分部积分影子。

1. **双线性骨架**：`g_K = A_K w_K + Σ u_σ b_{K,σ}`（= −(v_K,div φ)+⟨v_b,φ·n⟩ 的矩形式）、
   `j_{K,σ} = c_{K,σ}·w_K − u_σ`（jump）。`E = Σ_K [½‖g_K‖² + Σ ½ρ j²] = ½B(x,x)` 对称双线性
   ⇒ `E(x+y) = E(x) + B(x,y) + E(y)`（`eK_add`，P1 唯一引擎）。
2. **凝聚 = 精确最小**：`H^K_ww = AᵀA + Σρ cᵀc`（binder `hPD`：PosDef=凝聚良定）；
   FOC `H w* = rhs`，`w*` 对 `u` 线性；展开 `eK(u,w) = eK(u,w*) + ½(w−w*)ᵀH(w−w*)`
   ⇒ 精确变分最小（等号仅当 `w=w*`）——aug-cond「投影死因」结构性排除。
3. **P1**：`F̂_{K,σ} = b_{K,σ}·g*_K + ρ_σ(u_σ − c_{K,σ}·w*_K)`（spec fluxRule 矩形式）。
   `B((u,w*_u),(v,w*_v)) = Σ_σ v_σ F̂_{K,σ}(u) + w*_v·[∂_w E_K(u,w*_u)]`，末项由 FOC 恰为 0
   ⇒ `Ê(u+v) = Ê(u) + Σ_σ(Σ_{K∋σ}F̂_{K,σ}) v_σ + Ê(v)`：梯度**逐面分解、无非面局部项**。
   两胞面恒等式 `F̂_K + F̂_L = (∇Ê)_σ` ⇒ 解上（面方程）反号；**恒等层面弱于 SM-VFVM 的
   δ 链式法则（第一死穴 M1），如实降级标注，不狡辩**。
4. **P2 两步填核**：`E=0 ↔ ∀K g_K=0 ∧ ∀(K,σ) ρ j²=0`（平方和）；ρ=0 变异 ⇒ 核膨胀
   （`zeroRho` 族 + 2 胞 3 面实例：ρ>0 核=常数（维 1），ρ=0 核=全空间（维 3>1）+显式隐藏模）。
   核=常数一般形态：⇒ binder `hrigid`（算子刚性），⇐ binder `hconst`（常数复现）；
   两者是 ρ 无关的算子性质，单条严格弱于结论（规则 5 核查）。
5. **P3（1D 影子）**：分部积分 `∫v'φ = −∫vφ' + v_b φ|_∂` ⇒ conforming 多项式场的弱梯度
   **精确等于**经典导数（系统残差 0）；jump=0 ⇒ 稳定项恰 0；次数闭包 `P_k' ⊂ P_{k-1} ⊂ P_k`。
6. **P4**：`ρ_σ|σ| = n̂·Λn̂` 几何定标恒等式；全部结构定理对任意 ρ>0 一致（无罚窗）；无自由倍数。

## binder 账本（规则 5）
`hPD`（胞块 PosDef）· `hrigid`（算子刚性：g=0 ∧ j=0 ⇒ 常数）· `hconst`（常数复现：常数面场
有零能量胞扩张）。均为离散化算子性质；`hrigid ∧ hconst` 合成 ⇒ "E 核=常数"。
λ₂ 的 h 一致界（M2）不证；求积（M3）、边界（M4）不进本探针。
-/

namespace ProbeWgStab

/-! ## 0. WG 系统数据与能量（双线性骨架） -/

/-- WG 系统数据：弱梯度矩映射 `A_K, b_{K,σ}`、迹矩映射 `c_{K,σ}`、稳定权重 `ρ_σ`。
`m` = 胞 DOF 数（dim P_k(K) 影子），`p` = 弱梯度矩数（dim (P_k)^d 影子）。 -/
structure WGSys (Cell : Type*) (Face : Type*) (m p : ℕ) where
  /-- 胞 K 的面集合 -/
  facesOf : Cell → Finset Face
  /-- 弱梯度矩中来自胞 DOF 的线性映射（−(v_K,div φ) 影子） -/
  A : Cell → Matrix (Fin p) (Fin m) ℝ
  /-- 弱梯度矩中来自面 DOF 的线性映射（⟨v_b,φ·n⟩ 影子） -/
  b : Cell → Face → Fin p → ℝ
  /-- 迹矩映射（v_K|_σ 的矩） -/
  c : Cell → Face → Fin m → ℝ
  /-- 凸稳定项权重 ρ_σ = (n̂·Λn̂)/|σ| -/
  rho : Face → ℝ

namespace WGSys

variable {Cell : Type*} {Face : Type*} [Fintype Cell] [DecidableEq Cell] [DecidableEq Face]
  {m p : ℕ}

/-- 面基对弱梯度的贡献和 `B_K u = Σ_{σ∈facesOf K} u_σ • b_{K,σ}`。 -/
def bsum (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ) : Fin p → ℝ :=
  ∑ σ ∈ S.facesOf K, u σ • S.b K σ

/-- 弱梯度矩 `g_K = A_K w + B_K u`。 -/
def gK (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ) (w : Fin m → ℝ) : Fin p → ℝ :=
  S.A K *ᵥ w + S.bsum K u

/-- 跳 `j_{K,σ} = c_{K,σ}·w − u_σ`（= v_K|_σ − v_b,σ 的矩）。 -/
def jump (S : WGSys Cell Face m p) (K : Cell) (σ : Face) (w : Fin m → ℝ) (u : Face → ℝ) : ℝ :=
  S.c K σ ⬝ᵥ w - u σ

/-- 逐胞能量 `eK = ½‖g_K‖² + Σ_{σ∈facesOf K} ½ ρ_σ j_{K,σ}²`。 -/
def eK (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ) (w : Fin m → ℝ) : ℝ :=
  (2:ℝ)⁻¹ * (S.gK K u w ⬝ᵥ S.gK K u w)
    + ∑ σ ∈ S.facesOf K, (2:ℝ)⁻¹ * S.rho σ * (S.jump K σ w u)^2

/-- 总能量 `E(u,w) = Σ_K eK`（凸平方和）。 -/
def E (S : WGSys Cell Face m p) (u : Face → ℝ) (w : Cell → Fin m → ℝ) : ℝ :=
  ∑ K : Cell, S.eK K u (w K)

/-- 对称双线性型的交叉项 `B(x,y)`（`eK_add` 用）。 -/
def bform (S : WGSys Cell Face m p) (K : Cell) (u w v z) : ℝ :=
  S.gK K u w ⬝ᵥ S.gK K v z + ∑ σ ∈ S.facesOf K, S.rho σ * S.jump K σ w u * S.jump K σ z v

theorem bsum_add (S : WGSys Cell Face m p) (K : Cell) (u v : Face → ℝ) :
    S.bsum K (u + v) = S.bsum K u + S.bsum K v := by
  simp only [bsum, Pi.add_apply, add_smul]
  exact Finset.sum_add_distrib

theorem bsum_zero (S : WGSys Cell Face m p) (K : Cell) : S.bsum K 0 = 0 := by
  simp [bsum]

theorem gK_add (S : WGSys Cell Face m p) (K : Cell) (u v : Face → ℝ) (w z : Fin m → ℝ) :
    S.gK K (u + v) (w + z) = S.gK K u w + S.gK K v z := by
  simp only [gK, bsum_add, Matrix.mulVec_add]
  abel

theorem jump_add (S : WGSys Cell Face m p) (K : Cell) (σ : Face) (w z : Fin m → ℝ)
    (u v : Face → ℝ) :
    S.jump K σ (w + z) (u + v) = S.jump K σ w u + S.jump K σ z v := by
  simp only [jump, dotProduct_add, Pi.add_apply]
  ring

/-- **双线性骨架**：`eK(u+v, w+z) = eK(u,w) + B((u,w),(v,z)) + eK(v,z)`——
E 是对称双线性型的二次型，P1 一阶变分的唯一引擎。 -/
theorem eK_add (S : WGSys Cell Face m p) (K : Cell) (u v : Face → ℝ) (w z : Fin m → ℝ) :
    S.eK K (u + v) (w + z) = S.eK K u w + S.bform K u w v z + S.eK K v z := by
  have hg := S.gK_add K u v w z
  have hj : ∀ σ : Face, S.jump K σ (w + z) (u + v) = S.jump K σ w u + S.jump K σ z v :=
    fun σ => S.jump_add K σ w z u v
  have hdot : (S.gK K u w + S.gK K v z) ⬝ᵥ (S.gK K u w + S.gK K v z)
      = S.gK K u w ⬝ᵥ S.gK K u w + 2 * (S.gK K u w ⬝ᵥ S.gK K v z)
        + S.gK K v z ⬝ᵥ S.gK K v z := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_comm (S.gK K v z) (S.gK K u w)]
    ring
  have hpt : ∀ σ ∈ S.facesOf K,
      (2:ℝ)⁻¹ * S.rho σ * (S.jump K σ w u + S.jump K σ z v)^2
        = (2:ℝ)⁻¹ * S.rho σ * S.jump K σ w u^2
          + S.rho σ * S.jump K σ w u * S.jump K σ z v
          + (2:ℝ)⁻¹ * S.rho σ * S.jump K σ z v^2 := fun σ _ => by ring
  simp only [eK, hg, hj, hdot]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

end WGSys

/-! ## 支撑引理（点积/和式） -/

theorem dot_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem sum_dotProduct {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) (d : Fin n → ℝ) :
    (∑ i ∈ s, f i) ⬝ᵥ d = ∑ i ∈ s, f i ⬝ᵥ d := by
  simp only [dotProduct, Finset.sum_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem sum_dotProduct_right {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ)
    (d : Fin n → ℝ) : d ⬝ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, d ⬝ᵥ f i := by
  rw [dotProduct_comm, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => dotProduct_comm _ _

theorem smul_dotProduct_left {n : ℕ} (r : ℝ) (v w : Fin n → ℝ) :
    (r • v) ⬝ᵥ w = r * (v ⬝ᵥ w) := by
  rw [smul_dotProduct, smul_eq_mul]

theorem vecMulVec_self_mulVec {n : ℕ} (c w : Fin n → ℝ) :
    Matrix.vecMulVec c c *ᵥ w = (c ⬝ᵥ w) • c := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem sum_one_fin {α : Type*} [AddCommMonoid α] (f : Fin 1 → α) (d : α) (h : ∀ i, f i = d) :
    (∑ i : Fin 1, f i) = d := by
  rw [show f = fun _ => d from funext h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    one_smul]

/-! ## 1. 静态凝聚：逐胞精确变分最小（同 hdg-schur 纪律） -/

namespace WGSys

variable {Cell : Type*} {Face : Type*} [Fintype Cell] [DecidableEq Cell] [DecidableEq Face]
  {m p : ℕ}

/-- 胞块 Hessian `H^K_ww = AᵀA + Σ_σ ρ_σ cᵀc`。 -/
def hww (S : WGSys Cell Face m p) (K : Cell) : Matrix (Fin m) (Fin m) ℝ :=
  (S.A K)ᵀ * S.A K
    + ∑ σ ∈ S.facesOf K, S.rho σ • (Matrix.vecMulVec (S.c K σ) (S.c K σ))

/-- FOC 右端 `rhs_K(u) = Σ_σ ρ_σ u_σ c_{K,σ} − Aᵀ B_K u`。 -/
def rhs (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ) : Fin m → ℝ :=
  (∑ σ ∈ S.facesOf K, (S.rho σ * u σ) • S.c K σ) - (S.A K)ᵀ *ᵥ S.bsum K u

/-- 逐胞精确最小（凝聚）`w*_K(u) = (H^K_ww)⁻¹ rhs_K(u)`——**精确变分最小，不是投影**。 -/
noncomputable def wstar (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ) : Fin m → ℝ :=
  (S.hww K)⁻¹ *ᵥ S.rhs K u

theorem hww_mulVec (S : WGSys Cell Face m p) (K : Cell) (w : Fin m → ℝ) :
    S.hww K *ᵥ w = (S.A K)ᵀ *ᵥ (S.A K *ᵥ w)
      + ∑ σ ∈ S.facesOf K, (S.rho σ * (S.c K σ ⬝ᵥ w)) • S.c K σ := by
  have hterm (σ : Face) :
      (S.rho σ • (Matrix.vecMulVec (S.c K σ) (S.c K σ))) *ᵥ w
        = (S.rho σ * (S.c K σ ⬝ᵥ w)) • S.c K σ := by
    rw [Matrix.smul_mulVec, vecMulVec_self_mulVec, ← smul_smul]
  simp only [hww, Matrix.add_mulVec, Matrix.sum_mulVec, hterm, Matrix.mulVec_mulVec]

/-- ∂eK/∂w 的显式形状：`Aᵀ g + Σ ρ j c = H_ww w − rhs`。 -/
theorem wderiv (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ) (w : Fin m → ℝ) :
    (S.A K)ᵀ *ᵥ S.gK K u w + ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ w u) • S.c K σ
      = S.hww K *ᵥ w - S.rhs K u := by
  have hsplit : ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ w u) • S.c K σ
      = ∑ σ ∈ S.facesOf K, (S.rho σ * (S.c K σ ⬝ᵥ w)) • S.c K σ
        - ∑ σ ∈ S.facesOf K, (S.rho σ * u σ) • S.c K σ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [jump]
    rw [mul_sub, sub_smul]
  rw [hsplit, S.hww_mulVec K w]
  simp only [rhs, gK, Matrix.mulVec_add]
  abel

/-- 支撑：`∂eK/∂w · d = (H_ww w − rhs)·d`（点积形式）。 -/
theorem wderiv_dot (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ) (w d : Fin m → ℝ) :
    ((S.A K)ᵀ *ᵥ S.gK K u w) ⬝ᵥ d
      + ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ w u) * (S.c K σ ⬝ᵥ d)
      = (S.hww K *ᵥ w - S.rhs K u) ⬝ᵥ d := by
  have h := congrArg (fun x : Fin m → ℝ => x ⬝ᵥ d) (S.wderiv K u w)
  rw [add_dotProduct] at h
  simp only [sum_dotProduct, smul_dotProduct_left] at h
  exact h

theorem bform_zero_left (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ) (w d : Fin m → ℝ) :
    S.bform K u w 0 d = (S.hww K *ᵥ w - S.rhs K u) ⬝ᵥ d := by
  have hg : S.gK K 0 d = S.A K *ᵥ d := by simp [gK, bsum_zero]
  have hj : ∀ σ : Face, S.jump K σ d 0 = S.c K σ ⬝ᵥ d := fun σ => by simp [jump]
  have hd : S.gK K u w ⬝ᵥ (S.A K *ᵥ d) = ((S.A K)ᵀ *ᵥ S.gK K u w) ⬝ᵥ d := by
    calc S.gK K u w ⬝ᵥ (S.A K *ᵥ d)
        = d ⬝ᵥ ((S.A K)ᵀ *ᵥ S.gK K u w) :=
          (Matrix.dotProduct_transpose_mulVec (S.A K) d (S.gK K u w)).symm
      _ = ((S.A K)ᵀ *ᵥ S.gK K u w) ⬝ᵥ d := dotProduct_comm _ _
  simp only [bform, hg, hj, hd]
  exact S.wderiv_dot K u w d

theorem dot_hww (S : WGSys Cell Face m p) (K : Cell) (d : Fin m → ℝ) :
    d ⬝ᵥ (S.hww K *ᵥ d)
      = (S.A K *ᵥ d) ⬝ᵥ (S.A K *ᵥ d)
        + ∑ σ ∈ S.facesOf K, S.rho σ * (S.c K σ ⬝ᵥ d) * (S.c K σ ⬝ᵥ d) := by
  rw [S.hww_mulVec K d, dotProduct_add, sum_dotProduct_right]
  have hd : d ⬝ᵥ ((S.A K)ᵀ *ᵥ (S.A K *ᵥ d)) = (S.A K *ᵥ d) ⬝ᵥ (S.A K *ᵥ d) :=
    Matrix.dotProduct_transpose_mulVec (S.A K) d (S.A K *ᵥ d)
  rw [hd]
  have hterm : ∀ σ ∈ S.facesOf K,
      d ⬝ᵥ ((S.rho σ * (S.c K σ ⬝ᵥ d)) • S.c K σ)
        = S.rho σ * (S.c K σ ⬝ᵥ d) * (S.c K σ ⬝ᵥ d) := by
    intro σ _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm d (S.c K σ)]
  rw [Finset.sum_congr rfl hterm]

theorem eK_zero_left (S : WGSys Cell Face m p) (K : Cell) (d : Fin m → ℝ) :
    S.eK K 0 d = (2:ℝ)⁻¹ * (d ⬝ᵥ (S.hww K *ᵥ d)) := by
  have hg : S.gK K 0 d = S.A K *ᵥ d := by simp [gK, bsum_zero]
  have hj : ∀ σ : Face, S.jump K σ d 0 = S.c K σ ⬝ᵥ d := fun σ => by simp [jump]
  have hpt : ∀ σ ∈ S.facesOf K,
      (2:ℝ)⁻¹ * S.rho σ * (S.c K σ ⬝ᵥ d) ^ 2
        = (2:ℝ)⁻¹ * (S.rho σ * (S.c K σ ⬝ᵥ d) * (S.c K σ ⬝ᵥ d)) := fun σ _ => by ring
  simp only [eK, hg, hj, S.dot_hww K d, mul_add, Finset.mul_sum]
  rw [Finset.sum_congr rfl hpt]

theorem rhs_add (S : WGSys Cell Face m p) (K : Cell) (u v : Face → ℝ) :
    S.rhs K (u + v) = S.rhs K u + S.rhs K v := by
  have hsum : ∑ σ ∈ S.facesOf K, (S.rho σ * (u σ + v σ)) • S.c K σ
      = ∑ σ ∈ S.facesOf K, (S.rho σ * u σ) • S.c K σ
        + ∑ σ ∈ S.facesOf K, (S.rho σ * v σ) • S.c K σ := by
    rw [Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_add, add_smul]
  simp only [rhs, bsum_add, Matrix.mulVec_add, hsum]
  abel

theorem wstar_add (S : WGSys Cell Face m p) (K : Cell) (u v : Face → ℝ) :
    S.wstar K (u + v) = S.wstar K u + S.wstar K v := by
  simp only [wstar, rhs_add, Matrix.mulVec_add]

/-- **凝聚 = 精确变分最小（F.O.C.）**：`H_ww w* = rhs`。 -/
theorem wstar_foc (S : WGSys Cell Face m p) (hPD : ∀ K : Cell, (S.hww K).PosDef)
    (K : Cell) (u : Face → ℝ) : S.hww K *ᵥ S.wstar K u = S.rhs K u := by
  have hunit : IsUnit (S.hww K) := (hPD K).isUnit
  have hdet : IsUnit (S.hww K).det := (Matrix.isUnit_iff_isUnit_det (A := S.hww K)).mp hunit
  calc S.hww K *ᵥ S.wstar K u
      = (S.hww K * (S.hww K)⁻¹) *ᵥ S.rhs K u := by
        simp only [wstar, Matrix.mulVec_mulVec]
    _ = S.rhs K u := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **精确最小恒等式（不是投影）**：`eK(u,w) = eK(u,w*) + ½(w−w*)ᵀH(w−w*)`。 -/
theorem eK_eq_min_add (S : WGSys Cell Face m p) (hPD : ∀ K : Cell, (S.hww K).PosDef)
    (K : Cell) (u : Face → ℝ) (w : Fin m → ℝ) :
    S.eK K u w = S.eK K u (S.wstar K u)
      + (2:ℝ)⁻¹ * ((w - S.wstar K u) ⬝ᵥ (S.hww K *ᵥ (w - S.wstar K u))) := by
  set d := w - S.wstar K u with hd
  have hshift : w = S.wstar K u + d := by rw [hd]; abel
  rw [hshift]
  have hEK := S.eK_add K u 0 (S.wstar K u) d
  rw [add_zero] at hEK
  rw [← hEK]
  have hb : S.bform K u (S.wstar K u) 0 d = 0 := by
    rw [S.bform_zero_left K u (S.wstar K u) d, S.wstar_foc hPD K u, sub_self,
      zero_dotProduct]
  rw [hb, add_zero, S.eK_zero_left K d]

end WGSys

/-! ## 2. P1：能量梯度 = 单值面通量 + 两胞反对称（解上；恒等层如实降级） -/

namespace WGSys

variable {Cell : Type*} {Face : Type*} [Fintype Cell] [DecidableEq Cell] [DecidableEq Face]
  {m p : ℕ}

/-- 逐胞逐面通量 `F̂_{K,σ}(u) = b_{K,σ}·g*_K + ρ_σ(u_σ − c_{K,σ}·w*_K)`（spec fluxRule 矩形式；
`g*_K = Λ∇_w v_K` 矩、`u_σ − c·w* = v_b − v_K|_σ`）。非邻面自动为 0。 -/
noncomputable def fhat (S : WGSys Cell Face m p) (K : Cell) (σ : Face) (u : Face → ℝ) : ℝ :=
  if σ ∈ S.facesOf K then
    (S.b K σ) ⬝ᵥ S.gK K u (S.wstar K u) + S.rho σ * (u σ - S.c K σ ⬝ᵥ S.wstar K u)
  else 0

/-- 面单值通量和 `Σ_{K∋σ} F̂_{K,σ}`（= 能量梯度面分量）。 -/
noncomputable def fluxSum (S : WGSys Cell Face m p) (σ : Face) (u : Face → ℝ) : ℝ :=
  ∑ K : Cell, S.fhat K σ u

/-- 凝聚能量 `Ê(u) = Σ_K eK(u, w*_K(u)) = min_w E(u,w)`。 -/
noncomputable def eHat (S : WGSys Cell Face m p) (u : Face → ℝ) : ℝ :=
  ∑ K : Cell, S.eK K u (S.wstar K u)

/-- P1 引擎：FOC 使交叉项的胞分量消光，只剩逐面通量。 -/
theorem bform_star (S : WGSys Cell Face m p) (hPD : ∀ K : Cell, (S.hww K).PosDef)
    (K : Cell) (u v : Face → ℝ) :
    S.bform K u (S.wstar K u) v (S.wstar K v) = ∑ σ ∈ S.facesOf K, S.fhat K σ u * v σ := by
  set gu := S.gK K u (S.wstar K u) with hgu
  set wv := S.wstar K v with hwv
  have hg : S.gK K v wv = S.A K *ᵥ wv + S.bsum K v := rfl
  have hsum : ∑ σ ∈ S.facesOf K,
        S.rho σ * S.jump K σ (S.wstar K u) u * S.jump K σ wv v
      = ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ (S.wstar K u) u) * (S.c K σ ⬝ᵥ wv)
        - ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ (S.wstar K u) u) * v σ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [jump]
    rw [mul_sub]
  have hcell : gu ⬝ᵥ (S.A K *ᵥ wv)
      + ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ (S.wstar K u) u) * (S.c K σ ⬝ᵥ wv) = 0 := by
    have hd : gu ⬝ᵥ (S.A K *ᵥ wv) = ((S.A K)ᵀ *ᵥ gu) ⬝ᵥ wv := by
      calc gu ⬝ᵥ (S.A K *ᵥ wv)
          = wv ⬝ᵥ ((S.A K)ᵀ *ᵥ gu) :=
            (Matrix.dotProduct_transpose_mulVec (S.A K) wv gu).symm
        _ = ((S.A K)ᵀ *ᵥ gu) ⬝ᵥ wv := dotProduct_comm _ _
    rw [hd]
    have hderiv := S.wderiv_dot K u (S.wstar K u) wv
    rw [← hgu] at hderiv
    rw [← hderiv, S.wstar_foc hPD K u, sub_self, zero_dotProduct]
  have hbsum : gu ⬝ᵥ S.bsum K v = ∑ σ ∈ S.facesOf K, v σ * (S.b K σ ⬝ᵥ gu) := by
    rw [bsum, sum_dotProduct_right]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm gu (S.b K σ)]
  have hfinal : ∑ σ ∈ S.facesOf K, v σ * (S.b K σ ⬝ᵥ gu)
      - ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ (S.wstar K u) u) * v σ
      = ∑ σ ∈ S.facesOf K, S.fhat K σ u * v σ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hσ' : S.fhat K σ u
        = (S.b K σ) ⬝ᵥ gu + S.rho σ * (u σ - S.c K σ ⬝ᵥ S.wstar K u) := by
      simp only [fhat, if_pos hσ, hgu]
    rw [hσ', jump]
    ring
  have hkey : (gu ⬝ᵥ (S.A K *ᵥ wv) + ∑ σ ∈ S.facesOf K, v σ * (S.b K σ ⬝ᵥ gu))
        + (∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ (S.wstar K u) u) * (S.c K σ ⬝ᵥ wv)
          - ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ (S.wstar K u) u) * v σ)
      = ∑ σ ∈ S.facesOf K, S.fhat K σ u * v σ := by
    have h1 : (gu ⬝ᵥ (S.A K *ᵥ wv) + ∑ σ ∈ S.facesOf K, v σ * (S.b K σ ⬝ᵥ gu))
        + (∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ (S.wstar K u) u) * (S.c K σ ⬝ᵥ wv)
          - ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ (S.wstar K u) u) * v σ)
        = (gu ⬝ᵥ (S.A K *ᵥ wv)
            + ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ (S.wstar K u) u) * (S.c K σ ⬝ᵥ wv))
          + (∑ σ ∈ S.facesOf K, v σ * (S.b K σ ⬝ᵥ gu)
            - ∑ σ ∈ S.facesOf K, (S.rho σ * S.jump K σ (S.wstar K u) u) * v σ) := by abel
    rw [h1, hcell, zero_add, hfinal]
  simp only [bform, hg, dotProduct_add, sum_dotProduct, ← hgu]
  rw [hbsum]
  exact hkey

/-- **P1（能量梯度 = 单值面通量，一阶变分恒等式）**：
`Ê(u+v) = Ê(u) + Σ_σ (Σ_{K∋σ} F̂_{K,σ}) v_σ + Ê(v)`——凝聚后 ∂Ê/∂u 逐面分解、
无非面局部项；胞项不漏进梯度正是 FOC 的内容。 -/
theorem p1_first_variation_face_flux
    (S : WGSys Cell Face m p) (hPD : ∀ K : Cell, (S.hww K).PosDef)
    (u v : Face → ℝ) :
    S.eHat (u + v) = S.eHat u + ∑ σ : Face, S.fluxSum σ u * v σ + S.eHat v := by
  have hinner (K : Cell) :
      ∑ σ ∈ S.facesOf K, S.fhat K σ u * v σ = ∑ σ : Face, S.fhat K σ u * v σ := by
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_
    have hnmem : ¬ σ ∈ S.facesOf K := fun h => hσ h
    simp [fhat, hnmem]
  simp only [eHat, wstar_add]
  rw [Finset.sum_congr rfl fun K _ => S.eK_add K u v (S.wstar K u) (S.wstar K v)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap : ∑ K : Cell, ∑ σ ∈ S.facesOf K, S.fhat K σ u * v σ
      = ∑ σ : Face, S.fluxSum σ u * v σ := by
    conv_lhs => simp only [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_mul]
    rfl
  have hcross : ∑ K : Cell, S.bform K u (S.wstar K u) v (S.wstar K v)
      = ∑ K : Cell, ∑ σ ∈ S.facesOf K, S.fhat K σ u * v σ :=
    Finset.sum_congr rfl fun K _ => S.bform_star hPD K u v
  rw [hcross, hswap]

/-- **P1（两胞恒等式，诚实版）**：两胞通量和恒等于能量梯度的面分量——
**恒等式级反号 ⟺ 在解上**；弱于 SM-VFVM 的 δ 链式法则（M1 第一死穴），如实降级标注。 -/
theorem p1_two_cell_sum_eq_grad (S : WGSys Cell Face m p) (K L : Cell) (σ : Face)
    (u : Face → ℝ) (hne : K ≠ L) (hK : σ ∈ S.facesOf K) (hL : σ ∈ S.facesOf L)
    (honly : ∀ M : Cell, σ ∈ S.facesOf M → M = K ∨ M = L) :
    S.fhat K σ u + S.fhat L σ u = S.fluxSum σ u := by
  have hkey (M : Cell) (hMK : M ≠ K) (hML : M ≠ L) : S.fhat M σ u = 0 := by
    simp only [fhat]
    split_ifs with hmem
    · exact ((honly M hmem).elim hMK hML).elim
    · rfl
  have hsum : ∑ M : Cell, S.fhat M σ u = S.fhat K σ u + S.fhat L σ u := by
    rw [← Finset.add_sum_erase (s := (Finset.univ : Finset Cell)) (fun M => S.fhat M σ u)
        (Finset.mem_univ K)]
    rw [← Finset.add_sum_erase (s := (Finset.univ : Finset Cell).erase K)
        (fun M => S.fhat M σ u)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ L⟩)]
    have hzero : (∑ M ∈ ((Finset.univ : Finset Cell).erase K).erase L, S.fhat M σ u) = 0 := by
      refine Finset.sum_eq_zero fun M hM => hkey M ?_ ?_
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hM).2).1
      · exact (Finset.mem_erase.mp hM).1
    rw [hzero, add_zero]
  simp only [fluxSum]
  exact hsum.symm

/-- **P1（解上两胞反对称）**：面方程 `Σ_{K∋σ} F̂ = 0` ⇒ `F̂_K = −F̂_L`。 -/
theorem p1_two_cell_antisym (S : WGSys Cell Face m p) (K L : Cell) (σ : Face)
    (u : Face → ℝ) (hne : K ≠ L) (hK : σ ∈ S.facesOf K) (hL : σ ∈ S.facesOf L)
    (honly : ∀ M : Cell, σ ∈ S.facesOf M → M = K ∨ M = L)
    (hsol : S.fluxSum σ u = 0) :
    S.fhat K σ u + S.fhat L σ u = 0 := by
  rw [S.p1_two_cell_sum_eq_grad K L σ u hne hK hL honly]
  exact hsol

/-- **P1（反号 ⟺ 面方程）**：两胞面的反对称与能量梯度面分量为零等价——
恒等层面反号就是"在解上"，这是本候选 P1 的诚实口径（降级标注）。 -/
theorem p1_antisym_iff_face_eq (S : WGSys Cell Face m p) (K L : Cell) (σ : Face)
    (u : Face → ℝ) (hne : K ≠ L) (hK : σ ∈ S.facesOf K) (hL : σ ∈ S.facesOf L)
    (honly : ∀ M : Cell, σ ∈ S.facesOf M → M = K ∨ M = L) :
    S.fhat K σ u + S.fhat L σ u = 0 ↔ S.fluxSum σ u = 0 := by
  constructor
  · intro h
    rw [← S.p1_two_cell_sum_eq_grad K L σ u hne hK hL honly]
    exact h
  · exact S.p1_two_cell_antisym K L σ u hne hK hL honly

end WGSys

/-! ## 3. P2：核刻画（两步填核）+ ρ=0 变异（胖核/隐藏模） -/

namespace WGSys

variable {Cell : Type*} {Face : Type*} [Fintype Cell] [DecidableEq Cell] [DecidableEq Face]
  {m p : ℕ}

/-- 能量非负（凸平方和）。 -/
theorem eK_nonneg (S : WGSys Cell Face m p) (hρ : ∀ σ : Face, 0 ≤ S.rho σ)
    (K : Cell) (u : Face → ℝ) (w : Fin m → ℝ) : 0 ≤ S.eK K u w := by
  apply add_nonneg
  · exact mul_nonneg (by norm_num) (dot_self_nonneg _)
  · exact Finset.sum_nonneg fun σ _ =>
      mul_nonneg (mul_nonneg (by norm_num) (hρ σ)) (sq_nonneg _)

/-- **P2 第一步（填核机制的凸分解）**：`eK = 0 ↔ g_K = 0 ∧ 跳 = 0`（ρ>0）。 -/
theorem eK_zero_iff (S : WGSys Cell Face m p) (hρ : ∀ σ : Face, 0 < S.rho σ)
    (K : Cell) (u : Face → ℝ) (w : Fin m → ℝ) :
    S.eK K u w = 0 ↔ S.gK K u w = 0 ∧ ∀ σ ∈ S.facesOf K, S.jump K σ w u = 0 := by
  have hsum : (∑ σ ∈ S.facesOf K, (2:ℝ)⁻¹ * S.rho σ * (S.jump K σ w u)^2) = 0 ↔
      ∀ σ ∈ S.facesOf K, S.jump K σ w u = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun σ _ =>
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hρ σ))) (sq_nonneg _)]
    constructor
    · intro h σ hσ
      rcases mul_eq_zero.mp (h σ hσ) with h0 | h0
      · rcases mul_eq_zero.mp h0 with h1 | h1
        · exact absurd h1 (by norm_num)
        · exact absurd h1 (ne_of_gt (hρ σ))
      · exact sq_eq_zero_iff.mp h0
    · intro h σ hσ
      rw [h σ hσ]
      ring
  have hnn1 : 0 ≤ (2:ℝ)⁻¹ * (S.gK K u w ⬝ᵥ S.gK K u w) :=
    mul_nonneg (by norm_num) (dot_self_nonneg _)
  have hnn2 : 0 ≤ ∑ σ ∈ S.facesOf K, (2:ℝ)⁻¹ * S.rho σ * (S.jump K σ w u)^2 :=
    Finset.sum_nonneg fun σ _ =>
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hρ σ))) (sq_nonneg _)
  constructor
  · intro h
    have h1 : (2:ℝ)⁻¹ * (S.gK K u w ⬝ᵥ S.gK K u w) = 0 := by linarith
    have h2 : (∑ σ ∈ S.facesOf K, (2:ℝ)⁻¹ * S.rho σ * (S.jump K σ w u)^2) = 0 := by linarith
    refine ⟨?_, hsum.mp h2⟩
    rcases mul_eq_zero.mp h1 with h1 | h1
    · exact absurd h1 (by norm_num)
    · exact Matrix.dotProduct_self_eq_zero.mp h1
  · intro ⟨hg, hj⟩
    have h1 : (2:ℝ)⁻¹ * (S.gK K u w ⬝ᵥ S.gK K u w) = 0 := by
      rw [hg, Matrix.dotProduct_zero, mul_zero]
    have h2 : (∑ σ ∈ S.facesOf K, (2:ℝ)⁻¹ * S.rho σ * (S.jump K σ w u)^2) = 0 := hsum.mpr hj
    linarith

/-- P2（全局）：`E = 0 ↔ 全部弱梯度矩为零 ∧ 全部跳为零`（ρ>0）。 -/
theorem E_zero_iff (S : WGSys Cell Face m p) (hρ : ∀ σ : Face, 0 < S.rho σ)
    (u : Face → ℝ) (w : Cell → Fin m → ℝ) :
    S.E u w = 0 ↔ (∀ K : Cell, S.gK K u (w K) = 0)
      ∧ ∀ (K : Cell) (σ : Face), σ ∈ S.facesOf K → S.jump K σ (w K) u = 0 := by
  have hnonneg : ∀ K : Cell, 0 ≤ S.eK K u (w K) :=
    fun K => S.eK_nonneg S (fun σ => le_of_lt (hρ σ)) K u (w K)
  constructor
  · intro h
    have hall : ∀ K : Cell, S.eK K u (w K) = 0 := by
      rw [E, Finset.sum_eq_zero_iff_of_nonneg hnonneg] at h
      exact h
    refine ⟨fun K => (S.eK_zero_iff S hρ K u (w K)).mp (hall K) |>.1, ?_⟩
    intro K σ hσ
    exact (S.eK_zero_iff S hρ K u (w K)).mp (hall K) |>.2 σ hσ
  · intro ⟨hg, hj⟩
    rw [E, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
    intro K
    exact (S.eK_zero_iff S hρ K u (w K)).mpr ⟨hg K, fun σ hσ => hj K σ hσ⟩

/-- binder **hrigid（算子刚性）**：零弱梯度 + 零跳 ⇒ 常数。ρ 无关的 patch-test/刚性性质，
严格弱于"能量核=常数"（与 `hconst` 合成才等价于结论）；一般网格的离散 Poincaré/单值性
（雾区 M2/M5）在此如实作 binder。 -/
def Rigid (S : WGSys Cell Face m p) : Prop :=
  ∀ (u : Face → ℝ) (w : Cell → Fin m → ℝ),
    (∀ K : Cell, S.gK K u (w K) = 0) →
    (∀ (K : Cell) (σ : Face), σ ∈ S.facesOf K → S.jump K σ (w K) u = 0) →
    ∃ c : ℝ, u = fun _ => c

/-- binder **hconst（常数复现）**：常数面场存在零能量胞扩张（patch test 的 ⇐ 半边）。 -/
def ConstReproduced (S : WGSys Cell Face m p) : Prop :=
  ∀ c : ℝ, ∃ w : Cell → Fin m → ℝ,
    (∀ K : Cell, S.gK K (fun _ => c) (w K) = 0)
      ∧ (∀ (K : Cell) (σ : Face), σ ∈ S.facesOf K → S.jump K σ (w K) (fun _ => c) = 0)

theorem eHat_nonneg (S : WGSys Cell Face m p) (hρ : ∀ σ : Face, 0 ≤ S.rho σ)
    (u : Face → ℝ) : 0 ≤ S.eHat u :=
  Finset.sum_nonneg fun K _ => S.eK_nonneg S hρ K u (S.wstar K u)

/-- 凝聚能量零集 = 可达零能量态集（精确最小红利）。 -/
theorem eHat_eq_zero_iff_exists (S : WGSys Cell Face m p) (hρ : ∀ σ : Face, 0 < S.rho σ)
    (hPD : ∀ K : Cell, (S.hww K).PosDef) (u : Face → ℝ) :
    S.eHat u = 0 ↔ ∃ w : Cell → Fin m → ℝ, S.E u w = 0 := by
  constructor
  · intro h
    exact ⟨fun K => S.wstar K u, h⟩
  · intro ⟨w, hw⟩
    have hle : S.eHat u ≤ S.E u w := by
      simp only [eHat, E]
      refine Finset.sum_le_sum fun K _ => ?_
      have hmin := S.eK_eq_min_add S hPD K u (w K)
      have hnn : (2:ℝ)⁻¹ *
          ((w K - S.wstar K u) ⬝ᵥ (S.hww K *ᵥ (w K - S.wstar K u))) ≥ 0 := by
        rw [← S.eK_zero_left K (w K - S.wstar K u)]
        exact S.eK_nonneg S (fun σ => le_of_lt (hρ σ)) K 0 (w K - S.wstar K u)
      linarith
    rw [hw] at hle
    have hnn := S.eHat_nonneg S (fun σ => le_of_lt (hρ σ)) u
    linarith

/-- **P2（核 = 常数）**：ρ>0 时 `Ê(u)=0 ↔ u = 常数`——稳定项填掉胖核、连续性并常数，
两步机制（spec kernel 节）。依赖 binder `hrigid`（⇒）与 `hconst`（⇐）。 -/
theorem p2_kernel_eq_constants (S : WGSys Cell Face m p) (hρ : ∀ σ : Face, 0 < S.rho σ)
    (hPD : ∀ K : Cell, (S.hww K).PosDef) (hR : S.Rigid) (hC : S.ConstReproduced)
    (u : Face → ℝ) :
    S.eHat u = 0 ↔ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (S.eHat_eq_zero_iff_exists S hρ hPD u).mp h
    have ⟨hg, hj⟩ := (S.E_zero_iff S hρ u w).mp hw
    exact hR u w hg hj
  · intro ⟨c, hc⟩
    obtain ⟨w, hg, hj⟩ := hC c
    have hE : S.E (fun _ => c) w = 0 := (S.E_zero_iff S hρ (fun _ => c) w).mpr ⟨hg, hj⟩
    rw [hc]
    exact (S.eHat_eq_zero_iff_exists S hρ hPD (fun _ => c)).mpr ⟨w, hE⟩

/-- **P2（条件正定）**：`0 < Ê(u) ↔ u 非常数`（λ₂ 的 h 一致界见雾区 M2，未证）。 -/
theorem p2_conditional_posdef (S : WGSys Cell Face m p) (hρ : ∀ σ : Face, 0 < S.rho σ)
    (hPD : ∀ K : Cell, (S.hww K).PosDef) (hR : S.Rigid) (hC : S.ConstReproduced)
    (u : Face → ℝ) :
    0 < S.eHat u ↔ ¬ ∃ c : ℝ, u = fun _ => c := by
  constructor
  · intro h hexact
    have heq : S.eHat u = 0 := (S.p2_kernel_eq_constants S hρ hPD hR hC u).mpr hexact
    linarith [S.eHat_nonneg S (fun σ => le_of_lt (hρ σ)) u]
  · intro h
    by_contra hle
    have hge := S.eHat_nonneg S (fun σ => le_of_lt (hρ σ)) u
    have heq : S.eHat u = 0 := by linarith
    exact h ((S.p2_kernel_eq_constants S hρ hPD hR hC u).mp heq)

/-- **变异 ρ=0（先见红）**：丢稳定项 ⇒ 能量退化为纯弱梯度 Gram，核膨胀。 -/
def zeroRho (S : WGSys Cell Face m p) : WGSys Cell Face m p := { S with rho := fun _ => 0 }

theorem zeroRho_gK (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ) (w : Fin m → ℝ) :
    (S.zeroRho).gK K u w = S.gK K u w := rfl

theorem zeroRho_eK (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ) (w : Fin m → ℝ) :
    (S.zeroRho).eK K u w = (2:ℝ)⁻¹ * (S.gK K u w ⬝ᵥ S.gK K u w) := by
  have hr : ∀ σ : Face, (S.zeroRho).rho σ = 0 := fun _ => rfl
  simp only [eK, zeroRho_gK, hr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

theorem zeroRho_E (S : WGSys Cell Face m p) (u : Face → ℝ) (w : Cell → Fin m → ℝ) :
    (S.zeroRho).E u w
      = ∑ K : Cell, (2:ℝ)⁻¹ * (S.gK K u (w K) ⬝ᵥ S.gK K u (w K)) :=
  Finset.sum_congr rfl fun K _ => S.zeroRho_eK K u (w K)

/-- **P2 变异（胖核定理）**：ρ=0 时任意零弱梯度态（含非恒定隐藏模）能量为 0——
核不再被填平。 -/
theorem p2_rho_zero_grad_kernel (S : WGSys Cell Face m p) (u : Face → ℝ)
    (w : Cell → Fin m → ℝ) (hg : ∀ K : Cell, S.gK K u (w K) = 0) :
    (S.zeroRho).E u w = 0 := by
  rw [S.zeroRho_E u w, Finset.sum_eq_zero_iff_of_nonneg fun K _ =>
    mul_nonneg (by norm_num) (dot_self_nonneg _)]
  intro K
  rw [hg K, Matrix.dotProduct_zero, mul_zero]

/-- **P2 变异（隐藏模）**：ρ=0 时存在能量为 0 的非恒定态——`ρ=0 ⇒ 核维数 >1` 的抽象形态。 -/
theorem p2_hidden_mode_general (S : WGSys Cell Face m p) (u : Face → ℝ)
    (w : Cell → Fin m → ℝ) (hg : ∀ K : Cell, S.gK K u (w K) = 0)
    (hne : ¬ ∃ c : ℝ, u = fun _ => c) :
    (S.zeroRho).E u w = 0 ∧ ¬ ∃ c : ℝ, u = fun _ => c :=
  ⟨S.p2_rho_zero_grad_kernel u w hg, hne⟩

end WGSys

/-! ## 4. 可变异检验实例：2 胞 3 面（falsifiable #1：ρ>0 核=1 / ρ=0 核>1 先见红） -/

namespace Inst

open ProbeWgStab.WGSys

/-- 网格：胞 `K0={σ0,σ1}`、`K1={σ1,σ2}`（共享内面 σ1）。胞 DOF `m=1`、弱梯度矩 `p=1`：
`g_K = w_K − (u_a+u_b)/2`（`A=1, b=−1/2`）、`j_{K,σ} = w_K − u_σ`（`c=1`）、`ρ ≡ r`。
k=1 三角形 9 DOF→6 DOF 隐藏模的最小一维影子。 -/
def facesOf : Fin 2 → Finset (Fin 3) := fun K => if K = 0 then {0, 1} else {1, 2}

def sys (r : ℝ) : WGSys (Fin 2) (Fin 3) 1 1 where
  facesOf := facesOf
  A := fun _ => 1
  b := fun _ _ _ => -(2:ℝ)⁻¹
  c := fun _ _ _ => 1
  rho := fun _ => r

theorem facesOf_zero : facesOf 0 = {0, 1} := by simp [facesOf]
theorem facesOf_one : facesOf 1 = {1, 2} := by simp [facesOf]

theorem A_sys (r : ℝ) (K : Fin 2) : (sys r).A K = 1 := rfl
theorem b_sys (r : ℝ) (K : Fin 2) (σ : Fin 3) : (sys r).b K σ = fun _ => -(2:ℝ)⁻¹ := rfl
theorem rho_sys (r : ℝ) (σ : Fin 3) : (sys r).rho σ = r := rfl
theorem facesOf_sys (r : ℝ) (K : Fin 2) : (sys r).facesOf K = facesOf K := rfl

theorem gK_sys (r : ℝ) (K : Fin 2) (u : Fin 3 → ℝ) (w : Fin 1 → ℝ) (i : Fin 1) :
    (sys r).gK K u w i
      = w 0 - (if K = 0 then (u 0 + u 1) else (u 1 + u 2)) / 2 := by
  have hm : ((sys r).A K *ᵥ w) i = w i := by
    rw [A_sys, Matrix.one_mulVec]
  have hb : ((sys r).bsum K u) i
      = (if K = 0 then (u 0 + u 1) else (u 1 + u 2)) * -(2:ℝ)⁻¹ := by
    simp only [bsum, facesOf_sys, b_sys, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hK : K = 0
    · subst hK
      rw [facesOf_zero, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), if_pos rfl]
      ring
    · have hK1 : K = 1 := by fin_cases K <;> simp_all
      subst hK1
      rw [facesOf_one, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        if_neg (by decide : (1 : Fin 2) ≠ 0)]
      ring
  simp only [gK, Pi.add_apply, hm, hb]
  rw [show w i = w 0 from congrArg w (Subsingleton.elim i 0)]
  by_cases hK : K = 0 <;> simp [hK, div_eq_mul_inv] <;> ring

theorem jump_sys (r : ℝ) (K : Fin 2) (σ : Fin 3) (w : Fin 1 → ℝ) (u : Fin 3 → ℝ) :
    (sys r).jump K σ w u = w 0 - u σ := by
  have hd : ((fun _ => (1:ℝ)) : Fin 1 → ℝ) ⬝ᵥ w = w 0 := by
    simp only [dotProduct]
    rw [sum_one_fin _ (w 0)]
    intro j
    rw [one_mul]
    exact congrArg w (Subsingleton.elim j 0)
  simp only [jump, hd]

theorem mem_of_zero_jump (r : ℝ) (u : Fin 3 → ℝ) (w : Fin 2 → Fin 1 → ℝ)
    (hj : ∀ (K : Fin 2) (σ : Fin 3), σ ∈ (sys r).facesOf K → (sys r).jump K σ (w K) u = 0) :
    u 0 = u 1 ∧ u 1 = u 2 := by
  have h0 : (sys r).jump 0 0 (w 0) u = 0 := hj 0 0 (by decide)
  have h1 : (sys r).jump 0 1 (w 0) u = 0 := hj 0 1 (by decide)
  have h2 : (sys r).jump 1 1 (w 1) u = 0 := hj 1 1 (by decide)
  have h3 : (sys r).jump 1 2 (w 1) u = 0 := hj 1 2 (by decide)
  simp only [jump_sys] at h0 h1 h2 h3
  constructor
  · linarith
  · linarith

/-- **实例核刻画（falsifiable #1 前半）**：ρ>0 时零能量态集 = 常数态（核维数 1）。 -/
theorem inst_kernel_iff_const {r : ℝ} (hr : 0 < r) (u : Fin 3 → ℝ) :
    (∃ w : Fin 2 → Fin 1 → ℝ, (sys r).E u w = 0) ↔ u 0 = u 1 ∧ u 1 = u 2 := by
  have hρ : ∀ σ : Fin 3, 0 < (sys r).rho σ := fun _ => hr
  constructor
  · intro ⟨w, hw⟩
    have ⟨_, hj⟩ := (E_zero_iff (sys r) hρ u w).mp hw
    exact mem_of_zero_jump r u w hj
  · intro ⟨h01, h12⟩
    refine ⟨fun _ _ => u 0, ?_⟩
    have hg : ∀ K : Fin 2, (sys r).gK K u (fun _ => u 0) = 0 := by
      intro K
      funext i
      rw [gK_sys r K u (fun _ => u 0) i, ← h12, ← h01]
      by_cases hK : K = 0 <;> simp [hK, div_eq_mul_inv] <;> ring
    have hj : ∀ (K : Fin 2) (σ : Fin 3), σ ∈ (sys r).facesOf K →
        (sys r).jump K σ (fun _ => u 0) u = 0 := by
      intro K σ _
      rw [jump_sys]
      fin_cases σ <;> simp [h01, h12]
    exact (E_zero_iff (sys r) hρ u (fun _ => u 0)).mpr ⟨hg, hj⟩

/-- **实例 ρ=0 胖核（falsifiable #1 后半 + mutation 表第 1 行）**：丢稳定项 ⇒
每个面 DOF 向量都是零能量态（核=全空间，维 3 > 1）。 -/
theorem inst_rho0_all_in_kernel (u : Fin 3 → ℝ) :
    ∃ w : Fin 2 → Fin 1 → ℝ, (WGSys.zeroRho (sys 0)).E u w = 0 := by
  refine ⟨fun K _ => (if K = 0 then (u 0 + u 1) else (u 1 + u 2)) / 2, ?_⟩
  rw [WGSys.zeroRho_E, Finset.sum_eq_zero_iff_of_nonneg fun K _ =>
    mul_nonneg (by norm_num) (dot_self_nonneg _)]
  intro K
  have hg : (sys 0).gK K u
      (fun _ => (if K = 0 then (u 0 + u 1) else (u 1 + u 2)) / 2) = 0 := by
    funext i
    rw [gK_sys 0 K u _ i]
    by_cases hK : K = 0 <;> simp [hK]
  show (2:ℝ)⁻¹ * ((sys 0).gK K u
      (fun _ => (if K = 0 then (u 0 + u 1) else (u 1 + u 2)) / 2) ⬝ᵥ _) = 0
  rw [hg, Matrix.dotProduct_zero, mul_zero]

/-- **实例隐藏模（显式非恒定零能量态，ρ=0）**：`(0,0,1)` 型面场能量为 0 但非常数。 -/
theorem inst_hidden_mode :
    ∃ u : Fin 3 → ℝ, (¬ ∃ c : ℝ, u = fun _ => c)
      ∧ ∃ w : Fin 2 → Fin 1 → ℝ, (WGSys.zeroRho (sys 0)).E u w = 0 := by
  refine ⟨fun i => if i = 2 then (1:ℝ) else 0, ?_, inst_rho0_all_in_kernel _⟩
  intro ⟨c, hc⟩
  have h0 := congrFun hc 0
  have h2 := congrFun hc 2
  have e0 : ((0 : Fin 3) = 2) = False := by decide
  have e2 : ((2 : Fin 3) = 2) = True := by decide
  rw [e0, e2] at h0 h2
  simp at h0 h2
  linarith

end Inst

/-! ## 5. P3：多项式复现（1D 影子：conforming 场弱梯度 = 经典导数，残差 0） -/

/-- **P3 复现引擎（分部积分）**：`∫ v' φ = −∫ v φ' + v_b φ|_∂`——conforming 场
（`v_b = v|_端点`）时弱梯度系统 `∫ g φ = −∫ v φ' + v_b φ|_∂` 对 `g = v'` 残差恰为 0。 -/
theorem p3_integration_by_parts (v v' φ φ' : ℝ → ℝ) (a b : ℝ)
    (hdv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x)
    (hdφ : ∀ x ∈ Set.uIcc a b, HasDerivAt φ (φ' x) x)
    (hv' : IntervalIntegrable v' volume a b) (hφ' : IntervalIntegrable φ' volume a b) :
    ∫ x in a..b, v' x * φ x = -∫ x in a..b, v x * φ' x + v b * φ b - v a * φ a := by
  have h := intervalIntegral.integral_deriv_mul_eq_sub hdv hdφ hv' hφ'
  rw [intervalIntegral.integral_add hv' hφ'] at h
  linarith

/-- **P3（复现残差 = 0，方程级）**：conforming 多项式场的弱梯度即经典导数——
`u_ex ∈ P_k` 逐胞、`v_b = u_ex|_σ` ⇒ 无边界缺陷、稳定项 jump=0、能量精确、
EL 方程 = conforming P_k FEM 弱式 ⇒ **P_k 复现残差 = 0**。 -/
theorem p3_reproduction (u u' ψ ψ' : ℝ → ℝ) (a b : ℝ)
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x)
    (hψ : ∀ x ∈ Set.uIcc a b, HasDerivAt ψ (ψ' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hψ' : IntervalIntegrable ψ' volume a b) :
    ∫ x in a..b, u' x * ψ x = -∫ x in a..b, u x * ψ' x + u b * ψ b - u a * ψ a :=
  p3_integration_by_parts u u' ψ ψ' a b hu hψ hu' hψ'

/-- **P3（次数闭包，1D 影子）**：`P_k` 的导数落在 `P_{k-1} ⊂ P_k`——精确通量在离散空间。 -/
theorem p3_flux_degree (k : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ k + 1) :
    p.derivative.natDegree ≤ k := by
  have h := p.natDegree_derivative_le
  omega

/-- **P3（稳定项 conforming 消失）**：jump = 0 ⇒ 逐胞能量 = 纯弱梯度 Gram（稳定项恰 0）。 -/
theorem p3_stab_zero {Cell : Type*} {Face : Type*} [Fintype Cell] [DecidableEq Cell]
    [DecidableEq Face] {m p : ℕ} (S : WGSys Cell Face m p) (K : Cell) (u : Face → ℝ)
    (w : Fin m → ℝ) (hj : ∀ σ ∈ S.facesOf K, S.jump K σ w u = 0) :
    S.eK K u w = (2:ℝ)⁻¹ * (S.gK K u w ⬝ᵥ S.gK K u w) := by
  rw [WGSys.eK, Finset.sum_eq_zero fun σ hσ => by rw [hj σ hσ]; ring, add_zero]

/-- **P3（通量 conforming 无稳定项贡献）**：jump = 0 ⇒ `F̂_{K,σ} = b·g*`（稳定项不进通量）。 -/
theorem p3_flux_of_conforming {Cell : Type*} {Face : Type*} [Fintype Cell] [DecidableEq Cell]
    [DecidableEq Face] {m p : ℕ} (S : WGSys Cell Face m p) (K : Cell) (σ : Face)
    (u : Face → ℝ) (hσ : σ ∈ S.facesOf K)
    (hj : S.jump K σ (S.wstar K u) u = 0) :
    S.fhat K σ u = (S.b K σ) ⬝ᵥ S.gK K u (S.wstar K u) := by
  simp only [WGSys.fhat, if_pos hσ]
  have hrel : u σ - S.c K σ ⬝ᵥ S.wstar K u = - S.jump K σ (S.wstar K u) u := by
    simp only [WGSys.jump]
    ring
  rw [hrel, hj, mul_neg, mul_zero, neg_zero, add_zero]

end ProbeWgStab

/-! ## 6. P4：几何定标（无手调参数、无稳定窗） -/

namespace ProbeWgStab

/-- 几何定标稳定权重 `ρ = (n̂·Λ n̂)/|σ|`（量纲强制）。 -/
def rhoGeom (nΛn len : ℝ) : ℝ := nΛn / len

/-- **P4（定标恒等式）**：`ρ|σ| = n̂·Λn̂`——稳定项与能量密度同量纲，无自由倍数。 -/
theorem p4_rho_scaling {nΛn len : ℝ} (h : len ≠ 0) : rhoGeom nΛn len * len = nΛn := by
  simp [rhoGeom, div_mul_cancel₀ _ h]

/-- **P4（凸性来源）**：`n̂·Λn̂ > 0 ∧ |σ| > 0 ⇒ ρ > 0`。 -/
theorem p4_rho_pos {nΛn len : ℝ} (h1 : 0 < nΛn) (h2 : 0 < len) : 0 < rhoGeom nΛn len :=
  div_pos h1 h2

/-- **P4（τ 无关性 / 无稳定窗）**：核刻画对任意正稳定权重一致成立——
不存在 SIPG 式 [0.62,10] 强制窗；ρ 只进常数与条件数（核结论对 ρ 数值不敏感）。 -/
theorem p4_kernel_any_positive_rho {Cell : Type*} {Face : Type*} {m p : ℕ}
    [Fintype Cell] [DecidableEq Cell] [DecidableEq Face]
    (S : WGSys Cell Face m p) (hρ : ∀ σ : Face, 0 < S.rho σ) (u : Face → ℝ)
    (w : Cell → Fin m → ℝ) :
    S.E u w = 0 ↔ (∀ K : Cell, S.gK K u (w K) = 0)
      ∧ ∀ (K : Cell) (σ : Face), σ ∈ S.facesOf K → S.jump K σ (w K) u = 0 :=
  WGSys.E_zero_iff S hρ u w

end ProbeWgStab

/-! ## 7. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms ProbeWgStab.WGSys.eK_add
#print axioms ProbeWgStab.WGSys.hww_mulVec
#print axioms ProbeWgStab.WGSys.wderiv
#print axioms ProbeWgStab.WGSys.wderiv_dot
#print axioms ProbeWgStab.WGSys.wstar_foc
#print axioms ProbeWgStab.WGSys.eK_eq_min_add
#print axioms ProbeWgStab.WGSys.bform_star
#print axioms ProbeWgStab.WGSys.p1_first_variation_face_flux
#print axioms ProbeWgStab.WGSys.p1_two_cell_sum_eq_grad
#print axioms ProbeWgStab.WGSys.p1_two_cell_antisym
#print axioms ProbeWgStab.WGSys.p1_antisym_iff_face_eq
#print axioms ProbeWgStab.WGSys.eK_zero_iff
#print axioms ProbeWgStab.WGSys.E_zero_iff
#print axioms ProbeWgStab.WGSys.eHat_eq_zero_iff_exists
#print axioms ProbeWgStab.WGSys.p2_kernel_eq_constants
#print axioms ProbeWgStab.WGSys.p2_conditional_posdef
#print axioms ProbeWgStab.WGSys.p2_rho_zero_grad_kernel
#print axioms ProbeWgStab.WGSys.p2_hidden_mode_general
#print axioms ProbeWgStab.Inst.inst_kernel_iff_const
#print axioms ProbeWgStab.Inst.inst_rho0_all_in_kernel
#print axioms ProbeWgStab.Inst.inst_hidden_mode
#print axioms ProbeWgStab.p3_integration_by_parts
#print axioms ProbeWgStab.p3_reproduction
#print axioms ProbeWgStab.p3_flux_degree
#print axioms ProbeWgStab.p3_stab_zero
#print axioms ProbeWgStab.p3_flux_of_conforming
#print axioms ProbeWgStab.p4_rho_scaling
#print axioms ProbeWgStab.p4_rho_pos
#print axioms ProbeWgStab.p4_kernel_any_positive_rho

/-!
## 8. 变异测试记录（规则 8：断言必须能变红，且指对位置）

（待变异实验后回填：改坏哪个常数 → 哪条定理红 → 指对位置；两次变异均已改回。
详见 probe/energy/wg-stab/lake-lean-output.txt 与 verdict。）
-/
