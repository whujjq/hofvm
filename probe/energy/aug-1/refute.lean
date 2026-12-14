/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# probe/energy/aug-1/refute.lean —— aug-1 证反：spec 声明 fluxRule 盒式通量不是 ∂e/∂ū（A 类反例）

候选规格 `probe/energy/aug-1/spec.md`。被证伪项 = **P1 面局部分解（r = D_h^T F̂，
spec §4(iv)「逐面算导 ⇒ ∂e_σ/∂ū_K = F_σ」）** 与 **P3 falsifiable #2（仿射 patch test，
「相对误差 > 1e-12 ⇒ 死」）**。根因 = spec §energy 的假恒等式 `∫_σ[v]ds = |σ|[ū]_σ`
（丢杠杆臂项）。数值孪生：`verdict-num.json` 的 G1b-decomp-box / G1e-patch-box /
G1h-min-counterexample / G3c-flux-exact-box 红灯（精确 ℚ，`probe.py g1/g3`）；
先例：`HOFVM/NstarCounterexample.lean`、`HrowBridge.hrow_general_form_false`、
`NormBridge.no_l2_energyNorm_equivalence`、`probe/energy/{aug-2,wg-stab}/refute.lean`。

**数学契约（全程一致，勿用旧口径）**：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；
r = ∇_u E = G_hᵀφ（单元残差）。P1 义务 = 显式构造 F̂ 并证 r = D_h^T F̂（面局部单值、
两端反号、边界面单侧项）。本候选声明的通量（spec fluxRule 盒式字面读法，ū = 单元平均）：

    F̂_box = (η_σ|σ|/h_σ)(ū_K − ū_K') − (|σ|/2) n̂·Λ(g_K + g_K')

**最小反例（2 Cartesian 胞 + 单内面，ℚ 精确；与数值通道 G1h 同一实例）**：
* 胞 K = [0,1]²、K' = [1,2]²，质心 x_K = (1/2,1/2)、x_K' = (3/2,1/2)，|K| = |K'| = 1；
* 共享面 σ = {1}×[0,1]：|σ| = 1、中点 x̄ = (1,1/2)、n̂ = (1,0)（K→K'）、h = |x_K'−x_K| = 1；
* Λ = I₂ ≻ 0、η̂ = 1（声明允许 η̂ ≥ 1）⇒ η = η̂·C_inv = |σ|h/min|K| = 1；
* 仿射场 u = x：ū_K = 1/2、ū_K' = 3/2、g_K = g_K' = (1,0)。

胞梯度能不依赖 ū（g 固定 / 包络定理），故 r 完全来自面元（直边仿射迹精确积分）：

    e(t) = (η/h)(½|σ|j² + |σ|³s²/24) − |σ|m·j，  j = [v](x̄_σ) = t + lev，  s = ∂_t[v] = 0，
    t = ū_K − ū_K'，  m = {Λ∇v·n̂} = 1，  **lev = g_K·(x̄−x_K) − g_K'·(x̄−x_K') = 1/2 − (−1/2) = 1**。

**死点（ℚ 精确）**：一阶变分 = 精确 Taylor（`eFace_shift`，二次型系数唯一
`isDeriv_unique`；与 `Polynomial.derivative` 交叉核验 `poly_deriv_check`；同 probe.lean
`ehat_shift`/`dform` 一阶变分口径）：

    ∂e/∂ū_K = de/dt = (η|σ|/h)(t + lev) − |σ|m = −1   （t = −1 = ū_K − ū_K'）

而盒式 `F̂_box = (η|σ|/h)·t − |σ|m = −2`；精确面通量 `−|σ|n̂·Λ∇u = −1`。
缺口恒等于杠杆臂项 `∂e/∂ū − F̂_box = (η|σ|/h)·lev = 1`（`aug1_p1_defect`、
`dEdT_eq_Fbox_plus_lever`）⇒ P1 分解恒等式级为假（`aug1_p1_false`、
`aug1_p1_decomp_false`：r = D_h^T F̂_box 在 r-向量分量上即 −1 ≠ −2）；
falsifiable #2 仿射 patch 相对误差 = 1 ≫ 1e-12（`aug1_p3_false`、`aug1_p3_relerr`）⇒ P3 死。
根因：spec §energy 假恒等式 `∫_σ[v]ds = |σ|[ū]_σ`（`aug1_intjump_false`：真实值
`|σ|·(t+lev)`，t = −1 时 0 ≠ −1；spec 的理由「∫_σ(x−x̄_σ)ds=0」只杀掉绕中点的反对称部分，
杀不掉常数偏置 g_K·(x̄−x_K)−g_K'·(x̄−x_K')）。

**绿灯正对照（证反非恒红）**：u = x 迹跳恒零 `[v](x̄) = 0`（`aug1_affine_jump_green`）；
构造式真通量 `F̂_true = de/dt` 与精确通量在同数据一致（`aug1_true_flux_green`，−1 = −1）
——死的是 fluxRule 的 ū-jump 盒式写法，不是能量/凝聚结构。若把 fluxRule 的 `ū_K−Ū_K'`
重读为中点迹跳 `[v](x̄_σ)`（含杠杆臂），公式复活（probe.lean 口径即此）；但 spec 字面把 ū
定义为「单元平均」且明写假恒等式，falsifiable #2 检验的就是字面读法。

**声明适用域**：spec 自称多边形胞（本例为凸直边正方形对）、P1 恒等式级分解、
falsifiable #2 阈值 1e-12；Λ = I ≻ 0、η̂ = 1 ∈ 声明范围。P2 不由本反例判死（数值通道
全绿）；P4 阈值漂移是数值通道 falsifiable #6（η̂=1 名义阶丢失），另账，不在本文件。

红灯断言：`lake env lean probe/energy/aug-1/refute.lean` 退出 0；`#print axioms` 仅列
标准三项公理；0 sorry/admit/axiom/opaque。命名对齐裁决：`aug1_p1_false` 即「aug-1_p1_false」
（Lean 标识符不能含连字符）。
-/

namespace Aug1Refute

open scoped BigOperators Matrix

/-! ## 0. 最小反例数据（2 Cartesian 胞 + 单内面；全部 ℚ，精确求值） -/

/-- 胞质心 x_K = (1/2, 1/2)。 -/
def xK : Fin 2 → ℚ := ![1/2, 1/2]

/-- 胞质心 x_K' = (3/2, 1/2)。 -/
def xKp : Fin 2 → ℚ := ![3/2, 1/2]

/-- 共享面中点 x̄_σ = (1, 1/2)。 -/
def xbar : Fin 2 → ℚ := ![1, 1/2]

/-- 面单位法向 n̂ = (1,0)（K → K'）。 -/
def nhat : Fin 2 → ℚ := ![1, 0]

/-- 面单位切向 t̂ = (0,1)。 -/
def tang : Fin 2 → ℚ := ![0, 1]

/-- 各向同性 Λ = I₂（候选声明域内）。 -/
def lam : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![0, 1]]

/-- 矩阵-向量作用 Λv。 -/
def lamv (v : Fin 2 → ℚ) : Fin 2 → ℚ := fun i => lam i 0 * v 0 + lam i 1 * v 1

/-- u = x 的胞内梯度 g_K = (1,0)。 -/
def gK : Fin 2 → ℚ := ![1, 0]

/-- u = x 的胞内梯度 g_K' = (1,0)。 -/
def gKp : Fin 2 → ℚ := ![1, 0]

/-- 面长 |σ| = 1。 -/
def absSig : ℚ := 1

/-- 面间距 h_σ = |x_K' − x_K| = 1。 -/
def hdist : ℚ := 1

/-- 罚权重 η = η̂·C_inv，η̂ = 1，C_inv = |σ|h/min(|K|,|K'|) = 1（eta_of 同实例）。 -/
def eta : ℚ := 1

/-- u = x 的胞均值 ū_K = 1/2。 -/
def ubK : ℚ := 1/2

/-- u = x 的胞均值 ū_K' = 3/2。 -/
def ubKp : ℚ := 3/2

/-! ## 1. 派生几何量与精确求值 -/

/-- 杠杆臂 `lev = g_K·(x̄−x_K) − g_K'·(x̄−x_K')`——spec 假恒等式丢掉的项。 -/
def lev : ℚ := dotProduct gK (xbar - xK) - dotProduct gKp (xbar - xKp)

/-- 跳的切向斜率 `s = ∂_t[v] = ⟨g_K − g_K', t̂⟩`。 -/
def slope : ℚ := dotProduct (gK - gKp) tang

/-- 平均通量 `m = {Λ∇v·n̂} = ½ n̂·(Λg_K + Λg_K')`（边界面单侧口径的内面版）。 -/
def m : ℚ := (dotProduct nhat (lamv gK) + dotProduct nhat (lamv gKp)) / 2

/-- ℚ 精确求值宏（数据 + 点积 + Pi 分量全展开；照搬 wg-stab `wg_eval` 套路）。 -/
macro "aug1_eval" : tactic =>
  `(tactic| norm_num [xK, xKp, xbar, nhat, tang, lam, lamv, gK, gKp,
      absSig, hdist, eta, ubK, ubKp, lev, slope, m,
      dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail,
      Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply])

theorem lev_eq : lev = 1 := by aug1_eval

theorem slope_eq : slope = 0 := by aug1_eval

theorem m_eq : m = 1 := by aug1_eval

/-- Λ = I ⇒ n̂·Λ(g_K + g_K') = 2 = 2m（盒式第二项 = |σ|·m）。 -/
theorem two_dot_lamv : dotProduct nhat (lamv (gK + gKp)) = 2 * m := by aug1_eval

/-- u = x 的精确面通量 `F_exact = −|σ| n̂·Λ∇u = −1`。 -/
def Fexact : ℚ := - absSig * dotProduct nhat (lamv gK)

theorem Fexact_eq : Fexact = -1 := by simp only [Fexact]; aug1_eval

/-! ## 2. 面能量、一阶变分（精确 Taylor）与通量公式 -/

/-- 中点迹跳 `j = [v](x̄_σ) = t + lev`（t = ū_K − ū_K'）。
注意：spec §energy 的「∫_σ[v]ds = |σ|[ū]_σ」丢掉的正是 lev。 -/
def jumpMid (t : ℚ) : ℚ := t + lev

/-- 面元精确二次型（spec §energy 罚项 + SIPG 一致性项在直边仿射迹上的精确积分）：
`e(t) = (η/h)(½|σ|j² + |σ|³s²/24) − |σ|m·j`。 -/
def eFace (t : ℚ) : ℚ :=
  (eta / hdist) * ((1 / 2 : ℚ) * absSig * jumpMid t ^ 2 + absSig ^ 3 * slope ^ 2 / 24)
    - absSig * m * jumpMid t

/-- 一阶变分系数（= 构造式真通量 F̂_true）：
`∂e/∂ū_K = de/dt = (η|σ|/h)(t + lev) − |σ|m`（t 对 ū_K 的导数为 1）。 -/
def dEdT (t : ℚ) : ℚ := (eta * absSig / hdist) * (t + lev) - absSig * m

/-- **spec fluxRule 盒式通量（字面读法）**：
`F̂_box = (η|σ|/h)(ū_K−ū_K') − (|σ|/2)n̂·Λ(g_K+g_K')`。 -/
def Fbox (t : ℚ) : ℚ := (eta * absSig / hdist) * t - absSig * m

/-- 盒式通量与 spec fluxRule 字面式一致（`(|σ|/2)n̂·Λ(g_K+g_K') = |σ|m`）。 -/
theorem Fbox_eq_spec (t : ℚ) :
    Fbox t = (eta * absSig / hdist) * t
      - (absSig / 2) * dotProduct nhat (lamv (gK + gKp)) := by
  rw [two_dot_lamv]
  simp only [Fbox]
  ring

/-- 死因恒等式：真导数 = 盒式 + 杠杆臂项 `(η|σ|/h)·lev`（spec 丢掉的正是它）。 -/
theorem dEdT_eq_Fbox_plus_lever (t : ℚ) :
    dEdT t = Fbox t + (eta * absSig / hdist) * lev := by
  simp only [dEdT, Fbox]
  ring

/-- **精确 Taylor（一阶变分口径，同 probe.lean `ehat_shift`/`dform`）**：
`e(t+δ) = e(t) + (de/dt)·δ + (η|σ|/2h)·δ²`（二次余项精确，非渐近）。 -/
theorem eFace_shift (t δ : ℚ) :
    eFace (t + δ) = eFace t + dEdT t * δ + (eta * absSig / (2 * hdist)) * δ ^ 2 := by
  simp only [eFace, jumpMid, dEdT]
  ring

/-- d 是二次函数 e 在 t 处的（Gâteaux）导数：存在精确二次余项。
对二次型此系数唯一（`isDeriv_unique`），即标准意义的 de/dt。 -/
def IsDeriv (e : ℚ → ℚ) (t d : ℚ) : Prop :=
  ∃ a : ℚ, ∀ δ : ℚ, e (t + δ) = e t + d * δ + a * δ ^ 2

/-- 一阶变分系数唯一 ⇒ `IsDeriv` 就是导数，不是随意挑选的系数。 -/
theorem isDeriv_unique {e : ℚ → ℚ} {t d d' : ℚ}
    (hd : IsDeriv e t d) (hd' : IsDeriv e t d') : d = d' := by
  obtain ⟨a, ha⟩ := hd
  obtain ⟨a', ha'⟩ := hd'
  have h1 := ha 1
  have hm := ha (-1)
  have h1' := ha' 1
  have hm' := ha' (-1)
  norm_num at h1 hm h1' hm'
  linarith

theorem eFace_isDeriv (t : ℚ) : IsDeriv eFace t (dEdT t) :=
  ⟨eta * absSig / (2 * hdist), fun δ => eFace_shift t δ⟩

/-! ## 2b. 交叉核验：`Polynomial.derivative` 给出同一系数 -/

/-- 面能量的多项式表示（变量 t；系数 = 反例几何常数）。 -/
noncomputable def ePoly : Polynomial ℚ :=
  Polynomial.C (eta * absSig / (2 * hdist)) * Polynomial.X ^ 2
    + Polynomial.C (eta * absSig * lev / hdist - absSig * m) * Polynomial.X
    + Polynomial.C ((eta / hdist) * ((1 / 2 : ℚ) * absSig * lev ^ 2
        + absSig ^ 3 * slope ^ 2 / 24) - absSig * m * lev)

theorem eFace_eq_eval (t : ℚ) : eFace t = ePoly.eval t := by
  simp only [eFace, jumpMid, ePoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  ring

/-- 交叉核验：`ePoly.derivative.eval t = (η|σ|/h)(t+lev) − |σ|m = dEdT t`——
代数导数与一阶变分系数一致。 -/
theorem poly_deriv_check (t : ℚ) :
    ePoly.derivative.eval t = (eta * absSig / hdist) * (t + lev) - absSig * m := by
  simp only [ePoly, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X_pow, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_one, zero_mul, zero_add, add_zero]
  ring

/-! ## 3. 红灯 1：P1 面局部分解（spec §4(iv) / fluxRule）为假 -/

/-- 死点显式取值：t = ū_K − ū_K' = −1 ⇒ de/dt = −1、F̂_box = −2（与精确通量 −1 比）。 -/
theorem aug1_p1_witness : dEdT (ubK - ubKp) = -1 ∧ Fbox (ubK - ubKp) = -2 := by
  have ht : ubK - ubKp = -1 := by aug1_eval
  rw [ht]
  simp only [dEdT, Fbox]
  rw [lev_eq, m_eq]
  norm_num [eta, absSig, hdist]

/-- 死点显式缺口 = 杠杆臂项 `(η|σ|/h)·lev = 1`（恒等式级缺陷的样本值）。 -/
theorem aug1_p1_defect : dEdT (ubK - ubKp) - Fbox (ubK - ubKp) = 1 := by
  rw [aug1_p1_witness.1, aug1_p1_witness.2]
  norm_num

/-- **红灯 1（主断言）**：spec §4(iv)「逐面算导 ⇒ ∂e_σ/∂ū_K = F_σ」对声明 fluxRule
（盒式字面读法）为假：真导数（一阶变分唯一系数）不是 F̂_box。
见证 t = −1：−1 ≠ −2。 -/
theorem aug1_p1_false : ¬ (∀ t : ℚ, IsDeriv eFace t (Fbox t)) := by
  intro hgen
  have hinst : IsDeriv eFace (ubK - ubKp) (Fbox (ubK - ubKp)) := hgen (ubK - ubKp)
  have htrue : IsDeriv eFace (ubK - ubKp) (dEdT (ubK - ubKp)) := eFace_isDeriv _
  have hEq := isDeriv_unique hinst htrue
  rw [aug1_p1_witness.1, aug1_p1_witness.2] at hEq
  norm_num at hEq

/-- r = D_h^T F̂_box 的向量形式（单内面 patch：r = (de/dt, −de/dt)，
(D_h^T F̂)_K = +F̂、_K' = −F̂；胞梯度能与 ū 无关）。 -/
def rVec (t : ℚ) : Fin 2 → ℚ := ![dEdT t, -dEdT t]

/-- incidence 转置作用盒式通量。 -/
def DTbox (t : ℚ) : Fin 2 → ℚ := ![Fbox t, -Fbox t]

/-- **红灯 1b（契约主式 r = D_h^T F̂）**：对声明通量恒等式级不成立。
本 patch 家族上的全称命题已假 ⇒ 一般全称命题必假（弱化见证，逻辑方向正确）。 -/
theorem aug1_p1_decomp_false : ¬ (∀ t : ℚ, rVec t = DTbox t) := by
  intro hgen
  have h0 := congrFun (hgen (ubK - ubKp)) 0
  simp only [rVec, DTbox, Matrix.cons_val_zero] at h0
  rw [aug1_p1_witness.1, aug1_p1_witness.2] at h0
  norm_num at h0

/-! ## 4. 红灯 2：P3 falsifiable #2（仿射 patch test）为假 -/

/-- 仿射族 u = px·x（u₀ = 0）在这对正方形胞上的盒式通量：
t = ū_K − ū_K' = −px、m = px（g_K = g_K' = (px,0)）⇒
F̂_box = (η|σ|/h)(−px) − |σ|·px = −2px；精确通量 −|σ|n̂·Λ∇u = −px。 -/
def FboxAff (px : ℚ) : ℚ := (eta * absSig / hdist) * (-px) - absSig * px

/-- **红灯 2（主断言）**：仿射 patch test（falsifiable #2）对**整个仿射族**为假：
F̂_box = −2px ≠ −px = 精确通量（px ≠ 0）。见证 px = 1：−2 ≠ −1。 -/
theorem aug1_p3_false : ¬ (∀ px : ℚ, FboxAff px = -absSig * px) := by
  intro hgen
  have h1 := hgen 1
  norm_num [FboxAff, eta, absSig, hdist] at h1

/-- 盒式族式与字面盒式在 u = x 数据上同一值（−2 = −2，口径桥）。 -/
theorem FboxAff_one : FboxAff 1 = Fbox (ubK - ubKp) := by
  rw [aug1_p1_witness.2]
  norm_num [FboxAff, eta, absSig, hdist]

/-- falsifiable #2 的死判据：相对误差 = |−2 − (−1)| / |−1| = 1（阈值 1e-12，超出 12 个量级）。 -/
theorem aug1_p3_relerr :
    |Fbox (ubK - ubKp) - Fexact| / |Fexact| = 1 := by
  rw [aug1_p1_witness.2, Fexact_eq]
  norm_num

/-! ## 5. 红灯 3：根因假恒等式（spec §energy） -/

/-- **红灯 3（根因）**：spec §energy 的 `∫_σ[v]ds = |σ|[ū]_σ`（[ū] = ū_K − ū_K'）为假。
真实值 = |σ|·j = |σ|(t + lev)；见证 t = −1（u = x）：0 ≠ −1。 -/
theorem aug1_intjump_false : ¬ (∀ t : ℚ, absSig * jumpMid t = absSig * t) := by
  intro hgen
  have h1 := hgen (ubK - ubKp)
  norm_num [jumpMid, ubK, ubKp, absSig, lev_eq] at h1

/-- 修正后的正确恒等式（salvage 用）：`∫_σ[v]ds = |σ|·(t + lev)`。 -/
theorem aug1_intjump_true (t : ℚ) : absSig * jumpMid t = absSig * (t + lev) := by
  simp only [jumpMid]

/-! ## 6. 绿灯正对照（证反非恒红：死的是盒式写法，不是能量/凝聚结构） -/

/-- 绿灯 1：u = x 迹跳恒零 `[v](x̄_σ) = 0`（仿射复现的跳项确实为 0）。 -/
theorem aug1_affine_jump_green : jumpMid (ubK - ubKp) = 0 := by
  norm_num [jumpMid, ubK, ubKp, lev_eq]

/-- 绿灯 2：构造式真通量 `F̂_true = de/dt` 与精确面通量一致（−1 = −1）——
修正公式（盒式 + 杠杆臂项）在同数据上 patch 精确。 -/
theorem aug1_true_flux_green : dEdT (ubK - ubKp) = Fexact := by
  rw [aug1_p1_witness.1, Fexact_eq]

/-! ## 7. 红灯纪律自检 -/

#print axioms lev_eq
#print axioms slope_eq
#print axioms m_eq
#print axioms two_dot_lamv
#print axioms Fexact_eq
#print axioms Fbox_eq_spec
#print axioms dEdT_eq_Fbox_plus_lever
#print axioms eFace_shift
#print axioms isDeriv_unique
#print axioms eFace_isDeriv
#print axioms eFace_eq_eval
#print axioms poly_deriv_check
#print axioms aug1_p1_witness
#print axioms aug1_p1_defect
#print axioms aug1_p1_false
#print axioms aug1_p1_decomp_false
#print axioms aug1_p3_false
#print axioms FboxAff_one
#print axioms aug1_p3_relerr
#print axioms aug1_intjump_false
#print axioms aug1_intjump_true
#print axioms aug1_affine_jump_green
#print axioms aug1_true_flux_green

end Aug1Refute
