import Mathlib

/-!
# probe/energy/fe-2/refute.lean —— fe-2 证反：min-norm 规则化截面不是自身能量的梯度分解（A 类反例）

候选规格 `probe/energy/fe-2/spec.md`；被证伪项 = **F2（A 对称）与 P1（r = D_hᵀ F̂ 对候选自身
F̂_rule 不成立）**，failureClass **A（数学障碍——命题为假，非工程瑕疵）**。本文件把数值裁决
（verdict-num.json 的 G1-P1-face-decomposition / G1-F2-symmetry-cartesian-control /
track2-anchor-gamma0-two-nonzero）升格为**机器可查反例**（先例：`HOFVM/NstarCounterexample.lean`、
`HrowBridge.hrow_general_form_false`、`NormBridge.no_l2_energyNorm_equivalence`、
`probe/energy/hke-2/refute.lean`）。

**数学契约（全程一致，勿用旧口径）**：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；
r = ∇_u E = G_hᵀ φ（单元残差）。P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂（面局部单值、
两端反号、边界面单侧项）——链式法则本身不给出这个分解。

**反例（最小 patch + 显式 ℚ 数据，全部精确求值）**：Cartesian eps=0（声明域内退化情形：
形状正则 quad 网格，Λ = I）；**2 胞 / 7 面 / 7×7 窗口**（verdict minimize-epsilon-order 已证
这是最小反例）：胞 K = (0,0)、K′ = (1,0)（`Cell := Fin 2`）；面 = F(K) ∪ F(K′) 恰 7 个：
E(0,0)、N(0,0)、E(−1,0)、N(0,−1)、E(1,0)、N(1,0)、N(1,−1)（`Face := Fin 7`，序即此）。
每面 5×5 面 stencil（25 槽位）按 spec 主公式给约束行：行 1–6 = P₂ 基
p = (1,x,y,x²,xy,y²) 精确（`Mf`·γ = `bf`；胞平均 `ubar` = 精确胞平均，与 spec |K|⁻¹∫_K p
一致；`bf` = −∫_σ ∇p·n ds = −∇p(mid)·n̂|σ|，P₂ 线性梯度中点精确）；W⁻¹ = diag(`winv`)，
winv = dist(面心, 胞心)²（spec 权重 w = |K|/dist²，|K| = 1，eps=0）。
规则化解 γ = W⁻¹Mᵀ(MW⁻¹Mᵀ)⁺b（spec 主公式）——本文件以 **KKT 证书**形式钉死：
`lam`（42 个 ℚ 有理数）满足 G λ = b（G = M W⁻¹ Mᵀ），于是 γ = W⁻¹Mᵀλ（`gam`）；
`kkt_invariant` 证明该值**与 λ 的选取无关**，故 = 伪逆公式的值（G⁺b 在相容系统上满足
Gx = b，标准 Moore–Penrose 性质）= 规则的值，不是证书假象（`gam_is_rule_value`）。

**死点（ℚ 精确，与 verdict-num.json 逐位一致）**：A(K,K′) − A(K′,K) = A(0,0)·(1,0) − A(1,0)·(0,0)
= **2987602/175660315 ≠ 0**（`fe2_D_value` / `fe2_D_ne_zero`；A 装配 = spec 主公式
A_{KK′} = Σ_σ ε_{Kσ}γ_{K′}(σ)，`Amat`）。于是：
- **F2 死**（`fe2_f2_false`）：min-norm 规则化截面在**对称的 Cartesian 几何**上都不对称——
  「可行点的对称性不能被逐面 min-norm 截面继承」不是网格非正交的错觉。
- **P1 死**（`fe2_p1_false`）：候选自身通量规则 F̂_rule 不是其自身能量 E = ½ūᵀAū 的梯度分解。
  对 u = e_{(1,0)}、w = e_{(0,0)}，一阶展开缺口 E(u+w) − E u − 〈D_hᵀF̂(u), w〉 − E(w)
  = ½(A_{(1,0),(0,0)} − A_{(0,0),(1,0)}) = −1493801/175660315 ≠ 0（`fe2_grad_gap`）。
  死的是「候选自身 F̂_rule = ∇E 分解」这一义务；结构恒等式 r^rule = D_hᵀ F̂_rule 仍绿
  （`fe2_p1_structure_ok`，证反非恒红）。
- **track-2 锚点死**（`fe2_track2_false`）：Cartesian 上 γ⁰ 满支撑 25/25（例 gam 0 0 =
  1765706/175660315 ≠ 0），不是「经典两点通量、非零元 2 个」；spec 两轨不自洽。

**P1–P4 判定**：P1 死（上）；P2 不由本反例判（G2 旁记 wrap 网格非凸，不计红绿）；
P3 绿（约束行逐面 P₂ 精确 = `kkt_feas` 行 1–6 兑现，verdict F1 green 同源）；
P4 未判死（W 为规范权重、伪逆无参数；track-2 锚点死属两轨不自洽，非手调参数）。

**声明适用域**：spec「在任意形状正则网格上良定」+ verdict 明示 eps=0 Cartesian 为
**域内退化控制组**（L0 红灯原文即此）。Λ = I 在声明域内。最小反例全部 ℚ，无浮点。

红灯断言：`lake env lean probe/energy/fe-2/refute.lean` 退出 0；`#print axioms` 仅列
标准三项公理；0 sorry/admit/axiom/opaque。
-/

namespace Fe2Refute

open scoped BigOperators

/-! ## 0. 反例数据（Cartesian eps=0；全部 ℚ 嵌入 ℝ，精确求值）
面序：0=E(0,0)、1=N(0,0)、2=E(−1,0)、3=N(0,−1)、4=E(1,0)、5=N(1,0)、6=N(1,−1)。 -/

/-- 面锚点 x 坐标（E 面锚 (m,n)：竖边 x=m+1；N 面锚 (m,n)：横边 y=n+1）。 -/
def fmx : Fin 7 → ℤ := fun f => match f.val with
  | 0 => 0 | 1 => 0 | 2 => -1 | 3 => 0 | 4 => 1 | 5 => 1 | _ => 1
/-- 面锚点 y 坐标。 -/
def fmy : Fin 7 → ℤ := fun f => match f.val with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => 0 | _ => -1
/-- 面类型：E（竖边）= true，N（横边）= false。 -/
def fkind : Fin 7 → Bool := fun f => match f.val with
  | 0 => true | 1 => false | 2 => true | 3 => false | 4 => true | 5 => false | _ => false
/-- 面心 x（E 面 m+1；N 面 m+1/2）。 -/
noncomputable def fmxR : Fin 7 → ℝ := fun f => match f.val with
  | 0 => 1 | 1 => 1/2 | 2 => 0 | 3 => 1/2 | 4 => 2 | 5 => 3/2 | _ => 3/2
/-- 面心 y（E 面 n+1/2；N 面 n+1）。 -/
noncomputable def fmyR : Fin 7 → ℝ := fun f => match f.val with
  | 0 => 1/2 | 1 => 1 | 2 => 1/2 | 3 => 0 | 4 => 1/2 | 5 => 1 | _ => 0
/-- 边长加权外法向 n̂|σ| x（Cartesian 单位边：E 面 1，N 面 0）。 -/
noncomputable def nrx : Fin 7 → ℝ := fun f => match f.val with
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | _ => 0
/-- 边长加权外法向 n̂|σ| y（E 面 0，N 面 1）。 -/
noncomputable def nry : Fin 7 → ℝ := fun f => match f.val with
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | _ => 1

/-- 面心/法向表与几何读法一致（锚点 + 面类型 ⇒ 面心、n̂|σ|）。 -/
theorem fgeom_table_ok (f : Fin 7) :
    fmxR f = fmx f + (if fkind f then 1 else 1/2) ∧
    fmyR f = fmy f + (if fkind f then 1/2 else 1) ∧
    nrx f = (if fkind f then 1 else 0) ∧
    nry f = (if fkind f then 0 else 1) := by
  fin_cases f <;> simp only [fmxR, fmyR, nrx, nry, fmx, fmy, fkind] <;> norm_num

/-- 5×5 面 stencil 槽位偏移：j = 5(di+2) + (dj+2)，di,dj ∈ [−2,2]（probe_min.py SLOTS 序）。 -/
def sdx (j : Fin 25) : ℤ := ((j.val / 5 : ℕ) : ℤ) - 2
def sdy (j : Fin 25) : ℤ := ((j.val % 5 : ℕ) : ℤ) - 2
/-- 槽位 j 的窗口胞坐标。 -/
def sx (f : Fin 7) (j : Fin 25) : ℤ := fmx f + sdx j
def sy (f : Fin 7) (j : Fin 25) : ℤ := fmy f + sdy j

/-- P₂ 基 p = (1,x,y,x²,xy,y²) 的 x 次数（行序 0..5）。 -/
def ma : Fin 6 → ℕ := fun i => match i.val with
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 1 | _ => 0
/-- P₂ 基的 y 次数。 -/
def mb : Fin 6 → ℕ := fun i => match i.val with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | _ => 2

/-- x^a 在 [m,m+1] 上的精确平均（a ≤ 2：1、m+1/2、m²+m+1/3）。 -/
noncomputable def ua (a : ℕ) (m : ℤ) : ℝ :=
  match a with
  | 0 => 1
  | 1 => (m : ℝ) + 1/2
  | 2 => (m : ℝ) ^ 2 + (m : ℝ) + 1/3
  | _ => 0
/-- x^a y^b 在胞 [x,x+1]×[y,y+1] 上的精确胞平均 = ua a x * ua b y（spec ū(p)|_{K'}）。 -/
noncomputable def ubar (x y : ℤ) (a b : ℕ) : ℝ := ua a x * ua b y

/-- ∂_x(x^a y^b)（a ≤ 2）。 -/
noncomputable def dpx (a b : ℕ) (x y : ℝ) : ℝ :=
  match a with
  | 0 => 0 | 1 => y ^ b | 2 => 2 * x * y ^ b | _ => 0
/-- ∂_y(x^a y^b)（b ≤ 2）。 -/
noncomputable def dpy (a b : ℕ) (x y : ℝ) : ℝ :=
  match b with
  | 0 => 0 | 1 => x ^ a | 2 => 2 * y * x ^ a | _ => 0

/-- 约束矩阵（spec 行 1–6 = P₂ 精确）：Mf f i j = ū_{slot j}(p_i)。 -/
noncomputable def Mf (f : Fin 7) (i : Fin 6) (j : Fin 25) : ℝ :=
  ubar (sx f j) (sy f j) (ma i) (mb i)
/-- 约束右端（Λ = I）：bf f i = −∫_σ ∇p_i·n ds = −∇p_i(mid)·n̂|σ|（P₂ 线性梯度中点精确）。 -/
noncomputable def bf (f : Fin 7) (i : Fin 6) : ℝ :=
  -(dpx (ma i) (mb i) (fmxR f) (fmyR f) * nrx f + dpy (ma i) (mb i) (fmxR f) (fmyR f) * nry f)
/-- W⁻¹ = diag winv；winv f j = dist(面心, 胞心)²（spec 权重 w = |K|/dist²，|K| = 1）。 -/
noncomputable def winv (f : Fin 7) (j : Fin 25) : ℝ :=
  (((sx f j : ℤ) : ℝ) + 1/2 - fmxR f) ^ 2 + (((sy f j : ℤ) : ℝ) + 1/2 - fmyR f) ^ 2

/-- KKT 乘子 λ（证书数据，ℚ；λ = (M W⁻¹ Mᵀ)⁻¹b 的精确解，sympy 精确核验 G λ = b）。 -/
noncomputable def lam : Fin 7 → Fin 6 → ℝ := fun f i => match f.val, i.val with
  | 0, 0 => 1917684/175660315 | 0, 1 => -47732/175660315 | 0, 2 => 28672/175660315
  | 0, 3 => -731618/175660315 | 0, 4 => 0 | 0, _ => -28672/175660315
  | 1, 0 => 1917684/175660315 | 1, 1 => 28672/175660315 | 1, 2 => -47732/175660315
  | 1, 3 => -28672/175660315 | 1, 4 => 0 | 1, _ => -731618/175660315
  | 2, 0 => 1138334/175660315 | 2, 1 => -1510968/175660315 | 2, 2 => 28672/175660315
  | 2, 3 => -731618/175660315 | 2, 4 => 0 | 2, _ => -28672/175660315
  | 3, 0 => 1138334/175660315 | 3, 1 => 28672/175660315 | 3, 2 => -1510968/175660315
  | 3, 3 => -28672/175660315 | 3, 4 => 0 | 3, _ => -731618/175660315
  | 4, 0 => 1233798/175660315 | 4, 1 => 1415504/175660315 | 4, 2 => 28672/175660315
  | 4, 3 => -731618/175660315 | 4, 4 => 0 | 4, _ => -28672/175660315
  | 5, 0 => 372068/35132063 | 5, 1 => 86016/175660315 | 5, 2 => -47732/175660315
  | 5, 3 => -28672/175660315 | 5, 4 => 0 | 5, _ => -731618/175660315
  | _, 0 => 216198/35132063 | _, 1 => 86016/175660315 | _, 2 => -1510968/175660315
  | _, 3 => -28672/175660315 | _, 4 => 0 | _, _ => -731618/175660315

/-- `Mᵀv`（矩阵-向量内积助手）。 -/
private noncomputable def mtv (M : Fin 6 → Fin 25 → ℝ) (v : Fin 6 → ℝ) (j : Fin 25) : ℝ :=
  ∑ k : Fin 6, M k j * v k

/-- **规则值**（spec 主公式 γ = W⁻¹Mᵀ(MW⁻¹Mᵀ)⁺b 的求值）：γ_f j = winv_f j · (Mᵀλ)_j。
`kkt_invariant` + `gam_is_rule_value` 证明它与 λ 的选取无关 = 规则的值。 -/
noncomputable def gam (f : Fin 7) (j : Fin 25) : ℝ :=
  winv f j * ∑ i : Fin 6, Mf f i j * lam f i

theorem gam_eq_winv_mtv (f : Fin 7) (j : Fin 25) :
    gam f j = winv f j * mtv (Mf f) (lam f) j := rfl

/-! ## 1. KKT 证书：G λ = b（⟺ M·γ = b，γ = W⁻¹Mᵀλ）——42 行逐行精确核验 -/

theorem kkt_f0_r0 : ∑ j : Fin 25, Mf 0 0 j * gam 0 j = bf 0 0 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f0_r1 : ∑ j : Fin 25, Mf 0 1 j * gam 0 j = bf 0 1 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f0_r2 : ∑ j : Fin 25, Mf 0 2 j * gam 0 j = bf 0 2 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f0_r3 : ∑ j : Fin 25, Mf 0 3 j * gam 0 j = bf 0 3 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f0_r4 : ∑ j : Fin 25, Mf 0 4 j * gam 0 j = bf 0 4 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f0_r5 : ∑ j : Fin 25, Mf 0 5 j * gam 0 j = bf 0 5 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f1_r0 : ∑ j : Fin 25, Mf 1 0 j * gam 1 j = bf 1 0 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f1_r1 : ∑ j : Fin 25, Mf 1 1 j * gam 1 j = bf 1 1 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f1_r2 : ∑ j : Fin 25, Mf 1 2 j * gam 1 j = bf 1 2 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f1_r3 : ∑ j : Fin 25, Mf 1 3 j * gam 1 j = bf 1 3 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f1_r4 : ∑ j : Fin 25, Mf 1 4 j * gam 1 j = bf 1 4 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f1_r5 : ∑ j : Fin 25, Mf 1 5 j * gam 1 j = bf 1 5 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f2_r0 : ∑ j : Fin 25, Mf 2 0 j * gam 2 j = bf 2 0 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f2_r1 : ∑ j : Fin 25, Mf 2 1 j * gam 2 j = bf 2 1 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f2_r2 : ∑ j : Fin 25, Mf 2 2 j * gam 2 j = bf 2 2 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f2_r3 : ∑ j : Fin 25, Mf 2 3 j * gam 2 j = bf 2 3 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f2_r4 : ∑ j : Fin 25, Mf 2 4 j * gam 2 j = bf 2 4 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f2_r5 : ∑ j : Fin 25, Mf 2 5 j * gam 2 j = bf 2 5 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f3_r0 : ∑ j : Fin 25, Mf 3 0 j * gam 3 j = bf 3 0 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f3_r1 : ∑ j : Fin 25, Mf 3 1 j * gam 3 j = bf 3 1 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f3_r2 : ∑ j : Fin 25, Mf 3 2 j * gam 3 j = bf 3 2 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f3_r3 : ∑ j : Fin 25, Mf 3 3 j * gam 3 j = bf 3 3 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f3_r4 : ∑ j : Fin 25, Mf 3 4 j * gam 3 j = bf 3 4 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f3_r5 : ∑ j : Fin 25, Mf 3 5 j * gam 3 j = bf 3 5 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f4_r0 : ∑ j : Fin 25, Mf 4 0 j * gam 4 j = bf 4 0 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f4_r1 : ∑ j : Fin 25, Mf 4 1 j * gam 4 j = bf 4 1 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f4_r2 : ∑ j : Fin 25, Mf 4 2 j * gam 4 j = bf 4 2 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f4_r3 : ∑ j : Fin 25, Mf 4 3 j * gam 4 j = bf 4 3 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f4_r4 : ∑ j : Fin 25, Mf 4 4 j * gam 4 j = bf 4 4 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f4_r5 : ∑ j : Fin 25, Mf 4 5 j * gam 4 j = bf 4 5 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f5_r0 : ∑ j : Fin 25, Mf 5 0 j * gam 5 j = bf 5 0 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f5_r1 : ∑ j : Fin 25, Mf 5 1 j * gam 5 j = bf 5 1 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f5_r2 : ∑ j : Fin 25, Mf 5 2 j * gam 5 j = bf 5 2 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f5_r3 : ∑ j : Fin 25, Mf 5 3 j * gam 5 j = bf 5 3 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f5_r4 : ∑ j : Fin 25, Mf 5 4 j * gam 5 j = bf 5 4 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f5_r5 : ∑ j : Fin 25, Mf 5 5 j * gam 5 j = bf 5 5 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f6_r0 : ∑ j : Fin 25, Mf 6 0 j * gam 6 j = bf 6 0 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f6_r1 : ∑ j : Fin 25, Mf 6 1 j * gam 6 j = bf 6 1 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f6_r2 : ∑ j : Fin 25, Mf 6 2 j * gam 6 j = bf 6 2 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f6_r3 : ∑ j : Fin 25, Mf 6 3 j * gam 6 j = bf 6 3 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f6_r4 : ∑ j : Fin 25, Mf 6 4 j * gam 6 j = bf 6 4 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]
theorem kkt_f6_r5 : ∑ j : Fin 25, Mf 6 5 j * gam 6 j = bf 6 5 := by
  norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
    sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]

/- **KKT 可行性汇总**：∀ f i，(M_f γ_f)_i = (b_f)_i（⟺ G λ = b，G = M W⁻¹ Mᵀ）。 -/
set_option maxHeartbeats 10000000 in
theorem kkt_feas (f : Fin 7) (i : Fin 6) : ∑ j : Fin 25, Mf f i j * gam f j = bf f i := by
  fin_cases f <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ, Mf, gam, winv, lam, bf, ubar, ua, dpx, dpy, ma, mb,
      sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR, nrx, nry]

/-! ## 2. 规则值良定（KKT 乘子不变性）：与 λ 选取无关 ⇒ gam = 伪逆公式的值 -/

theorem winv_pos (f : Fin 7) (j : Fin 25) : 0 < winv f j := by
  fin_cases f <;> fin_cases j <;>
    simp only [winv, sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR] <;> norm_num

/-- Mᵀ 乘子差分引理：mtv M lam j − mtv M lam' j = mtv M (lam − lam') j。 -/
theorem mtv_sub (M : Fin 6 → Fin 25 → ℝ) (lam lam' : Fin 6 → ℝ) (j : Fin 25) :
    mtv M lam j - mtv M lam' j = mtv M (fun k => lam k - lam' k) j := by
  simp only [mtv]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **KKT 乘子不变性**：凡使 W⁻¹Mᵀλ 可行（M·γ = b）的 λ 都给出同一 γ。
故 γ 是规则的良定值；spec 伪逆公式 W⁻¹Mᵀ(MW⁻¹Mᵀ)⁺b 是其一（G⁺b 在相容系统上
满足 Gx = b，标准 Moore–Penrose 性质），同值。 -/
theorem kkt_invariant {M : Fin 6 → Fin 25 → ℝ} {winv : Fin 25 → ℝ}
    (hpos : ∀ j : Fin 25, 0 < winv j) {b : Fin 6 → ℝ} {lam lam' : Fin 6 → ℝ}
    (h : ∀ i : Fin 6, ∑ j : Fin 25, M i j * (winv j * mtv M lam j) = b i)
    (h' : ∀ i : Fin 6, ∑ j : Fin 25, M i j * (winv j * mtv M lam' j) = b i) :
    ∀ j : Fin 25, winv j * mtv M lam j = winv j * mtv M lam' j := by
  have hM : ∀ i : Fin 6,
      ∑ j : Fin 25, M i j * (winv j * mtv M (fun k => lam k - lam' k) j) = 0 := by
    intro i
    have hi : (∑ j : Fin 25, M i j * (winv j * mtv M lam j))
        - (∑ j : Fin 25, M i j * (winv j * mtv M lam' j)) = 0 := by
      rw [h i, h' i]
      exact sub_self _
    rw [← Finset.sum_sub_distrib] at hi
    have hterm : ∀ j : Fin 25,
        M i j * (winv j * mtv M lam j) - M i j * (winv j * mtv M lam' j)
          = M i j * (winv j * (mtv M lam j - mtv M lam' j)) := fun j => by ring
    have hs : (∑ j : Fin 25,
        (M i j * (winv j * mtv M lam j) - M i j * (winv j * mtv M lam' j)))
        = ∑ j : Fin 25, M i j * (winv j * mtv M (fun k => lam k - lam' k) j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm j, mtv_sub]
    rw [hs] at hi
    exact hi
  have hkey : ∑ j : Fin 25, winv j * (mtv M (fun k => lam k - lam' k) j) ^ 2 = 0 := by
    have hmu : ∀ i : Fin 6,
        ∑ j : Fin 25, M i j * (winv j * ∑ k : Fin 6, M k j * (lam k - lam' k)) = 0 := by
      intro i
      simpa only [mtv] using hM i
    have hfac : ∀ k : Fin 6,
        (∑ j : Fin 25, (M k j * (lam k - lam' k))
            * (winv j * ∑ k' : Fin 6, M k' j * (lam k' - lam' k')))
        = (lam k - lam' k) * ∑ j : Fin 25, M k j
            * (winv j * ∑ k' : Fin 6, M k' j * (lam k' - lam' k')) := by
      intro k
      have hstep : (∑ j : Fin 25, (M k j * (lam k - lam' k))
            * (winv j * ∑ k' : Fin 6, M k' j * (lam k' - lam' k')))
          = ∑ j : Fin 25, (lam k - lam' k)
            * (M k j * (winv j * ∑ k' : Fin 6, M k' j * (lam k' - lam' k'))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hstep, ← Finset.mul_sum]
    have hfinal : (∑ j : Fin 25, ∑ k : Fin 6, (M k j * (lam k - lam' k))
          * (winv j * ∑ k' : Fin 6, M k' j * (lam k' - lam' k'))) = 0 := by
      have hsum : (∑ k : Fin 6, ∑ j : Fin 25, (M k j * (lam k - lam' k))
            * (winv j * ∑ k' : Fin 6, M k' j * (lam k' - lam' k')))
          = ∑ k : Fin 6, (lam k - lam' k) * ∑ j : Fin 25, M k j
              * (winv j * ∑ k' : Fin 6, M k' j * (lam k' - lam' k')) :=
        Finset.sum_congr rfl fun k _ => hfac k
      rw [Finset.sum_comm, hsum]
      exact Finset.sum_eq_zero fun k _ => by rw [hmu k, mul_zero]
    have h1 : (∑ j : Fin 25, mtv M (fun k => lam k - lam' k) j
          * (winv j * mtv M (fun k => lam k - lam' k) j))
        = ∑ j : Fin 25, ∑ k : Fin 6, (M k j * (lam k - lam' k))
          * (winv j * ∑ k' : Fin 6, M k' j * (lam k' - lam' k')) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mtv]
      exact Finset.sum_mul _ _ _
    have h2 : (∑ j : Fin 25, mtv M (fun k => lam k - lam' k) j
          * (winv j * mtv M (fun k => lam k - lam' k) j))
        = ∑ j : Fin 25, winv j * (mtv M (fun k => lam k - lam' k) j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [← h2, h1, hfinal]
  have hterm0 : ∀ j : Fin 25, winv j * (mtv M (fun k => lam k - lam' k) j) ^ 2 = 0 := by
    intro j
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (le_of_lt (hpos j)) (sq_nonneg _))).mp hkey j (Finset.mem_univ j)
  have hz : ∀ j : Fin 25, mtv M (fun k => lam k - lam' k) j = 0 := by
    intro j
    have hne : winv j ≠ 0 := ne_of_gt (hpos j)
    have hsq : (mtv M (fun k => lam k - lam' k) j) ^ 2 = 0 :=
      Or.resolve_left (mul_eq_zero.mp (hterm0 j)) hne
    exact sq_eq_zero_iff.mp hsq
  intro j
  have hfin : mtv M lam j = mtv M lam' j := by
    have := hz j
    rw [← mtv_sub] at this
    exact sub_eq_zero.mp this
  rw [hfin]
/-- **规则值**：任何使 W⁻¹Mᵀλ′ 可行的 λ′ 与证书 λ 给出同一 γ（= 规则值）。 -/
theorem gam_is_rule_value (f : Fin 7) (lam' : Fin 6 → ℝ)
    (h' : ∀ i : Fin 6, ∑ j : Fin 25, Mf f i j * (winv f j * mtv (Mf f) lam' j) = bf f i) :
    ∀ j : Fin 25, winv f j * mtv (Mf f) lam' j = gam f j := by
  intro j
  have h : ∀ i : Fin 6, ∑ j : Fin 25, Mf f i j * (winv f j * mtv (Mf f) (lam f) j) = bf f i := by
    intro i
    show ∑ j : Fin 25, Mf f i j * gam f j = bf f i
    exact kkt_feas f i
  have hi := kkt_invariant (M := Mf f) (winv := winv f) (fun j => winv_pos f j)
    (b := fun i => bf f i) (lam := lam f) (lam' := lam') h h' j
  rw [gam_eq_winv_mtv]
  exact hi.symm

/-! ## 3. 装配、能量与 P1 结构（契约 z/G_h/φ/r/D_h 的 Fin 2/Fin 7 实例） -/

/-- 面关联符号 ε_{Kσ}（K = 0 为 (0,0)、K = 1 为 (1,0)；ε = +1 own、−1 nei）。 -/
noncomputable def epsT : Fin 2 → Fin 7 → ℝ := fun K s => match K.val, s.val with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1 | 0, _ => 0
  | 1, 0 => -1 | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => -1 | _, _ => 0

/-- 胞 (0,0) 在各面 5×5 窗口中的槽位（= 5(2−m)+（2−n)）。 -/
def slot00 : Fin 7 → Fin 25 := fun f => match f.val with
  | 0 => 12 | 1 => 12 | 2 => 17 | 3 => 13 | 4 => 7 | 5 => 7 | _ => 8
/-- 胞 (1,0) 在各面窗口中的槽位（= 5(3−m)+(2−n)）。 -/
def slot10 : Fin 7 → Fin 25 := fun f => match f.val with
  | 0 => 17 | 1 => 17 | 2 => 22 | 3 => 18 | 4 => 12 | 5 => 12 | _ => 13

/-- 槽位表与几何公式一致（SLOTS 序 j = 5(di+2)+(dj+2)）。 -/
theorem slot_table_ok (f : Fin 7) :
    ((slot00 f).val : ℤ) = (2 - fmx f) * 5 + (2 - fmy f) ∧
    ((slot10 f).val : ℤ) = (3 - fmx f) * 5 + (2 - fmy f) := by
  fin_cases f <;> simp only [slot00, slot10, fmx, fmy] <;> norm_num

/-- γ 在胞 K′ 处的读出（两胞皆在全部 7 面窗口内，`slot_table_ok` 为证）。 -/
noncomputable def gamOf (f : Fin 7) (K' : Fin 2) : ℝ :=
  gam f (match K'.val with | 0 => slot00 f | _ => slot10 f)

/-- **装配矩阵**（spec 主公式）：A_{KK′} = Σ_σ ε_{Kσ}γ_{K′}(σ)。 -/
noncomputable def Amat (K K' : Fin 2) : ℝ := ∑ s : Fin 7, epsT K s * gamOf s K'

/-- 显式构造的面通量（spec fluxRule）：F̂_σ(ū) = Σ_{K′} γ_{K′}(σ)ū_{K′}。 -/
noncomputable def fhat (u : Fin 2 → ℝ) : Fin 7 → ℝ :=
  fun s => ∑ K' : Fin 2, gamOf s K' * u K'
/-- incidence 转置 (D_hᵀ g)_K = Σ_σ ε_{Kσ}g_σ。 -/
noncomputable def DT (g : Fin 7 → ℝ) : Fin 2 → ℝ := fun K => ∑ s : Fin 7, epsT K s * g s
/-- 装配残差 r^rule = A ū = Σ_{σ∈∂K} ε_{Kσ}F̂_σ。 -/
noncomputable def rvec (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun K => ∑ K' : Fin 2, Amat K K' * u K'

/-- **P1 结构恒等式（绿）**：r^rule = D_hᵀ F̂_rule —— 装配结构本身；证反非恒红。 -/
theorem p1_structure (u : Fin 2 → ℝ) : rvec u = DT (fhat u) := by
  funext K
  simp only [rvec, DT, fhat]
  have h1 : (∑ K' : Fin 2, Amat K K' * u K')
      = ∑ K' : Fin 2, ∑ s : Fin 7, epsT K s * gamOf s K' * u K' := by
    refine Finset.sum_congr rfl fun K' _ => ?_
    show (∑ s : Fin 7, epsT K s * gamOf s K') * u K'
      = ∑ s : Fin 7, (epsT K s * gamOf s K') * u K'
    exact Finset.sum_mul _ _ _
  have h2 : (∑ K' : Fin 2, ∑ s : Fin 7, epsT K s * gamOf s K' * u K')
      = ∑ s : Fin 7, ∑ K' : Fin 2, epsT K s * gamOf s K' * u K' := Finset.sum_comm
  have h3 : (∑ s : Fin 7, ∑ K' : Fin 2, epsT K s * gamOf s K' * u K')
      = ∑ s : Fin 7, epsT K s * ∑ K' : Fin 2, gamOf s K' * u K' :=
    Finset.sum_congr rfl fun s _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K' _ => mul_assoc ..
  rw [h1, h2, h3]

/-- 能量 E = ½ūᵀAū（spec：对称即势）。 -/
noncomputable def Eu (u : Fin 2 → ℝ) : ℝ :=
  (2:ℝ)⁻¹ * ∑ K : Fin 2, u K * ∑ K' : Fin 2, Amat K K' * u K'
/-- r = ∇_u E 的一阶展开刻画（独立定义，不预设分解；余项恰是 E(w)）。 -/
def IsGradE (u r : Fin 2 → ℝ) : Prop :=
  ∀ w : Fin 2 → ℝ, Eu (u + w) = Eu u + ∑ K : Fin 2, r K * w K + Eu w

/-- 单位基向量 e₀ = e_{(0,0)}、e₁ = e_{(1,0)}。 -/
noncomputable def e0 : Fin 2 → ℝ := fun K => if K.val = 0 then 1 else 0
noncomputable def e1 : Fin 2 → ℝ := fun K => if K.val = 1 then 1 else 0

/-! ## 4. 死点计算（ℚ 精确，与 verdict-num.json 逐位一致） -/

theorem A00 : Amat 0 0 = 755484/175660315 := by
  norm_num [Fin.sum_univ_succ, Amat, gamOf, gam, winv, Mf, lam, ubar, ua, ma, mb,
    slot00, slot10, epsT, sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR]
theorem A01 : Amat 0 1 = 8293157/175660315 := by
  norm_num [Fin.sum_univ_succ, Amat, gamOf, gam, winv, Mf, lam, ubar, ua, ma, mb,
    slot00, slot10, epsT, sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR]
set_option maxHeartbeats 800000 in
theorem A10 : Amat 1 0 = 1061111/35132063 := by
  norm_num [Fin.sum_univ_succ, Amat, gamOf, gam, winv, Mf, lam, ubar, ua, ma, mb,
    slot00, slot10, epsT, sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR]
set_option maxHeartbeats 800000 in
theorem A11 : Amat 1 1 = 755484/175660315 := by
  norm_num [Fin.sum_univ_succ, Amat, gamOf, gam, winv, Mf, lam, ubar, ua, ma, mb,
    slot00, slot10, epsT, sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR]

/-- **死点数值**：A(K,K′) − A(K′,K) = 2987602/175660315（verdict G1-F2-symmetry-cartesian-control）。 -/
theorem fe2_D_value : Amat 0 1 - Amat 1 0 = 2987602/175660315 := by
  rw [A01, A10]
  norm_num

theorem fe2_D_ne_zero : Amat 0 1 - Amat 1 0 ≠ 0 := by
  rw [fe2_D_value]
  norm_num

theorem eu_e0 : Eu e0 = (2:ℝ)⁻¹ * Amat 0 0 := by
  simp only [Eu, e0, Fin.sum_univ_succ]
  norm_num
theorem eu_e1 : Eu e1 = (2:ℝ)⁻¹ * Amat 1 1 := by
  simp only [Eu, e1, Fin.sum_univ_succ]
  norm_num
theorem eu_e1_add_e0 : Eu (e1 + e0) = (2:ℝ)⁻¹ * ((Amat 0 0 + Amat 0 1) + (Amat 1 0 + Amat 1 1)) := by
  simp only [Eu, e1, e0, Pi.add_apply, Fin.sum_univ_succ]
  norm_num

theorem dtfhat_e1_dot_e0 : (∑ K : Fin 2, DT (fhat e1) K * e0 K) = Amat 0 1 := by
  rw [← p1_structure]
  simp only [rvec, e1, e0, Fin.sum_univ_succ]
  norm_num

/-- **梯度缺口**：一阶展开 E(u+w) = E u + 〈r^rule, w〉 + E w 对 u = e₁、w = e₀ 失败，
缺口 = ½(A₁₀ − A₀₁) = −1493801/175660315 ≠ 0。 -/
theorem fe2_grad_gap :
    Eu (e1 + e0) ≠ Eu e1 + (∑ K : Fin 2, DT (fhat e1) K * e0 K) + Eu e0 := by
  rw [eu_e1_add_e0, eu_e1, eu_e0, dtfhat_e1_dot_e0, A00, A01, A10, A11]
  norm_num

/-! ## 5. 主反例定理（P1 与 F2 死；track-2 锚点死） -/

/-- **主反例①（P1 死，任务口径 `fe-2_p1_false`）**：候选自身通量规则 F̂_rule
不是其自身能量 E = ½ūᵀAū 的梯度分解——「显式构造 F̂ 并证 r = D_hᵀ F̂（r = ∇_u E）」
对候选自身 F̂_rule 不成立。witness：u = e_{(1,0)}、w = e_{(0,0)}。
（结构恒等式 r^rule = D_hᵀ F̂_rule 仍成立见 `fe2_p1_structure_ok`；死的是「= ∇_u E」腿。） -/
theorem fe2_p1_false : ¬ ∀ u : Fin 2 → ℝ, IsGradE u (DT (fhat u)) := by
  intro h
  exact fe2_grad_gap (h e1 e0)

/-- 任务口径别名（Lean 标识符不含连字符）。 -/
theorem fe2_p1_face_decomp_false : ¬ ∀ u : Fin 2 → ℝ, IsGradE u (DT (fhat u)) :=
  fe2_p1_false

/-- **主反例②（F2 死）**：min-norm 规则化截面在对称 Cartesian 几何上 A ≠ Aᵀ。
（verdict G1-F2-symmetry-cartesian-control；承重约束「对称即势」的前提不成立。） -/
theorem fe2_f2_false : ¬ ∀ K K' : Fin 2, Amat K K' = Amat K' K := by
  intro h
  have h01 := h 0 1
  rw [A01, A10] at h01
  norm_num at h01

/-- 两点通量判据：γ⁰ 只在面两侧胞两槽位非零（经典 TPFA 锚点）。 -/
def IsTwoPoint (g : Fin 7 → Fin 25 → ℝ) : Prop :=
  ∀ f : Fin 7, ∀ j : Fin 25,
    j.val ≠ (slot00 f).val → j.val ≠ (slot10 f).val → g f j = 0

theorem gam_0_0 : gam 0 0 = 1765706/175660315 := by
  simp only [gam, winv, Mf, lam, ubar, ua, ma, mb, sx, sy, sdx, sdy, fmx, fmy, fmxR, fmyR,
    Fin.sum_univ_succ]
  norm_num

/-- **主反例③（track-2 锚点死）**：Cartesian 上 γ⁰ 不是「经典两点通量、非零元 2 个」——
min-norm 截面 25/25 满支撑（slot 0 = 窗口角胞 (−2,−2) 系数 1765706/175660315 ≠ 0），
spec 两轨（min-norm 公式 vs 两点通量锚点）不自洽。 -/
theorem fe2_track2_false : ¬ IsTwoPoint gam := by
  intro h
  have h0 : gam 0 0 = 0 :=
    h 0 0 (by norm_num [slot00, slot10]) (by norm_num [slot00, slot10])
  rw [gam_0_0] at h0
  norm_num at h0

/-! ## 6. 绿灯正对照（证反非恒红：结构恒等式与守恒照常成立） -/

/-- 绿灯①：P1 结构恒等式 r^rule = D_hᵀ F̂_rule 成立（面局部单值、两端反号由 ε 表保证）。 -/
theorem fe2_p1_structure_ok (u : Fin 2 → ℝ) : rvec u = DT (fhat u) := p1_structure u

/-- p≡1 约束行：M 行 0 全 1。 -/
theorem mf_row0 (f : Fin 7) (j : Fin 25) : Mf f 0 j = 1 := by
  simp only [Mf, ubar, ua, ma, mb]
  norm_num
/-- p≡1 右端为 0（∇1 = 0）。 -/
theorem bf_row0 (f : Fin 7) : bf f 0 = 0 := by
  simp only [bf, dpx, dpy, ma, mb]
  norm_num

/-- 绿灯②：逐面守恒 Σ_{K′} γ_{K′}(σ) = 0（spec 守恒行 p≡1 兑现）。 -/
theorem fe2_conservation (f : Fin 7) : ∑ j : Fin 25, gam f j = 0 := by
  have h := kkt_feas f 0
  rw [bf_row0] at h
  have hs : (∑ j : Fin 25, Mf f 0 j * gam f j) = ∑ j : Fin 25, gam f j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mf_row0 f j]
    ring
  rw [hs] at h
  exact h

end Fe2Refute

/-! ## 7. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]，无 sorryAx） -/

#print axioms Fe2Refute.fgeom_table_ok
#print axioms Fe2Refute.kkt_f0_r0
#print axioms Fe2Refute.kkt_feas
#print axioms Fe2Refute.winv_pos
#print axioms Fe2Refute.mtv_sub
#print axioms Fe2Refute.kkt_invariant
#print axioms Fe2Refute.gam_is_rule_value
#print axioms Fe2Refute.p1_structure
#print axioms Fe2Refute.slot_table_ok
#print axioms Fe2Refute.A00
#print axioms Fe2Refute.A01
#print axioms Fe2Refute.A10
#print axioms Fe2Refute.A11
#print axioms Fe2Refute.fe2_D_value
#print axioms Fe2Refute.fe2_D_ne_zero
#print axioms Fe2Refute.fe2_grad_gap
#print axioms Fe2Refute.fe2_p1_false
#print axioms Fe2Refute.fe2_p1_face_decomp_false
#print axioms Fe2Refute.fe2_f2_false
#print axioms Fe2Refute.gam_0_0
#print axioms Fe2Refute.fe2_track2_false
#print axioms Fe2Refute.fe2_p1_structure_ok
#print axioms Fe2Refute.fe2_conservation

/-! ## 8. 验证记录（证反交付时实测）

- 构建：`lake env lean probe/energy/fe-2/refute.lean` **exit 0**（Mathlib v4.35.0，0 error）。
- 公理审计：23 条 `#print axioms` 全部仅 `[propext, Classical.choice, Quot.sound]`，无 sorryAx。
- 占位符扫描：无（0 sorry/admit/custom axiom/opaque）。
- 数值一致性：A 装配四元 (A00,A01,A10,A11)、D = 2987602/175660315、gam 0 0 = 1765706/175660315
  与 `refute_cert.py`/`refute_cert.json`（sympy 精确有理，probe_min.py 逐字语义）输出逐位一致。
- 变异测试（双向可红）：M1 lam(0,0)：1917684/175660315 → 1917685/175660315（`refute_mut.lean`）
  ⇒ `kkt_f0_r0` 变红（norm_num 判等为假、留 `⊢ False`，指对位置=λ 表数据点）。
- 工具坑记账：①`∑ j : Fin 25, A − B` 解析为 `(∑ j, A) − B`——带 +/− 的求积项必须加括号；
  ②大展开 `simp only` 心跳爆炸，改用 `norm_num [Fin.sum_univ_succ, …]` 一气评估；
  ③`kkt_feas` 42 例批量评估需 `set_option maxHeartbeats 10000000`；
  ④docstring 不可置于 `set_option … in` 命令之前（报 expected 'lemma'）；
  ⑤`exact`/`rw` 对重定义等价式代价高（whnf 穿透 150 项和式），能数值评估就不用 defeq 派发。
-/
