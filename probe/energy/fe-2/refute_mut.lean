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
  | 0, 0 => 1917685/175660315 | 0, 1 => -47732/175660315 | 0, 2 => 28672/175660315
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
