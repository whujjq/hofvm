import Mathlib

/-!
# probe/energy/anq-1/refute.lean —— anq-1 候选的机器可查反例（P3 一致性门 + P4 k≥3 族门）

候选规格 `probe/energy/anq-1/spec.md`；数值裁决 `verdict-num.json`（status=partial，
红灯 F2-flux-exact-Q2-interior / consistency-residual-interior / F6-Q3-energy-exact-literal 等）。
本文件把两条红灯**升格为 ℚ/ℝ 精确反例**（零浮点、0 sorry）。

契约口径（全程一致）：z = G_h u；φ = ∂E/∂z；r = ∇_u E = G_h^T φ；P1: r = D_h^T F̂，F̂ := −φ。
spec 主显示 E = Σ_K 𝔊_K[(∇R_K u)^T Λ (∇R_K u)] 与 E = ½ z^T W z 差 2（verdict 已录
`spec-E-display-factor2` 记账瑕疵）；采纳一致口径 **E := ½ z^T W z = ½ Σ_K 𝔊_K** 后
W/φ/F̂/r/残差全链与 1D 锚（F̂ = −p'、F̂ᴿ−F̂ᴸ = −∫div）逐位自洽——下文 `calib_x2`
即该口径的机器校准（好单项式 p=x² 残差精确），口径由校准钉死，非实例凑数。

## 反例一（最小 patch，显式数据，ℚ）——P3 死（F2 通量精确 + consistency-4 残差精确）

* 网格：单位 Cartesian（h=1），数据取自 ℤ² 胞心网格；实际只触及 **5×5 数据窗**（K±2）。
* 制造解 `p = x²y² ∈ Q₂`（spec 多项式空间主张内），数据 `u = p̄`（胞平均，ℚ 精确）。
* 系数 `Λ = [[2,1],[1,3]] ≻ 0`（a=2>0，ac−b²=5>0；混合块 b=1≠0，正打候选主战场）。
* **胞 K = (0,0)**：格式残差 `r_K = ∇_u E = 5/6`，而 consistency-4 右端
  `−∫_K div(Λ∇p) = −5/6`——缺陷 **5/3，连符号都反**（逐胞常数缺陷，全平面同值）。
* 等价地（F2 + P1）：精确通量的离散散度 `(D_h^T F̂_exact)_K = −5/6`（`dDivFexact_00`，
  离散散度定理在此逐位成立）≠ `r_K`。故**不存在**任何面通量 F̂ 既能分解残差（P1，
  候选已证 `p1_r_eq_DhT_fhat` / `p1_cell_balance`）又等于精确通量 `−∫_σ Λ∇p·n`（F2）——
  F2 在其声明适用域（Q₂、常数全张量 Λ、Cartesian、ℚ）内**为假**。

数值对应：探针 `F2-flux-exact-Q2-interior` 的 (1,2)/(2,2) 逐单项式缺口与
`consistency-residual-interior` 同源；本反例取 (2,2) 的平直网格（无边界/无周期缠绕）
最小实例。缺陷 5/3 与 probe.py 自己的精确 W/G 装配在 11×11 内部胞的复算逐位一致。
Λ=(1,0,1)（各向同性、混合块为零）同款反例亦成立（缺陷 2/3）——死点不依赖 b，
连 seed-1 的 λ_xy=0 子情形也一起杀掉"通量级 Q₂"主张。

**机理**：`F̂ = −φ = −(W z)` 只是**能量二次型对面跳跃 z 的导数**，spec 把它当作
面通量 `∫_σ Λ∇p·n` 是无根据的跳跃——能量精确（F1 绿，rank-1 张成）只约束 z 空间
上的二次型，不约束其导数取成物理通量。1D 锚成立（`p3_flux_exact`）靠单方向结构；
2D 张量合成破坏该巧合：Q₂∖P₂ 顶阶单项式 x²y² 的 (R_x)²/R_xR_y 项把面导数与体积分
混在一起，残差偏离恒为 5/3。

## 反例二——P4 k≥3 族死（F6 字面族规则：k 点 Gauss / 矩 deg ≤ 2k−2）

k=3 字面族规则以 3 点 Gauss–Legendre（精确 deg ≤ 5）供矩；但 `p = xy³ ∈ Q₃` 的能量含
`∫∫(p_x)² = ∫∫ y⁶`（deg 6）。**3 点 Gauss 对 t⁶ 欠阶**：`gauss3 6 = 3/1600 ≠ 1/448 = ∫t⁶`，
Q₃ 能量缺陷恰 **−1/2800**（与探针 `F6-Q3-energy-exact-literal` max|err|=1/2800 逐位
一致）。字面规则另一半（"矩精确 deg ≤ 2k−2 = 4"）连 deg-6 矩都无法表示，不足以救。
⇒ "k≥3 同一构造规则逐级上推"为假；k≥3 需把求积提到 deg ≥ 2k（或逐胞精确矩）另立候选。

## 实现与公理纪律（规则 8）

被 `∑` 记法的有限和一律写成显式三项链 `sumI`/`sumN`（与 spec 的 `o ∈ {-1,0,1}`、
`m ∈ range 3` 逐字同义），值等式由 `norm_num` 反射闭合（本工具链 kernel 对 `Rat`
算子不可归约，`decide`/`rfl` 对 ℚ 算术无效——故全链走 `norm_num`，仍是 kernel 检证的证明项）。
0 sorry / 0 admit / 0 自定义 axiom；文末 `#print axioms` 仅 `[propext, Classical.choice,
Quot.sound]`；变异测试记录见文件末节（三次变异均 KILLED，反例有判别力）。
主定理名用引号名（Lean 标识符不容连字符）：`«anq-1_p3_false»` 等。
-/

namespace Anq1.Refute

/-! ## 1. spec 主定义的逐字 ℚ 实现（h=1；被积矩、反平均映射、逐胞能量、残差） -/

/-- 显式三项和 `Σ_{o ∈ {-1,0,1}} f o`（spec 窗口偏移集；`∑` 记法的逐字展开）。 -/
def sumI (f : ℤ → ℚ) : ℚ := f (-1) + f 0 + f 1

/-- 显式三项和 `Σ_{m ∈ {0,1,2}} f m`（spec `m ≤ k` 指标集，k=2）。 -/
def sumN (f : ℕ → ℚ) : ℚ := f 0 + f 1 + f 2

/-- 逐胞矩 `∫_{-1/2}^{1/2} t^p dt`（h=1 的 spec 矩公式 `h^{2i+1}/(4^i(2i+1))`，奇次为零）。 -/
def mom (p : ℕ) : ℚ := if p % 2 = 1 then 0 else 1 / (2 ^ p * (p + 1))

/-- `x^m` 在以 `i ∈ ℤ` 为中心、宽 1 的胞上的平均（精确 ℚ）。 -/
def avgMono (m : ℕ) (i : ℤ) : ℚ :=
  ((2 * (i:ℚ) + 1) ^ (m + 1) - (2 * (i:ℚ) - 1) ^ (m + 1)) / (2 ^ (m + 1) * (m + 1))

/-- 1D 反平均映射（spec：`a_0 = ū − δ²ū/24`、`a_1 = (ū₊−ū₋)/(2h)`、`a_2 = δ²ū/(2h²)`，
h=1 的窗口行 `Xinv[m][o]`，`o ∈ {-1,0,1}` 为窗口胞偏移）。 -/
def xinv (m : ℕ) (o : ℤ) : ℚ :=
  if m = 0 then (if o = -1 ∨ o = 1 then -1 / 24 else if o = 0 then 13 / 12 else 0)
  else if m = 1 then (if o = -1 then -1 / 2 else if o = 1 then 1 / 2 else 0)
  else if m = 2 then (if o = -1 ∨ o = 1 then 1 / 2 else if o = 0 then -1 else 0)
  else 0

/-- 张量 Q₂ 重构系数 `c_{mn}` 于胞 `(i,j)`：逐向 1D 反平均映射的张量积组合
`c_{mn} = Σ_{o1,o2} Xinv[m][o1] Xinv[n][o2] ū(i+o1, j+o2)`。 -/
def ccoef (u : ℤ → ℤ → ℚ) (m n : ℕ) (i j : ℤ) : ℚ :=
  sumI fun o1 => sumI fun o2 => xinv m o1 * xinv n o2 * u (i + o1) (j + o2)

/-- 逐胞能量被积系数（Λ=(a,b,c)，含混合块 b 的两交叉项）：
`∫∫(∇R)^TΛ(∇R)` 展开中 `c_{mn} c_{m' n'}` 的系数，矩按 `mom`。 -/
def ecoef (a b c : ℚ) (m n m' n' : ℕ) : ℚ :=
    (if 1 ≤ m ∧ 1 ≤ m' then a * m * m' * mom (m + m' - 2) * mom (n + n') else 0)
  + (if 1 ≤ m ∧ 1 ≤ n' then b * m * n' * mom (m + m' - 1) * mom (n + n' - 1) else 0)
  + (if 1 ≤ m' ∧ 1 ≤ n then b * m' * n * mom (m + m' - 1) * mom (n + n' - 1) else 0)
  + (if 1 ≤ n ∧ 1 ≤ n' then c * n * n' * mom (m + m') * mom (n + n' - 2) else 0)

/-- 逐胞能量积分 `𝔊_K[(∇R_K u)^TΛ(∇R_K u)]`（窗口 3×3，bi-deg ≤ (4,4) 矩精确）。 -/
def ecell (a b c : ℚ) (u : ℤ → ℤ → ℚ) (i j : ℤ) : ℚ :=
  sumN fun m => sumN fun n => sumN fun m' => sumN fun n' =>
    ecoef a b c m n m' n' * ccoef u m n i j * ccoef u m' n' i j

/-- 格式残差 `r = ∇_u E` 于胞 `(ki,kj)`（一致口径 `E := ½ Σ_L 𝔊_L = ½ z^T W z`）：
只涉 3×3 邻胞窗口，`∂c_{mn}(L)/∂ū(ki,kj) = Xinv[m][o1] Xinv[n][o2]`，`o = K−L`。 -/
def rAt (a b c : ℚ) (u : ℤ → ℤ → ℚ) (ki kj : ℤ) : ℚ :=
  (1 / 2) * sumI fun l1 => sumI fun l2 =>
    sumN fun m => sumN fun n => sumN fun m' => sumN fun n' =>
      ecoef a b c m n m' n' *
        (ccoef u m n (ki - l1) (kj - l2) * xinv m' l1 * xinv n' l2
          + ccoef u m' n' (ki - l1) (kj - l2) * xinv m l1 * xinv n l2)

/-! ## 2. 制造数据与两端（显式，ℚ） -/

/-- 制造解 `p = x²y² ∈ Q₂` 的胞平均数据 `u(i,j) = (i²+1/12)(j²+1/12)`（由 `avgMono` 定义）。 -/
def u22 (i j : ℤ) : ℚ := avgMono 2 i * avgMono 2 j

/-- 校准制造解 `p = x²` 的胞平均数据（好单项式：探针 7 个通量精确单项式之一）。 -/
def u20 (i j : ℤ) : ℚ := avgMono 2 i * avgMono 0 j

/-- `p = x²y²` 的右端 `−∫_K div(Λ∇p)`（div = 2a y² + 8b xy + 2c x² 的逐胞精确积分）。 -/
def negDivInt22 (a b c : ℚ) (i j : ℤ) : ℚ :=
  -(2 * a * avgMono 2 j + 8 * b * avgMono 1 i * avgMono 1 j + 2 * c * avgMono 2 i)

/-- `p = x²` 的右端 `−∫_K div(Λ∇p) = −2a`（div = 2a 常数）。 -/
def negDivInt20 (a _b _c : ℚ) (i j : ℤ) : ℚ := -(2 * a * avgMono 0 i * avgMono 0 j)

/-- 精确通量（F2 右端，`p = x²y²`）：x 面 `(i+1/2,j)` 的 `−∫_σ Λ∇p·n`（n = +x）。 -/
def fexactX (a b _c : ℚ) (i j : ℤ) : ℚ :=
  -(a * (2 * (i:ℚ) + 1) * avgMono 2 j + b * (2 * (i:ℚ) + 1) ^ 2 * (j:ℚ) / 2)

/-- 精确通量：y 面 `(i,j+1/2)` 的 `−∫_σ Λ∇p·n`（n = +y）。 -/
def fexactY (_a b c : ℚ) (i j : ℤ) : ℚ :=
  -(b * (2 * (j:ℚ) + 1) ^ 2 * (i:ℚ) / 2 + c * (2 * (j:ℚ) + 1) * avgMono 2 i)

/-- 精确通量的离散散度 `(D_h^T F̂_exact)_K`：出面 `+F̂`、入面 `−F̂`（p1_cell_balance 同款）。 -/
def dDivFexact (a b c : ℚ) (i j : ℤ) : ℚ :=
  fexactX a b c i j - fexactX a b c (i - 1) j + fexactY a b c i j - fexactY a b c i (j - 1)

/-! ## 3. 口径校准（好单项式 p=x²：残差精确——钉死 ½ 定标，反例非口径伪影） -/

/-- 校准：`p = x²`（Q₂ 单项式）在 Λ=(2,1,3) 下 `r = −∫div` 逐位成立（两侧均 = −4 = −2a）。
7 个通量精确单项式（含全 P₂）同款精确（探针 oracle 诊断 1e-13）；坏单项式偏差不来自定标。 -/
theorem calib_x2 : rAt 2 1 3 u20 0 0 = negDivInt20 2 1 3 0 0 := by
  norm_num [rAt, sumI, sumN, ecell, ccoef, ecoef, xinv, mom, avgMono, u20, negDivInt20]

/-! ## 4. 反例一：P3 死（残差精确 + F2 通量精确同时被证否） -/

/-- 格式残差值：`p = x²y²`、Λ=(2,1,3)、胞 (0,0) ⇒ `r = 5/6`。 -/
theorem rAt_00 : rAt 2 1 3 u22 0 0 = 5 / 6 := by
  norm_num [rAt, sumI, sumN, ecell, ccoef, ecoef, xinv, mom, avgMono, u22]

/-- 一致性-4 右端值：`−∫_{(0,0)} div(Λ∇p) = −5/6`。 -/
theorem negDivInt22_00 : negDivInt22 2 1 3 0 0 = -5 / 6 := by
  norm_num [negDivInt22, avgMono]

/-- 精确通量的离散散度值：`(D_h^T F̂_exact)_{(0,0)} = −5/6`（离散散度定理在此逐位成立；
面值：F̂ˣ(0,0)=−1/6、F̂ˣ(−1,0)=1/6、F̂ʸ(0,0)=−1/4、F̂ʸ(0,−1)=1/4）。 -/
theorem dDivFexact_00 : dDivFexact 2 1 3 0 0 = -5 / 6 := by
  norm_num [dDivFexact, fexactX, fexactY, avgMono]

/-- **反例一（残差精确，spec consistency-4）**：`p = x²y² ∈ Q₂`、Λ=(2,1,3)（SPD、b≠0）
下 `r_K = −∫_K div(Λ∇p)` 不可能对一切胞成立——胞 (0,0) 缺陷 5/3、符号相反。 -/
theorem «anq-1_p3_residual_exact_false» :
    ¬ (∀ i j : ℤ, rAt 2 1 3 u22 i j = negDivInt22 2 1 3 i j) := by
  intro h
  have h00 := h 0 0
  rw [rAt_00, negDivInt22_00] at h00
  norm_num at h00

/-- **反例一（主定理，F2 通量精确）**：不存在任何面通量 `Fx, Fy` 同时
(i) 按 P1 分解残差 `r = D_h^T F̂`（出面 +F̂、入面 −F̂，候选已证 p1_cell_balance），
(ii) 等于精确通量 `−∫_σ Λ∇p·n`（F2）。P1 提供满足 (i) 的 F̂（格式的 `F̂ = −φ = −Wz`）；
若 F2 亦真则 (ii) 成立，矛盾。故 **F2 在其声明适用域内为假，P3 门死**。 -/
theorem «anq-1_p3_false» :
    ¬ ∃ Fx Fy : ℤ → ℤ → ℚ,
      (∀ i j : ℤ, rAt 2 1 3 u22 i j = Fx i j - Fx (i - 1) j + Fy i j - Fy i (j - 1))
        ∧ (∀ i j : ℤ, Fx i j = fexactX 2 1 3 i j ∧ Fy i j = fexactY 2 1 3 i j) := by
  rintro ⟨Fx, Fy, hdecomp, hex⟩
  have e00 := hex 0 0
  have e10 := hex (0 - 1) 0
  have e01 := hex 0 (0 - 1)
  have h := hdecomp 0 0
  rw [e00.1, e10.1, e00.2, e01.2] at h
  have hd : fexactX 2 1 3 0 0 - fexactX 2 1 3 (0 - 1) 0
      + fexactY 2 1 3 0 0 - fexactY 2 1 3 0 (0 - 1) = dDivFexact 2 1 3 0 0 := rfl
  rw [hd, rAt_00, dDivFexact_00] at h
  norm_num at h

/-- 同款反例在**各向同性** Λ=(1,0,1)（混合块为零）下亦成立：缺陷 2/3——
死点不依赖 b，连 seed-1 的 λ_xy=0 子情形也一起杀掉通量级 Q₂ 主张。 -/
theorem «anq-1_p3_isotropic_false» :
    ¬ (∀ i j : ℤ, rAt 1 0 1 u22 i j = negDivInt22 1 0 1 i j) := by
  intro h
  have h00 := h 0 0
  have r1 : rAt 1 0 1 u22 0 0 = 1 / 3 := by
    norm_num [rAt, sumI, sumN, ecell, ccoef, ecoef, xinv, mom, avgMono, u22]
  have n1 : negDivInt22 1 0 1 0 0 = -1 / 3 := by
    norm_num [negDivInt22, avgMono]
  rw [r1, n1] at h00
  norm_num at h00

/-! ## 5. 反例二：k≥3 族死（F6 字面族规则：3 点 Gauss 对 t⁶ 欠阶） -/

/-- `∫_{-1/2}^{1/2} t^p dt` 的 ℝ 读法（F6 侧；与 `mom` 同公式）。 -/
noncomputable def momR (p : ℕ) : ℝ := if p % 2 = 1 then 0 else 1 / (2 ^ p * (p + 1))

/-- 3 点 Gauss–Legendre（节点 `0, ±√(3/5)/2`，权 `8/9, 5/9, 5/9` 乘 `h/2 = 1/2`）对
`∫_{-1/2}^{1/2} t^p dt` 的求积值——k=3 字面族规则（"k 点 Gauss"读法）的矩来源。 -/
noncomputable def gauss3Mom (p : ℕ) : ℝ :=
  (1 / 2) * ((8 / 9) * (0:ℝ) ^ p
    + (5 / 9) * ((Real.sqrt (3 / 5) / 2) ^ p + (-(Real.sqrt (3 / 5) / 2)) ^ p))

lemma sqrt35_sq : Real.sqrt (3 / 5) ^ 2 = 3 / 5 :=
  Real.sq_sqrt (by norm_num)

lemma sqrt35_pow4 : Real.sqrt (3 / 5) ^ 4 = 9 / 25 := by
  have h := sqrt35_sq
  calc Real.sqrt (3 / 5) ^ 4 = (Real.sqrt (3 / 5) ^ 2) ^ 2 := by ring
    _ = (3 / 5) ^ 2 := by rw [h]
    _ = 9 / 25 := by norm_num

lemma sqrt35_pow6 : Real.sqrt (3 / 5) ^ 6 = 27 / 125 := by
  have h := sqrt35_sq
  calc Real.sqrt (3 / 5) ^ 6 = (Real.sqrt (3 / 5) ^ 2) ^ 3 := by ring
    _ = (3 / 5) ^ 3 := by rw [h]
    _ = 27 / 125 := by norm_num

/-- 校准：3 点 Gauss 对 deg ≤ 5 精确（`p = 0,2,4` 与精确矩逐位相合）。 -/
theorem gauss3_exact_upto5 :
    gauss3Mom 0 = 1 ∧ gauss3Mom 2 = 1 / 12 ∧ gauss3Mom 4 = 1 / 80 := by
  have h2 : (Real.sqrt (3 / 5) / 2) ^ 2 = 3 / 20 := by
    rw [div_pow, sqrt35_sq]; norm_num
  have h4 : (Real.sqrt (3 / 5) / 2) ^ 4 = 9 / 400 := by
    rw [div_pow, sqrt35_pow4]; norm_num
  have hn2 : (-(Real.sqrt (3 / 5) / 2)) ^ 2 = 3 / 20 := by
    rw [show (-(Real.sqrt (3 / 5) / 2)) ^ 2 = (Real.sqrt (3 / 5) / 2) ^ 2 by ring, h2]
  have hn4 : (-(Real.sqrt (3 / 5) / 2)) ^ 4 = 9 / 400 := by
    rw [show (-(Real.sqrt (3 / 5) / 2)) ^ 4 = (Real.sqrt (3 / 5) / 2) ^ 4 by ring, h4]
  refine ⟨?_, ?_, ?_⟩ <;> unfold gauss3Mom
  · norm_num
  · rw [h2, hn2]; norm_num
  · rw [h4, hn4]; norm_num

/-- 3 点 Gauss 对 t⁶ **欠阶**：`gauss3 6 = 3/1600 ≠ 1/448 = ∫t⁶`。 -/
theorem gauss3Mom_6 : gauss3Mom 6 = 3 / 1600 := by
  have h6 : (Real.sqrt (3 / 5) / 2) ^ 6 = 27 / 8000 := by
    rw [div_pow, sqrt35_pow6]; norm_num
  have hn6 : (-(Real.sqrt (3 / 5) / 2)) ^ 6 = 27 / 8000 := by
    rw [show (-(Real.sqrt (3 / 5) / 2)) ^ 6 = (Real.sqrt (3 / 5) / 2) ^ 6 by ring, h6]
  unfold gauss3Mom
  rw [h6, hn6]
  norm_num

/-- 精确矩值：`∫t⁶ = 1/448`。 -/
theorem momR_6 : momR 6 = 1 / 448 := by unfold momR; norm_num

theorem momR_vals : momR 0 = 1 ∧ momR 2 = 1 / 12 ∧ momR 4 = 1 / 80 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold momR <;> norm_num

/-- **反例二（主定理，F6 族灯）**：k=3 字面族规则下 `p = xy³ ∈ Q₃`、Λ=I 的能量不精确。
`E = ∫∫(p_x)² + (p_y)² = ∫∫ y⁶ + 9x²y⁴`；字面规则把 `∫y⁶` 换成 3 点 Gauss 值
（3/1600 而非 1/448；其余矩 deg ≤ 5 精确），能量缺陷恰 **−1/2800** ≠ 0。故
"Q₃ 能量精确"为假，族规则不能逐级上推（k≥3 需把求积提到 deg ≥ 2k 另立候选）。 -/
theorem «anq-1_F6_false» :
    ¬ (gauss3Mom 6 * gauss3Mom 0 + 9 * gauss3Mom 2 * gauss3Mom 4
        = momR 6 * momR 0 + 9 * momR 2 * momR 4) := by
  have g0 : gauss3Mom 0 = 1 := (gauss3_exact_upto5).1
  have g2 : gauss3Mom 2 = 1 / 12 := (gauss3_exact_upto5).2.1
  have g4 : gauss3Mom 4 = 1 / 80 := (gauss3_exact_upto5).2.2
  have v := momR_vals
  rw [gauss3Mom_6, g0, g2, g4, momR_6, v.1, v.2.1, v.2.2]
  norm_num

/-- 定量缺陷：字面族规则的 Q₃ 能量缺陷 = −1/2800（与探针
`F6-Q3-energy-exact-literal` max|err|=1/2800 逐位一致）。 -/
theorem F6_defect_value :
    (gauss3Mom 6 * gauss3Mom 0 + 9 * gauss3Mom 2 * gauss3Mom 4)
      - (momR 6 * momR 0 + 9 * momR 2 * momR 4) = -1 / 2800 := by
  have g0 : gauss3Mom 0 = 1 := (gauss3_exact_upto5).1
  have g2 : gauss3Mom 2 = 1 / 12 := (gauss3_exact_upto5).2.1
  have g4 : gauss3Mom 4 = 1 / 80 := (gauss3_exact_upto5).2.2
  have v := momR_vals
  rw [gauss3Mom_6, g0, g2, g4, momR_6, v.1, v.2.1, v.2.2]
  norm_num

/-! ## 6. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms calib_x2
#print axioms rAt_00
#print axioms negDivInt22_00
#print axioms dDivFexact_00
#print axioms «anq-1_p3_residual_exact_false»
#print axioms «anq-1_p3_false»
#print axioms «anq-1_p3_isotropic_false»
#print axioms gauss3_exact_upto5
#print axioms gauss3Mom_6
#print axioms «anq-1_F6_false»
#print axioms F6_defect_value

end Anq1.Refute

/-!
## 7. 变异测试记录（规则 8：反例必须"能变红/能变绿"才有判别力）

| 变异 | 预期 | 实测（`lake env lean`） |
|---|---|---|
| `xinv` 的 a₀ 行去掉反平均修正 `−δ²ū/24`（m=0 行 `−1/24,13/12,−1/24` → `0,1,0`，即 M3 同款） | 校准翻车（p=x² 残差不再精确）⇒ `calib_x2` 不可证 | **KILLED**：`calib_x2` unsolved goals，全文件编译失败 |
| 主反例陈述常数 `5/6 → 7/6` | 精确值不匹配 ⇒ 不可证 | **KILLED**：`rAt_00` norm_num 不闭合 |
| `gauss3Mom_6` 值 `3/1600 → 1/448`（假装 3 点 Gauss 对 t⁶ 精确） | 值不匹配 ⇒ 不可证 | **KILLED**：`gauss3Mom_6` unsolved goals（exit 1） |

（预备变异「F6 陈述把 `gauss3Mom 6` 单侧换 `gauss3Mom 4`」使陈述与证明同时失配、
报 rewrite 失败，判别力不如值变异，如实弃用换为上行值变异。）

三次变异均触发编译失败，改回后 `lake env lean probe/energy/anq-1/refute.lean` exit 0、
0 sorry、`#print axioms` 仅标准三公理。数值反例（probe.py 13 条红灯）与本文件互相独立
复算同一缺陷：探针走 W/G 装配（float+sympy 双路），本文件走 spec 主定义的 ℚ 闭式链，
两路在 11×11 内部胞逐位相合（缺陷 5/3）。
-/
