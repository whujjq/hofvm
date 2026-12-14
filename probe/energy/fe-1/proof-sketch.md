# fe-1 proof-sketch：P1–P4 的数学论证（规则 1：脱离 Lean 先写清，再形式化）

> 契约口径（全程一致）：z = G_h u（有向面变量）· φ = ∂E/∂z（面共轭）· r = ∇_u E = G_hᵀφ（单元残差）。
> P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂（面局部单值、两端反号、边界面单侧项）。
> SPD 口径：A_h = G_hᵀ W_h G_h；对称 = W_h 对称，半正定 = W_h 半正定；
> 严格正定须核刻画 ker A_h = ker G_h = 常数；均匀稳定 = 对参考离散 H1/Gram 的广义特征值下界
> （禁止裸欧氏 λ_min）。**禁用「F = ∂E/∂u」旧口径**；F̂ = −φ|跳跃。
> 本文件只写数学论证；定理陈述与证明在 probe.lean，验证 verdict 由 Judge 汇总。

## 0. 离散对象与 fe-1 实际方程（不是简化替身）

**网格**：2D Cartesian 周期张量网格（与 anq-1 同一基座，便于逐字复用已编译的组合引理）：
胞 `Cell = ZMod nx × ZMod ny`；x-面 `(i+1/2,j)` 认同 `(i,j)`、y-面 `(i,j+1/2)` 认同 `(i,j)`；
`Face = XFace ⊕ YFace`；每面两端 `src f`（ε=+1 侧）/`tgt f`（ε=−1 侧）。
关联矩阵 `D_h f c = [src f = c] − [tgt f = c]`；**G_h = −D_h**；跳跃 `j_f = ū(tgt f) − ū(src f) = (G_h u) f`。
**面变量（enrichment，k = 2）**：每面 3 分量 `ξ = (j, m⁰, m¹)`；全局面数据空间
`FD := Face × Comp`，`Comp := Option (Fin 2)`（none = 跳跃分量，some r = 面矩分量）。
`z(u, m) : FD → ℝ`：`(f, none) ↦ j_f`，`(f, some r) ↦ m_f^r`。**面矩是独立局部变量（hybrid）**，
两侧同号共享（矩是面自身的量；取向翻转只进 ε 结构）。

**单元侧符号**：ε_{cσ} = [tgt σ = c] − [src σ = c] = G_h σ c（注意 = −D_h σ c）。
**fe-1 实际方程（spec energy 节逐字）**：
E(ū, m) = ½ Σ_K E_K，E_K = Σ_{σ,τ ∈ E_K} ξ_{K,σ}ᵀ G^K_{στ} ξ_{K,τ}，
ξ_{K,σ} = (ε_{Kσ} j_σ, m_σ) ∈ ℝ³，G^K_{στ} = ∫_K (∇φ_{K,σ})ᵀ Λ (∇φ_{K,τ}) dx（Gram 块，
含 **σ ≠ τ 的面-面交叉项**；由棱向量与 Λ 显式决定、零自由参数）。
Lean 例化：局部面指标 `lface : Cell → Fin 4 → Face`（每胞 4 面：x⁻=inl(c₁−1,c₂)、x⁺=inl c、
y⁻=inr(c₁,c₂−1)、y⁺=inr c）；局部 Gram 块 `GK c : Matrix (Fin 4 × Comp) (Fin 4 × Comp) ℝ`
（12×12，**局部空间**——非全空间替身）；局部数据 `lkv c u m i = sgnL c i · z(u,m)(lface c i.1, i.2)`，
`sgnL c i = if i.2 = none then ε_{c,lface c i.1} else 1`。E = ½ Σ_c (lkv c) ᵀ (GK c) (lkv c)。
**这与 spec 的 E = ½ Σ_K Σ_{σ,τ∈E_K} ξᵀGξ 逐字同型**（Fin 4 × Comp ↔ E_K × {j,m⁰,m¹} 的显式双射）。

**面共轭（显式构造，不用 ∂ 记号冒充）**：
φ(fd) = Σ_c Σ_i [ (lface c i.1, i.2) = fd ] · sgnL c i · (GK c · lkv c) i
——即 E 对 z(fd) 的偏导收缩式（½ 展开后两项合并成一项；块对称时恰为梯度）。
F̂ := −φ|跳跃分量（面局部单值：每面一个数）；r := G_hᵀ φ|跳跃。

## 1. P1：r = D_hᵀ F̂ incidence 分解（结构恒等式，先做）

**论证**（链式法则的结构结果，但分解必须显式给出）：
E 对 u 的依赖只经 j = G_h u（m 独立）⇒ r = ∇_u E = G_hᵀ φ^j（φ^j = φ 的跳跃分量）。
取 **F̂ := −φ^j**，由 G_h = −D_h 得 **r = D_hᵀ F̂ 逐字**。三条结构推论：

1. **面局部单值**：F̂ : Face → ℝ，每面恰一个数，两端共用同一公式（aug-cond 两侧定标死因的
   正面对照）。
2. **两端反号**：D_h 行在 src 端 +1、tgt 端 −1、其余 0 ⇒ F̂_σ 以 +1 进 src 方程、−1 进 tgt 方程
   （或按定向相反，但两侧恒反号）；逐胞展开 = 有限体积通量差形式
   r(i,j) = F̂ˣ(i,j) − F̂ˣ(i−1,j) + F̂ʸ(i,j) − F̂ʸ(i,j−1)；1ᵀ r = 0（无源相容）。
3. **边界面单侧项**（1D 开链影子）：边界行单非零（单侧 stencil），ĝ 进荷载侧
   r = A u − GᵀW ĝ，边界反应通量显式可读。

**面矩驻值（spec conservation 条 3）**：∂E/∂m^r_σ = 0 即 φ(f, some r) = 0；
按收缩式展开 = Σ_{K∋σ}（该胞局部导数）——面矩通量的逐面平衡（HDG 局部求解器角色）。
对称与守恒不竞争同一自由度：对称来自标量能量，守恒来自 j 的关联符号 + m 的驻值。

## 2. P2：ker A_h = ker G_h = 常数（binder 显式）

**论证链（unisolvency 顶替 recipe §2.3 破掉的 Eq.7/Eq.11 恒等式）**：
1. E = 0 ⇒（Λ ≻ 0、S > 0 ⇒ 局部 Gram 块正定，binder `hGK : ∀ c, (GK c).PosDef`——
   这正是 unisolvency「面矩组对 P₂ 模常数唯一决定」+ Λ ≻ 0 的离散侧）每胞 lkv c = 0；
2. lkv c = 0 ∀c ⇒（关联覆盖：每面是 src/tgt 胞的局部面，跳跃符号 ε = ±1 非零；
   src = tgt 退化时 j_f = 0 自动）j = 0 ∧ m = 0；
3. j = 0 ⇒（G_h u = 0）网格连通 ⇒ ū 全局常数（ZMod 平移归纳，构造级、无赌注）。
⇒ **ker(全能量) = {(常数, 0)}，核维数 = 1**；凝聚后 ker A = {0}（零均值空间）：
`(∃ m, E(u,m) = 0) ↔ u 常数`，零均值 ⟹ u = 0（Dirichlet/零均值商空间上才谈 SPD）。

**契约形定理**：A_h := G_hᵀ W_h G_h（链式作用形，绕 CStarMatrix 矩阵乘实例坑）：
binder `hW : W_h.PosDef` ⇒ ker A_h = ker G_h（uᵀA u = (G_h u)ᵀW_h(G_h u) = 0 ↔ G_h u = 0）
⇒ 合成 ker A_h = 常数。W_h 半正定 ⇒ E ≥ 0。fe-1 的 W_h = 凝聚跳跃权重（Schur 补），
其 PosDef 由全能量核定理承载；探针不展开 Schur 补代数（B 类形式化成本，如实标注）。

**均匀稳定（广义特征值口径，禁裸 λ_min）**：参考离散 H1/Gram 算子 H_h（h 依赖），binder
Loewner 序 `W_h − α H_h ⪰ 0`、`β H_h − W_h ⪰ 0`（α > 0 与 h 无关由 binder 承载）
⇒ 广义 Rayleigh 商界 α·(zᵀH_h z) ≤ zᵀW_h z ≤ β·(zᵀH_h z)——对参考 Gram 的广义特征值
落在 [α, β]，h 一致。**点态前提即假设、单列同义反复**（anq-1 教训）：只证 Loewner → Rayleigh 桥。

## 3. P3：复现定理（1D 闭式锚点逐字 + 逐胞精确）

**面-面交叉项显式展开（spec 加粗式）**：j₊ = ū_{i+1}−ū_i、j₋ = ū_i−ū_{i−1}，
δ²ū_i = j₊ − j₋，则 (δ²ū_i)(δ²v̄_i)/(12h) = (1/(12h))[j₊j'₊ + j₋j'₋] − (1/(12h))[j₊j'₋ + j₋j'₊]，
粗体两件即面 {i,i+1} 与面 {i−1,i} 的**交叉项**，系数 −1/(12h)。纯环恒等式，但它是
"交叉项唯一钉死"的显式载体。

**逐胞精确（P₂ 能量层）**：p = a + bx + cx²、q = a' + b'x + c'x²，σ_p = p'' = 2c、σ_q = 2c'。
胞 i（中心 x，半宽 h/2）上 u± = p(x±h)、u₀ = p(x)：
- ∫_{x−h/2}^{x+h/2} p'q' = h·p'(x)q'(x) + (h³/12)σ_pσ_q（被积 deg ≤ 2，展开 A + Bt + Ct² 逐项精确积分）；
- u₊ − u₋ = 2h·p'(x)（二次精确中差）；δ²u = σ_p h²（二次精确二阶差分）；
- 锚点两项：(u₊−u₋)(v₊−v₋)/(4h) = h·p'q'；(δ²u)(δ²v)/(12h) = (h³/12)σ_pσ_q。
⇒ **∫_{胞} p'q' = (u₊−u₋)(v₊−v₋)/(4h) + (δ²u)(δ²v)/(12h) 逐胞恒等、误差恒零**。
全局：Σ_{N 胞} = ∫_0^{Nh}（区间可加性）；a_h(ū_p, ū_q) = ∫ p'q' 对 p,q ∈ P₂ 精确。
（胞平均 vs 胞心值：二次的胞平均差常数 σh²/24，δ² 与中心差分均不受常数平移影响 ⇒ 两种
读法同一恒等式。）通量级复现（F_σ = −∫_σ Λ∇p·n，Riesz 表示）需 Gram/Riesz 机械，
不在本探针闭合——B 类形式化成本，如实标注。

## 4. P4：零自由参数（交叉系数唯一强制）

参数化 γ：锚点第二项 γ/h·(δ²u)(δ²v)。逐胞恒等式强制：对一切 p,q ∈ P₂ 精确
⇔ hPQ + γσ_pσ_q h³ = hPQ + (h³/12)σ_pσ_q ⇔ γ = 1/12（取 p = q = x²、x = 0、h = 1：
4γ = 1/3 ⇒ γ = 1/12）。**系数 −1/(12h) 由精确性唯一确定，无手调自由度**；
Gram 权重 S_{K,σ}、Λ 采样点为规范选择（spec parameters 节：P4 = ∅）。

## 5. 变异点（先变异后断言）

| # | 变异 | 预期红灯 | 指对位置 |
|---|---|---|---|
| M1 | 锚点系数 1/12 → 1/20（a1d := a1dGen (1/12) 的常数） | p3_cell_reproduction / p3_reproduction_global 变红 | 交叉项系数 γ |
| M2（P4） | p4_cross_coeff_unique 假设换成 γ=1/20 版 | p4 结论与假设矛盾、证明不能闭合 | 唯一性常数 |

变异测试执行 M1（一个常数即可满足硬性要求 5）。

## 6. 定理清单（契约命名）

| 定理 | 义务 | 依赖 |
|---|---|---|
| p1_z_eq_Gh_mulVec | z = G_h u | 组合 |
| p1_phi_local_sum | φ 显式收缩 = 两侧胞贡献和 | 组合 |
| p1_r_eq_DhT_fhat | **r = D_hᵀ F̂**（核心） | G_h = −D_h |
| p1_two_end_antisym / p1_cell_balance / p1_sum_zero | 两端反号 / FV 形 / 无源 | D_h 结构 |
| p1b_boundary_*（Ghb 影子） | 边界面单侧项 | 组合 |
| p1_moment_balance | 面矩驻值 = 逐面平衡 | φ 收缩式 |
| p2_psd / p2_E_zero_iff / p2_full_energy_kernel | ker(全能量)=常数 | binder hGK（unisolvency）|
| p2_kerA_eq_kerG / p2_kerGh_eq_const / p2_kernel_char | ker A_h = ker G_h = 常数 | binder hW : W_h.PosDef |
| p2_condensed_kernel / p2_zero_mean_spd | 凝聚核 / 零均值 SPD | 上 |
| p2_stability_generalized | 均匀稳定（Loewner → 广义 Rayleigh） | binder Loewner 序 |
| p3_cross_terms_coeff / p3_cell_reproduction / p3_reproduction_global | 交叉项显式 + 逐胞/全局复现 | 环 + intervalIntegral |
| p4_cross_coeff_unique | γ = 1/12 唯一（P4 = ∅） | 环 |

假设一律 variable binder（hGK/hW/Loewner/h 连通性如有）——binder 即条件定理，
上报按 binder 标注，不当无条件 pass。
