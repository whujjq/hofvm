# divmatch-rt spec：div 匹配 RT 互补能量（mimetic-flux 反例驱动修复）

> 构造角度：**反例驱动修复 + 混合/互补能量族**。修复对象 = `probe/energy/mimetic-flux/` 的死因
> （乘子 P₀ 与完整散度像 $Q_K=\mathrm{div}(RT_r(K))$ 不匹配 ⇒ 复现缺陷恰 = 1/12，见其 `refute.lean`
> 『mimetic-flux_p3_false』：单胞 [0,1]²、RT₁、u_ex=x、见证 τ₀=((x²−x)/2, 0)）。
> 证据基线：`../../research/energy/smvfvm-recipe/recipe.md`（能量→通量→Hessian 链）、
> `../../research/energy/op1-hunt/report.md` §5（纯两点对角能量缺口 (h³/6)(p″)² ⇒ 本候选以
> 体积极限 + 面矩自由度避开 OP-1 受限类）、`../../research/energy/mfd-survey/report.md`。
> 纪律：数学论证先于形式化（规则 1）；本文件只登记构造，不写验证 verdict。

## id

`divmatch-rt`

## name

div 匹配 RT 互补能量（乘子空间 $Q_K=\mathrm{div}(RT_r(K))$）——
mimetic-flux 的 1/12 死因修复版，守恒是硬约束、复现由 L² 正交性精确给出

## energy（互补能量，面基变量上的二次型）

$$
E(q)=\frac12\sum_K q_K^{\mathsf T}W_K q_K,\qquad
(W_K)_{ij}=\int_K(\Lambda^{-1}\varphi_j)\cdot\varphi_i\,dx ,
$$

其中 $\{\varphi_i\}$ 是 $\mathrm{RT}_r(K)$ 的基（三角形/平行四边形标准 RT；
一般多边形见雾区 M1），$q_K$ 是逐胞通量场 $q|_K\in\mathrm{RT}_r(K)$ 的系数。
$W_K$ **SPD**（$\Lambda\succ0$ ⇒ $\Lambda^{-1}\succ0$ ⇒ 积分型 Gram 正定）。

**硬约束（守恒 + div 匹配，本候选的全部修复所在）**：

$$
\forall K,\ \forall \chi\in Q_K:=\operatorname{div}(RT_r(K)):\quad
(\nabla\!\cdot\! q,\chi)_K=(f,\chi)_K.
$$

Here $Q_K=P_r(K)$ on simplices and $Q_K=Q_{r,r}(K)$ on tensor-product
quadrilaterals with $RT_r(K)=Q_{r+1,r}\times Q_{r,r+1}$. The number of
constraint rows per cell is therefore $\dim Q_K$ (not $r+1$ in 2D).

mimetic-flux 只有 $\chi=1$ 一条；死因正是缺掉 $\chi\in P_r\setminus\{1\}$ 各条（见 §mathSketch）。

## variables（面基变量定义）

- **面变量（能量的直接自变量）**：每面 $\sigma$ 的法向通量矩
  $q_\sigma^i=\int_\sigma q\cdot n_\sigma\,\phi_i$，$i=0..r$。
  $H(\mathrm{div})$ 共形 ⇒ 一面一套自由度、两胞**共享**；$n_K=-n_L$。
- **胞变量（乘子 = 凝聚后的全局未知）**：胞压强矩 $u_K^j$（$Q_K$ 基系数）。
  凝聚消 $q$ 后全局系统 $A=B^{\mathsf T}W^{-1}B$，$A u=f_r$。
- 与 OP-1 受限类的边界（诚实）：全局未知含**胞矩 $P_r$**（不止单元均值），
  故不属于 OP-1「仅单元平均」三分定理的类；若有人把乘子压回 P₀ 均值而仍复现 P₂，
  那是 OP-1 的反例格式（额外信息，见 falsifiable #5）。

## fluxRule（守恒面通量；与能量梯度的区别须明确）

KKT 驻值 $W q = Bu$（$(Bu)_i := -( \mathrm{div}\,\varphi_i, u)_K$ 逐胞）与 $B^{\mathsf T}q=f_r$；
物理通量是约束能量最小元 $q=W^{-1}Bu$ 的面自由度：

$$
\hat F_{K,\sigma}:=q_\sigma\cdot n_K = -q_\sigma\cdot n_L = -\hat F_{L,\sigma}.
$$

原变量能量 $\widehat E(u)=\frac12u^{\mathsf T}Au-f_r^{\mathsf T}u$；$\nabla_u\widehat E=Au-f_r=B^{\mathsf T}q-f_r$，
其分量是胞残差，解上为零。互补能量梯度为 $\nabla_q E=Wq=Bu$，即 KKT 势/约束共轭量；它不是物理通量 $q$。
因此本格式的 P1 有共享面矩与局部守恒证据，但**尚未满足**“物理面通量等于对面差变量求能量导数”的 SM-VFVM 契约；若此契约为硬要求，需另行构造等价的面差能量或改造方法，不能用上述 KKT 等式替代。

## conservation（P1 守恒机制：为何两端反号）

1. **胞平衡 = 约束本身**：$\chi=1$ 行即 $\sum_{\sigma\subset\partial K}\pm q_\sigma^0=(f,1)_K$——
   守恒是求解器的硬约束，机器精度恒等（不是解的性质）。
2. **两胞反号 = 共享自由度 + 法向反向**：$H(\mathrm{div})$ 共形 ⇒ $q_\sigma$ 一份、
   $n_K=-n_L$ ⇒ $\hat F_{K,\sigma}+\hat F_{L,\sigma}=0$ **恒等式**（对任意状态，非仅解上）。
3. 红灯断言：$\max_K|\sum_\sigma\pm q_\sigma^0-(f,1)_K|<10^{-12}$；
   $\hat F_{K,\sigma}+\hat F_{L,\sigma}=0$ 精确；「跨面非面局部项」= 0（通量全部挂在面矩上）。

## kernel（P2 核/稳定项设计）

- $u^{\mathsf T}Au=(Bu)^{\mathsf T}W^{-1}(Bu)=0\iff Bu=0$。
  关键代数：$B$ 的行是 $(\,\cdot\,,\mathrm{div}\,\tau)$ 型配对，而
  $\mathrm{div}\,\mathrm{RT}_r=P_r$ **恰好**是乘子空间 ⇒ 每胞
  $(u|_K,\chi)_K$ 被 $q$ 的面矩逐矩钉死（这就是 div 匹配的第二重作用：不只给复现，还给核）。
  连通网格 + 逐面矩跳跃成对相消 ⇒ $\ker A=$ 常数（Dirichlet 面矩代入后 SPD）。
- **无棋盘模**：$q=0$ 要求跳矩逐面为零，支撑不了棋盘压强场。
- **常数对 h 一致**：$\lambda_2(A)$ 的均匀界 = 混合格式的 Brezzi–Fortin / 离散 Poincaré
  ——文献标准但**本仓库未证显式几何常数**（雾区 M2，binder 入假设账本；
  不允许把它写成"h 依赖常数"蒙混，规则 5）。
- 无稳定项需要：核本来就是常数（硬约束 + div 匹配的红利）。

## consistency（P3 高阶一致性论证）

**复现定理（核心，可逐字验算）**：设 $\Lambda$ 常数、$u_{ex}\in P_{r+1}$、积分精确。
取 $q^*=-\Lambda\nabla u_{ex}\in\nabla P_{r+1}\subset\mathrm{RT}_r$，
$u_h=\Pi_r u_{ex}$（$u$ 的精确 $P_r$ 矩）：

- 第一方程（混合弱式）：$(\Lambda^{-1}q^*,\tau)=(\nabla u_{ex},\tau)$；
  右端含 $(u_h,\mathrm{div}\,\tau)$。**因为 $\mathrm{div}\,\tau\in P_r$ 且 $\Pi_r$ 是 L² 正交投影**，
  $(u_h,\mathrm{div}\,\tau)=(u_{ex},\mathrm{div}\,\tau)$ **精确成立**——
  缺陷项 $(u_{ex}-\Pi u_{ex},\mathrm{div}\,\tau)=0$ 恰好消失。
- 第二方程：$\mathrm{div}\,q^*=-\Lambda\Delta u_{ex}\in P_{r-1}\subset P_r$
  ⇒ $(\mathrm{div}\,q^*,\chi)=(f,\chi)$ 精确。
- 故 $(q^*,u_h)$ 精确满足全系统 ⇒ **$P_{r+1}$ 复现残差 = 0**，名义阶 $r+1$（混合法标准阶）。

**对照死因（1/12 从哪里来、到哪里去）**：mimetic-flux 用 P₀ 乘子，
$(u_h,\mathrm{div}\,\tau_0)=\bar u\int(x-\frac12)=0$，而精确值
$(u_{ex},\mathrm{div}\,\tau_0)=\int_0^1 x(x-\frac12)dx=\frac1{12}$ ⇒ 缺陷恰 $1/12$。
乘子升到 $P_r$（$r=1$ 时线性矩行）后 $(\Pi_1 x,\;x-\frac12)=(x,\;x-\frac12)=\frac1{12}$ ⇒ 缺陷归零。

雾区：变系数 $\Lambda$（$q^*=-\Lambda(x)\nabla u$ 非多项式，复现降级分析未做，M3）；
求积精确性（$W_K$、$(f,\chi)$ 须积出被积多项式，M4）。

## parameters（P4 手调参数清单：应为空或几何定标）

**空。** $W_K$ 由几何 + $\Lambda$ 精确积分算出（多项式被积函数，求积规则固定）；
无罚参数、无稳定常数、不求 $\Lambda^{-1}$ 之外的张量逆（$\Lambda^{-1}$ 进互补能量是定义不是旋钮）。
唯一实现选择 = 退化多边形的伪逆秩亏处理（M1，非物理参数）。

## mathSketch（脱离 Lean 的数学论证）

整条链是**约束二次最小化的 KKT**，无隐藏原理：

1. $E(q)=\frac12\sum_K q_K^{\mathsf T}W_Kq_K$ 凸（$W_K$ SPD）；
   约束仿射 ⇒ 唯一最小元，KKT 必要充分：$Wq=Bu,\ B^{\mathsf T}q=f_r$。
2. 凝聚 $A=B^{\mathsf T}W^{-1}B$ 对称**白送**（Gram 型）；半正定白送（凸）；
   正定模常数 = 核分析（div 匹配 + 全局面矩相消）。
3. **复现 = L² 正交**：离散方程把 $u$ 只通过 $(u,\mathrm{div}\,\tau)$ 配对看见，
   $\mathrm{div}\,\mathrm{RT}_r=P_r$ ⇒ 配对被 $\Pi_r u$ 完全决定 ⇒ 任何 $u\in P_{r+1}$ 精确复现。
   **一句话**：mimetic-flux 死于「测试空间看不见 $u-\Pi_0 u$」；div 匹配让测试空间恰好
   看见 $u$ 在 $P_r$ 上的全部信息，缺陷项由正交性精确为零。
4. 守恒是约束（$\chi=1$ 行）+ 共享自由度（反号恒等），不需要任何解后整理。
5. OP-1 缺口规避（诚实）：纯两点对角能量须交叉项（(h³/6)(p″)² 缺口）；本候选不在该类
   ——能量是 $H(\mathrm{div})$ 空间上的体积极分，自由度是面矩 + 胞矩，非两点电导。

**与 mim-1（CondDDR-k2）的区分**（避免同族重复）：mim-1 是 DDR 原变量 Gram 能量
（面矩 + 核补稳定 + ℚ 秩判据）；divmatch-rt 是**互补通量能量 + 硬约束**，
守恒不需要核补、稳定性来自精确序列（div 匹配）而非稳定项。

## mathSketch 补全（Lean verifier，规则 1：动手前的完整数学论证）

> 以下由 Lean 形式化验证者补全；与 §mathSketch 一致处不重复，重点补三处：P1 的恒等式精确形态、
> P2『ker A = 常数』成立所需的读法（原 sketch 漏了边界行的角色）、P3 的精确有理回归。

**P1（局部守恒结构层，全部是定义/线性代数，无分析）。** 面自由度 `q_σ^i`（i=0..r）单值共享；
一侧通量矩 `F̂^i_{K,σ} = ε_{Kσ} q_σ^i`（ε = 定向符号，n_K = -n_L ⇒ ε_{Kσ} = -ε_{Lσ}）。则：

1. 两胞反对称：`F̂^i_{K,σ} + F̂^i_{L,σ} = q_σ^i(ε_K + ε_L) = 0`，对任意状态恒等（非仅解上）。
2. 互补能量梯度：`E(q) = ½qᵀWq`（W 对称）的一阶变分
   `E(q+v) - E(q) = (Wq)·v + ½vᵀWv` ⇒ `∇_q E = Wq`。KKT 驻点给出 `Wq = Bu`，而物理通量是约束解
   `q = W⁻¹Bu`；两者不是同一量。共享面矩与反号来自 H(div) 自由度及法向定向，不是由 `∇_q E=q` 推出。
3. 凝聚能量 `Ê(u) = ½uᵀAu - fᵀu`，`∂Ê/∂u = Au = Bᵀq`；胞行 (K,j) = 散度矩 `(div q, χ_j)_K`；
   解上 `(div q, χ_j) = (f, χ_j)`。j=0 行（χ=1）即守恒 `Σ_σ ±q_σ^0 = (f,1)_K`；
   j≥1 行是 div 匹配新增的行（mimetic-flux 缺的就是这些）。

**P2（核；补上边界行的角色——原 sketch 的『ker A = 常数』需要此读法才成立）。**
无条件代数：`uᵀAu = (Bu)ᵀW⁻¹(Bu)`，W SPD ⇒ `uᵀAu = 0 ↔ Bu = 0`、`ker A = ker B`、A 对称半正定。
`Bu = 0` 的含义（r=1 规范形，面矩跳跃行 + 气泡行）：

- 面行 (σ,i)：`ℓ_i·(u_L - u_K) = 0`；div 匹配（面矩泛函族分离点，即完整散度像 $Q_K$ 的代数作用）
  ⇒ `u_L = u_K`；连通网格 ⇒ 全场同一矩向量 v。
- 气泡行 (K)：`b·u_K = 0`，b 张成常数模正交补（`div RT_r^0` 的作用）⇒ `v ∈ span{e₀}` = 常数模。
- **边界行的角色**：内面行成对相消（跳跃形式），故常数模不被杀；**纯 Neumann = 边界面矩
  固定/消去**，没有单侧边界行 ⇒ `ker A = 常数`、`dim ker = 1`；**Dirichlet 面矩代入** = 边界
  面矩重新成为自由度 ⇒ 单侧边界行出现 ⇒ 常数模被杀 ⇒ A SPD。
  三者合起来才是 spec『ker A = 常数（Dirichlet 面矩代入后 SPD）』的完整读法。
- 对照（核侧死因）：若行集只有 χ=1 均值行（mimetic-flux 行集）而乘子保留 P_r 矩，
  则全场 `u_K ≡ e₁`（线性矩=1）是核中的**非常数模**——div 匹配正是核声称的来源；
  该模就是 1/12 缺陷的藏身处（P3）。

**P3（复现；精确有理回归）。** 离散方程只经 `(u, χ)`（χ ∈ P_r）看见 u；`Π_r` 是 L² 正交投影
⇒ `(u - Π_r u, χ) = 0`（Mathlib `Submodule.inner_orthogonalProjection_eq_of_mem_right`）⇒
配对被 `Π_r u` 完全决定。死因回归（1D 影子 u_ex = x、见证 χ₀ = x - 1/2，全部精确有理恒等式）：

| 配对 | 值 |
|---|---|
| 精确 `(u_ex, χ₀) = ∫₀¹ x(x-1/2)` | **1/12** |
| P₀ 乘子 `(Π₀u_ex, χ₀) = ∫₀¹ (1/2)(x-1/2)` | **0** |
| 缺陷 `(u_ex - Π₀u_ex, χ₀) = ∫₀¹ (x-1/2)²` | **恰 1/12**（mimetic-flux 死因） |
| P₁ 乘子 `(Π₁u_ex, χ₀)`（Π₁x = x） | **1/12 = 精确值 ⇒ 缺陷 0**（修复验证） |

一般链中 `q* = -Λ∇u_ex ∈ RT_r` 与 `∇P_{r+1} ⊂ RT_r` 的 d 维形式仍是 D 类缺口
（继承 mimetic-flux verdict）；本探针证 L² 正交内核 + 1/12 精确回归 + 1D 次数影子。

**P4（无手调参数 = 确定性）。** 所有断言对任意 SPD W、任意拓扑一致成立（陈述不含可调常数）；
KKT 解由 (W,B,f) 唯一决定：`u - u' ∈ ker A = 常数模` 且 `q - q' = W⁻¹B(u-u') = 0`
⇒ 通量唯一、压强模常数唯一。

**模型诚实性（M1/M2 的探针边界）。** 规范形取 r=1（死因回归配置 RT₁/P₁，m=2 矩）：面矩跳跃行
取恒等泛函族（仿射一致网格的典范化）、气泡行取 e₁ 泛函；一般 r 需同款论证 + 张成族假设
（D 类）。抽象跳跃/气泡模型不是 RT 单元理论的形式化；`∇P_{r+1} ⊂ RT_r`、h 一致 λ₂ 界（M2）
不在本探针内，如实标注。

## falsifiable（可证伪陈述：什么观测判它死刑）

1. **死因判决回归（第一优先）**：单胞 [0,1]²、RT₁、Λ=I、u_ex=x、见证 τ₀=((x²−x)/2,0)：
   复现缺陷必须 $<10^{-12}$（mimetic-flux 时**恰为 1/12**）。若 $\ge 10^{-3}$ ⇒ 死（修复无效）。
2. **P3 全族复现**：$r=1$ 复现 $P_2$、$r=2$ 复现 $P_3$，残差 $<10^{-9}$；
   制造解收敛阶（quad/tri 两族 n=8..64）≥ 名义阶 $r+1$（L² 压强口径）；记账不裁剪。
3. **P2**：纯 Neumann 下 $\ker A$ 维数 = 1；$\lambda_{\min}$（除常数模）对 h 无系统衰减
   （斜率如实记账）；退化/畸变多边形族上核维数不涨。
4. **P1**：约束残差 $\max_{K,\chi}|(\mathrm{div}\,q,\chi)_K-(f,\chi)_K|<10^{-12}$；
   $\hat F_{K,\sigma}+\hat F_{L,\sigma}=0$ 精确；非面局部项 = 0。
5. **OP-1 判决（科学赌注，继承 mimetic-flux）**：若把乘子压回 P₀（仅均值）仍复现 P₂
   ⇒ OP-1 三分定理为假（顺带产出反例格式）；预期是复现崩回 1/12 型缺陷 ⇒ OP-1 得旁证。

## mutation（变异点：改坏什么应使哪条断言变红）

| 变异 | 应变红的断言 |
|---|---|
| 乘子降回 P₀（删 $\chi\in P_r\setminus\{1\}$ 约束行） | 死因回归 #1：缺陷精确回 1/12（双路核对：精确 ℚ 与数值） |
| $W_K$ 一个 off-diagonal 扰动（破坏对称） | 「矩阵 = Hessian」$\|A-A^{\mathsf T}\|=0$ 断言 |
| 约束行丢掉一个面（$B^{\mathsf T}$ 少一列） | P1 守恒断言 $\sum\pm q^0_\sigma-(f,1)_K=0$ |
| 面自由度改成两胞各一套（丢 $H(\mathrm{div})$ 共形） | P1 反号断言 $\hat F_K+\hat F_L\neq0$ |
| $W_K$ 矩构造删一个基函数（伪逆少一项） | P3 $P_r\times P_r$ 精确性核验（矩残差报红） |

## 雾区（如实标注，不为好看弱化义务）

- **M1 一般多边形**：RT$_r$ 标准定义只覆盖三角形/平行四边形；多面胞需 mimetic/VE 质量矩阵
  （矩 + 伪逆）；伪逆秩亏处理未定。
- **M2 h 一致核常数**：$\lambda_2(A)$ 均匀界需离散 Poincaré/Brezzi–Fortin 的显式几何版本，
  文献有、本仓库未证；必须入假设账本作 binder（禁止网格依赖常数洗白）。
- **M3 变/间断系数 Λ**：$q^*=-\Lambda(x)\nabla u\notin\mathrm{RT}_r$ 一般 ⇒ 复现阶降级未分析
  （W8 场景弱项，继承 mimetic-flux 的 M3）。
- **M4 求积**：$W_K$ 与 $(f,\chi)$ 的精确积分阶；求积不足会静默掉阶（hke 族同款死点）。
- **M5 边界**：Dirichlet 面矩代入/消去、Neumann 自然；边界面单侧处理与
  `boundary-face-consistency` 页的类比未接线。
- **M6 新颖性（诚实）**：属于已知混合 RT/有限体积方法邻域（设计研究 B 方向区分度 1/5，
  「= 重标号 HHO/MFD」风险）；本候选价值 = 修死因 + P1 天花板对照 + OP-1 判决，
  不主张方法族新颖性。
