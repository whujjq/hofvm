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

## fluxRule（F = ∂E/∂u 的预期面通量形式）

KKT 驻值 $W q = Bu$（$(Bu)_i := -( \mathrm{div}\,\varphi_i, u)_K$ 逐胞）与 $B^{\mathsf T}q=f_r$；
通量就是面自由度本身：

$$
\hat F_{K,\sigma}:=q_\sigma\cdot n_K = -q_\sigma\cdot n_L = -\hat F_{L,\sigma}.
$$

原变量能量 $\widehat E(u)=\frac12u^{\mathsf T}Au-f_r^{\mathsf T}u$；$\partial\widehat E/\partial u=Au=B^{\mathsf T}q$，
其胞行 = 散度矩 = 源（解上）。$q$ 的面矩即 $\partial E/\partial q|_{\text{驻点}}=W^{-1}Bu$ 的面分量。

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
