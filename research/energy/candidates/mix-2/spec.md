# mix-2：混合未知量族 · 全矩 6 DOF 破碎能量（均值 + 一阶 + 二阶中心矩直接进全局）

> 角度：**混合未知量族（平均 + 全矩直接进全局）**。ring-hi1 断桥（`∫_T N_corner≡0`）的完全修复版：
> ≤2 阶矩映射在 P₂ 上是 L²-同构 ⇒ P₂ 全部模态可见。**如实声明：本格式 = Taylor 基 DG(P2) 的能量读法，
> 与 SIPG-DG(P2) 代数上完全重合**（mathSketch §5 合同证明）；卖点只剩能量口径 + Lean 认证链 +
> 守恒均值语义 + 断桥修复内建——若验证波按"方法新不新"判，本候选死，spec 不辩护。
> 证据基线：`../../smvfvm-recipe/recipe.md`（能量→通量→Hessian 链）、`../../op1-hunt/report.md`
> （能量恒等缺口口径，§6 诚实区分"解级复现"与"能量恒等"）、`../../mfd-survey/report.md`。
> 教训内建：aug-cond（能量极小 ⇔ EL 驻值非免费）、路线 A S2（守恒量=平均 ≠ 形心点值）、
> mimetic-flux（quad 直角网格掩错）。

## id

`mix-2`

## name

每胞全矩（P2 6 DOF）的能量格式；= Taylor 基 DG(P2) 的能量读法（与 SIPG-DG 精确关系见 §5）

## energy（破碎 H¹ 半范 + 面项，显式式）

网格同 mix-1（多边形胞 $K$、直边面 $\sigma=K|K'$、$\hat n_\sigma$、$h_\sigma$）。**均值归一矩基**：

$$v|_K(x)=\bar u_K+g_K\cdot(x-x_K)+\sum_{j=1}^{3}q_j^K\,\psi_j(x-x_K),$$

其中 $\psi_j$ 是 $K$ 上 **L²-正交于 $\mathrm{span}\{1,x,y\}$ 的三个二次多项式**（中心矩基；
$\int_K\psi_j=0$、$\int_K(x-x_K)\psi_j=0$）。破碎能量：

$$\boxed{\ E(\bar u,g,q)=\sum_K\underbrace{\tfrac12\int_K\nabla v\cdot\Lambda_K\nabla v\,dx}_{\text{破碎 }H^1\text{ 半范}}
+\sum_\sigma\underbrace{\frac{\eta_\sigma}{2h_\sigma}\int_\sigma[v]_\sigma^2\,ds}_{\text{面跳罚}}
-\sum_\sigma\underbrace{\int_\sigma\{\Lambda\nabla v\cdot n\}_\sigma[v]_\sigma\,ds}_{\text{一致性交叉项}}\ }$$

$E$ 是 6 DOF/胞 的显式二次型；协 coercivity：$\eta_\sigma\ge C_{\rm inv}\sigma_{\max}(\Lambda)$ 时平方配方强制（§3）。

## variables（面基变量定义 + DOF 成本）

| 变量 | 角色 | 个数 |
|---|---|---|
| $\bar u_K=\frac1{\|K\|}\int_Ku$ | **守恒量**（单元平均），全局未知 | 1/胞 |
| $g_K=M_K^{-1}\frac1{\|K\|}\int_K(x-x_K)u\,dx$ | 一阶梯度矩 | 2/胞 |
| $q_j^K=\int_K\psi_j u\,dx$（对偶归一） | 二阶中心矩 | 3/胞 |

- **DOF 成本：6/胞**。对照：dG-P2 = 6/胞（同数）、Taylor 基 DG = 6/胞、HHO k=2 ≈ 6+3×#棱（quad≈18）、
  HDG ≈ 同 + 面未知 ⇒ **与 DG 同价、对 HHO/HDG 省**（无面未知量）。
- **双射性**：$\{1,x-x_K,y-x_K,\psi_1,\psi_2,\psi_3\}$ 按 L²-正交直和张成 $P_2$ ⇒
  $P_2\ni p\mapsto(\bar p,g_p,q_p)$ 线性同构（Gram 正定）⇒ 「6 DOF → 场」单值良置。
  **这是 ring-hi1 断桥的完全修复**：均值泛函湮灭角模态，而 ≤2 阶矩在 P₂ 上零核。
- **与 Taylor 基的精确关系**：Taylor 系数 $c_\alpha$（$v=\sum c_\alpha(x-x_K)^\alpha$）与本基间是
  **分块三角可逆变换**（正交化 + 惯性张量缩放）；注意 $c_0=u(x_K)\neq\bar u$（二阶时），
  直接把 $c_0$ 当守恒均值 = 路线 A S2 的错，见 fluxRule 口径警告与 M1 变异。

## fluxRule（F=∂E/∂u，面局部性显式推导）

**均值方程 = 守恒方程（$\varphi_{\bar u}\equiv1$，本基的核心设计）**：由 $\psi_j\perp 1$ 与 $g$-项零均值，
$\bar u$-基多项式恒等于常函数 1 ⇒ $\partial v/\partial\bar u_K=1$、$\delta[v]_\sigma=+1$、$\delta\{\Lambda\nabla v\cdot n\}=0$：

$$\boxed{\ F_\sigma:=\frac{\partial e_\sigma}{\partial\bar u_K}=\frac{\eta_\sigma}{h_\sigma}\int_\sigma[v]_\sigma\,ds-\int_\sigma\{\Lambda\nabla v\cdot n\}_\sigma\,ds=-\frac{\partial e_\sigma}{\partial\bar u_{K'}}\ },\qquad
\frac{\partial E}{\partial\bar u_K}=\sum_{\sigma\in\partial K}\epsilon_{K,\sigma}F_\sigma .$$

**每面一个数、两端严格反号**；面局部性推导同 mix-1 (i)–(iii)（$e_\sigma$ 只经 $[v]$ 反对称、
$\{\Lambda\nabla v\cdot n\}$ 对称依赖两侧；$\varphi_{\bar u}\equiv1$ ⇒ 逐面算导即上框）。

**矩方程（$g$ 2 个、$q$ 3 个/胞）**：$\delta v=\delta g\cdot(x-x_K)$ 或 $\delta q_j\psi_j$ ⇒ 显式

$$\frac{\partial e_\sigma}{\partial g_K}=\frac{\eta_\sigma}{h_\sigma}\int_\sigma[v](x-x_K)ds-\tfrac12(\Lambda_K\hat n_\sigma)\int_\sigma[v]ds-\int_\sigma\{\Lambda\nabla v\cdot n\}(x-x_K)ds,$$
$$\frac{\partial e_\sigma}{\partial q_j^K}=\frac{\eta_\sigma}{h_\sigma}\int_\sigma[v]\psi_j ds-\tfrac12(\Lambda_K\nabla\psi_j\cdot\hat n_\sigma)\int_\sigma[v]ds-\int_\sigma\{\Lambda\nabla v\cdot n\}\psi_j ds,$$

胞项导数 $\int_K\nabla\psi\cdot\Lambda_K\nabla v$。这些方程 = PDE 在 $(x-x_K)^\alpha$ 上的检验（矩方程），
**不是**守恒律。

**口径警告（判死陷阱）**：在原始矩/ Taylor 系数基里 $\varphi_{\bar u}\not\equiv1$（$1=\varphi_0+\sum_{|\alpha|=2}M_\alpha\varphi_\alpha$，
$M_\alpha$=胞二阶矩）⇒ $\partial E/\partial\mu_0$ **不是**守恒方程；守恒方程 = 对偶于常模的组合
$\partial E/\partial\mu_0+\sum_{|\alpha|=2}M_\alpha\,\partial E/\partial\mu_\alpha$。本 spec 用均值归一基
消掉该组合（$\varphi_{\bar u}\equiv1$ 逐胞成立，任意胞形）；实现若偷用 Taylor 系数直读，M1 必红。

## conservation (P1)

- 单值通量 $F_\sigma=-F_\sigma^{K'}$（上框）⇒ 望远镜 $\sum_K\sum_\sigma\epsilon_{K,\sigma}F_\sigma=F_{\partial\Omega}$，内面精确抵消。
- 变异可红：M1（Taylor 系数当均值）在非平行四边形胞上通量不反号/残差不闭合；测试网格须含
  一般多边形与非调和场（S2 沉淀：调和场掩错）。

## kernel (P2)

- $E(v)=0\Rightarrow\nabla v|_K=0\ \forall K$（$P_2$ 零梯度 ⇒ 逐胞常数）且 $[v]_\sigma=0\ \forall\sigma$
  $\Rightarrow$ **全局常数**；$\ker=\mathrm{span}\{\mathbf 1\}$，维数恰 1。**刚体模：无**（标量扩散，
  $(-y,x)$ 型旋转模 $\nabla\neq0$ 能量非零；弹性算子才有刚体模，本候选不含）。
- 相对 HDG 的结构红利：无面未知量 ⇒ 无面核/数值通量相容性问题；核论证是单条链不需 unisolvency
  （这里 unisolvency 免费：DOF→场本身双射）。
- 验证断言 = **核维数 = 1**（不是只查 $B\mathbf 1=0$）；Dirichlet 后 $S\succ0$。

## consistency (P3)——「P2 复现几阶」逐字推导

**结论先行：P2 精确复现（六 DOF 恰好钉住 P2）；收敛阶 energy $O(h^2)$、$L^2$ $O(h^3)$；P3 不复现。**

1. **矩映射双射**：$\{1,x-x_K,y-x_K,\psi_{1..3}\}$ 直和张成 $P_2$ ⇒ $u|_K\in P_2$ 时其 6 矩映回 $u$ 自身。
2. **$u\in P_2$（全局）⇒ $v=u$ 逐字**：DOF 取自 $u$ ⇒ $v|_K=u|_K$；$[u]_\sigma=0$、$\{\Lambda\nabla u\cdot n\}$ 单值。
3. **SIPG 一致性恒等式**：对一切 $w\in V_h$（破碎 P2），两次分部积分 + $[u]=0$ ⇒ $a_h(u,w)=(f,w)$。
4. **Galerkin 正交 + 核**：$u\in P_2\subset V_h$ ⇒ $u-v\in V_h$，$a_h(u-v,u-v)=0$ ⇒ $u-v\in\ker=\mathrm{span}\{1\}$；
   均值 DOF 相等 ⇒ $u-v=0$。**P2 复现 = 精确（机器精度）**。
5. **一般光滑 $u$（Strang 链，逐字）**：$a_h(u-v,w)=0$ ⇒ $|u-v|_{1,h}\le C\inf_{w\in V_h}|u-w|_{1,h}\le Ch^2|u|_{H^3}$
   （P2 逼近阶）⇒ energy $O(h^2)$；对偶（Nitsche）⇒ $\|u-v\|_{L^2}=O(h^3)$（雾区 F-B：需对偶正则）。
6. **P3 复现不可能**：$\dim P_3=10>6$；$u=x^3$ 的三阶矩在 DOF 中不存在 ⇒ $v=\Pi_2u\neq u$；
   名义三阶复现主张一并死（aug-cond 教训：**只宣称已证的复现子空间 = P2**）。
7. **能量恒等口径（op1-hunt §5，勿混）**：$u\in P_2$ 时 $a_h(u,u)=\int|\nabla u|^2$ 精确（$[u]=0$）；
   对非多项式光滑 $u$，插值能量 ≠ 精确能量（$O(h^3)$ 级缺口，OP-1 机制）——本候选主张**解级复现**，
   不主张能量恒等。

## parameters (P4)

- $\eta_\sigma=\hat h\cdot C_{\rm inv}(K,\sigma)\,\sigma_{\max}(\Lambda)$，$\hat h\ge\hat h_0$ 通用常数。
  **诚实标注：P4 非空**——$\hat h$ 1 个自由参数（同 aug-1/mix-1 弱点）；$\hat h_0$ 随胞畸变漂移。
- 求积精确阶：胞项 deg≥4（$\nabla v\in P_1^2$，$\Lambda$ 常数时 deg 2；$\Lambda$ 非常数另加 $\deg\Lambda$）；
  面项 $[v]^2$ deg 4、$\{\Lambda\nabla v\cdot n\}[v]$ deg 3 ⇒ **面求积 ≥4**。不足则静默掉阶（配方 L3），埋变异灯。

## 与 SIPG-DG 的精确关系与区分点（生死线，如实）

| 维度 | 事实 |
|---|---|
| 代数关系 | **完全重合**：$A_{\rm mix}=T^{\mathsf T}A_{\rm SIPG\text{-}P2}T$，$T$=分块三角可逆基变换（Taylor/模态基 ↔ 均值归一矩基）；合同保对称、惯性、核维数 ⇒ 同一离散解、同阶、同稳定性。**不是"类似"，是同一方法。** |
| 区分点 1 | **能量口径**：整法由一个标量能量钉死，$F=\partial E/\partial u$ 是**定义**而非逐变体推导；对称/守恒/核全是 Hessian 性质 ⇒ Lean 一条链认证（DG 文献里这些是逐方法分别证的定理）。 |
| 区分点 2 | **守恒均值语义**：$\bar u_K$ 本身是 DOF（Taylor 基 DG 的 $c_0=u(x_K)$ 不是平均，S2 教训）；守恒通量 $F_\sigma$ 零后处理直接可读。 |
| 区分点 3 | **断桥修复内建**：矩进全局 ⇒ ring-hi1 死因（均值反解退化）结构性消失；M4 变异（把 $q$ 凝聚回均值反解）立刻复现旧红。 |
| 对 HHO/HDG | 无面未知量（6/胞 vs HHO k=2 ≈6+3×#棱）；代价 = 无静态凝聚/超收敛结构。 |
| 判死条款 | 若验证波要求「与 DG 有实质方法区分」⇒ 本候选死，只剩口径与认证卖点——如实记账，不包装。 |

## mathSketch（脱离 Lean 的数学论证）

**§1 基构造与双射。** $\psi_j$ 取 $K$ 上对 $\mathrm{span}\{1,x,y\}$ 的 L²-正交补基（可由二阶单项式
Gram–Schmidt 得到）⇒ $P_2=\mathrm{span}\{1,x-x_K,y-x_K\}\oplus\mathrm{span}\{\psi_j\}$ 直和 ⇒ 映射同构。
与 Taylor 基的关系：$c=G^{-1}\mu$ 分块三角（均值/一阶矩块对角 = $|K|$、$|K|M_K$）。

**§2 断桥修复（完全版）。** ring-hi1：均值泛函核含 $N_{\rm corner}$ ⇒ 反解退化。本候选：≤2 阶矩映射在
$P_2$ 上零核（Gram 正定）⇒ 所有 P2 模态（含角模态）都是显式未知，无需任何求逆。

**§3 协 coercivity。** 同 mix-1 §3 平方配方，空间换破碎 P2；$\eta>C^2\sigma_{\max}(\Lambda)$ 强制。

**§4 面局部性 + 单值通量 + 口径组合。** 见 fluxRule；关键非平凡点：$\varphi_{\bar u}\equiv1$（正交化红利）
⇒ 守恒方程恰为 $\partial E/\partial\bar u_K$；原始矩基须组合 $\partial E/\partial\mu_0+\sum M_\alpha\partial E/\partial\mu_\alpha$。

**§5 与 SIPG-DG(P2) 的合同等价。** 两基间 $T_K$ 可逆 ⇒ 同二次型的坐标表示 ⇒
$A_{\rm mix}=T^{\mathsf T}A_{\rm SIPG}T$；数值断言 $\|A_{\rm mix}-T^{\mathsf T}A_{\rm SIPG}T\|/\|A\|<10^{-12}$
（应该成立；破了 = 本 spec 错）。

**§6 复现链。** 见 consistency 1–7，不重复。

**雾区（如实）**
- **F-A**：$L^2$ 对偶估计需对偶问题 $H^2$/凸域正则；非凸域掉阶风险照 SIPG 理论。
- **F-B**：$\hat h_0$ 依赖逆迹常数，畸变网格阈值漂移；条件数随 $\hat h$ 涨。
- **F-C**：$\psi_j$ 的显式构造对一般多边形需逐胞 Gram–Schmidt（数值稳定用 Cholesky）；
  极端窄条胞上 Gram 条件数恶化 ⇒ 双射性数值上近退化（解析仍成立，实现须监控）。

## falsifiable（可证伪陈述）

1. P2 patch test（制造 $u\in P_2$，quad/tri/一般多边形、非调和源项）：max 误差 $>10^{-12}$ ⇒ 死。
2. **$u=x^3$ 必须不复现**：若报机器精度复现 ⇒ 红（掩错/spec 错）；正确预期 $L^2\sim Ch^3$ 降。
3. 合同恒等式 $\|A_{\rm mix}-T^{\mathsf T}A_{\rm SIPG\text{-}P2}T\|/\|A\|>10^{-12}$ ⇒ §5 等价性陈述错。
4. 同面两侧通量不严格反号（$>10^{-12}\|F\|$）⇒ 死；一般多边形网格守恒残差 $\sum_K$ 内面不闭合 ⇒ 死。
5. 全局核维数 $\neq1$ 或 Dirichlet 后 $\lambda_{\min}(S)\le0$ ⇒ 死。
6. 光滑解 $L^2$ 阶 $<3-\varepsilon$ 或 energy 阶 $<2-\varepsilon$ ⇒ 死；对 $\hat h\in[1,10]$ 阶漂移 ⇒ P4 弱点坐实。

## mutation（变异点）

- **M1（口径灯）**：DOF 改用 Taylor 系数且把 $c_0$ 直读为守恒均值 ⇒ 一般多边形胞上守恒/patch 断言必红
  （$c_0\neq\bar u$，S2 教训的二阶版）。
- **M2（等价性区分度灯）**：删一致性交叉项 $-\int\{\Lambda\nabla v\cdot n\}[v]$（变 penalty/NIPG 型）⇒
  断言 1/3 必红——证明合同断言有判别力。
- **M3**：面罚改只罚面平均跳 $(\int_\sigma[v]ds)^2$ ⇒ P2 patch test 必红（面项信息不足以钉二阶迹）。
- **M4（断桥回归灯）**：把 $q$（甚至 $g$）改回「从均值反解」（ring-hi1/aug-cond 式凝聚）⇒
  P2 复现断言必红（$x^2$ 角模态不可见）——复现旧失败的最小实验。
- **M5（求积灯）**：面求积从 4 阶降到 2 阶 ⇒ $L^2$ 阶静默掉阶，断言 6 变红（配方 L3）。
- 每条变异须在旧状态上跑红一次才算断言成立（模板纪律）。
