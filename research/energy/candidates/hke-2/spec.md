# hke-2 · spec.md

> SM-VFVM 直接高阶化（环三角形能量升阶族）候选 2。证据基线：`../../smvfvm-recipe/recipe.md`
> §4（L1(b)、L5、§5.3 修补 2）、§5 风险。验证入口留给验证波：`probe/energy/hke-2/`。

**id**：hke-2

**name**：环三角形 patch-LSQ 升阶能量（顶点 patch 加权最小二乘路线，recipe L1(b)/§5.3-2）

**一句话定位**：与 hke-1 相反的取舍——**不扩任何自由度**（全局未知仍只有顶点值），
用跨胞 patch 加权最小二乘换取任意网格上的 $k$ 阶精确重构；能量仍是环三角形凸平方和、
矩阵仍是 Hessian，**但逐面单值通量降级为全局守恒**（设计代价，不是疏漏）。

---

## 0. 路线选择论证（为何 patch LSQ，不是大单元插值）

recipe L1 给三条路线，本候选取 (b)，论证：

1. **大单元插值 (c) 在 $k=3$ 需 $n_K\ge\dim P_3=10$ 个顶点** —— 三角形/四边形（验证网格族的
   主体）全部不适用，P3 在标准网格族上无法测试；patch LSQ 对任意 $n_K$ 成立。
2. **(c) 与 (b) 的核风险不同**：大单元插值的 unisolvency 依赖节点构形（$n_K$ 点一般位置），
   patch LSQ 的 unisolvency 依赖设计矩阵秩——后者有 $\sigma_{\min}$ 红灯可查、可降级兜底。
3. recipe §5.3 已把「patch + 只剩全局守恒」列为显式可接受取舍（修补 2），
   与 hke-1（面矩 enrichment 保 P1）构成**真正的两条差异化路线**：一个买 P1、花自由度；
   一个保自由度、卖 P1。

## 1. variables（面基变量）

- **全局未知：顶点值 $u_\nu$，且仅此**（不扩边矩组——与 hke-1 的核心区别）。
- cell 内沿用 $\delta_{K,\sigma}=u_\nu-u_{\nu^+}$（Eq. 4）作记账量；但**重构读的是 patch 顶点云**，
  不能只通过面变量表达（这正是 P1 降级的来源，§5）。
- 每胞辅助量：$p_K=\Pi_K u$（LSQ 拟合多项式，非未知量）。

## 2. energy（显式公式）

**Patch LSQ 重构**：patch $\mathcal P_K=$ $K$ 及其边邻单元的全部顶点（两环顶点云），
$h_K=|K|^{1/2}$，权重 $w_i=w(\|x_i-x_K\|/h_K)>0$（紧支 Wendland 型或反距离，见 P4）：

$$
p_K=\Pi_K u=\arg\min_{p\in P_k}\sum_{x_i\in\mathcal P_K}w_i\big(p(x_i)-u_i\big)^2
\quad(\text{加权 LSQ，等价于矩匹配 } \textstyle\sum_i w_i(p(x_i)-u_i)x^\alpha=0\ \forall|\alpha|\le k).
$$

**单元能量（环三角形求积块，形状与 hke-1 族一致）**：

$$
E_K=\frac12\sum_{\tau\in\mathcal E_K}\sum_{q\in\mathcal Q_\tau}\omega_{\tau q}\,
\big[\nabla p_K(x_{\tau q})\big]^\mathsf T\Lambda(x_{\tau q})\big[\nabla p_K(x_{\tau q})\big],
\qquad \deg\mathcal Q_\tau\ \ge\ 2(k-1)+\deg\Lambda .
$$

- 求积规则同 hke-1：环三角形上次数精确规则（权重 $>0$，poised），$\Lambda$ 逐点采样，
  能量与矩阵共用同一求积。
- 全局能量 $E(u)=\sum_K E_K(u)$；$E_K=\frac12 u^\mathsf TB_K u$，$B_K$ = 加权 Gram 型
  （$\Pi_K$ 线性 ⇒ $\nabla p_K(x_q)=J_q u$，$B_K=\sum_q\omega J_q^\mathsf T\Lambda_qJ_q$）。
  $A=\sum_K B_K$，**构造对称**（$E$ 是标量二次型的 Hessian）。
- 每胞一个 $p_K$ 的变体（本 spec 主案）；逐环三角形各拟合一枚 $p_{K,\sigma}$ 也可行，
  核与一致性论证同构，不展开。

## 3. fluxRule（$F=\partial E/\partial u$ 的预期形式）

残差（顶点方程）$R_\nu=\partial E/\partial u_\nu=\sum_{K:\,x_\nu\in\mathcal P_K}[B_Ku]_\nu$，
即 **通量 = 物理通量 $\Lambda\nabla p_K$ 与共轭拟合基梯度的求积配对**：
$[B_Ku]_\nu=\sum_q\omega\,[\Lambda_q\nabla p_K(x_q)]\cdot\nabla p_K^{(\nu)}(x_q)$，
$p_K^{(\nu)}=\Pi_K(e_\nu)$。

**预期形式里没有「每面一个数」**：$\partial E_K/\partial u_\nu$ 聚合了所有以 $x_\nu$ 为 patch
节点的 cell，无法分解成本面 $\pm F$（§5）。矩阵 = Hessian 不变，通量定义 $F=\partial E/\partial u$
不变，变的是通量的**局部形态**。

## 4. id / name 适用范围

$k\ge3$，任意多边形网格（三角形/四边形/混合），$\Lambda\succeq\alpha I$；
patch 需 $P_k$-poised（设计矩阵列满秩，$\sigma_{\min}$ 红灯，§6）。

## 5. conservation（P1：逐面单值 + 两端反号——**降级交代**）

**逐面单值与两端反号在本候选不成立，原因是结构性的**：$E_K$ 依赖 patch 未知量（$\mathcal P_K$ 顶点），
超出本胞面变量集合 ⇒ recipe §3 本质判据「$E_K=E_K(\text{面变量})$」的前提被破坏；
每个顶点残差是多胞贡献之和，不存在 $F_{K,\sigma}=-F_{L,\sigma}$ 的单值面通量分解
（任何人为分解都不唯一）。**这是 §0 论证过的价格。**

**存活的守恒（P1 降级形态，recipe §5.3-2 口径）**：

1. **全局守恒/telescoping**：常数 $\in\ker A$（§6）+ 对称装配 ⇒
   $\mathbf 1^\mathsf T(Au-Q)=-\mathbf 1^\mathsf TQ$，离散散度定理全局成立。
2. **构造对称**：$A=A^\mathsf T$（Hessian，逐项可见）。
3. **若需局部守恒**：只能加通量重构后处理（超出能量结构，会破「矩阵=Hessian」；本候选明确不做）。

红灯（降级形态必须守住的两条）：$\|A-A^\mathsf T\|_\infty\le\varepsilon_{\mathrm{mach}}$；
$\big|\mathbf 1^\mathsf T(Au-Q)+\mathbf 1^\mathsf TQ\big|\le\varepsilon$。二者破 ⇒ **死**（实现坏，不是设计代价）。

## 6. kernel（P2：核刻画 + 稳定项/顶替论证）

### 6.1 顶替论证

Eq.7+Eq.11 高阶必断（recipe §5.1）；本候选顶替物 = **patch poisedness + 联合零模测试**：

- **逐胞**：$E_K=0\Rightarrow\nabla p_K=0\Rightarrow p_K=c_K$（求积 poised + $\Lambda\succ0$）。
  注意 LSQ 的盲空间：拟合为常数 $\not\Rightarrow$ 数据为常数（$P_k$ 以下的加权矩为零的数据模）。
- **联合**：$\ker A=\{u:\Pi_K u\in\mathbb R\ \forall K\}$。主张（**这是承重断言，未证**）：
  一环 patch、设计矩阵列满秩、网格连通 ⇒ $\ker A=$ 常数，$\dim=1$。
  - 可证子情形：Cartesian 网格 + 对称权重 ⇒ 平移不变 LSQ 的 Fourier 符号
    $\hat a(\theta)\asymp|\theta|^k$ 型非零（$\theta=0$ 除外）⇒ 核=常数。
  - 一般非结构网格：**开**（recipe §5.1 明言 unisolvency 对窄条/退化 patch/rank-deficient 拟合敏感）。
- **稳定项：默认不加**。VEM 式稳定化会引入参数、破坏 P4 空清单；守卫改用
  **秩守卫**（$\sigma_{\min}$ 检查 + 不合格 cell 降 $k$，recipe §5.1 修补 2）——
  这是运行时回退，不是格式参数。

### 6.2 可红灯承重断言

- **核维数**：`nullity(A)=1`（可容网格族逐个跑；**这是 hke-2 最可能死的地方**）。
- **poisedness**：缩放设计矩阵 $\sigma_{\min}\ge c>0$（chunkiness 记录随网格族）。
- **变异对照**：patch 缩成单胞（三角形 $n_K=3<10$）⇒ 设计矩阵秩 $<10$ ⇒ 复现红、
  零模断言红 —— 确认断言「能变红且指对位置」。

## 7. consistency（P3：多项式复现 ⇒ k 阶）

1. **LSQ 复现引理**：$u|_{\mathcal P_K}\in P_k$ 且设计矩阵列满秩 ⇒ 残差为 0 ⇒ $\Pi_K u=u$
   —— **对任意正权重成立**（权重不进一致性，只进条件数）。
2. ⇒ $u\in P_k$：$E_h(u,u)=\sum_K\frac12\int_K|\nabla u|^2_\Lambda=$ 真能量（求积精确）
   ⇒ 双线性型 $P_k\times P_k$ 精确。
3. ⇒ Bramble–Hilbert + LSQ 逼近性质（Deny–Lions，$\Pi_K$ 光滑依赖数据）：
   能量一致性 $O(h^k)|u|_{k+1}$；期望能量范数阶 $k$（验证波判定，不作已证）。
- 红灯：$P_k$ 测试场复现误差 $>10^{-12}$（相对）；光滑基准实测阶 $<k$。

## 8. parameters（P4：应为空或几何定标）

**唯一自由量 = patch 半径 $\rho h_K$ 与权重形状 $w$；论证它们是「条件数参数、不是精度参数」：**
LSQ 复现引理对**任意正权重**成立（§7.1）⇒ $\rho,w$ 不进一致性，只影响 $\sigma_{\min}$ 与带宽。
规范取法（几何定标）：$\rho=1.5$、Wendland 紧支权。P4 红灯：换权重族（反距离 ↔ Wendland ↔ 均匀）
复现测试与收敛阶**必须不变**；变了 ⇒ 复现测试失效或 LSQ 实现有错。

## 9. mathSketch（脱离 Lean 的完整数学论证）

**(i) LSQ 复现**：数据 = $P_k$ 场在 $\mathcal P_K$ 的采样 ⇒ 多项式本身残差 0；
列满秩 ⇒ 最小元唯一 = 该多项式。故 $k$ 阶矩精确是**代数恒等**，与权重、几何无关
（唯一前提是 poised）。

**(ii) 核的两层结构**：逐胞 $E_K=0\iff\nabla\Pi_Ku=0\iff\Pi_K u\in\mathbb R$；
全局 $\ker A=\bigcap_K\{u:\Pi_K u\in\mathbb R\}$。patch 重叠图连通时，常数模显然；
非常数零模 = 「每个 patch 上 $P_k$-内容都是常数」的全局数据模——在重叠图足够稠密时
直觉不存在，但**一般网格无证明**，故列为承重可红灯断言（§6.2）。Cartesian 情形的符号论证：
平移不变权重下 $\Pi_K$ 为卷积型投影，$\hat a(\theta)=\sum_{|\alpha|\le k}\cdots$ 的主部
$\asymp|\theta|^{2k}$（或按归一 $\asymp|\theta|^{2}$）非零 ⇒ $\theta\ne0$ 时能量 $>0$。

**(iii) 能量结构**：$E_K=\frac12 u^\mathsf TB_Ku$，$B_K=\sum_q\omega J_q^\mathsf T\Lambda_qJ_q$
—— 加权 Gram，对称半正定逐项可见；$\Lambda$ 逐点 SPD、权重 $>0$ ⇒ 凸性逐项保留。
矩阵=Hessian（先能量后矩阵的 SM-VFVM 纪律完整保留）。

**(iv) P1 为何降级**：$\Pi_K$ 读 $\mathcal P_K\not\subset K$ 的顶点 ⇒
$\partial E_K/\partial u_\nu$ 对 $x_\nu\in\mathcal P_K\setminus K$ 非零；
残差聚合多胞，面通量分解不唯一 ⇒ 「每面一组数、两端反号」无定义。
全局 telescoping 仍由 $\ker A\ni\mathbf 1$ + 对称装配给出。

**(v) 求积计数**：$\nabla p_K\in(P_{k-1})^2$ ⇒ 求积阶 $\ge2(k-1)+\deg\Lambda$；
一点采样对 $k\ge3$ 掉阶（recipe §5.2 静默失败）。能量与矩阵同规则。

**(vi) OP-1 规避**：同 hke-1 —— $B_K$ 非对角（patch 耦合 ⇒ 交叉项）⇒ 不属纯两点类；
变异：把 patch 缩到单面/单胞 ⇒ OP-1 缺口 $(h^3/6)(p'')^2$ 应复现。

**(vii) 收敛链**：复现 ⇒ 双线性型精确 ⇒ Bramble–Hilbert ⇒ 能量一致性 $O(h^k)$；
全局阶依赖椭圆正则性 + 对偶论证（验证波项，非本 spec 承诺）。

## 10. falsifiable（可证伪陈述：什么观测判死）

| # | 陈述 | 判死观测 |
|---|---|---|
| G1 | 联合核 = 常数（一环 patch、列满秩、连通） | 任一可容网格族 `nullity(A)>1` 且降 $k$/换权重救不回 ⇒ **死**（须加稳定项=设计变更） |
| G2 | patch poisedness 可达：$\sigma_{\min}\ge c$ on 可容族 | 规则网格上 $\sigma_{\min}\to0$ ⇒ **死**（stencil 几何不可用） |
| G3 | 全局守恒：$\mathbf 1^\mathsf T(Au-Q)=-\mathbf 1^\mathsf TQ$ 至机器精度 | 偏差 $>\varepsilon$ ⇒ **死**（实现坏） |
| G4 | 构造对称：$A=A^\mathsf T$ | $\|A-A^\mathsf T\|>\varepsilon$ ⇒ **死** |
| G5 | 复现阶 $\ge k$ | 光滑基准实测 $<k$（排除已记录退化）⇒ **死** |
| G6 | 权重不进一致性 | 换权重族使复现/阶变化 ⇒ **我的 P4 论断死** |
| G7 | （设计预期，非判死）$F_{K,\sigma}+F_{L,\sigma}\ne0$ 逐面 | 若逐面反号恰好成立 ⇒ 说明存在未发现的面局部结构（升级为发现，非死亡） |

## 11. mutation（变异点 → 应变红的断言）

| 改坏什么 | 应变红 | 备注 |
|---|---|---|
| patch 缩成单胞（三角形/四边形） | P3 复现 + poisedness（$\sigma_{\min}$）+ 核维数 | 设计矩阵秩不足的三联红 |
| patch 节点共线（人为窄条） | poisedness 断言 | recipe §5.1 退化 patch 的直接变异 |
| 权重取零/负（坏一处） | 常数出核 ⇒ $B_K\mathbf 1\ne0$ / `nullity(A)>1` | 常数模的变异检验 |
| 求积降为一点 / $\Lambda$ 单点 | P3 能量匹配（立方场） | 同 hke-1 |
| 装配只填下三角 | $A=A^\mathsf T$ 断言 | Hessian 纪律的变异 |
| 拟合矩阵故意秩亏但仍求逆（伪逆静默） | P3 复现 + 零模断言 | 「静默失败」检测：必须报红，不许 `continue` |
