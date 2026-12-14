# lsf-1：纯强形式 LSFEM 残差能 + 面跳一致性项（第二种能量形状）

> 角度：**PDE 残差平方和**能量族（不是梯度能 $G^{\mathsf T}\Lambda G$）。对照 aug-2（LS 恢复拟合缺陷
> +梯度能）：本候选的能量密度是 $(\nabla\cdot(\Lambda\nabla p)-f)^2$ 本身，物理梯度能一项不进。
> 证据基线同 REGISTRY；round-1 三节教训（ring-hi1 / mimetic-flux / aug-cond）：
> **每步复现主张逐字推导、见证显式、"能量极小⇔EL 驻值"不自动成立**——本 spec 的 P3 七步链
> 逐步给理由，不跳步；未证死的主张只进 falsifiable，不进结论。
> 姊妹候选 `lsf-2`（守恒增强）显式利用本候选的结构引理（常数盲性）。

## id

`lsf-1`

## name

强形式最小二乘残差能（$\int(\nabla\cdot(\Lambda\nabla p)-f)^2$）+ 面跳一致性项，静态凝聚到单元平均

## energy（显式式）

记号：胞 $K$，面 $\sigma=K|L$，$q:=-\Lambda\nabla p$（物理通量约定：$-\nabla\cdot q=f$）；
跳跃 $[p]_\sigma:=p_K|_\sigma-p_L|_\sigma$（定向 $K\to L$；边界 Dirichlet 面取 $[p]_\sigma:=p_K|_\sigma-g_D$）；
$[q\cdot\hat n]_\sigma:=q_K\cdot\hat n_\sigma-q_L\cdot\hat n_\sigma$（$\hat n_\sigma$ 固定 $K\to L$）。
全局未知 $u=(\bar u_K)$（单元平均，守恒量）；容许集

$$\mathcal A(u):=\Big\{p=(p_K):\ p_K\in P_k,\ \tfrac1{|K|}\int_K p_K=\bar u_K\ \forall K\Big\}.$$

增广能量（面支撑两项 + 边界项）：

$$\hat E(p)=\underbrace{\sum_K\int_K\big(\nabla\cdot(\Lambda_K\nabla p_K)-f\big)^2 dx}_{\text{PDE 残差平方和}}
+\underbrace{\sum_\sigma a_\sigma\int_\sigma [p]_\sigma^2\,ds}_{\text{面跳一致性项}}
+\underbrace{\sum_\sigma b_\sigma\int_\sigma [q\cdot\hat n]_\sigma^2\,ds}_{\text{面平衡项（可选）}}
+\ \text{BC 项},\qquad
\boxed{\ E(u):=\min_{p\in\mathcal A(u)}\hat E(p)\ }$$

- **默认 $b_\sigma=0$**：$b$ 项在材料界面 $[\Lambda]\ne0$ 处破坏 P3 精确复现（consistency §4 给逐字
  下界；mutation M2 量化），但能收紧 P2 核（kernel §2）——**P2/P3 直接冲突，见 mathSketch §5**。
- $k\ge2$ 硬要求：$k=1$ 时 $\nabla\cdot(\Lambda\nabla P_1)\equiv0$，残差 $=-f$ 与 $p$ 无关（M4）。

## variables

| 变量 | 角色 | 个数 |
|---|---|---|
| $\bar u_K$ | 单元平均，**守恒量**，全局 DOF（凝聚后仅存未知量） | 1/胞 |
| $p_K\in P_k$ | 辅助变量：分片局部多项式，受均值约束 $\frac1{|K|}\int_Kp_K=\bar u_K$ | $\dim P_k$/胞 |

无面自由度：$q=-\Lambda\nabla p$ 由 $p$ 派生（lsf-2 才升为独立变量）。

## fluxRule（$F=\partial E/\partial u$，链式法则 + 常数模检验，逐字四步）

拉格朗日函数 $\mathcal L(p,\mu)=\hat E(p)-\sum_K\mu_K\big(\tfrac1{|K|}\int_Kp_K-\bar u_K\big)$。

1. **包络**：$u$ 只经均值约束进入 ⇒ $\partial E/\partial\bar u_K=\mu_K$（约束乘子）。
2. **驻点式**：$\forall\varphi\in\bigoplus P_k$：$\delta_p\hat E(\varphi)=\sum_K\mu_K\tfrac1{|K|}\int_K\varphi_K$。
3. **常数模检验**（取 $\varphi=\mathbf 1$ 于 $P_K$、其余 0）：
   - 残差项：$2\int_K R(p_K)\,\nabla\cdot(\Lambda\nabla\mathbf 1)=0$（$\nabla\mathbf 1=0$，恒等式非近似）；
   - $b$ 项：$\delta[q\cdot\hat n]=-\Lambda\nabla\varphi\cdot\hat n=0$（梯度杀常数）；
   - $a$ 项：$\delta[p]_\sigma=\varepsilon_{K\sigma}\mathbf 1|_\sigma$ ⇒ 贡献 $\varepsilon_{K\sigma}\,2a_\sigma\int_\sigma[p]_\sigma$；
   - 右端：$\mu_K\cdot\tfrac1{|K|}|K|=\mu_K$（**无 $|K|$ 残留**，aug-cond 的 $1/|K|$ 定标死法不在此出现）。
4. 代回：

$$\boxed{\ \frac{\partial E}{\partial\bar u_K}=\mu_K=\sum_{\sigma\subset\partial K}\varepsilon_{K\sigma}F_\sigma,\qquad
F_\sigma=2a_\sigma\int_\sigma[p]_\sigma^*\,ds\ }$$

（$p^*=\arg\min$；边界面 $F_\sigma=2a_\sigma\int_\sigma(p_K^*-g_D)$。）

## conservation (P1，生死题——两口径分别裁决)

**（甲）结构口径（aug-2 口径：面支撑 + 两端反号）：活，且是恒等式级。**
$F_\sigma=2a_\sigma\int_\sigma[p]_\sigma$：①支撑恰在 $\sigma$（只用两侧迹）；②$[p]_\sigma$ 在 $K\leftrightarrow L$
下变号 ⇒ $F_{L,\sigma}=-F_{K,\sigma}$ **恒等**（非"解上成立"）；③逐面望远镜
$\sum_K\mu_K=\sum_{\partial\Omega}F_\sigma$。fluxRule 四步即完整推导，无跳步。

**（乙）物理口径（$F_\sigma=$ 物理通量 $|σ|\hat n\cdot\Lambda\nabla u$）：死。**
精确数据 $p^*=u_{ex}$ 处 $[p^*]_\sigma=0$ ⇒ $F_\sigma\equiv0$，而物理通量一般 $\ne0$：
$F$ 是**缺陷通量**（consistency-defect flux），携带的是"迹失配"而非质量/能量流。
守恒形式是真的，守恒的物理内容是空的（解上平衡读作 $0=0$）。

**（丙）stencil 口径：全局。** $p^*$ 是耦合极小化（$A^{-1}$ 块三对角逆）的全局对象，
$F_\sigma(u)$ 依赖整个 $u$——与 aug-2 F-3 同款雾区，实用一环局部性未证。

**生死题结论**：面局部+反号（结构口径）**成立且逐字推导**；但物理通量口径死、stencil 全局。
验证波须同时测（甲）（乙），防"绿因为死"（FAILURES 审计 A6 教训：断言方向必须显式）。

## kernel (P2，残差能的核刻画)

$\ker$（无 BC 项，$f=0$）$=\{\,\overline w:\ w\in D_h\,\}$，其中
$D_h=\{w:\ w_K\in P_k,\ \nabla\cdot(\Lambda_K\nabla w_K)=0,\ [w]_\sigma=0,\ [q_w\cdot\hat n]_\sigma=0\ (\text{仅当 }b>0)\,\}$。

1. **包含**：$w\in D_h$ ⇒ $p=w\cdot t$ 使 $\hat E=0$ 且 $\overline{w}\,t\in\ker$（平方和结构，逐项归零）。
2. **反向**：$E(u)=0$ ⇒ 存 $p$ 逐项归零 ⇒ $p\in D_h$ ⇒ $u=\bar p$。故 $\ker=\overline{D_h}$ **恰**。
3. **$\Lambda$ 常数、$b>0$**：$p\in C^0$、分片 $P_k$、弱调和（$b$ 项给 $[q\cdot\hat n]=0$ ⇒ 全局弱解）
   ⇒ 全局光滑 ⇒ 解析延拓给出**单一全局多项式** ⇒ $D_h=H_k$（2D 调和多项式 $\deg\le k$），
   $\dim=2k+1$（$k=2$：$\{1,x,y,x^2-y^2,xy\}$）。
4. **$\Lambda$ 分片常数 / $b=0$ 时核更肥**（显式 kink 见证）：界面 $x=0$，
   $w=x$（左）、$w=\alpha x$（右）：$[w]=0$、逐胞调和；$b>0$ 钉死 $\alpha=\Lambda_L/\Lambda_R$（物理 kink，
   仍是核元、$\notin H_k$）；$b=0$ 则 $\alpha$ 任意 ⇒ 每条材料界面至少加 1 维。

**裁决**：$\dim\ker\ge2k+1\gg1$，含常数**与线性场**（能量连 $\nabla u$ 都看不见）——
pool 口径 $\ker=\mathrm{span}\{\mathbf 1\}$ **死**。BC 项可把核压到 0（BVP 唯一性），
但 interior 算子的肥核是残差能形状的结构属性。副产物：$f=0$ 无 BC 时格式解集是
$2k+1$ 维族 ⇒ 欠定，须 BC 项补定——与核刻画同源。

## consistency (P3，逐字七步，不跳步)

**主张 P3(k)：$u_{ex}\in P_k$（单全局多项式）⇒ 精确复现。**
条件：$\Lambda$ 分片常数（材料界面对齐）；$b_\sigma=0$ 或 $[\Lambda]|_\sigma=0$。

1. 取见证 $p^{ex}:=u_{ex}|_K\in P_k$（$u_{ex}\in P_k$ ⇒ 限制仍在 $P_k$）。
2. 均值约束：$\tfrac1{|K|}\int_Kp^{ex}_K=\bar u^{ex}_K$ **按 $u$ 的定义成立**（$u$ 就是均值数据）⇒ $p^{ex}\in\mathcal A(\bar u^{ex})$。
3. 残差归零：$R(p^{ex}_K)=\nabla\cdot(\Lambda_K\nabla u_{ex})-f$，由制造解定义 $f:=\nabla\cdot(\Lambda\nabla u_{ex})$ ⇒ $R\equiv0$ 逐胞。
4. 面跳归零：$u_{ex}$ 单全局多项式 ⇒ $[p^{ex}]_\sigma=0$、$\nabla u_{ex}$ 单值 ⇒ $[q\cdot\hat n]_\sigma=-[\Lambda]\nabla u_{ex}\cdot\hat n=0$（$[\Lambda]=0$ 或 $b=0$ 时该项不进能量）。
5. BC 项归零：$g_D:=u_{ex}|_{\partial}$ ⇒ $[p^{ex}]-g_D=0$。
6. 于是 $\hat E(p^{ex})=0$；平方和 ⇒ $\hat E\ge0$ ⇒ $E(\bar u^{ex})=0=\min$，**$\bar u^{ex}\in\arg\min$**。
   （注意：此处用"$0=$ 全局最小"直接得驻点，**不经过"极小⇔EL"**——aug-cond 死因规避；
   也不需要 $\exists\mu,Ap=C^{\mathsf T}\mu$ 那一步。）
7. **唯一性**（复现=恰此解）：$E(u)=0\Rightarrow p\in D_h$+特解 ⇒ $p=u_{ex}$（弱解唯一，
   需 BC 项 + kernel §3 条件）⇒ $\arg\min=\{\bar u^{ex}\}$。$b=0$ 且 $[\Lambda]\ne0$ 时唯一性
   失效（kink 核元）⇒ 该配置下只主张"$\bar u^{ex}\in\arg\min$"，唯一性显式降级。

**主张 P3(k+1)：不做。** 显式下界（逐字）：$u_{ex}=x^{k+1}$（2D，$\Lambda$ 常数），
$f=\Lambda(k+1)k\,x^{k-1}$；$p\in P_k$ ⇒ $\nabla\cdot(\Lambda\nabla p)=\Lambda\Delta p\in\Lambda P_{k-2}$；
$x^{k-1}\notin P_{k-2}$（次数）⇒ $\int_K R^2\ge\Lambda^2(k+1)^2k^2\,\mathrm{dist}(x^{k-1},P_{k-2})^2_{L^2(K)}>0$
⇒ $E(\bar u^{ex})>0$：**无零能量复现**。但 $E>0$ 本身**不证明** $\bar u^{ex}$ 非驻点
（round-1 纪律：不许跳这一步）⇒ "驻点级复现也死"只立为 falsifiable #5（最小 patch 数值见证，预期死）。
**零能量复现度恰为 $k$**；对比面矩族的理想 $k+1$，残差能形状付一阶。

## parameters (P4，非空，诚实标注)

- $a_\sigma$：面跳权重。设计猜测 $a_\sigma=\hat\alpha\,\max(\Lambda_K,\Lambda_L)/h_\sigma$，
  $\hat\alpha=\Theta(1)$；**精确归一未证**（雾区 F-1，同 aug-2 F-1 弱点）。
  $a\to\infty$ 极限 = $C^0$ 罚化；有限 $a$ 时迹失配 $O(a^{-1})$。
- $b_\sigma$：默认 0（P3 代价）；启用时 $b_\sigma=\hat\beta h_\sigma/\Lambda_\sigma$ 量级待定。
- BC 权重（Dirichlet/Neumann 罚系数）。
- 条件数：残差项含四阶型算子平方 ⇒ $\kappa=O(h^{-4})$ 量级（LS 标准代价），雾区 F-4。

## mathSketch（脱离 Lean 的数学论证）

**§1 常数盲性引理（族级结构根）。** 残差项 $\nabla\cdot(\Lambda\nabla(p+c))=\nabla\cdot(\Lambda\nabla p)$、
$b$ 项 $q(p+c)=q(p)$ ⇒ **残差能形状对每胞常数平移逐项不变**。$u$ 只经均值约束（=常数模）
进入 ⇒ $u$ 层的一切信息只能从看见 $p$ 本身（而非 $\nabla p$）的面项流出——
本族 $u$-通道**唯一**入口是 $[p]$ 跳项。这是 fluxRule / P1 / lsf-2 全部结论的共同根。

**§2 P1 四步推导** = fluxRule 节，不重复。关键点：$\mu_K=\sum_\sigma\varepsilon F_\sigma$ 中
$F_\sigma$ 无 $1/|K|$ 因子（均值约束写成 $\tfrac1{|K|}\int p=u$ ⇒ 常数模检验右端恰为 $\mu_K$）——
aug-cond 的"定标不自洽"死法在此被构造性避开，**但须在验证波回归**（M5）。

**§3 核刻画** = kernel 节 1–4；解析延拓步：$p$ 全局弱调和 ⇒ $p\in C^\infty$；
$p|_K$ 多项式 + 光滑 ⇒ 相邻胞多项式在共享面全导数相等 ⇒ 同一多项式 ⇒ 全局单多项式。

**§4 P3 七步** = consistency 节；每步给理由，见证 $p^{ex}$ 显式（mimetic-flux 教训：缺一必要条件
就塌，故第 4 步把 $[\Lambda]$ 条件写死进主张）。

**§5 P2/P3 直接冲突（本候选最有价值的结构事实）。** $b$ 项收紧核（禁 kink 核元）却在材料界面
杀掉 P3 精确复现（$[\ q\cdot\hat n\ ]=-[\Lambda]\nabla u_{ex}\cdot\hat n\ne0$）；$b=0$ 保 P3 却放肥核。
残差能形状里**核控制与界面复现不可兼得**（至少对 $b$-罚这条路）。

**§6 文献边界。** "LSFEM 非局部守恒"是已知弱点（工程共识）；本 spec 的增量是：
(i) 结构口径 P1 恒等式（缺陷通量）逐字成立；(ii) 物理通量口径死因精确到"$E=0$ 处 $F=0$"；
(iii) 核 = 离散调和场（$2k+1$ 起）的显式刻画。新颖性薄，卖点在机器可判。

**雾区**：F-1 $a_\sigma$ 归一；F-2 $F_\sigma$ stencil 全局（一环局部性未证）；F-3 条件数 $O(h^{-4})$
与 $a\to\infty$ 窗口；F-4 变系数 $\Lambda(x)$（非分片常数）下 P3 第 3 步的 $f$ 口径。

## falsifiable（可证伪陈述）

1. **P1 结构**：随机多边形族，逐面测 $|F_{K,\sigma}+F_{L,\sigma}|<10^{-12}$（恒等式）⇒ 若红，本 spec
   fluxRule 推导死（预期绿；M1 必须能把它变红）。
2. **P1 物理（防"绿因为死"）**：$u_{ex}=x^2$，测 $|F_\sigma(\bar u^{ex})|$：应 $<10^{-12}$ 而
   $|\int_\sigma q\cdot\hat n|>0$ ⇒ 固化"缺陷通量"断言；若 $F$ 与物理通量同号同量级 ⇒ §1 引理错，死。
3. **P2 nullity**：$\Lambda$ 常数 ⇒ interior 核维数 $=2k+1$（$k=2$：5）；$b=0$+两材料区 ⇒ $>2k+1$
   （kink 模，$\ge6$）；核维数 $<2k+1$ 或 $\neq$ 两值 ⇒ 核刻画死。
4. **P3(k)**：quad/tri/kerhaw、$n=4..32$、$u_{ex}\in P_k$、$b=0$：$\max|\bar u^h-\bar u^{ex}|<10^{-12}$；
   红 ⇒ 七步链断（逐步二分定位）。
5. **P3(k+1) 驻点级**：$u_{ex}=x^{k+1}$ 最小 patch，$\|\mu(\bar u^{ex})\|_\infty>10^{-12}$（预期红=复现死）；
   若绿（$\bar u^{ex}$ 真是驻点）⇒ "复现度恰 $k$"降级为"零能量度恰 $k$"，须重述。
6. **M2 回归**：$b>0$ 于 $[\Lambda]\ne0$ 面 ⇒ 断言 4 必红（缺口 $\propto|[\Lambda]\nabla u\cdot\hat n|$）。

## mutation（变异点）

- **M1**：$a$ 项面支撑 → 胞支撑（如 $\sum_K\int_K(p_K-Q_K\bar u)^2$）⇒ 断言 1 必红（$F$ 失去单值反号）；
  断言 3 nullity 可能仍绿——对照即"核口径 ≠ 守恒口径"。
- **M2**：$b_\sigma>0$ 铺到材料界面 ⇒ 断言 4/6 必红（P3 与核收紧的冲突实证）。
- **M3**：$b=0$、双材料区 ⇒ 断言 3 必红（nullity 越过 $2k+1$，kink 模计数）。
- **M4**：$k=1$ ⇒ 残差 $=-f$ 与 $p$ 无关，核 $=$ 全部 $P_1$ 均值像（$\dim=3N$）⇒ 断言 3 必红；
  固化 "$k\ge2$" 硬要求。
- **M5**：均值约束误写成 $\int_Kp_K=\bar u_K$（漏 $1/|K|$）⇒ $F$ 带 $1/|K|$ 因子、
  $|K|\ne|L|$ 时反号断言红——aug-cond 定标死法的活体回归。
