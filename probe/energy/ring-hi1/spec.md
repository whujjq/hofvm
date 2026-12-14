# ring-hi1 — 环三角形 P2 梯度能量（SM-VFVM 的严格升阶）

> 构造者 round=1。四义务 P1–P4 口径见 `README.md` §1；参考范例 `~/AI/SM-VFVM-cm/README.md` §1.2–1.3。
> 本文先给脱离 Lean 的数学论证（规则 1），可证伪陈述与变异点在 §8–9，雾区在 §10。

## 0. 定位（诚实标注）

- 本候选 = SM-VFVM 环三角形线性梯度能量（精确复现仿射，二阶）的 **P2 升阶**：
  把每个环三角形上的仿射重构 $G_{K,\sigma}$ 换成过 6 个面基数据的唯一 P2 梯度。
- **控制组声明**：在三角形网格上，本能量二次型与「胞心劈分网格 $\mathcal T^*$ 上的 P2 协调 FEM 刚度阵」
  数学同构 ⇒ **新颖性 = 0**。它的价值是 (a) 证明「能量→通量=∂E/∂u→矩阵=Hessian」模板在 P1–P4
  全绿时的基准形态；(b) 作为 aug-cond / mimetic-flux 的误差与代价对照。不得把本候选当新颖性主张。

## 1. 网格与面基变量

劈分 $\mathcal T^*$：胞 $K$ 以胞心 $x_K$ 连顶点劈成 $n_K$ 个环三角形 $T_{K,\sigma}=\triangle(x_K,x_\nu,x_{\nu^+})$
（SM-VFVM Eq.3 同源）。$\mathcal T^*$ 的棱 = primal 棱 $\sigma$ ∪ 轴辐 $(x_K,x_\nu)$。

**自由度（面基变量的原像）**：

| 层 | 量 | 共享范围 |
|---|---|---|
| 顶点值 | $u_\nu$ | 全局 |
| primal 棱中点值 | $m_\sigma$ | 全局（两胞共享，单值） |
| 胞心值 | $b_K$、轴辐中点值 | 胞内私有（环三角形间共享，保证胞内 $C^0$） |
| FV 单元均值 | $u_K$（全局未知，反解替换 $b_K$） | 全局 |

**面基变量**：对每条 $\mathcal T^*$ 棱 $e=(a,b)$（中点 $m_e$）：
$$\delta_e=u_a-u_b,\qquad \kappa_e=u_a-2u_{m_e}+u_b .$$
每个环三角形 $T$ 的 6 个点值（3 角 + 3 棱中点）与 $(\delta_e,\kappa_e)_{e\subset\partial T}$（6 个量）
是**仿射双射**，故局部 P2 多项式 $p_T$ 由面基变量唯一确定，且沿棱的中心差分 $\delta_e/|e|$ 与
二阶差分 $\kappa_e$ 对二次场**精确**（中心差分在中点处对二次精确，$\kappa_e=q''|e|^2/2$）。

均值约束（FV 口径的桥）：$u_K=\frac1{|K|}\int_K p_K$，其中 $p_K$ = 胞内 $C^0$-分片 P2（各环三角形
$C^0$ 拼接；棱迹是二次多项式，3 个共享值唯一 ⇒ 相邻环三角形自动同迹）。该等式对 $(b_K,\text{其余 dof})$
是仿射的且 $\partial u_K/\partial b_K\neq0$ ⇒ 可反解 $b_K=$ affine$(u_K,\dots)$，全局未知换为 $u_K$。

## 2. 能量公式（面基变量上的二次型）

$$\boxed{\;E(u)=\sum_{T\in\mathcal T^*}E_T,\qquad
E_T=\frac12\int_T \nabla p_T^{\mathsf T}\Lambda_T\nabla p_T\,dx\;}$$

- $p_T$ = 过 $T$ 六点值的唯一 P2；$\nabla p_T$ 在 $T$ 上仿射。
- $\Lambda_T=\Lambda(x_T)$（环三角形重心冻结，SM-VFVM Eq.3 同口径；精确积分见雾区）。
- $\nabla p^\mathsf T}\Lambda\nabla p$ 是二次多项式 ⇒ **3 点三角形求积精确 ⇒ 零求积误差（W6 不复活）**。
- 记 $\delta=Du$（全部 $(\delta_e,\kappa_e)$ 拼成的向量），$E=\frac12\delta^{\mathsf T}K\delta$，
  $K=\sum_T D_T^{\mathsf T}H_TD_T$，$H_T=\partial^2E_T/\partial\delta_T^2\;(=|T|\,A_T^\mathsf T\Lambda A_T$ 型，显式可算）。
  均值约束的反解是仿射代换 ⇒ 对 $(u_K,u_\nu,m_\sigma)$ 仍是二次型，Hessian 对称白送。

## 3. F=∂E/∂u 的推导（链式法则）

$$F=\frac{\partial E}{\partial u}=D^{\mathsf T}\frac{\partial E}{\partial\delta}=D^{\mathsf T}(K\delta).$$

对单条棱 $e$：$f_e:=\partial E/\partial\delta_e=(K\delta)_e$ 是**一个标量**。端点进链式法则的
Jacobi 矩阵 $\partial\delta_e/\partial u$ 在 $a$ 端是 $+1$、$b$ 端是 $-1$（$\kappa_e$ 同理），
故每个顶点/棱中点方程里 $f_e$ 以 $\epsilon_{\nu,e}=\pm1$ 出现——这就是 SM-VFVM Eq.16 的机制，逐棱精确。

**FV 方程**（三类，互相相容，等价于 P2 FEM 稳定方程的变量重写）：
1. 顶点：$\sum_{e\ni\nu}\epsilon_{\nu,e}f_e=Q_\nu(f)$（对偶胞源项，SM-VFVM Eq.20 口径）；
2. 棱中点：$\sum_{e\ni m}\epsilon f_e=Q_m(f)$；
3. 胞均值：$\partial E/\partial u_K=f_K|K|$（精确胞平衡，由均值约束的乘子恒等式给出）。

## 4. P1 守恒机制（为何两端反号）

能量全部经面基变量 $(\delta_e,\kappa_e)$ 依赖 $u$ ⇒ $F=D^{\mathsf T}(\partial E/\partial\delta)$，
**没有非面局部项**。每条棱的通量是单个标量 $f_e$，两端各以 $\pm1$ 进入自己的方程：
$\hat F_{a,e}+\hat F_{b,e}=0$ 机器精度恒等（不是抵消，是同一个数）。全局守恒 = 望远镜和。
红灯断言：$\|F-D^{\mathsf T}(K\delta)\|_\infty=0$（构造恒等）；$\hat F_{a,e}+\hat F_{b,e}$ 逐棱 < 1e-12。

## 5. P2 核分析

$E=0\iff\nabla p_T=0\ \forall T\iff p_T$ 逐环三角形为常数；共享 dof（顶点、primal 棱中点、
胞心）传递连通 ⇒ **连通网格上核恰 = 全局常数**，无棋盘模（能量只看梯度，常数模被 Dirichlet/均值
约束定死）。SPD：凸二次型 + 核恰为常数 ⇒ 去常数模后正定。常数对 $h$ 一致：$\mathcal T^*$ 上 P2 FEM
的形状正则强制性（$\lambda_{\min}\ge c\,\Lambda_{\min}h^{-2}$，$c$ 只依赖形状正则类）——
标准理论，显式常数待补（雾区 E3）。

## 6. P3 高阶一致性

$p_T$ 对二次场逐点精确（6 点唯一插值）⇒ P2 复现残差 = 机器精度；一致性阶 ≥ 3（P2 FEM 标准估计：
$L^2\,O(h^3)$，$H^1\,O(h^2)$；顶点/棱中点方程的截断残差 $O(h^3)$）。名义收敛阶：离散 $L^2$ 3 阶。
**注意**：源项求积 $Q_\nu(f)$ 若只用对偶胞中点值可能拉低阶（雾区 E1，须实验裁决）。

## 7. P4 参数清单

**空**。能量只含几何（$S_{K,\sigma},|T|,x_T$）与 $\Lambda$（积分核）；无罚参数、无手调常数。

## 8. 可证伪陈述（什么观测判死）

1. **P1**：任一 $\mathcal T^*$ 棱上 $|\hat F_a+\hat F_b|>10^{-12}$，或 $F\neq D^{\mathsf T}K\delta$ ⇒ 候选死（构造被破坏）。
2. **P3**：制造解 $u\in P_2$ 复现残差 $>10^{-9}$，或 quad/tri/kerhaw 三族末段离散 $L^2$ 率 $<3$ ⇒
   「高阶」主张死（降级为纯控制组）。四边形/多边形胞上环三角形劈分若使均值约束反解
   $b_K$ 系数退化（$\partial u_K/\partial b_K=0$）⇒ 该胞族死。
3. **P2**：$\lambda_{\min}$ 随细化系统性衰减（非 $h^{-2}$ 标度）或棋盘模搜索命中零模 ⇒ 死。
4. **对照价值判死**：若与 P2 FEM 的算子等价核验失败（顶点方程残差不一致）⇒ 连对照组都算错了，整候选作废。

## 9. 变异点（改坏什么应使哪条断言变红）

| 变异 | 应变红的断言 |
|---|---|
| 把某环三角形的 $\delta_e$ 取向反号（$u_a-u_b\to u_b-u_a$） | P1 端点反对称断言（逐棱 ±1 结构断裂） |
| 均值约束丢 $\frac12\mathrm{tr}(H\Sigma_K)$ 类修正（直接令 $b_K=u_K$） | P3 复现断言（复现差 = 二阶均值修正量） |
| 局部 $H_T$ 改一个 off-diagonal（破坏对称） | 「矩阵 = Hessian」对称断言 $\|K-K^{\mathsf T}\|=0$ |
| 环三角形面积权重 $S_{K,\sigma}\to S_{K,\sigma}(1+\epsilon)$ 逐环不一致 | P2（核不再恰为常数）/P3（复现差） |

## 10. 雾区（不弱化义务，如实标注）

- **E1 源项求积**：$Q_\nu(f)$ 用对偶胞中点（SM-VFVM Eq.20）还是精确荷载 $(f,\varphi)$；
  两者误差常数与阶可能不同，须实验裁决（一次一变量）。
- **E2 边界**：Dirichlet 取 $u_b$ 在顶点/棱中点的点值（边界 dof 消去）；边界棱中点值精度依赖
  $u_b$ 的可计算性（解析 $u_b$ 给点值即可）。
- **E3 常数显式化**：$\lambda_{\min}$ 的 $h$-一致常数只引了标准 P2 FEM 理论，未在本仓库证出；
  Lean 化前需补显式形状正则假设（记入 assumption-ledger 时不得偷换成 $h$-依赖常数）。
- **E4 变系数 $\Lambda$**：环三角形重心冻结 vs 精确积分；冻结只影响常数不影响阶（预期），
  但各向异性 $\Lambda$ 下冻结的失真幅度未测。
- **E5 多边形胞**：环三角形劈分对凹胞可能退化（SM-VFVM 要求星形 w.r.t. $x_K$）；
  凹胞处理（劈分修正或排除）未定。
