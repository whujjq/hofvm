# aug-cond — 增广能量 + 静态凝聚（单元均值 + 单值面迹，无罚）

> 构造者 round=1。四义务 P1–P4 口径见 `README.md` §1。本文先给脱离 Lean 的数学论证（规则 1）。

## 0. 定位（诚实标注）

- Direction B（混合通量均衡）的能量化写法：全局未知 = **单元均值 $u_K$ + 单值面迹均值 $v_\sigma$**，
  胞内高阶信息全部在**约束极小（= 静态凝聚）**里消去。
- 直接移除旧主线三个结构性弱点：**W1**（LS 恢复/unisolvency 补丁——被约束极小取代，良定性由
  维数计数给出）、**W3**（非对称算子——Hessian 白送）、**W4**（罚脆弱——**根本没有罚项**，
  耦合全靠共享面变量）。
- 新颖性诚实标注：结构上是 HDG/HHO 混合化的能量写法（设计研究评分表：B 方向区分度 1/5）；
  本候选的价值是「无罚、凸、核恰为常数、守恒是驻值恒等式」的强义务通过者，不是新颖性主张。
- 回应设计研究 §3A 的关键义务「对称能量矩阵不自动给局部单值守恒」：本候选的回答是
  **守恒从共享面变量 $v_\sigma$ 的驻值条件里出来**（§4），这是与 A 方向的本质区别。

## 1. 面基变量

- 全局未知：$u_K$（单元均值，FV 口径）；$v_\sigma$（面迹均值，**两胞共享的单值变量**）。
- 胞内空间：$P_r(K)$，取 $r=2$（三角形 $\dim P_2=6$，四边形用 $Q_2$，$\dim=9$；一般多边形见雾区 F1）。
- 胞内约束仿射集：
$$\mathcal A_K(u,v)=\Bigl\{p\in P_r(K):\ \frac1{|K|}\int_K p=u_K,\quad \frac1{|\sigma|}\int_\sigma p=v_\sigma\ \forall\sigma\subset\partial K\Bigr\}.$$
- 增广能量（约束极小 = 消去 $\dim P_r-1-\#\text{faces}$ 个胞内自由度）：
$$\widehat E(u,v)=\sum_K\ \min_{p\in\mathcal A_K(u,v)}\ E_K(p),\qquad
E_K(p)=\frac12\int_K\nabla p^{\mathsf T}\Lambda\nabla p\,dx .$$

良定性：约束泛函 $\{\frac1{|K|}\int_K,\ \frac1{|\sigma|}\int_\sigma\}$ 在 $P_r(K)$ 上线性无关
（$r=2$：三角形 $6\ge4$，四边形 $Q_2:9\ge5$）⇒ $\mathcal A_K$ 非空仿射；$E_K$ 的核 = 常数
（Poincaré），被均值约束定死 ⇒ **极小值存在唯一**，$\widehat E$ 是 $(u,v)$ 的凸二次型。

## 2. ∂E/∂u 的推导（包络定理 + 乘子）

拉格朗日：$\mathcal L=E_K(p)-\lambda_0\bigl(\frac1{|K|}\int_Kp-u_K\bigr)-\sum_\sigma\lambda_\sigma\bigl(\frac1{|\sigma|}\int_\sigma p-v_\sigma\bigr)$。
胞内驻值：对一切 $\delta p\in P_r(K)$，
$$\int_K\nabla p_K^{\mathsf T}\Lambda\nabla\delta p
=\frac{\lambda_0}{|K|}\int_K\delta p+\sum_\sigma\frac{\lambda_\sigma}{|\sigma|}\int_\sigma\delta p. \tag{EL}$$
包络定理：$\partial\widehat E/\partial u_K=\lambda_0$，$\partial\widehat E/\partial v_\sigma=\lambda^K_\sigma+\lambda^L_\sigma$。

**乘子即通量**：在 (EL) 中取 $\delta p\equiv1$（常数 $\in P_r$）：
$$0=\lambda_0+\frac1{|K|}\sum_\sigma\lambda_\sigma
\quad\Longrightarrow\quad \lambda_0=-\frac1{|K|}\sum_\sigma\lambda_\sigma. \tag{I}$$
定义面通量 $\hat F_{K,\sigma}:=-\lambda^K_\sigma/|K|$（把面均值约束对能量的「拉力」换算成通量）。

## 3. FV 方程与 flux rule

求解 $\partial\widehat E/\partial u_K=f_K|K|$、$\partial\widehat E/\partial v_\sigma=0$，即

- **胞平衡**：$\lambda_0=f_K|K|$，代入 (I)：
$$\boxed{\ \sum_{\sigma\subset\partial K}|\sigma|\,\hat F_{K,\sigma}=f_K|K|\ }$$
（精确 FV 平衡；把 (EL) 的边界项识别为 $\int_\sigma\Lambda\nabla p_K\!\cdot\! n_K$ 时，
$\hat F_{K,\sigma}=\frac1{|\sigma|}\int_\sigma\Lambda\nabla p_K\!\cdot\!n_K\,dS$——即面平均法向通量，
当 $-\nabla\!\cdot\!(\Lambda\nabla p_K)=0$ 于 $K$ 时乘子与边界通量逐点同一；一般情形是解释层，
红灯直接检验恒等式本身，见雾区 F3）。

- **面通量规则**：$F=\partial\widehat E/\partial u$ 整理为 $\hat F_{K,\sigma}=-\lambda^K_\sigma/|K|$，
  单值面通量由乘子给出。

## 4. P1 守恒机制（为何两胞反号）

$\partial\widehat E/\partial v_\sigma=\lambda^K_\sigma+\lambda^L_\sigma=0$（共享面变量的驻值
= 链式法则）⇒ $\hat F_{K,\sigma}+\hat F_{L,\sigma}=0$ **逐面机器精度恒等**：一个数、两个符号。
全局守恒望远镜和免费。红灯断言：$\max_\sigma|\hat F_{K,\sigma}+\hat F_{L,\sigma}|<10^{-12}$；
$\partial\widehat E/\partial u$ 非面局部项 = 0。

## 5. P2 核分析

$\widehat E=0\iff$ 每胞 $p_K\equiv c_K$（零梯度）；均值约束 ⇒ $c_K=u_K$；面迹约束 ⇒
$v_\sigma=c_K=c_L$ 相邻全等 ⇒ 连通网格上 $(u,v)$ 核 = 全局常数（无棋盘模：面迹把胞全拴住了）。
去常数模/Dirichlet 后 $\widehat E$ 严格凸 ⇒ Hessian SPD。常数对 $h$ 一致：胞 Poincaré–Friedrichs
在形状正则类上均匀 ⇒ 显式常数待补（雾区 F4）。**无稳定项可填，因为核本来就是常数**——
这是无罚设计的核心红利。

## 6. P3 高阶一致性

若 $(u,v)$ 来自全局 $p\in P_r$，则 $p|_K\in\mathcal A_K(u,v)$ 且是最小元 ⇒ 重构精确；
方程残差 $O(h^{r+1})$ ⇒ 一致性阶 $r+1$（HHO 标准论证）。$r=2$ ⇒ 名义 3 阶（离散 $L^2$）。
复现判据：$P_2$ 场复现残差 $<10^{-9}$（求积精确时机器精度，见 F2）。

## 7. P4 参数清单

**空**。无罚参数、无稳定化常数；$\Lambda$ 与几何（$|K|,|\sigma|$、精确矩）只做定标。
局部 QP 的求解是确定性线性代数（约束消元/QR），不引入任何自由常数。

## 8. 可证伪陈述（什么观测判死）

1. **P1**：任一面 $\hat F_{K,\sigma}+\hat F_{L,\sigma}\neq0$（>1e-12）⇒ 死（说明共享变量没进链式法则）。
2. **P2**：$\lambda_{\min}$ 搜索命中非常数零模（棋盘型或胞常数错位型）⇒ 死——这正是旧格式
   SIPG 罚脆弱的反面；若核不是常数，「无罚」主张崩塌。
3. **P3**：制造 $P_2$ 解复现残差 $>10^{-9}$，或三网格族末段率 $<3$ ⇒ 高阶主张死。
4. **良定性**：任一形状正则胞族上约束 Jacobi 的 $\sigma_{\min}\to0$（需 $h$-依赖的 QP 条件数）
   ⇒ 「无 LS 恢复依赖」优势死（等价于 W1 换了件衣服）。
5. **维数墙**：多面胞（$n_K$ 大）使 $\dim P_r<1+n_K$ ⇒ 该胞族不可用（预期失败模式，须在
   变异实验中显式触发并报红，不许静默跳过）。

## 9. 变异点（改坏什么应使哪条断言变红）

| 变异 | 应变红的断言 |
|---|---|
| 把面迹改成两胞各自独立 $v^K_\sigma,v^L_\sigma$ | P1（面驻值不再给反号 ⇒ $\hat F_K+\hat F_L\neq0$） |
| 丢掉均值约束 $\frac1{|K|}\int_Kp=u_K$ | P2（每胞常数模自由 ⇒ 非常数零模出现） |
| $r=2\to1$ 用在四面胞（$\dim P_1=3<1+4$） | 良定性/维数墙断言（约束集空 ⇒ 必报红） |
| 面迹约束用点值 $p(\mathrm{mid}_\sigma)$ 替代面均值 | P3 复现断言（$P_2$ 复现差出现，机器精度破） |

## 10. 雾区（如实标注）

- **F1 一般多边形**：$\dim P_r\ge1+n_K$ 要求 $r$ 随面数涨；多面胞用更高 $r$ 还是虚单元式扩展未定。
  凹胞同样未定（约束集可能非凸几何失真）。
- **F2 求积**：$E_K$ 的 $\int\nabla p^\mathsf T\Lambda\nabla p$（$r=2$ 时被积二次 ⇒ 3 点规则精确，
  零误差）；面均值 $\frac1{|\sigma|}\int_\sigma p$ 对 $P_r$ 精确（1D 求积定），但变系数 $\Lambda$
  使被积升次 ⇒ 求积阶的实验核对列入验证脚本。
- **F3 乘子 = 边界通量**的逐点同一需要 $-\nabla\!\cdot\!(\Lambda\nabla p_K)=0$ 于 $K$（$r=2$、
  $\Lambda$ 常数时 $\nabla\!\cdot\!\Lambda\nabla p=\mathrm{tr}(\Lambda H)$ 恒常 ⇒ 自动成立；
  一般 $r,\Lambda$ 只在均值意义成立）。红灯恒等式（平衡 + 反号）不依赖此解释。
- **F4 显式常数**：$h$-一致 SPD 常数只引用标准胞 Poincaré 理论；Lean 化时形状正则假设必须
  显式入账（不许 $h$-依赖常数，规则 5）。
- **F5 边界**：Dirichlet 面 $v_\sigma$ 取 $u_b$ 的面均值（单侧胞能量）；边界胞约束数减一，良定性不变。
  非协调 $u_b$（仅给点值）时面均值求积是额外误差源。
