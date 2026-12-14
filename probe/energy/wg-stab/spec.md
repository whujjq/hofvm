# wg-stab spec：弱 Galerkin 弱梯度能量 + 几何定标凸稳定项（核被稳定项填掉）

> 构造角度：**「凸稳定项填核」条款的设计化**（P2 口径「核恰为常数**或被凸稳定项填掉**」中
> 后半句第一次成为主机制而非补丁）。与 mim-1（CondDDR-k2）同属弱微分大家族，区分点见
> mathSketch 末段：mim-1 卖点是 DDR 互伴随对 + ℚ 秩判据（k=2）；本候选卖点是
> **填核机制本身可变异检验**（ρ=0 ⇒ 核膨胀）+ 稳定项由量纲强制定标（P4）+
> 刻意避开 SIPG 罚区间脆弱（small-eta-coercivity [0.62,10]）。
> 证据基线：`../../research/energy/smvfvm-recipe/recipe.md`、
> `../../research/energy/op1-hunt/report.md` §5、`../../docs/archive/small-eta-coercivity.md`。
> 纪律：数学论证先于形式化（规则 1）；本文件只登记构造，不写验证 verdict。

## id

`wg-stab`

## name

弱 Galerkin 弱梯度能量（$P_k$ 胞 / $P_k$ 面矩）+ 几何定标凸跳稳定项——
无稳定项时核是逐胞隐藏模（维数 ≫ 1），稳定项把核精确填到常数；稳定项不做强制窗口

## energy（面基变量上的二次型；胞矩静态凝聚后）

弱梯度定义：$v_K\in\mathcal P_k(K)$、面值 $v_b\in\mathcal P_k(\sigma)$（共享单值），

$$
(\nabla_w v|_K,\phi)_K=-(v_K,\mathrm{div}\,\phi)_K+\langle v_b,\phi\cdot n_K\rangle_{\partial K}
\qquad\forall\phi\in(\mathcal P_k(K))^d .
$$

**能量**：

$$
E(v)=\underbrace{\sum_K\frac12\int_K\Lambda\,\nabla_w v\cdot\nabla_w v\,dx}_{\text{弱梯度 Gram}}
+\underbrace{\sum_K\sum_{\sigma\subset\partial K}\frac12\rho_\sigma\int_\sigma (v_K|_\sigma-v_{b,\sigma})^2\,ds}_{\text{凸稳定项（填核）}},
\qquad
\rho_\sigma=\frac{\hat n_\sigma\cdot\Lambda_\sigma\hat n_\sigma}{|\sigma|}.
$$

凝聚：逐胞精确最小消 $v_K$（与 hdg-schur 同纪律——**精确变分最小，不是投影**），
全局未知 = 面矩 $v_{b,\sigma}^i=\int_\sigma v_b\phi_i$。

## variables（面基变量定义）

- **面变量（能量自变量，共享单值）**：每面 $\sigma$ 的迹矩 $v_{b,\sigma}^i$，$i=0..k$；
  两胞共用一套 ⇒ 交换只经面变量发生。
- **胞变量**：$v_K\in\mathcal P_k(K)$ 矩，逐胞静态凝聚（精确最小）。
- 核对 OP-1 受限类：全局未知是面矩（非仅单元均值）⇒ 不在 OP-1 类内（诚实）。

## fluxRule（F = ∂E/∂u 的预期面通量形式）

凝聚后 $u=\{v_b\}$，$F=\partial\widehat E/\partial v_b$ 组织为逐面项。
逐胞逐面通量（K 的面 σ 贡献）：

$$
\hat F_{K,\sigma}=\big\langle \Lambda\nabla_w v_K\cdot n_K,\ \mu\big\rangle_\sigma
+\rho_\sigma\big(v_{b,\sigma}-v_K|_\sigma,\ \mu\big)_\sigma
\qquad(\mu=\text{面基检验}),
$$

面方程（解上）$\sum_{K\ni\sigma}\hat F_{K,\sigma}=0$ ⇒ $\hat F_{K,\sigma}=-\hat F_{L,\sigma}$。
**诚实标注（本候选第一死穴）**：反号在**解上**= 面方程；恒等层面弱于 SM-VFVM 的
δ 链式法则（那里 $\delta=u_\nu-u_{\nu^+}$ 使端点反号是恒等式）。本候选的恒等部分只有
「交换经共享面变量发生」；若验证波要求恒等式级反号，此候选按 P1 降级处理，不狡辩。

## kernel（P2 核/稳定项设计）——本候选的主战场

**无稳定项时核是胖的（这是设计事实，不是事故）**：$E_{\text{grad}}=0\iff\nabla_w v_K=0$。
弱梯度映射 $(v_K,v_b)\mapsto\nabla_w v$ 的核维数：
$v_K\in\mathcal P_k(K)$（$\dim=\frac{(k+1)(k+2)}2$）+ 面矩（$(k+1)\cdot\#\sigma$）对
$\nabla_w\in(\mathcal P_k)^d$（$\dim=2\cdot\frac{(k+1)(k+2)}2$）——逐胞核维数
$\ge \dim\mathcal P_k + (k+1)\#\sigma - 2\dim\mathcal P_k$，$k=1$ 三角形 $\ge 3$。
存在**非恒定**零弱梯度场（$v_K$ 与 $v_b$ 抵消，如 $k=1$：$v_K=x$、$v_b$ 取边界线性
抵消 $\int\phi_x$ 型配对——验证波须显式构造一例并入回归）。

**稳定项把核填到常数**：$E=0\iff$
①$\nabla_w v_K=0$ ∀K；②$v_K|_\sigma=v_{b,\sigma}$ ∀K,σ（稳定项为零）。
②⇒ $v_b$ = $v_K$ 的连续迹 ⇒ $v_K$ 跨胞连续；此时 $\nabla_w v$ = 经典分片梯度
⇒ ①⇒ $v_K$ 逐胞常数 + 连续 ⇒ 连通网格 **核 = 常数**（Dirichlet 面值代入后 SPD）。
**机制读法**：稳定项先消灭「弱梯度胖核」（隐藏模），连续性再把逐胞常数并成全局常数。
两步缺一不可——这是「被凸稳定项填掉」的完整形态。

- **常数对 h 一致**：λ₂ 的均匀界需稳定项定标 + 离散 Poincaré（雾区 M2，binder）。
  稳定项**不做**SIPG 式强制：核恒等式对任何 $\rho>0$ 成立（τ 无关性同 hdg-schur），
  不存在 [0.62,10] 窗口问题；ρ 只进常数与条件数。

## consistency（P3 高阶一致性论证）

**复现定理**：$u_{ex}\in P_k$（逐胞）、$v_K=u_{ex}|_K$、$v_b=u_{ex}|_\sigma$：

- 稳定项 jump = 0（连续多项式，任何 ρ>0 精确）；
- 弱梯度 = 经典梯度（分部积分恒等式，$v_b$=迹 ⇒ 无边界缺陷）；
- 能量 = $\int\Lambda\nabla u_{ex}^2$ 精确（求积精确时）；Euler–Lagrange 方程 =
  conforming $P_k$ FEM 弱式 ⇒ 残差 0。

⇒ **$P_k$ 复现残差 = 0**；$P_{k+1}$ 不逐点复现（$v_K\notin P_k$，诚实标注）。
名义阶：能量范数 $k$、L² $k$（WG 无后处理口径；后处理超收敛属扩展，不承诺）。

雾区：求积精确性（弱梯度 Gram 与稳定项须积出被积多项式，M3）；
制造解收敛阶的期望值保守取 $k$（不拿 $k+1$ 当承诺，验证波实测记账）。

## parameters（P4 手调参数清单：应为空或几何定标）

- $\rho_\sigma=(\hat n_\sigma\cdot\Lambda_\sigma\hat n_\sigma)/|\sigma|$ —— **量纲强制**：
  $\rho|\sigma|[u]^2\sim\Lambda[u]^2$ 匹配 $\int\Lambda\nabla_w v^2$ 尺度
  （$\nabla_w\sim[u]/h$、$|K|\sim h^2$）。不是调参；出现可调倍数 ⇒ P4 红。
- 其余为空：无罚阈值、无稳定窗、无 η。

## mathSketch（脱离 Lean 的数学论证）

1. **链条**：$E$ = 凸平方和（Gram + 凸稳定项）⇒ Hessian 对称白送、半正定白送；
   核 = 常数由「稳定项填胖核 + 连续性并常数」两步给出（上面 kernel 节）。
2. **守恒（诚实版）**：交换只经共享面矩（$v_K$ 消去后 $\widehat E$ 是 $v_b$ 的二次型）
   ⇒ 面方程 = 通量连续（解上）；恒等式级反号弱于 SM-VFVM，已标注为第一死穴。
3. **复现**：连续多项式 ⇒ jump 0、弱梯度=经典梯度 ⇒ conforming FEM 的复现性质直接继承。
4. **与 OP-1 缺口的关系**：纯两点对角能量有 (h³/6)(p″)² 缺口须交叉项；本候选的
   弱梯度 Gram 是**体积极分**（非两点电导），且面矩自由度携带高阶信息 ⇒ 不在受限类。
5. **与 mim-1（CondDDR-k2）区分（诚实）**：同属弱微分/DDR-WG 大家族，方法族新颖性
   **不主张**。区分点：(a) 本候选把「填核」做成可变异检验的主机制（ρ=0 ⇒ 核膨胀红灯），
   mim-1 的核补是 ℚ 秩判据口径；(b) 一般 k（mim-1 封顶 k=2）；(c) 稳定项由量纲强制定标，
   正面回应 P4 与罚脆弱 W4。若验证波认为与 mim-1 重叠过多，按「同族第二候选」合并处理，
   不硬撑。

## falsifiable（可证伪陈述：什么观测判它死刑）

1. **填核判决回归（第一优先）**：ρ>0 时核维数必须 = 1（纯 Neumann）；变异 ρ=0 时
   核维数必须 >1（先见红）。若 ρ=0 核仍 =1（隐藏模不存在，机制不成立），
   或 ρ>0 核仍 >1（稳定项填不掉）⇒ 死。
2. **P3**：$P_k$ 全族复现 $<10^{-9}$；制造解收敛阶 ≥ $k$（能量范数口径，保守；
   L² 记账不承诺）。
3. **P1**：解上 $\max_\sigma\|\hat F_{K,\sigma}+\hat F_{L,\sigma}\|<10^{-12}$；
   凝聚后非面局部项 = 0；若验证波判定解上反号不足（要求恒等式）⇒ 如实降级 P1，不改口径。
4. **P2**：λ₂（除常数模）对 h 斜率如实记账；畸变胞族核维数不涨。
5. **P4**：参数清单除 ρ 几何定标外为空；ρ 加可调倍数即红。

## mutation（变异点：改坏什么应使哪条断言变红）

| 变异 | 应变红的断言 |
|---|---|
| ρ=0（丢稳定项） | P2 核维数断言：1 → >1（胖核现身，先见红） |
| ρ→−ρ（稳定项变凹） | P2 正定断言：λ_min<0 |
| ρ 乘手调常数 c 且留作旋钮 | P4 参数清单断言（应被几何定标规则拒绝） |
| 面值两胞各一套（丢共享） | P1 反号断言 $\hat F_K+\hat F_L\neq0$ |
| 弱梯度定义删边界项 $\langle v_b,\phi\cdot n\rangle$ | P3 复现断言（弱梯度≠经典梯度，jump 0 时仍有缺陷） |
| 求积降 1 阶 | P3 复现断言（Gram 积分残差报红，防静默掉阶） |

## 雾区（如实标注，不为好看弱化义务）

- **M1 P1 口径风险（第一死穴，上面已标）**：解上反号 vs 恒等式反号；
  若工作流 P1 口径强制恒等式级，本候选在此门降级（其守恒是「面方程」形态）。
- **M2 h 一致核常数**：λ₂ 均匀界 = 稳定项定标 + 离散 Poincaré，binder 入假设账本；
  禁止把常数写成 h 依赖（规则 5）。
- **M3 求积**：弱梯度 Gram、稳定项、$(f,\cdot)$ 的精确阶；静默掉阶风险同 hke 族，
  须埋变异灯（mutation 表末行）。
- **M4 边界**：Dirichlet 面值代入（消除核）；Neumann 下稳定项边界面处理未定；
  `boundary-face-consistency` 页类比未接线。
- **M5 一般多边形**：弱梯度定义对任意多边形成立（$v_b$ 面矩 + 分部积分），
  但 unisolvency/核维数计算须逐网格类核验；退化胞的面矩冗余未分析。
- **M6 新颖性（诚实）**：= Weak Galerkin / DDR 家族（Mu–Wang–Ye 起）；
  无方法族新颖性主张，卖点 = 填核机制的可检验化 + P4 定标纪律 + 一般 k。
