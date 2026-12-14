# hdg-schur spec：HDG 面迹能量 + 精确静态凝聚（aug-cond 投影死因修复）

> 构造角度：**反例驱动修复 + 增广能量/静态凝聚族**。修复对象 = `probe/energy/aug-cond/` 的死因
> （凝聚用非变分投影 ⇒ P3 全 P_r 复现判死，tri r=2 Λ=I p=x² 显式 KKT 反例；
> findings 实测 recon=9.5e-4 / global=3.1e-2）与它的通量定标 bug
> （spec 字面 $\hat F=-\lambda_\sigma/|K|$ 有误，正确为 $-\lambda_\sigma/|\sigma|$）。
> 证据基线：`../../research/energy/smvfvm-recipe/recipe.md`（能量→通量→Hessian 链）、
> `../../docs/archive/small-eta-coercivity.md`（罚脆弱 = 区间强制 [0.62,10]，本候选的
> 核论证刻意做到 **τ 无关**，见 kernel）、`../../research/energy/mfd-survey/report.md`。
> 纪律：数学论证先于形式化（规则 1）；本文件只登记构造，不写验证 verdict。

## id

`hdg-schur`

## name

HDG 混合局部求解 + 面迹矩共享 + 精确 Schur 凝聚（凝聚 = 逐胞变分最小，不是投影）——
aug-cond 的复现死因修复版；单值数值通量由面方程构造性给出

## energy（增广能量 → 精确凝聚后的面基二次型）

**逐胞局部块**（给定面迹 $\lambda$，混合 HDG 局部求解器）：求
$(q_K,w_K)\in(\mathcal P_k(K))^d\times\mathcal P_k(K)$（或 $q_K\in\mathrm{RT}_k$，雾区 M1）

$$
(\Lambda^{-1}q_K,r)_K=(w_K,\mathrm{div}\,r)_K-\langle\lambda_\sigma,r\cdot n_K\rangle_{\partial K}\quad\forall r,
\qquad
(\mathrm{div}\,q_K,v)_K=(f,v)_K\quad\forall v\in\mathcal P_k(K).
$$

（第一条 = $q_K=\Lambda\nabla w_K$ 的弱式、面迹被 $\lambda$ 代；第二条 = div 匹配，
$\mathrm{div}$ 测试空间 $\mathcal P_k$ 与乘子空间一致——**这正是 aug-cond 死因的修复位**。）

**增广能量**（$(q_K,w_K)$ 局部变量上的凸二次型）：

$$
E_K(q_K,w_K;\lambda)=\frac12\int_K\Lambda^{-1}q_K\cdot q_K\,dx
+\frac12\sum_{\sigma\subset\partial K}\tau_\sigma\int_\sigma (w_K-\lambda_\sigma)^2\,ds
\;-\;\underbrace{\int_K f\,w_K}_{\text{线性项}},
$$

**精确静态凝聚（本候选的核心纪律）**：

$$
\widehat E(\lambda)=\sum_K\ \underbrace{\min_{(q_K,w_K)\ \text{s.t. 局部块}}E_K(q_K,w_K;\lambda)}_{\text{凸二次的精确最小（闭式局部解），**不是投影**}} .
$$

$\widehat E$ 是 $\lambda$ 的二次型，Hessian $S=\partial^2\widehat E/\partial\lambda^2$ = Schur 补
⇒ **对称白送**；$\widehat E$ 凸 ⇒ 半正定白送。

## variables（面基变量定义）

- **全局未知 = 面迹矩** $\lambda_\sigma^i=\int_\sigma\lambda\,\phi_i$，$i=0..k$：
  一面一套、两胞共享、单值（HDG 的 hybrid 性质）。面基变量即能量自变量。
- 胞变量 $(q_K,w_K)$ **逐胞独立**，由局部块精确解出后消去（静态凝聚）。
- 与 aug-1/aug-2 的区别：它们把矩手工消到单元均值、通量公式手推
  （aug-1 还带 η 阈值，P4 沾参数）；本候选凝聚是**精确变分最小**，通量由面方程给出，
  全程无手推通量公式可错（aug-cond 的 /|σ| vs /|K| 类 bug 无处可藏）。

## fluxRule（F = ∂E/∂u 的预期面通量形式）

单值数值通量（HDG 定义性质）：对固定全局定向 $n_\sigma$

$$
\hat F_\sigma:=\int_\sigma \hat q\cdot n_\sigma\,ds,\qquad
\hat q:=\Lambda\nabla w_K\cdot n_K+\tau_\sigma(w_K-\lambda_\sigma)\quad(\text{两胞给出同一值}).
$$

面方程 $\partial\widehat E/\partial\lambda_\sigma=0$ ⇔ $[\hat q]_\sigma=0$
（由包络定理，$\partial\widehat E/\partial\lambda_\sigma=\sum_{K\ni\sigma}\tau_\sigma(w_K-\lambda_\sigma)$
的面矩；与通量连续性方程等价差一个 $\Lambda\nabla w\cdot n$ 的对消，验证波须核对该恒等式，雾区 M2）。
细胞衡（解上）：$\sum_\sigma \varepsilon_{K,\sigma}\hat F_\sigma=(f,1)_K$。

## conservation（P1 守恒机制：为何两端反号）

1. **细胞衡 = 局部方程恒等式**：第二条局部方程取 $v=1$ ⇒
   $(\mathrm{div}\,q_K,1)_K=(f,1)_K$，即 $\sum_{\sigma}\int_\sigma q_K\cdot n_K=(f,1)_K$
   ——离散散度定理，逐胞恒等（div 匹配红利，与 divmatch-rt 同机制）。
2. **单值/反号**：$\lambda$ 共享单值 + 面方程 $[\hat q]_\sigma=0$ ⇒
   $\hat F_{K,\sigma}+\hat F_{L,\sigma}=0$，解上机器精度。
   **诚实标注**：反号在解上=面方程；恒等层面由 $\hat q$ 的共享定义（$\lambda$ 单值、$n_K=-n_L$）
   给出。红灯断言取「解上机器精度 + 共享自由度结构检查」。
3. 定标红线（aug-cond bug 的变异灯）：$\hat F$ 按 $|\sigma|$ 定标；
   若实现写成 $/|K|$ ⇒ 非均匀胞片上反号断言红（aug-cond findings 已实测该红：max=−2/3）。

## kernel（P2 核/稳定项设计）

**零能量分析（τ 无关，本候选对罚脆弱 W4 的刻意设计）**：$\widehat E=0$（齐次源）
$\iff$ $q_K=0$ ∀K 且 $w_K=\lambda_\sigma$ on $\partial K$（稳定项为零）。
$q_K=0$ + 局部块 ⇒ $w_K$ 逐胞常数；$w_K=\lambda$ 逐面共享 ⇒ 相邻胞常数相等
⇒ 连通网格 **核 = 常数**（Dirichlet 面迹代入后 SPD）。棋盘模：$w_K=\lambda$ 逐面强制
连续，棋盘场稳定项不为零 ⇒ 被填掉。

- **τ 无关性（卖点）**：核恒等式与复现（jump 对连续多项式 = 0）都**不看 τ 大小**
  ——与 SIPG 的强制区间 [0.62, 10]（small-eta-coercivity 记录）形成对照：
  本候选不存在「小 η 核漏 / 大 η 截断不定」窗口。
- **常数对 h 一致**：$\lambda_2(S)$ 的均匀界仍需稳定化尺度的离散 Poincaré
  （雾区 M3，binder；τ 的 h 定标 $\tau_\sigma=(\hat n\cdot\Lambda\hat n)/|\sigma|$ 下
  标度 $\lambda_2(S)\sim O(1)$ 是预期，须实测记账，**禁止**预写 h 依赖常数）。

## consistency（P3 高阶一致性论证）

**复现定理**：$u_{ex}\in P_k$（局部空间同阶）、积分精确、$\lambda=u_{ex}|_{\partial K}$：
取 $q^*=\Lambda\nabla u_{ex}\in(P_{k-1})^d\subset(\mathcal P_k)^d$，$w^*=u_{ex}|_K\in\mathcal P_k$：

- 稳定项 $(w^*-\lambda)^2=0$（连续多项式 jump 为零 —— **任何 τ>0 精确**）；
- 第一方程弱式 = 分部积分恒等式，$w^*$ 的迹恰好被 $\lambda$ 代 ⇒ 精确；
- 第二方程 $\mathrm{div}\,q^*=\Lambda\Delta u_{ex}\in P_{k-2}\subset\mathcal P_k$ ⇒ 精确。

⇒ **$P_k$ 复现残差 = 0**。$P_{k+1}$ 不逐点复现（$w\notin\mathcal P_k$；诚实标注，
与 divmatch-rt 的 $P_{r+1}$ 精确复现不同——那里矩变量恰好落在正交补消失的位置）。
名义阶：L² $k+1$、能量范数 $k$（HDG 理论标准阶；后处理超收敛 $k+2$ 可选）。

**对照死因（aug-cond 为什么死、这里为什么活）**：aug-cond 的凝聚把面通量**投影**到
可行集而非取能量最小 ⇒ 投影误差直接进复现残差（p=x² 时 9.5e-4）。
Schur 凝聚是精确最小 ⇒ 驻点方程 = 原全系统的精确等价 ⇒ 复现性质**不因凝聚损失**。
判决回归：tri、k=2、Λ=I、p=x²（aug-cond 的反例配置）复现残差必须 <1e-9。

## parameters（P4 手调参数清单：应为空或几何定标）

- $\tau_\sigma=(\hat n_\sigma\cdot\Lambda_\sigma\hat n_\sigma)/|\sigma|$（量纲强制：
  $\tau|\sigma|[u]^2\sim\Lambda[u]^2$ 匹配 $\int\Lambda\nabla w^2$；$|\sigma|\sim h$ ⇒ $\tau\sim\Lambda/h$）。
  **无自由常数**：P1/P3 对任何 $\tau>0$ 精确（复现 jump=0），τ 只进 P2 常数与条件数；
  几何定标是**确定**的，不是调出来的。若实现出现可调倍数 ⇒ P4 红。
- 其余为空：无罚阈值、无稳定窗、无 η 类旋钮。

## mathSketch（脱离 Lean 的数学论证）

1. **链条**：增广能量凸二次 → 局部块精确解（凸二次无投影）→ Schur 补 =
   Hessian ⇒ 对称白送；凸 ⇒ 半正定白送；零能量分析 ⇒ 核=常数（τ 无关）。
2. **守恒**：局部 div 匹配方程（$v=1$）给逐胞平衡恒等；面方程给单值通量连续
   ——两件事都是构造，不是解的性质。
3. **复现**：连续多项式状态使稳定项精确为零 + div 匹配使源矩精确 ⇒ $P_k$ 复现；
   凝聚不损失复现（精确最小的驻点 = 原系统解）。
4. **为什么投影必死、最小必活**（aug-cond 尸检的抽象化）：投影 $\Pi$ 与能量梯度不对易，
   $\Pi$ 的误差进 $F=\partial E/\partial u$ 的面整理；变分最小的包络定理保证
   $\partial\widehat E/\partial\lambda$ 就是原变量通量的精确重组。
5. **罚脆弱规避**：核与复现都不依赖 τ 的大小 ⇒ W4 的强制窗口问题被结构性移除；
   只剩条件数（数值问题，不是正确性问题）。

## falsifiable（可证伪陈述：什么观测判它死刑）

1. **死因判决回归（第一优先）**：aug-cond 反例配置（tri、k=2、Λ=I、p=x²）：
   复现残差必须 $<10^{-9}$（aug-cond 实测 recon=9.5e-4 / global=3.1e-2）。
   若 $\ge 10^{-6}$ ⇒ 死（Schur 凝聚并未修复投影死因，或实现仍是投影）。
2. **P3**：$P_k$ 全族复现 $<10^{-9}$；制造解收敛阶（quad/tri n=8..64）L² ≥ $k+1$、
   能量范数 ≥ $k$（记账不裁剪；quad/tri 双族、两网格族以上）。
3. **P1**：解上 $\max_\sigma\|\hat q_K-\hat q_L\|<10^{-12}$；
   细胞衡 $\max_K|\sum_\sigma\varepsilon\hat F_\sigma-(f,1)_K|<10^{-12}$；
   $\hat F$ 按 $|\sigma|$ 定标（/|K| 变异必须见红，复现 aug-cond 已实测的 −2/3 红）。
4. **P2**：纯 Neumann 下核维数 = 1；τ 取 1、$\Lambda/h$、$10^6\Lambda/h$ 三档核维数不变、
   复现不变（τ 无关性判决）；λ₂(S) 对 h 斜率如实记账。
5. **P4**：参数清单除 τ 几何定标外为空；出现可调倍数即红。

## mutation（变异点：改坏什么应使哪条断言变红）

| 变异 | 应变红的断言 |
|---|---|
| 凝聚改非变分投影（aug-cond 式：面通量投影到可行集） | 死因回归 #1：p=x² 复现残差回 ~1e-3 |
| $\hat F$ 定标 $/|\sigma|\to/|K|$ | P1 反号断言（非均匀片 max≠0，复现 aug-cond 的 −2/3 红） |
| τ=0（丢稳定项） | P2：核维数膨胀（胞常数与面迹脱钩）/ Schur 奇异 |
| 局部求解降阶（$q_K$ 用 $P_{k-1}$、div 测试用 $P_{k-1}$） | P3 复现断言（div 不匹配 ⇒ 1/12 型缺陷回归） |
| 面迹两胞各一套（丢共享） | P1 单值断言 $\hat q_K-\hat q_L\neq0$ |

## 雾区（如实标注，不为好看弱化义务）

- **M1 局部空间选择**：$(\mathcal P_k)^d$ vs $\mathrm{RT}_k$ 作为 $q_K$ 空间；
  多边形胞上的实现（一般多边形需 VE/mimetic 局部块）；两版的阶与条件数差异未对比。
- **M2 $\partial\widehat E/\partial\lambda=\hat q$ 恒等式的符号/定标核对**：包络定理给
  $\sum_K\tau(w_K-\lambda)$ 型表达式，与 $\hat q$ 连续性方程的精确等价形式须在
  验证波中做符号核对（sympy 求 $\partial E/\partial u$ 的面整理）；若对不上，
  「F=∂E/∂u」链条断 ⇒ 按失败分类 B 路由。
- **M3 h 一致核常数**：λ₂(S) 均匀界依赖 τ 定标 + 离散 Poincaré，binder 入账；
  τ 的下限充分性（DG coercivity threshold 的 HDG 版本）未分析——但核恒等式 τ 无关，
  这是与 small-eta 罚脆弱的本质区别，如实标注阈值问题只影响常数不影响正确性。
- **M4 求积**：局部块积分、$(f,v)$ 精确阶；求积不足静默掉阶（hke 族同款死点，须埋变异灯）。
- **M5 边界**：Dirichlet 面迹代入、Neumann 自然；边界面的单值通量口径与
  `boundary-face-consistency` 页接线未做。
- **M6 新颖性（诚实）**：= HDG/混合杂交（Sevilla–Giacomini–Huerta、Cockburn 等族）的
  能量写法；设计研究 B 方向区分度 1/5 风险同 divmatch-rt。本候选价值 = 修死因
  （投影→最小是可迁移的构造纪律）+ τ 无关核机制 + 与 aug-1/aug-2 的凝聚纪律对照。
