# lsf-2：守恒增强·独立单值面通量 + 硬平衡约束（残差能族的面通量恢复）

> 角度：在 lsf-1 残差能上做**守恒增强**——把面通量升为独立单值变量 $\hat q_\sigma$、
> 把逐胞平衡做成**硬约束**（Lagrange 乘子 $\nu_K$），目标补 LSFEM 的局部守恒弱点。
> 本 spec 同时承担**证否责任**：若"$F=\partial E/\partial u$ 携带物理通量"在残差能族结构性不可行，
> 给出反例方向即合格交付（falsifiable #1/#4）。
> round-1 教训吸收：复现七步逐字；"极小⇔EL"不自动；反例给显式见证。

## id

`lsf-2`

## name

残差能 + 单值面通量恢复变量 + 硬平衡约束（乘子型）——守恒增强变体

## energy（鞍点型显式式）

记号同 lsf-1：$q:=-\Lambda\nabla p$（$-\nabla\cdot q=f$）；面 $\sigma$ 取固定定向 $\hat n_\sigma$（$K\to L$），
$s_{K\sigma}=+1$ 若 $\hat n_\sigma$ 是 $K$ 的外法向。辅助变量：
$\hat q_\sigma\in P_r(\sigma)$ = **单值**面法向通量矩（两胞共享，H(div) 兼容由共享实现）；
$\nu_K\in\mathbb R$ = 逐胞平衡乘子。容许集 $\mathcal A(u)$ 同 lsf-1（$p_K\in P_k$，均值约束）。

$$\mathcal L(p,\hat q,\nu)=\underbrace{\sum_K\int_K\big(\nabla\cdot(\Lambda_K\nabla p_K)-f\big)^2}_{\text{残差平方和}}
+\underbrace{\sum_\sigma\sum_{K\in\{\sigma^\pm\}}c_\sigma\int_\sigma\big(\hat q_\sigma+\Lambda_K\nabla p_K\cdot\hat n_\sigma\big)^2}_{\text{面通量恢复（双侧迹拟合）}}
+\underbrace{\sum_K\nu_K\Big(\sum_{\sigma\subset\partial K}s_{K\sigma}\int_\sigma\hat q_\sigma+\int_K f\Big)}_{\text{硬平衡约束}}
+\ \text{BC 项}$$

$$E(u):=\min_{p\in\mathcal A(u)}\ \min_{\hat q}\ \max_{\nu}\ \mathcal L,\qquad F_\sigma:=\frac{\partial E}{\partial\bar u_\sigma}\ \text{的预期形态见 fluxRule}.$$

平衡约束的符号逐字核对（P3 步 5 用）：
$\sum_\sigma s_{K\sigma}\int_\sigma\hat q_\sigma=\int_K\nabla\cdot q=-\int_K f$ ⇒ 括号 $=0$ 恰是
逐胞守恒律（通量出=源）。

## variables

| 变量 | 角色 | 个数 |
|---|---|---|
| $\bar u_K$ | 单元平均，**名义守恒量**（本候选证否它能否被能量导数携带） | 1/胞 |
| $p_K\in P_k$ | 辅助：局部多项式，均值约束 $\tfrac1{|K|}\int p_K=\bar u_K$ | $\dim P_k$/胞 |
| $\hat q_\sigma\in P_r(\sigma)$ | 辅助：**单值**面通量矩（物理通量候选） | $r+1$/面 |
| $\nu_K$ | 硬平衡约束乘子 | 1/胞 |

## fluxRule（$F=\partial E/\partial u$——逐字推导给出 **$F\equiv0$**）

**常数盲性引理（逐项）**：$p_K\to p_K+c_K$（逐胞任意常数）时——
残差项：$\nabla\cdot(\Lambda\nabla(p_K+c_K))=\nabla\cdot(\Lambda\nabla p_K)$，不变；
恢复项：$\Lambda\nabla(p_K+c_K)\cdot\hat n=\Lambda\nabla p_K\cdot\hat n$，不变；
平衡项：只含 $\hat q,f$，不变；BC 项同型。⇒ $\mathcal L$ **逐胞常数平移不变**。
而 $\bar u_K$ 只经均值约束（恰是常数模通道）进入 ⇒ 包络定理给
$\partial E/\partial\bar u_K=\mu_K$，且驻点式取 $\varphi=\mathbf 1$：
$\delta_p\mathcal L(\mathbf 1_K)=0$（三项全盲）$=\mu_K$ ⇒

$$\boxed{\ \frac{\partial E}{\partial\bar u_K}\equiv 0\quad(\forall u,\forall K)\ }$$

**裁决（本族生死题的证否半边）**：一旦面通量走独立变量（恢复路线），能量在 $u$ 层**恒平**——
"$F=\partial E/\partial u$ 面局部+反号携带物理通量"在残差能族**不可实现**：
- lsf-1（跳项救活 $u$ 层）⇒ $F$=缺陷通量，解上 $F=0$；
- lsf-2（恢复路线）⇒ $F\equiv0$ 恒等。
二选一的死法即"反例方向"（见 falsifiable #1/#4）。

## conservation (P1)

**（甲）约束层（真守恒，物理通量）：活。** $\hat q_\sigma$ 单值共享 ⇒ 两端反号读数是
定义级恒等（$s_{L\sigma}=-s_{K\sigma}$）；硬约束逐胞给
$\sum_{\sigma\subset\partial K}s_{K\sigma}\int_\sigma\hat q_\sigma=-\int_K f$——**物理通量的严格
局部守恒**，望远镜 $\sum_K=\partial\Omega$ 面通量 $-\sum_K\int f$。这正是要补的 LSFEM 弱点。

**（乙）能量导数层（本模板的 $F=\partial E/\partial u$）：死且是恒等式级的死**（fluxRule）。
守恒活在约束恒等式里，不活在能量梯度里——对"能量格式堆"口径（通量=能量导数）
这是**结构性不相容**，不是参数没调好。

**（丙）口径警示（wg-stab 同款）**：不得把（甲）写成（乙）——"$\hat q$ 是 $F=\partial E/\partial u$"
是假话；验证波断言 4 专门抓这个（防 A6 式"恒真/绿因为死"）。

## kernel (P2)

- **$(p,\hat q)$ 层**：$\mathcal L=0$ ⇒ 残差 $=0$ + 恢复 $=0$ ⇒ $\hat q_\sigma=-\Lambda_K\nabla p_K\cdot\hat n_\sigma$
  两侧同值 ⇒ $[q\cdot\hat n]=0$ **自动**（恢复项免费送通量连续）；$p\in D_h$（lsf-1 核节的离散
  调和场空间）⇒ $\ker=\{(w,-\Lambda\nabla w):w\in D_h\}$，$\dim\ge2k+1$（$\Lambda$ 常数时恰 $=2k+1$）。
  硬平衡约束不削减：调和场由散度定理自动满足平衡（$f=0$ 时括号 $=\int\nabla\cdot q=0$）。
- **$u$ 层**：$E(u)\equiv\mathrm{const}$ ⇒ **核=全 $u$ 空间**，nullity $=N_{\rm cell}$。
  pool 口径 $\ker=\mathrm{span}\{\mathbf 1\}$ 在 $u$ 层死得更彻底（lsf-1 至少还是 $2k+1$ 维）。
- 副产物：$u$ 根本不需要作为未知量——$u=\overline p$ 是纯读出量（mathSketch §3）。

## consistency (P3，逐字六步)

**主张 P3(k)：$u_{ex}\in P_k$ ⇒ 精确复现（在 $(p,\hat q)$ 层；$u$ 层=读出）。**
条件：$\Lambda$ 分片常数、制造解 $f:=\nabla\cdot(\Lambda\nabla u_{ex})$。

1. 见证 $p^{ex}:=u_{ex}|_K\in P_k$；均值 $\tfrac1{|K|}\int_Kp^{ex}=\bar u^{ex}$ **按定义成立** ⇒ $p^{ex}\in\mathcal A(\bar u^{ex})$。
2. 残差归零：$\nabla\cdot(\Lambda_K\nabla u_{ex})-f=0$ 逐胞（$f$ 的定义）。
3. 见证 $\hat q^{ex}_\sigma:=-\Lambda\nabla u_{ex}\cdot\hat n_\sigma$：单值（$u_{ex}$ 单全局多项式 ⇒
   $\nabla u_{ex}$ 单值；$\hat n_\sigma$ 固定定向）⇒ 合法面变量。
4. 恢复项归零：$\hat q^{ex}+\Lambda_K\nabla p^{ex}\cdot\hat n= -\Lambda\nabla u_{ex}\cdot\hat n+\Lambda\nabla u_{ex}\cdot\hat n=0$ 双侧。
5. 平衡约束满足（符号逐字）：$\sum_\sigma s_{K\sigma}\int_\sigma\hat q^{ex}_\sigma
   =\int_{\partial K}q^{ex}\cdot\hat n^{out}=\int_K\nabla\cdot q^{ex}=-\int_K\nabla\cdot(\Lambda_K\nabla u_{ex})=-\int_K f$
   ⇒ 括号 $=0$（散度定理逐胞用，无跳步）。
6. BC 项归零（$g_D:=u_{ex}|_\partial$）⇒ $\mathcal L(p^{ex},\hat q^{ex},\nu)=0$（$\nu$ 任意，约束已满足）
   ⇒ $E(\bar u^{ex})=0=\min$ ⇒ $\bar u^{ex}\in\arg\min$；唯一性由 $(p,\hat q)$ 层核刻画 + BC 给出。
   （不经过"极小⇔EL"，aug-cond 教训。）

**主张 P3(k+1)：不做。** 同 lsf-1 下界：$u_{ex}=x^{k+1}$ ⇒ $\int_KR^2\ge\Lambda^2(k+1)^2k^2
\,\mathrm{dist}(x^{k-1},P_{k-2})^2>0$ ⇒ 无零能量复现；驻点级是否死 = falsifiable #3（数值见证，预期死）。
**零能量复现度恰 $k$**，与 lsf-1 同（残差形状固有）。

## parameters (P4)

- $c_\sigma$：恢复权重，量级 $c_\sigma\sim\Lambda_\sigma/h_\sigma$ 待验证（雾区 F-1）；
  $c\to\infty$ ⇒ $\hat q\equiv$ 双侧迹（硬恢复）。
- $\nu_K$：乘子，自由（硬约束无参数）。
- 平衡约束是硬的 ⇒ **守恒不沾参数**（对比 lsf-1 的 $a_\sigma$ 罚平衡）。
- 残差项条件数 $O(h^{-4})$ 同 lsf-1（F-3）。

## mathSketch（脱离 Lean 的数学论证）

**§1 为什么"面通量恢复"恰好杀死 $u$ 层。** 恢复变量 $\hat q$ 使物理通量成为一等公民
（单值、共享、可测），但代价：$u$ 的唯一入口（均值=常数模）对一切残差/梯度型被加项盲
（fluxRule 引理）⇒ 能量对 $u$ 恒平。**权衡二分（族级命题，待验证波盖章）**：
残差能族中"(i) $u$ 层活性、(ii) $F$=物理通量、(iii) 面局部反号"三者不可兼得——
lsf-1 拿 (i)(iii) 丢 (ii)，lsf-2 拿 (ii)（约束层）丢 (i)。

**§2 跳项能救活 $u$ 层但送回缺陷通量。** 在本候选加回 $a_\sigma\int[p]^2$ ⇒ $\mu_K=\sum_\sigma
\varepsilon\,2a_\sigma\int[p]$（lsf-1 fluxRule 四步照搬）⇒ $u$ 层活，但 $F$ 又变缺陷（解上 $=0$）。
这不是构造技巧问题，是残差能量形状的信息论边界：**能量里没有物理通量这个变量**，
凡是 $\partial E/\partial u$ 导出的都只能是 $E$ 自己看到的量（残差、跳、恢复缺陷）。

**§3 $u$ 的正确定位。** 既然 $E(u)\equiv$const，$u=\bar p$ 是读出量；格式的真未知量是
$(p,\hat q)$，守恒由约束恒等式携带。若坚持"$u$=单元平均为唯一全局未知"的 OP-1 口径，
本候选**不是**该口径下的能量格式（如实申报，不包装）。

**§4 与在池候选的边界（新颖性诚实）。** divmatch-rt（互补能量+div 匹配乘子）、hdg-schur
（增广+精确凝聚、HDG 数值通量）都已占据"单值面通量"生态位；lsf-2 的能量形状（残差平方和）
与之不同，但**守恒机制（共享面变量+硬约束）同质** ⇒ 新颖性薄，卖点只剩
"残差能族的不可兼得二分"这一条结构性结论。

**雾区**：F-1 $c_\sigma$ 归一与 $c\to\infty$ 极限下 $(p,\hat q)$ 解的唯一性；F-2 二分命题
（§1）只证了两方向各一例，"不可兼得"的一般定理未证（需对任一残差能构造给统一论证）；
F-3 条件数；F-4 $r$（$\hat q$ 矩阶）与 $k$ 的配对未定（$r=k-1$？）。

## falsifiable（可证伪陈述）

1. **$u$ 层恒平（证否半边的核心）**：最小 patch（两胞 $[0,1]^2$，$u_{ex}=x^2$，$k=2$），
   数值测 $\|\partial E/\partial\bar u\|_\infty<10^{-14}$ 而 $\|\sum_\sigma s\int\hat q+\int f\|=0$
   且 $\int_\sigma\hat q\neq0$ ⇒ "$F=\partial E/\partial u$ 携带守恒"证死（**预期成立**）。
   若 $\partial E/\partial\bar u\neq0$ ⇒ 常数盲性引理错，spec 死。
2. **约束层守恒**：逐胞 $|\sum_\sigma s_{K\sigma}\int\hat q_\sigma+\int_Kf|<10^{-12}$（硬约束，预期绿）；
   两端反号 $|s_{K\sigma}\hat q_\sigma+s_{L\sigma}\hat q_\sigma|<10^{-12}$（定义级，预期绿）。
   M2（删硬约束）必须能把它变红。
3. **P3(k)/(k+1)**：$u_{ex}=x^2$（$k=2$）机器精度复现（$(p,\hat q)$ 层）；$u_{ex}=x^{k+1}$ 处
   $E>0$ 且 $\|\mu\|_\infty>10^{-12}$（驻点级预期死，同 lsf-1 断言 5 口径）。
4. **防"绿因为死"**：任何"$\hat q=\partial E/\partial u$"或"乘子=物理通量"的声称，
   在精确数据处求值必须给出：能量导数 $=0$、恢复项乘子形式的导数 $=0$ ⇒ 声称红。
   （FAILURES 审计 A6 教训：断言方向显式写，恒真断言拒收。）
5. **二分命题收口**：加回 $[p]$ 跳项后重测断言 1——$u$ 层必须活（$\mu\neq0$）且 $F$ 在精确数据处
   $=0$（缺陷）⇒ (i)+(iii) 牺牲 (ii) 的实证；若 $F$ 在精确数据 $\neq0$ ⇒ §2 错，死。

## mutation（变异点）

- **M1**：$\hat q_\sigma$ 共享 → 逐胞独立（$\hat q_{K\sigma},\hat q_{L\sigma}$）⇒ 断言 2 反号必红
  （单值性是约束层守恒的唯一支柱）。
- **M2**：删硬平衡约束（$\nu\equiv0$）⇒ 断言 2 平衡式必红（残差 $O(1)$，LSFEM 弱点原样回归）——
  本候选存在意义的对照实验。
- **M3**：删恢复项（$c=0$）⇒ $\hat q$ 与 $p$ 解耦、$\hat q$ 可任意（核暴涨）⇒ 断言 3 必红。
- **M4**：加回 $[p]$ 跳项 ⇒ 断言 1 必红、断言 5 必绿（二分命题的活体演示）。
- **M5**：$k=1$ ⇒ 残差 $=-f$ 与 $p$ 无关，$p$ 核 $=P_1$ 全体 ⇒ 断言 3 必红（固化 $k\ge2$）。
