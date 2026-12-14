# hke-1 · spec.md

> SM-VFVM 直接高阶化（环三角形能量升阶族）候选 1。证据基线：`../../smvfvm-recipe/recipe.md`
> §4 高阶化清单（L1–L8）、§5 风险（Eq.7 承重墙高阶必断 ⇒ unisolvency 顶替；求积掉阶）。
> 验证入口留给验证波：`probe/energy/hke-1/`（本 spec 只给断言与变异点，不落 probe）。

**id**：hke-1

**name**：环三角形层次矩匹配升阶能量（VEM/矩匹配路线，recipe L1(a)）

**一句话定位**：保留 SM-VFVM「能量先行、凸平方和、面基变量」全部骨架，把 P1 精确梯度 G 换成
**cell 局部、几何无关 unisolvency 的 k 阶矩匹配重构 ∇p_K**；面变量扩成边矩组 +
（仅三角形且 k≥3 时）一个单元泡矩；**零自由参数**。

---

## 0. 与基线的接口（先交代承重替换）

- **L1(a)**：$G_{K,\sigma}$ → $\nabla p_K|_{T_{K,\sigma}}$，$p_K\in P_k$ 由矩条件唯一（模常数）。
- **L2**：面变量 $\delta_\sigma$（1 数/边）→ **边矩组**（$k$ 数/边，见 §2），三角形 $k\ge3$ 加单元泡矩。
- **L3**：能量形状 $\tfrac12 G^{\mathsf T}\Lambda G$ 保留（逐求积点梯度版）；求积次数 $\ge 2(k-1)+\deg\Lambda$。
- **L4（承重墙替换）**：Eq.7+Eq.11 链在高阶**没有直接类比**（recipe §4 已判「最先断」）；
  本候选以 **unisolvency 定理（§6.1，几何无关）** 顶替，核论证完全走「unisolvency + 共享顶点层级」。
- **OP-1 接口**（`../../op1-hunt/report.md`）：纯两点（对角面跳跃）能量类有精确缺口 $(h^3/6)(p'')^2>0$；
  本能量的 Gram 形式里 $\nabla p_K$ 耦合**全体**面变量 ⇒ 二次型含交叉项，不属 OP-1 受限类。

---

## 1. id / name 的适用范围

目标 $k\ge3$（$k=2$ 退化为 SM-VFVM 的近亲，不展开）。多边形 $K$（$n_K$ 边，边线互不共线，
重心星形仅服务求积/精度，不进代数证明）。$\Lambda(x)\succeq\alpha I\succ0$。

## 2. variables（面基变量；边矩扩组方案显式写明）

**全局未知（三类）：**

| 类 | 记号 | 每单元个数 | 作用 |
|---|---|---|---|
| 顶点值 | $u_\nu$（$x_\nu\in\partial K$，环序） | $n_K$ | 承载绝对层级（SM-VFVM 血统），跨单元共享 ⇒ 全局核=常数的耦合源 |
| 边内矩 | $a_\sigma^{(m)}=\int_\sigma \partial_t u\,q_m\,\mathrm ds,\ m=1..k-1$ | $n_K(k-1)$ | 面变量的高阶扩组；$q_m$ = 边上缩放 Legendre；**单值**（每边一组，两胞共享） |
| 单元泡矩 | $\tilde b_K^{(j)}=\int_K u\varphi_j-\bar\nu_K\int_K\varphi_j$ | $\dim(I(\partial K)\cap P_k)$ | 补泡盲区（见 §6.2）；$\bar\nu_K=\frac1{n_K}\sum_\nu u_\nu$，$\varphi_j$ = 泡空间基 |

**面组（face group）**：边 $\sigma=[x_\nu,x_{\nu^+}]$ 的面组 $=(\delta_{K,\sigma}=u_\nu-u_{\nu^+},\ a_\sigma^{(1)},\dots,a_\sigma^{(k-1)})$，
每边 $k$ 个标量，其中 $\delta$ 是 SM-VFVM Eq. 4 的原样推广（$\delta_\sigma=-\int_\sigma\partial_t u$）。
两胞看到**同一组数**（单值）。$\delta$ 有环关系 $\sum_\sigma\delta_\sigma=0$（秩 $n_K-1$），照旧。

**面变量扩组的计数（写明）**：$P_k$ 模常数维数 $=(k^2+3k)/2$；
可用数据秩 $=(n_K-1)+n_K(k-1)+\dim(I(\partial K)\cap P_k)$。
- 三角形 $k=3$：$2+6+1=9=(3^2+9)/2$ —— **方形**（$10\times10$ 含层级后，unisolvency = 行列式非零）。
- 四边形 $k=3$：$3+8+0=11\ge9$ —— 冗余，重构取最小范数左逆（仍 cell 局部）。
- 一般：$\dim(I(\partial K)\cap P_k)=\binom{k-n_K+2}{2}$（$k\ge n_K$，否则 0）—— **泡空间只在
  $k\ge n_K$ 时出现**（三角形 $k=3$：1 个；四边形 $k=3$：0 个）。

**常数盲化**：$(\delta,a,\tilde b)$ 全部是差分/相对量 ⇒ 常数场映为零向量（结构保证，不需证明）。

## 3. energy（显式公式）

重构 $p_K=\mathcal R_K(\delta_K,a_K,\tilde b_K)\in P_k/\mathbb R$ 唯一（unisolvency，§6.1），由矩条件定义：

$$
\int_\sigma \partial_t p_K\,q_m = \begin{cases}-\delta_\sigma & m=0\\ a_\sigma^{(m)} & m=1..k-1\end{cases}
\qquad
\int_K p_K\varphi_j-\bar\nu(p_K)\int_K\varphi_j=\tilde b_K^{(j)} .
$$

（$m=0$ 条件与顶点值等价，模常数意义下无歧义；$\nabla p_K$ 良定。）

**单元能量（环三角形求积块，形状保留）**：

$$
E_K=\frac12\sum_{\tau\in\mathcal E_K}\sum_{q\in\mathcal Q_\tau}\omega_{\tau q}\,
\big[\nabla p_K(x_{\tau q})\big]^\mathsf T\Lambda(x_{\tau q})\big[\nabla p_K(x_{\tau q})\big],
\qquad \deg\mathcal Q_\tau\ \ge\ 2(k-1)+\deg\Lambda .
$$

- 求积规则：每环三角形 $\tau$ 上取**次数精确**规则（权重 $>0$，节点 poised 于 $P_{2(k-1)+\deg\Lambda}$）；
  $\Lambda$ 在求积节点逐点采样、逐点 SPD ⇒ 凸性逐项保留。
- **能量与矩阵共用同一求积**（Hessian 一致性，recipe §5.2 修补 3）。
- 二次型：$E_K=\tfrac12 d_K^\mathsf T M_K d_K$，$M_K=\sum_q\omega\,J_q^\mathsf T\Lambda_q J_q$（Gram），
  $J_q=\partial\nabla p_K(x_q)/\partial d_K$，$d_K=(\delta_K,a_K,\tilde b_K)$。

## 4. fluxRule（$F=\partial E/\partial u$ 的预期形式）

$E_K$ 对局部数据线性 ⇒ 通量线性、矩阵常数：

$$
F_{K,\sigma}^{(m)}=\frac{\partial E_K}{\partial(\text{面组分量})}=[M_K d_K]_{\sigma,m}
=\sum_q\omega_{\tau q}\,\big[\Lambda_q\nabla p_K(x_q)\big]\cdot\nabla p_K^{(i)}(x_q),
$$

其中 $p_K^{(i)}=\mathcal R_K(e_i)$ 是第 $i$ 个单位数据的**共轭重构**。即：
**通量 = 物理通量 $\Lambda\nabla p_K$ 与共轭基梯度的求积配对** —— mimetic 伴随恒等式
$D=-M_c^{-1}G^\mathsf TM_f$ 的能量版（`../../mfd-survey/report.md` §1.3 启示 3）。

- 顶点残差：$\partial E_K/\partial u_\nu=\sum_{\sigma\ni x_\nu}\epsilon_{\nu,\sigma}F_{K,\sigma}^{(0)}$，
  $\epsilon_{\nu,\sigma}=\pm1$ —— **Eq. 16 逐字**（推导见 §5）。
- 边矩残差：$\partial E/\partial a_\sigma^{(m)}=F_{K,\sigma}^{(m)}+F_{L,\sigma}^{(m)}$（两胞平衡）。
- 单元矩残差：$\partial E/\partial\tilde b_K^{(j)}=$ 该 cell 一条平衡方程。
- 装配矩阵 $A=\sum_K \mathrm{scat}\,M_K\,\mathrm{scat}^\mathsf T$，**构造对称**（Hessian）。

## 5. conservation（P1：为何逐面单值 + 两端反号）

1. **每面一组数（单值）**：面组 $(\delta_\sigma,a_\sigma^{(m)})$ 由共享边定义，两胞看到同一组数；
   $\delta$ 由共享顶点值导出 ⇒ 单值。
2. **两端反号（Eq. 16 逐字）**：关键机制 = **$E_K$ 只通过 $\delta_K=D_Ku_K$ 依赖顶点值**。
   证明：顶点整体平移 $u_\nu\mapsto u_\nu+c$（$a,\tilde b$ 固定）不改 $(\delta,a,\tilde b)$
   （$\tilde b$ 用相对矩 $\Rightarrow$ 平移下 $\int(u+c)\varphi-(\bar\nu+c)\int\varphi$ 不变）
   ⇒ $E_K$ 平移不变 ⇒ 层级方向导数 $=0$ ⇒ $\partial E_K/\partial u_K=D_K^\mathsf TF_K^{(\delta)}$，
   $(D_K^\mathsf TF)_\nu=F_{\text{离}\nu}-F_{\text{入}\nu}$ —— 两端反号是链式法则的符号结构，不是假设。
3. **边矩/单元矩方程**：每 DOF 一条守恒律（两胞求和 = 荷载；cell 自平衡）。
4. **全局守恒**：常数 $\in\ker A$ + 对称装配 ⇒ $\mathbf 1^\mathsf T(Au-Q)=-\mathbf 1^\mathsf TQ$
   （telescoping，无需逐面）。

对照 recipe §3 本质判据（$E_K=E_K(\text{面变量})$ 且单元局部 ⇒ 每面一组数、两端反号）：满足。
**代价写明**：为保 P1 付出的自由度 = 每边 $k-1$ 个边矩 + 三角形每胞 1 个泡矩。

## 6. kernel（P2：核刻画 + 稳定项/顶替论证）

### 6.1 顶替论证（承重墙替换）

Eq.7+Eq.11 的五步链（recipe §2.3）在高阶没有直接类比；顶替物 = **unisolvency 定理**：

> **定理 U（几何无关）**：矩映射 $\mathcal D:P_k/\mathbb R\to\mathbb R^{\mathrm{rank}}$，
> $p\mapsto(\delta_\sigma,\ a_\sigma^{(m)},\ \tilde b_K^{(j)})$ 是单射。

**证明（三步，规则 1 脱 Lean）**：
1. **边条件杀迹**：若 $\delta_\sigma=0$ 且 $a_\sigma^{(m)}=0\ (m=1..k-1)$，则
   $\int_\sigma\partial_t p\cdot q_m=0\ \forall m=0..k-1$，即 $\partial_t p|_\sigma\perp P_{k-1}(\sigma)$；
   但 $\partial_t p|_\sigma\in P_{k-1}(\sigma)$ ⇒ $\partial_t p|_\sigma=0$ ⇒ $p|_\sigma\equiv v$（常数）。
   所有边的常数在顶点处自动相容 ⇒ $p=v$ 于 $\partial K$。
2. **泡空间**：$p-v\in I(\partial K)\cap P_k=(\ell_1\cdots\ell_{n_K})\,P_{k-n_K}$
   （$p-v$ 被每条边线整除；边线互异）⇒ $\dim=\binom{k-n_K+2}{2}$（$k\ge n_K$，否则 0）。
   即 $p=v+\sum_j c_j\varphi_j$。
3. **泡矩杀泡**：$\tilde b_j=\int p\varphi_j-\bar\nu(p)\int\varphi_j=\sum_i c_i G_{ij}$，
   $G=(\int\varphi_i\varphi_j)$ 为泡基 Gram（SPD）⇒ $c=0$ ⇒ $p\equiv v$ ⇒ 在 $P_k/\mathbb R$ 中为 0。∎

### 6.2 核的刻画

- **局部**：$M_K=\sum_q\omega J_q^\mathsf T\Lambda_qJ_q$；$E_K=0\Leftrightarrow\nabla p_K=0
  \Leftrightarrow(\delta,a,\tilde b)=0$（常数数据为零向量）⇒ **$M_K\succ0$（面坐标下严格正定）**。
- **全局**：$E=0\Rightarrow$ 每胞 $p_K\equiv c_K$；共享顶点值 ⇒ $c_K=c_L$（网格连通）⇒
  $\ker A=$ 常数，$\dim=1$。Dirichlet 固定常数 ⇒ $A_{\mathrm{int}}\succ0$（Thm 3.3 同款论证）。
- **稳定项：不需要**。unisolvency 是恒等式，不是谱稳定化条件 —— 这正是对 MFD
  「$\sigma^*$ 参数族」的新颖性切口（mfd-survey §1.3 启示 1）。退化兜底（运行时守卫，非参数）：
  矩阵 $\sigma_{\min}$ 检查，不合格单元降 $k$（recipe §5.1 修补 2）。

### 6.3 可红灯承重断言

- **U-det（三角形 $k=3$）**：$10\times10$ 矩系统（顶点 3 + 边矩 6 + 泡矩 1）归一化行列式
  $|\det|>\tau$ 在全部可容三角形上（几何无关性 ⇒ 应为普正常数 $\times$ 面积幂）。
- **核维数**：`nullity(A)=1`（不是只查 $B\mathbf 1=0$+PSD —— recipe §2.3 已指出老测试查不出零模）。
- **P2/P3 分离警告**：删泡矩后核维数仍可 =1（min-norm 惯例下 $M_K\succ0$ 照旧），
  **但 P3 复现死**（泡场能量匹配失败）——所以两条断言必须分开查，见 §10。

## 7. consistency（P3：多项式复现 ⇒ k 阶）

1. **复现**：$u\in P_k\Rightarrow \mathcal D(u)$ 为数据 $\Rightarrow$ 定理 U ⇒ $\mathcal R_K(\mathcal D(u))=u$
   $\Rightarrow E_h(u,u)=\frac12\int_K\nabla u^\mathsf T\Lambda\nabla u$ **精确**（求积次数足够）。
2. ⇒ 双线性型在 $P_k\times P_k$ 精确 ⇒ Bramble–Hilbert：能量一致性
   $|E(u,u)-E_h(u_h,u_h)|\le C h^k|u|_{k+1}$（仿射尺度 + 引理 1）。
3. **期望阶（待验证波判定，不作已证）**：能量范数 $k$ 阶；L² 经对偶论证 $k+1$ 阶。
   非凸/窄条网格可能掉阶（recipe §5.4），验证网格族要带 chunkiness 记录。
- 红灯：$P_3$ 测试场能量匹配 $>10^{-12}$（相对）即红；光滑基准实测阶 $<k$ 即红。

## 8. parameters（P4：应为空或几何定标）

**空。** $q_m,\varphi_j$ = 规范基（缩放 Legendre / 泡基），求积 = 环三角形上次数精确规则 ——
全部为几何定标/维度归一，不进一致性。**无稳定化参数、无经验常数**。P4 红灯：
人为加入任何稳定项后，若 $P_k$ 复现测试仍声称绿 ⇒ 复现测试本身失效（变异检查）。

## 9. mathSketch（脱离 Lean 的完整数学论证）

**记号**：$T_{K,\sigma}=\triangle(x_K,x_\nu,x_{\nu^+})$，$\mathcal E_K$ 环三角形集，$\sum_\tau S_\tau=|K|$。

**(i) 边矩的完备性**：$\{1,q_1,\dots,q_{k-1}\}$ 是 $P_{k-1}(\sigma)$ 的 $L^2(\sigma)$ 正交基
（缩放 Legendre），故 §6.1 第 1 步的「正交 ⇒ 为零」是维数计数而非估计：$k$ 个矩条件恰好
钉死 $\partial_t p|_\sigma\in P_{k-1}(\sigma)$（$k$ 维），逐边精确。

**(ii) 泡空间引理**：$I(\partial K)\cap P_k=(\ell_1\cdots\ell_{n_K})P_{k-n_K}$。
（$p|_{\sigma_i}=0$ 于线段 ⇒ 于整条边线 ⇒ $\ell_i\mid p$；边线两两互异 ⇒ 乘积整除。）
三角形 $k=3$：$I(\partial K)\cap P_3=\mathrm{span}\{\lambda_1\lambda_2\lambda_3\}$，1 维；
$\int_T\lambda_1\lambda_2\lambda_3=|T|/60>0$ ⇒ 泡可见于任何非退化泡矩。四边形 $k=3$：
$\deg(\ell_1\ell_2\ell_3\ell_4)=4>3$ ⇒ 泡空间 $=0$，无需单元未知量。

**(iii) unisolvency（定理 U）**：§6.1 三步。**几何无关**：所有条件在逐边参数 $t$ 与重心坐标
下表述，无形状正则性假设 —— 与 MFD 谱稳定常数藏在 chunkiness 里形成对照（新颖性卖点）。

**(iv) 能量结构**：$p_K$ 对数据线性（模常数）⇒ $E_K=\frac12 d^\mathsf TM_Kd$；
$M_K$ = 加权 Gram ⇒ 对称半正定逐项可见；$E_K=0\Rightarrow\nabla p_K=0\Rightarrow d=0$ ⇒ 局部正定。
全局核：$E=0\Rightarrow$ 逐胞常数，共享顶点 ⇒ 全局常数。**对称/凸性与 P1 全部是结构结果**
（保留 SM-VFVM 的设计纪律：先能量后矩阵）。

**(v) P1 链**：§5 的平移不变性论证（$\tilde b$ 的相对化是关键：它把单元层级信息与顶点层级
解耦，使 $E_K$ 对顶点整体平移严格不变）。于是顶点残差纯 $\pm$ 通量散度，Eq. 16 逐字。

**(vi) 求积计数**：$\nabla p_K\in(P_{k-1})^2$，被积函数次数 $2(k-1)+\deg\Lambda$
⇒ 求积阶 $\ge 2(k-1)+\deg\Lambda$ 时 $E_K$ 等于真能量积分；一点采样只够 $k=2$（P1 梯度为常向量），
对 $k\ge3$ 必掉阶（recipe §5.2）。矩阵与能量同规则 ⇒ Hessian 恒等式不漂移。

**(vii) 复现 ⇒ 阶**：$P_k$ 双线性型精确 + Bramble–Hilbert（仿射等价 + Deny–Lions）
⇒ 单元一致性 $O(h^k)|u|_{k+1}$；全局阶依赖椭圆正则性与 FV 对偶论证（验证波项）。

**(viii) OP-1 规避**：OP-1 杀的是「纯两点对角面跳跃」能量类（缺口 $(h^3/6)(p'')^2$）。
本能量 $\partial^2 E/\partial\delta_i\partial\delta_j\ne0$（$\nabla p_K$ 耦合全体面变量）⇒ 交叉项在场，
不属受限类；验证波应显式断言 $M_K$ 非对角元 $\ne0$（变异：把重构退成逐面独立 ⇒ OP-1 缺口应复现）。

**(ix) 三角形 $k=3$ 方形系统的具体形态**：条件 = $p(x_\nu)=u_\nu$（3）+ $\int_\sigma\partial_t p\,q_{1,2}$
（$2\times3=6$）+ 泡矩（1）= 10 = $\dim P_3$。unisolvency 即 $10\times10$ 行列式非零；
由 (i)(ii)(iii)，该行列式在**所有**非退化三角形上同号非零（$\propto$ 面积幂 × 普正常数），
可直接做数值红灯断言。

## 10. falsifiable（可证伪陈述：什么观测判死）

| # | 陈述 | 判死观测 |
|---|---|---|
| F1 | 定理 U 成立（三角形 $k=3$：$|\det_{10\times10}|>\tau$ 普适） | 任一可容三角形 $\det=0$（归一化后 $<\tau$）⇒ **死**（须改矩组或加未知量） |
| F2 | 泡必要性：仅边矩（无单元泡矩）不可能复现 $P_3$ 能量 | 若有人构造出「仅边矩」能量复现 $\int\|\nabla(\lambda_1\lambda_2\lambda_3)\|^2$ ⇒ **我的必要性论断死** |
| F3 | 全局核维数 = 1 | `nullity(A)>1` on 可容网格族 ⇒ **死**（或需稳定项=设计失败） |
| F4 | 复现阶：光滑基准能量范数阶 $\ge k$ | 实测 $<k$（排除已记录的非凸退化）⇒ **死**（先查求积，再查重构） |
| F5 | 求积必要性：$2(k-1)+\deg\Lambda$ 不可降 | 一点 $\Lambda$ 采样下 $P_3$ 能量匹配仍绿 ⇒ **我的求积论断死**（说明测试本身没测到） |
| F6 | 单元矩计数公式 $\binom{k-n_K+2}{2}$ 足够 | 某 $(K,k)$ 按公式配齐后 $\det$ 仍 $=0$ ⇒ **公式死**（泡空间刻画错） |

## 11. mutation（变异点 → 应变红的断言）

| 改坏什么 | 应变红 | 备注 |
|---|---|---|
| 删掉单元泡矩 $\tilde b_K$（三角形 $k=3$） | **P3 复现**（泡场能量匹配）+ **U-det**（秩 9<10） | 核维数断言**仍绿** —— 证明 P2/P3 承重不同，验证波须两条都查 |
| 删掉最高边矩 $a^{(k-1)}$ | P3 复现（$P_k$ 切向信息缺一维） | — |
| 求积降为一点 / $\Lambda$ 单点采样 | P3 能量匹配（立方场） | recipe §5.2 静默失败的直接变异 |
| 某求积点 $\Lambda$ 改非 SPD | 凸性/PSD 断言（$\lambda_{\min}(M_K)<0$） | — |
| $\delta$ 一条边定义反号 | Eq. 16 两端反号断言 | 与 P1 链式法则对照 |
| 顶点值改绝对量（$\tilde b$ 不做相对化） | 平移不变性 ⇒ 两端反号断言 | §5 机制的直接变异 |
| 把重构退成逐面独立（杀交叉项） | OP-1 缺口复现断言（$(h^3/6)(p'')^2$） | mathSketch (viii) 的变异检验 |
