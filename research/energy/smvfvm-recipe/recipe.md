# SM-VFVM 高阶化配方（机制链精读提取）

> **2026-12-15 audit correction.** See [`face-flux-audit.md`](face-flux-audit.md): the cell flux
> `F_{K,sigma}` is a per-cell energy gradient and is **not** a single-valued shared-face flux
> (`max|s1 F1 + s2 F2|` is of the same order as the flux, also at the discrete solution).
> The "两端反号" statements below refer to the two endpoints of one cell's edge difference
> through `D_K^T`, not to two adjacent cells sharing a face. SM-VFVM remains the energy→Hessian
> reference but does not meet the project P1 single-face-flux gate as implemented.

> 来源：`~/AI/SM-VFVM-cm/README.md` §1（公式编号沿用 Cheng–Wu–Zhang 论文）+ `smvfvm/`
> 源码（`gradients.py` / `energy.py` / `assembler.py` / `tests/test_scheme.py`）。
> 目的：把 SM-VFVM（二阶、参数无关、SPD、顶点型 FVM）成功的机制拆到每条公式，
> 为 HOFVM 的「高阶 + SPD」能量格式提供第一原理。
> 另见同目录 `cheatsheet.md`（公式速查表）。

记号：$K$ 多边形单元（$n_K$ 顶点 $x_1..x_{n_K}$，逆时针，环编号）；边
$\sigma=[x_\nu,x_{\nu^+}]$；环三角形 $T_{K,\sigma}=\triangle(x_K,x_\nu,x_{\nu^+})$，
面积 $S_{K,\sigma}$，重心 $x_{K,\sigma}$，$\Lambda_\sigma=\Lambda(x_{K,\sigma})$；
对偶边积分法向 $N^*_{K,\sigma}=J(x_\sigma-x_K)$（$J$ 旋转 90°）；
面差分 $\delta_{K,\sigma}=u_\nu-u_{\nu^+}$（Eq. 4），$\delta_K=D_Ku_K$，
$D_K$ 是环关联矩阵（$D[i,i]=1,\ D[i,i+1]=-1$）。

---

## 1. 机制链逐步拆解

### 1.0 种子：面基变量 δ（Eq. 4）

**为什么存在**：顶点型 FV 的"面"就是网格边；把 $n_K$ 个顶点值换成 $n_K$ 个边差分
（秩 $n_K-1$，恰好商掉常数）是整条 SPD/守恒链的种子：**能量只要只通过 δ 看顶点值，
对称、核含常数、两端反号三件事全部变成链式法则的结构结果**（见 §2、§3）。

**精确性依赖**：$D_K$ 是环的关联矩阵，$\ker D_K=$ 常数（这是"核=常数"论证的一半，
见 §2.3）。

### 1.1 环三角形数据 $S_{K,\sigma},x_{K,\sigma},\Lambda_\sigma$（Eq. 3）

**为什么存在**：多边形没有单元形状函数，环三角形是把 $K$ 剖成"可积块"的最自然方式；
每块给能量一个求积点、给张量一个采样点。**张量只在每环三角形一个点上被采样**
（"参数无关"的一部分：不求 $\Lambda^{-1}$、无稳定化参数）。

**精确性依赖**：$K$ 关于重心星形 ⇒ 环三角形不退化、$S_{K,\sigma}>0$（凸性的来源之一）。
与材料界面对齐（分片常数 $\Lambda$ 时）。

### 1.2 对偶法向 $N^*$ 与几何恒等式 Eq. 7

$$\sum_\sigma |\sigma|\,N^*_{K,\sigma}t_\sigma^{\mathsf T}=|K|\,I. \qquad (\text{Eq. 7})$$

**为什么存在**：$N^*$ 是对偶边 $[x_\sigma,x_K]$ 的积分法向，离散散度定理的几何输入。
Eq. 7 是它唯一的自洽条件（测试 `test_eq7_holds_on_all_meshes` 在 4 种网格族上数值验证）。

**精确性依赖**：纯几何，任何多边形（含非凸）逐字成立。
**注意：Eq. 7 是 LP 性质与核论证共同的承重墙**（下面 1.4、§2.3 都回指它）。

### 1.3 平均梯度 $g_K$（Eq. 5）

$$g_K=-\frac1{|K|}\sum_\sigma N^*_{K,\sigma}\,\delta_{K,\sigma}.$$

**为什么存在**：多边形上"总平均梯度"的散度定理型定义。对仿射 $u=a+b^{\mathsf T}x$：
$\delta_\sigma=-|\sigma|b^{\mathsf T}t_\sigma$，代入并用 Eq. 7 ⇒ $g_K=b=\nabla u$（一阶精确）。
它为 $G_{K,\sigma}$ 提供**法向信息**（边差商只给切向）。

**精确性依赖**：Eq. 7。

### 1.4 边差商残差 $\varrho_{K,\sigma}$（Eq. 8）

$$\varrho_{K,\sigma}=t_\sigma^{\mathsf T}g_K+\frac{\delta_{K,\sigma}}{|\sigma|}.$$

**为什么存在**：$\delta_\sigma/|\sigma|$ 是切向导数的**逐边精确**逼近（对仿射精确），
比 $g_K$ 的切向分量更局部；$\varrho$ 量化两者之差，供 $G$ 修正切向分量。
对仿射：$t^{\mathsf T}b+(-|{\sigma}|b^{\mathsf T}t)/|{\sigma}|=0$ ⇒ $\varrho=0$。
其机理角色（1.6 统一说）：$G_{K,\sigma}$ 的切向分量被强制等于边差商。

**精确性依赖**：$g_K$ 与 $\delta/|\sigma|$ 都对仿射精确（⇒ 残差对仿射消失）。

### 1.5 重心修正 $\varsigma_K$（Eq. 10）与平均恒等式 Eq. 11

$$\varsigma_K=\frac1{|K|}\sum_\sigma S_{K,\sigma}t_\sigma\varrho_{K,\sigma},
\qquad \frac1{|K|}\sum_\sigma S_{K,\sigma}G_{K,\sigma}=g_K. \ \ (\text{Eq. 11})$$

**为什么存在**：直接取 $g_K-t_\sigma\varrho$ 会破坏面积平均性质；$\varsigma$ 用面积权重把
残差回投，**恰好**恢复 Eq. 11。Eq. 11 有两个下游客户：(a) LP（1.6）；
(b) 核=常数论证（§2.3）。

**精确性依赖**：$\sum_\sigma S_{K,\sigma}=|K|$（环三角形剖分恒等式）+ Eq. 7。

### 1.6 环三角形辅助梯度 $G_{K,\sigma}$（Eq. 9）与 LP（Eq. 12）

$$G_{K,\sigma}=g_K-t_\sigma\varrho_{K,\sigma}+\varsigma_K.$$

**机制读法**：$t_\sigma^{\mathsf T}(G_{K,\sigma}-\varsigma_K)=-\delta_\sigma/|\sigma|$ ——
**切向分量 = 边差商（逐边精确），法向分量 = 面积平均梯度，$\varsigma$ 做全局矩匹配**。
这与 VEM 的"切向微分算子 + 投影校正"是同构思想。

**LP（Eq. 12）**：对仿射 $u$，$\varrho=0,\ \varsigma=0,\ g=\nabla u$ ⇒ $G_{K,\sigma}=\nabla u$。
推导只用了 Eq. 7 —— **LP 性质的全部依赖就是 Eq. 7**。

**精确性依赖**：Eq. 7（LP）+ Eq. 11（平均性质）。

### 1.7 单元能量（Eq. 13）

$$E_K(u_h)=\frac12\sum_{\tau\in\mathcal E_K}S_{K,\tau}\,G_{K,\tau}^{\mathsf T}\Lambda_\tau G_{K,\tau}.$$

**为什么存在**：
1. **凸性**：$S>0$、$\Lambda\succ0$ ⇒ $E_K\ge0$ 且是 δ 的二次型 ⇒ Hessian 半正定、
   通量线性、矩阵常数。
2. **一致性**：LP ⇒ 对仿射解 $G=\nabla u$，能量=真能量的环三角形一点求积（$O(h^2)$），
   与二阶格式匹配。**一点采样的 $\Lambda$ 在这里足够**，因为被积函数是（仿射梯度的）二次式。
3. **局部凸和**：多边形能量拆成环三角形上的平方和 —— 这是"能量=面变量的凸和"的物理形态。

**精确性依赖**：$\Lambda_\sigma$ SPD；求积只需积出仿射 $G$ 的能量。

### 1.8 通量 = 能量梯度（Eq. 15–18）

$F_{K,\sigma}=\partial E_K/\partial\delta_{K,\sigma}$。Eq. 17–18 的
$q=-\Lambda G$、$\bar q$、$c=\frac{S}{|\sigma|}t^{\mathsf T}(q-\bar q)$、$F=c+N^{*\mathsf T}[\cdots]$
**只是链式法则的解析整理**（δ→g→ϱ→ς→G 三条路径的合并同类项），不含新原理。

**为什么存在**：这是 SPD 的**引擎** —— 通量定义为能量的（离散变分）导数，
矩阵就是 Hessian，对称性不再需要证明而由构造成立。物理上 = Euler–Lagrange。

**精确性依赖**：$E_K$ 对 δ 二次（自动）；Eq. 17–18 的显式形式与链式法则严格等价
（`energy.py` 用基向量求值算 $A_K$，把这条等价性留给数值检查）。

### 1.9 Hessian 矩阵（Eq. 24）与两端反号守恒（Eq. 16、19）

$A_K=\partial^2E_K/\partial\delta_K^2$，$F_K=A_K\delta_K$；
$B_K=D_K^{\mathsf T}A_KD_K$；全局 $A=\sum_K B_K$；
FV 方程 $\sum_{K\ni x_\nu}\sum_{\sigma\ni x_\nu}\epsilon_{\nu,\sigma}F_{K,\sigma}=Q_\nu$
（Eq. 19），$\epsilon_{\nu,\sigma}=\pm1$。

**为什么存在**：$B_K$ 是顶点层矩阵；$\epsilon$ 的两端反号不是假设，是
$\partial E/\partial u = D_K^{\mathsf T}(\partial E/\partial\delta)$ 的符号结构（§3）。

**精确性依赖**：δ=D u 的环结构；无其它。

---

## 2. SPD 证明的承重点

### 2.1 对称：**构造对称**（Gram 形式），不是事后用 Schwarz 验证

$E_K$ 是标量二次型 ⇒ $A_K$ 是 Hessian，数学上等价于混合偏导可交换；
但**设计上是"先有能量、后有矩阵"**，显式形式为

$$A_K=\sum_{\tau}S_{K,\tau}\,J_\tau^{\mathsf T}\Lambda_\tau J_\tau,
\qquad J_\tau=\frac{\partial G_{K,\tau}}{\partial\delta_K}\in\mathbb R^{2\times n_K},$$

即加权 Gram 矩阵 —— **对称是逐项可见的**。代码证据：`energy.py` 用基向量求值
（线性映射的矩阵表示）拿 $A_K$，"symmetry is then an independent numerical check"；
`assembler.py` 的 `A = 0.5*(A+A.T)` 只是浮点卫生，不是数学修补。

### 2.2 半正定：凸性

$S_{K,\tau}>0$、$\Lambda(x)\succeq\alpha I\succ0$ ⇒ 每个平方项非负 ⇒ $A_K\succeq0$。

### 2.3 正定（模常数）：**Eq. 7 + Eq. 11 + 环关联矩阵**，逐步链

$\ker B_K=$ 常数分两半：

**(a) $\ker D_K=$ 常数**：$D_K$ 是环的关联矩阵，$u\mapsto(u_i-u_{i+1})$，
$\ker D_K=\{u:\ u_i\equiv\text{const}\}$（秩 $n_K-1$）——纯组合事实。

**(b) $A_K$ 在 δ 空间正定**（$E_K=0\Rightarrow\delta=0$），逐行推理：
1. $E_K=\frac12\sum S\,G^{\mathsf T}\Lambda G=0$ 且 $S>0,\Lambda\succ0$
   ⇒ $G_{K,\tau}=0\ \forall\tau$；
2. Eq. 11 ⇒ $g_K=\frac1{|K|}\sum S_\tau G_\tau=0$；
3. Eq. 8 ⇒ $\varrho_\sigma=t_\sigma^{\mathsf T}g_K+\delta_\sigma/|\sigma|=\delta_\sigma/|\sigma|$；
4. Eq. 9（$G_\sigma=0$）⇒ $\delta_\sigma=|\sigma|\,t_\sigma^{\mathsf T}\varsigma_K\ \forall\sigma$；
5. 代入 Eq. 5 并用 **Eq. 7**：
   $0=g_K=-\frac1{|K|}\sum_\sigma N^*_\sigma\delta_\sigma
   =-\frac1{|K|}\Big(\sum_\sigma|\sigma|N^*_\sigma t_\sigma^{\mathsf T}\Big)\varsigma_K=-\varsigma_K$；
6. $\varsigma_K=0$ ⇒ $\delta_\sigma=|\sigma|t_\sigma^{\mathsf T}\varsigma_K=0$。∎

于是 $\ker B_K=\ker D_K=$ 常数。**"D_K 的核=常数"在公式/代码里靠什么成立**：
公式层 = 上面 (a)+(b)，其中 (b) 的两根柱子是 Eq. 7 与 Eq. 11；
代码层 = `cell_vertex_matrix` 的 $B=D^{\mathsf T}AD$（D 手写循环关联矩阵），
测试 `test_cell_vertex_matrix_psd_kernel_constants` 断言 $B\mathbf1=0$ 与
$\lambda_{\min}\ge-10^{-8}$（**注意：测试只断言"常数∈核"+PSD；
"核恰为常数"是公式层论证，测试未断言核的维数** —— 高阶化时须补这条断言）。

### 2.4 全局 SPD 与 Dirichlet

$u^{\mathsf T}Au=2\sum_K E_K(D_Ku_K)\ge0$；=0 ⇒ 每单元限制为常数 ⇒（网格连通、
单元经共享顶点重叠）$u$ 全局常数。内点主子阵 $A_{\mathrm{int}}$（Thm 3.3）：
若 $u_{\mathrm{int}}\ne0$ 而能量为零，边界补零得全局零能量向量 ⇒ 常数 ⇒ 边界处为 0
⇒ 处处 0，矛盾 ⇒ $A_{\mathrm{int}}\succ0$。非齐次 Dirichlet 只做右端提升
（`assembler.py`：`b_int -= A[int][:, dirichlet] @ u_D`），不动矩阵。

**承重小结**：对称=构造（能量先行）；正定=Λ 正定（逐点）+ 单元核论证
（Eq. 7 + Eq. 11 + ker D）+ 连通性 + Dirichlet 固定常数。与网格质量无关
（星形只服务一致性/精度，不进代数证明）。

---

## 3. 面局部性的来源：为什么 ∂E/∂u 落成"每边一个数、两端反号"

逐项：

1. **能量写成环三角形（面指标）求和**：Eq. 13 的 $\sum_\tau$ 以面为指标，
   每面一项 $S_\tau G_\tau^{\mathsf T}\Lambda_\tau G_\tau$。
2. **能量只通过 δ 看顶点值**：$G_{K,\sigma}$（Eq. 9）全部由 $\delta_K$ 线性构成
   （`gradients.py` 三个小算子全是 `delta` 的线性映射）⇒ $E_K=E_K(\delta_K)$。
   —— 注意 $G_\tau$ 依赖**整个** $\delta_K$（经 $g$、$\varsigma$ 全局耦合），
   但**变量是面差分**，这才是关键。
3. **通量=对 δ 的导数**：$F_{K,\sigma}=\partial E_K/\partial\delta_{K,\sigma}$
   （Eq. 15）—— δ 空间每个面恰好一维 ⇒ **每面一个数**。
4. **装配的链式法则**：$\delta_K=D_Ku_K$ ⇒
   $\partial E_K/\partial u_K=D_K^{\mathsf T}F_K$，
   $(D_K^{\mathsf T}F)_\nu=F_{\text{离开 }\nu}-F_{\text{进入 }\nu}$
   —— **两端反号 = 关联矩阵的符号 = Eq. 16 的 $\epsilon_{\nu,\sigma}$**，
   不是额外假设。
5. **Eq. 18 的显式形状**印证局部性：$F_{K,\sigma}$ = 本面几何量（$S_\sigma,t_\sigma,N^*_\sigma$）
   + 单元共享量（$\bar q_K$、$\sum|{\tau}|c_\tau t_\tau$）——全在 cell 内。

**本质判据（高阶时用它检验）**：只要 $E_K=E_K(\text{面变量})$ 且单元局部，
"每面一组数、两端反号"就自动成立；破坏它只需让 $E_K$ 依赖面变量以外的东西。

---

## 4. 高阶化清单：逐条"要高阶必须替换/推广什么"

设目标 $k\ge2$ 阶精确（$P_k$-preserving）。

| # | 现构件（二阶） | 高阶替身 | 破不破 SPD/守恒 |
|---|---|---|---|
| L1 | $G_{K,\sigma}$：一阶精确（P1 精确）LP 梯度 | **$k$-exact 环三角形重构 $R_{K,\sigma}$**，三条候选路线见下 | 对称不动；正定看 L4 |
| L2 | 面变量 $\delta_\sigma$（每边 1 个数） | $P_k$ 模常数需要 $m_k=(k^2+3k)/2$ 个"面型"变量：**边矩** $\delta_\sigma^{(0)},\dots,\delta_\sigma^{(k)}$，或维持顶点 DOF 但接受 patch 耦合 | 决定面局部性（L5） |
| L3 | 能量 $G^{\mathsf T}\Lambda G$ + 每环三角形**一点**采样 | 形状**不变**（凸平方和保 SPD）：$E_K=\frac12\sum_\tau\omega_\tau(R_\tau u)^{\mathsf T}\Lambda_\tau(R_\tau u)$；换的是 $R$ 与求积：**求积阶 $\ge 2(k-1)+\deg\Lambda$**，$\Lambda$ 多点采样（每点仍 SPD ⇒ 凸性无损） | 凸性逐点保 |
| L4 | 核=常数：Eq. 7 + Eq. 11 链（§2.3） | 高阶版两条件：**$R$ 重现 $P_k$**（LP$_k$）+ **$R$ 的 injectivity/unisolvency**：$R_\tau u\equiv0\ \forall\tau$（或 $\nabla R_\tau=0$）⇒ $u$ 常数 | **这是最先破的一步**（§5.1） |
| L5 | 面局部性：$E_K=E_K(\delta)$ | 保局部的构造：**面矩 enrichment**（CPR/FR/HDG 型，变量挂在面上）或大单元内的**局部插值**（$n_K\ge\dim P_k$ 的多边形）；破局部的构造：顶点 patch 上的 LSQ/MLS 重构 | patch 重构 ⇒ Eq. 16 逐字失效，只剩全局守恒（常数∈核 + 对称装配） |
| L6 | Eq. 17–18 通量显式公式 | 无需推广：$F=\partial E/\partial(\text{面变量})$ 由自动微分/基向量求值给出（`cell_matrix` 路线直接可搬） | — |
| L7 | 源项 $Q_{K,\nu}$ 两点求积（Eq. 20）、边界 $g_D$ 插值 | 提阶到与 $k$ 匹配的求积 / 边界高阶逼近 | 只影响精度 |
| L8 | 误差范数 $\|\cdot\|_{0,h},|\cdot|_{1,h}$ | 高阶收敛验证用；核审计加断言"核维数 = 1" | 验证工具 |

**L1 的三条候选路线**（$G_{K,\sigma}$ 的高阶替身）：
- **(a) VEM 型矩匹配投影**（对原机制最忠实）：边上给 $k$ 阶切向数据（边矩）、
  单元内给矩条件，逐环三角形重构；原机制的"切向=边差商 + 法向=平均 + ς 矩匹配"
  直接推广为"边矩 + 单元矩 + 层次化矩匹配修正"。
- **(b) 顶点 patch 加权最小二乘 / MLS**：在 $x_{K,\sigma}$ 周围的顶点云上拟合 $P_k$，
  取梯度限制到 $T_{K,\sigma}$。实现最便宜，但 stencil 出圈（见 L5、§5.3）。
- **(c) 单元内插值**：$n_K\ge\dim P_k$ 的多边形上用自身顶点值插 $P_k$（大六边形以上
  $k=2$ 可行）；三角形/四边形不适用。

**"核=常数论证哪一步会破"（精确回答）**：破在 §2.3 的第 2→5 步 ——
Eq. 11（$G$ 的平均恒等式）与 Eq. 7（把 $g=0$ 转成 $\varsigma=0$）是**为 P1 公式量身
定制的两个恒等式**；$k$-exact 重构不再满足它们的直接类比，
"$G=0\Rightarrow\delta=0$" 不再自动，必须以 **unisolvency 条件**（L4）代之，
而 unisolvency 对 stencil 几何（窄条、退化 patch、rank-deficient 拟合）敏感。

**"面局部性在高阶下还保不保（哪个构造保）"（精确回答）**：
只要能量写成**面变量的函数**（L2 的 δ + 边矩）且单元局部 ⇒ 每面一组通量、
两端反号逐字成立；**面矩 enrichment（CPR/FR/HDG 型）保**。
顶点 patch 重构（L1b）不保：$E_K$ 依赖邻单元顶点，通量不再落成"每边一个数"，
只剩全局守恒（$\sum_\nu$ 残差 telescoping 仍成立，因常数仍在核里）。

---

## 5. 风险预判：最先断的环节与候选修补

### 5.1 【最先断】核=常数 / 正定性（L4）

**症状**：高阶重构出现零模（checkerboard / rank-deficient least squares）⇒
$B_K$ 半正定但 $\ker$ 变大 ⇒ $A_{\mathrm{int}}$ 不再正定，或条件数爆炸。
**候选修补**：
1. **面矩 enrichment 保证 unisolvency**：面变量个数凑满 $(k^2+3k)/2$ 且
   矩组对 $P_k$ 模常数是唯一决定的；
2. stencil admissibility 检查（LSQ 矩阵最小奇异值下界），不合格单元退 $k$；
3. 若加稳定化/修正项，**修正项自身必须是以常数为核的正定型**（否则把"核=常数"
   换成"核=更大"，等于拆承重墙）；
4. 验证侧：测试断言升级为**核维数 = 1**（现测试只查 $B\mathbf1=0$ + PSD，
   查不出零模），并做变异测试确认断言能红。

### 5.2 【次先断】求积 / 张量采样掉阶（L3）

**症状**：$k$ 阶梯度配一点采样的 $\Lambda$ 与低阶求积 ⇒ 能量一致性退回 $O(h^2)$，
收敛阶卡在 2 —— **格式看着高阶、实测二阶**（静默失败，最危险）。
**候选修补**：环三角形上 $2(k-1)+\deg\Lambda$ 阶求积；$\Lambda$ 多点采样
（凸性逐点保留，不影响 SPD）；能量值与矩阵共用同一求积（保 Hessian 一致性）。

### 5.3 【结构性张力】面局部性 ↔ patch 数据（L5）

**症状**：$k\ge2$ 时三角形/四边形的自身顶点值不够定 $P_k$，重构必须出圈 ⇒
Eq. 16 的"每边一数、两端反号"不再逐字成立，只有全局守恒。
**候选修补**（三选一，按 HOFVM 目标排序）：
1. **面矩 enrichment**（保逐面守恒 + 保对称，代价是每面多个自由度）；
2. 接受弱守恒（全局 telescoping）+ patch 局部能量，保对称与 SPD，
   显式测试 $\sum_\nu$(残差)=0 与 $A=A^{\mathsf T}$；
3. 只在 $n_K\ge\dim P_k$ 的大多边形上做单元内插值（对通用网格不成立，慎选）。

### 5.4 【顺带】网格正则性抬门槛

现方案在非凸网格上 $H^1$ 已掉到 1 阶（README §4）；高阶化对网格的
chunkiness / $k$-正则假设更严，$k$ 阶精度的验证网格族要先备好。

---

## 6. 一句话收束

SM-VFVM 的全部 SPD 性来自一个设计纪律：**先写标量能量（凸、面变量的平方和），
通量与矩阵都由它求导而来**；精确性来自一个几何恒等式（Eq. 7）+ 一个矩匹配修正
（Eq. 10–11）；守恒与面局部性来自一个变量选择（δ=D u）。
高阶化**不动**"能量先行"与"凸平方和"（对称/凸性免费保住），
**要换**的是梯度重构（P1 → $k$-exact）与面变量（1 个/边 → 边矩组），
**会破**的是核=常数论证的两条恒等式（须以 unisolvency 条件顶替），
**可保**的是面局部性——前提是把新自由度挂在面上（面矩 enrichment），而不是挂在 patch 上。
