# aug-1：SIPG 型增广能量 + 静态凝聚（矩作辅助变量，凝聚到单元平均）

> 角度：增广能量 + 静态凝聚族。证据基线：`../../smvfvm-recipe/recipe.md`（能量→通量→Hessian 链、
> 面局部性判据）、`../../mfd-survey/report.md`（Gram+核补、互伴随 `D=−M_c⁻¹GᵀM_f`）。
> 纪律：Schur 对称 ≠ 面局部守恒，两步分开推导（见 mathSketch §4、§5），雾区如实标注。

## id

`aug-1`

## name

SIPG 破碎空间增广能量，静态凝聚内部梯度矩到单元平均

## energy（增广能量显式式）

网格：多边形胞 $K$（重心 $x_K$，面积 $|K|$），面 $\sigma=K|K'$，单位法向 $\hat n_\sigma$（$K\to K'$），
$d_\sigma=x_{K'}-x_K$，$h_\sigma=|d_\sigma|$。破碎试探函数（$P_1$ 最小实例，高阶见 variables）：

$$v|_K(x)=\bar u_K+g_K\cdot(x-x_K),\qquad [v]_\sigma=v|_K-v|_{K'},\quad
\{\Lambda\nabla v\cdot n\}_\sigma=\hat n_\sigma\cdot\tfrac12(\Lambda_K g_K+\Lambda_{K'}g_{K'}).$$

增广能量 = SIPG 二次型（破碎梯度能 + 面跳罚 + 一致性交叉项）：

$$\boxed{\ \hat E(\bar u,g)=\underbrace{\sum_K\tfrac12|K|\,g_K^{\mathsf T}\Lambda_K g_K}_{\text{破碎空间梯度能}}
+\sum_\sigma\underbrace{\frac{\eta_\sigma}{h_\sigma}\int_\sigma\tfrac12[v]_\sigma^2\,ds}_{\text{面跳罚}}
-\sum_\sigma\underbrace{\int_\sigma\{\Lambda\nabla v\cdot n\}_\sigma[v]_\sigma\,ds}_{\text{SIPG 一致性项}}\ }$$

直边面上 $\int_\sigma[v]\,ds=|\sigma|\,[\bar u]_\sigma$（因 $\int_\sigma(x-\bar x_\sigma)ds=0$），故全部是 $(\bar u,g)$ 的显式二次型。
协 coercivity：$\eta_\sigma\ge C_{\rm inv}(K,\sigma)$ 时 $\hat E=\tfrac12 a_{\rm SIPG}(v,v)$ 在破碎空间上强制（标准 SIPG 平方配方，见 mathSketch §2）。

## variables

| 变量 | 角色 | 个数 |
|---|---|---|
| $\bar u_K$ | 单元平均，**守恒量**，全局 DOF（凝聚后仅存的未知量） | 1/胞 |
| $g_K\in\mathbb R^2$ | **辅助变量**：胞内一阶矩（零均值线性模态的梯度） | 2/胞 |
| （高阶推广）$m_K^{(\alpha)},2\le|\alpha|\le k$ | 辅助变量：$P_k$ 零均值高阶模态矩 | $\dim P_k-1$/胞 |

矩方程 = 能量驻点条件：$\partial\hat E/\partial g_K=0$（2 个方程/胞；高阶时 $\partial\hat E/\partial m_K^{(\alpha)}=0$），
即 $E$–$L$ 方程在胞内高阶模态上的投影；它们唯一决定 $g^*=g^*(\bar u)$（$A_{gg}\succ0$，见 P2）。

## fluxRule（凝聚后 $F=\partial E/\partial u$ 显式形态）

凝聚后 $E(\bar u)=\min_g\hat E(\bar u,g)$。由包络定理（$z^*$ 处 $\partial\hat E/\partial g=0$）：

$$\frac{\partial E}{\partial \bar u_K}=\frac{\partial\hat E}{\partial\bar u_K}\Big|_{g=g^*}=\sum_{\sigma\in\partial K}\epsilon_{K,\sigma}F_\sigma ,$$

$$\boxed{\ F_\sigma=\frac{\eta_\sigma|\sigma|}{h_\sigma}\big(\bar u_K-\bar u_{K'}\big)-\frac{|\sigma|}{2}\,\hat n_\sigma\cdot\Lambda\big(g_K^*+g_{K'}^*\big)\ }$$

单值面通量：$F_\sigma$ 是**每面一个数**，进 $K$ 方程 $+F_\sigma$、进 $K'$ 方程 $-F_\sigma$（符号来自 $\partial[v]/\partial\bar u_K=+1$、
$\partial[v]/\partial\bar u_{K'}=-1$；面项只经 $[v]$ 依赖两侧，见 mathSketch §5）。$g^*=A_{gg}^{-1}B\bar u$ 为显式线性映射，
故 $F_\sigma$ 是 $\bar u$ 的显式线性泛函（stencil 见雾区 F-A）。

## conservation (P1)

- 单值性推导（不是免费）：面能 $e_\sigma$ 只依赖 $(\bar u_K,\bar u_{K'})$ 经反对称量 $[v]$ 与对称量 $\{\Lambda\nabla v\cdot n\}$；
  $\partial e_\sigma/\partial\bar u_K=-\partial e_\sigma/\partial\bar u_{K'}=F_\sigma$ ⇒ 望远镜守恒
  $\sum_{K}\sum_{\sigma\in\partial K}\epsilon_{K,\sigma}F_\sigma=F_{\partial\Omega}$，内面精确抵消。
- 变异可红：若罚项改用 $\{v\}^2$，单值性/守恒断言立刻变红（见 mutation M1）。

## kernel (P2)

- **辅助变量核**：$A_{gg}\succ0$（$\eta\ge\eta_0$ 时 SIPG 强制性限制到零均值破碎空间 ≅ $g$-空间；
  $\hat E(0,g)=0\Rightarrow g=0$）。凝聚合法。
- **Schur 后核**：$E(\bar u)=0\Rightarrow a(v,v)=0\Rightarrow$（平方配方）$\nabla v|_K=0\ \forall K$ 且 $[v]_\sigma=0\ \forall\sigma$
  $\Rightarrow v$ 逐胞常数 + 跨面连续 $\Rightarrow$ 全局常数（网格连通）。$\ker S=\mathrm{span}\{\mathbf 1\}$，维数恰 1；
  Dirichlet 后 $S\succ0$（同 SM-VFVM §2.4 的提升论证）。
- 验证断言须是**核维数 = 1**，不是只查 $B\mathbf 1=0$（配方 §5.1 教训）。

## consistency (P3)

- **仿射精确（patch test）**：$u$ 仿射、$\Lambda$ 常数 ⇒ 取 $v=u$（$g^*=\nabla u$，$\bar u=$ 均值）：$[v]=0$，
  $F_\sigma=-|\sigma|\hat n\cdot\Lambda\nabla u=$ 精确面通量；方程残差 0（源项用相容求积时）。
- $k=1$：$\|u-v\|_{L^2}=O(h^2)$、$|u-v|_{1,h}=O(h)$，SIPG 理论直接继承；凝聚是同一流形上的精确代数运算，不掉阶。
- 高阶（$P_k$ 矩）：需求积阶 $\ge 2(k-1)+\deg\Lambda$（配方 L3）；核论证须以 unisolvency 顶替 Eq.7/11 链（配方 §5.1，雾区 F-C）。

## parameters (P4)

- $\eta_\sigma=\hat\eta\cdot C_{\rm inv}(K,\sigma)$：局部逆迹常数做几何定标，$\hat\eta\ge1$ 通用常数。
- **诚实标注：P4 非空**——$\hat\eta$ 是 1 个真实自由参数（SM-VFVM 零参数的对照弱点）；阈值 $\eta_0$ 随网格形状漂移。

## mathSketch（脱离 Lean 的数学论证）

**§1 凝聚与 Schur 对称。** $\hat E(\bar u,g)$ 联合凸（§2）⇒ Hessian
$\begin{pmatrix}A_{\bar u\bar u}&A_{\bar u g}\\A_{g\bar u}&A_{gg}\end{pmatrix}$ 对称；$A_{gg}\succ0$ ⇒ 静态凝聚后
$S=A_{\bar u\bar u}-A_{\bar u g}A_{gg}^{-1}A_{g\bar u}$。对称性：$A_{gg}^{-1}$ 对称 ⇒ $(A_{\bar u g}A_{gg}^{-1}A_{g\bar u})^{\mathsf T}=A_{\bar u g}A_{gg}^{-1}A_{g\bar u}$，
即 Schur 补对称是"混合偏导可交换 + $A_{gg}$ 对称"的结构结果，无需 Schwarz 验证。正定：联合凸 + P2 核论证。

**§2 协 coercivity（平方配方）。** $a(v,v)=\sum_K\|\Lambda^{1/2}\nabla v\|^2+\sum_\sigma\frac{\eta}{h}\|[v]\|^2-2\sum_\sigma\int\{\Lambda\nabla v\cdot n\}[v]$；
交叉项 $|\int\{\Lambda\nabla v\cdot n\}[v]|\le C(\sum\|\nabla v\|^2)^{1/2}(\sum h^{-1}\|[v]\|^2)^{1/2}$
⇒ $\eta>C^2$ 时 $a(v,v)\ge \frac12\sum\|\nabla v\|^2+\frac{\eta-C^2}{2}\sum h^{-1}\|[v]\|^2\ge0$，等号 ⇒ 每胞 $\nabla v=0$、每面 $[v]=0$。

**§3 矩方程 = 驻点条件。** $\partial\hat E/\partial g_K=0$ 给出 $|K|\Lambda_K g_K-\sum_{\sigma\in\partial K}\big(\frac{\eta}{h}\int[v]\,\partial[v]/\partial g_K-\int\{\cdot\}\partial[v]/\partial g_K\big)=0$，
即 $E$–$L$ 方程在胞内高阶模态上的矩；其解 $g^*(\bar u)$ 唯一（$A_{gg}\succ0$）。

**§4 面局部性推导（Schur 对称 ≠ 面局部，显式做，不跳）。**
(i) $\hat E=\sum_K(\text{胞项})+\sum_\sigma e_\sigma(\bar u_K,g_K;\bar u_{K'},g_{K'})$，面指标求和；
(ii) 面项 $e_\sigma$ 对 $(\bar u_K,\bar u_{K'})$ 只经 $[v]=v_K-v_{K'}$（反对称）与 $\{\Lambda\nabla v\cdot n\}$（对称）依赖；
(iii) 包络定理：$\partial E/\partial\bar u_K=\partial\hat E/\partial\bar u_K|_{g^*}$，且 $v_K$ 对 $\bar u_K$ 的导数是常函数 1；
(iv) 逐面算导 ⇒ $\partial e_\sigma/\partial\bar u_K=F_\sigma=-\partial e_\sigma/\partial\bar u_{K'}$：**每面一个数、两端反号**。
这与配方 §3 的本质判据一致：$E=E(\text{面变量})$ + 单元局部 ⇒ 面局部自动；本候选里面变量 = $([v],\{\Lambda\nabla v\cdot n\})$。
若面项改依赖 $\{v\}$ 或跨面平均（非跳量），(ii) 失效 ⇒ 单值性破——这是判死路径而非技术细节。

**§5 与 MFD 互伴随的关系。** 凝聚格式的"散度–恢复"对是**从能量构造出来的**（伴随恒等式是包络定理的输出），
不是像 MFD 那样把 $D=-M_c^{-1}G^{\mathsf T}M_f$ 当公设；这是构造路径差异（mfd-survey §3.2 的立足处之一）。

**雾区（如实）**
- **F-A**：$A_{gg}$ 由面项使胞间耦合（块三对角），$g^*=A_{gg}^{-1}B\bar u$ 严格说是全局（衰减）stencil；
  "单值面通量"精确成立，但"两点半径 stencil"不成立——显式 = 有限矩阵公式，实用局部性（一环）未证。
- **F-B**：$\eta_0$ 依赖逆迹常数，畸变/非凸网格上阈值漂移，条件数随 $\eta$ 涨。
- **F-C**：$k\ge2$ 的核=常数须 unisolvency 条件顶替 Eq.7/11（配方 §5.1），本 spec 未证。

## falsifiable（可证伪陈述）

1. 随机多边形族（含非凸、窄条）上相对不对称 $\|S-S^{\mathsf T}\|/\|S\|>10^{-12}$ ⇒ 死。
2. 仿射 patch test：$F_\sigma$ 与 $-|\sigma|\hat n\Lambda\nabla u$ 相对误差 $>10^{-12}$ ⇒ 死。
3. Dirichlet 后 $\lambda_{\min}(S)\le0$，或全局面核维数 $\ne1$ ⇒ 死。
4. 同面两侧通量不严格反号（$|F^{K}_\sigma+F^{K'}_\sigma|>10^{-12}\|F\|$）⇒ 死。
5. 光滑解族 $L^2$ 收敛阶 $<2-\varepsilon$（$k=1$）⇒ 死。
6. 收敛阶/常数对 $\hat\eta$ 强敏感（$\hat\eta\in[1,10]$ 间阶变化）⇒ P4 弱点坐实，降级。

## mutation（变异点）

- **M1**：罚项 $\int[v]^2\to\int\{v\}^2$ ⇒ 常数离开核 + 通量不反号 ⇒ 断言 3、4 必红。
- **M2**：删 SIPG 一致性交叉项 $-\int\{\Lambda\nabla v\cdot n\}[v]$ ⇒ 仿射 patch test 必红（断言 2）。
- **M3**：不做凝聚、老式代入 $g=R(\bar u)$ 进通量（aug-2 §"旧格式"同款）⇒ 对称断言 1 必红。
- 每条变异须在旧状态上跑红一次才算断言成立（模板纪律）。
