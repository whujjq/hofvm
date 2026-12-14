# aug-2：LS 恢复能量 + 凸稳定项的凝聚版（面支撑拟合缺陷）

> 角度：增广能量 + 静态凝聚族。对照 `aug-1`（SIPG 罚+一致性交叉项）：本候选用
> **最小二乘恢复拟合缺陷（面支撑）**做 $z\leftrightarrow\bar u$ 耦合，**凸稳定项**控辅助核。
> 证据基线同 aug-1；MFD 教训（`../../mfd-survey/report.md` §1）：互伴随 `D=−M_c⁻¹GᵀM_f`
> 一条恒等式给守恒+对称——本候选的卖点是该伴随性**由能量构造导出**而非公设。

## id

`aug-2`

## name

LS 恢复能量（面支撑拟合缺陷）+ 凸稳定项，静态凝聚恢复矩到单元平均

## energy（增广能量显式式）

记号：面 $\sigma=K|K'$，$\hat n_\sigma$（$K\to K'$），$d_\sigma=x_{K'}-x_K$，$h_\sigma=|d_\sigma|$，
$\delta_\sigma=\bar u_{K'}-\bar u_K$，$\bar g_\sigma=\frac12(g_K+g_{K'})$。辅助变量 = 恢复矩 $g_K\in\mathbb R^2$
（高阶推广 $m_K^{(\alpha)},|\alpha|\ge2$ 见 variables）。增广能量三项：

$$\boxed{\ \hat E(\bar u,z)=\underbrace{\sum_K\tfrac12|K|\,g_K^{\mathsf T}\Lambda_K g_K}_{\text{物理梯度能}}
+\underbrace{\sum_\sigma\tfrac12 w_\sigma\Big(\delta_\sigma-\bar g_\sigma\cdot d_\sigma\Big)^2}_{\text{LS 恢复拟合缺陷（面支撑）}}
+\underbrace{\sum_K\tfrac12 z_K^{\mathsf T}H_K z_K}_{\text{凸稳定项}}\ }$$

- **LS 恢复缺陷** $D_\sigma:=\delta_\sigma-\bar g_\sigma\cdot d_\sigma$：面支撑（每面一个标量），对仿射场恒等式
  $\delta_\sigma=\nabla u\cdot d_\sigma$ ⇒ 精确梯度时 $D_\sigma=0$（任意多边形成立，不需要正交性）。
- **凸稳定项** $H_K\succ0$：$k=1$ 时取微量 Tikhonov（$\gamma_0\to0^+$ 亦可，因梯度能已控 $g$ 核）；
  $k\ge2$ 时放在高阶模态 $m^{(\alpha\ge2)}$ 上——它们不被面缺陷控制，无 $H$ 则 $A_{zz}$ 半正定、凝聚非法。
- 三项皆凸平方和 + $\Lambda\succ0$ ⇒ $\hat E$ 联合凸；$\hat E=0\Rightarrow g=0,\ D_\sigma=0\ \forall\sigma$。

## variables

| 变量 | 角色 | 个数 |
|---|---|---|
| $\bar u_K$ | 单元平均，**守恒量**，全局 DOF（凝聚后仅存未知量） | 1/胞 |
| $g_K\in\mathbb R^2$ | **辅助变量**：LS 恢复梯度（一阶矩） | 2/胞 |
| $m_K^{(\alpha)},2\le|\alpha|\le k$ | **辅助变量**：高阶恢复矩（受凸稳定项约束） | $\dim P_k-1$/胞 |

矩方程 = 驻点条件：$\partial\hat E/\partial g_K=0$：
$$|K|\Lambda_K g_K-\sum_{\sigma\in\partial K}w_\sigma D_\sigma\cdot\tfrac12 d_\sigma+(H_K z)_K=0,$$
即"恢复矩使拟合残差在最小二乘意义下与物理梯度能平衡"；$\partial\hat E/\partial m^{(\alpha)}=0$ 同理。

## fluxRule（凝聚后 $F=\partial E/\partial u$ 显式形态）

$E(\bar u)=\min_z\hat E$；包络定理 + $\partial\delta_\sigma/\partial\bar u_K=-1$：

$$\frac{\partial E}{\partial\bar u_K}=\sum_{\sigma\in\partial K}\epsilon_{K,\sigma}F_\sigma,\qquad
\boxed{\ F_\sigma=w_\sigma\Big(\delta_\sigma-\tfrac12\big(g_K^*+g_{K'}^*\big)\cdot d_\sigma\Big)=w_\sigma D_\sigma(z^*)\ }$$

**单值面通量**：$F_\sigma$ 每面一个数，进 $K$ 与 $K'$ 方程反号（$\delta_\sigma$ 是唯一 $\bar u$-通道，见 mathSketch §4）。
$z^*=A_{zz}^{-1}B\bar u$ 显式线性映射 ⇒ $F_\sigma$ 是 $\bar u$ 的显式线性泛函；$w\to\infty$ 极限下
$F_\sigma\to$ 拟合约束的 Lagrange 乘子 = 物理通量 $|\sigma|\hat n\cdot\Lambda\nabla u$（mathSketch §5）。

## conservation (P1)

- 每个缺陷 $D_\sigma$ 恰支撑在一面、且只经 $\delta_\sigma$ 依赖两侧均值 ⇒ $F_\sigma$ 单值反号 ⇒ 逐面望远镜守恒
  $\sum_K\sum_{\sigma\in\partial K}\epsilon F_\sigma=F_{\partial\Omega}$。
- **这一步是推导出来的，不是 Schur 对称送的**（mathSketch §4 与 §6 对照）。

## kernel (P2)

- **辅助核**：$A_{zz}=|K|\Lambda\ (\text{逐胞 PD})+\sum_\sigma w_\sigma\frac14 d_\sigma d_\sigma^{\mathsf T}(\text{PSD 面耦合})+H\succ0$ ⇒ $A_{zz}\succ0$ 无条件。凝聚合法。
- **Schur 后核**：$E(\bar u)=0\Rightarrow \hat E=0\Rightarrow g=0$（梯度能）$\Rightarrow D_\sigma=\delta_\sigma=0\ \forall\sigma$
  $\Rightarrow \bar u=$ 全局常数（连通网格）。$\ker S=\mathrm{span}\{\mathbf 1\}$，维数恰 1；Dirichlet 后 $S\succ0$。
  （平方和结构使核论证比 aug-1 更短：不需要 coercivity 配方。）

## consistency (P3)

- **有效物性分析（连续极限，mathSketch §5）**：能量密度 $\frac12 g\Lambda g+\bar w|\nabla u-g|^2$
  ⇒ $g^*=\frac{2\bar w}{\Lambda+2\bar w}\nabla u$，$\Lambda_{\rm eff}=\Lambda\big(1-\frac{\Lambda}{2\bar w}+O(\bar w^{-2})\big)$，
  截断 $O(\Lambda^2 D^3u/\bar w)$；取 $w_\sigma=\hat\omega\Lambda_\sigma h_\sigma^{-2}$（2D 归一，见 P4/雾区 F-1）
  ⇒ 截断 $O(h^2)$ ⇒ 二阶。
- **正交网格 patch test（受约束极限）**：$w\to\infty$ 时 $D_\sigma=0$，$g^*=\nabla u$ 精确；乘子平衡需要几何恒等式
  $\sum_\sigma|\sigma|\,d_\sigma\otimes\hat n_\sigma=2|K|I$（矩形、正 $n$ 边形逐字验证成立）⇒
  $\Lambda|K|\nabla u=\frac12\sum_\sigma d_\sigma\lambda_\sigma$、$\lambda_\sigma=|\sigma|\hat n\Lambda\nabla u$ 同时满足，仿射精确。
- **一般网格**：上述恒等式不逐字成立 ⇒ 一致性存疑（雾区 F-2，头号死因候选）。

## parameters (P4)

- $w_\sigma=\hat\omega\,\Lambda_\sigma h_\sigma^{-2}$：$\hat\omega=\Theta(1)$，$h$-幂次由一致性定标（mathSketch §5）；
  **诚实标注：P4 非空且含 $h$-定标律**（对照 SM-VFVM 零参数；$\hat\omega$ 与 $h_\sigma^{-2}$ 的精确归一未证，见 F-1）。
- $H_K$（$\gamma$）：须 $\gamma=o(\bar w)$，否则污染通量极限；$k=1$ 可取 0。
- 条件数 $\kappa(S)=O(\bar w)$ 随 $h\to0$ 涨（罚极限的代价）。

## mathSketch（脱离 Lean 的数学论证）

**§1 为什么旧格式的 LS 恢复破坏对称（必写清楚）。** 旧路线：面通量直接取 $F_\sigma=-|\sigma|\hat n_\sigma\cdot\Lambda\,R(\bar u)_\sigma$，
$R$=patch 最小二乘恢复算子（$\bar u$ 云上拟 $P_1$）。装配矩阵 $K=B\Lambda R$（$B$=关联/散度阵）：
$K^{\mathsf T}=R^{\mathsf T}\Lambda B^{\mathsf T}\ne K$ 除非 $(B,R)$ 满足伴随恒等式
$B=-M_c^{-1}R^{\mathsf T}M_f$（MFD 的 compatible pair）——**裸 LS 恢复没有任何理由满足它**，
$R$ 的行 stencil 与 $B$ 的列结构互不相干 ⇒ 格式不对称、更不是任何能量的 Hessian。
另一条死路：把 LS 恢复写成能量 $\frac12\sum_K(R\bar u)^{\mathsf T}\Lambda(R\bar u)$ ⇒ Hessian $R^{\mathsf T}\Lambda R$ 对称，
**但通量失去面局部性**（$R$ 是 patch 算子，$\partial E/\partial\bar u_K$ 落不到"每面一个数"）——
对称与面局部两样只拿到一样。这就是"Schur 对称 ≠ 面局部"的具体形态。

**§2 增广能量怎么救回来。** 把 $g$ 从"代入物"升为**独立辅助变量**放进一个标量凸能量：
- 对称性：$\hat E$ 是标量二次型 ⇒ Hessian 混合偏导可交换；静态凝聚
  $S=A_{\bar u\bar u}-A_{\bar u z}A_{zz}^{-1}A_{z\bar u}$ 中 $A_{zz}^{-1}$ 对称 ⇒ $S=S^{\mathsf T}$ **自动**。
  旧格式的 $B\Lambda R$ 在此视角下等于"只取了一个方向的耦合、丢了回耦 $A_{z\bar u}$"——
  不是任何 Hessian，故不可能对称。凝聚把乘积重组为 $A_{\bar u z}A_{zz}^{-1}A_{z\bar u}$（对称化乘积），
  伴随恒等式从公设降级为**能量的输出**（包络定理）。
- 面局部性：**不由对称性保证，由能量的求和结构保证**（§4 逐步推）。

**§3 Schur 对称论证。** $\hat E$ 联合凸（平方和 + $\Lambda\succ0$ + $H\succ0$）⇒ Hessian 块对称；
$A_{zz}\succ0$（P2）⇒ $S$ 对称且模常数正定（联合凸 + $\ker$ 恰常数）。

**§4 面局部性推导（显式，不跳）。**
(i) $\hat E=\sum_K(\text{梯度能}+\text{稳定项})+\sum_\sigma \frac12 w_\sigma D_\sigma^2$：胞项只依赖 $(\bar u_K,z_K)$，面项只依赖 $(\bar u_K,z_K,\bar u_{K'},z_{K'})$；
(ii) 面项对均值的依赖**只经** $\delta_\sigma=\bar u_{K'}-\bar u_K$（反对称通道）；
(iii) 包络定理：$\partial E/\partial\bar u_K=\partial\hat E/\partial\bar u_K|_{z^*}=-\sum_{\sigma\in\partial K}w_\sigma D_\sigma\frac{\partial\delta_\sigma}{\partial\bar u_{K}}$ 的面分解；
(iv) 逐面导数 $\partial D_\sigma/\partial\bar u_K=-1$、$\partial D_\sigma/\partial\bar u_{K'}=+1$
⇒ $F_\sigma=w_\sigma D_\sigma$ 单值、两端反号 ⇒ 望远镜守恒。
**反事实**：若缺陷改写成胞支撑（如 $|g_K-G_K(\bar u)|^2$，$G_K$ 用全环面差），(i)(ii) 破 ⇒
$\partial E/\partial\bar u_K$ 是 patch 宽的、无逐面分解 ⇒ P1 死、只剩全局守恒——这正是旧 LS 路线的局部性死法（§1）。

**§5 一致性（有效物性 + 受约束极限）。**
连续极限：面缺陷能量密度 $\sim\bar w|\nabla u-g|^2$（每胞 $O(1)$ 面 × $w h^2/|K|$），总密度
$\frac12 g\Lambda g+\bar w|\nabla u-g|^2$；对 $g$ 极小 ⇒ $g^*=\frac{2\bar w}{\Lambda+2\bar w}\nabla u$，
$E$ 化为 $\frac12\nabla u\,\Lambda_{\rm eff}\nabla u$，$\Lambda_{\rm eff}=\Lambda(1-\frac{\Lambda}{2\bar w}+\cdots)$
⇒ 截断 $O(\Lambda^2 D^3u/\bar w)$；要求 $\bar w=\Omega(h^{-2})$，取 $w_\sigma=\hat\omega\Lambda h^{-2}$ ⇒ 二阶。
$w\to\infty$（受约束）极限：$D_\sigma\equiv0$，问题 = "极小化 $\sum\frac12|K|g\Lambda g$ s.t. $\delta_\sigma=\bar g_\sigma\cdot d_\sigma$"，
$F_\sigma=$ 乘子 $\lambda_\sigma$；代入精确解 $g=\nabla u,\lambda_\sigma=|\sigma|\hat n\Lambda\nabla u$，
两个 E–L 方程同时满足 $\iff \sum_\sigma|\sigma|\,d_\sigma\otimes\hat n_\sigma=2|K|I$（矩形/正 $n$ 边形 ✓）。

**§6 与 MFD 的边界。** 受约束极限 ≈ 混合/RT 型格式的罚化；区分点：伴随恒等式由能量**导出**、
通量望远镜由面支撑缺陷**结构性**给出、恢复矩是显式辅助变量而非隐藏模板。审稿人可能叫它
"penalty-mixed rebranding"——新颖性主张只能放在构造唯一性与机器认证（mfd-survey §3.2）。

**雾区（如实）**
- **F-1**：$w_\sigma$ 的 2D 精确归一（$h^{-2}$ 幂次由密度计数得出，系数 $\hat\omega$ 与 $|σ|$-归一未证）——probe 波先钉这个。
- **F-2**：**一般（非正交）网格一致性**：恒等式 $\sum|\sigma|d\otimes\hat n=2|K|I$ 只在特殊网格验证；
  失配时 $g$-方程残差 $O(1)$ 相对 ⇒ 可能整体不相容。头号死因。
- **F-3**：$z^*$ 的 stencil 严格全局（$A_{zz}$ 块三对角的逆），实用一环局部性未证（同 aug-1 F-A）。
- **F-4**：$\kappa(S)=O(\bar w)=O(h^{-2})$：罚极限与良条件互斥；$\gamma$ 稳定项须 $o(\bar w)$，窗口窄。
- **F-5**：凸稳定项对高阶矩（$k\ge2$）的选取没有规范唯一性（MFD 核补稳定化同款弱点）。

## falsifiable（可证伪陈述）

1. 随机多边形族上 $\|S-S^{\mathsf T}\|/\|S\|>10^{-12}$ ⇒ 死。
2. 同面两侧通量不反号 ⇒ 死；面支撑变异（胞支撑缺陷）下断言 1 与本条必须能红（mutation M1）。
3. Dirichlet 后 $\lambda_{\min}(S)\le0$ 或核维数 $\ne1$ ⇒ 死。
4. **正交网格族**（矩形/Voronoi）光滑解收敛阶 $<2-\varepsilon$（$w=\hat\omega\Lambda h^{-2}$）⇒ 死。
5. 测得有效物性 $\Lambda_{\rm eff}/\Lambda=1+c\,h^{p}$，$p<2-\varepsilon$ ⇒ 定标律 F-1 错，死。
6. **斜网格 patch test**（仿射解）残差 $>10^{-12}$ ⇒ F-2 坐实：一般网格一致性死，候选降级为"正交网格专用"。
7. $\kappa(S)$ 随 $h$ 发散速度 $>O(h^{-2})$（超出罚极限预期）⇒ 条件数死因提前。

## mutation（变异点）

- **M1**：面支撑缺陷 → 胞支撑 LS 缺陷（$\sum_K\frac12 w|g_K-G_K(\bar u)|^2$）⇒ 断言 2 必红（P1 破），
  但断言 1（对称）**应保持绿**——此对照正是"Schur 对称 ≠ 面局部"的变异证明。
- **M2**：$w_\sigma$ 去掉 $h^{-2}$ 定标（$w=O(1)$）⇒ 断言 5 必红（有效物性漂移 $O(1)$，掉到一阶/不相容）。
- **M3**：删凸稳定项（$k\ge2$ 时）⇒ 辅助核变大、$A_{zz}$ 奇异 ⇒ 凝聚失败，断言 3 必红。
- **M4**：老式代入 $g=R(\bar u)$ 进通量（不做凝聚）⇒ 断言 1 必红（§1 的实证版）。
