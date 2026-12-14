# mix-1：混合未知量族 · 3 DOF 破碎能量（均值 + 一阶梯度矩直接进全局）

> 角度：**混合未知量族（平均 + 少量矩直接进全局）**。核心动机 = 绕过 ring-hi1 的断桥：
> `∫_T N_corner ≡ 0`（FAILURES 2026-12-14），均值数据反解看不见角自由度 ⇒ 本族**不做均值反解**，
> 矩本身就是全局未知量，DOF→场的映射按构造双射。证据基线：`../../smvfvm-recipe/recipe.md`
> （能量→通量→Hessian 链、面局部性判据 L5）、`../../op1-hunt/report.md`（纯两点能量缺口 ⇒ 面项必须
> 含交叉项/全跳罚，本候选面项取 SIPG 型规避 OP-1 §5 死类）、`../../mfd-survey/report.md`。
> 纪律：复现阶数逐字推导（P3 不跳步）；与 DG/HHO 的区分点 = 生死线，如实标注。

## id

`mix-1`

## name

每胞 3 DOF（均值 + 一阶梯度矩）的破碎能量格式；Rannacher–Turek 型矩 DOF 作对照

## energy（破碎 H¹ 半范 + 面项，显式式）

网格：多边形胞 $K$（重心 $x_K$，$|K|$），直边面 $\sigma=K|K'$，单位法向 $\hat n_\sigma$（$K\to K'$），
$h_\sigma=|d_\sigma|$，$d_\sigma=x_{K'}-x_K$。破碎试探函数（**P1 重构，由 3 个全局 DOF 唯一决定**）：

$$v|_K(x)=\bar u_K+g_K\cdot(x-x_K),\qquad [v]_\sigma=v|_K-v|_{K'},\quad
\{\Lambda\nabla v\cdot n\}_\sigma=\hat n_\sigma\cdot\tfrac12(\Lambda_K g_K+\Lambda_{K'} g_{K'}).$$

$$\boxed{\ E(\bar u,g)=\sum_K\underbrace{\tfrac12|K|\,g_K^{\mathsf T}\Lambda_K g_K}_{\text{破碎 }H^1\text{ 半范（胞项）}}
+\sum_\sigma\underbrace{\frac{\eta_\sigma}{2h_\sigma}\int_\sigma[v]_\sigma^2\,ds}_{\text{面跳罚}}
-\sum_\sigma\underbrace{\int_\sigma\{\Lambda\nabla v\cdot n\}_\sigma[v]_\sigma\,ds}_{\text{一致性交叉项}}\ }$$

全式是 $(\bar u,g)$ 的显式二次型（直边面上 $\int_\sigma[v]ds=|\sigma|\,[\bar u+\bar g\cdot(\cdot)]_\sigma$ 闭式可算）。
协 coercivity：$\eta_\sigma\ge C_{\rm inv}\sigma_{\max}(\Lambda)$ 时平方配方 ⇒ $E=\tfrac12 a_{\rm SIPG}(v,v)$ 在破碎 P1 上强制（mathSketch §3）。

## variables（面基变量定义 + DOF 成本）

| 变量 | 角色 | 个数 |
|---|---|---|
| $\bar u_K=\frac1{\|K\|}\int_K u$ | **守恒量**（单元平均），全局未知 | 1/胞 |
| $g_K\in\mathbb R^2$ | 一阶梯度矩：$g_K=M_K^{-1}\frac1{\|K\|}\int_K(x-x_K)u\,dx$，$M_K=\frac1{\|K\|}\int_K(x-x_K)\otimes(x-x_K)dx$（惯性张量） | 2/胞 |

- **DOF 成本：3/胞**。对照：dG-P1 = 3/胞（同数）、CR/NC-P1 = 3/胞、RT 旋转 Q1 = 3/胞、
  HHO k=1 ≈ 3+2×#棱（quad≈11）、HDG 同量级 + 面未知 ⇒ **与 DG 同价、对 HHO/HDG 省**。
- **双射性（本族的承重墙，顶替 ring-hi1 的均值反解）**：$P_1\ni p\mapsto(\bar p,\nabla p)$ 是
  $\mathbb R^3$ 上的线性同构（Gram 矩阵 $\mathrm{diag}(|K|,|K|M_K)$ 正定，$M_K\succ0$ 对非退化胞）
  ⇒ 「3 DOF → 场」单值、良置；均值反解那种 $\int N_{\rm corner}=0$ 的湮灭在矩坐标里不存在。
- **RT 对照**：Rannacher–Turek（1992）用同一套 3 矩（均值 + 两一阶矩）钉 4 维旋转 Q1'（欠定，须特殊
  DOF 约定）；mix-1 钉 3 维 P1（**恰定**）。选恰定侧是为 Lean 认证前置（DOF→场单值）；
  RT 的 P1 精确性预期一致，**不继承**其 Stokes 稳定/超收敛宣称。

## fluxRule（F=∂E/∂u，面局部性显式推导）

**均值方程 = 守恒方程（P1 基里 $\varphi_{\bar u}\equiv1$，逐字）**：$\partial v/\partial\bar u_K=1$（常函数）⇒
变分 $\delta[v]_\sigma=+1$、$\delta\{\Lambda\nabla v\cdot n\}=0$（常数梯度为零）：

$$\boxed{\ F_\sigma:=\frac{\partial e_\sigma}{\partial\bar u_K}=\frac{\eta_\sigma}{h_\sigma}\int_\sigma[v]_\sigma\,ds-\int_\sigma\{\Lambda\nabla v\cdot n\}_\sigma\,ds
=-\frac{\partial e_\sigma}{\partial\bar u_{K'}}\ }$$

直边面显式：$F_\sigma=\frac{\eta_\sigma|\sigma|}{h_\sigma}\Big([\bar u]_\sigma+\overline{g_K\cdot(x-x_K)-g_{K'}\cdot(x-x_{K'})}^{\,\sigma}\Big)-\frac{|\sigma|}{2}\hat n_\sigma\cdot\Lambda(g_K+g_{K'})$。
**每面一个数、两端严格反号**；$\partial E/\partial\bar u_K=\sum_{\sigma\in\partial K}\epsilon_{K,\sigma}F_\sigma$。

**矩方程（$g$，每胞 2 个）**：$\delta v=\delta g\cdot(x-x_K)$ ⇒ 逐面显式

$$\frac{\partial e_\sigma}{\partial g_K}=\frac{\eta_\sigma}{h_\sigma}\int_\sigma[v](x-x_K)ds-\tfrac12(\Lambda_K\hat n_\sigma)\int_\sigma[v]ds-\int_\sigma\{\Lambda\nabla v\cdot n\}(x-x_K)ds,$$

胞项导数 $|K|\Lambda_Kg_K$；$\partial E/\partial g_K=0$ 即「PDE 在 $(x-x_K)$ 上的检验」，是全局方程不是守恒律。

**面局部性推导（不跳步）**：(i) $E=\sum_K(\text{胞项})+\sum_\sigma e_\sigma(\text{两侧 DOF})$，$e_\sigma$ 只经
$[v]_\sigma$（反对称）与 $\{\Lambda\nabla v\cdot n\}_\sigma$（对称）依赖两侧；(ii) $\varphi_{\bar u}\equiv1$ ⇒
$\partial[v]/\partial\bar u_K=+1=-\partial[v]/\partial\bar u_{K'}$；(iii) 逐面算导 ⇒ 上框。若面项改依赖
$\{v\}$ 或跨面平均，(i)-(ii) 失效 ⇒ 单值性破（判死路径）。

## conservation (P1)

- 单值性即上框 $F_\sigma=-F_\sigma^{K'}$，望远镜：$\sum_K\sum_{\sigma\in\partial K}\epsilon_{K,\sigma}F_\sigma=F_{\partial\Omega}$，
  内面精确抵消；**变异可红**（M1/M2）。
- 口径警告（aug-cond P1 字面教训 + 路线 A S2 教训）：$\bar u_K$ 是**平均**不是形心点值；
  「守恒方程 = $\partial E/\partial\bar u_K$」在本基里成立是因为 $\varphi_{\bar u}\equiv1$（P1 天然满足），
  换基（如 Taylor 点值系数）即失效——mix-2 的对应陷阱在那边显式处理。

## kernel (P2)

- $E(v)=0\Rightarrow$（平方配方）$\nabla v|_K=0\ \forall K$ 且 $[v]_\sigma=0\ \forall\sigma$
  $\Rightarrow v|_K$ 逐胞常数 + 跨面连续 $\Rightarrow$ **全局常数**。$\ker=\mathrm{span}\{\mathbf 1\}$，维数恰 1。
- **刚体模：无**。标量扩散下旋转场 $(\!-y,x)$ 的 $\nabla\neq0$ ⇒ 能量非零；常数模是唯一零模
  （若将来换弹性算子，核会含无穷小旋转模，需另补稳定项——本候选不含）。
- 验证断言必须是**核维数 = 1**，不是只查 $B\mathbf 1=0$（配方 §5.1 教训）；Dirichlet 后 $S\succ0$。

## consistency (P3)——「3 DOF 够不够 P2 复现？几阶？」逐字推导

**结论先行：3 DOF 不够 P2 复现。实际 = 一阶复现（P1 精确）；收敛阶 energy $O(h)$、$L^2$ $O(h^2)$。**

1. **P1 精确复现（patch test）**：$u\in P_1$ ⇒ 其 3 矩经双射映回 $u$ 自身 ⇒ $v=u$、$[v]=0$、
   $\nabla v=\nabla u$ ⇒ $F_\sigma=-|\sigma|\hat n\Lambda\nabla u$（逐面精确），残差 0（求积精确时）。
2. **P2 复现不可能（构造性反证）**：$\dim P_2=6>3$；$u=x^2$ 时 $(\bar u,\nabla\text{矩})$ 只见其 P1 部分，
   $v=\Pi_1u\neq u$，$\|u-v\|_\infty\sim h^2|u''|/8>0$ ⇒ **任何 3-DOF 格式对 $x^2$ 不可能机器精度复现**；
   若某网格族上报「3 DOF 复现 P2」，按 mimetic-flux 教训先查是否 quad 直角网格掩错（那边
   RT_0-P_0 也有过"网格受限副发现"）。
3. **收敛阶（Strang 链，逐字）**：Galerkin 正交 $a_h(u-v,w)=0$（SIPG 一致性，$[u]=0$）
   ⇒ $|u-v|_{1,h}\le C\inf_{w\in V_h}|u-w|_{1,h}\le Ch|u|_{H^2}$（P1 逼近阶）⇒ energy $O(h)$；
   对偶（Nitsche）⇒ $\|u-v\|_{L^2}=O(h^2)$。与 dG-P1/CR 同阶——**本候选不宣称高于 P1 元的阶**。
4. **超收敛预期不继承**：矩量 $\bar u_K$ 可能有 $O(h^2)$ 超收敛（RT 类现象），但那是**网格级几何量**，
   只做交叉验证，不进复现宣称（判定三级纪律）。

## parameters (P4)

- $\eta_\sigma=\hat h\cdot C_{\rm inv}(K,\sigma)\,\sigma_{\max}(\Lambda)$：几何+材料定标（A5' 教训：罚随 $\sigma_{\max}(\Lambda)$ 缩放），
  $\hat h\ge \hat h_0$ 通用常数。**诚实标注：P4 非空**——$\hat h$ 1 个自由参数（与 aug-1 同款弱点）。
- 求积：胞项 deg≥2、面项 deg≥2（$[v]$ 线性）；不足则静默掉阶（配方 L3），埋变异灯。

## DOF 成本与区分点（生死线，如实）

- **与 SIPG-DG(1)：代数上完全重合。** 矩基 $\{1,x-x_K,y-x_K\}$ 与任何 P1 模态基之间是可逆基变换 $T_K$，
  $A_{\rm mix}=T^{\mathsf T}A_{\rm SIPG\text{-}P1}T$（合同）⇒ 同一离散解。**不装新方法**。
- **与 CR/NC-P1**：若面罚退化为只罚面平均跳（$(\int_\sigma[v])^2$），格式变 CR 型 ⇒ 与 DG 真正分家；
  本 spec 取 SIPG 面项，CR 版留作变异 M2 的判别对照。
- **与 HHO/HDG**：无面未知量 ⇒ 无 Schur/静态凝聚、无面核问题；DOF 3/胞 ≪ HHO k=1（3+2×#棱）。
- **卖点（若方法新颖性判死则本候选死，如是）**：① 断桥修复的**最小可验证增量**（矩进全局 ⇒ 双射，
  ring-hi1 死因结构性消失，M1 变异可证）；② 守恒均值语义（$\bar u$ 即守恒 DOF，$F=\partial E/\partial\bar u$
  定义级守恒，零后处理）；③ 通向 mix-2 的同骨架升级路径（加二阶矩不改格式形状）。

## mathSketch（脱离 Lean 的数学论证）

**§1 断桥修复（本族存在性论证）。** ring-hi1 死于均值反解：均值泛函 $u\mapsto\frac1{|T|}\int_Tu$ 的核含
$N_{\rm corner}$ 型模态（$\int_TN_{\rm corner}=0$ 仿射不变）⇒ 反解映射退化。mix 族把 $(\bar u,g)$ **直接当未知**，
「DOF→场」= Gram 同构（variables 节），病态求逆环节整体删除；M1 变异（把 $g$ 换回反解）应立刻复现 ring-hi1 红。

**§2 双射与投影。** $v|_K=\Pi_1u$（L² 投影）当且仅当 3 矩取自 $u$；对 $P_1$ 精确，对一般 $u$ 误差 $O(h^2)$。

**§3 协 coercivity（平方配方）。** $a(v,v)=\sum\|\Lambda^{1/2}\nabla v\|^2+\sum\frac{\eta}{h}\|[v]\|^2-2\sum\int\{\Lambda\nabla v\cdot n\}[v]$；
交叉项 $|\cdot|\le C(\sum\|\nabla v\|^2)^{1/2}(\sum h^{-1}\|[v]\|^2)^{1/2}$ ⇒ $\eta>C^2\sigma_{\max}(\Lambda)$ 时强制，
等号 ⇒ 每胞 $\nabla v=0$、每面 $[v]=0$。

**§4 面局部性与单值通量。** 见 fluxRule 节 (i)–(iii)，不重复。

**§5 与 SIPG-DG(1) 的合同关系。** $T=\mathrm{blockdiag}(T_K)$ 可逆 ⇒ 对称性/惯性/核维数在合同下不变；
数值验证断言：$\|A_{\rm mix}-T^{\mathsf T}A_{\rm SIPG}T\|/\|A\|<10^{-12}$（这是**应该成立**的断言；破了 = 本 spec 错）。

**雾区（如实）**
- **F-A**：$\hat h_0$ 依赖逆迹常数，畸变/非凸网格阈值漂移；条件数随 $\hat h$ 涨。
- **F-B**：超收敛（矩量 $O(h^2)$）未证，只当交叉验证信号。
- **F-C**：$L^2$ 对偶估计需 $H^2$ 正则；非凸域下降阶风险照抄 SIPG 理论已知边界。

## falsifiable（可证伪陈述）

1. 仿射/一次 patch test（quad/tri/kerhaw，非调和源项）：$F_\sigma$ 对 $-|\sigma|\hat n\Lambda\nabla u$ 相对误差 $>10^{-12}$ ⇒ 死。
2. **「P2 复现」类主张**：$u=x^2$ 残差/误差若被报为机器精度 ⇒ 红（掩错或 spec 错）；
   正确预期 = $L^2$ 误差 $\sim Ch^2$ 单调降。
3. 合同恒等式 $\|A_{\rm mix}-T^{\mathsf T}A_{\rm SIPG\text{-}P1}T\|/\|A\|>10^{-12}$ ⇒ 本 spec 的等价性陈述错。
4. 同面两侧通量不严格反号（$|F^{K}_\sigma+F^{K'}_\sigma|>10^{-12}\|F\|$）⇒ 死。
5. 全局核维数 $\neq1$，或 Dirichlet 后 $\lambda_{\min}(S)\le0$ ⇒ 死。
6. 光滑解 $L^2$ 阶 $<2-\varepsilon$ 或 energy 阶 $<1-\varepsilon$ ⇒ 死；阶对 $\hat h\in[1,10]$ 大幅漂移 ⇒ P4 弱点坐实。

## mutation（变异点）

- **M1（本族存在性灯）**：$g_K$ 改回「从均值反解」（ring-hi1 式）⇒ 断言 1/2 必红（均值看不见一阶矩）。
- **M2（区分度灯）**：面罚 $\int_\sigma[v]^2\to(\int_\sigma[v]ds)^2$（只罚面平均跳）⇒ 格式变 CR 型，
  断言 3（与 SIPG 合同）必红——用来证明等价性断言有判别力。
- **M3**：删一致性交叉项 $-\int\{\Lambda\nabla v\cdot n\}[v]$ ⇒ patch test（断言 1）必红。
- **M4（S2 教训灯）**：$\bar u_K$ 按形心点值用（丢平均保持修正）⇒ 非平行四边形胞上断言 1 必红；
  测试场用非调和场（$\Delta u\neq0$），调和场会掩错（路线 A 沉淀）。
- 每条变异须在旧状态上跑红一次才算断言成立（模板纪律）。
