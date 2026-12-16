# 04 — 一致性、稳定性与收敛证明路线（P1–P4）

> 目录：`research/energy/compatible-flux-spaces/`；日期：2026-12-16。
> 本文是**证明路线与义务分解**，不是新定理清单，也不声称任何候选已经满足
> 收敛定理。文中所有未在仓库中实际形式化/证明的结论都显式标为
> “目标”“条件定理”“文献陈述”“E0/E1 证据”或“设计提议”。
> 证据分级沿用 README：**E0** 精确代数/最小反例；**E1** 网格数值族；
> **E2** 离散定理；**E3** 收敛定理。

**阅读约定（P1–P4 口径）。** 按本任务的展开方式：

- **P1**：局部守恒机制（cell-centered / dual-cell / hybrid 三种口径）与边界项；
- **P2**：稳定性——inf–sup/Brezzi、coercivity、Schur 补、核与可解性；
- **P3**：逼近/一致性——多项式复现、commuting div、flux/压力逼近、误差方程；
- **P4**：**目标阶与声明范数**（压力/通量 L2 或别的显式范数），以及所需的
  正则性、网格形状正则、系数正则、求积/积分条件；同时保留项目总则中的
  **P4 零调优红线**审计（无自由参数/稳定化幅度/权重/经验阈值）。

`P4` 不是“多项式次数”的同义词；高次多项式空间本身不自动产生高阶收敛。

---

## 0. 结论摘要

1. **目前没有任何候选具备方案级（scheme-level）的收敛定理（E3）或完整离散
   稳定性定理（E2）。** 仓库当前只有通用抽象模板（`HOFVM/EnergyInfSup.lean`、
   `CoerciveInfSup.lean`、`PFRTTri/KktAlgebra.lean` 等）和局部精确代数/数值
   证据。所有“阶”目前都是 E1 观测或预注册目标，不能写成已证定理。
2. **RT/FVE（三角形、四边形）** 的 P1 结构最干净：共享面法向矩 DOF 使单值面
   通量与反号胞平衡对**任意离散通量场**成立；P2 有局部 SPD Gram 和 Schur 补
   的代数骨架，但**网格无关谱界、全局 inf–sup、压力/通量的完整逼近和误差
   方程**都尚未证明。P4 在声明范围内为空参数，但四边形非仿射 Piola 的积分
   是 rational，固定 Gauss 阶数不是精确积分，需单独误差界。
3. **MFD-inspired** 在任意凸多边形上局部 DOF/散度/一致性代数闭合（E0，
   五/六边形 r=1），但局部度量含自由标量 `μ_E`；原文只给 “usually trace”
   和更广的 SPD 矩阵族。P4 与“无调优”直接冲突；必须锁定一个 canonical 规则
   并**另证**网格无关 `(S1)` 双侧界。没有该证明，只能得到**条件于 (S1)**
   的最弱定理，不能宣称 P2/P3 或收敛。
4. **标准 hybrid-HHO** 不满足严格 off-solution 单值通量 P1：E0 两胞 patch
   上 `e[0]` 给出两胞一侧迹 `(6,0)` vs `(0,0)`，不抵消；其守恒/通量连续性
   只在离散解上用面方程成立。若保留“单值同一边通量”的硬结构，必须修改
   通量/能量定义（例如 incidence-coupled face-difference 能量），并重证
   canonical 度量、荷载配对和边界。
5. **自定义 energy-compatible（incidence-coupled face-difference Gram）**
   在代数上可以把 `face_flux = ∂E/∂y` 与 cell residual 变成恒等式，但 E0
   精确可行性筛已给出 1D/2D 障碍（`W[m2,m2]=0`、2D `rank 39/40` 与 Farkas
   证书）；一个 HHO 两胞 patch 的 incidence 版本虽通过对称/SPD/核/活动性
   检查，但 canonical `W`、一致荷载配对、边界闭合、高阶一致性仍全开放。
   最弱可证内容只是条件代数定理（若 `W` 在约束商空间 SPD 且荷载相容，则
   唯一解与守恒恒等式成立），不是收敛。
6. **LP（linearity preservation）只作可选诊断/充分性工具。** 所有目标根定理
   都应从“稳定性 + 逼近性 + 对比范数一致性/误差方程”直接推出；不得把 LP
   写进根定理前提，也不得由“多项式复现测试通过”推出收敛阶。
7. **下一步最小证明门**（按可复用资产和风险排序）：
   - RT-tri：把参考元 `RT_1` 的 DOF/Piola/共享面矩接到实际装配，证明
     `W_K` SPD 的一致界、`B` 单射/核、以及 `div` 的 inf–sup；再证插值、
     commuting div 与误差方程。
   - RT-quad：同上，并增加非仿射 bilinear Piola、`Q_r` 散度空间和求积误差
     的证明义务；不要先跑求解器再补证明。
   - MFD：先锁定 `μ` 规则并证明 `(S1)`，否则其 P4/P2 不可关闭。
   - HHO/custom：先决定是否接受“修改通量/能量以满足严格 P1”；不修改就只能
     声明 solution-level 守恒与较弱定理。

---

## 1. 通用证明骨架：目标定理是什么

考虑模型问题（与 `research/energy/problem-contract.md` 一致）

\[
-\nabla\cdot(\Lambda(x)\nabla u)=f\ \text{in }\Omega,\qquad
q=-\Lambda\nabla u,\qquad
u=g_D\ \text{on }\Gamma_D,\ q\cdot n=g_N\ \text{on }\Gamma_N .
\]

离散后必须在**具体空间、具体范数、具体装配**上证明一个形如下列之一的
目标定理。下面两种路线都只是骨架；模板文件只负责最后一步代数，不提供任何
具体格式的事实。

### 1.1 原问题/强制路线（primal coercive）

设离散空间 \(V_h\)、双线性型 \(a_h:V_h\times V_h\to\mathbb R\)、荷载
\(l_h\)。离散问题：

\[
\text{find }u_h\in V_h:\quad a_h(u_h,v_h)=l_h(v_h)\quad\forall v_h\in V_h .
\]

要证：

1. **（P2-C）强制/椭圆性**：存在与 \(h\) 无关的 \(\alpha>0\)，使
   \(a_h(v,v)\ge \alpha\|v\|_{V_h}^2\)（可能还要对称/连续性上界）；
2. **（P3-A）逼近**：存在插值/重构 \(I_h\) 使
   \(\|u-I_hu\|_{V_h}\le C_{\rm app}h^k|u|\)；
3. **（P3-C）一致性/误差方程**：定义
   \(R_h(u;v_h)=a_h(I_hu,v_h)-l_h(v_h)\)，证明对比范数界
   \(|R_h(u;v_h)|\le C_{\rm cons}h^k|u|\|v_h\|_{V_h}\)，且离散解满足
   \(a_h(I_hu-u_h,v_h)=-R_h(u;v_h)\)；
4. 由三角不等式得到误差阶。

仓库对应模板：`HOFVM/CoerciveInfSup.lean` 的
`Coercive`、`infSup_of_coercive`、`energy_error_of_coercive`。注意模板里的
`V` 只有 `NormedAddCommGroup`，`\|·\|` 必须由具体格式指定为真正的范数，
`a_h` 的对称性/双线性并不自动由模板给出；强制性假设必须由几何与材料证明，
不能作为方案根定理的“已知事实”偷渡。

### 1.2 混合鞍点路线（mixed saddle point）

设离散通量空间 \(V_h\)、压力/乘子空间 \(Q_h\)，双线性型
\(a_h:V_h\times V_h\to\mathbb R\)、\(b_h:V_h\times Q_h\to\mathbb R\)。离散问题

\[
\begin{cases}
a_h(q_h,v_h)+b_h(v_h,u_h)=\langle l,v_h\rangle,&\forall v_h\in V_h,\\
b_h(q_h,w_h)=\langle f,w_h\rangle,&\forall w_h\in Q_h .
\end{cases}
\]

Brezzi 理论要求（在具体离散范数 \(\|\cdot\|_{V_h},\|\cdot\|_{Q_h}\) 下）：

- **（P2-M1）核上强制**：\(Z_h=\{v\in V_h:b_h(v,w)=0\ \forall w\in Q_h\}\)，
  \(a_h(v,v)\ge\alpha\|v\|_{V_h}^2\)（\(\alpha\) 与 \(h\) 无关）；
- **（P2-M2）离散 inf–sup**：存在 \(\beta>0\) 与 \(h\) 无关，使
  \(\sup_{v\in V_h,v\ne0} b_h(v,w)/\|v\|_{V_h}\ge \beta\|w\|_{Q_h}\)
  \(\forall w\in Q_h\)（纯 Neumann 要先商掉常数核）；
- **（P3-C）连续性/一致性**：\(a_h,b_h,l_h\) 的连续性以及数据逼近/求积
  误差界；误差方程与 Strang 引理；
- 再结合通量/压力逼近得到误差阶。

等价的代数形式是 Schur 补：自由通量消元后
\(A_h=B_f^TW_{ff}^{-1}B_f\)（假设 \(W_{ff}\) 在固定 Neumann 边界自由度后
SPD）。此时“核上强制 + inf–sup”可以分别翻成“\(W_{ff}\) SPD”与
“\(B_f\) 列满射/单射关系”以及“Schur 补在商空间 SPD”。仓库已有：

- `HOFVM/PFRTTri/KktAlgebra.lean`：`QuadPosDef`、`schur_symm`、
  `schur_quadPosDef`（假设 `QuadPosDef W` 与 `Function.Injective B.mulVec`）、
  `kktMap_eq_zero_iff`、`kktMap_injective`；
- `HOFVM/EnergyInfSup.lean`：`Approximates`、`InfSup`、`DualConsistent`、
  `ErrorEquation`、`energy_error_of_infsup`。

但这些都是**条件于显式 binder**的模板：Lean 中没有物理 RT 基、Piola、
多边形几何、装配矩阵、边界行，也没有任何具体格式的 `InfSup`/`Coercive`
实例。把模板应用到某候选时，必须逐条证明这些 binder 才是真正的方案定理。

### 1.3 守恒口径必须在证明前锁定

- **cell-centered**：每个胞 \(K\) 的未知/通量满足胞平衡
  \(\sum_{\sigma\in\partial K}s_{K\sigma}F_\sigma=\int_Kf\)（以及可选高阶矩）；
- **dual-cell / vertex-centered**：在顶点对偶控制体内求和，必须明确对偶控制体
  的几何、顶点通量的单值性以及边界贡献；
- **hybrid**：胞内未知与面迹/面通量混合；必须区分
  **对任意离散状态成立的代数恒等式**与**只在离散解上成立的面方程**。

后文的 P1 分解都按这三类口径分别写；不得用“全局守恒/望远镜求和”掩盖
“同一内部面两侧通量不单值”。

---

## 2. P1 — 局部守恒机制与边界项

### 2.1 通用判据

对每个候选先写清楚以下五个对象：

1. **通量未知/重建**：\(q_h\) 是独立未知、面矩、还是由原未知重建的函数；
2. **单值面量**：是否存在一个全局面对象 \(F_\sigma\)（或面矩向量），使每个
   内部面只定义一次，相邻胞取相反符号；
3. **离散散度/平衡**：\(\mathrm{DIV}\) 是由分部积分定义还是由求解方程定义；
4. **边界项**：\(\Gamma_D\) 的弱自然项、\(\Gamma_N\) 的本质约束、mixed 分
   区的符号，以及纯 Neumann 的相容性与 gauge；
5. **恒等式层级**：
   - **I 型（off-solution/结构）**：对任意合法离散 DOF 向量，
     \(\sum_{\sigma\ni K}\pm F_\sigma\) 定义明确且内部面反号相消；
   - **II 型（solution-level）**：只在离散方程（面方程/测试方程）成立时
     才有胞平衡；
   - **III 型（仅全局/零阶）**：只保证 \(\sum_K r_K=0\) 或只对 \(\chi=1\)
     成立，不对高阶矩成立。

P1 的目标是：**至少零阶（体积）平衡达到 I 型；若声称高阶局部守恒，则每个
被测试的 \(\chi\in Q_K\) 都要有明确的离散矩平衡方程与边界项。** “全局求和
为零”不等于“每个胞局部守恒”。

### 2.2 RT/FVE（三角形与四边形）

**机制（声明范围）。** 对每个胞 \(K\)，\(q_h|_K\in RT_r(K)\)（三角形仿射元
或四边形 tensor-product 元）。全局 DOF 为共享面法向矩
\(q_\sigma^i=\int_\sigma(q_h\cdot n_\sigma)L_i(2t-1)\,ds\)（\(i=0,\ldots,r\)），
内部矩为胞局部 DOF。同一内部面只保留一套全局编号，两胞用相反符号
\(s_{K\sigma}=\pm1\)。因此对任意离散通量状态，内部面上的贡献在相邻胞中
成对反号；单值总面通量 \(F_\sigma=q_\sigma^0\) 是结构对象。

- \(r=1\) 三角形：`RT_1=(P_1)^2+xH_1`，8 个 DOF（6 面矩 + 2 内部）；
  精确 `dim`/`div` 满射在 `HOFVM/PFRTTri/ReferenceRT1.lean` 中已有，
  8×8 参考 DOF 矩阵可逆在 `ReferenceRT1DOF.lean` 中已有。
- 四边形：`RT_r(Q)=Q_{r+1,r}\times Q_{r,r+1}`，压力
  `Q_K=Q_{r,r}=\operatorname{div}RT_r(Q)`；非仿射 Piola 使物理基为有理
  函数（在参考坐标下含 \(1/\det J(\xi)\)），但面法向迹在直边上仍是多项式。
- 边界：
  - **Dirichlet（弱）**：在 \(\Gamma_D\) 的检验通量上加入
    \(-\langle g_D,q\cdot n\rangle_{\Gamma_D}\)；边界面的面矩保持为未知；
  - **Neumann（本质）**：固定 \(\Gamma_N\) 上的面矩
    \(q_\sigma^i=\varepsilon\int_\sigma g_N L_i\,ds\)，检验空间取
    \(\Gamma_N\) 上零法向迹，已知量移到右端；
  - **mixed**：两侧同时按上面规则实施；边界数据只能进入一次；
  - **pure Neumann**：需要数据相容性
    \(\int_\Omega f-\int_{\Gamma_N}g_N=0\) 与 gauge
    \(\int_\Omega u_h=0\)（或等价单约束/Lagrange 乘子）。
- P1 证明要点：
  - 对测试 \(\chi=1\)，分部积分/Gauss 定理给出
    \(\int_K \mathrm{div}\,q_h=\sum_{\sigma\subset\partial K}
    s_{K\sigma}\int_\sigma q_h\cdot n_{K\sigma}\,ds\)，从而
    \(B^T\) 的常数行就是胞平衡；这是**任意通量状态的结构恒等式**；
  - 对所有 \(\chi\in Q_K\) 的矩平衡由离散约束方程
    \((\mathrm{div}\,q_h,\chi)_K=(f,\chi)_K\) 给出（**solution-level**）；
  - 边界通量矩的符号、朝向必须与 `FaceCanonical` 一致；局部矩平衡中的
    边界侧只出现一次。
- **证据现状。** `pf-rt-tri` 与 `pf-rt-quad` 的 E0/E1 已检查共享面反号、
  零阶守恒、任意 DOF 的 balance identity、四种边界分区和 pure-Neumann
  gauge；这些是**测试/数值证据**，不是 E2 定理。三角形全局装配仍需从参考
  元推到物理面矩与 `B`；四边形非仿射 Piola 的 “物理多项式场属于 Piola
  RT_r” 等设计陈述需逐条证明。
- **可复用资产**：`HOFVM/BoundaryFace.lean` 的 `InteriorAntisym`、
  `FaceSupport`、`cellBalance`、`boundaryFlux`、
  `sum_flux_eq_boundaryFlux`、`conservation_telescoping`；
  `HOFVM/GlobalConsistency.lean` 的 `faceDefectContrib_antisym`、
  `residual_eq_cellBalance`、`residual_pairing_identity`。它们把
  “内面反号 + 边界项”的代数恒等式抽象化，但**不包含** RT 基、Piola、
  边界数据装配或求积；需要实例化。

### 2.3 Enriched RT / 有限边数多边形 RT

**容量障碍（E0，不可绕过）。** 若多边形 \(K\) 有 \(n_e\) 条边，使用

\[
V_r(K)=(P_r(K))^2+xH_r(K),\qquad \dim V_r=(r+1)(r+3),
\]

并对每边取 \(r+1\) 个 \(\deg\le r\) 法向矩，则面矩映射满射的必要条件是

\[
\dim V_r\ge n_e(r+1)\quad\Longleftrightarrow\quad n_e\le r+3.
\]

精确有理秩实验（`probe/energy/pf-rt-polygon/`）给出：五边形 r=1 面矩
秩 8/需要 10；六边形 r=1 秩 8/需要 12，r=2 秩 15/需要 18。这是局部空间
维数障碍，不是实现 bug。

**enriched 路线。** 若希望保留“每面独立法向矩”的 P1 结构，必须扩大局部
空间/改变面矩阶数：例如 MFD 把面矩升到 \(\deg\le r+1\)（每边 \(r+2\) 个），
同时增加 \(n_r-1\) 个胞通量矩；或加入具有非零面法向迹的局部富集函数
（而不是零法向迹的纯 bubble——纯 bubble 不增加面矩映射的秩）。无论选哪种：

- P1 的零阶胞平衡仍是**结构性的**，只要全局面矩单值、朝向符号一致、离散
  散度由精确分部积分定义；
- 但“面矩映射满射到 \(n_e(r+1)\) 维面矩”必须逐个多边形证明（局部秩/
  surjectivity），不能用“dim ≥ 需求”代替；
- 边界分区（MFD 文献只有 Dirichlet）需要新定义和证明；
- 高阶平衡/高阶面矩的边界项与求积条件要单独写。

**最弱可证结论。** 对 \(n_e\le r+3\) 的有限边数族，如果局部面矩映射满秩且
局部度量 SPD，最多可得到局部代数条件定理；对 \(n_e>r+3\) 的 \(V_r\) 与
deg \(\le r\) 面矩，面矩容量障碍是一个**否证**：不存在满足“独立指定每边
r+1 个矩”的局部函数空间构造。把 n 边形三角化再套 RT 只得到三角网格式
的结果；多边形胞的 \(P_r\) 矩空间与界面面集已改变，只有子胞平衡相加后的
**多边形零阶总平衡**可结构得到，不能宣称多边形 \(P_r\) 高阶 div-match 或
P4 的剖分无关性（见 `research/lean/polygon-feasibility-audit-2026-12-16.md`
§4）。

### 2.4 MFD-inspired（任意凸多边形）

采用 Gyrya–Lipnikov–Manzini 的任意阶 MFD DOF 布局：

- 标量：每胞 \(Q_E=P_r(E)\) 的 \(n_r=(r+1)(r+2)/2\) 个矩（D0 意义下的真实
  解 DOF）；
- 通量：每边 \(\deg\le r+1\) 的 \(r+2\) 个法向矩 + 胞通量矩 \(n_r-1\)；
- 内面矩共享；离散散度由精确分部积分/交换性定义：

\[
(\mathrm{DIV}\,v)_{E,i}=\frac1{|E|}
\left(-\int_E v\cdot\nabla\phi_{E,i}+\sum_{e\subset\partial E}
\int_e n_{E,e}\cdot v\,\phi_{E,i}\right).
\]

- P1：\(\chi=1\) 行给出
  \(\sum_{e\subset\partial E}\int_e n_{E,e}\cdot v\,ds=|E|f_{E,0}\)；
  对任意离散通量场这是结构恒等式（因为 `DIV` 用 Gauss 定理定义），但
  对任意 \(v_h\) 并不自动有 `DIV v_h = f`——`DIV v_h=f` 是由全部
  \(\chi\in Q_E\) 的离散方程施加的**解条件**。这正是文献笔记区分
  “structural flux identity” 与 “PDE balance at solution” 的地方。
- 边界：MFD 原始论文只有非齐次 Dirichlet 弱泛函；Neumann/mixed/
  pure-Neumann 的离散定义、符号、gauge **新写**。在写清之前不能从论文
  继承 B 完备性。
- **P4 冲突**：局部度量
  \[
  M_E=R(N^TR)^{-1}R^T+\mu_E\left(I-N(N^TN)^{-1}N^T\right)
  \]
  中 `μ_E` 是自由标量（原文 “usually trace of M_0”，并明确存在更广的 SPD
  矩阵族）。E0 精确实验显示 \(\mu=\operatorname{tr}M_0\) 与 \(2\operatorname{tr}M_0\)
  都 SPD、都满足同一局部一致性 \(M N=R\)，但矩阵不同。若继续使用 MFD，
  必须在 spec 中锁定一个 canonical 规则（例如 `μ_E=tr(M_0)`），再**另证**
  网格无关的 `(S1)` 双侧谱界；否则相关稳定性/误差定理只能条件于 (S1)。
- 文献可复用的局部条件：`(S2)` 对 \(q\in P_{r+2}(E)\)、\(v\in S^F_E\)
  的一致性，以及 (S1)。文献的 `(S1)` 是**假设**，不是对固定 canonical
  μ 的定理。

### 2.5 Hybrid-HHO / HHO-FVE

- 标准 primal HHO：局部未知 \(P^k(T)\times\prod_F P^k(F)\)，面迹是
  **单值迹未知量**，不是通量矩。局部重构/能量
  \(a_T(u,v)=(\kappa\nabla p_Tu,\nabla p_Tv)_T+s_T(u,v)\)，稳定化
  \(s_T\) 含 \(\kappa_F/h_F\) 几何/材料尺度（固定形式下不是可调幅度，
  但文献有 (22)/(23) 等不同形式，必须锁定一个 spec）。
- **P1 关键事实（E0）**：`probe/energy/hybrid-p1/report.md` 的两胞精确
        patch 显示，一侧数值通量 \(S_{TF}(u_T)\) 在任意 DOF 上不满足
  \(S_{F,K_1}+S_{F,K_2}=0\)：`e[0]` 给出 \((6,0)\) 与 \((0,0)\)。
  面通量连续性只在离散面方程上成立；在精确离散解上面迹梯度为零而一侧
  通量非零。因此标准 HHO 不满足本项目严格 off-solution P1。
- 同时成立的是**解级局部平衡**：对离散解，局部方程
  \((\kappa\nabla p_Tu_h,\nabla v_T)_T+\sum_F(\hat q_T\cdot n,v_T)_F=(f,v_T)_T\)
  及 transmission condition \(\sum_T(\hat q_T\cdot n,v_{F_h})=0\) 给出
  单值数值迹；这属于 II 型，而不是任意状态的结构单值通量。
- 边界：文献给强齐次 Dirichlet（\(v_F=0\)）；非齐次 D、Neumann、mixed、
  pure-Neumann 需要边界 lifting、面迹边界行、相容性和 gauge 的新定义。
- P1 若要达到 I 型，两条路线：(a) 引入独立面通量/混合变量并用混合求解；
  (b) 采用 incidence-coupled face-difference 能量（见 §2.6），但后者已
  不再是标准 HHO primal 方案，必须作为新候选锁定和重新审计。

### 2.6 Custom energy-compatible（incidence-coupled face-difference Gram）

令变量为胞矩 \(m\)（或胞多项式系数）与有向面差
\(y_\sigma=[\!u\!]_\sigma\)（或等价的 incidence \(D\) 像），能量写成

\[
E(x,y)=\frac12\begin{bmatrix}D\bar u\\ m\end{bmatrix}^{T}
W\begin{bmatrix}D\bar u\\ m\end{bmatrix}-l^T\begin{bmatrix}\bar u\\ m\end{bmatrix},
\qquad x=(\bar u,m).
\]

若 \(D\) 是胞-面 incidence（每个内部面在相邻两胞中符号相反），则

\[
F_\sigma=\frac{\partial E}{\partial y_\sigma}
\]

是**单值面通量**；胞残差
\(r_K=(D^T F)_K-l_K=\frac{\partial E}{\partial\bar u_K}\)。
于是单值性与胞平衡成为任意 \(x\) 的代数恒等式（I 型）。边界项必须通过
边界面变量/边界行进入，才能给出 Dirichlet 弱项或 Neumann 本质约束；
pure-Neumann 还要显式加 gauge 和相容性。

但几何/代数可行性必须单独检查：

- `probe/energy/r3g-salvage/report.md`（E0）显示，在已锁定的原始定义下
  1D n=1 被迫 \(W[m_2,m_2]=0\)（永远不可能 PD），2D 单方胞
  `rank 39/40` 且存在 Farkas 证书 \(y^TA=0,\ y^Tb=1/6\)，即数据不相容；
- `probe/energy/hybrid-p1/report.md` 的 incidence-coupled 修改在单个两胞
  patch 上通过对称、SPD、核、moment-activity 检查，但 canonical `W`、
  一致荷载配对、边界闭合、高阶一致性仍是义务；
- 该结构仍需要证明：局部 \(W_K\) 的 SPD 与网格无关谱界、约束商空间上
  Schur 补的核、荷载配对的存在性/一致性、以及逼近/误差方程。没有这些，
  它只有条件代数定理（见 §7.6），不是收敛定理。

---

## 3. P2 — 稳定性证明路线

### 3.1 共同分解

对混合型候选，把稳定性拆成四个可独立审查的引理：

1. **局部 SPD/有界性**：\(W_K\) 对称正定，并且存在与 \(h\) 无关的
   \(c_1,c_2>0\) 使
   \(c_1\|q\|_{K}^2\le q^TW_Kq\le c_2\|q\|_K^2\)。这里 \(\|\cdot\|_K\)
   必须写成具体 DOF/物理范数；不能只写 “SPD”（有限维 SPD 不能给出与
   \(h\) 无关的常数）。
2. **散度/约束算子**：\(\mathrm{div}:V_h\to Q_h\) 的像与核；`B` 的列
   满射/单射、零空间是否为常数。
3. **全局 inf–sup**：在具体范数下证明
   \(\beta\|w_h\|_{Q_h}\le\sup_{v_h\in V_h}
   b_h(v_h,w_h)/\|v_h\|_{V_h}\)，\(\beta\) 与 \(h\) 无关。可用 Fortin
   算子、局部构造或离散 Poincaré/迹不等式；这些不等式依赖网格形状正则
   和系数一致椭圆性。
4. **Schur 补/核与解的唯一性**：\(A_h=B_f^TW_{ff}^{-1}B_f\) 在 Dirichlet/
   mixed 下 SPD；pure Neumann 下 \(\ker A_h=\{\text{常数}\}\)，加 gauge 后
   SPD。注意 \(h\) 相关的谱下界（例如 raw \(\lambda_{\min}^+\) 随网格
   变化）不能充当 mesh-uniform 定理。

### 3.2 RT/FVE（三角形、四边形）

- **局部 W**：对任意固定网格胞，基函数线性无关 + \(\Lambda\) 一致椭圆
  \(\Rightarrow W_K\) 对称正定（有限维二次型）。要得到**一致谱界**，必须
  证明基函数的 Piola 映射与参考 DOF 范数等价，并跟踪形状正则常数：
  - 三角形：仿射 Piola \(q=(1/\det J)J\hat q\)；可由参考 Gram 的精确
    特征值界 + \(\|J\|,\|J^{-1}\|\) 的形状界推出；
  - 四边形：bilinear Piola，\(\det J(\xi)\) 仿射非恒定，物理基是
    rational；需要先定义物理 \(L^2\) 范数与 DOF 范数，再证积分/变换的
    上下界；非仿射程度需受网格族几何参数控制。
- **B/Piola 核**：三角形上 \(\operatorname{div}RT_r=P_r\)（r=1 的参考
  满射已有 Lean 定理 `div_surjective_on_P1`）；上升 r 或四边形
  \(\operatorname{div}RT_r=Q_{r,r}\) 需要新的满射/DOF unisolvence 证明。
- **inf–sup**：可用标准混合 RT/FVE 的 Fortin 论证，但必须把
  “状态空间-压力空间”的范数、边界条件（零 Dirichlet 迹/固定 Neumann
  矩）、以及物理网格上的 trace inequality 全部写出。pure Neumann 常数核
  要商掉；gauge 行要证明不破坏 SPD。
- **已有证据**：`pf-rt-tri`/`pf-rt-quad` 的求解器在测试网格上观察到
  SPD/核/条件数行为；这些是 E1，不是 E1→E2 的替换品。`pf-rt-tri-v1`
  还明确声明 “Mesh-uniform condition-number bounds are not yet proved”。
- **最弱定理**：仅凭 `QuadPosDef W` + `B` 单射可得 `schur_quadPosDef`
  （`PFRTTri/KktAlgebra.lean`）；若把这两个 binder 当作未证假设，不能
  宣称实际 RT 方案稳定。

### 3.3 Enriched RT / MFD

- **Enriched RT**：局部稳定性首先取决于富集空间与面矩映射的
  unisolvence/满射性；容量条件 \(n_e\le r+3\) 只是必要维数条件，不是
  稳定性。随后仍需证明局部 Gram 的一致谱界、全局 inf–sup、kernel 与
  gauge。若富集引入额外局部函数，必须检查它们是否落入稳定化/度量的
  零空间或产生 spurious mode。
- **MFD**：标准 `(S1)` 是文献假设；固定 \(\mu_E\) 规则后需要另证
  \(\sigma_*,\sigma^*>0\) 与 \(h\) 无关。可走的路：
  - 路线 M1：把 \(M_0\) 与投影项分解，利用 \(N^TR\) 的 SPD 和几何界
    控制 \(\mu_E=\operatorname{tr}M_0\) 的谱（需要显式计算/界）；
  - 路线 M2：换用与物理多项式 Gram 等价且 canonical 的局部 metric
    （例如只在有限边数可用物理 Gram，见 polygon audit 选项 B）；
  - 路线 M3：使用更一般的 lifting/虚拟空间（VEM/HHO），但那已经是
    另一候选，不能称为 MFD 的定理。
  MFD 文献的 Dirichlet 误差定理依赖 `(S1)`、lifting `R_E` 与 inf–sup；
  在仓库里这些都未形式化。没有固定 μ 的 `(S1)` 证明，就没有 P2。
- **核/边界**：pure Neumann 的常数核与相容性必须新定义并证明；
  Dirichlet-only 的文献结论不能继承到 mixed。

### 3.4 Hybrid-HHO

- **局部 coercivity**：\(a_T(v,v)=\|\kappa^{1/2}\nabla p_Tv\|^2+
  s_T(v,v)\)，其中 \(s_T\) 控制面迹与胞重构的差；需要
  Poincaré/trace/局部 inf-sup 证明 \(a_T(v,v)\gtrsim\|v\|_{\rm HHO}^2\)
  且常数与 \(h\) 无关（依赖形状正则与 \(\kappa\) 上下界）。
- **全局 SPD**：强加零边界迹时，全局能量型 SPD；由离散 Poincaré
  （或边界项控制常数）得到。pure Neumann 有常数核，需要 gauge。
- **若改写成混合形式**（HHO/HDG bridge）：需要证明杂交变量与混合乘子
  的 inf–sup 和局部核；HHO 文献的 static condensation 不能替代证据。
- **边界**：非齐次 D/Neumann/mixed 需要边界迹 lifting、边界荷载行、
  边界稳定化/相容性；目前 E0/E1 只覆盖部分边界。
- **注意**：HHO 的稳定性本身不解决 P1 的严格单值通量问题；它是
  P2 的稳定能量基座，但 P1 必须单独处理。

### 3.5 Custom energy-compatible

- 若已锁定 \(E\) 与 \(W\)，P2 的核心是：
  1. \(W\) 在约束子空间（排除 gauge 后的合法 DOF 子空间）上 SPD；
  2. \(\partial E/\partial y\) 与 \(\partial E/\partial x\) 良好定义；
  3. 荷载 \(l\) 与约束相容（否则无解/不一致）；
  4. 离散核由 gauge 唯一移除。
- 仓库可复用 `EnergyGram.lean`（`gramMatrix_symm`、`energy_posDef`）与
  `PFRTTri/KktAlgebra.lean` 的代数模板；但 `r3g-salvage` 的 E0 反例说明
  原始锁定的增量定义不可行（W 不能 PD 或数据不相容）。在修复定义之前，
  P2 只能写成条件命题：
  “若 \(W\) 在允许子空间 SPD 且 \(l\) 在 \(D\) 的值域/相容子空间内，则
  唯一解存在且满足守恒恒等式”。
- 对 HHO incidence-coupled patch，虽然单 patch 检查通过，但还需要
  canonical 度量（不能靠手调权重）、一致谱界和全局装配证明。

---

## 4. P3 — 逼近、一致性、commuting div 与误差方程

### 4.1 需要分别证明的四类对象

对每个候选都要明确写出：

1. **插值/投影 \(I_h\)**：把精确解 \(u\)（以及 \(q=-\Lambda\nabla u\)）映到
   离散 DOF；必须写清投影类型（\(L^2\)、面矩、Raviart–Thomas 插值等）；
2. **多项式复现**：离散空间精确包含哪些多项式场（例如 FV/RT 的
   \(\deg\le r\) 或 \(\deg\le r+1\)），以及离散方程对它们的残差；
3. **commuting div**：\(\mathrm{DIV}\,I_h q=\Pi_h(\operatorname{div}q)\)
   （或其离散矩形式）是否精确成立；若只能近似，误差项必须显式进入
   误差方程；
4. **误差方程与对偶一致性**：离散解 \(u_h\)（及 \(q_h\)）满足
   \(a_h(I_hu-u_h,v_h)=-R_h(u;v_h)\)；证明
   \(|R_h(u;v_h)|\le C_{\mathit{cons}}h^k|u|\|v_h\|\)，其中常数与网格
   无关，并包含求积/边界/系数投影误差。

**LP 的位置**：上述路线不使用 LP。若额外证明了线性保持，只能作为
“该离散算子对多项式精确”的诊断或推论；不得把 LP 放进
`Approximates`/`InfSup`/`DualConsistent`/`ErrorEquation` 的前提里。高次
多项式空间不自动给出高阶误差；必须先有 \(I_h\) 的逼近阶和误差方程中的
一致性阶。

### 4.2 各候选的逼近/一致性内容

#### A. RT/FVE 三角形

- **复现**：对常系数 \(\Lambda\) 与 \(u\in P_{r+1}\)，
  \(q=-\Lambda\nabla u\in RT_r\)；\(\operatorname{div}RT_r=P_r\)。
  有限样本 E0/E1 显示 \(r=1\) 复现 P2 通量、\(r=2\) 复现 P3 通量，以及
  \(r=2\) 压力复现；这些是测试，不是通用定理。
- **commuting div**：定义离散散度通过分部积分；需证
  \(\mathrm{DIV}(I_hq)=\Pi_h(\operatorname{div}q)\)，其中 \(I_h\) 是
  RT 插值/\(L^2\) 投影。`ReferenceRT1` 已给参考三角形 r=1 的 div
  满射；全局/物理面矩 commuting 需新证。
- **压力/通量逼近**：需用 RT 插值误差 + 局部 inf–sup/对偶论证；变系数
  \(\Lambda\) 要分析
  \((\Lambda^{-1})\)-加权投影和 \(\Lambda\) 正则性（或投影误差项）。
- **误差方程**：把 \((q-q_h,u-u_h)\) 代入混合方程，残差来自
  \(q^I,u^I\) 的交换性、边界数据插值和求积；若用弱 Dirichlet，边界
  残差要单独估计。
- **现状**：`pf-rt-tri` 声称预期压力/通量 \(L^2\) 阶 \(r+1\)；E1
  r=1/2 观测约 2/3，但无 E2/E3。不能把 E1 写成定理。

#### B. RT/FVE 四边形（含非仿射）

- **复现**：spec 声称总次数 \(\le r\) 的物理多项式向量场包含于 Piola
  \(RT_r\)，物理标量多项式 \(\le r\) 包含于 \(Q_r\)；该陈述需要 proof
  （bilinear map 的复合/contravariant Piola 的迹保持）。\(u\in P_{r+1}\)
  时通量复现，压力对 \(u\in P_r\) 复现；这是设计陈述 + 数值检查。
- **commuting div**：tensor RT 的 `div=Q_{r,r}`；需证 bilinear Piola
  下离散散度与物理散度/投影交换，或显式控制交换缺陷。
- **求积**：非仿射 \(\det J\) 仿射，被积函数含 \(1/\det J\) 为有理；
  固定 Gauss 规则（spec 的 `n=2r+8`）不是精确积分。必须给出求积误差
  界，且明确这是**离散数据误差**，与局部平衡的结构恒等式分开；若固定
  求积阶导致谱等价/误差常数退化，就不能声称该阶数“只是固定 r 的函数”
  就自动安全。
- **边界/几何**：bilinear map 可逆、strict convex quad、shape regularity
  需作为显式假设；不满足时可能退化。

#### C. Enriched RT / 有限边数

- 必须先证明富集空间上的 DOF unisolvence、面矩满射、`div` 像到所选
  压力空间（或 `div` 与压力空间的配对）；然后才能定义插值复现和
  commuting div。
- 高阶多项式次数 \(r\) 与富集阶数并不自动给误差阶：若富集不满足
  投影/一致性条件，可能出现不稳定或低阶；目标阶必须按所选空间单独
  证明。
- 对 \(n_e>r+3\) 的 \(V_r\) 面矩容量障碍：**不存在**满射面矩映射，
  因此无法对每边独立矩定义通常的 RT 插值/误差方程；最弱结论只能是
  对少数多边形/合并面矩方案的局部条件定理，不能宣称一般 polygon RT
  收敛。

#### D. MFD-inspired

文献（Gyrya–Lipnikov–Manzini 2016）证明路线的关键组件（文献陈述，
非仓库定理）：

- `(S2)` 局部一致性：对 \(q\in P_{r+2}(E)\)、\(v\in S_{\Omega_h}\)，
  \([(\Pi_{r+1}^E(K\nabla q))^I,v^I]_E=\int_E\nabla q\cdot v\,dV\)；
- lifting \(R_E:X_E\to H(\operatorname{div},E)\)（分析用，非实现必需），
  满足散度、法向迹、多项式复现和范数等价；
- 离散 inf–sup/lifting 引理；
- 误差定理：在 `(S1)`、网格 `(HG)`、\(p\in H^{r+3}\)、
  \(K\in W^{r+2,\infty}\) 局部（强椭圆）等假设下，
  \(\||u^I-u_h|\|_{X_h}\lesssim h^{r+2}\|p\|_{r+3}\)，
  \(\||p^I-p_h|\|_{Q_h}\lesssim h^{r+2}\|p\|_{r+3}\)；
  重建标量 \(L^2\) 误差 \(h^{r+1}\)、\(H^1\) 误差 \(h^r\)。

**注意**：(i) 原文只给 Dirichlet；(ii) 这些定理条件于 `(S1)`，而
`(S1)` 写成 \(\sigma_*,\sigma^*>0\) 与 \(h\) 无关，但对固定 `μ` 规则
没有显式证明；(iii) 重建标量的 \(h^{r+3}\) 超收敛只是数值观察，作者明确
未解释，不能写成定理。仓库若采用 MFD 路线，必须重新证明 `(S1)` 或
明确声明条件定理。

#### E. Hybrid-HHO

文献（Di Pietro–Ern/Tittarelli；HHO 2015/2017）在声明假设下提供：

- 局部重构 \(p_T^{k+1}\) 和近似引理：对 \(u\in H^{k+2}(T)\)，
  \(\|\nabla(u-p_T^{k+1}I_Tu)\|_T\lesssim h_T^{k+1}\|u\|_{H^{k+2}}\)；
- 稳定化/能量范数强制性与离散 Poincaré；
- 能量误差 \(O(h^{k+1})\)（对 \(u\in H^{k+2}\)），在额外椭圆正则性下
  \(L^2\) 误差 \(O(h^{k+1})\)。

但注意：(i) 这些是文献定理，不是仓库定理，且需要 shape-regularity/
mesh-compatibility/系数假设；(ii) 标准 HHO 是 primal 能量方法，没有
本项目严格 off-solution 单值面通量；因此即使证明其能量误差，也不能
自动满足 P1；(iii) 非齐次 Dirichlet、Neumann、mixed 和 pure-Neumann
需新定义与证明。

#### F. Custom energy-compatible

- 需要把 face-difference 变量 \(y_\sigma\) 及其插值/投影、胞矩 \(m\)
  的投影、荷载 \(l\) 与精确解的配对写清，并证明能量方程的误差方程；
- `r3g-salvage` 的 E0 表明在锁定定义下荷载/边界配对可能不一致；
  必须先用 Farkas/秩证书修复定义，再做近似；
- 现有 patch 的 exact checks 只能证明**代数恒等式/SPD/核**，不是
  插值逼近或收敛；`Approximates`/`DualConsistent`/`ErrorEquation`
  一个都尚未实例化。

---

## 5. P4 — 目标阶、范数、正则性与零调优审计

### 5.1 目标阶声明必须连同范数和假设一起写

下表把现有**证据等级**与**目标/文献定理**严格分开。表中 “E1 observed”
不是已证收敛阶；只有标为 “文献定理（条件）” 的才是从文献笔记抄录的
定理陈述，且其假设不能静默省略。

| 候选 | 目标/声明范数 | 已证/文献阶 | 观测（E1） | 关键缺口 |
|---|---|---|---|---|
| RT-tri | 压力 \(L^2\)、通量 \(L^2\)；能量型范数 | 无仓库 E2/E3；目标：常系数下通量 \(u\in P_{r+1}\) 精确复现；光滑解目标 \(O(h^{r+1})\) | r=1 约 2，r=2 约 3（三角形族，声明边界/系数） | 插值/commuting div、全局 inf–sup、误差方程、变系数 C3 证明 |
| RT-quad | 压力/通量 \(L^2\)；声明 DOF 范数 | 无仓库 E2/E3；目标同 r+1（需非仿射 Piola/求积误差界） | r=1 约 2，r=2 约 3（kershaw/sine） | 非仿射 Piola 的迹/div 交换、有理积分求积界、shape regularity 常数 |
| Enriched RT | 待锁定（不能先写阶） | 无 | 无 | 先解决面矩容量/满射与 unisolvence；阶必须逐空间证明 |
| MFD-inspired | DOF 范数 \(X_h,Q_h\)；重建标量 \(L^2/H^1\) | 文献（条件，Dirichlet）：\(X_h,Q_h\) 误差 \(h^{r+2}\)（\(p\in H^{r+3}\)、\(K\in W^{r+2,\infty}\) 局部、网格 (HG)）；重建 \(L^2 h^{r+1}\)、\(H^1 h^r\) | 仅局部 E0 多边形秩/SPD | 固定 μ 的 (S1)、边界/Neumann/mixed、仓库证明桥、求积 |
| HHO | 能量范数；\(L^2\) | 文献（条件，homogeneous Dirichlet）：能量 \(h^{k+1}\)（\(u\in H^{k+2}\)）；椭圆正则下 \(L^2 h^{k+1}\) | `hybrid-p1` 只做严格 P1 反例；无收敛定理 | 严格单值 P1 未满足；混合/非齐次边界；仓库证明 |
| Custom energy | 由锁定的 \(E\) 和 DOF 定义；先定义范数 | 无 | patch 精确代数/E0 | W 可行性/荷载配对/边界；无近似/误差方程；无 E1 收敛 |

### 5.2 网格形状正则、系数正则、求积/积分条件

**网格假设（应显式列为定理假设，而不是隐含）：**

- 每个胞 \(K\) 有界边数 \(n_e\le N_{\max}\)；星形/凸性；存在 shape-regular
  单纯形子剖分（MFD 的 `(HG)` 系列：星形、子剖分、形状正则、星形
  内切球）；
- 面积/边长尺度、Agmon/trace 不等式、局部插值估计；
- 四边形还需 bilinear map 的可逆性、非仿射程度/畸变上界、每个角的
  非退化条件；pure Neumann 还需连通性（排除物理常数之外的离散核）；
- 若声称非结构化网格，需要覆盖相应 family，而不只是结构网格；三角化
  fallback 的子三角形质量要另外证明。

**系数假设：**

- \(\Lambda\) 对称、一致椭圆：
  \(\lambda_{\min}|v|^2\le v^T\Lambda v\le\lambda_{\max}|v|^2\)，
  \(\lambda_{\max}/\lambda_{\min}\) 与 \(h\) 无关；
- 变系数逼近/一致性需要额外正则性；MFD 文献用局部
  \(K\in W^{r+2,\infty}\)；RT/HHO 的插值/误差常数的系数正则性需按
  各自证明逐条写；C4（界面间断）不在当前 v1/contract 默认范围；
- 对所有候选，不能使用随 \(h\) 退化的“常数”。

**求积/积分条件：**

- 精确多项式矩优先；若用 Gauss 规则，必须声明规则的精确多项式次数、
  被积函数的正则性（非仿射四边形含 \(1/\det J\)，是有理函数而非多项式）、
  以及求积误差进入误差方程的界；
- 用求积计算荷载 \(f\)、边界数据 \(g_D,g_N\)、Gram 矩阵 \(W_K\) 时，
  分别给出误差；离散平衡恒等式对**离散数据**成立，对真实 \(\int f\)
  的误差是数据误差，不能混为同一件事；
- 求积阶数若作为固定函数 \(q(r)\) 写入 spec，需证明对声明正则类足够，
  且不能靠调阶数来“修收敛”；contract 的误差求积阶至少 \(2k+3\)
  只是数值验证要求，不替代证明。

### 5.3 P4 零调优红线审计

对每个候选列出参数 registry，并区分**方法定义参数**（允许离散化阶数 \(r\)、
固定的几何/材料尺度、按精确性函数固定的 Gauss 阶数）与**可调参数**
（禁止的自由权重/稳定化幅度/经验阈值/拟合常数）：

- **RT-tri/quad**：声明空参数；"r" 是固定离散阶；`W_K` 由几何与 \(\Lambda\)
  唯一确定；四边形 Gauss 阶 \(2r+8\) 是固定函数。需补：该求积阶是否
  对声明正则类足够（不能只写"固定"）；边界/gauge 不带权重。
- **MFD-inspired**：`μ_E` 是明确的自由参数冲突。锁定某规则后要证明其
  产生网格无关谱界；否则不能宣称 P4。原文的 “usually trace” 不是 proof。
- **HHO**：稳定化 `s_T` 的缩放 \(\kappa_F/h_F\) 由几何/材料决定，但文献
  有多个稳定化形式；选定形式要写入 spec 并审计是否含隐含权重。选择
  penalty/参数的做法不允许。
- **Enriched RT/custom energy**：富集基/incidence 耦合方式/可能的局部权重
  必须 canonical；任何为了修 W/荷载而引入的拟合权重都违反 P4。
- **三角化 fallback**：对角线的选择一般不是 canonical，且改变离散空间；
  不能算 polygon 格式的无参数实现。
- **LP**：不是参数，但也不是根定理假设；若用 LP 做诊断，应单独陈述。

---

## 6. 可复用引理与需新证明的引理（清单）

### 6.1 仓库中可复用（但均需注意其假设边界）

| 文件/引理 | 可复用内容 | 不能替代什么 |
|---|---|---|
| `HOFVM/EnergyInfSup.lean`: `Approximates`, `InfSup`, `DualConsistent`, `ErrorEquation`, `energy_error_of_infsup` | 抽象 Strang 误差代数；误差方程 → 离散误差 → 总误差 | 不证明任何具体格式的逼近/稳定性/一致性；`V` 的范数需实例化 |
| `HOFVM/CoerciveInfSup.lean`: `Coercive`, `infSup_of_coercive`, `energy_error_of_coercive` | 强制 ⇒ inf–sup 的代数桥；强制版误差模板 | 不证明格式的 coercivity；不处理混合鞍点 |
| `HOFVM/P2Energy.lean` | \(k=2\) 的模板特化 | 只是调用模板 |
| `HOFVM/BoundaryFace.lean`: `InteriorAntisym`, `FaceSupport`, `cellBalance`, `boundaryFlux`, `sum_flux_eq_boundaryFlux`, `conservation_telescoping` | 内面反号 + 边界项的抽象守恒/望远镜恒等式 | 不含 RT 基/Piola/边界面矩符号；需实例化 |
| `HOFVM/GlobalConsistency.lean`: `faceDefectContrib_antisym`, `residual_eq_cellBalance`, `residual_pairing_identity`, cell-average 引理 | 全局残差配对、胞平均分解 | 不包含具体 DOF/边界数据 |
| `HOFVM/EnergyGram.lean`: `gramMatrix_symm`, `energyBilin_symm`, `energy_posDef` | 对称性/正定模板 | 需要具体 Gram 的 PD 证明与一致界 |
| `HOFVM/RecoverySpectral.lean`: `RecoverySpectralBound`, `normalMatrix_posDef`, `recovery_stability_sq`, moment-remainder 引理 | 谱界模板、恢复稳定性、Bramble–Hilbert 数据界 | 谱界是显式 binder；网格族/具体 patch 的证明仍需做 |
| `HOFVM/MomentCancellation.lean`, `PkReconstruction.lean`, `Lagrange1D.lean` | 矩平移/多项式重构/对偶基代数 | 不含具体单元几何/装配 |
| `HOFVM/Taylor.lean`, `LineRestriction.lean`, `TaylorGeneric.lean`, `BrambleHilbert.lean` | Taylor 余项、迹/直线限制、Bramble–Hilbert 近似 | 需把正则性/常数按格式实例化 |
| `HOFVM/GaussQuadrature.lean` | 3 点 Gauss 对次数 \(\le5\) 精确 | 只有一维 3 点情形；四边形/面几何/张量规则需扩展 |
| `HOFVM/PFRTTri/KktAlgebra.lean`: `QuadPosDef`, `schur_symm`, `schur_quadPosDef`, `kktMap_eq_zero_iff`, `kktMap_injective` | 给定 \(W\) SPD 与 \(B\) 单射的 Schur/KKT 代数 | `QuadPosDef W`、`B` 单射是未 discharge 的假设 |
| `HOFVM/PFRTTri/ReferenceRT1.lean`: `basisRT1`, `div_basisRT1`, `div_surjective_on_P1` | 参考三角形 \(RT_1\) 基、散度、\(P_1\) 满射 | 仅 r=1 参考三角形；无 Piola/面矩/物理 Gram |
| `HOFVM/PFRTTri/ReferenceRT1DOF.lean`: `dofMatrix`, `dofLeftInverse_mul`, `dofMatrix_isUnit`, injective | 8×8 参考 DOF 矩阵可逆 | 未连到符号面/胞矩泛函、局部 `W` SPD |

### 6.2 必须新证明的核心引理（按优先级）

1. **几何与 DOF 层**：
   - 多边形/四边形几何、边法向、精确面积/矩积分；Piola 映射及其
     法向迹保持；参考/物理基的线性无关与 DOF unisolvence（任意 r，
     三角形/四边形/多边形 MFD）。
   - `div` 满射：\(\operatorname{div}RT_r=P_r\)（三角形任意 r）、
     \(\operatorname{div}RT_r=Q_{r,r}\)（四边形）、多边形 MFD 的
     \(\operatorname{div}V_h=Q_h\)。
2. **P1 层**：共享面矩的全局索引/朝向符号、任意状态的反号恒等式、
   边界分区行（D 弱项/N 本质矩/mixed/pure-Neumann 相容性与 gauge）、
   以及“结构恒等式 vs solution-level 方程”的区分。
3. **P2 层**：
   - 局部 Gram \(W_K\) 的 SPD 与**网格无关**双侧谱界
     \(c_1\|q\|^2\le q^TW_Kq\le c_2\|q\|^2\)；
   - 全局 inf–sup（Fortin/Poincaré/离散迹不等式），核恰为常数
     （pure Neumann）或平凡（Dirichlet/mixed）；
   - Schur 补 SPD / 条件数一致界（若声明“易解”需显式写常数）；
   - MFD：固定 canonical `μ_E` 的 `(S1)`；
   - HHO：稳定化缩放下的局部强制/全局 Poincaré；
   - custom：`W` 在约束商空间的 SPD、荷载相容性。
4. **P3 层**：
   - 插值/投影误差（含变系数/非仿射 Piola/求积误差）；
   - commuting div（精确或带可控缺陷）；
   - 误差方程与对偶范数一致性界；
   - 边界数据/荷载逼近误差；对偶论证（若声称 \(L^2\) 阶）。
5. **P4 层**：目标阶定理陈述、正则性/形状正则/系数/求积假设的显式化，
   以及参数 registry/零调优审计；不得用 E1 替代 E2/E3。

---

## 7. 各候选的最小 obstruction / 最弱可证定理

以下每条都区分“目前能严格说出的最弱结论”和“若要达到目标还缺什么”。

### 7.1 RT/FVE 三角形

- **最小缺失链**：参考 `RT_1` 基与 DOF 可逆已有（Lean, r=1），但
  物理装配/面矩泛函/Piola/共享面矩矩阵、`W_K` SPD 一致界、`B` 单射、
  全局 inf–sup、插值/commuting div 与误差方程均未证明。
- **最弱可证（条件）**：若把 `QuadPosDef W` 与 `B` 单射以及抽象模板的
  三个 binder 作为假设，则 `PFRTTri/KktAlgebra.lean` 和
  `EnergyInfSup.lean` 已给出 Schur/KKT 与误差界代数；但这不是实际格式
  定理。下一步最小可证目标是
  **“仿射 Piola 保持面法向矩 + 实际装配矩阵等于 \(B^TW^{-1}B\)”**
  （参考 `research/lean/agent_handoffs/divmatch_rt_physical_bridge.md`
  的成功标准），然后才能 discharge P0-W/P0-B。
- **P1/P4**：在声明三角网格/边界范围有 E0/E1 证据，P1 结构清晰；P4
  空参数。**不能**写成一般多边形/3D 结论。

### 7.2 RT/FVE 四边形

- **最小缺失链**：bilinear Piola 的迹/div 交换、非仿射有理积分求积
  误差界、tensor `Q_{r,r}` 的 `div` 满射/DOF unisolvence（r≥1）、
  `W_K` 一致谱界、全局 inf–sup、误差方程。
- **最弱可证**：在每个网格上给定精确积分的离散矩阵 SPD + Schur 代数
  条件；对于任意家族/网格无关常数，尚不能声称。求积误差必须进入
  一致性界，不能把固定 Gauss 阶数当作“精确”。
- **边界**：E1 已覆盖四类分区和 pure-Neumann，但证明义务未做。

### 7.3 Enriched RT / 一般多边形 RT

- **最小 obstruction**：对 \(V_r=(P_r)^2+xH_r\)、每边 \(r+1\) 个
  deg\(\le r\) 矩，必须有 \(n_e\le r+3\)。五边形 r=1（8<10）、
  六边形 r=1（8<12）、r=2（15<18）已有精确有理秩证书。任何仅用
  \(V_r\) 并声称每边独立 r+1 面矩的构造在 \(n_e>r+3\) 不可行。
- **最弱可证**：对 \(n_e\le r+3\) 的有限边数族，条件于局部面矩满射
  与 SPD 度量，最多得局部代数条件；不能由“dim”或“r 次”推出
  稳定性/收敛。对 \(n_e>r+3\)，结论是**不存在**满射面矩映射；若改用
  MFD 式升阶面矩/胞矩，则转入 MFD 的 P4/(S1) 问题。

### 7.4 MFD-inspired

- **最小 obstruction**：`μ_E` 自由 → 不能同时宣称 P4 且继承论文定理；
  即使锁定 `μ=tr(M_0)`，论文没有证明 `(S1)` 对此规则成立，且不提供
  Neumann/mixed/pure-Neumann 离散定义。
- **最弱可证（条件）**：在 `(S1)` 假设 + 网格 `(HG)` + Dirichlet 边界 +
  相应 \(p,K\) 正则性下，文献条件定理给出 \(h^{r+2}\) 的 \(X_h/Q_h\)
  误差和重建标量 \(h^{r+1}\)。仓库层面还需要形式化 lifting/inf–sup；
  不能把论文定理当作本仓库定理。若 `(S1)` 未证，甚至不能把该条件
  用于实际装配。

### 7.5 Hybrid-HHO

- **最小 obstruction**：标准 HHO 的一侧数值通量在内部面不构成任意状态
  单值通量（两胞 patch 的 `e[0]` 精确反例）；因此严格 P1 在现有定义下
  不成立。其能量法的稳定性/收敛性（文献、边界受限）不能补救 P1。
- **最弱可证**：
  1. 在文献假设（齐次 Dirichlet、形状正则、\(u\in H^{k+2}\)）下，
     标准 HHO 有能量误差 \(O(h^{k+1})\) 的条件定理（需仓库证明）；
  2. 在本项目目标下，最弱可声明的是 **solution-level 局部平衡**与
     transmission condition，而非 off-solution 单值通量；
  3. 若要严格 P1，须改成带独立通量/incidence 耦合能量的新格式，并
     重新做 P2–P4。

### 7.6 Custom energy-compatible

- **最小 obstruction**：在已锁定的原始增量定义下，精确筛选给出
  1D：\(W[m_2,m_2]=0\) 被迫，永远不能 PD；2D：单方胞
  `rank 39/40` 且在给定边界配对下存在 Farkas 证书
  \(y^TA=0,\ y^Tb=1/6\)，荷载不相容。故不能在该定义下写 P2/P3 定理；
  必须先修定义（例如从矩坐标中去掉常数、修改边界配对），再重跑最小
  patch。
- **最弱可证（条件代数）**：若锁定的 \(E\) 满足 (i) 合适约束子空间上
  \(W\) SPD，(ii) 荷载 \(l\) 与约束/边界相容，(iii) gauge 移除常数核，
  则存在唯一离散解，并满足 \(F=\partial E/\partial y\) 与胞残差恒等式
  （P1 结构）。这不需要 LP，也不给插值误差/收敛阶；要得到 P3/P4
  还需新的逼近、谱界和误差方程。

### 7.7 Triangulation fallback（对照，不是主要候选）

- 只在三角网格意义上可复用 RT-tri 的 P1–P4 证据；对多边形胞，
  D0 的 \(P_r(K)\) 矩空间不存在，P1 只保证子胞平衡相加后的多边形
  零阶总平衡，P4 的对角线选择非 canonical 且一般改变解。不能把三角化
  后的收敛阶写成原多边形格式的定理。

---

## 8. LP 与相关红旗的明确边界

- **LP 不是前提**。根定理的前提只允许：具体离散空间/范数、几何/材料
  正则性、形状正则、求积/积分条件、局部/全局稳定性（coercivity 或
  inf–sup）、逼近和误差方程/一致性。LP、多项式复现、甚至“离散解对
  多项式精确”都只能作为推论或诊断，除非另行证明其与稳定性/一致性
  的桥。
- **不伪造定理**：
  - “高次多项式空间” ≠ “高阶方法”；必须给插值逼近阶和误差方程中的
    \(h\) 幂次；
  - “局部 SPD” ≠ “全局 SPD”；必须处理约束核、边界、gauge、一致谱界；
  - “面矩秩满/DOF 数够” ≠ “稳定/收敛”；
  - “文献条件定理” ≠ “本仓库已证/已形式化”；
  - “E1 observed rate” ≠ “E3 theorem”；
  - “全局求和为零/望远镜” ≠ “每胞局部守恒”；
  - “off-solution 不成立但解上成立”必须明说口径。
- **网格无关常数**：任何写成 \(C_h\) 的稳定性/误差常数必须证明与 \(h\)
  无关（只依赖形状正则、ellipticity、\(k\) 等）；若目前只能得到
  \(h\)-依赖界，应写成条件定理/开放问题，不能当 E2。
- **假设洗白检查**：`QuadPosDef W`、`B` 单射、`(S1)`、稳定化/
  恢复谱界、`Approximates`/`InfSup`/`DualConsistent`/`ErrorEquation`
  等一旦作为 binder，必须记入假设账本并最终 discharge；不能在总结中
  称作已证格式定理。

---

## 9. 推荐证明路线（按门/依赖排序）

1. **锁 spec 与边界/范数口径**：为每个候选写死 DOF、面量单值性、
   守恒口径（cell-centered / dual-cell / hybrid）、边界分区、目标范数
   与阶、参数 registry。未锁定的候选（Enriched/Custom）先出最小反例/
   存在性修补。
2. **几何/参考元层**：构造多边形/四边形/三角形几何、基、面矩、DOF
   unisolvence、`div` 像；优先复用 `ReferenceRT1`/`ReferenceRT1DOF`，再
   推广到 r/r=quad/polygon。对四边形同时写可逆 bilinear map 与
   quadrature 误差。
3. **P1 装配层**：把共享面矩/incidence 接成全局单值面量；证明边界
   行（D/N/mixed/pure-Neumann）与 gauge；把“结构恒等式”和“求解后
   的 PDE 平衡”分开陈述。复用 `BoundaryFace`/`GlobalConsistency`。
4. **P2 稳定性层**：局部 Gram SPD/一致谱界 → `div`/核 → 全局
   inf–sup/Fortin → Schur 补 SPD/核与条件数界；使用 `KktAlgebra`、
   `EnergyGram`、`RecoverySpectral` 作代数模板，但逐条 discharge
   binder。MFD 先解决 μ 规则与 (S1)。
5. **P3 逼近/一致性层**：插值/投影与 commuting div → 数据/求积/边界
   误差 → 误差方程和 `DualConsistent` 估计。不要引入 LP 前提。
6. **P4 目标阶/根定理**：把范数、阶、正则性假设和常数一致性写进定理；
   用 `EnergyInfSup`/`CoerciveInfSup` 的模板做最后一步；对未闭合项
   明确给出最弱条件定理和最小 obstruction（见 §7）。
7. **证据同步**：每个新引理记录 E2/E3 状态、`docs/theorem-tree.md`、
   假设账本与失败账本；独立审查（陈述/假设/范数/常数/算子一致）。
   修改任何定义导致算子变化时，重新走规格审查。

---

## 10. 证据来源与边界（本文件读取/引用）

- `research/energy/compatible-flux-spaces/README.md`（任务与证据纪律）；
- `research/energy/literature/notes/mfd.md`（MFD 的 DOF、local product、
  (S1)/(S2)、误差定理假设、无 Neumann/static-condensation、
  reconstructed scalar 误差，以及 μ 非唯一）；
- `research/energy/literature/notes/rt-divmatch.md`（RT/FVE 真实定义、
  hidden assumptions、E0/E1 现状、face flux ≠ dE/dy、物理 RT/Piola
  Lean 接口不匹配）；
- `probe/energy/pf-rt-polygon/report.md` 与
  `research/lean/polygon-feasibility-audit-2026-12-16.md`（V_r 容量
  障碍的精确秩、MFD r=1 五/六边形局部构造、μ 敏感性、三角化 fallback）；
- `probe/energy/hybrid-p1/report.md`（HHO 严格 P1 的 E0 反例与
  incidence-coupled patch 检查）；
- `probe/energy/r3g-salvage/report.md`（custom incidence Gram 的
  1D/2D 可行性障碍）；
- `docs/assumption-ledger.md`（A4/A5/A6/ErrEq、Coec、显式 binder；
  P0-W/P0-B 尚未 discharge）；
- `HOFVM/EnergyInfSup.lean`、`HOFVM/CoerciveInfSup.lean`、
  `HOFVM/PFRTTri/*.lean` 及 `HOFVM/README.md`（可复用代数与模板；
  `HOFVM/CoerciveSup.lean` 实际不存在，强制版在
  `CoerciveInfSup.lean`）；
- `research/energy/candidates/pf-rt-tri/spec.md`、`pf-rt-quad/spec.md`
  （锁定范围、DOF、边界、P4 空参数、预注册预期阶与自述局限）；
- `research/energy/problem-contract.md`（M1 契约、范数、求积、边界、
  D0 口径）。

**本文没有修改**任何现有代码、spec、README、账本或 Lean 文件；只新增本
文件与 `04_artifacts/` 下的义务清单。所有未在仓库证明的“定理”均按
目标/条件/文献/推测标注，不能当作 E2/E3 证据引用。
