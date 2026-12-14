# MFD / SBP 文献调研：「高阶 + SPD + 严格局部守恒 + 非 Galerkin」能量格式设计喂料

- 调研日期：2026-12（联网检索：web_search 多轮 + 书目源互证；未做全文精读）
- 范围：mimetic finite difference（MFD）/ discrete exterior calculus（DEC）/ compatible FEEC / SBP / 高阶 FV / 离散变分导数法 / Lean·Coq 数值格式形式化
- 与仓库关系：对标基准是 `docs/fvm-literature-comparison.md` 的 8 篇（下文标注「已有#」的即与那 8 篇重合）；本调研只写本目录，不改仓库其它文件。
- **核实标注约定**：
  - ✅ 本轮从书目源（dblp / zbMATH / SIAM / Crossref 系 / CNR / OSTI / Zenodo / 仓库账本）直接看到题录与 DOI；
  - 🔶 题录经两个以上独立二手来源（他人参考文献列表等）互证，但 DOI 未查到；
  - ⬜ 仅凭常识/单源，投稿前需再核。

---

## TL;DR（三句话）

1. **「SPD + 守恒 + 任意阶 + 无弱形式」这个形态本身已经被 MFD 占住**（2005–2017 全套：局部守恒、谱稳定性条件、任意阶、多边形/多面体）；SPD 的来源统一是**离散内积（Gram/质量矩阵）+ 一致性项 + 核补空间上的 PSD 稳定化**，梯度/散度构成关于两个离散内积的互伴随对（compatible pair），「矩阵=Hessian」在 MFD/DEC 里就是「刚度 = Gᵀ(质量)G」。
2. 2020–2026 的公开工作里，**没有发现「能量型 + 高阶(k≥3) + 仅单元/顶点未知 + SPD + 严格局部守恒」五项同时成立的格式**；最近的拼图是 MFD（缺「仅单元/顶点未知」与「规范唯一」）、Blanc et al. 2024（高阶单元型 FV 但非 SPD/能量）、Su–Wu 2024（SPD+顶点型但二阶）。
3. 新颖性只能立在三块：**规范构造性（零自由参数）**、**机器认证的均匀谱界 + 核刻画**（MFD/SBP 的谱界全是纸面证明、常数藏在形状正则性假设里）、**Lean 认证的空间算子谱界/核**——但「Lean 认证数值格式稳定性」口号已被 Hefestus（Zenodo 2026-11）抢先，只是它做的是 FD 的 von Neumann 稳定性，不做空间算子谱界/核刻画。

---

## §1 MFD / DEC 的能量机制

### 1.1 结论

**（a）SPD 从哪来：离散内积构造，不是弱形式积分。**

- MFD 的核心是把连续内积 `(K∇u, ∇v)` 换成**逐单元离散内积**。每个单元 P 上：一致性部分 N_P（由「对 P_m 多项式精确」的矩/求积条件唯一钉住低阶行为）+ 稳定化 S_P（只作用在一致性子空间的**补空间**上，半正定）；局部刚度 A_P = N_P + S_P。**SPD 成立当且仅当谱稳定性条件**：M_P⁻¹ᐟ² N_P M_P⁻¹ᐟ² 的特征值落在 [σ\*, σ\*] 内，σ\* > 0 仅依赖网格形状正则性、不依赖 h（Manzini 讲义明确把这称为 "the spectral stability condition"，"ensures the well-posedness"）。全局刚度由局部拼装，自动对称正定（模常数核）。
- 面矩质量矩阵 M_P 的构造本身是「给定矩条件的 SPD 内积插值」问题——Brezzi–Buffa–Manzini 2014《Mimetic scalar products of discrete differential forms》就是这本「配方书」：在满足指定精确矩的前提下构造正定 Gram 矩阵。
- DEC 侧同一句话更干净：外微分 d 由关联矩阵实现（纯拓扑、d²=0 精确），Hodge 星 = 质量矩阵（Whitney/谱基的 Gram），**SPD 就是质量矩阵正定**；能量 E(u)=½ uᵀM u，通量 = ★du，Hessian = dᵀ(★)d。

**（b）compatible pair 与「能量→通量=梯度」的关系：互伴随 = 分部积分 = 通量守恒的代数根源。**

- MFD 的离散梯度 G_P（单元矩+面矩 → 面通量矩）与离散散度 D_P 互为负伴随：`D_P = −M_c⁻¹ G_Pᵀ M_f`。这个恒等式一次给三样东西：① 离散分部积分（SBP 的同款）；② 通量单值 ⇒ 局部守恒（面通量望远镜）；③ 刚度矩阵对称。
- 「能量→通量=梯度」在 MFD 里的精确对应：能量 E(u)=½Σ_P u_PᵀA_P u_P 对 u 的梯度就是离散通量 σ=−K·G u（Riesz 表示），而 A_P 恰是该能量的 Hessian。**即「能量→通量=能量梯度→矩阵=Hessian」这条 SM-VFVM 链在 MFD/DEC 里以「内积→伴随对→刚度=GᵀMG」的形式已经存在**——形态不是新的，新只能在构造路径（从能量泛函规范导出 vs 从离散内积公设出发）与认证。
- Bochev–Hyman「compatible discretizations」、FEEC（Arnold–Falk–Winther）把这件事抽象为 Hilbert 复形上的离散 Hodge 分解；SBP 侧则是 `D = H⁻¹Q, Q+Qᵀ=B`，能量法靠 telescoping。

**（c）高阶（k≥3）核 / 良定性：三个层次的处理，全部是纸面证明。**

1. **局部核**：一致性条件只钉住 A_P 在多项式上的行为，留下「梯度矩为零」的面分布核；用 PSD 稳定化补正定性（VEM 式核补空间稳定化；Lipnikov–Manzini 2014 高阶 MFD 明确以「consistency + spectral stability」两条件构造 k≥1 矩格式）。节点型变体（SINUM 2011）把 DOF 放在边 Gauss–Lobatto 节点 + 单元内部矩，直接证 A_h 在网格相关能量范数下的强制性。
2. **全局核**：ker G = 分片常数（Dirichlet 下平凡）；良定性 = 谱稳定性条件 + 离散 Poincaré。
3. **系统性核刻画**：Di Pietro–Ern 的任意阶 DDR 复形（FoCM 2023）用 Koszul 补分解做全离散 de Rham 复形，**exactness 按域拓扑刻画核（离散常数 + 调和场）+ 离散 Poincaré 不等式**——这是 k≥3 核/良定性问题在文献里最完整的答案（但 DDR 属于 hybrid/子空间法家族，弱形式色彩浓）。

### 1.2 关键题录（§1）

| # | 题录 | 核实 |
|---|---|---|
| 1 | F. Brezzi, K. Lipnikov, M. Shashkov, "Convergence of the mimetic finite difference method for diffusion problems on polyhedral meshes", *SIAM J. Numer. Anal.* **43**(5), 1872–1896 (2005) | ✅ 题录（dblp+OSTI 互证）；DOI ⬜ |
| 2 | F. Brezzi, K. Lipnikov, V. Simoncini, "A family of mimetic finite difference methods on polygonal and polyhedral meshes", *M2AS* **15**(10), 1533–1551 (2005) | 🔶（OSTI 参考文献列表） |
| 3 | F. Brezzi, A. Buffa, K. Lipnikov, "Mimetic finite differences for elliptic problems", *M2AN* **43**(2), 277–295 (2009) | 🔶（两处独立参考文献列表互证）；DOI ⬜ |
| 4 | L. Beirão da Veiga, K. Lipnikov, G. Manzini, "Arbitrary-order nodal mimetic discretizations of elliptic problems on polygonal meshes", *SIAM J. Numer. Anal.* **49**(5), 1737–1760 (2011), DOI 10.1137/100807764 | ✅（已有#4，账本已核） |
| 5 | K. Lipnikov, G. Manzini, "A high-order mimetic method on unstructured polyhedral meshes for the diffusion equation", *J. Comput. Phys.* **272**, 360–385 (2014) | ✅ 题录（zbMATH+ScienceDirect）；DOI ⬜（PII S0021999114002848） |
| 6 | F. Brezzi, A. Buffa, G. Manzini, "Mimetic scalar products of discrete differential forms", *J. Comput. Phys.* **257**, 1228–1259 (2014), DOI 10.1016/j.jcp.2013.08.017 | ✅（dblp+CNR+ACM） |
| 7 | V. Gyrya, K. Lipnikov, "The arbitrary order mimetic finite difference method for a diffusion equation with a non-symmetric diffusion tensor", *J. Comput. Phys.* (2017), DOI 10.1016/j.jcp.2017.07.019 | ✅（OSTI 标注 publisher DOI） |
| 8 | D. A. Di Pietro, A. Ern, "An arbitrary-order discrete de Rham complex on polyhedral meshes: exactness, Poincaré inequalities, and consistency", *Found. Comput. Math.* **23**(1), 85–164 (2023; online 2021), DOI 10.1007/s10208-021-09542-8 | ✅（HAL 书目页） |
| 9 | L. Beirão da Veiga, K. Lipnikov, G. Manzini, *The Mimetic Finite Difference Method for Elliptic Problems*, MS&A 11, Springer (2014) | 🔶（Springer 书目见于引用；DOI ⬜） |
| 10 | D. N. Arnold, R. S. Falk, R. Winther, "Finite element exterior calculus, homological techniques, and applications", *Acta Numerica* **15** (2006) 及 "Finite element exterior calculus: from Hodge theory to numerical stability", *Bull. AMS* **47**(2) (2010) | 🔶（本轮多处二手互证；DOI ⬜） |
| 11 | P. Bochev, J. Hyman, "Compatible discretizations of second order elliptic problems", IMA Vol. Math. Appl. (2006) | 🔶（Lipnikov 讲义引用；卷页 ⬜） |

### 1.3 对候选设计的三条启示（§1）

1. **把我们的 Hessian 构造显式写成「Gram 一致性项 + 核补稳定化」分解，并以「稳定化可由规范唯一确定（最好=0 或由能量唯一钉死）」为卖点**——MFD 是参数族（选内积代表、选稳定化），这是它留下的口子。红灯断言：局部 A_P 的谱等价 c·M_P ⪯ A_P ⪯ C·M_P 在畸变多边形族上 uniform。
2. **核刻画照 DDR 抄问题陈述、不抄证明**：ker G = 分片常数（+边界修正）、离散 Poincaré，这两个定理是 k≥3 良定性的最小集合；DDR 有纸面证明、无机器验证——正好是 Lean 目标。
3. **伴随恒等式 `D = −M_c⁻¹GᵀM_f` 值得作为格式定义的一部分直接要求**（而非事后性质）：它一条恒等式同时给出守恒望远镜、对称性、和「通量=能量梯度」；在 Lean 里它是纯有限维代数恒等式，是最便宜的可认证对象。

---

## §2 2020–2026 高阶 SPD 顶点/单元型 FVM 进展

### 2.1 结论

**五项判据（能量型 / k≥3 高阶 / 仅单元或顶点未知 / SPD / 严格局部守恒）的公开候选逐一对表：**

| 候选 | 高阶 | 仅单元/顶点未知 | SPD | 局部守恒 | 能量型 | 判定 |
|---|---|---|---|---|---|---|
| 高阶 MFD（Lipnikov–Manzini 2014；Gyrya–Lipnikov 2017） | ✅ 任意阶 | ❌ 面矩+单元矩 | ✅（谱稳定条件） | ✅ | ✅ | 最近邻；差「仅单元/顶点」与「规范唯一」 |
| 节点 MFD（SINUM 2011，已有#4） | ✅ | ❌ 边节点+单元矩 | ✅ | ✅ | ✅ | 同上 |
| DDR（Di Pietro–Ern 2023） | ✅ | ❌ 面+单元+边 | ✅（隐式） | ✅ | ✅ | 核刻画最强；但属子空间/弱形式家族 |
| Blanc–Hermeline–Labourasse–Patela 2024（已有#7） | ✅ 任意阶保正 FV | ✅ 单元中心 | ❌ 未主张（非对称） | ✅ | ❌ | 「高阶+单元型+守恒」唯一命中，但无 SPD/能量 |
| Su–Wu 2024（Appl. Numer. Math.） | ❌ 二阶 | ✅ 顶点型 | ✅（对称强制） | ✅ | 半（DMP 非能量范数） | 「SPD+顶点+守恒」但只有二阶 |
| Wu–Xu–Pan 2026 二次 FVEM（已有#8） | p=2 | ✅ 单元型 | 未主张 | ✅ | 半 | FVEM 有 Petrov–Galerkin 色彩；阶数低 |
| SBP（多维/单纯形/点云：Hicken et al. 2016/2025） | ✅ | ❌（节点/模板） | ✅（H≻0） | ✅（界面守恒） | ✅（能量估计） | 双曲/守恒律取向；扩散+多边形+仅单元未知不适用 |
| DVDM（Furihata–Matsuo 2011 及后续） | 高阶=时间高阶/歪对称差分 | ✅（网格点） | ❌（非 SPD 矩阵主张） | — | ✅（能量守恒/散逸） | 均匀网格演化方程；非多边形、无谱界认证 |

**结论：本轮检索未发现五项同时成立的公开格式**（检索覆盖 2020–2026 关键词组：arbitrary order mimetic / high order compatible / energy-stable FV / SBP polygonal / discrete variational derivative high order；但检索≠穷尽，措辞按「未发现」而非「不存在」）。2020–2026 的真实增量是：(i) DDR 族把任意阶+核刻画推到一般多面体（2021–2023）；(ii) 任意阶**保正**单元型 FV（Blanc et al. 2024）与对称强制顶点型二阶格式（Su–Wu 2024）分头补了两块拼图；(iii) SBP 走向非结构（单纯形、点云 2025）；(iv) MFD 侧出现自适应一致性（arXiv 2026 预印本）与非对称张量任意阶（2017）等边角扩展。**「高阶 + SPD + 仅单元/顶点未知 + 能量」的交叉点是空的（就本轮检索而言）。**

### 2.2 关键题录（§2）

| # | 题录 | 核实 |
|---|---|---|
| 12 | X. Blanc, F. Hermeline, E. Labourasse, J. Patela, "Arbitrary order positivity preserving finite-volume schemes for 2D elliptic problems", *J. Comput. Phys.* **518**, 113325 (2024), DOI 10.1016/j.jcp.2024.113325 | ✅（已有#7 账本已核） |
| 13 | S. Su, J. Wu, "A symmetric and coercive finite volume scheme preserving the discrete maximum principle for anisotropic diffusion equations on star-shaped polygonal meshes", *Appl. Numer. Math.* (2024), DOI 10.1016/j.apnum.2024.01.008 | ✅（x-mol 书目页 + Elsevier DOI） |
| 14 | X. Wu, Y. Xu, K. Pan, "A quadratic finite volume element method for anisotropic diffusion problems on polygonal meshes", *J. Comput. Phys.* **562**, 115009 (2026), DOI 10.1016/j.jcp.2026.115009 | ✅（已有#8 账本已核） |
| 15 | J. E. Hicken, D. C. Del Rey Fernández, D. W. Zingg, "Multidimensional summation-by-parts operators: general theory and application to simplex elements", *SIAM J. Sci. Comput.* **38**(4) (2016), DOI 10.1137/15M1038360 | ✅（SIAM 书目） |
| 16 | J. Hicken, G. Yan, S. Kaur, "Constructing stable, high-order finite-difference operators on point clouds over complex geometries", *J. Comput. Phys.* (2025), article 113940, DOI 10.1016/j.jcp.2025.113940 | ✅（ACM DL 书目） |
| 17 | M. Svärd, J. Nordström, "Review of summation-by-parts schemes for initial-boundary-value problems", *J. Comput. Phys.* **268**, 17–38 (2014) | ✅ 题录（zbMATH）；DOI ⬜ |
| 18 | D. Furihata, T. Matsuo, *Discrete Variational Derivative Method: A Structure-Preserving Numerical Method for PDEs*, CRC Press (2011) | ✅ 题录（zbMATH 书评） |
| 19 | N. Vohra, K. Lipnikov et al., "Second-order accurate structure-preserving scheme for solute transport on polygonal meshes", *Commun. Appl. Math. Comput.* **6**(3), 1600–1628 (2024) | 🔶（NSTL/万方书目；DOI ⬜） |
| 20 | "Adaptive Consistency for Mimetic Finite Differences", arXiv 2607.23568 (2026 预印本) | ⬜（仅 ar5iv 页面；作者/编号投稿前再核） |

### 2.3 对候选设计的三条启示（§2）

1. **把「仅单元/顶点未知 + k≥3 + SPD + 能量」这组判据写进论文引言当定位坐标**：表 2.1 就是卖点所在（Blanc 2024 有阶数没 SPD，Su–Wu 有 SPD 没阶数，MFD 全有但未知量不是纯单元/顶点）。注意措辞用「据我们所知 + 检索范围」，不要写「首个」。
2. **保正性/极值原理（Blanc、Su–wU 线）与能量 SPD 是两条不同的认证轴**——我们若只做能量轴，审稿人可能问 DMP；提前准备答案（SPD 格式一般不保正，二者取舍在文献里公认）或把 DMP 列为边界外。
3. **SBP 点云/单纯形（2016/2025）证明「高阶+非结构+能量稳定」已被 SBP 族占据**，与我们区分要落在「未知量类型（单元/顶点）+ 严格局部守恒的通量望远镜 + 规范唯一」，不要在「高阶能量稳定」层面声称空白。

---

## §3 新颖性边界：哪些已经被做掉了（诚实清单）

### 3.1 已被做掉的（不能作为新颖性主张）

1. **任意阶 + SPD + 局部守恒 + 多边形/多面体网格 + 收敛证明**：MFD 全家 2005–2017（Brezzi–Lipnikov–Shashkov 2005 → Beirão da Veiga–Lipnikov–Manzini 2011/2014 → Gyrya–Lipnikov 2017）。
2. **「梯度/散度 = 关于离散内积的互伴随对」= compatible/mimetic pair**：Brezzi–Buffa–Lipnikov 2009、Bochev–Hyman 2006、FEEC（AFW 2006/2010）。能量→通量=梯度→矩阵=Hessian 的代数骨架（刚度=Gᵀ(质量)G）在 MFD/DEC 中已成形。
3. **高阶核/良定性**：MFD 谱稳定性条件 + 核补稳定化（2014）；核/上同调刻画 + 离散 Poincaré（DDR 2023；FEEC 离散 Hodge 分解）。
4. **SBP 的高阶能量稳定性与非结构化扩展**：Svärd–Nordström 2014 综述、单纯形 SBP 2016、点云 SBP 2025。
5. **能量守恒/散逸的离散变分路线**：DVDM（Furihata–Matsuo 2011）——「能量→离散变分导数→格式」的口号他们已经喊过（但限均匀网格、演化方程、无 SPD 谱界）。
6. **Lean/Coq 认证数值格式的「口号层」已被占**：
   - Coq：Lax–Milgram 定理形式化（Boldo–Clément–Faissole–Martin–Mayero，2017）；Lagrange 有限元任意阶构造的详细证明规划（INRIA RR-9557, 2024）。
   - **Lean 4：Hefestus（Zenodo 24139361，2026-11-11）「LLM 提出 FD 格式、Lean 认证一致性 + von Neumann 稳定性（在运行参数处）」已经存在**——「Lean 机器认证数值格式稳定性」不能再当作无人区。
   - （另有一批 2026 年 Zenodo/HuggingFace 上的 "LeanFlow"/Navier–Stokes 认证预印本，多为非同行评审、含 sorry 链条，学术可信度低，不构成占位，但说明话题正在热。）
7. **「MFD 不是 Galerkin」的防火墙不绝对**：VEM 就是 MFD 的 Galerkin 重写（Shashkov 讲义明说 "since June 2012, VEM, a Galerkin reformulation of the MFD method"）。区分点必须放在**推导路径与自由度组织**（从能量泛函规范导出、仅单元/顶点未知、通量望远镜结构性守恒），不能放在「数学等价类上不属于 Galerkin」。

### 3.2 尚可主张的区分点（候选设计的立足处）

1. **规范构造性 / 零自由参数**：能量泛函唯一决定通量与 Hessian，无内积代表选择、无稳定化参数、无模板/范数选择（MFD 是参数族；SBP 需选 H 与模板；DVDM 需选分解）。若 k≥3 仍保持唯一确定，这是 MFD 族内没有的性质。
2. **机器认证的均匀谱界 + 核刻画**：MFD/SBP 的谱界全部是纸面证明，常数隐藏在形状正则性/网格假设里；Hefestus 只做（常系数 FD 的）von Neumann，不做空间算子谱界与核；Coq FEM 线做的是 Lax–Milgram 存在唯一性，不是具体格式矩阵的谱等价。**「0<c≤λ(A_h)≤C<∞ 与 h 无关 + ker = 分片常数」的 Lean 形式化，本轮检索未发现先例。**
3. **判据组合本身**：高阶 + 仅单元/顶点未知 + SPD + 严格局部守恒 + 非 Galerkin 推导的交叉点（§2 表）在公开文献中是空的。

### 3.3 关键题录（§3，形式化类）

| # | 题录 | 核实 |
|---|---|---|
| 21 | S. Boldo, F. Clément, F. Faissole, V. Martin, M. Mayero, "A Coq formal proof of the Lax–Milgram theorem" (2017; ~7000 行 Coq) | 🔶 题录（INRIA/HAL 多源）；venue 多为 Math. Comput. Sci. 11(1)，DOI ⬜ |
| 22 | M. Mayero et al., "Finite element method. Detailed proofs to be formalized in Coq", INRIA Research Report RR-9557 (2024), arXiv 2410.01538 | ✅（ar5iv 页面） |
| 23 | "Hefestus: Language Models Propose Finite-Difference Schemes and Lean Certifies Their Stability", Zenodo record 24139361 (2026-11-11) | ✅（Zenodo 页面；非期刊） |

### 3.4 对候选设计的三条启示（§3）

1. **论文定位的三根柱子按「规范构造性 / 均匀谱界+核刻画的机器认证 / 判据组合」立，且把「Lean 认证数值格式稳定性已被 Hefestus 占口号」写进相关工作**，把我们的认证精确化为「空间算子的网格无关谱界 + 核刻画」——这是与 Hefestus（时间推进 von Neumann）、Coq FEM（存在唯一性）都不重叠的层。
2. **认证对象优先选有限维、显式、可判定的**：Gram/Hessian 矩阵的谱等价与核（有理/区间算术可证），而不是连续函数空间不等式；均匀性（与 h、形状无关）是难点也是卖点——MFD 的 σ\*/σ\* 从未被机器验证过。
3. **提前准备「与 MFD/VEM 的关系」一节**：诚实写明骨架（伴随对、刚度=GᵀMG、核补稳定）与 MFD 同构，把差异钉在构造唯一性、未知量组织、守恒的结构化（通量望远镜）与机器认证；避免被审稿人一句「这就是 MFD 重发现」打死。

---

## 附：检索关键词与未尽事项

- 关键词组：arbitrary order mimetic / high-order face moments stabilization kernel / SBP energy stability Svärd Nordström / compatible FEEC Arnold Falk Winther / discrete exterior calculus Gram / high order structure-preserving FV polygonal 2022–2024 / discrete variational derivative high order / Lean Coq numerical scheme verification / SBP unstructured point cloud。
- 未尽事项（下一轮可做）：
  1. §1 表中 DOI ⬜ 与 🔶 项补核（Crossref 一次查询可批量解决）；
  2. 「Arbitrary-order **face** mimetic finite difference approximations」（Math. Comp. 系，约 2017）本轮未定位到确切题录，若存在即为 face-矩高阶 MFD 的又一必引；
  3. Blanc et al. 2024 的格式矩阵是否对称/SPD 需读原文确认（当前按「未主张」处理）；
  4. Hefestus 的具体认证范围（是否仅常系数、是否含多维）需读 Zenodo 全文后在相关工作里精确表述。
