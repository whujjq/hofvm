> **SUPERSEDED（2026-12-15 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# HOFVM-2 设计研究（successor scheme 三方向）

> 目标：找出当前 HOFVM 的**真实弱点**，对标最近邻方法，评估三个后继方向并给出可证伪的
> 新颖性陈述。**Part IV / Phase 5 定位为独立设计分支**——不得扰动 HOFVM 证明主线（G1–G4）。
>
> 状态词汇沿用 `PROVED` / `CONDITIONAL` / `NUMERICAL EVIDENCE` / `CONJECTURE` / `REFUTED` / `NOT CHECKED`。
> 审计时间 2026-12-13，commit `bfe4f72`。
>
> **深度文献研究（2026-12-13，按研究协议 7 条执行）已落盘 `docs/hofvm2-research/`**（bibliography / comparison-matrix /
> evidence-table / theory-summary / open-problems / novelty-assessment / proposed-formulation）。
> **决定性结论见下方 §0**。

---

## 0. 决定性结论（深度文献研究，2026-12-13）

**HOFVM 的三成分模板「单元平均唯一全局未知 + 邻域 LS 局部多项式恢复 + 单值守恒面通量」已经被
Blanc–Hermeline–Labourasse–Patela 2024（JCP 518:113325）发表**——同样只用单元平均、同样
LS 拟合到 $(k+1)(k+2)$ 个邻居、同样对角尺度化、同样 $F_{i\ell}=-F_{j\ell}$ 守恒。**模板层新颖性
不成立**，HOFVM-2 必须在更窄处辩护。

Blanc 2024 留下的唯一空白 = **没有收敛定理、没有恢复采样的均匀谱界 $c_0I\le M^\top WM\le C_0I$、
没有认证（certification）**——这正是 HOFVM 自身 A3 假设卡住的墙。

**推荐方向 = C（认证自适应平均保持恢复）**，占用 Blanc 留白的空白：把 A3 从「数值假设」变
「已证定理」，使单元平均模板**首次可证**收敛。可证伪陈述：

> 在形状正则多边形网格类（补丁半径 $\le R_0(k)$）上，存在确定性平均保持恢复，其采样矩阵满足
> $c_0I\le M^\top WM\le C_0I$（常数对 $h,K$、补丁几何一致），使单元平均 FV 在破碎能量范数
> 可证 $O(h^k)$。证伪 = 显式有界半径补丁上 $\sigma_{\min}(M^\top WM)\to0$，或证 $k\ge3$
> 无有界补丁恢复能均匀良态。

**关键待决 = OP-1 三分定理**（`docs/hofvm2-research/open-problems.md`）：

> 「线性、对称正定、严格局部守恒、全局未知仅为单元平均、stencil 半径 $h$-无关」的格式**不能**
> 精确再现 $P_2$（一致性阶 ≤1）。

这是民间认知（对称+守恒 ⇒ 加面/顶点未知 HHO/MFD/HDG；仅单元平均+守恒 ⇒ 非对称 Blanc/Breil–Maire/MPFA/DDFV），
但**不是已发表定理**。它决定「对称后继是否可能」：若为真，A 方向塌缩为一条好的负定理 + B；
若为假，A 才是真格式。**先花一周找反例（1D/2D，便宜且决定性）。**

**一句话推荐**：后继新颖性 = **Direction C**（认证均匀良态平均保持恢复 ⇒ 首个可证的单元平均
高阶 FVM），同时先结 OP-1 三分定理以决定对称后继是否可能。诚实定位：C 只移除 W1/W2/W9
的锋刃，**不移除** W3（非对称）/W4（强制区间）/W7（L² 被阻断）——表述为「单元平均模板终于
可证」，不是「新方法族」。

---

## 1. 真实弱点（逐一核对，非臆测）

| # | 弱点 | 状态 | 证据 |
|---|---|---|---|
| W1 | 恢复依赖：高阶矩由邻域 LS 拟合，精度/稳定依赖补丁 unisolvency 与条件数 | `PROVED`（机制）/ `NUMERICAL EVIDENCE`（条件数） | `Recovery` SVD+pinv；尺度化基把 Kershaw n=128 σmin 1.19e-8→2.108e-4 |
| W2 | 补丁增长：P3 需 ≥2 圈（1 圈 β 快速衰减） | `NUMERICAL EVIDENCE` | `p3tri_rings.csv`：2/3 圈修复 β 且保 ~4 阶 |
| W3 | 消元算子非对称，稳定靠 inf-sup，对罚敏感 | `PROVED`（非正规） | `operator_diagnostics.csv`：非正规缺陷非零、σmin 随细化下降 |
| W4 | 罚脆弱：强制仅区间 [0.62,10]；大 η 不单调改善 | `NUMERICAL EVIDENCE` | `small-eta-coercivity.md`（下阈 0.62、上阈 10） |
| W5 | 范数不匹配：能量范数与 $L^2$/平均范数无等价 | `PROVED`（反例） | `NormBridge.no_l2_energyNorm_equivalence`（常数场） |
| W6 | 求积/算子不匹配：paper 精确积分 vs Python 3 点 Gauss vs Lean 中点 | `PROVED` | 本文 operator-equivalence-audit §3 |
| W7 | 对偶受限：单元平均测试阻断 Aubin–Nitsche，$L^2$ 止于 $O(h^k)$ | `PROVED` | paper rem:scope；实测 P2 $L^2\approx2$ |
| W8 | 变/间断系数：单一多项式拟合跨界面不感知 | `CONJECTURE`（paper rem:discontinuous 已标注，未证） | 恢复不 interface-aware |
| W9 | 几何限制：unisolvency/稳定性需补丁直径/圈数假设 | `NUMERICAL EVIDENCE` | A2（mesh）+ A3（recovery 谱界）假设 |
| W10 | 实现成本：高阶恢复 + 反复分解的代价/条件敏感性 | `NOT CHECKED` | 无代价对照实验 |

**小结**：W1/W3/W6/W7 是本格式的**结构性弱点**（由「单元平均唯一全局未知 + LS 恢复 + SIPG」
三者绑定产生），是后继方向必须正面移除的对象；W4/W5 是稳定性的派生症状；W2/W9 是几何/补丁
代价；W8/W10 是待验证的扩展/成本缺口。

---

## 2. 对标最近邻方法族

| 族 | 全局未知 | 局部重构 | 守恒 | 稳定性机制 | 收敛/网格 | 最相关文献 |
|---|---|---|---|---|---|---|
| 高阶 FVM（椭圆） | 单元平均 | 局部多项式恢复（LS/Taylor） | 单值面通量 | 强制/inf-sup | $O(h^k)$，多边形 | Chen 2010 SINUM（需核实） |
| HHO | 单元平均+面矩（hybrid） | 局部变分重构（可消除） | 单值面通量（静态凝聚） | 强制（能量内积） | 任意多边形，健壮 | Di Pietro–Ern 2015 C. R. |
| HDG | 面迹（hybrid） | 局部求解 | 单值面通量 | 强制 + 静态凝聚 | 多边形，$\Lambda$ 变系数 | Sevilla–Giacomini–Huerta 2018 IJNME（FCFV） |
| FCFV | 面值 + 单元平均 | 常数/线性重建 | 面单值 | 最小化/加权 LS | 低阶健壮 | 同上 |
| MFD | 面通量+单元平均 | 无（直接通量） | 面单值（$H(\mathrm{div})$ 一致） | 强制/正性 | 任意多边形，各向异性 | Beirão da Veiga–Lipnikov–Manzini 2011 SINUM |
| FVEM | 顶点值 | 线性/二次有限元 | 弱 | 强制 | 网格 | Wu–Xu–Pan 2026 JCP 562:115009（已核实，见 `fvm-literature-comparison.md`） |
| 通量均衡（$H(\mathrm{div})$） | 面矩 + 单元矩 | RT/BDM | 精确（散度定理） | 强制 | 任意多边形 | 见 MFD/混合 |

**与 HOFVM 的本质差别**：HOFVM 的全局未知**只有单元平均**（最省），把高阶信息全压进
「LS 恢复」，这正是 W1/W3/W7 的根源。HHO/HDG/FCFV/MFD 用**少量面未知**换掉恢复依赖与
非对称算子（W1/W3），代价是更多全局 DOF。

---

## 3. 三方向评估

### A — 对称能量型单元中心 FVM（保持「仅单元平均」）

$a_h(u_h,v_h)=\sum_K(\Lambda\nabla R_hu_h,\nabla R_hv_h)_K+s_h$，目标 $A_h=R_h^\top K_h R_h+S_h$
结构对称正定。

- **优点**：对称强制 → 无需 inf-sup（移除 W3/W4）；能量结构天然控制重构场。
- **代价/风险**：①`R_h` 的核（恢复的零空间）需 $s_h$ 稳定 → 又回到「恢复稳定」问题（W1 未移除）；
  ②**关键义务**：对称能量矩阵**不自动**给出单元平均口径的局部单值守恒面通量——
  `A=RᵀKR+S` 的对称性 ≠ 原控制体上的局部守恒。若面通量需更宽 stencil 或对偶网格，须明确定义。
- **新颖性**：可能接近「有限体积元/能量有限体积」与 Chen 2010；需与 Chen 高阶 FVM 精确区分。

### B — 混合通量均衡矩 FVM（少量面未知 + RT/BDM）

$\nabla\cdot q_K=\Pi_K f$，$q_K\cdot n_K+q_L\cdot n_L=0$（迹空间），静态凝聚消内部矩。

- **优点**：守恒是散度定理的**定理**（W6/W7 的部分根因消失）；强制能量内积（W3 消失）；
  对任意多边形/变系数健壮（W8/W9 有成熟理论）。
- **代价/风险**：面未知增加 DOF；与 HHO/HDG/FCFV 高度重叠——**新颖性最难辩护**，最小面矩集
  与 HHO 的面矩几乎同构。
- **研究问题**：最小面矩集满足高阶一致 + 均匀稳定 + 精确局部守恒 = 与 HHO 的已知下界比较。

### C — 自适应多项式恢复 FVM（保留现状，升级恢复）

QR/SVD + 无量纲尺度化 + 约束平均保持 + 自适应补丁（认证 unisolvency/条件）+ 各向异性/界面感知权重。

- **优点**：最小改动；直接攻击 W1/W2/W9（恢复依赖/补丁增长/几何）。
- **代价/风险**：不解决 W3/W7（非对称算子、对偶受限仍在）；「小 LS 残差 ≠ 稳定证明」——需
  多项式再现 + **网格均匀稳定估计**的硬证明；自适应补丁规则能否确定化并 Lean 可验是关键。
- **研究问题**：自适应平均保持恢复能否在有界补丁半径 + 显式网格类上达成均匀逼近与稳定。

### 评分（1–5，越高越好，证据驱动）

| 准则 | A | B | C |
|---|---|---|---|
| 严格局部守恒 | 2（需另证） | 5 | 4（继承） |
| 对称/稳健稳定性 | 5（对称） | 5（强制） | 2（仍非对称） |
| 多项式一致 + 收敛阶 | 4 | 5 | 3 |
| 畸变/各向异性网格健壮 | 3 | 5 | 3 |
| 变/间断系数健壮 | 2 | 5 | 2 |
| 全局未知最少 | 5 | 3 | 5 |
| 有界 stencil / 低通信 | 4 | 3 | 4 |
| 条件数/求解性能 | 3 | 4 | 2 |
| 可实现/可形式化 | 4 | 4 | 4 |
| 与现有文献的区分度 | 3 | **1** | 3 |

---

## 4. 新颖性判定与建议（深度研究后更新，2026-12-13）

**模板已被人占**：Blanc et al. 2024 已发表「单元平均唯一未知 + LS 恢复 + 单值守恒通量」，故
模板层无新颖性。三方向的最终裁决（详见 `docs/hofvm2-research/novelty-assessment.md`）：

- **A（对称能量单元中心）**：受 **OP-1 三分定理** 门控——若为真，A 不可能（其建设性后继塌缩为
  B）；若为假，A 是真格式。**先结 OP-1**（找反例），再决定 A 是否值得做。
- **B（混合通量均衡矩）**：**不新颖**（= 重标号 HHO）；唯一窗口 OP-4（证严格更少面矩集），
  否则弃作新颖主张，仅作 OP-1 为真时的兜底。
- **C（认证自适应恢复）**：**唯一可辩护的新颖性**——占用 Blanc 2024 留白（无定理、无谱界、无认证），
  机制（认证均匀良态平均保持恢复）是 Blanc（启发式 LS）与 Wu–Xu–Pan（富试空间）都未用的。

**推荐：Direction C**，可证伪陈述见 §0。共同纪律：①先结 OP-1（便宜、决定性）；②先构造局部 P2
原型、证守恒+稳定、再与最近邻比较；③新颖性必须是可证伪陈述，不是「更好更稳健的高阶 FVM」。

---

## 5. 文献核实状态（2026-12-13 已联网逐条核实 + 深度研究）

全部 8 篇 DOI 均解析为真实、正确归属的论文；完整题录与方法摘要见
`docs/fvm-literature-comparison.md`。要点：

- **#8「Wu–Xu–Pan 2026」真实**（JCP 562:115009，DOI 10.1016/j.jcp.2026.115009 已在 Crossref/dblp/
  ScienceDirect），此前「2026 DOI 可疑」的顾虑不成立，**勿删**。
- #6 Wu–Gao–Dai、#7 Blanc et al. 的短标题为转述，已换完整标题；#7 范围是 2D 椭圆、作者姓 Patela。
- 缺卷页已补（Chen 47(6)；Di Pietro–Ern 353(1)；Sevilla et al. 115(8)）。
- 机制为何产生各性质的数学解释，已由 `docs/hofvm2-research/theory-summary.md` 与
  `comparison-matrix.md`（11 维矩阵）覆盖；#8「放松测试空间去除网格形状约束」机制与
  Direction C（认证恢复）的区分见 `novelty-assessment.md`。
