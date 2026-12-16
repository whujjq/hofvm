# 代理交接（energy-format 新主线，2026-12-15 更新）

> 进门顺序：`AGENTS.md` → 本文 → `docs/energy-format-workflow.md` → `README.md` §1。
> 旧主线交接见 `docs/archive/agent-handoff-2026-12-14.md`（G1–G4，已封存）。

## 1. 方向切换的决策链（本次会话，按序）

1. 旧主线（内部矩 FVM + LS 恢复 + 罚 SIPG）结构性弱点确认：W1 恢复依赖、W3 非对称、
   W4 罚脆弱、W7 对偶被阻断（`docs/archive/hofvm2-design-study.md` §1）。
2. 用户要求 **SPD 或保正**；裁决：SPD 可走（DG/矩全局）或能量路线；**保正**与高阶原理性冲突
   （Godunov 障碍：线性+单调 ⟹ ≤1 阶），SPD ≠ 保正。
3. 用户以 `~/AI/SM-VFVM-cm/` 的能量→通量→Hessian FVM 为参照，并明确高阶须由更多真实解自由度承载，首选单元矩；RT 混合弱形式推导的方案仍可属于有限体积元法（FVE），不能因推导起点而排除。
4. 裁决：**高阶 + SPD + 面局部守恒 = 构造合理的能量/有限体积元算子**；真正卡人的是
   **P1 能量梯度=单值守恒面通量**（面基变量设计）与 **P2 核的均匀凸化**（谱界/OP-1 重影），
   SPD 本身最便宜。
5. 用户要求设计**多子代理可复用工作流**（构造 ∥ 数值验证 ∥ Lean 验证，失败 Lean 证反）——
   已交付 `docs/energy-format-workflow.md` + `scripts/workflows/energy-format.js`（语法通过，**未实跑**）。

## 2. 当前状态（2026-12-15 更新）

| 线 | 状态 |
|---|---|
| round 1 战役（`wf_c1d6b666f566`） | **已完成**：3/3 证伪（ring-hi1/aug-cond/mimetic-flux），各固化 Lean 反例定理；账本与历史 README campaign log 已入库（`e3614b4`/`a5a44aa`） |
| 能量格式堆 | **21 点位**：首批 10（hke/fe/aug/mim/seed 各 2）+ 第二批 8（mix/dual/lsf/cart 各 2）+ 反例修复 3（divmatch-rt/hdg-schur/wg-stab）；登记 `research/energy/candidates/REGISTRY.md` |
| 统一验证波（`wf_9d3cab7e7e5f`） | **丢失（从未产出）**：首批 10 候选目录仅 spec.md，零验证产物；判丢失不重跑（审计 W7 禁新波） |
| 修复件车道 | wg-stab **P1 证伪**；hdg-schur **字面 P1 证伪**；divmatch-rt 限域数值可复跑，抽象 Lean 内核有旧成功日志，但新 gate 超时、物理 RT 几何桥未形式化；完整审计见 `research/energy/divmatch-rt-closeout.md` |
| 喂料车道 | 已全部入库（`ace7906`）：OP-1 证伪（反例可复跑）/ SM-VFVM 配方 / MFD 调研 |
| 判前结论 | 残差能量与「F=∂E/∂u」结构性互斥（常数盲性）；矩全局=DG（构造级证明）；cell-moment hybrid FVE/HHO 是当前高可行基线方向，incidence-Gram 仍需先过精确荷载/边界可行性门 |
| M1 通用问题契约（2026-12-15 本轮） | **已锁定** `hofvm-problem-contract-v1`：`research/energy/problem-contract.md` + `py/fvm_research/contract.py`（manifest SHA-256 `832791217f…`）；3 网格族×5 层、4 制造解×4 边界（Dirichlet/Neumann/mixed_lr/mixed_bl）、DOF/阶/范数/求预定标全定；Neumann 弱形式符号 `-∫g_N v` 已修正并有恒等式测试；20 个 harness 测试 + 12 既有测试全绿（32 total） |
| M2 文献+资产审计（本轮） | **已完成**：`research/energy/literature/notes/{hho-fve,mfd,rt-divmatch}.md`（页码/公式/定理定位）；综合表见 `literature/README.md`。HHO：守恒只在解上、stabilization 形式非唯一、仅齐次 Dirichlet、无 dE/dy；MFD：D0 过、μ_E 自由/稳定假设、仅非齐次 Dirichlet、无凝聚/dE/dy；divmatch：**有界结构化**（非周期）全 Dirichlet 弱+齐次纯 Neumann、锁定 spec sha256 `c6de7013…` |
| 审计修正（本轮） | ① SM-VFVM 的 per-cell flux **不是**共享面单值通量（`smvfvm-recipe/face-flux-audit.md`：interior mismatch ~ flux scale，解上也如此；仅 vertex-balance/telescoping），route P1 3→1（31→25）；② divmatch 记录中「周期」措辞全部改为有界结构化，候选 spec 与 probe spec 同步为同一 hash；③ divmatch Lean 物理 RT1 桥因界面基数不匹配（7/9 通量、2 乘子行 vs 8/12、3/4）必须先换接口 |
| 标准 HHO 严格 P1 屏幕（本轮） | **E0 证否**：`probe/energy/hybrid-p1/`（精确 ℚ 两四边形 k=1 patch）标准 HHO 的 one-sided flux 离解不反号（witness `e[0]`: `S_K1=(6,0)`, `S_K2=(0,0)`），守恒/通量连续只是解上方程；face trace 梯度在解上=0 而 one-sided flux≠0；incidence-coupled face-difference 修改在 patch 上恢复 `r=D^T F` 恒等、W/H SPD/核=常数，但 W 非规范规则、荷载自伴配对与边界闭合未解。route 1 P1 3→1（46→40） |
| incidence-Gram 可行性屏幕（本轮） | **E0 不可行**：`probe/energy/r3g-salvage/`（精确 ℚ）dual-load 在 1D n=1 行一致但强制 `W[m2,m2]=0`（永不正定；Dirichlet `A_h` nullity 1），2D 单位正方形 P2 全 Dirichlet 不一致（rank 39/40，Farkas `y^TA=0`,`y^Tb=1/6`）。route 4 P2 1→0、P3 2→1、B 1→0（31→24），按 allocation rule 停止；唯一定义修复：去掉常矩坐标 + 2D 边界用面矩/精确边界泛函，再用最小 patch 重测 |

**固定仪式（每波验证完成后）**：README §11 campaign log 补经验 → 更新相关账本与路线评分 → commit。

## 2.1 工作区与历史

- 工作区已清理：旧方向彻底封存入 `docs/archive/`（含 paper 草稿、hofvm2 三方向、双审计）；
  /tmp 旧探针收编 `research/lean/probes-archive/`（6 件 G1–G4 原件）其余删除。
- 代码与账本原地保留：`HOFVM/` 63 模块（0 sorry）是能量路线素材；`py/cim_fvm` 作反面对照。
- 工作流就绪待跑：`SubagentWorkflow({name: 'energy-format', args: {round: 1, timestamp: '…'}})`。

## 3. 已知的坑与悬而未决

- **OP-1 三分定理已裁决（2026-12-14，`research/energy/op1-hunt/`，探针可复跑已验证）**：
  **反例成立，OP-1 为假**（含「一般网格」强版本）。1D：经典两点通量即 SPD+守恒+单元平均+
  P₂ 逐面精确反例；2D：非正交 quad 上 5×5 面 stencil 可行域非空且含 SPD 点（再现 ~1e-15），
  3×3 stencil 不可行（缺口 ~1e-4）。含义：**「仅单元平均 + SPD + 守恒 + P2 精确」不需加面/顶点未知**，
  省 DOF 能量路线活了。受限类不可能性仍在：纯两点（对角面跳跃）能量精确缺口 >0，须面-面交叉项。
  遗留：实例系数 → 局部几何规则化、条件数正则、一般多边形推广；反例的 Lean 形式化待排（WRONG 反例必须写进 Lean）。
- **SM-VFVM 是二阶**：高阶化是本战役的真增量；mimetic/MFD（`docs/fvm-literature-comparison.md`
  #4）是高阶 SPD 既有领地，新颖性必须在「认证/Lean 形式化」层辩护。
- **保正没做**：SPD ≠ M-矩阵；哪天需要非负性，叠非线性限制层（Blanc 2024 机制），与能量路线兼容。
- Lean 侧素材复用点：`EnergyGram.lean`（对称+正定模板）、`sipgA_symm`、平均保持重构、
  强制性区间结论；`theorem-tree.md` 当**资产台账**读，不再推进 G1–G4。

## 4. 当前裁决与下一步（2026-12-15；按最新用户目标更新）

> **2026-12-16 deliverable:** the comprehensive numerical-analysis-style scheme report is at
> `reports/hofvm-scheme-report-2026-12-16.pdf` (LaTeX source `reports/hofvm-scheme-report-2026-12-16.tex`
> with `horeport-{results,history,discussion}.tex`; extraction notes under `reports/paper-notes/`; Chinese version `reports/hofvm-scheme-report-2026-12-16-zh.pdf` with `hozh-{results,history,discussion}.tex`; parameter-free filtered Chinese report `reports/hofvm-scheme-report-paramfree-2026-12-16-zh.pdf` with `hopz-body.tex`).
> It catalogs every scheme, exact screen, baseline and archived historical method, and records the
> corrected route-score arithmetic (route 1 40/54, route 5 25/54, route 4 24/54).

`divmatch-rt` 是有限体积元（混合 RT）参考方法，不能仅因弱形式推导而排除；但当前互补能量梯度 `Wq=Bu` 不是物理面通量 q，`∇_u Ê=Bᵀq` 是胞残差，因此尚未满足面差变量的能量梯度契约。`r3t-1b-v2` 关闭为周期原型/Dirichlet 未达标路线（详见 `research/energy/r3t-1b-v2-closeout.md`）。

最新目标纠正：**高阶必须增加并实际使用解自由度，cell moments 是首要构造方向；不得把研究限定为周期或全 Dirichlet。** README 已按这一要求重写，工作路线按可行性先比较 cell+face moments 的 hybrid FVE/HHO 基线，再并行检验 incidence-coupled cell-moment energy，保留 RT/MFD 为高阶守恒参考。所有候选都要覆盖声明的 Dirichlet、Neumann、混合边界，并验证面局部守恒、SPD/核、高阶误差与无手调参数。具体验收标准和分阶段计划以根 `README.md` 为当前权威；`smvfvm-q3-patch-design.md` 降为 vertex-only 比较资产，不作为主线限制。

**本轮之后的唯一下一步（下个代理从这里开始）**：
> 本轮新增硬结论：标准 primal HHO **不满足严格离解 P1**（`probe/energy/hybrid-p1/`：one-sided flux
> 离解不反号；守恒/通量连续只对离散解成立），不能直接作为满足 P1 的候选；incidence-Gram 的
> dual-load salvage 在锁定定义下也已 E0 不可行（`probe/energy/r3g-salvage/`：1D 强制
> `W[m2,m2]=0` 永不正定，2D rank 39/40 Farkas）。因此下一步**先选一个能结构性命中 P1 的能量/通量
> 配对**，再锁 spec；不要先写一个标准 HHO 或旧 incidence-Gram 规格。
1. **候选项设计的硬前置（P0 之前）**：二选一并给精确 patch 证据：
   (a) **混合互补能量（shared face-flux moments + cell moment multipliers）**，如
   $E(q,m)=\tfrac12 q^\top W q - q^\top B m + l^\top m$（`divmatch-rt`/MFD 结构，参数无自由时
   $W=\int \Lambda^{-1}\varphi_i\cdot\varphi_j$）；在 M1 契约的三角形/非仿射四边形上用参考元
   Piola（或明确的多边形局部乘积 + 唯一几何规则）组装，先验证：对任意 DOF `r_cell=-B^T q+f` 单值、
   对称/PSD 约化算子、常数核、Dirichlet 强/弱与 Neumann 本质面矩/混合边界闭合、pure-Neumann
   兼容与 gauge；或
   (b) **修正后的 incidence-coupled face-difference 能量**（`z=[Dū;m]`）：先按
   `probe/energy/r3g-salvage/report.md` §9 做定义修复——矩坐标去掉常数方向（零均值/正交矩），
   2D 边界用面矩或精确边界泛函（不要 face-average 单值）——再在最小 1D/2D patch 上精确求解
   consistency+load，拿可行 rational witness + PD 证书，或 Farkas 证书；没有 witness 不再升 patch。
   注意两路都仍须处理：W 的**唯一几何/材料规则**（P4）与自伴荷载配对（`r3g` 旧死因）。
2. **spec 锁定后**：写 `research/energy/candidates/<id>/spec.md`（含 spec_id/version/SHA-256、
   M1 契约引用 `hofvm-problem-contract-v1` 与 manifest hash、DOF 计数/unisolvence、能量/通量/残差、
   load/boundary、参数清单、预测阶、可证伪断言、红变异、与 MFD/RT/HHO 的等价/新颖性风险），
   再开数值 ∥ Lean 双通道。
3. 实现窄 adapter（只做 `py/fvm_research` 的 `SchemeAdapter`；不复制测试套件），先过 P0 patch
   精确检查（DOF 计数/unisolvence/moment activity、局部平衡恒等式、能量-Hessian 等价、SPD/核、
   Neumann 兼容），再跑 5 层 × 2 网格族 × 边界类的收敛实验；所有记录带 contract_id、spec_hash。
4. 平行有界任务：divmatch 的物理 RT1 Lean 参考元桥（按 `literature/notes/rt-divmatch.md` §6
   步骤 2；先换接口：三角 8 通量 DOF/3 乘子行、矩形 12/4）可独立推进。

以下 2026-12-14 的 round-3/ cart-1 下一步记录保留为历史计划，不再视为最新快照。

## 4.1 历史计划（2026-12-14）

**（更新 18:5x）** round-3 构造简报已定：`research/energy/possible-energy-definitions.md`（能量定义菜单，
主推 incidence-coupled Gram 能量 z=[Dū;m]——r=D^TF̂ 为构造恒等）。开工前必须补两条：
①边界闭合+荷载泛函列为 spec 一等公民章节（wex-1/anq-1/cart-1 三案死因）；
②均匀稳定证书（广义特征值、h 一致）升为 P2 强制项；P3 拆三分（能量精确/残差平衡/通量精确-可选）。
等波 3（wf_5543abb6ee6f）收口后按此简报开 round 3。

**补齐 cart-1 的有限域闭合与荷载泛函**（`research/energy/candidates/cart-1/spec-canonical.md` §LOAD/§BOUNDARY）：
显式 Dirichlet 闭合 + 荷载构造，精确有理算术验证对称/核=常数/边界单侧项/多项式精确平衡，
变异可红。成功判据与细节见 `reports/energy-workflow-audit-2026-12-14.md` §6。

（历史：原下一步“定第一轮种子候选”已执行完毕；round 1 已收口，验证波 wf_9d3cab7e7e5f 判丢失，
修复件车道（divmatch-rt/hdg-schur/wg-stab）仍在跑——收口前不启新波/冒烟。）
