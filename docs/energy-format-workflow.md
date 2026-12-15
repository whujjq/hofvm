# 能量格式多子代理验证工作流（energy-format）

> **定位**：把「构造高阶、增加真实解 DOF 的 FVM/FVE → 数值验证 ∥ Lean 形式化验证 → 失败则证反 → 裁决迭代」
> 做成**可复用的多子代理流水线**。工作流脚本：`.pi/workflows/energy-format.js`（SubagentWorkflow）。
> **纪律来源**：`AGENTS.md` §0 门禁八步 + §1 Lean 证明工程协议（规则 1–9）+ `research/lean/` 证明记忆。
> 本文件只描述编排；数学目标背景见本文 §2 引用的规格文档。

---

## 1. 什么时候用

- 新一轮「能量格式构造」战役开跑（一个 round = 一批候选 × 双通道验证）；
- 手上有 1–3 个能量形式候选，想并行拿到「数值阶 + Lean 证明/反例」双裁决；
- 某候选被证伪后需要把反例固化为 Lean 回归件。

**不用于**：主线 G1–G4 收敛阶梯的既有证明（那是单代理门禁工作）；纯文档/纯数值小探针。

## 2. 两条裁决轴：方法是否成立，与是否达到项目目标

### 2.0 新增前置门：规格锁（P0）

P1–P4 之前先锁定一个**可执行的离散方法规格**，否则两个验证通道可能验证不同对象。
每个候选 `spec.md` 顶部写 `spec_id`、版本、适用网格/系数/边界、自由度向量、重构映射、能量（含线性荷载项）、
由梯度导出的残差/面通量、求积规则，以及待证与已证事项。给规格文件计算 SHA-256；数值报告、Lean 报告、裁决
都记录同一个 hash。规格改变即升版本并使依赖该规格的旧 verdict 失效。缺少任一字段时只做设计审查，不进入并行验证。

P0 的核心检查不是“公式看起来完整”，而是能对一个有限 patch 直接组装出唯一矩阵和边界/荷载向量，
并从同一自由度数据分别得到数值程序与 Lean 定义。P1–P4 的结论必须注明覆盖域：有限实例、指定网格族，或一般定理。

### 2.1 证据等级（禁止跨级推断）

| 等级 | 可支持的结论 | 不能单独支持 |
|---|---|---|
| E0 精确代数/最小反例 | 局部恒等式、特定命题的反例 | 渐近阶、一般网格稳定性 |
| E1 网格数值族 | 指定实现/网格族上的经验阶与谱诊断 | 一般收敛定理、网格无关下界 |
| E2 离散定理 | 守恒、核、复现、范数一致性等已证明性质 | 未建立的误差估计或新颖性 |
| E3 收敛定理/文献比较 | 明确假设下的阶数结论；与已知方法的差异 | 超出假设域的推广 |

每条 verdict 带 `evidence_level`、规格 hash、适用域和未覆盖义务。数值通过与 Lean 定理通过不可合并成“格式通过”；
最终完成至少要求 P0 锁定、P1/P2 的离散证明、P3 的误差估计及独立文献新颖性审查。

**裁决不得把“不是目标格式”写成“不是合法格式”。** 每个规格分别报告：

1. `schemeStatus`：`usable-in-scope`（定义完整、实际离散问题在声明域内可解、守恒与稳定性得到匹配证据）、
   `conditional`（结论依赖明确列出的未证 binder/假设）、`invalid`（规格自身的核心守恒/正定/可解性主张被反例推翻）、
   `open`（证据不足）。必须附证据等级和域；单一有限 patch 只能得到 patch 级结论，不能宣布网格族可用。
2. `targetStatus`：`met`、`limited`、`not-met`、`open`，分别说明高阶、零自由参数、Lean 认证、新颖性哪些达成。一个 `usable-in-scope` 方案可以是 `limited`，例如二阶或需要有证明依据的稳定参数；它是有效基线/受限方案，但不能冒充项目目标已完成。

证据范围必须与 `schemeStatus` 同粒度：E0 只可称“此 patch 上可用/正定”，E1 可称“指定实现和网格族上数值可用”，E2 才支持一般离散定理。不得仅凭一个小 patch 把候选升级成整个网格族的有效方案。

只有**核心方法性质**（能量/算子定义一致、指定未知量系统可解、要求的守恒方式、支撑求解的稳定性）被证伪，才把该规格判为 `invalid/refuted`。若失败的是更高的精度层级、物理通量精确度或 P4 零参数目标，应记录该层级失败，并询问同一结构能否降阶或缩窄域；任何降级都建新 `spec_id`，旧规格的反例仍保留。不得为提高“通过率”而把错误核心性质改写成目标缺口。

| 门 | 内容 | 红灯断言（可变红的形态） | 验证通道 |
|---|---|---|---|
| **P1 面局部守恒** | 残差可写成 $r=D_h^T\widehat F$，每个共享面只有一个定向通量，两胞反号；边界单侧项明确 | 对全自由度恒等式验证，不只在解上或特定多项式上验反号；核对 cell-mean balance | 数值符号 + Lean 恒等式 |
| **P2 核/严格凸** | $E$ 凸 + $\ker$ 恰为常数（或稳定项填核后）；常数对 $h$ 一致 | 最小特征值 $\lambda_{\min}>0$（除常数模）；核模搜索（棋盘模）必须报红或被稳定项填掉 | 数值谱 + Lean 条件正定 |
| **P3 精度（分项报告）** | 重构复现、离散能量精确、单元残差精确、物理面通量精确、荷载/边界、误差阶分别列项。高阶 FVM 的硬判据是已证明的 cell-balance consistency + 稳定性足以推出所宣称的解误差阶；物理面通量精确是独立指标，除非规格明确把它列为必要目标 | 逐个多项式基函数报告误差；制造解分范数/网格族；经验斜率只记 E1，不等于收敛定理 | 数值诊断 + Lean 离散定理 + 误差分析 |
| **P4 无手调参数** | 能量里没有 η 之类旋钮；定标只来自几何与 $\Lambda$ | `grep` 候选 spec 中的手调参数清单为空，或全部有几何定标依据 | 构造者自检 + 裁决复核 |

SM-VFVM 基线（`~/AI/SM-VFVM-cm`）四门全过，是候选的对照组；HOFVM 现状（LS 闭合 + 罚 SIPG）P1/P2 不过，是反面对照。

## 3. 角色（5 个子代理，各管一个证据面）

| 角色 | 职责 | 产出（落盘，不信 harness 返回值） | 关键纪律 |
|---|---|---|---|
| **Constructor 构造者** | 产出 1 个完整且可证伪的路线候选；首轮路线优先 hybrid cell+face moments 与 incidence-coupled cell-moment Gram，RT/MFD 先作为复现/对照路线 | `research/energy/candidates/<id>/spec.md`（含真实 cell/face DOF 计数、载荷/边界、脱离 Lean 的数学论证、失败模式） | 规则 1：先写数学论证再写形式化；cell moments 必须真实进入方程或能量；每候选给可证伪陈述 |
| **NumericalVerifier 数值验证** | 按规格逐项测核心可用性、精度层级和目标差距；先便宜的精确检查，最后才跑收敛阶 | `probe/energy/<id>/probe.py` + `verdict-num.json` + CSV/日志 | 先在**故意改坏的变体**上见红；一次只动一个变量；物理通量阶与 cell residual 阶分开记 |
| **LeanVerifier 形式化验证** | 形式化核心守恒、核/稳定性、所声称精度层级；未证明项明确留 binder/开放，不以强假设充 pass | `probe/energy/<id>/probe.lean` + `verdict-lean.json`（含 A–E 失败分类） | 规则 2 先搜索（`exact?`/Loogle）；规则 4 反停滞；规则 5 不洗白假设 |
| **Refuter 证反者** | 核心方法主张被反例击中时，构造最小反例并尽可能在 Lean 证否；精度目标未达则给出可验证的降阶/限域版本建议 | `probe/energy/<id>/refute.lean` + `verdict-refute.json` 或 salvage 报告 | 反例必须机器可查；降低目标须升新规格版本，不抹除原规格反例 |
| **Judge 裁决者** | 从磁盘读全部 verdict JSON，分开裁决 `scheme_status` 与 `target_status`；可用的低阶/限域方案不因未达项目目标而被判非法 | `probe/energy/<id>/report.md` + 账本行（主代理审后并入 docs） | 只读磁盘证据；每候选给「唯一下一步」；不直接改 docs 正文 |

## 4. 流水线（per-candidate pipeline + 末端裁决）

```
Construct ──► P0 spec lock ──► cheap exact checks / equivalence screen
                                      │
                                      ▼
               Numerical ∥ Lean ──► Judge: scheme validity × target attainment
                    │                           ├─ usable + target met
                    └─ core counterexample ─► Refuter
                                                ├─ usable in scope, target limited
                                                ├─ invalid core claim
                                                └─ open / conditional
                                              │
                                       Judge（跨候选合并裁决）
```

- **规格锁后双通道并行**是本工作流的核心加速：数值阶结论与形式化结论互不等待；
- pipeline 不设阶段屏障（候选 A 在证反时候选 B 可能还在跑 Lean）；
- 仅 Judge 处设屏障——它需要**全部候选**的裁决做横向比较与账本收口。
- **并发预算（W5）**：候选按批 2–3 个进 pipeline（`argsIn.batchSize`）；批内双通道并行，不洪泛工作区。
- **共享写序列化（W6）**：各代理只写 `probe/energy/<id>/` 本地文件（含 `proof_attempts.local.jsonl`）；
  Judge 聚合输出 `proofAttemptsRows`/账本行，**主代理单点合并**——禁止并行追加共享账本。

## 5. 文件契约（一切证据落盘）

```
probe/energy/<id>/
  spec.md          # 锁定规格镜像：cell/face/flux DOFs、能量/双线性型、load/boundary、通量和残差
                   # （格式堆约定：构造期写 research/energy/candidates/<id>/spec.md，验证波拷入本路径）
  probe.py         # 数值验证：红灯断言 + 变异先行 + 收敛阶
  probe.lean       # Lean 验证：核心方法性质与锁定的精度主张；binder 显式，禁 sorry
  refute.lean      # 证反者：¬P 反例定理（若有）
  verdict-num.json # 数值裁决（checks[]：name/redLight/result/value）
  verdict-lean.json# Lean 裁决（theorems[]：statement/status/failureClass A–E）
  verdict-refute.json
  report.md        # Judge：裁决表 + 账本行 + 唯一下一步
```

**verdict JSON 是唯一机器可读裁决通道**（教训：harness 返回值可能丢，findings 必须落盘）；
Judge 只认文件，不认转述。每个裁决同时填 `schemeStatus` 与 `targetStatus`，并带规格 hash、域和证据等级。

## 6. 红灯断言与变异纪律

1. 每条断言必须**一条命令可跑、能变红**；新断言先在故意改坏的变体上确认见红（如把守恒通量改单侧、把稳定项系数改 0）。
2. Lean 定理完成后 `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`；新定理做变异测试（改坏一个常数确认报红且指对位置）。
3. 数值收敛阶阈值**记账不裁剪**（如实记 1.85 就写 1.85）。
4. **失败也记账**：命题假/断言红 ⇒ 记 `docs/FAILURES-hofvm.md` 对应行 + `research/lean/proof_attempts.jsonl` 一行。

## 7. 失败路由：A–E 分类 → 证反

| 分类 | 含义 | 路由 |
|---|---|---|
| **A 数学障碍**（命题假/假设不足） | 锁定的核心候选性质不成立 | 核心方法主张由 Refuter 造反例（最小 patch + 显式数据，尽可能 Lean 证 `¬P`）；仅高阶精度/参数目标失败时先评估 salvage，并另立规格 |
| **B 形式化障碍** | 数学对接口难表达 | 换表述/换基再试一次，仍败 → blocker 快照 |
| **C 证明工程障碍** | 定理在、策略无效 | 规则 4 反停滞阈值（同错 3 次停、2 次同论证换策略、5 次出快照、10 次停） |
| **D 缺库引理** | Mathlib 缺件 | 记最小缺失引理，找替代路线或外置 |
| **E elaboration/计算极限** | 算不动 | 缩小实例/换 ℚ-ℝ 层，如实记 |

**证反也是成果**：`¬P` 定理 + 反例回归件直接入库（仓库文化：「WRONG 反例必须写进 Lean」），
并给构造者提供「候选为什么死」的精确信息，避免下一轮重复。

## 8. 反停滞与证明记忆衔接

- 开跑前 LeanVerifier 必须 `grep research/lean/proof_attempts.jsonl` 同类 goal/策略；
- 失败一次追加一行（schema 见 `research/lean/README.md`）；blocker 交接落 `research/lean/agent_handoffs/`（规则 7 九项）；
- 快照模板（硬证明必填）：THEOREM / CURRENT GOAL / LOCAL CONTEXT / MATHEMATICAL MEANING /
  PREVIOUS ATTEMPTS / CURRENT BLOCKER(A–E) / NEXT ATTEMPT / SUCCESS CRITERION；
- **触发数学规格审查**的两类事件上抛主代理：①为简化证明想改能量定义；②引入的新假设可能等价于结论。

## 9. 调用方式与主代理职责

> ⚠️ **W-11 教训（2026-12-14，两度实证）**：`name:` 调用的 `args` 会被静默丢弃（与载荷大小无关，
> 16KiB 与 2.5KB 都丢）。**传候选一律不用 args**，改用 `scriptPath` 调用内嵌候选常量的生成脚本。

```js
// 一轮新战役（构造者生成候选）：args 只传标量也可能丢，round/timestamp 写进生成脚本更稳：
SubagentWorkflow({ scriptPath: 'scripts/workflows/energy-wave-<name>.js' })

// 生成脚本（单源，不复制逻辑）：从 scripts/workflows/energy-format.js sed 替换 argsIn 行为字面量：
//   const argsIn = { round: 3, timestamp: '2026-12-14', batchSize: 2, candidates: [ {id, name, scope, falsifiable}, … ] }
//   生成后 `node --check` 过检，并拷贝到 .pi/workflows/。
// 候选详情（energy/fluxRule/mathSketch…）留在盘上 probe/energy/<id>/spec.md，args/内嵌只带 id/name/scope/falsifiable。

// 中断后续跑（缓存已跑前缀）：
SubagentWorkflow({ scriptPath: '.pi/workflows/energy-format.js', resumeFromRunId: 'wf_…' })
```

**主代理（人审）职责**——工作流产出后必须做：
0. **固定动作（用户指令 2026-12-14）**：每波验证完成后更新 `README.md` §11 campaign log（失败经验总结）
   并 commit；后续波次照此循环；
1. 抽查 verdict 与落盘证据是否一致（信任但要验证）；
2. 把账本行并入 `docs/numerical-experiments.md`、失败并入 `docs/FAILURES-hofvm.md`、
   定理状态并入 `docs/theorem-tree.md`（Judge 只产出行，不改正文）；
3. 触发 §8 上抛事件的裁决（改定义 = 数学规格审查）；
4. 决定下一轮：迭代候选 / 收编通过者入 `HOFVM/` / 停止。

**运行前置**：`lake build` 基线全绿；数值用 `~/miniconda3/envs/py312/bin/python`；
探针必须轻量（Mac 可跑的 2D 诊断级），重算力走 `ssh win`（AGENTS.md Tailscale 节）。

## 10. 研究型子代理编排（cell moments / HHO-FVE / MFD / RT）

本节把“并行研究”限定为**互不覆盖的证据任务**。主代理负责问题定义、规格锁、路线排序、公共账本和最终裁决；子代理不替代数学判断，也不直接改公共文档。

### 10.1 哪些任务可以并行

在最多 3 个 worker 同时运行（主代理占一个协作槽）的预算下，按下列阶段派工：

| 阶段 | 可并行任务 | 必须等待的依赖 |
|---|---|---|
| Literature sprint | HHO/FVE 论文萃取；高阶 MFD 萃取；RT/div-match FVE 资产审查 | 无；给所有人同一研究目标和不同指定文献 |
| Candidate design | Hybrid cell+face moment 能量构造；incidence-coupled cell-moment Gram 构造；第三 worker 做独立反例/可行性审查（仅针对已锁定旧 spec） | 两个新候选互不读取对方未锁定草稿；共享统一 PDE/网格/边界合同 |
| Candidate verification | NumericalVerifier；LeanVerifier；Refuter/数学审查者 | 必须先锁定 spec hash；每角色写独立文件，不并行编辑同一源码 |
| Integration | Judge 审证据，主代理合并路线评分和账本 | 所有指定 verdict 已落盘；Judge 只读，不修候选源码 |

并行选择规则：文献阅读、独立推导、不同候选的最小 patch 和锁定规格的数值/Lean 通道可以并行；改同一个定义、同一个证明文件、同一个共享账本不能并行。规格未锁时只允许设计审查，不允许数值与 Lean 对外报“格式通过”。

### 10.2 研究任务卡（每次委派必须完整填写）

```text
ROLE / WORKER:
RESEARCH QUESTION (one sentence):
WHY THIS TASK IS FEASIBLE NOW:
INPUTS (exact files, paper pages/theorems, spec_id+hash if applicable):
IN SCOPE:
OUT OF SCOPE:
OWNED OUTPUT PATH (worker-exclusive):
REQUIRED METHOD / CHECKS:
DELIVERABLES (files + exact tables/claims):
SUCCESS GATE:
STOP CONDITION (counterexample, infeasible system, missing source, retry limit):
KNOWN PRIOR ATTEMPTS TO READ FIRST:
REPORT FORMAT (finding, evidence, limitation, next action):
```

任务必须指向一个问题并给出可停止的出口门。禁止“研究 HHO”“证明稳定”这类无界任务；改写为“从指定论文提取局部未知量/双线性型/数值通量/边界条件并页码标注”或“在给定 patch 和 spec hash 上验证一个明确等式”。

### 10.3 角色专属交付格式

**文献审查者**输出 `research/energy/literature/notes/<family>.md`，逐篇记录 DOI/版本、页码/定理号、自由度表、局部矩阵/能量、通量定义、边界与载荷、网格/系数假设、稳定化尺度、可复现细节、对本项目契约的缺口。区分论文原文结论与审查者推断；不能只交摘要。

**构造者**只写自己的候选目录和版本化 `spec.md`。先给脱离 Lean 的数学推导和未知量计数，再给可执行局部公式、载荷配对、边界行、预期失败模式、至少一个可红变异。不能修改另一候选或 `README.md` / registry。

**数值验证者**只读锁定 spec，输出构造/装配代码、输入配置、原始 CSV/log、断言清单及 `verdict-num.json`。必须报告实际网格尺寸、DOF 数、积分规则、求解器残差、边界类别、所有相邻收敛率；不得在不升 spec 版本的情况下修公式。

**Lean 验证者**从真实装配定义开始，写清精确 goal/context 与数学含义；开跑先查 `research/lean/proof_attempts.jsonl` 和 handoff；输出单文件证明、验证命令、axiom/placeholder 审计、规格 hash 和 blocker 分类。Lean 模块必须写入独占分支/文件，不与另一个 verifier 共改。

**Refuter / 独立数学审查者**不重述实现者证明。独立从 PDE 与锁定定义重建：边界/载荷符号、自由度是否确定多项式、通量反号是恒等式还是仅解上成立、核、缩放常数、网格一致下界、静态凝聚算子等价。失败时给最小数值/有理反例或最小缺失引理。

**Judge**只读取锁定规格和落盘报告，分别判 `scheme_status`、`target_status`、证据等级、适用域，并以 README §3.1 规则更新方向总分。Judge 每条路线只给一个下一步，禁止把候选重写成更容易“通过”的方法。

### 10.4 写入隔离和合并顺序

1. 主代理建立 `research/energy/work/<wave-id>/`，为 worker 分配不同子目录/文件；记录 worker、任务卡、状态、spec hash 和时间。
2. 所有 worker 先读交接、失败记录、证明尝试账本和 candidate registry；有先前失败时必须说明本任务为何不是同一尝试。
3. Worker 可提交本地报告和独占候选文件；不得追加公共 JSONL、改 README/AGENTS、改 route assessment、移动历史证据或覆盖别人的输出。
4. 主代理在所有并行结果结束后检查文件 diff 和证据原件，再合并结论到路线评估、numerical ledger、failure ledger、theorem/assumption tree。
5. 规格变化由主代理升版本、重新计算 hash；任何旧验证结果都不能自动继承。验证者对新 hash 重跑受影响断言。
6. 重要定理需另一个未参与构造/证明的 reviewer 独立重建数学论证；只让第二代理看编译输出不算独立审查。

### 10.5 反重复和资源规则

- 文献审查按 DOI/arXiv id 去重；同一篇文章只保留一个 canonical note，其他路线链接它。
- 候选开始前查 `research/energy/candidates/REGISTRY.md`、`probe/energy/`、`docs/numerical-experiments.md`、`docs/FAILURES-hofvm.md` 和 Lean proof memory。
- 共用同一最小 patch、相同误差代码/网格时抽到公共 test harness；候选只实现 adapter，不复制整套测试。
- 同一数学论证两次无进展就换路线；失败阈值和 A–E blocker 依 AGENTS.md。缺资料应形成信息请求或 blocker，不用猜测补齐。
- 先分配便宜任务：秩/unisolvence、荷载 pairing、最小 patch、矩阵等价；通过后再分配长时间数值收敛、Lean 泛化或网格扩展任务。

## 11. Canonical workflow source and runner mirror

`scripts/workflows/` is the canonical, reviewable source for workflow scripts. `.pi/workflows/` contains byte-identical runner copies required by the local workflow runner. Edit the canonical file first, then synchronize the runner copy and compare hashes; do not independently edit both copies. Candidate-specific generators follow the same rule. The JavaScript workflow unit test in `scripts/workflows/energy-format.test.mjs` tests orchestration logic only; it is not a numerical-scheme or Lean verification result.
