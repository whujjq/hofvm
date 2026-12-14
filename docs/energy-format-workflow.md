# 能量格式多子代理验证工作流（energy-format）

> **定位**：把「构造高阶 SPD 能量格式 → 数值验证 ∥ Lean 形式化验证 → 失败则 Lean 证反 → 裁决迭代」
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
| **Constructor 构造者** | 产出 2–4 个**可证伪**候选能量形式，角度互异（如：环三角形高阶梯度能量 / 增广能量+静态凝聚 / mimetic 基能量） | `probe/energy/<id>/spec.md`（含脱离 Lean 的数学论证、预期失败模式、变异点） | 规则 1：先写数学论证再写形式化；每候选给可证伪陈述 |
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
  spec.md          # 构造者：能量公式、面基变量、四义务论证、可证伪陈述、变异点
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
0. **固定动作（用户指令 2026-12-14）**：每波验证完成后更新 `README.md` §8 战役日志（失败经验总结）
   并 commit；后续波次照此循环；
1. 抽查 verdict 与落盘证据是否一致（信任但要验证）；
2. 把账本行并入 `docs/numerical-experiments.md`、失败并入 `docs/FAILURES-hofvm.md`、
   定理状态并入 `docs/theorem-tree.md`（Judge 只产出行，不改正文）；
3. 触发 §8 上抛事件的裁决（改定义 = 数学规格审查）；
4. 决定下一轮：迭代候选 / 收编通过者入 `HOFVM/` / 停止。

**运行前置**：`lake build` 基线全绿；数值用 `~/miniconda3/envs/py312/bin/python`；
探针必须轻量（Mac 可跑的 2D 诊断级），重算力走 `ssh win`（AGENTS.md Tailscale 节）。
