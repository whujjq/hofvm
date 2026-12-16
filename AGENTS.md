# HOFVM 项目代理纪律（AGENTS.md）

> 进门顺序：本文件 → `docs/agent-handoff.md`（上一代理交接）→ `docs/energy-format-workflow.md`（新主线工作流）
> → `docs/theorem-tree.md`（Lean 资产台账）→ `docs/assumption-ledger.md`（假设/binder 账本）→ `docs/FAILURES-hofvm.md`（失败账本）。
> 验证工具链见 `docs/pi-lean-workflow.md`。旧方向文档一律在 `docs/archive/`（索引：`docs/archive/README.md`）。

## 0. 一句话主线

**高阶保守 SPD FVM/FVE 战役**：高阶必须使用真实新增解自由度或声明的高阶机制（**cell moments 是选项而非必选**）；核心指标是声明的局部守恒口径（cell-centered 或 dual-cell/vertex-centered）、SPD/核与有解易解；**P4 零调优参数是硬红线**；**LP 是充分性诊断/工具，不是收敛阶证明的硬前提**，优先直接从实际离散定义证明稳定性 + 逼近性 + 一致性/误差方程。比较 hybrid HHO/FVE、mixed RT/FVE、MFD 与能量梯度路线；不得预设 periodic、vertex-only 或某一种弱形式为目标限制。
过 P1–P4 义务（面局部守恒/核与严格凸/高阶一致/无手调参数），覆盖声明的 Dirichlet、Neumann、混合边界，并以 `energy-format` 子代理工作流驱动「规格锁 →（数值 ∥ Lean）验证 → 失败证反 → 裁决」（见 `docs/energy-format-workflow.md`）。
前一主线（LS 恢复 + 罚 SIPG 的 G1–G4 卸 binder）**已彻底封存** `docs/archive/`，不再推进。
**每波验证完成后固定动作（用户指令 2026-12-14）**：README §11 campaign log 补经验 → 更新相关账本与路线评分 → commit。

## 1. Lean 证明工程协议（核心，与 `~/.pi/agent/skills/hofvm-lean-proof/SKILL.md` 同步）

**目标不是让 Lean 编译通过，而是把对应真实数值格式的数学定理形式化。**
证明策略管理（而非语法）是主要失败源：同目标反复试策略、漏掉缺失引理、
假设洗白、改定义顺手改了数值格式、证弱命题当完成、缺分解而在死目标上耗几百轮。

**规则 1 · 先理解再证明**：读全定理陈述 → 读定义 → 读上游引理 → 写出当前目标的数学含义
→ **脱离 Lean 写出数学论证**，然后才动手。禁止随机策略试探。

**规则 2 · 先搜索再证明**：`exact?`/`apply?`/`rw?`/`simp?`（建议必须显式写入最终证明）
→ Loogle（按类型搜，loogle.lean-lang.org）→ LeanSearch / LeanExplore（自然语言）
→ 核对候选引理的类型。不无故重证已有数学。

**规则 3 · 失败必分类**（分类后才许换策略）：
**A 数学障碍**（命题假/假设不足）· **B 形式化障碍**（数学对但接口难表达）
· **C 证明工程障碍**（定理在，策略无效）· **D 缺库引理** · **E elaboration/计算极限**。

**规则 4 · 反停滞**（工程阈值，防"重复活动≠进展"）：

| 情形 | 必须动作 |
|---|---|
| 同一错误 3 次 | 停下精读 goal + context |
| 同一数学论证试了 2 次 | 换证明策略 |
| 5 次不成功 | 产出结构化 blocker 报告（§3 快照模板） |
| 10 次不成功 | **停止自主重试**，请求独立审查/用户裁决 |
| 为简化证明改了定义 | 触发数学规格审查 |
| 引入新假设 | 核查其严格弱于待证结论 |
| 证弱命题成功 | 原定理标记**未解决** |

**规则 5 · 保全定理完整性**（禁令）：不加等价于结论的假设；不把一致常数换成 h 依赖常数
（`C_h ≥ C > 0` 必须有网格无关下界）；不把范数偷换成半范数（须显式范数等价证明）；
不为简化证明改离散算子（算子定义唯一权威）；不悄悄降正则性；不用条件版顶替原定理；
最终证明禁 `sorry`/`admit`/自定义 `axiom`。每条新假设必须记录并论证。

**规则 6 · 依赖 DAG**：定理依赖图无环；每节点记陈述/数学解释/假设/上游/状态/反例/数值对应物。
逻辑陷阱必查（前五条 = 收敛相关改动的强制审查项）：假设洗白 · 循环依赖 · 范数偷换 ·
算子偷换 · 网格依赖常数 · 隐含正则性 · 定理弱化 · 数值到解析的跳跃。

**规则 7 · 交接**：证不出时必须给：源码位置 · 精确 goal+context · 相关定义 · 尝试过的数学推导 ·
历次策略与报错 · 各自失败原因 · 是否认为命题为真 · **最小缺失引理** · 至少一条实质不同的备选策略。
"上个代理没证完"式交接无效；接收方不得无新理由重复旧路。落盘 `research/lean/agent_handoffs/`。

**规则 8 · 验证**：改完必跑 `python3 scripts/lean_verify.py check <file>`（单文件），
里程碑跑 `gate`（lake build + 全量 axiom/占位/binder/树同步审计）；新定理必跑 `mutate` 变异测试
确认可红；**核对定理陈述 diff 未被改动**；`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。

**规则 9 · 独立审查**：闭合重要收敛定理前，换一个代理独立重建数学论证（不是看编译过不过）：
陈述 · 假设 · 估计的是哪个范数 · 常数一致性 · 与数值实现的算子等价 · 依赖环 · 反例。

## 2. 证明记忆（防子代理重复发现同一失败）

| 文件 | 用途 | 权威性 |
|---|---|---|
| `research/lean/proof_attempts.jsonl` | 每次失败一行（schema 见 `research/lean/README.md`）；**开跑前先 grep 同类 goal/策略** | 唯一机器可读尝试账本 |
| `research/lean/agent_handoffs/` | 结构化交接（规则 7 九项） | 唯一交接落盘处 |
| `docs/FAILURES-hofvm.md` | 失败账本（一次尝试一行，含 WRONG 反例必须写进 Lean） | 汇总账本，倒序 |
| `docs/theorem-tree.md` | 定理依赖树/状态 | 唯一定理状态源 |
| `docs/assumption-ledger.md` | 假设/binder 账本 | 唯一假设源 |

## 3. 快照模板（硬证明/blocker 必填）

```text
THEOREM:              <name>
CURRENT GOAL:         <精确 Lean goal>
LOCAL CONTEXT:        <相关假设>
MATHEMATICAL MEANING: <数学含义>
PREVIOUS ATTEMPTS:    <策略/引理 → 报错 → 失败原因>
CURRENT BLOCKER:      <A / B / C / D / E>
NEXT ATTEMPT:         <实质不同的策略>
SUCCESS CRITERION:    <必须编译通过的确切定理>
```

## 4. 工具层（按需调用，勿当入口）

`lean-proof`（官方：一步一步、错误优先、先攻最难）· `lean-formalization`（AI4Math：形式化/修复
循环 + 最小失败交接）· `lean-setup`（AI4Math：workspace 就绪检查）· `lean-mwe`/`lean-bisect`（工具链
排障）· `mathlib-build`。定理搜索：Loogle / LeanSearch / LeanExplore（见规则 2）。
Pantograph、LeanDojo v2 **未装**，需要时再装（见技能文件末节）。
