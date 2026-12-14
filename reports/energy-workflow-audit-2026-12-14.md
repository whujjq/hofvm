# Energy-Form Route Audit — 2026-12-14

> 外部审查（GitHub main @ `c518858`）的本地核查与修复记录。执行者：本地验证负责人（接收代理）。
> **本文只记录实际运行过的检查与实际改动；未运行的一律标注。**

## 0. 工作状态（Part A 执行结果）

| 项 | 值 |
|---|---|
| 本地 HEAD | `c5188584e8c23ee99af9f46e24b92e4ee67b1ff0`（2026-12-14 "Rewrite README for external readers…"） |
| 分支 / worktree | `main` / 单 worktree `/Users/jage/AI/hofvm` |
| 工作树 | **脏**：`probe/energy/wg-stab/{findings.csv,report.md}` 修改、`probe/energy/hdg-schur/refute.lean` 未跟踪 —— 时间戳 13:28–13:35，**距审计时刻 2 分钟内仍有写入 ⇒ 存在未归属的活跃车道（修复件验证：divmatch-rt/hdg-schur/wg-stab）**。本审计未触碰这些文件。 |

### 验证波 `wf_9d3cab7e7e5f` 判定：**丢失（从未产出）**

- `bg_status` 返回 unknown；10 个候选目录 `probe/energy/{hke-1,…,seed-2}/` 除我方拷入的 `spec.md` 外**零产物**。
- ⇒ README §5 / agent-handoff §2 中"统一验证波在途"的表述**与磁盘不符，须更正**（见 §4 开放义务 O-1）。
- 按审查指令：**未启动重复波**；活跃修复车道未收尾前也不启动冒烟运行（W7）。

## 1. 候选状态（截至审计，以磁盘为准）

| 候选 | 状态 | 证据 |
|---|---|---|
| ring-hi1 / aug-cond / mimetic-flux | **refuted**（round 1 收口） | `probe/energy/*/refute.lean` + 账本 `docs/numerical-experiments.md` round-1 节 + `docs/FAILURES-hofvm.md` |
| divmatch-rt / hdg-schur / wg-stab | **验证中（活跃车道）**，产物未收口 | `probe/energy/*/findings*`、`hdg-schur/refute.lean`(13:35 新写) |
| 首批 10（hke/fe/aug/mim/seed 各 2） | **未验证**（波丢失） | 目录仅 spec.md |
| 第二批 8（mix/dual/lsf/cart 各 2） | 未验证；其中 lsf-1/2 有构造级结构性证否（常数盲性），待机器确认 | `research/energy/candidates/<id>/spec.md` |
| **cart-1** | **partial**：承重恒等式独立抽查全绿（§3），边界/荷载/Λ 类开放 | `reports/evidence/cart1_spotcheck.{py,out}` |

## 2. 工作流缺陷核查与修复（Part II W1–W10；补丁 = `scripts/workflows/energy-format.js` 重写 + 分支测试）

缺陷引用行号指**修复前**版本（HEAD `c518858` 的 `scripts/workflows/energy-format.js`）。

| # | 缺陷 | 本地证据（修复前） | 修复（新版） | 回归测试 |
|---|---|---|---|---|
| W1 | 构造者读已封存文档 | L138-139 指向 `docs/numerical-scheme-spec.md`、`docs/hofvm2-design-study.md`、`docs/small-eta-coercivity.md`（均已在 `docs/archive/`） | `constructPrompt` 改读 AGENTS.md/agent-handoff/energy-format-workflow/README/REGISTRY/research/lean/README；旧料仅经 `docs/archive/` 路径并标注历史 | S6-1/2 |
| W2 | 非绿即证反 | L286-288 `numBad/leanBad` 二值路由，`partial/blocked/not-run` 全进 Refuter | 四态路由：`refuted` 仅当**具体可复现红灯（checks[].result=red 且有实测值）或 Lean 反例**；blocked/partial/tool 失败走 `blocker`（`blocked-not-refuted`） | S2/S3/S4 |
| W3 | 证反 gate 无条件 | L299 恒挂 `lake env lean …/refute.lean`，与 `leanFile:'none'` 冲突 | 条件 gate：`test ! -f refute.lean \|\| lake env lean refute.lean`；数值反例标 `evidenceType:'numerical'` 不得冒充形式化 | S2-2, S6-5 |
| W4 | pass 可自报 | schema 仅布尔字段；gate 仅单文件编译 | Lean gate 加无占位符 `grep -nE '\bsorry\b\|\badmit\b'`；schema 增 `placeholdersOk/buildLog`；**Judge 机械验收硬清单**（P1-P4 域内绿 + 变异杀红 + 证据文件在 + Lean 审计 + binder ⇒ 至多 partial） | S6-6 |
| W5 | 无并发预算 | 每波 N 候选 ×2 代理全并行 | 批量循环 `BATCH=args.batchSize\|\|2`（上限 3）；批内双通道并行保留 | S5 |
| W6 | 共享账本并发写 | L199 让每个 Lean 代理追加 `research/lean/proof_attempts.jsonl` | 候选本地 `proof_attempts.local.jsonl`；Judge 聚合输出 `proofAttemptsRows`；**主代理单点合并**（账本/REGISTRY 均禁代理直写） | S6-4 |
| W7 | 构造不去重 | 构造 prompt 无 REGISTRY 对照 | 增【去重义务】：ansatz/DOF/通量分解/核/一致性空间/适用域逐项对照 REGISTRY+probe+FAILURES；重命名已证伪候选 ≠ 新候选 | S6 源检 |
| W8 | 测试矩阵与适用域矛盾 | 数值 prompt 固定 quad/tri 两族 | 测试矩阵**由候选 `scope` 字段生成**；域外测试只作旁记不计红绿；schema 增 `scope` 必填 | S6 源检 |
| W9 | 工作流未端到端验证 | 交接自述"仅语法通过" | **打桩分支测试 15/15 绿**（`scripts/workflows/energy-format.test.mjs`，输出 `reports/evidence/workflow-test.out`）；**live 冒烟未运行**（活跃车道未收尾，W7 禁新波）——如实标注 | 测试文件本身 |
| W10 | 无漏斗 | 一律全量贵验证 | prompt 内置 G1(P1 面局部，死则停)→G2(P2 核/谱)→G3(P3/P4)→G4(变异) 漏斗；Lean 只形式化稳定后的实际方程 | S6 源检 |

**未做的（如实）**：live 冒烟（1 候选全链路 + blocked/not-run 路由）须在修复车道收尾后执行；`docs/energy-format-workflow.md` 与各候选 spec 的术语文档同步（§4 O-2）。

## 3. 数学契约更正与 cart-1 抽查（Part I.3-5 / Part D）

**契约更正已写入脚本所有 prompt**：`z=G_h u`、`φ=∂E/∂z`、`r=∇_u E=G_h^T φ`；P1 义务 = 证 `r=D_h^T F̂`
（链式法则**不**自动给出面通量分解）；SPD=对称(W_h)+正定+核刻画，PSD(常数核)/约束空间 SPD 分清；
均匀稳定=对参考离散 H1/Gram 的广义特征值下界，**禁裸欧氏 λ_min 代替**。

**cart-1 独立抽查（精确有理算术，全部重算，输出 `reports/evidence/cart1_spotcheck.out`）**：

| 检查 | 结果 |
|---|---|
| Ã 对称（s,t→t,s→−s,−t） | ✅ |
| κ=Toeplitz(Ã)/10080 与声明逐位一致（259/144, −107/144, −43/180, 449/5040, −13/2016） | ✅ |
| 符号闭式恒等 ρ = t(1260+420t−189t²−65t³)/630 | ✅（差恒等于 0） |
| q(t)>0 于 [0,2] | ✅（端点+驻点采样 1260/824/1441.8；**注意：非 Sturm 严格证明**） |
| **通量散度恒等 κ(γ(c))=κ(Ã)**（c=(259/288,5/32,−119/1440,13/2016)） | ✅（1D 的 F̂↔能量一致性） |
| P₄ 逐单元精确：15 对单项式残差全零 | ✅ |
| 尖锐性：(5,1)=−4、(5,5)=697/63、(6,1)=−12 非零 | ✅（4 阶是精确边界） |
| 2D 质量符号 m(t)≥1 于 [0,2]（驻点采样） | ✅（min=1@t=0） |

**抽查不覆盖（= cart-1 仍开的证明义务）**：有限域边界闭合（对称/核/守恒/一致性，Periodic 符号不是边界证明）；
荷载泛函构造与能量坐标的兼容性；Λ 类范围（现公式实为 Λ=I 常数；旋转各向异性缺交叉混合导数项）；
2D 能量精确的 rank-1 论证复核；非等距/非正交/变系数**在声明域外**（引用即红）。

## 4. 数学风险与开放义务（file/line 级）

- **O-1 文档与磁盘不符**：`README.md` §5「统一验证波 ⏳ 在途」、`docs/agent-handoff.md` §2 同句——波已判丢失，须在下一次固定仪式时更正（本审计不代行波收口仪式）。
- **O-2 术语同步**：`docs/energy-format-workflow.md` §2 表（"F=∂E/∂u"字样）、`research/energy/candidates/REGISTRY.md` 各行"通量=∂E/∂u"、`research/energy/candidates/*/spec.md` 同类字样、`README.md` §2/§3 标题式表述——均须改为 r=D_h^T F̂ 契约口径。
- **O-3 cart-1 边界/荷载**：`research/energy/candidates/cart-1/spec.md` fluxRule/conservation 节以周期/无限网格口径写，有限域闭合缺失（spec 本身已在适用域红线自认）。
- **O-4 裸 λ_min 惯性**：旧账本 `docs/numerical-experiments.md` round-1 行的 P2 判据按 λ_min 记录——历史如实保留，但**后续判据一律换广义谱口径**。
- **O-5 活跃车道归属未知**：`probe/energy/{divmatch-rt,hdg-schur,wg-stab}` 的写入者未在本会话注册表中——收口前不得并发写这些目录。

## 5. 候选级裁决（cart-1，Part G.4）

**verdict: `partial`（偏 pass 方向）** —— P1（1D 通量散度恒等）、P3（P₄ 逐单元精确+尖锐性）、P2（符号闭式+核=常数，
1D/2D 采样级）已有**独立精确算术证据**；P4（唯一性：w=1 不可行、w=2 唯一）有 spec 级线性组论证但未独立复算。
按机械验收清单：边界闭合、荷载泛函、Λ 类、均匀谱界的广义范数口径**未提供证据文件** ⇒ 不许 `pass`。
证据：`reports/evidence/cart1_spotcheck.{py,out}`；spec：`research/energy/candidates/cart-1/spec-canonical.md`。

## 6. 下一步交接（唯一下一步，Part G.5）

> **补齐 cart-1 的有限域闭合与荷载泛函**（spec-canonical.md §BOUNDARY/§LOAD 两个 OPEN 节）：
> 显式给出 Dirichlet 闭合（边界行系数）与荷载向量构造，证明/验证 ①对称性 ②核=常数（闭合后）
> ③边界行的 r=D_h^T F̂ 单侧项 ④多项式解的精确平衡；用精确有理算术最小 patch（2×2 到 4×4）复算。
> 成功判据：四项恒等/不等式在 ℚ 上全绿且变异可红，落盘 `reports/evidence/cart1_boundary_check.{py,out}`。

## 7. 执行清单（运行过 / 未运行）

**运行过**：`pwd`/`git status --short`/`git branch --show-current`/`git log -1`/`git diff --stat`/`git worktree list`；
`bg_status wf_9d3cab7e7e5f`（unknown）；`find probe/energy -mmin -120` 与逐候选产物清点；`stat` 时间戳；
`ps aux`（写入者归属核查）；rg 陈旧引用检索；`reports/evidence/cart1_spotcheck.py`（输出已存）；
`node scripts/workflows/energy-format.test.mjs`（15/15，输出已存）。
**未运行（如实）**：live 冒烟工作流（活跃车道未收尾，W7 禁新波）；`lake build` 全量（本审计只改 JS/文档，未触 Lean 源）；
2D rank-1 能量精确复算；边界/荷载验证（= 下一步）。

---

## 8. 【事后补正，2026-12-14 晚】§0「波丢失」判定被推翻 —— 以本节为准

`wf_9d3cab7e7e5f` 的终态通知与运行 journal（8 条记录）证明：

1. **波一直活着**（4.27M tokens / 581 工具调用 / 71 分钟），`bg_status` 不跟踪 SubagentWorkflow
   ——**我据 bg_status unknown + 10 目录零产物判"丢失"是错误结论**；10 目录零产物的真实原因是
   **它根本没跑那 10 个候选**。
2. **根因**：journal[0]=Construct 输出 divmatch-rt/hdg-schur/wg-stab 三候选——我传的 10 候选 args
   载荷（10×14 字段长文本）**超出工具 16 KiB args 上限被静默丢弃**，脚本 `argsIn.candidates` 为空 →
   回落自由构造。构造者按 round-1 教训产出了三条 salvage 线候选（即此前"未归属活跃车道"）。
3. **终态**：9 agents 计划、7 完成、被 kill。journal：construct + 3×(num+lean) + refute(wg-stab) = 8 条，
   `lean:wg-stab` gate 超时（ok=false，旧脚本无条件 gate），**Judge 从未运行** ⇒ 裁决未统一收口。
4. **磁盘上的预裁决**（judge 缺位，仅供参考，未经机械验收）：
   - **divmatch-rt：num pass + lean proved**（P1 能量梯度=单值面通量+反对称等，0 sorry）→ 待 Judge 验收；
   - **hdg-schur：partial**（lean：p1_expansion_general 显式 M2 缺陷项，binder 在）；
   - **wg-stab：refuted**（refute.lean：P1 恒等式级反号为假，k=0 两胞最小反例；num 的 pass 与 refute 冲突，
     以反例为准、待 Judge 复核）。
5. 连带更正：README §5 / agent-handoff §2 的"波丢失/在途"两处表述均失实，改口为
   「波以 7/9 终止，跑的是自构造修复件三候选，Judge 缺位」。O-1 从"波丢失"改判为"args 超限 + Judge 缺位"。
6. **教训（进战役日志）**：①`bg_status` 不可见 SubagentWorkflow，判活性必须看 journal/产物；
   ②传候选必须走**精简 args**（id+scope+falsifiable，详情留 spec.md 在盘上）；③长跑波被 kill 时
   Judge 缺位 ⇒ 需要补一个独立 Judge 收口。

## 9. 【补遗 W-11，2026-12-14 晚】SubagentWorkflow `args` 两度静默丢弃

波 2（`wf_c3fa29e8330e`）journal[0] 再次是 Construct——我传的 {round:2, batchSize:2, candidates:[10 slim]}
**完全没到脚本**（返回值 round 回落 1）。16KiB 假说**不成立**（本次载荷仅 ~2.5KB）。
结论：本环境 `name:` 调用的 `args` 传递不可靠（大小无关）。构造者行为变成"回落 REGISTRY 优先项"
（读到 wex-1/anq-1 待验证行就以它们为候选）——偶然有用但不可依赖。
**处置**：后续波一律 `scriptPath` 调用**内嵌候选常量**的生成脚本（由 energy-format.js 单源 sed 生成）；
波 2 的实际产出（wex-1/anq-1 双双域内证伪，Lean 反例 ×5）照常收口入账。
