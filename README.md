# HOFVM：高阶 SPD 能量格式（SM-VFVM 路线）+ Lean 4 机器验证

**当前唯一主线**：构造并验证「**高阶 + SPD**」的能量格式——设计第一原理取自 SM-VFVM
（能量建在面基变量上，通量 := ∂E/∂u，矩阵 := Hessian ⇒ 对称白送；凸 + 核=常数 ⇒ 正定），
以多子代理工作流 `energy-format` 驱动「构造 →（数值 ∥ Lean）双通道验证 → 失败 Lean 证反 → 裁决」。

> **方向切换（2026-12-14）**：前一主线（内部矩 FVM + LS 恢复 + 罚 SIPG，G1–G4 卸 binder）
> 已**彻底封存**进 `docs/archive/`（含论文草稿、HOFVM-2 三方向研究、双审计），
> 每份的一句话结论见 `docs/archive/README.md`。**代码与账本全部保留**作资产与对照。

## 1. 目标与四义务（P1–P4，每个候选的能量格式都必须过）

| 门 | 内容 | 红灯形态 |
|---|---|---|
| **P1 面局部守恒** | $F=\partial E/\partial u$ 整理成单值面通量、两胞反号 | ∂E/∂u 非面局部项=0；$\hat F_{K,\sigma}+\hat F_{L,\sigma}=0$ 机器精度 |
| **P2 核/严格凸** | 核恰为常数（或凸稳定项填掉），常数对 h 一致 | $\lambda_{\min}>0$（除常数模）；棋盘核模搜索报红或被填 |
| **P3 高阶一致** | 多项式复现 ⇒ 一致性阶 k | 复现 <1e-9；制造解收敛阶 ≥ 名义阶 |
| **P4 无手调参数** | 能量只由几何与 Λ 定标 | 参数清单空/有定标依据 |

**核心难题**（构造者主战场）：P1 的「能量梯度 = 单值守恒面通量」与 P2 的「核的均匀凸化」；
SPD 本身反而是最便宜的一关。参考实现 `~/AI/SM-VFVM-cm/`（二阶、四门全过）是对照组。

## 2. 资产（原地保留，新方向直接复用）

- **Lean**：`HOFVM/` 63 模块 `lake build` 全绿、0 `sorry`/`admit`/自定义 `axiom`；
  平均保持重构、单值守恒通量、`sipgA_symm`、强制性区间、`EnergyGram` 等是能量路线的直接素材。
- **数值**：`py/cim_fvm/`（LS+SIPG 旧格式求解器，作反面对照）；重算力 `ssh win`。
- **参考**：`~/AI/SM-VFVM-cm/`（能量格式范例）；文献对比 `docs/fvm-literature-comparison.md`
  （MFD/mimetic = 高阶 SPD 族的既有领地）。
- **证明记忆**：`research/lean/`（`proof_attempts.jsonl` 开跑前必 grep；`probes-archive/` G1–G4 探针原件）。

## 3. 工作流（多子代理战役入口）

```js
SubagentWorkflow({ name: 'energy-format', args: { round: 1, timestamp: '…' } })
// 或携带种子候选：args.candidates = [{id, energy, fluxRule, mathSketch, falsifiable, …}]
```

角色：构造者 ∥（数值验证 ∥ Lean 验证）→ 失败则证反者（Lean 证 ¬P）→ 裁决者。
设计与文件契约：`docs/energy-format-workflow.md`；脚本：`scripts/workflows/energy-format.js`
（运行时副本 `.pi/workflows/energy-format.js`）。

## 4. 统一验收纪律（沿用）

- **每波验证完成后（固定动作，用户指令 2026-12-14）**：①`README.md` §6 战役日志补一行
  失败经验总结；②账本入库（numerical-experiments / FAILURES / proof_attempts）；③commit。
- **Lean 判据**：`lake build` 退出 0 ∧ `#print axioms` ⊆ 标准三项 ∧ 无 `sorry`/`admit`；
  新定理必跑变异测试（改坏一个参数确认报红）。
- **数值判据**：账本行「实验|配方|关键指标|与断言比较|红/绿|排除了什么」；一次只动一个变量；
  数值只作交叉验证，Lean 是形式化判据。
- **失败必记账**：`docs/FAILURES-hofvm.md` + `research/lean/proof_attempts.jsonl`；反例必须写进 Lean。
- **证明工程协议**：`AGENTS.md` §1（规则 1–9：先理解再证明 / 失败 A–E 分类 / 反停滞 3-5-10 / 交接九项）。

## 5. 文档索引

| 文档 | 内容 |
|---|---|
| `docs/agent-handoff.md` | 交接：方向切换决策链 + 当前状态 + 下一步 |
| `docs/energy-format-workflow.md` | 多子代理工作流设计（角色/契约/失败路由/调用） |
| `docs/theorem-tree.md` | Lean 模块资产状态（旧主线定理树，作资产台账用） |
| `docs/assumption-ledger.md` / `docs/FAILURES-hofvm.md` / `docs/numerical-experiments.md` | 账本（保留） |
| `docs/fvm-literature-comparison.md` / `docs/pi-lean-workflow.md` / `docs/win-remote-runs.md` | 知识/工具链/远程算力 |
| `docs/archive/README.md` | 归档索引（旧主线全部文档 + 一句话结论；**OP-1/Direction-A 在 `hofvm2-design-study`，与新方向相关**） |

## 6. 战役日志（每波验证后更新：失败经验）

### round 1（2026-12-14，`wf_c1d6b666f566`）：3/3 证伪，P3 复现桥统一断裂

| 候选 | 死因 | 固化的 Lean 反例 | 教训（以后不再踩） |
|---|---|---|---|
| ring-hi1 | 均值反解退化：$\int_T N_{\rm corner}\equiv0$ | `ring_hi1_p3_mean_backsolve_false` | **均值数据看不见角自由度**——环劈分胞族的均值反解是死路；λ_min 归一化口径别写反（h^{-2} 只在 λ_max 端） |
| aug-cond | KKT 最小元 ≠ 多项式复现（E(q\*)=5/36<1/6） | `aug_cond_p3_reproduction_false` | 「来自全局 p ⟹ 最小元 ⟹ 复现」类**跳步必须逐字推导**；通量定标分母（\|σ\| vs \|K\|）是易错点 |
| mimetic-flux | 乘子 P₀⊊div RT₁ 一致性坍塌（残差=1/12） | `mimetic-flux_p3_false` | 乘子空间必须与 div RT_r **对齐**；OP-1 预言方向得旁证 |

**跨候选共性**：P1（守恒）/P4（零参数）基本全绿，死的都是「低维胞/面数据 → P₂ 复现」这座桥——
第 2 波候选的 P3 论证必须带显式反例检查。salvage：aug-cond 定标修复+诚实 2 阶/EL 子空间；mimetic RT_r-P_r 升阶。
**纪律验证**：变异先红 + 磁盘为准 + 裁决复跑全部兑现（抓出 3 处摘要/磁盘不一致并如实记红）。
