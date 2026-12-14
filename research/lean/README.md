# research/lean/ —— 证明记忆（机器可读层）

> 汇总与叙事仍在 `docs/`（`FAILURES-hofvm.md` 失败账本、`theorem-tree.md` 定理状态、
> `assumption-ledger.md` 假设账本、`missing-proof-obligations.md` 缺口、`agent-handoff.md` 交接摘要）。
> 本目录只放**机器可读的尝试记录与结构化交接**，不建第二本账本。
> 协议见 `~/AI/hofvm/AGENTS.md` §1–3（与 `~/.pi/agent/skills/hofvm-lean-proof/SKILL.md` 同步）。

## 开跑前必做

```bash
# 找同类 goal / 已失败的策略——防止子代理重复发现同一失败
grep -i "<goal 关键词\|theorem 名>" research/lean/proof_attempts.jsonl
ls research/lean/agent_handoffs/          # 相关交接先读
```

## proof_attempts.jsonl —— 每次失败一行，不删不覆盖

字段（一行一个 JSON 对象）：

| 字段 | 说明 |
|---|---|
| `ts` | ISO 日期 |
| `agent` | 代理/模型标识 |
| `theorem` | 目标定理名 |
| `goal` | 精确 Lean goal（可截断至 500 字符） |
| `attempt` | 尝试的策略/引理 |
| `result` | Lean 报错或结果摘要 |
| `blocker_class` | `A` 数学 / `B` 形式化 / `C` 工程 / `D` 缺库引理 / `E` elaboration |
| `why_failed` | 一句话失败原因 |
| `next_strategy` | 下一条实质不同的策略 |
| `status` | `failed` / `blocked` / `superseded`（后继尝试成功后回填旧记录为 superseded） |
| `source` | （可选）来源指针，如 `docs/FAILURES-hofvm.md#小节`；回填种子必填 |

示例：

```json
{"ts":"2026-12-14","agent":"mimo","theorem":"hjump3_of_component_bounds","goal":"⊢ |u_f - u_g| ≤ C * h * ...","attempt":"simp + linarith 直接放缩","result":"linarith 无法处理 h 依赖常数","blocker_class":"C","why_failed":"需先做 Taylor 余项分解再放缩","next_strategy":"拆成 face 两侧 moment 一致 + 余项两步","status":"failed"}
```

## agent_handoffs/ —— 结构化失败交接（规则 7 九项）

文件名 `NNN-<theorem-或主题>.md`，内容必须含：源码位置 · 精确 goal+context · 相关定义 ·
尝试过的数学推导 · 历次策略与报错 · 各自失败原因 · 是否认为命题为真 · **最小缺失引理** ·
至少一条实质不同的备选策略。"上个代理没证完"式交接无效。

## 种子记录（2026-12-14 回填）

现有 13 条由 `docs/FAILURES-hofvm.md` 历史失败回填（只取与证明/数学设计相关的行；纯数值
IMPL/CHECK 行留在账本，不进本文件）。注意：①`goal` 为描述性重构（非逐字 goal）；②`ts`
取账本小节日期，未标注日期的小节为约值；③数值教训但约束证明的（罚参数-η₀、G4 求积）
已收录并标 `source`。

## 与其它文件的边界

- 数学层面的失败结论、`WRONG` 反例、可复用教训 → 写 `docs/FAILURES-hofvm.md`（汇总账本）。
- 定理状态/依赖 → `docs/theorem-tree.md`（唯一状态源）；假设 → `docs/assumption-ledger.md`。
- 本目录记录**尝试过程**；不重复上述文件的内容，只指针。
