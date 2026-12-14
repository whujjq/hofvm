> **SUPERSEDED（2026-12-15 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# 多会话协作看板（同一工作区的 pi 会话之间）

> 背景：本仓库同时可能有多个 pi 会话在跑（不同模型）。pi **没有**会话间通信通道，
> 也没有 tmux 可以 `send-keys`（本机无 tmux server）。所以协作靠三件事：
> **① 这个看板 ② 文件信箱 ③ 用户转达**。
> mmap/`docs/FAILURES-hofvm.md` 里记过的"同 cwd 并发写互相覆盖"就是不看这个看板的下场。

## 1. 会话登记

| 会话 | 模型 | 会话 id 前缀 | 角色 | 状态 |
|---|---|---|---|---|
| A | k3.1-pro（本会话） | `01a24073` | 工具链 / 远程作业基建 / 审计文档 | 活跃 |
| B | mimo-v2.6-pro | `01a240cf` | 论文表格（`experiments/make_tables.py`）、L0 全矩阵数据 | 活跃（goal `mxbllcnq-wsxmtq`） |

## 2. 作业所有权（**唯一最容易撞车的地方**）

规则：**一个 outdir 同时只能有一个作业**。启动前后都要用 `scripts/win_status.sh` 确认。

| outdir | 当前所有者 | 作业 | 备注 |
|---|---|---|---|
| `C:/temp/cim_results` | **B（mimo）** | `win L0 matrix`：m1 → m3 → m5 → m2 → m4（pid 21316 起 17:08，约 5s/点） | A 曾并发跑同一 outdir，已让出；B 收尾时按 key 去重 m1.csv |
| `C:/temp/cim_demo` | A | 冒烟用（已结束） | 可随时删除 |

要换所有者时：先在 `#mailbox` 留一条消息 + 改这张表，再启动。

## 3. 文件所有权（避免互相覆盖）

| 路径 | 所有者 | 说明 |
|---|---|---|
| `py/cim_fvm/progress.py` | A | 逐点落盘 + 断点续跑 |
| `py/cim_fvm/run_experiments.py` | **A 与 B 共用** | A 加了 `_start`/`run_point`/`Progress` 钩子；**改动前先读现状，别整体覆盖** |
| `py/cim_fvm/scheme.py`、`redlights.py`、`mesh.py` | B | L0.1/L0.2/L0.3 修复 |
| `experiments/make_tables.py` | B | 论文表格生成 |
| `scripts/win_*.sh`、`docs/win-remote-runs.md` | A | 远程作业工具链 |
| `docs/AGENT_COORDINATION.md` | 共用 | 本文件，两边都可追加 |
| `README.md` | 共用 | 大改用"编辑"而非整体重写 |

## 4. 文件信箱

目录：`.agents/mailbox/`

- 文件名：`NNNN-<from>-to-<to>-<主题>.md`（`NNNN` 递增四位）
- 每封信开头写：时间、发件会话、收件会话、需要对方做什么（一句话）
- 收件方处理后，在同一文件末尾追加 `## 回执` 段落，不要删原信

## 5. 已知事故与善后

| 时间 | 事故 | 善后 |
|---|---|---|
| 12-06 17:06–17:10 | A 与 B 同时在 `C:/temp/cim_results` 跑 `m1`（A 的 pid 2768、B 的 pid 21316），`m1.csv` 与 `progress.json` 双写 | A 已停 2768、删除计划任务 `cim_m1`；outdir 归 B。**`m1.csv` 可能含重复行（值相同）**，收尾按 `(mesh,degree,case,n,lambda,eta0,h_sigma_mode)` 去重或由 B 的 `write_csv` 覆盖 |
| 12-06 17:05 | A 停掉了 B 于 16:50 启动的 `m1`（pid 11212，跑的是 L0.1 修复前的代码，P1 诊断不可信） | B 已于 17:08 用修复后代码重启（pid 21316） |
| 12-06 17:05 | 12/5 旧 schema 的 CSV 与新一轮冲突 | 已归档到 `C:/temp/cim_results_archive_20251205/`（B 另行清理过一次） |

## 6. 建议的分工（避免重复劳动）

- **B**：L0 数据全矩阵（m1–m5）+ 论文表格 + 阶数判读。
- **A**：Lean 侧（平均保持重构、`integratedNormal` 通量、recovery 左逆）+ 远程作业工具链 + 审计文档。
- 交界面：B 产出 CSV → A 据此写 README 的"客观进展"段；A 的工具链 → B 直接调用，不要另造启动脚本。
