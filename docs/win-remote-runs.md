# Windows 远程作业：逐点落盘 + 随时查进度

> 目标：不再"一股脑跑完才出结果"。每算完一个点立刻写盘，进程被杀只丢当前这一点；随时可查进度，
> 也可以让 agent 在旁边盯，推进/结束/卡住时主动汇报。

## 0. 一句话用法

```bash
cd ~/AI/hofvm
scripts/win_run.sh m1 8,16,32,64,128        # 同步代码 + 建计划任务启动 + 立刻返回
scripts/win_status.sh                        # 随时看一次进度（秒回）
scripts/win_watch.sh                         # 盯到有新进度/结束/卡住才返回
scripts/win_stop.sh m1                       # 停止（已完成的结果保留）
```

输出目录默认 `C:/temp/cim_results`，日志在 `C:/temp/logs/<module>_<时间戳>.log`。

## 1. 每次运行会产出什么

都在 `--out` 目录下：

| 文件 | 内容 | 谁写 |
|---|---|---|
| `<module>.csv` | 结果表，**逐点追加**（flush+fsync） | `progress.py` |
| `<module>.jsonl` | 每点一行 JSON，带时间戳，可算单点耗时 | `progress.py` |
| `progress.log` | 人可读一行一点：`m1 7/80 quad P2 u2 n=8 L2=... H1=...` | `progress.py` |
| `progress.json` | 状态快照：status/done/total/percent/eta/当前点/末指标 | `progress.py` |

`progress.json` 样例：

```json
{
  "module": "m1", "status": "running", "done": 9, "total": 32,
  "percent": 28.1, "elapsed_s": 96.4, "sec_per_point": 10.7, "eta_s": 246.0,
  "current": "tri P1 u1 n=16",
  "last_point": {"mesh":"tri","degree":"P1","case":"u1","n":8,...},
  "last_metrics": {"L2_recon":0.156,"H1_broken":0.844,"global_mass_residual":4e-14}
}
```

## 2. 断点续跑

同样的命令再跑一次即可，已完成的点会被跳过：

```bash
scripts/win_run.sh m1 8,16,32,64,128
# [progress] m1 -> C:/temp/cim_results  already_done=37/80
#    [resume] skip quad P2 u2 n=8
```

要强制从头重算：`--no-resume`（经 WIN_ARGS 传，或直接在 Windows 上手跑 python 命令）。

已验证：`kill -9` 杀掉进程后，CSV 里已完成的行完整保留，`progress.json` 的 `current`
指向被打断的那一点，重跑会从那里接上，不会重复追加。

## 3. 为什么用计划任务而不是 `Start-Process`

Windows OpenSSH 在会话结束时会把子进程一并终止（本项目 `FAILURES-hofvm.md` S3 的教训）。
`schtasks` 创建的一次性任务由计划任务服务托管，与 SSH 会话无关，断线不会杀作业。
`win_run.sh` 就是"写 `.bat` → 建任务 → 立即触发"，所以启动后可以马上断开。

## 4. 让 agent 主动汇报

```bash
# 每推进 5 个点、或作业结束/失败/卡住（>40min 无更新）时返回并汇报
scripts/win_watch.sh 'C:/temp/cim_results' 5 60 7200
```

在 pi 里用 `bg_run` 跑它即可：任务结束时会产生一次通知，我据此汇报进度，
不必你反复来问。

## 5. 实现要点（改代码时别踩回去）

- 逐点写盘在 `py/cim_fvm/progress.py`，`run_experiments.py` 用 `run_point()` 包装 `run_one()`；
  `Scheme` 的 `degree` 截断必须走 `Scheme.recover()`（L0.1），诊断与装配口径才一致。
- 续跑键是 `(mesh, degree, case, n, lambda, eta0, h_sigma_mode)`，比较前做归一化
  （CSV 回读的 `""` 与内存里的 `None`、`"8"` 与 `8`）。曾因未归一化导致重复追加。
- Windows 路径在脚本里一律用正斜杠 `C:/temp/...`：经 `sh → ssh → PowerShell` 多层引用时
  反斜杠会被吞（`C:\temp` 变成 `C:temp`），且 `\"` 转义会被破坏。
- PowerShell 5.1 经 `ssh win "powershell -NoProfile -Command -"` 是**逐行执行**：
  每个语句必须写在一行内，跨行 `{ }` 块会被静默丢弃。本目录脚本都遵守这条。
- 取 CSV 行数用 `Where-Object { $_.Extension -eq '.csv' }`，不要用 `-Filter '*.csv'` 配正斜杠路径
  （5.1 下不生效，静默返回空）。
