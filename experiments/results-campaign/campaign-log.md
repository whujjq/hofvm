# win 数值战役日志（results-campaign）

目标：全部数值系列跑到 n=256（h=1/256），每完成「一个算例 × 一个网格尺寸」交付
exact/numerical/error 三图 + L2（L2_recon/L2_avg 双口径）+ H1_broken，并逐 run push gitee。

## Manifest（2026-12-09 数出，禁止静默截断）

- 来源：`experiments/results-v2/m1–m4.csv`（P2；m1 的 P1 行按令忽略）+ `results-highorder/m6.csv`（P3）+ `m7.csv`（P4），
  按 (degree, mesh, case, lambda) 去重 = **36 个系列**。
- 全阶梯 n=8,16,32,64,128,256 → **216 个 run**（用户预估 50–80 系列；CSV 实际只有 36 系列——
  CSV/`py/cim_fvm/mesh.py` 中不存在 sine、nonconvex 网格，故不虚构；series 明细见 `manifest.csv`）。
- 构成：P2 20 系列（4 mesh × u1/u2 × Λ=I + 4 mesh × u1 × Λ∈{aniso10,aniso100,rot10}）；
  P3 8 系列、P4 8 系列（4 mesh × u1/u2，Λ=I）。
- 口径：eta0=10.0、h_sigma_mode=max（与 m1/m3/m4/m6/m7 主线一致，全部记入 metrics/summary）。
- 队列：**n 升序**全局排列（小 n 先出交付）；超预算时按此顺序往后排，排到哪在本表「进度」记明。

## 交付物（每 run，`experiments/results-campaign/<degree>/<mesh>_<case>_<lambda>/n<N>/`）

| 文件 | 内容 |
|---|---|
| `exact.png` / `numerical.png` / `error.png` | 逐胞云图（T7 平均着色，dpi=150，标题含 degree/mesh/case/λ/n） |
| `metrics.txt` | L2_recon、L2_avg（双口径）+ H1_broken + solve_time |
| `row.json` | summary 整行（崩溃自愈用） |
| `../summary.csv`（战役根） | 列对齐 `results-highorder/m6.csv`/`m7.csv` |

## Driver 设计（win 端）

- `py/cim_fvm/campaign.py`：manifest 驱动、**断点续跑**（`metrics.txt` 存在即跳过）、
  启动时由 `row.json` 全量重建 `summary.csv`（防崩溃半写）、单 run 失败记 `failures.md` 后继续。
- 远端目录：`C:/temp/cim_campaign/`（镜像 Mac 相对布局）；日志 `C:/temp/logs/campaign_<shard>_<ts>.log`。
- 启动：`scripts/campaign_run.sh [k/m]`（schtasks 托管，SSH 断开不被杀；≥4 核自动双分片 `0/2`、`1/2`）。
- 回传：`scripts/campaign_collect.sh`（zip+base64 分批 ≤12 run，逐 run commit+push，push 退避重试 3 次）。
- 内存：稀疏直接解 + 逐胞 O(nc) 采样/绘图，无稠密 O(nc×三角) 矩阵；n=256 档排在队尾。

## 进度

| 时间 | 事件 |
|---|---|
| 2026-12-09 | manifest 216 run 就绪；driver + collector 写好并在 Mac py312 冒烟通过（n=8 两 run：三图 150dpi、双口径、summary 列对齐、shard 选择性跑通） |
| 2026-12-09 | **win 不在线**（tailscale status: 100.71.133.78 offline, last seen 2h ago；ping/ssh 均超时）——按纪律停止，未回退本机跑计算。已交付 run：0/216，失败：无。 |
| | 恢复：PC 开机后跑 `scripts/campaign_bootstrap.sh`（自动等上线→补装 matplotlib（如缺）→双分片启动 driver→持续收割逐 run push） |

## 已知风险

- `Recovery` 扩环 5 环仍 RankError：单 run 失败入 `failures.md`，不中断战役。
- m1–m4（results-v2）系诊断修复前数据，campaign 全部用现行代码重算，数值与 results-v2 有小差异属预期。
- 预估总计算量 ≈ 20 单核小时（n=256 P4 tri 单 run ~1.5–2h），双分片一夜量级。
