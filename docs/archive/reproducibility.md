> **SUPERSEDED（2026-12-15 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# 可复现性（reproducibility）

> 基线快照与复现命令。审计时间 2026-12-13。

## 环境

| 项 | 值 |
|---|---|
| 仓库 | `git@github.com:whujjq/hofvm.git`（`github`）/ `https://gitee.com/dljjq/hofvm.git`（`origin`） |
| 分支 / commit | `main` / `bfe4f72ce962360cdb6e7a1c97e2e3f18591989c`（"Reorganize README around the convergence-order proof goal; archive 4 superseded docs"） |
| 工作树 | clean |
| Lean | `leanprover/lean4:v4.35.0`（`lean --version` → 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7…） |
| Mathlib | `v4.35.0`（`lake-manifest.json`） |
| Python | `~/miniconda3/envs/py312/bin/python3` → Python 3.12.13 |
| 依赖 | numpy≥1.24, scipy≥1.10, sympy≥1.11（`py/requirements.txt`） |
| 机器 | macOS (arm64) |

## 命令与判据

```bash
# Lean：全量构建（判据：退出 0；grep 无 sorry/admit/axiom；#print axioms 仅三公理）
cd /Users/jage/AI/hofvm
lake build
grep -rnE '\bsorry\b|\badmit\b' HOFVM/ CMath/ | grep -v '抱歉\|0 sorry\|无 sorry\|sorryAx\|sorry）\|sorry；'   # 应空
lake env lean HOFVM/Basic.lean          # 单文件判据

# Python：测试（判据：pytest 全绿；当前 env 未装 pytest，见下）
~/miniconda3/envs/py312/bin/python -m pytest py/tests/ -q
```

**已核实事实（本会话执行）**：

1. `grep -rnE '\bsorry\b|\badmit\b' HOFVM/ CMath/`：**0 处真实 `sorry`/`admit`**——72 处命中全部是
   注释/文档字符串（如「0 sorry」「无 sorryAx」），无一在证明体。`axiom ` 同样仅在注释。
2. 主定理 `#print axioms` 均仅 `[propext, Classical.choice, Quot.sound]`（README §2.1 与各文件
   红灯断言，历史已核实）。
3. Python `py/cim_fvm/`（规范求解器）与 `py/fvm_lab/`、`py/smvfvm/`（实验/对照）共 5431 行；
   `py/tests/` 含 `test_scheme.py`（124 行）、`test_fvm_lab.py`（83 行）。
4. **`pytest` 未装**（`No module named pytest`）——本 env 缺测试运行器，需
   `pip install pytest` 后重跑；或直接 `python py/tests/test_scheme.py`（若文件含 `__main__`）。

**本会话构建结果（2026-12-13）**：`lake build` → **`Build completed successfully (9117 jobs)`，退出 0**。
构建日志中所有 `#print axioms` 输出均仅 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`；
无 `sorry`/`admit`。主定理 `HOFVM.hofvm_energy_convergence`、`HOFVM.infSup_of_coercive`、
`HOFVM.energy_error_of_coercive`、`HOFVM.p2_energy_error_of_*` 等全部核对为三公理。

## 数值实验

- 账本：`docs/numerical-experiments.md`（实验|配方|指标|断言|红/绿|排除什么）。
- 复现脚本：`py/cim_fvm/run_experiments.py`、`scripts/audit/*.py`、`experiments/REPRO.md`、
  `scripts/campaign_*.sh`（win 战役，断点续跑）。
- 规范求解器自检红灯：`py/cim_fvm/redlights.py`（A1 二次再现 / A2 面反对称 / A3l 局部残差 /
  A3g 全局质量 / A4 unisolvency / A5 收敛阶，阈值见 `docs/numerical-scheme-spec.md` §4）。
- 法证审计复现记录：`docs/forensic-audit/REPRODUCIBILITY.md`。

## 已知环境坑（不影响判据）

- 远程算力默认 `ssh win`（Windows）；本机只做轻量验证与文档（`STANDARDS`/`AGENTS.md`）。
- `lake build` 3663 jobs，本会话后台运行中，结果见构建日志。
