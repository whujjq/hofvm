# 数值实验证据与复现命令（L0 归档，2026-12-06）

## 目录约定（口径分离，L0.4）

| 目录 | 内容 | 口径 |
|---|---|---|
| `experiments/results-l0/` | **路线 A 内部矩 FVM**（py/cim_fvm/，L0.1 诊断修复 + L0.2 双指标 + L0.3 h_σ=max 后） | ✅ 唯一有效证据 |
| `experiments/results-v2/` | 2026-12-05 首轮（诊断修复前） | ⚠️ P1 行**不作结论**（Hessian 未清零）；其余行被 results-l0 取代 |
| `experiments/cim_results.zip（results-v2 的原始打包）` | 同上的原始打包 | 同上 |
| `py/sipg_p2_experiment.py` | 旧 **P2-DG/SIPG** 数值（与 Lean 面中点公式不同型） | 仅设计交叉参考，不是路线 A 同型验证 |

## 复现命令（Windows，ssh win；本机 py312 亦可跑小规模）

```bash
# 0) 同步代码（含 L0.1/L0.2/L0.3 修复）
cd ~/AI/hofvm/py && zip -qr /tmp/cim_fvm.zip cim_fvm && \
  base64 -i /tmp/cim_fvm.zip | ssh win '$b=[Console]::In.ReadToEnd() -replace "\s",""; [IO.File]::WriteAllBytes("C:\temp\cim_fvm.zip",[Convert]::FromBase64String($b)); Remove-Item -Recurse -Force C:\temp\cim_fvm; Expand-Archive -Force C:\temp\cim_fvm.zip C:\temp\'

# 1) 逐模块跑（断点续跑默认开启，断线重跑同命令即可）
for m in m1 m3 m5 m2 m4; do
  ssh win "cd C:\temp; C:\Users\13067\miniconda3\python.exe -u -m cim_fvm.run_experiments --module $m --levels 8,16,32,64,128 --out C:\temp\cim_results"
done

# 2) 回收 CSV（PowerShell 5.1：勿用 -Filter + 正斜杠；文件被占用时勿用 Compress-Archive）
for f in m1 m2 m3 m4 m5; do ssh win "Get-Content C:/temp/cim_results/$f.csv" > $f.csv; done

# 3) 去重（键：mesh,degree,case,n,lambda,eta0,h_sigma_mode）→ 生成论文表格
python3 experiments/make_tables.py <results_dir> paper/tables

# 4) 论文编译
cd paper && pdflatex -interaction=nonstopmode main.tex
```

## 红灯断言（跑前必须全绿；变异测试能红）

```bash
cd ~/AI/hofvm/py && ~/miniconda3/envs/py312/bin/python -m cim_fvm.redlights
# A1 二次复现 / A2 面反对称 / A3 局部残差 / A3g 全局质量 / A4 unisolvency
# A6 P1/P2 消融相异 / A6b P1 诊断==H=0 截断（L0.1 真 bug 抓手）
```

## 账本

全部运行行见 `docs/numerical-experiments.md`（倒序追加）；失败见 `docs/FAILURES-hofvm.md`。

## L1.5 算子诊断（2026-12-06）

```bash
# 非正规性、奇异值、实际截断残差与误差放大率（Windows）
ssh win "cd C:\temp; C:\Users\13067\miniconda3\python.exe -u -m cim_fvm.operator_diagnostics --levels 4,8,16 --out C:\temp\cim_l15"
# 归档：experiments/results-l1/operator_diagnostics.csv
```

实测非零非正规缺陷；σ_min 随细化下降，误差/残差放大率上升。该数据用于约束稳定性分析，
不能当作一致稳定性证明。

## Gemini 后续诊断：尺度化与负范数（2026-12-06）

- `run_point` 默认 `h_sigma_mode="max"`；恢复基按 `h_K` 尺度化。
- Kershaw n=128 的 `smin_rel`：1.19e-8 → 2.108e-4。
- 新数据：`experiments/results-l1/operator_diagnostics_scaled.csv`，含参考 SPD 负范数、
  对称主部最小特征值和误差/负范数比。
- 复现：`scripts/win_sync.sh && ssh win "cd C:\temp; C:\Users\13067\miniconda3\python.exe -u -m cim_fvm.operator_diagnostics --levels 4,8,16 --out C:\temp\cim_l15_scaled"`。

## Neumann 与 inf-sup 诊断（2026-12-06）

- `experiments/results-l1/stability/`：η0=1,4,10,40 × quad/tri × n=4,8,16。
- `experiments/results-l1/neumann/`：同参数扩展至 n=32，新增 ρ=‖S⁻¹(A-S)‖ 与逆因子。
- 复现：`scripts/win_sync.sh && for eta in 1 4 10 40; do ssh win "cd C:\temp; C:\Users\13067\miniconda3\python.exe -u -m cim_fvm.operator_diagnostics --levels 4,8,16,32 --mesh quad,tri --eta0 $eta --out C:\temp\cim_neumann"; done`。
- 结论：仅 quad/η4/n4 满足 ρ<1；通用 Neumann 路线不适用，改走离散 inf-sup。

## 标准 P2-SIPG-DG 基线（2026-12-07）

```bash
scripts/win_sync.sh  # 现在也同步 sipg_p2_experiment.py
ssh win "cd C:\temp; C:\Users\13067\miniconda3\python.exe -u -m cim_fvm.baseline_sipg --levels 8,16,32,64,128 --out C:\temp\cim_sipg_baseline"
```

输出 `baseline_sipg.csv`：nc、ndof、L2/H1 误差、nnz/row、带宽。`tri_geom` 已禁止负 Jacobian，
旧扰动网格中接受翻转单元的结果不得使用。

## 全量尺度化结果（2026-12-07）

`experiments/results-l1/m1.csv`–`m5.csv` 现在均为尺度化代码的完整矩阵；
`operator_diagnostics*.csv` 与 `baseline_sipg.csv` 同目录归档。论文表格由
`make_tables.py experiments/results-l1 paper/tables` 统一生成。
