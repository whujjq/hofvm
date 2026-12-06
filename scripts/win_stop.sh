#!/bin/sh
# 停止 Windows 上的实验作业（先删计划任务，再杀 run_experiments 进程）。
# 已完成的结果保留在 outdir 的 CSV 里，下次运行自动续跑。
# 用法: scripts/win_stop.sh [module=m1]
set -u
MODULE=${1:-m1}
TASK="cim_${MODULE}"

# 注意：PowerShell 5.1 经 stdin (-Command -) 是逐行执行，
# 所有语句必须写在同一行，不能跨行写 { } 块。
ssh win "powershell -NoProfile -Command -" <<PS
schtasks /Delete /TN ${TASK} /F 2>&1 | Out-Null
\$ps = Get-CimInstance Win32_Process | Where-Object { \$_.Name -eq 'python.exe' -and \$_.CommandLine -like '*run_experiments*' }
if (\$ps) { \$ps | ForEach-Object { Stop-Process -Id \$_.ProcessId -Force; 'killed pid=' + \$_.ProcessId } } else { 'no run_experiments process' }
PS

echo "已停止任务 ${TASK}；已完成的点保留在 CSV 中，重跑会自动续上。"
