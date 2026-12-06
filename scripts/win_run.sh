#!/bin/sh
# 在 Windows 上启动实验模块：同步代码 -> 生成 .bat -> 用计划任务启动（SSH 断开也不被杀）。
#
# 用法: scripts/win_run.sh <module> <levels> [outdir]
#   module : m1 | m2 | m3 | m4 | m5 | all
#   levels : 例如 8,16,32,64,128
#   outdir : 默认 C:/temp/cim_results
# 环境: WIN_PYTHON 覆盖解释器路径（路径不要含空格）
#
# 产出: 日志 C:/temp/logs/<module>_<时间戳>.log
#       进度 <outdir>/progress.json, progress.log, <module>.csv（逐点追加）
set -eu

MODULE=${1:?usage: win_run.sh <module> <levels> [outdir]}
LEVELS=${2:-8,16,32,64}
OUT=${3:-C:/temp/cim_results}
PY=${WIN_PYTHON:-C:/Users/13067/miniconda3/python.exe}
ROOT=$(cd "$(dirname "$0")/.." && pwd)

"$ROOT/scripts/win_sync.sh" >/dev/null

RUNID=$(date +%Y%m%d-%H%M%S)
LOG="C:/temp/logs/${MODULE}_${RUNID}.log"
BAT="C:/temp/run_${MODULE}.bat"
TASK="cim_${MODULE}"
CMD="${PY} -u -m cim_fvm.run_experiments --module ${MODULE} --levels ${LEVELS} --out ${OUT} > ${LOG} 2>&1"

ssh win "powershell -NoProfile -Command -" <<PS >/dev/null
New-Item -ItemType Directory -Force -Path 'C:/temp/logs' | Out-Null
Set-Content -Path '${BAT}' -Encoding ASCII -Value @('@echo off', 'cd /d C:/temp', '${CMD}')
schtasks /Create /TN ${TASK} /TR '${BAT}' /SC ONCE /ST 23:59 /F | Out-Null
schtasks /Run /TN ${TASK} | Out-Null
PS

echo "started"
echo "module  : $MODULE"
echo "levels  : $LEVELS"
echo "outdir  : $OUT"
echo "log     : $LOG"
echo "task    : $TASK   (停止: scripts/win_stop.sh $MODULE)"
echo
echo "查看进度: scripts/win_status.sh '$OUT'"
