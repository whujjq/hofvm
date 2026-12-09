#!/bin/sh
# 启动 win 端战役 driver：同步代码 -> 生成 .bat -> 计划任务启动（SSH 断开也不被杀，见 docs/win-remote-runs.md §3）。
#
# 用法: scripts/campaign_run.sh [shard k/m] [outdir]
#   shard  : 可选分片，如 0/2 或 1/2（双进程并行）；默认不分片
#   outdir : 默认 C:/temp/cim_campaign
# 产出: 日志 C:/temp/logs/campaign_<shard>_<时间戳>.log
#       运行目录 <outdir>/<degree>/<mesh>_<case>_<lambda>/n<N>/（逐 run 三图+metrics）
#       汇总 <outdir>/summary.csv、失败 <outdir>/failures.md
# 停止: ssh win "schtasks /End /TN cim_campaign_<shard>" （已完成结果保留，续跑再启一次）
set -eu

SHARD=${1:-}
OUT=${2:-C:/temp/cim_campaign}
PY=${WIN_PYTHON:-C:/Users/13067/miniconda3/python.exe}
ROOT=$(cd "$(dirname "$0")/.." && pwd)

"$ROOT/scripts/win_sync.sh" >/dev/null

RUNID=$(date +%Y%m%d-%H%M%S)
TAG=$(echo "${SHARD:-0}" | tr '/' '-')
LOG="C:/temp/logs/campaign_${TAG}_${RUNID}.log"
BAT="C:/temp/run_campaign_${TAG}.bat"
TASK="cim_campaign_${TAG}"
SHARD_ARG=""
[ -n "$SHARD" ] && SHARD_ARG="--shard ${SHARD}"
CMD="${PY} -u -m cim_fvm.campaign --out ${OUT} ${SHARD_ARG} > ${LOG} 2>&1"

ssh win "powershell -NoProfile -Command -" <<PS >/dev/null
New-Item -ItemType Directory -Force -Path 'C:/temp/logs' | Out-Null
Set-Content -Path '${BAT}' -Encoding ASCII -Value @('@echo off', 'cd /d C:/temp', '${CMD}')
schtasks /Create /TN ${TASK} /TR '${BAT}' /SC ONCE /ST 23:59 /F | Out-Null
schtasks /Run /TN ${TASK} | Out-Null
PS

echo "started"
echo "task    : $TASK   (shard=${SHARD:-none})"
echo "outdir  : $OUT"
echo "log     : $LOG"
echo
echo "查看进度: scripts/campaign_collect.sh --status"
