#!/bin/sh
# 战役一键恢复入口：等 win 上线 -> 启动 driver（多核自动双分片）-> 持续收割逐 run 交付+push。
# 用法: scripts/campaign_bootstrap.sh [max_wait_s]   （默认最多等 5400s；win 没上线就退出报错）
# 幂等：driver 断点续跑（已完成 run 跳过），collector 按本地 metrics.txt 去重，可反复执行。
set -u

ROOT=$(cd "$(dirname "$0")/.." && pwd)
MAXW=${1:-5400}
t=0
while [ "$t" -lt "$MAXW" ]; do
  if ssh -o ConnectTimeout=15 win "echo up" >/dev/null 2>&1; then
    echo "[bootstrap] win online after ${t}s"
    break
  fi
  sleep 120
  t=$((t + 120))
done
if [ "$t" -ge "$MAXW" ]; then
  echo "[bootstrap] win still offline after ${MAXW}s; abort. PC 开机后重跑本脚本即可。"
  exit 1
fi

CPUS=$(ssh win "powershell -NoProfile -Command -" <<'PS' | tr -d '\r'
(Get-CimInstance Win32_ComputerSystem).NumberOfLogicalProcessors
PS
)
echo "[bootstrap] win logical CPUs=$CPUS"

# 绘图交付需要 matplotlib；缺则补装（仅此一处环境改动）
ssh win "powershell -NoProfile -Command -" <<'PS'
& C:/Users/13067/miniconda3/python.exe -c "import matplotlib" 2>$null
if (-not $?) { & C:/Users/13067/miniconda3/python.exe -m pip install matplotlib }
PS

if [ "${CPUS:-0}" -ge 4 ] 2>/dev/null; then
  "$ROOT/scripts/campaign_run.sh" 0/2
  "$ROOT/scripts/campaign_run.sh" 1/2
else
  "$ROOT/scripts/campaign_run.sh"
fi

"$ROOT/scripts/campaign_collect.sh" --watch 300
