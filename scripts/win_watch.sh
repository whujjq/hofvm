#!/bin/sh
# 等待 Windows 作业推进：每新增 STEP 个点、或结束/失败/卡住时退出并打印汇总。
# 配合 bg_run 用：任务结束时自动触发通知，不必一直盯着。
#
# 用法: scripts/win_watch.sh [outdir] [step=5] [interval=60] [maxwait=7200]
set -u
OUT=${1:-C:/temp/cim_results}
STEP=${2:-5}
INTERVAL=${3:-60}
MAXWAIT=${4:-7200}

get_state() {
  ssh win "if (Test-Path '${OUT}/progress.json') { Get-Content '${OUT}/progress.json' -Raw }" 2>/dev/null
}

first=$(get_state)
start_done=$(printf '%s' "$first" | python3 -c "import json,sys;print(json.load(sys.stdin).get('done',0))" 2>/dev/null || echo 0)
echo "watch: start_done=$start_done step=$STEP interval=${INTERVAL}s"

waited=0
while [ "$waited" -lt "$MAXWAIT" ]; do
  sleep "$INTERVAL"
  waited=$((waited + INTERVAL))
  now=$(get_state)
  [ -z "$now" ] && continue
  read -r done status stale <<EOF
$(printf '%s' "$now" | python3 -c "
import json,sys,datetime
d=json.load(sys.stdin)
try:
    t=datetime.datetime.strptime(d['updated_at'],'%Y-%m-%d %H:%M:%S')
    stale=int((datetime.datetime.now()-t).total_seconds())
except Exception:
    stale=0
print(d.get('done',0), d.get('status',''), stale)
")
EOF
  if [ "$status" != "running" ]; then
    echo "== 作业结束: status=$status done=$done =="
    break
  fi
  if [ "$stale" -gt 2400 ]; then
    echo "== 疑似卡住: ${stale}s 无更新 (done=$done) =="
    break
  fi
  if [ $((done - start_done)) -ge "$STEP" ]; then
    echo "== 进度推进: done=$done (+$((done - start_done))) =="
    break
  fi
done

"$(dirname "$0")/win_status.sh" "$OUT"
