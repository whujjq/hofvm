#!/bin/sh
# Windows 实验作业状态快照（一次查询，秒回）。
# 用法: scripts/win_status.sh [outdir=C:/temp/cim_results]
set -u
OUT=${1:-C:/temp/cim_results}
RAW=$(mktemp)
trap 'rm -f "$RAW"' EXIT

ssh win "powershell -NoProfile -Command -" >"$RAW" 2>/dev/null <<PS
\$p = '${OUT}/progress.json'
if (Test-Path \$p) { Get-Content \$p -Raw }
PS

python3 - "$RAW" <<'PY'
import json, sys, datetime
raw = open(sys.argv[1]).read().strip()
if not raw:
    print("progress.json: 不存在（该目录不是增量版跑出来的，或路径不对）")
    raise SystemExit
d = json.loads(raw)
def hms(s):
    if s is None or s == "":
        return "-"
    s = int(s)
    return f"{s//3600}h{s%3600//60:02d}m{s%60:02d}s"
print(f"模块 {d.get('module')}   状态 {str(d.get('status')).upper()}")
print(f"进度 {d.get('done')}/{d.get('total')}  {d.get('percent')}%   "
      f"已用 {hms(d.get('elapsed_s'))}  每点 {d.get('sec_per_point')}s  剩余≈{hms(d.get('eta_s'))}")
print(f"更新 {d.get('updated_at')}   pid={d.get('pid')}")
if d.get("current"):
    print(f"▶ 正在算: {d['current']}")
lp = d.get("last_point") or {}
if lp:
    bits = [f"{lp.get('mesh')} {lp.get('degree')} {lp.get('case')} n={lp.get('n')}"]
    if lp.get("lambda"): bits.append(f"Λ={lp['lambda']}")
    if lp.get("eta0") is not None: bits.append(f"η0={lp['eta0']}")
    if lp.get("h_sigma_mode"): bits.append(f"hσ={lp['h_sigma_mode']}")
    print("✔ 上一点: " + "  ".join(bits))
m = d.get("last_metrics") or {}
if m:
    print("  末指标: " + "  ".join(f"{k}={v:.3e}" for k, v in m.items()))
try:
    t = datetime.datetime.strptime(d["updated_at"], "%Y-%m-%d %H:%M:%S")
    stale = (datetime.datetime.now() - t).total_seconds()
    if d.get("status") == "running" and stale > 1800:
        print(f"⚠ 已 {int(stale//60)} 分钟无更新：可能卡住或进程已死")
except Exception:
    pass
PY

echo "--- 最近进度行 ---"
ssh win "powershell -NoProfile -Command -" 2>/dev/null <<PS
\$l = '${OUT}/progress.log'
if (Test-Path \$l) { Get-Content \$l -Tail 5 } else { '(无 progress.log)' }
PS

echo "--- 结果行数 ---"
ssh win "powershell -NoProfile -Command -" 2>/dev/null <<PS
Get-ChildItem '${OUT}' -ErrorAction SilentlyContinue | Where-Object { \$_.Extension -eq '.csv' } | ForEach-Object { '{0}: {1} 行' -f \$_.Name, (Get-Content \$_.FullName | Measure-Object -Line).Lines }
PS

echo "--- 进程 ---"
ssh win "powershell -NoProfile -Command -" 2>/dev/null <<PS
Get-CimInstance Win32_Process | Where-Object { \$_.Name -eq 'python.exe' -and \$_.CommandLine -like '*run_experiments*' } | ForEach-Object { 'pid={0}  {1}' -f \$_.ProcessId, (\$_.CommandLine -replace '.*run_experiments', 'run_experiments') }
PS
