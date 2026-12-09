#!/bin/sh
# 收割 win 端战役产物 -> experiments/results-campaign/，逐 run commit + push gitee。
#
# 用法:
#   scripts/campaign_collect.sh               # 收一轮：把当前已完成的 run 全部交付
#   scripts/campaign_collect.sh --watch [秒]  # 循环收（默认 300s），直到 216 个 run 全本地交付
#   scripts/campaign_collect.sh --status      # 只报进度（远端/本地完成数）
#
# 交付语义：每完成一个 run —— 传回 run 目录（exact/numerical/error.png + metrics.txt + row.json）
#   -> summary.csv 追加该 run 行 -> git commit（信息含 L2/H1）-> git push（失败退避重试 3 次）。
#   summary.csv/failures.md 随每个 run 的 commit 一并入账；push 全部失败记 campaign-log.md，最后统一补推。
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
DEST="$ROOT/experiments/results-campaign"
RO=${WIN_CAMPAIGN_OUT:-C:/temp/cim_campaign}
TOTAL=$(tail -n +2 "$DEST/manifest.csv" | wc -l | tr -d ' ')
TMP=${TMPDIR:-/tmp}

remote_list() {
  ssh win "powershell -NoProfile -Command -" <<'PS'
Get-ChildItem -Path 'C:/temp/cim_campaign' -Recurse | Where-Object { $_.Name -eq 'metrics.txt' } | ForEach-Object { $_.FullName.Replace('C:\temp\cim_campaign\','').Replace('\','/').Replace('/metrics.txt','') }
PS
}

local_list() {
  find "$DEST" -name metrics.txt 2>/dev/null | sed -e "s|^$DEST/||" -e 's|/metrics.txt$||'
}

status_line() {
  rl=$(remote_list 2>/dev/null | wc -l | tr -d ' ')
  ll=$(local_list | wc -l | tr -d ' ')
  echo "campaign progress: local=$ll remote=$rl total=$TOTAL"
}

append_summary_row() {
  # $1 = relpath；从 row.json 追加一行到 summary.csv（按键去重），与 campaign.py 的 SUMMARY_COLS 对齐
  python3 - "$DEST" "$1" <<'PY'
import csv, json, os, sys
dest, rel = sys.argv[1], sys.argv[2]
cols = ["mesh","n","case","lambda","eta0","degree","h_sigma_mode","nc","h",
        "L2_recon","L2_avg","H1_broken","A1_max","smin_rel","expand_frac",
        "time_s","A2_antisym","local_residual","global_mass_residual",
        "nnz_row_mean","nnz_row_max","bandwidth"]
path = os.path.join(dest, "summary.csv")
rows = []
if os.path.exists(path):
    rows = list(csv.DictReader(open(path)))
row = json.load(open(os.path.join(dest, rel, "row.json")))
key = lambda r: (r.get("mesh"), str(r.get("n")), r.get("case"), r.get("lambda"),
                 r.get("degree"), str(r.get("eta0")), r.get("h_sigma_mode"))
if any(key(r) == key(row) for r in rows):
    sys.exit(0)
rows.append({k: row.get(k, "") for k in cols})
with open(path, "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=cols)
    w.writeheader(); w.writerows(rows)
PY
}

push_with_retry() {
  i=0
  while [ "$i" -lt 3 ]; do
    if git -C "$ROOT" push origin main >/dev/null 2>&1; then
      return 0
    fi
    i=$((i + 1))
    sleep $((5 * i))
  done
  echo "$(date '+%F %T') push failed after 3 retries (continue; 补推: git push origin main)" >> "$DEST/campaign-log.md"
  return 1
}

deliver_run() {
  rel=$1
  # rel: <degree>/<mesh>_<case>_<lambda>/n<N>
  deg=${rel%%/*}
  rest=${rel#*/}
  mcl=${rest%%/*}
  nn=${rel##*/}
  mesh=$(echo "$mcl" | cut -d_ -f1)
  case=$(echo "$mcl" | cut -d_ -f2)
  lam=$(echo "$mcl" | cut -d_ -f3)
  n=${nn#n}
  L2=$(sed -n 's/^L2_recon=//p' "$DEST/$rel/metrics.txt")
  H1=$(sed -n 's/^H1_broken=//p' "$DEST/$rel/metrics.txt")
  append_summary_row "$rel"
  git -C "$ROOT" add -- "experiments/results-campaign/$rel" "experiments/results-campaign/summary.csv"
  git -C "$ROOT" commit -q -m "campaign: $deg $mesh $case $lam n=$n (L2=$L2, H1=$H1)" -- \
    "experiments/results-campaign/$rel" "experiments/results-campaign/summary.csv" || true
  push_with_retry && echo "  delivered+pushed: $rel  L2=$L2 H1=$H1" \
                  || echo "  delivered, push pending: $rel"
}

collect_cycle() {
  remote_list | LC_ALL=C sort > "$TMP/camp_rem.txt"
  local_list | LC_ALL=C sort > "$TMP/camp_loc.txt"
  NEW=$(comm -23 "$TMP/camp_rem.txt" "$TMP/camp_loc.txt" || true)
  if [ -z "$NEW" ]; then
    echo "[collect] nothing new"
    status_line
    return 0
  fi
  cnt=$(echo "$NEW" | wc -l | tr -d ' ')
  echo "[collect] $cnt new run(s) on win, transferring (zip+base64, batched) ..."
  echo "$NEW" > "$TMP/camp_new.txt"
  # 分批回传（每批 <=12 个 run），单次 tar+base64，不用 scp -r
  split -l 12 "$TMP/camp_new.txt" "$TMP/camp_batch_"
  for bf in "$TMP"/camp_batch_*; do
    paths=""
    while IFS= read -r rel; do
      [ -n "$rel" ] && paths="$paths cim_campaign/$rel"
    done < "$bf"
    ssh win "tar -C C:/temp -czf C:/temp/camp_batch.tgz $paths"
    ssh win "powershell -NoProfile -Command -" <<'PS' > "$TMP/camp_batch.b64"
[Console]::Out.Write([Convert]::ToBase64String([IO.File]::ReadAllBytes('C:/temp/camp_batch.tgz')))
PS
    python3 -c "import sys,base64; open('$TMP/camp_batch.tgz','wb').write(base64.b64decode(sys.stdin.read()))" < "$TMP/camp_batch.b64"
    tar xzf "$TMP/camp_batch.tgz" --strip-components=1 -C "$DEST"
    rm -f "$bf" "$TMP/camp_batch.b64" "$TMP/camp_batch.tgz"
  done
  # 逐 run 交付（顺序与 manifest 一致）
  python3 - "$DEST" "$TMP/camp_new.txt" <<'PY' > "$TMP/camp_new_sorted.txt"
import csv, sys
dest, newfile = sys.argv[1], sys.argv[2]
order = {r["relpath"]: int(r["run_id"]) for r in csv.DictReader(open(dest + "/manifest.csv"))}
new = [l.strip() for l in open(newfile) if l.strip()]
for rel in sorted(new, key=lambda r: order.get(r, 10**9)):
    print(rel)
PY
  while IFS= read -r rel; do
    [ -n "$rel" ] && deliver_run "$rel"
  done < "$TMP/camp_new_sorted.txt"
  # failures.md 同步入账
  ssh win "powershell -NoProfile -Command -" <<'PS' > "$DEST/failures.md.raw" 2>/dev/null || true
Get-Content 'C:/temp/cim_campaign/failures.md'
PS
  if [ -s "$DEST/failures.md.raw" ]; then
    mv "$DEST/failures.md.raw" "$DEST/failures.md"
    git -C "$ROOT" add -- experiments/results-campaign/failures.md
    git -C "$ROOT" commit -q -m "campaign: failures.md update" -- experiments/results-campaign/failures.md || true
    push_with_retry || true
  else
    rm -f "$DEST/failures.md.raw"
  fi
  status_line
}

case "${1:-}" in
  --status)
    status_line
    ;;
  --watch)
    interval=${2:-300}
    while :; do
      collect_cycle || true
      ll=$(local_list | wc -l | tr -d ' ')
      if [ "$ll" -ge "$TOTAL" ]; then
        echo "[watch] all $TOTAL runs delivered locally"
        break
      fi
      sleep "$interval"
    done
    ;;
  *)
    collect_cycle
    ;;
esac
