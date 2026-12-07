#!/bin/sh
# 把本地 py/cim_fvm 同步到 Windows（tar over ssh，不用 scp -r）。
# 用法: scripts/win_sync.sh   [WIN_DIR=C:/temp]
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
REMOTE_DIR=${WIN_DIR:-C:/temp}
cd "$ROOT/py"
tar czf - --exclude=__pycache__ --exclude='._*' cim_fvm sipg_p2_experiment.py | ssh win "tar xzf - -C '${REMOTE_DIR}'"
echo "synced: $ROOT/py/cim_fvm -> ${REMOTE_DIR}/cim_fvm"
