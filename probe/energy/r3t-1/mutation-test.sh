#!/bin/zsh
# r3t-1 变异测试（规则 8：断言必须能变红，且指对位置）
# M-D2：eWinJ 的 (h^2 / 3) → (h^2 / 4)，预期 p1b_d2_boundary_half 变红。
set -u
cd "$(dirname "$0")/../../.."
SRC=probe/energy/r3t-1/probe.lean
LOG=probe/energy/r3t-1/mutation-test.log
MUT=/tmp/r3t1-mutant.lean

{
  echo "=== r3t-1 mutation test: M-D2 (eWinJ (h^2/3) -> (h^2/4)) ==="
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  sed 's/(h\^2 \/ 3) \* ((zr - zl) \/ (2 \* h\^2))\^2/(h^2 \/ 4) * ((zr - zl) \/ (2 * h^2))^2/' "$SRC" > "$MUT"
  if diff -q "$SRC" "$MUT" >/dev/null; then
    echo "KILLED-NOOP: sed 未产生任何改动（变异未注入）"; exit 1
  fi
  echo "--- mutated snippet ---"
  grep -n "h^2 / 4" "$MUT" | head -3
  echo "--- compile mutant (expect failure) ---"
  lake env lean "$MUT" > /tmp/r3t1-mutant.log 2>&1
  RC=$?
  echo "mutant exit code: $RC"
  if [ "$RC" -eq 0 ]; then
    echo "SURVIVED: 变异后仍编译通过 —— 断言没红，测试无效！"
  else
    echo "KILLED: 变异后编译失败 ✓"
    echo "--- red goals (指对位置) ---"
    grep -nE "error|unsolved goals|p1b_d2_boundary_half|p1_interior_pair_half" /tmp/r3t1-mutant.log | head -20
    grep -B2 -A8 "unsolved goals" /tmp/r3t1-mutant.log | head -40
  fi
  rm -f "$MUT"
} 2>&1 | tee "$LOG"
