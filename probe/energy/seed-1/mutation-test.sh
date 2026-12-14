#!/bin/zsh
# seed-1 变异测试（规则 8：断言必须能变红；逐断言单独署名）
# M1（spec mutation M1）：kappaC 的 12 → 4 ⇒ 目标 p3_cellwise_reproduction 必红
# M-P1：fhat1 的曲率括号 +(φc(f) − φc(f−1)) 改 +(φc(f) + φc(f−1)) ⇒ 目标 p1_r_eq_DhT_fhat 必红
set -u
cd /Users/jage/AI/hofvm
P=probe/energy/seed-1/probe.lean
LOG=probe/energy/seed-1/mutation-test.log
cp "$P" /tmp/seed1_probe_backup.lean

echo "=== 变异测试日志（$(date -Iseconds)）===" > "$LOG"

# ---------- M1 ----------
echo "--- M1（spec M1）：kappaC: 1/(12h) → 1/(4h)，目标定理 p3_cellwise_reproduction 应变红 ---" >> "$LOG"
sed -i '' 's|noncomputable def kappaC (h : ℝ) : ℝ := 1 / (12 \* h)|noncomputable def kappaC (h : ℝ) : ℝ := 1 / (4 * h)|' "$P"
if grep -q 'kappaC (h : ℝ) : ℝ := 1 / (4 \* h)' "$P"; then
  echo "M1 变异已注入 ✓" >> "$LOG"
else
  echo "M1 变异注入失败 ✗" >> "$LOG"
fi
lake env lean "$P" > /tmp/seed1_mut_m1.log 2>&1
echo "M1 编译 exit=$?（预期非零）" >> "$LOG"
grep -n "error" /tmp/seed1_mut_m1.log | head -20 >> "$LOG"
echo "--- M1 目标定理逐项核对 ---" >> "$LOG"
grep -n "p3_cellwise_reproduction\|p4_moment_coeff\|p4_kappa_unique\|p1_r_eq_DhT_fhat" /tmp/seed1_mut_m1.log | grep -i "error\|unsolved" | head -10 >> "$LOG"
cp /tmp/seed1_probe_backup.lean "$P"
echo "M1 已还原" >> "$LOG"

# ---------- M-P1 ----------
echo "--- M-P1：fhat1 曲率括号 +(φc(f) − φc(f−1)) → +(φc(f) + φc(f−1))，目标定理 p1_r_eq_DhT_fhat 应变红 ---" >> "$LOG"
python3 - <<'EOF'
import re
p = 'probe/energy/seed-1/probe.lean'
s = open(p).read()
old = '''+ (phi1 h u (Sum.inr f) - phi1 h u (Sum.inr (f - 1)))'''
new = '''+ (phi1 h u (Sum.inr f) + phi1 h u (Sum.inr (f - 1)))'''
assert old in s, 'M-P1 anchor not found'
s = s.replace(old, new, 1)
open(p, 'w').write(s)
print('M-P1 mutated ok')
EOF
echo "M-P1 变异注入 exit=$?" >> "$LOG"
lake env lean "$P" > /tmp/seed1_mut_mp1.log 2>&1
echo "M-P1 编译 exit=$?（预期非零）" >> "$LOG"
grep -n "error" /tmp/seed1_mut_mp1.log | head -20 >> "$LOG"
echo "--- M-P1 目标定理逐项核对 ---" >> "$LOG"
grep -n "p1_r_eq_DhT_fhat\|p1_cell_balance\|p1_fhat_closed_form" /tmp/seed1_mut_mp1.log | grep -i "error\|unsolved" | head -10 >> "$LOG"
cp /tmp/seed1_probe_backup.lean "$P"
echo "M-P1 已还原" >> "$LOG"

# ---------- 还原后终绿 ----------
echo "--- 还原后终绿核对 ---" >> "$LOG"
lake env lean "$P" > probe/energy/seed-1/lean-build.log 2>&1
echo "终绿 exit=$?（预期 0）" >> "$LOG"
grep -c "sorryAx" probe/energy/seed-1/lean-build.log >> "$LOG" 2>/dev/null || echo "0" >> "$LOG"
echo "=== 变异测试结束 ===" >> "$LOG"
