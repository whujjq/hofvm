#!/usr/bin/env bash
# check-drift.sh —— 文档-代码一致性对账（每周或大改动后跑一次）
# 纪律来源：README §6；历史教训：3162 jobs 陈旧数、19 个模块漏登记、
# 三套编号撞名、n=16/n=32 笔误矛盾、H1-H13 与账本口径漂移。
# 用法：bash scripts/check-drift.sh   （退出码 0 = 全绿；1 = 有 FAIL）
set -u
cd "$(dirname "$0")/.."
FAIL=0
warn() { echo "WARN  $*"; }
fail() { echo "FAIL  $*"; FAIL=1; }
ok()   { echo "OK    $*"; }

echo "== 1. 文档引用的 HOFVM/*.lean 文件是否存在 =="
for f in $(grep -ohE 'HOFVM/[A-Za-z0-9_]+\.lean' README.md docs/*.md | sort -u); do
  [ -f "$f" ] && ok "$f" || fail "$f 被引用但不存在"
done

echo "== 2. theorem-tree 登记的模块是否都在 HOFVM/ 里 =="
for f in $(grep -ohE '`HOFVM/[A-Za-z0-9_]+\.lean`' docs/theorem-tree.md | tr -d '\`' | sort -u); do
  [ -f "$f" ] && ok "$f" || fail "$f 在 theorem-tree 登记但不存在"
done

echo "== 3. HOFVM/ 实际模块是否都在 theorem-tree 登记（含无后缀写法） =="
for f in HOFVM/*.lean; do
  b=$(basename "$f" .lean)
  grep -q "$b" docs/theorem-tree.md || warn "$f 未登记进 theorem-tree（新入库？）"
done

echo "== 4. sorry/admit 扫描（排除注释散文与 sorryAx；真 usage 进 FAIL） =="
SUSPECT=$(grep -rnE '\b(sorry|admit)\b' HOFVM/ --include='*.lean' \
  | grep -vE 'sorryAx|0 sorry|无 sorry|sorry/admit|\bsorry\b[^a-z]*(字样|禁|不许|出现)|^.*:--|。|：.*sorry' \
  | grep -vE ':\s*--' || true)
if [ -n "$SUSPECT" ]; then
  fail "HOFVM/ 发现疑似 sorry/admit 实际 usage："; echo "$SUSPECT" | head -5
else
  ok "HOFVM/ 无 sorry/admit（注释提及已滤除）"
fi

echo "== 5. 重复标题扫描（同文件同级标题重名 = 编号撞车风险；用 Python 判重，避开 macOS sort/uniq 的多字节怪癖） =="
python3 - <<'EOF' || FAIL=1
import re, glob
from collections import Counter
found = False
for f in ['README.md'] + sorted(glob.glob('docs/*.md')):
    heads = [l for l in open(f, encoding='utf-8').read().splitlines() if re.match(r'^#{2,3} ', l)]
    for h, n in Counter(heads).items():
        if n > 1:
            found = True
            print(f'WARN  {f} 重复标题 x{n}: {h}')
if not found:
    print('OK    无重复标题')
EOF

echo "== 6. TODO/FIXME 清单（应随交付递减） =="
grep -rn 'TODO\|FIXME' README.md docs/*.md paper/main.tex 2>/dev/null | grep -v check-drift | sed 's/^/  /'

echo "== 7. import 依赖图（环检测 + 孤岛清单） =="
python3 - <<'EOF' || FAIL=1
import re, glob, os
text = open('HOFVM/Basic.lean', encoding='utf-8')  # 占位，确保 HOFVM 可读
text.close()
mods = {}
for f in sorted(glob.glob('HOFVM/*.lean')):
    name = os.path.basename(f)[:-5]
    mods[name] = {m.group(1)[6:] for line in open(f, encoding='utf-8')
                  if (m := re.match(r'^import\s+(HOFVM\.\S+)', line))}
# DFS 环检测
WHITE, GRAY, BLACK = 0, 1, 2
color = {m: WHITE for m in mods}; cycles = []
def dfs(v, path):
    color[v] = GRAY
    for w in mods[v]:
        if w not in mods: continue
        if color[w] == GRAY: cycles.append(path + [w])
        elif color[w] == WHITE: dfs(w, path + [w])
    color[v] = BLACK
for m in mods:
    if color[m] == WHITE: dfs(m, [m])
if cycles:
    print('FAIL  import 环:', cycles); raise SystemExit(1)
print('OK    import 图无环（DAG）')
imported_by = {m: set() for m in mods}
for a, bs in mods.items():
    for b in bs:
        if b in mods: imported_by[b].add(a)
islands = sorted(m for m in mods if not mods[m] and not imported_by[m])
if islands:
    print('WARN  孤岛模块（零内部边，确认是否应在依赖树上）:', ', '.join(islands))
roots = sorted(m for m in mods if not imported_by[m])
print(f'INFO  根节点 {len(roots)}，叶子 {sum(1 for m in mods if not mods[m])}，模块 {len(mods)}，边 {sum(len(v & mods.keys()) for v in mods.values())}')
EOF
echo "== 8. 关键计数快照（人工核对是否过期） =="
echo "  HOFVM 文件数: $(ls HOFVM/*.lean | wc -l | tr -d ' ')"
echo "  lake build 最近一次 jobs 数（README 应与此一致）: 见 README §2.2"
git log --oneline -1 | sed 's/^/  HEAD: /'

echo
[ "$FAIL" -eq 0 ] && echo "== 全绿（WARN 需人工过目） ==" || echo "== 有 FAIL，逐条修复后重跑 =="
exit $FAIL
