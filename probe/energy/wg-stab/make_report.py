#!/usr/bin/env python3
"""从 findings.csv 生成 report.md（wg-stab NUM 验证报告）"""
import csv
import os

HERE = os.path.dirname(os.path.abspath(__file__))
rows = list(csv.reader(open(os.path.join(HERE, 'findings.csv'))))[1:]

def col(name):
    return [r for r in rows if r[1] == name]

greens = sum(1 for r in rows if r[5] == 'green')
reds = sum(1 for r in rows if r[5] == 'red')

out = []
out.append('# wg-stab NUM 验证报告（probe/energy/wg-stab）\n')
out.append('候选：弱 Galerkin 弱梯度能量 + 几何定标凸稳定项（核被稳定项填掉）。\n')
out.append(f'机器可读证据：`findings.csv`（{len(rows)} 行：green {greens} / red {reds} / n.a. {len(rows)-greens-reds}）、`probe.log`。\n')
out.append('复跑：`python3 probe.py --phase all`（纯 NumPy/SciPy/sympy，Mac 可跑，n≤64）。\n')
out.append('\n## 变异测试（先变异后断言；红=变异被杀死=断言有效）\n')
out.append('| 变异 | 观测 | 期望 | 判定 |\n|---|---|---|---|')
for r in rows:
    if r[0] == 'mut':
        out.append(f'| {r[2]} | {r[3]} | {r[4]} | {r[5]} |')
out.append('\n## 红灯断言（P1-P4）\n')
out.append('| 检查 | 指标 | 值 | 阈值 | 判定 |\n|---|---|---|---|---|')
for r in rows:
    if r[0] == 'checks':
        out.append(f'| {r[1]} | {r[2]} | {r[3]} | {r[4]} | {r[5]} |')
out.append('\n## 诚实标注\n')
out.append('- **REFUTE 裁决（2026-12）**：P1 恒等式级反号**为假，P1 判死**。机器可查反例：'
           '`refute.lean`（k=0 最小反例 u=e₃ ⇒ F̂_K+F̂_L=7/2，`lake env lean` 0 sorry、仅标准三公理）'
           '+ 本报告 k=1 见证 115/16（恒等式级反号行保持报红）。按候选 spec falsifiable 3 / M1'
           '「若判定解上反号不足（要求恒等式）⇒ 如实降级 P1」降级，不改口径。'
           '解上反号（=面方程）仍绿，但那不是恒等式级守恒。\n')
out.append('- M6a（求积降 1 个 Gauss 点）**不红**：Gauss 带宽掩盖（基线富余 1 阶）；真正欠积分（<2k 阶）才红'
           '（M6b：Gram 奇异）。求积雾区 M3 的断言应锚定 2k 阶而非默认阶。\n')
out.append('- λ₂ 记账基于胞/面系数自由度的归一化（非自然范数），斜率仅供量级参考，无阈值。\n')
open(os.path.join(HERE, 'report.md'), 'w').write('\n'.join(out) + '\n')
print('report.md written')
