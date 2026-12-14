#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
refute-counterexample.py —— aug-2 证反最小反例（精确 ℚ，一条命令可跑）
==========================================================================================
被证伪项：P3 复现（受约束极限仿射 patch test）+ 网格恒等式 Σ|σ| d⊗n̂ = 2|K|I
（spec P3「矩形、正 n 边形逐字验证成立」）。Lean 侧见 refute.lean（lake env lean 退出 0）。

最小反例 = 5 胞全矩形 patch（连通、闭曲面），中心胞 K = [0,1]² 四面全为内面
（雾区 F-B 的边界面约定争议不适用）：东邻宽 1/2、西邻宽 1、北邻高 1、南邻高 1/2。
全部数据精确 ℚ（Fraction），无浮点。

用法：python3 probe/energy/aug-2/refute-counterexample.py
"""
import importlib.util
import os

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location(
    'probe_aug2', os.path.join(HERE, 'probe.py'))
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
F = m.Frac


def sq(x0, y0, sx, sy):
    return [(F(x0), F(y0)), (F(x0) + F(sx), F(y0)),
            (F(x0) + F(sx), F(y0) + F(sy)), (F(x0), F(y0) + F(sy))]


# ---- 5 胞全矩形 patch：中心 + 4 个非均匀矩形邻居 ----
polys = [
    sq(0, 0, 1, 1),                  # 0 = 中心 K，|K| = 1
    sq(1, 0, F(1, 2), 1),            # 1 = 东邻，宽 1/2
    sq(-1, 0, 1, 1),                 # 2 = 西邻，宽 1
    sq(0, 1, 1, 1),                  # 3 = 北邻，高 1
    sq(0, F(-1, 2), 1, F(1, 2)),     # 4 = 南邻，高 1/2
]
P = m.Patch(polys, name='rect5')

# 中心胞的 4 个内面（d = 邻胞质心 − 中心质心；|σ| = 1，n̂ = 轴向单位向量）
faces0 = []
for f in P.faces:
    if f['bd']:
        continue
    if f['K'] == 0:
        faces0.append(f)
    elif f['L'] == 0:
        faces0.append({'K': 0, 'L': f['K'], 'd': (-f['d'][0], -f['d'][1]),
                       'w': f['w'], 'bd': False})


def nrm_of(dv):
    if dv[0] > 0:
        return (F(1), F(0))
    if dv[0] < 0:
        return (F(-1), F(0))
    return (F(0), F(1)) if dv[1] > 0 else (F(0), F(-1))


print('== 最小反例：5 胞全矩形 patch，中心胞面组（精确 ℚ） ==')
print('中心胞 |K| =', P.area[0])
for f in faces0:
    print('  面 d =', (str(f['d'][0]), str(f['d'][1])),
          ' n̂ =', nrm_of(f['d']), ' |σ| = 1')

# ---- (1) 网格恒等式 Σ|σ|(n̂·q) d = 2|K| q，见证 q = (1,0) ----
q = (F(1), F(0))
lhs = (F(0), F(0))
for f in faces0:
    nd = F(1) * (nrm_of(f['d'])[0] * q[0] + nrm_of(f['d'])[1] * q[1])
    lhs = (lhs[0] + nd * f['d'][0], lhs[1] + nd * f['d'][1])
rhs = (2 * P.area[0] * q[0], 2 * P.area[0] * q[1])
print()
print('恒等式 Σ|σ|(n̂·q)d =', (str(lhs[0]), str(lhs[1])),
      ' vs 2|K|q =', (str(rhs[0]), str(rhs[1])),
      ' ⇒', 'FAIL' if lhs != rhs else 'ok')

# ---- (2) 受约束极限 g-方程（E–L 第一方程），Λ = I，p = ∇u = (1,0) ----
p = (F(1), F(0))
half_sum = (F(0), F(0))
for f in faces0:
    lam = F(1) * (nrm_of(f['d'])[0] * p[0] + nrm_of(f['d'])[1] * p[1])
    half_sum = (half_sum[0] + lam * f['d'][0] / 2,
                half_sum[1] + lam * f['d'][1] / 2)
volp = (P.area[0] * p[0], P.area[0] * p[1])
gap = (volp[0] - half_sum[0], volp[1] - half_sum[1])
print('g-方程 (1/2)Σλ d =', (str(half_sum[0]), str(half_sum[1])),
      ' vs |K|Λp =', (str(volp[0]), str(volp[1])),
      ' ⇒ 缺口', (str(gap[0]), str(gap[1])),
      ' ⇒', 'FAIL' if gap != (F(0), F(0)) else 'ok')

# ---- (3) 有限 w 仿射 patch test（探针整机，u = x，mirror-weight 边界约定；
#          该约定在均匀 Cartesian 上仿射残差恰 0，对照公平）----
maxres, scale, r, *_ = m.patch_residual_monomial(P, (1, 0))
print()
print('有限 w 仿射残差 r(ū_ex) − f =', [str(x) for x in r],
      ' max|r| =', str(maxres),
      ' ⇒', 'FAIL' if maxres != 0 else 'ok')

# ---- (4) declared 红灯复现：skew2 patch（裁决 P3-skew-patch-test 同源）----
P2 = m.make_exact_patches()['skew2']
maxres2, scale2, *_ = m.patch_residual_monomial(P2, (1, 0))
print()
print('skew2 u=x: max|r|/scale =', float(maxres2) / float(scale2),
      '（裁决红灯 rel ≈ 1.636e-2 同源）')
