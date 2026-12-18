# pf-rt-polygon-macro 数值验证报告（2026-12-18）

候选：`pf-rt-polygon-macro-v1`（cell-centered 多边形宏观 RT/FVE；参数清单为空）。

- 规格哈希（本次）：`0c150109f5f6e422a30d8f37ce76cce202c64cbd4e4cc04d8805c340a66ae12c`；上一版哈希：`84b2cbda74aa31dc29a3caf82cbe4b67b977547b3c342573ac5d10a23d253b2b`。
- 合同：`hofvm-problem-contract-v2`；通道：NUM；证据等级：E0+E1；无 Lean 收敛证明。
- 参数清单：空（无 penalty/stabilization/weights/thresholds；`quadrature_extra` 已移出方案构造器）。
- 运行完整性：`partial=False`；错误数=0；总运行 100.6s。

## 结论摘要（先看红行）

1. **预注册 §7.3 精确性：r=2 通过，r=1 通量红线。** 在 `nonconvex_l_hanging`、`hanging`、`voronoi_mixed` 三个网格族、`poly2_iso/poly2_aniso`、四种边界划分上，r=2 的通量与压力均达到 ~1e-12–1e-14；r=1 的 24 行通量均未达到 2e-8，压力为预期的 P1 投影误差（~1e-2），宏观平衡/KKT 残差仍为 ~1e-13。
2. **按网格分类的 `h — L2 — H1 — 收敛阶` 主表见 §7。** 压力 **L2** 拟合阶为 r+1（hanging ~1.98/~3.01，voronoi ~1.96/~3.02）；压力破片 **H1** 范数拟合阶为 r（~1.01/~2.00 与 ~0.99/~1.99）；**通量 L2** 拟合阶为 r（~0.99/~2.00），故预注册 E1 仅压力 L2 目标通过、通量 r+1 目标为红行。H1 是本次新增诊断量，不替代预注册目标；未做结果依赖调参。
3. **分离实现正确性与预注册目标：** 诊断性 `poly1`（线性精确解，u∈P1(K)）在 r=1/2 下通量与压力均 ~1e-14；诊断性共形细网格 RT（同一辅助三角网格、细网格 P_r 压力）压力/通量均为 r+1。两者仅作诊断归因，不替代预注册目标。
4. **守恒/SPD/核：** poly2 的宏观平衡、任意状态 harness 恒等式、辅助内面抵消、P0 关联审计均通过；小网格片上 `W_ff` 正定、Dirichlet/mixed 广义 Schur 正定、纯 Neumann 恰有一个数值零模且对应常压力核，gauge 积分 ~1e-16，压力 Gram 块 SPD，最高压力模态扰动改变通量并破坏 r=2 精确性。
5. **旧适配器范围拒绝 vs 新宏观行为：** 三个旧工具对非协调多边形网格均抛出明确 `ValueError`（范围拒绝）；新宏观适配器在这些网格上均可装配/求解，记录于 §2。
6. **Voronoi level-3 修复：** 固定 12 位小数的顶点恒等键（仅用于共享 clip 交点识别）；level 0–2 与旧 13 位键逐位一致，level 3 顶点数 1156→1154（仅合并 ~1e-16 的数值同一点），level 3 现可构建（576 cells）。这是网格生成器的固定恒等规则，不是方案参数或几何修复容差。
7. **源项求积口径：** 宏观平衡残差使用装配宏观载荷（`f_macro=T^T f_fine` 的常压力行）；通用 harness 的 `cell_balance_from_flux` 用多边形 `min_degree=8` 求积，在多项式源（poly2）上完全一致，在非多项式源上的差异作为求积口径诊断单列（§5），不当作守恒缺陷。
8. **边界：** 有限 E0/E1 证据；不声称网格一致 SPD/收敛定理、任意多边形普适定理、条件数界或新颖性。

## 1. 参数与诊断边界

- 方案构造器签名：`(self, degree: 'int' = 1, spec_hash: 'str' = 'pf-rt-polygon-macro-v1')`；参数：`['degree', 'spec_hash']`。
- 传入 `quadrature_extra` 被拒绝：`True`（PFRTPolygonMacroAdapter.__init__() got an unexpected keyword argument 'quadrature_extra'）。
- 锁定规则：辅助三角求积 `max(10, 2*r+6)`；边界边 `max(12, 2*r+4)`；误差积分 `2*r+8`；压力基为居中/缩放总次数 P_r，中心=顶点均值、尺度=顶点最大两两距离，`h_K` 无自由参数。
- `+4` 辅助规则只通过 `quadrature_sensitivity_adapter(degree)` 可达：r=1 规则 14、r=2 规则 14（默认 10/10）；默认路径 dof_map 标记 diagnostic=False，诊断路径标记=True。
- 规格文本本次仅更新：(i) Voronoi 顶点恒等键；(ii) 平衡残差源项口径；(iii) `+4` 仅诊断；预注册数值目标未改动。候选与 probe 两份 spec 逐字节一致。

## 2. 范围对照（旧格式拒绝 vs 新宏观行为）

| 网格 | old tool | 结果 | 异常/说明 |
|---|---|---|---|
| nonconvex_l_hanging | PFRTTriAdapter | 拒绝（ValueError） | ValueError: pf-rt-tri requires triangular cells |
| nonconvex_l_hanging | PFRTQuadAdapter | 拒绝（ValueError） | ValueError: pf-rt-quad requires quadrilateral cells; cell 0 has 7 vertices |
| nonconvex_l_hanging | centroid_dual_quad_mesh | 拒绝（ValueError） | ValueError: centroid vertex dual requires a pure quadrilateral primal mesh |
| nonconvex_l_hanging | 新宏观 r=1 | 装配/求解成功 | n_cells=3, n_pressure=9, P=7.357e-02, Q=7.593e-01 |
| nonconvex_l_hanging | 新宏观 r=2 | 装配/求解成功 | n_cells=3, n_pressure=18, P=1.188e-14, Q=4.202e-13 |
| hanging_level0 | PFRTTriAdapter | 拒绝（ValueError） | ValueError: pf-rt-tri requires triangular cells |
| hanging_level0 | PFRTQuadAdapter | 拒绝（ValueError） | ValueError: pf-rt-quad requires quadrilateral cells; cell 0 has 5 vertices |
| hanging_level0 | centroid_dual_quad_mesh | 拒绝（ValueError） | ValueError: centroid vertex dual requires a pure quadrilateral primal mesh |
| hanging_level0 | 新宏观 r=1 | 装配/求解成功 | n_cells=10, n_pressure=30, P=2.037e-02, Q=3.107e-01 |
| hanging_level0 | 新宏观 r=2 | 装配/求解成功 | n_cells=10, n_pressure=60, P=2.290e-15, Q=8.493e-14 |
| voronoi_mixed_level0 | PFRTTriAdapter | 拒绝（ValueError） | ValueError: pf-rt-tri requires triangular cells |
| voronoi_mixed_level0 | PFRTQuadAdapter | 拒绝（ValueError） | ValueError: pf-rt-quad requires quadrilateral cells; cell 1 has 6 vertices |
| voronoi_mixed_level0 | centroid_dual_quad_mesh | 拒绝（ValueError） | ValueError: centroid vertex dual requires a pure quadrilateral primal mesh |
| voronoi_mixed_level0 | 新宏观 r=1 | 装配/求解成功 | n_cells=9, n_pressure=27, P=1.437e-02, Q=4.001e-01 |
| voronoi_mixed_level0 | 新宏观 r=2 | 装配/求解成功 | n_cells=9, n_pressure=54, P=2.001e-14, Q=1.691e-12 |

旧适配器的异常是声明的范围控制，不是本候选缺陷；新宏观适配器对非协调/凹多边形/混合边数网格均可工作。

## 3. 网格质量、拓扑与辅助三角化

### 3.1 原多边形网格质量

| family | lv | cells | faces | edge histogram | area | min d²/A | max d²/A | max edge ratio | angle min/max | collinear | true hanging |
|---|---:|---:|---:|---|---:|---:|---:|---:|---|---:|---:|
| hanging | 0 | 10 | 27 | `{'4': 8, '5': 2}` | 1.000000000000 | 2.000 | 2.000 | 2.0 | 90.00/180.0 | 2 | 2 |
| hanging | 1 | 40 | 94 | `{'4': 36, '5': 4}` | 1.000000000000 | 2.000 | 2.000 | 2.0 | 90.00/180.0 | 4 | 4 |
| hanging | 2 | 160 | 348 | `{'4': 152, '5': 8}` | 1.000000000000 | 2.000 | 2.000 | 2.0 | 90.00/180.0 | 8 | 8 |
| hanging | 3 | 640 | 1336 | `{'4': 624, '5': 16}` | 1.000000000000 | 2.000 | 2.000 | 2.0 | 90.00/180.0 | 16 | 16 |
| hanging | 4 | 2560 | 5232 | `{'4': 2528, '5': 32}` | 1.000000000000 | 2.000 | 2.000 | 2.0 | 90.00/180.0 | 32 | 32 |
| graded_hanging | 0 | 10 | 27 | `{'4': 8, '5': 2}` | 1.000000000000 | 2.000 | 7.143 | 7.0 | 90.00/180.0 | 2 | 2 |
| graded_hanging | 1 | 40 | 94 | `{'4': 36, '5': 4}` | 1.000000000000 | 2.000 | 15.067 | 15.0 | 90.00/180.0 | 4 | 4 |
| graded_hanging | 2 | 160 | 348 | `{'4': 152, '5': 8}` | 1.000000000000 | 2.000 | 31.032 | 31.0 | 90.00/180.0 | 8 | 8 |
| graded_hanging | 3 | 640 | 1336 | `{'4': 624, '5': 16}` | 1.000000000000 | 2.000 | 63.016 | 63.0 | 90.00/180.0 | 16 | 16 |
| voronoi_mixed | 0 | 9 | 28 | `{'4': 3, '5': 4, '6': 2}` | 1.000000000000 | 1.878 | 2.422 | 48.8 | 68.86/146.6 | 0 | 0 |
| voronoi_mixed | 1 | 36 | 109 | `{'4': 8, '5': 10, '6': 14, '7': 4}` | 1.000000000000 | 1.696 | 2.428 | 155.2 | 71.10/150.7 | 0 | 0 |
| voronoi_mixed | 2 | 144 | 433 | `{'4': 18, '5': 47, '6': 51, '7': 19, '8': 9}` | 1.000000000000 | 1.583 | 2.475 | 414.0 | 70.13/151.3 | 0 | 0 |
| voronoi_mixed | 3 | 576 | 1729 | `{'4': 31, '5': 176, '6': 243, '7': 108, '8': 18}` | 1.000000000000 | 1.633 | 2.512 | 714.4 | 67.51/152.8 | 0 | 0 |
| nonconvex_l_hanging | 0 | 3 | 11 | `{'4': 2, '7': 1}` | 1.000000000000 | 2.500 | 2.667 | 4.0 | 90.00/270.0 | 1 | 1 |

### 3.2 辅助三角化质量与拓扑审计

| family | lv | r | aux tris | aux internal faces | min detJ | min tri angle | max tri angle | max tri edge ratio | audit all |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| hanging | 0 | 1 | 22 | 12 | 6.250e-02 | 18.43 | 116.6 | 2.83 | True |
| hanging | 0 | 2 | 22 | 12 | 6.250e-02 | 18.43 | 116.6 | 2.83 | True |
| hanging | 1 | 1 | 84 | 44 | 1.562e-02 | 18.43 | 116.6 | 2.83 | True |
| hanging | 1 | 2 | 84 | 44 | 1.562e-02 | 18.43 | 116.6 | 2.83 | True |
| hanging | 2 | 1 | 328 | 168 | 3.906e-03 | 18.43 | 116.6 | 2.83 | True |
| hanging | 2 | 2 | 328 | 168 | 3.906e-03 | 18.43 | 116.6 | 2.83 | True |
| hanging | 3 | 1 | 1296 | 656 | 9.766e-04 | 18.43 | 116.6 | 2.83 | True |
| hanging | 3 | 2 | 1296 | 656 | 9.766e-04 | 18.43 | 116.6 | 2.83 | True |
| hanging | 4 | 1 | 5152 | 2592 | 2.441e-04 | 18.43 | 116.6 | 2.83 | True |
| hanging | 4 | 2 | 5152 | 2592 | 2.441e-04 | 18.43 | 116.6 | 2.83 | True |
| graded_hanging | 0 | 1 | 22 | 12 | 1.562e-02 | 8.13 | 150.3 | 7.07 | True |
| graded_hanging | 0 | 2 | 22 | 12 | 1.562e-02 | 8.13 | 150.3 | 7.07 | True |
| graded_hanging | 1 | 1 | 84 | 44 | 2.197e-03 | 3.81 | 141.3 | 15.03 | True |
| graded_hanging | 1 | 2 | 84 | 44 | 2.197e-03 | 3.81 | 141.3 | 15.03 | True |
| graded_hanging | 2 | 1 | 328 | 168 | 2.441e-04 | 1.85 | 137.9 | 31.02 | True |
| graded_hanging | 2 | 2 | 328 | 168 | 2.441e-04 | 1.85 | 137.9 | 31.02 | True |
| graded_hanging | 3 | 1 | 1296 | 656 | 1.526e-05 | 0.91 | 136.4 | 63.01 | True |
| graded_hanging | 3 | 2 | 1296 | 656 | 1.526e-05 | 0.91 | 136.4 | 63.01 | True |
| voronoi_mixed | 0 | 1 | 26 | 17 | 1.718e-03 | 0.85 | 146.6 | 45.00 | True |
| voronoi_mixed | 0 | 2 | 26 | 17 | 1.718e-03 | 0.85 | 146.6 | 45.00 | True |
| voronoi_mixed | 1 | 1 | 122 | 86 | 1.833e-04 | 0.35 | 141.9 | 162.66 | True |
| voronoi_mixed | 1 | 2 | 122 | 86 | 1.833e-04 | 0.35 | 141.9 | 162.66 | True |
| voronoi_mixed | 2 | 1 | 530 | 386 | 1.725e-05 | 0.10 | 149.6 | 544.33 | True |
| voronoi_mixed | 2 | 2 | 530 | 386 | 1.725e-05 | 0.10 | 149.6 | 544.33 | True |
| voronoi_mixed | 3 | 1 | 2210 | 1634 | 1.544e-06 | 0.05 | 150.8 | 755.26 | True |
| voronoi_mixed | 3 | 2 | 2210 | 1634 | 1.544e-06 | 0.05 | 150.8 | 755.26 | True |
| nonconvex_l_hanging | 0 | 1 | 9 | 6 | 1.250e-01 | 7.13 | 146.3 | 4.47 | True |
| nonconvex_l_hanging | 0 | 2 | 9 | 6 | 1.250e-01 | 7.13 | 146.3 | 4.47 | True |

拓扑审计共 28 次（所有网格族/层 × r=1,2），全部通过=True：宏观/辅助面积均为 1（最大面积差 1.22e-15），宏观面积正=True、辅助 detJ 正=True，原始面映射/边界标签/关联错配=0/0，辅助非流形面=0，归属错配=0。详细审计字段（含显式宏观归属、辅助内面双边反向关联、原始面→辅助面映射完整）见 `results.json` 的 `topology`。

### 3.3 Voronoi 顶点恒等键审计

| lv | sites | vertices 13 dec | vertices 12 dec | cells | old build | new build | bit-identical 0–2 | near-zero pairs | min nonzero dist |
|---:|---:|---:|---:|---:|---|---|---|---:|---:|
| 0 | 9 | 20 | 20 | 9 | ok | ok | True | 32 | - |
| 1 | 36 | 74 | 74 | 36 | ok | ok | True | 170 | - |
| 2 | 144 | 290 | 290 | 144 | ok | ok | True | 770 | - |
| 3 | 576 | 1156 | 1154 | 576 | FAIL: boundary face midpoint [0.41975296 0.23180798] is not on the unit-square boundary | ok | False | 3266 | 5.831e-05 |

旧 13 位键在 level 3 把两对相距 ~1e-16 的同一点拆成不同顶点，导致 8 个单侧“边界”面构造失败；固定 12 位键仅合并这些数值同一点（最小不同顶点距离仍为 5.83e-5），level 0–2 的顶点/单元与旧键逐位相同。

## 4. 精确性（预注册 §7.3 + 诊断）

### 4.1 预注册 `poly2_iso/poly2_aniso` 结果（全 48 行，红行保留）

| mesh | r | problem | boundary | P L2 | Q L2 | cell balance | global | harness | status |
|---|---:|---|---|---:|---:|---:|---:|---:|---|
| nonconvex_l_hanging | 1 | poly2_iso | dirichlet | 7.357e-02 | 7.593e-01 | 1.03e-14 | -4.66e-15 | 2.01e-14 | RED: flux_exactness_red |
| nonconvex_l_hanging | 1 | poly2_iso | neumann | 6.908e-02 | 5.890e-01 | 2.66e-14 | -2.89e-15 | 5.33e-14 | RED: flux_exactness_red |
| nonconvex_l_hanging | 1 | poly2_iso | mixed_lr | 6.882e-02 | 6.317e-01 | 3.20e-14 | 4.20e-14 | 3.79e-14 | RED: flux_exactness_red |
| nonconvex_l_hanging | 1 | poly2_iso | mixed_bl | 7.301e-02 | 6.160e-01 | 7.09e-14 | 6.20e-14 | 8.02e-14 | RED: flux_exactness_red |
| nonconvex_l_hanging | 1 | poly2_aniso | dirichlet | 1.321e-01 | 1.518e+00 | 9.86e-14 | 1.11e-13 | 1.32e-13 | RED: flux_exactness_red |
| nonconvex_l_hanging | 1 | poly2_aniso | neumann | 1.116e-01 | 1.028e+00 | 1.28e-13 | 4.44e-16 | 2.56e-13 | RED: flux_exactness_red |
| nonconvex_l_hanging | 1 | poly2_aniso | mixed_lr | 1.339e-01 | 1.195e+00 | 1.69e-14 | -1.11e-14 | 3.38e-14 | RED: flux_exactness_red |
| nonconvex_l_hanging | 1 | poly2_aniso | mixed_bl | 1.311e-01 | 1.380e+00 | 2.19e-13 | -1.77e-13 | 4.39e-13 | RED: flux_exactness_red |
| nonconvex_l_hanging | 2 | poly2_iso | dirichlet | 1.188e-14 | 4.202e-13 | 4.82e-13 | -1.99e-13 | 8.48e-13 | PASS |
| nonconvex_l_hanging | 2 | poly2_iso | neumann | 3.463e-14 | 5.509e-13 | 2.43e-13 | -2.89e-15 | 4.73e-13 | PASS |
| nonconvex_l_hanging | 2 | poly2_iso | mixed_lr | 8.965e-15 | 6.784e-13 | 7.17e-13 | -2.51e-13 | 1.43e-12 | PASS |
| nonconvex_l_hanging | 2 | poly2_iso | mixed_bl | 2.940e-14 | 4.507e-13 | 1.09e-12 | 1.46e-12 | 1.10e-12 | PASS |
| nonconvex_l_hanging | 2 | poly2_aniso | dirichlet | 2.628e-14 | 1.090e-12 | 3.31e-12 | -3.05e-12 | 6.63e-12 | PASS |
| nonconvex_l_hanging | 2 | poly2_aniso | neumann | 6.041e-14 | 9.642e-13 | 7.46e-13 | 4.44e-16 | 1.49e-12 | PASS |
| nonconvex_l_hanging | 2 | poly2_aniso | mixed_lr | 3.654e-14 | 1.691e-12 | 1.36e-12 | 1.66e-12 | 1.70e-12 | PASS |
| nonconvex_l_hanging | 2 | poly2_aniso | mixed_bl | 8.826e-14 | 1.361e-12 | 2.19e-12 | -3.44e-12 | 4.39e-12 | PASS |
| hanging | 1 | poly2_iso | dirichlet | 2.037e-02 | 3.107e-01 | 5.47e-14 | 1.39e-13 | 7.22e-14 | RED: flux_exactness_red |
| hanging | 1 | poly2_iso | neumann | 2.054e-02 | 2.836e-01 | 9.16e-15 | 6.04e-16 | 1.57e-14 | RED: flux_exactness_red |
| hanging | 1 | poly2_iso | mixed_lr | 2.053e-02 | 2.869e-01 | 2.64e-14 | 1.70e-14 | 5.27e-14 | RED: flux_exactness_red |
| hanging | 1 | poly2_iso | mixed_bl | 2.160e-02 | 2.922e-01 | 2.59e-14 | -3.05e-14 | 5.18e-14 | RED: flux_exactness_red |
| hanging | 1 | poly2_aniso | dirichlet | 2.616e-02 | 5.222e-01 | 3.91e-14 | -8.13e-14 | 7.82e-14 | RED: flux_exactness_red |
| hanging | 1 | poly2_aniso | neumann | 2.886e-02 | 4.006e-01 | 7.99e-15 | 1.11e-16 | 1.60e-14 | RED: flux_exactness_red |
| hanging | 1 | poly2_aniso | mixed_lr | 2.667e-02 | 4.489e-01 | 6.48e-14 | -5.10e-14 | 1.30e-13 | RED: flux_exactness_red |
| hanging | 1 | poly2_aniso | mixed_bl | 3.121e-02 | 4.778e-01 | 2.35e-14 | 1.89e-15 | 3.89e-14 | RED: flux_exactness_red |
| hanging | 2 | poly2_iso | dirichlet | 2.290e-15 | 8.493e-14 | 2.18e-13 | 1.81e-13 | 3.51e-13 | PASS |
| hanging | 2 | poly2_iso | neumann | 2.652e-15 | 7.147e-14 | 9.74e-14 | 6.04e-16 | 1.95e-13 | PASS |
| hanging | 2 | poly2_iso | mixed_lr | 2.186e-15 | 9.991e-14 | 2.54e-13 | 5.74e-14 | 3.97e-13 | PASS |
| hanging | 2 | poly2_iso | mixed_bl | 3.168e-15 | 7.921e-14 | 1.05e-13 | -1.02e-13 | 2.10e-13 | PASS |
| hanging | 2 | poly2_aniso | dirichlet | 2.046e-14 | 3.842e-13 | 3.52e-13 | -2.22e-13 | 7.05e-13 | PASS |
| hanging | 2 | poly2_aniso | neumann | 2.911e-14 | 3.876e-13 | 6.37e-13 | 1.11e-16 | 1.27e-12 | PASS |
| hanging | 2 | poly2_aniso | mixed_lr | 2.408e-14 | 3.268e-13 | 1.68e-13 | 3.95e-13 | 2.11e-13 | PASS |
| hanging | 2 | poly2_aniso | mixed_bl | 3.142e-14 | 2.442e-13 | 1.91e-13 | -1.33e-13 | 3.83e-13 | PASS |
| voronoi_mixed | 1 | poly2_iso | dirichlet | 1.437e-02 | 4.001e-01 | 8.62e-14 | -7.56e-15 | 1.30e-13 | RED: flux_exactness_red |
| voronoi_mixed | 1 | poly2_iso | neumann | 1.580e-02 | 3.513e-01 | 2.36e-14 | -2.53e-15 | 4.73e-14 | RED: flux_exactness_red |
| voronoi_mixed | 1 | poly2_iso | mixed_lr | 1.314e-02 | 3.805e-01 | 9.10e-14 | 4.12e-14 | 1.60e-13 | RED: flux_exactness_red |
| voronoi_mixed | 1 | poly2_iso | mixed_bl | 2.122e-02 | 3.849e-01 | 5.62e-14 | 1.75e-14 | 1.11e-13 | RED: flux_exactness_red |
| voronoi_mixed | 1 | poly2_aniso | dirichlet | 1.611e-02 | 4.536e-01 | 4.29e-14 | -4.16e-14 | 8.57e-14 | RED: flux_exactness_red |
| voronoi_mixed | 1 | poly2_aniso | neumann | 1.748e-02 | 3.812e-01 | 2.08e-14 | 4.44e-16 | 3.25e-14 | RED: flux_exactness_red |
| voronoi_mixed | 1 | poly2_aniso | mixed_lr | 1.769e-02 | 4.068e-01 | 9.51e-14 | -2.71e-14 | 1.90e-13 | RED: flux_exactness_red |
| voronoi_mixed | 1 | poly2_aniso | mixed_bl | 1.654e-02 | 4.046e-01 | 1.99e-13 | -1.82e-14 | 3.74e-13 | RED: flux_exactness_red |
| voronoi_mixed | 2 | poly2_iso | dirichlet | 2.001e-14 | 1.691e-12 | 1.59e-12 | 3.03e-12 | 1.72e-12 | PASS |
| voronoi_mixed | 2 | poly2_iso | neumann | 3.666e-14 | 2.304e-12 | 4.38e-13 | -2.53e-15 | 8.75e-13 | PASS |
| voronoi_mixed | 2 | poly2_iso | mixed_lr | 2.677e-14 | 1.909e-12 | 1.28e-12 | 5.48e-14 | 2.56e-12 | PASS |
| voronoi_mixed | 2 | poly2_iso | mixed_bl | 3.028e-14 | 3.260e-12 | 6.67e-13 | 8.63e-14 | 1.04e-12 | PASS |
| voronoi_mixed | 2 | poly2_aniso | dirichlet | 9.664e-14 | 4.079e-12 | 1.26e-11 | 8.31e-12 | 1.53e-11 | PASS |
| voronoi_mixed | 2 | poly2_aniso | neumann | 7.561e-14 | 6.495e-12 | 9.71e-12 | 4.44e-16 | 1.94e-11 | PASS |
| voronoi_mixed | 2 | poly2_aniso | mixed_lr | 1.019e-13 | 2.450e-12 | 6.84e-12 | 5.92e-13 | 1.16e-11 | PASS |
| voronoi_mixed | 2 | poly2_aniso | mixed_bl | 1.331e-13 | 2.742e-12 | 3.18e-12 | 4.03e-13 | 4.69e-12 | PASS |

汇总：r=2 通量精确=True、r=2 压力精确=True、r=2 宏观平衡=True、r=2 KKT=True；r=1 通量精确=False（红行 24），r=1 压力投影非零=True（符合预期，不算失败）；全部宏观平衡=True。

**r=1 通量红行的数学解释：** 精确通量 `q*` 满足宏观约束（已核对 `B_macro^T c_exact - f_macro ≈ 1e-13`），但 r=1 时精确压力 `u*` 是二次多项式，不属于宏观 `P1(K)`；离散驻值条件需要 `u_h` 在细网格上逼近 `u*` 到 `L2` 投影，而宏观 P1 无法做到，故 `q_h` 不是精确通量。r=2 时 `u*∈P2(K)`，故通量/压力均为机器精度。该解释把“实现正确性”与“预注册目标在宏观 P1 下不可达”分开。

### 4.2 诊断：`poly1` 线性精确解（非替代目标）

在 `nonconvex_l_hanging`、`hanging`、`voronoi_mixed` 上以线性 `u`（u∈P1(K)）做同样边界/阶数检查，r=1 通量与压力均应近机器精度；用于确认耳切/RT/Piola/T 转移/装配实现正确。

| mesh | r | max P L2 (all kinds/boundaries) | max Q L2 | all pass |
|---|---:|---:|---:|---|
| nonconvex_l_hanging | 1 | 3.88e-15 | 3.90e-14 | True |
| nonconvex_l_hanging | 2 | 3.54e-14 | 6.89e-13 | True |
| hanging | 1 | 7.96e-16 | 8.65e-15 | True |
| hanging | 2 | 8.49e-15 | 1.33e-13 | True |
| voronoi_mixed | 1 | 3.90e-15 | 3.20e-14 | True |
| voronoi_mixed | 2 | 5.54e-14 | 2.65e-12 | True |

诊断 `poly1` 共 48 行，全部通过=True；最大压力误差 5.536e-14，最大通量误差 2.647e-12。完整 48 行见 `results.json` 的 `exact_diagnostic_poly1`。

### 4.3 诊断：同一辅助网格上的共形细网格 RT（仅归因）

| r | P pairwise rates | Q pairwise rates | P last3 fit | Q last3 fit |
|---:|---|---|---:|---:|
| 1 | [1.856, 1.959, 1.986] | [1.770, 1.932, 1.976] | 1.972 | 1.954 |
| 2 | [2.860, 2.952, 2.981] | [2.839, 2.961, 2.985] | 2.967 | 2.973 |

结论：同一辅助三角网格上，细网格 RT 压力与通量均为 r+1；宏观方案的压力也为 r+1，但通量降为 r。差异归因于宏观 `P_r(K)` 压力限制，而非耳切/ RT 实现或辅助网格。

## 5. 守恒、辅助面抵消与变异红灯光

### 5.1 `poly2_aniso` 宏观平衡与任意状态恒等式

| mesh | r | boundary | cell balance | global | harness (assembled load) | arb harness (assembled) | arb global | aux cancel max | aux internal | P0 incidence nonvacuous |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| nonconvex_l_hanging | 1 | dirichlet | 9.86e-14 | 1.11e-13 | 1.32e-13 | 0.00e+00 | 2.84e-14 | 8.88e-16 | 0.00e+00 | True |
| nonconvex_l_hanging | 1 | neumann | 1.28e-13 | 4.44e-16 | 2.56e-13 | 0.00e+00 | 1.33e-15 | 8.88e-16 | 0.00e+00 | True |
| nonconvex_l_hanging | 1 | mixed_lr | 1.69e-14 | -1.11e-14 | 3.38e-14 | 0.00e+00 | 0.00e+00 | 8.88e-16 | 0.00e+00 | True |
| nonconvex_l_hanging | 1 | mixed_bl | 2.19e-13 | -1.77e-13 | 4.39e-13 | 0.00e+00 | 1.42e-14 | 8.88e-16 | 0.00e+00 | True |
| nonconvex_l_hanging | 2 | dirichlet | 3.31e-12 | -3.05e-12 | 6.63e-12 | 0.00e+00 | 0.00e+00 | 8.88e-16 | 0.00e+00 | True |
| nonconvex_l_hanging | 2 | neumann | 7.46e-13 | 4.44e-16 | 1.49e-12 | 0.00e+00 | 4.44e-16 | 0.00e+00 | 0.00e+00 | True |
| nonconvex_l_hanging | 2 | mixed_lr | 1.36e-12 | 1.66e-12 | 1.70e-12 | 0.00e+00 | 1.42e-14 | 0.00e+00 | 0.00e+00 | True |
| nonconvex_l_hanging | 2 | mixed_bl | 2.19e-12 | -3.44e-12 | 4.39e-12 | 0.00e+00 | 1.42e-14 | 8.88e-16 | 0.00e+00 | True |
| hanging | 1 | dirichlet | 3.91e-14 | -8.13e-14 | 7.82e-14 | 0.00e+00 | 0.00e+00 | 2.22e-16 | 0.00e+00 | True |
| hanging | 1 | neumann | 7.99e-15 | 1.11e-16 | 1.60e-14 | 0.00e+00 | 1.67e-15 | 0.00e+00 | 0.00e+00 | True |
| hanging | 1 | mixed_lr | 6.48e-14 | -5.10e-14 | 1.30e-13 | 0.00e+00 | 2.84e-14 | 2.22e-16 | 0.00e+00 | True |
| hanging | 1 | mixed_bl | 2.35e-14 | 1.89e-15 | 3.89e-14 | 0.00e+00 | 2.84e-14 | 2.22e-16 | 0.00e+00 | True |
| hanging | 2 | dirichlet | 3.52e-13 | -2.22e-13 | 7.05e-13 | 0.00e+00 | 0.00e+00 | 0.00e+00 | 0.00e+00 | True |
| hanging | 2 | neumann | 6.37e-13 | 1.11e-16 | 1.27e-12 | 0.00e+00 | 1.61e-14 | 0.00e+00 | 0.00e+00 | True |
| hanging | 2 | mixed_lr | 1.68e-13 | 3.95e-13 | 2.11e-13 | 0.00e+00 | 5.68e-14 | 2.22e-16 | 0.00e+00 | True |
| hanging | 2 | mixed_bl | 1.91e-13 | -1.33e-13 | 3.83e-13 | 0.00e+00 | 0.00e+00 | 2.22e-16 | 0.00e+00 | True |

守恒汇总：平衡全过=True，任意状态全过=True，辅助面抵消全过=True，P0 关联审计全过=True。P0 审计逐项检查所有期望的原始面关联项（`n_expected_original_entries`）、辅助内面项与内部矩项；非空检查由 `nonvacuous` 字段验证。这里的 harness 恒等式采用与方案一致的装配载荷口径（常压力行 `f_macro`）。通用 testkit 的多边形 8 阶口径在匹配的 flux context 下评估（§5.3）：`testkit.check_balance_identity` 本身以无 context 方式调用 `oriented_face_fluxes`，当多个边界划分共享同一解向量时会被明确拒绝（歧义拒绝，拒绝猜测）；单 context 时测试仍直接调用该 harness 辅助函数。poly2 上两种口径一致。

### 5.2 变异红灯光

- `flip_one_boundary_face_flux_sign`: face_id=0（owner cell 0, tag=bottom），base max balance=3.32e-12 → mutated=9.55e-01，red=True。

### 5.3 源项求积口径诊断（装配载荷 vs harness 多边形 8 阶）

| mesh | r | problem | cell balance (assembled) | harness testkit default8 (matched context) | gap assembled vs polygon8 | gap assembled vs polygon high |
|---|---:|---|---:|---:|---:|---:|
| nonconvex_l_hanging | 1 | trig_aniso | 4.26e-14 | 3.39e-05 | 3.39e-05 | 3.67e-08 |
| nonconvex_l_hanging | 1 | smooth_var | 9.77e-15 | 5.13e-04 | 5.13e-04 | 9.48e-08 |
| nonconvex_l_hanging | 2 | trig_aniso | 4.97e-13 | 3.39e-05 | 3.39e-05 | 3.01e-08 |
| nonconvex_l_hanging | 2 | smooth_var | 2.26e-13 | 5.13e-04 | 5.13e-04 | 5.77e-07 |
| hanging | 1 | trig_aniso | 2.66e-14 | 1.37e-07 | 1.37e-07 | 1.45e-10 |
| hanging | 1 | smooth_var | 2.18e-14 | 5.80e-07 | 5.80e-07 | 2.05e-09 |
| hanging | 2 | trig_aniso | 2.92e-13 | 1.37e-07 | 1.37e-07 | 1.45e-10 |
| hanging | 2 | smooth_var | 8.06e-14 | 5.80e-07 | 5.80e-07 | 2.07e-09 |

说明：`cell_balance_max` 使用装配宏观载荷（常压力行的 `f_macro=T^T f_fine`，即方案固定辅助三角求积），因此对任意光滑源也达到求解器精度；通用 testkit 的 `cell_balance_from_flux` 默认用多边形 `min_degree=8` 求积（表中在解析出的匹配 context 下评估；直接调用无 context 的 `testkit.check_balance_identity` 在多个同解边界划分缓存时按设计抛出歧义错误）。两者在多项式源（poly2）上完全一致，对非多项式源（trig/smooth）的差异来自求积口径而非守恒缺陷。该差异已如实单列，不做阈值掩盖或方案改动。

## 6. SPD / 核 / 压力 Gram / 内部活性

### 6.1 小网格片谱诊断（原始广义特征值见 `results.json`）

| mesh | r | boundary | W_ff min | W_ff cond | Schur min | Schur second | Schur max | zeros@1e-8max | cond non-zero | M min | Gram block min | T rank | null res | null cos | gauge |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|
| nonconvex_l_hanging | 1 | dirichlet | 2.36e-02 | 2295.2 | 6.12e+01 | 9.34e+01 | 5.18e+02 | 0 | 8.5 | 2.08e-03 | 2.08e-03 | 9/9 | - | - | - |
| nonconvex_l_hanging | 1 | mixed_lr | 2.51e-02 | 2155.6 | 3.23e+01 | 3.29e+01 | 4.64e+02 | 0 | 14.4 | 2.08e-03 | 2.08e-03 | 9/9 | - | - | - |
| nonconvex_l_hanging | 1 | neumann | 3.03e-02 | 1784.7 | -1.28e-14 | 7.45e+00 | 3.05e+02 | 1 | 40.9 | 2.08e-03 | 2.08e-03 | 9/9 | 2.369e-16 | 1.000000000000 | 1.596e-16 |
| nonconvex_l_hanging | 2 | dirichlet | 1.19e-02 | 214207.5 | 3.70e+01 | 1.03e+02 | 1.49e+03 | 0 | 40.2 | 2.78e-05 | 2.78e-05 | 18/18 | - | - | - |
| nonconvex_l_hanging | 2 | mixed_lr | 1.24e-02 | 206145.3 | 2.36e+01 | 4.15e+01 | 1.40e+03 | 0 | 59.4 | 2.78e-05 | 2.78e-05 | 18/18 | - | - | - |
| nonconvex_l_hanging | 2 | neumann | 1.28e-02 | 199418.8 | 9.18e-15 | 7.83e+00 | 1.09e+03 | 1 | 139.1 | 2.78e-05 | 2.78e-05 | 18/18 | 5.003e-16 | 1.000000000000 | 1.943e-16 |
| hanging | 1 | dirichlet | 3.99e-02 | 433.5 | 3.83e+01 | 8.42e+01 | 1.53e+03 | 0 | 40.0 | 2.60e-03 | 2.60e-03 | 30/30 | - | - | - |
| hanging | 1 | mixed_lr | 4.19e-02 | 413.4 | 2.37e+01 | 3.43e+01 | 1.35e+03 | 0 | 56.9 | 2.60e-03 | 2.60e-03 | 30/30 | - | - | - |
| hanging | 1 | neumann | 5.05e-02 | 343.2 | 1.94e-14 | 7.74e+00 | 1.03e+03 | 1 | 133.6 | 2.60e-03 | 2.60e-03 | 30/30 | 1.557e-16 | 1.000000000000 | 5.551e-17 |
| hanging | 2 | dirichlet | 2.30e-02 | 35486.6 | 3.38e+01 | 6.90e+01 | 4.51e+03 | 0 | 133.3 | 8.65e-05 | 8.65e-05 | 60/60 | - | - | - |
| hanging | 2 | mixed_lr | 2.39e-02 | 34121.4 | 2.38e+01 | 3.22e+01 | 3.93e+03 | 0 | 165.3 | 8.65e-05 | 8.65e-05 | 60/60 | - | - | - |
| hanging | 2 | neumann | 2.57e-02 | 31774.5 | -3.37e-13 | 7.49e+00 | 3.10e+03 | 1 | 413.3 | 8.65e-05 | 8.65e-05 | 60/60 | 3.402e-16 | 1.000000000000 | 1.388e-17 |

SPD 汇总：`W_ff` 全正=True；压力质量全正=True；压力 Gram 块全 SPD=True；T 满列秩=True；Dirichlet/mixed 广义 Schur 正定=True；纯 Neumann 恰一零模且第二特征值正=True；Neumann 零向量为常压力核=True；gauge 积分≈0=True。这些是有限小网格诊断，不是网格一致稳定性证明。

### 6.2 最高压力模态扰动（内部活性）

| r | perturbed macro/index | base Q | perturbed Q | flux change L2 | base P | perturbed P | flux changed | exactness destroyed |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 1 | cell 2 idx 8 | 1.52e+00 | 1.52e+00 | 2.09e-02 | 1.32e-01 | 1.32e-01 | True | False |
| 2 | cell 2 idx 17 | 1.09e-12 | 1.15e-02 | 1.15e-02 | 2.63e-14 | 3.16e-04 | True | True |

内部活性汇总：通量改变全过=True；r=2 精确性被破坏=True。r=1 基准本身不精确，最高模态扰动仍显著改变通量（并用于确认压力内部自由度非静默）。

## 7. 收敛报告（按网格分类：网格尺度 h — L2 误差 — H1 误差 — 收敛阶）

- 误差定义：**L2** = 压力 L2 误差 `||p_h-p||_L2`；**H1** = 压力破片 H1 范数 `sqrt(||p_h-p||_L2^2 + ||grad(p_h-p)||_L2^2)`（原始多边形间压力允许间断；纯 Neumann 对精确压力作零均值平移，梯度不受常数平移影响）。
- 网格尺度 `h` = 原多边形最大直径 `h_max`（与 `results.json` 同字段）。
- **收敛阶**：每层为相对上一层的相邻阶 `log(e_{l-1}/e_l)/log(h_{l-1}/h_l)`；每组末三点拟合阶列在该网格表末尾。预注册 E1（压力/通量 `r+1`）与通量 L2 诊断单列于 §7.4。
- 失败/异常/分级层全部保留；不删层、不调参。所有数值见 `results.json` 的 `convergence[*].rows`。

### 7.1 `hanging`（粗/细网格悬挂节点；预注册 E1 族）

| r | problem | boundary | lv | h | L2 error | L2 order | H1 error | H1 order |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1 | trig_aniso | dirichlet | 0 | 0.7071 | 1.358e-01 | - | 1.456e+00 | - |
| 1 | trig_aniso | dirichlet | 1 | 0.3536 | 3.988e-02 | 1.768 | 7.546e-01 | 0.948 |
| 1 | trig_aniso | dirichlet | 2 | 0.1768 | 1.060e-02 | 1.911 | 3.752e-01 | 1.008 |
| 1 | trig_aniso | dirichlet | 3 | 0.0884 | 2.699e-03 | 1.974 | 1.864e-01 | 1.009 |
| 1 | trig_aniso | dirichlet | 4 | 0.0442 | 6.774e-04 | 1.995 | 9.300e-02 | 1.003 |
| 2 | trig_aniso | dirichlet | 0 | 0.7071 | 3.282e-02 | - | 5.116e-01 | - |
| 2 | trig_aniso | dirichlet | 1 | 0.3536 | 3.940e-03 | 3.058 | 1.339e-01 | 1.934 |
| 2 | trig_aniso | dirichlet | 2 | 0.1768 | 4.781e-04 | 3.043 | 3.371e-02 | 1.990 |
| 2 | trig_aniso | dirichlet | 3 | 0.0884 | 5.900e-05 | 3.018 | 8.419e-03 | 2.001 |
| 2 | trig_aniso | dirichlet | 4 | 0.0442 | 7.339e-06 | 3.007 | 2.103e-03 | 2.001 |
| 1 | smooth_var | dirichlet | 0 | 0.7071 | 8.388e-02 | - | 1.023e+00 | - |
| 1 | smooth_var | dirichlet | 1 | 0.3536 | 2.558e-02 | 1.713 | 5.430e-01 | 0.914 |
| 1 | smooth_var | dirichlet | 2 | 0.1768 | 7.105e-03 | 1.848 | 2.735e-01 | 0.989 |
| 1 | smooth_var | dirichlet | 3 | 0.0884 | 1.846e-03 | 1.944 | 1.364e-01 | 1.004 |
| 1 | smooth_var | dirichlet | 4 | 0.0442 | 4.662e-04 | 1.986 | 6.810e-02 | 1.002 |
| 2 | smooth_var | dirichlet | 0 | 0.7071 | 2.744e-02 | - | 3.867e-01 | - |
| 2 | smooth_var | dirichlet | 1 | 0.3536 | 3.127e-03 | 3.133 | 1.004e-01 | 1.945 |
| 2 | smooth_var | dirichlet | 2 | 0.1768 | 3.718e-04 | 3.072 | 2.522e-02 | 1.993 |
| 2 | smooth_var | dirichlet | 3 | 0.0884 | 4.537e-05 | 3.034 | 6.296e-03 | 2.002 |
| 2 | smooth_var | dirichlet | 4 | 0.0442 | 5.623e-06 | 3.012 | 1.573e-03 | 2.001 |
| 2 | trig_aniso | neumann | 0 | 0.7071 | 2.851e-02 | - | 4.959e-01 | - |
| 2 | trig_aniso | neumann | 1 | 0.3536 | 3.892e-03 | 2.873 | 1.341e-01 | 1.887 |
| 2 | trig_aniso | neumann | 2 | 0.1768 | 4.828e-04 | 3.011 | 3.404e-02 | 1.978 |
| 2 | trig_aniso | neumann | 3 | 0.0884 | 5.946e-05 | 3.021 | 8.482e-03 | 2.005 |
| 2 | trig_aniso | neumann | 4 | 0.0442 | 7.370e-06 | 3.012 | 2.112e-03 | 2.006 |
| 2 | trig_aniso | mixed_lr | 0 | 0.7071 | 3.064e-02 | - | 5.041e-01 | - |
| 2 | trig_aniso | mixed_lr | 1 | 0.3536 | 3.955e-03 | 2.954 | 1.342e-01 | 1.910 |
| 2 | trig_aniso | mixed_lr | 2 | 0.1768 | 4.816e-04 | 3.038 | 3.381e-02 | 1.989 |
| 2 | trig_aniso | mixed_lr | 3 | 0.0884 | 5.921e-05 | 3.024 | 8.436e-03 | 2.003 |
| 2 | trig_aniso | mixed_lr | 4 | 0.0442 | 7.351e-06 | 3.010 | 2.105e-03 | 2.003 |
| 2 | trig_aniso | mixed_bl | 0 | 0.7071 | 3.238e-02 | - | 5.053e-01 | - |
| 2 | trig_aniso | mixed_bl | 1 | 0.3536 | 3.971e-03 | 3.027 | 1.337e-01 | 1.918 |
| 2 | trig_aniso | mixed_bl | 2 | 0.1768 | 4.803e-04 | 3.047 | 3.373e-02 | 1.987 |
| 2 | trig_aniso | mixed_bl | 3 | 0.0884 | 5.912e-05 | 3.022 | 8.426e-03 | 2.001 |
| 2 | trig_aniso | mixed_bl | 4 | 0.0442 | 7.346e-06 | 3.009 | 2.104e-03 | 2.002 |

| r | problem | boundary | levels | L2 last3 fit | H1 last3 fit |
|---:|---|---|---:|---:|---:|
| 1 | trig_aniso | dirichlet | 5 | 1.984 | 1.006 |
| 2 | trig_aniso | dirichlet | 5 | 3.013 | 2.001 |
| 1 | smooth_var | dirichlet | 5 | 1.965 | 1.003 |
| 2 | smooth_var | dirichlet | 5 | 3.023 | 2.002 |
| 2 | trig_aniso | neumann | 5 | 3.017 | 2.005 |
| 2 | trig_aniso | mixed_lr | 5 | 3.017 | 2.003 |
| 2 | trig_aniso | mixed_bl | 5 | 3.016 | 2.001 |

### 7.2 `voronoi_mixed`（混合边数非结构多边形；预注册 E1 族）

| r | problem | boundary | lv | h | L2 error | L2 order | H1 error | H1 order |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1 | trig_aniso | dirichlet | 0 | 0.5090 | 1.090e-01 | - | 1.274e+00 | - |
| 1 | trig_aniso | dirichlet | 1 | 0.2648 | 3.500e-02 | 1.739 | 6.417e-01 | 1.050 |
| 1 | trig_aniso | dirichlet | 2 | 0.1321 | 8.721e-03 | 1.998 | 3.206e-01 | 0.998 |
| 1 | trig_aniso | dirichlet | 3 | 0.0658 | 2.289e-03 | 1.919 | 1.606e-01 | 0.991 |
| 2 | trig_aniso | dirichlet | 0 | 0.5090 | 1.405e-02 | - | 3.224e-01 | - |
| 2 | trig_aniso | dirichlet | 1 | 0.2648 | 1.786e-03 | 3.157 | 8.309e-02 | 2.075 |
| 2 | trig_aniso | dirichlet | 2 | 0.1321 | 2.156e-04 | 3.040 | 2.083e-02 | 1.989 |
| 2 | trig_aniso | dirichlet | 3 | 0.0658 | 2.649e-05 | 3.008 | 5.200e-03 | 1.991 |

| r | problem | boundary | levels | L2 last3 fit | H1 last3 fit |
|---:|---|---|---:|---:|---:|
| 1 | trig_aniso | dirichlet | 4 | 1.958 | 0.995 |
| 2 | trig_aniso | dirichlet | 4 | 3.024 | 1.990 |

### 7.3 `graded_hanging`（强分级差质量压力测试族；无阶数通过保证）

| r | problem | boundary | lv | h | L2 error | L2 order | H1 error | H1 order |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1 | trig_aniso | dirichlet | 0 | 0.7906 | 1.097e-01 | - | 1.383e+00 | - |
| 1 | trig_aniso | dirichlet | 1 | 0.4760 | 3.972e-02 | 2.003 | 7.992e-01 | 1.081 |
| 1 | trig_aniso | dirichlet | 2 | 0.2586 | 1.077e-02 | 2.140 | 4.044e-01 | 1.117 |
| 1 | trig_aniso | dirichlet | 3 | 0.1345 | 2.701e-03 | 2.115 | 2.010e-01 | 1.069 |
| 2 | trig_aniso | dirichlet | 0 | 0.7906 | 3.849e-02 | - | 5.525e-01 | - |
| 2 | trig_aniso | dirichlet | 1 | 0.4760 | 5.260e-03 | 3.923 | 1.521e-01 | 2.543 |
| 2 | trig_aniso | dirichlet | 2 | 0.2586 | 6.101e-04 | 3.532 | 3.794e-02 | 2.276 |
| 2 | trig_aniso | dirichlet | 3 | 0.1345 | 7.287e-05 | 3.251 | 9.392e-03 | 2.136 |

| r | problem | boundary | levels | L2 last3 fit | H1 last3 fit |
|---:|---|---|---:|---:|---:|
| 1 | trig_aniso | dirichlet | 4 | 2.127 | 1.092 |
| 2 | trig_aniso | dirichlet | 4 | 3.385 | 2.203 |

强分级下 `d²/A` 与边长比逐层增大，观测阶不保证；丢失/异常速率均如实报告，未修复网格或加稳定化。质量指标见 §3.1/§3.2 与 §8。

### 7.4 通量 L2 诊断与预注册 E1 对照（保留原预注册目标）

- 预注册 E1 目标：pressure/flux order r+1 within 0.25 on non-graded hanging/voronoi_mixed；压力全过=True，通量全过=False。
- 通量红行 series：`['hanging-trig_aniso-dirichlet-r1', 'hanging-trig_aniso-dirichlet-r2', 'hanging-smooth_var-dirichlet-r1', 'hanging-smooth_var-dirichlet-r2', 'hanging-trig_aniso-neumann-r2', 'hanging-trig_aniso-mixed_lr-r2', 'hanging-trig_aniso-mixed_bl-r2', 'voronoi_mixed-trig_aniso-dirichlet-r1', 'voronoi_mixed-trig_aniso-dirichlet-r2']`；压力红行 series：`[]`。

| family | r | problem | boundary | P L2 last3 fit | P H1 last3 fit | Q L2 last3 fit | E1 pressure | E1 flux | max KKT |
|---|---:|---|---|---:|---:|---:|---|---|---:|
| hanging | 1 | trig_aniso | dirichlet | 1.984 | 1.006 | 0.990 | pass | fail | 1.45e-14 |
| hanging | 2 | trig_aniso | dirichlet | 3.013 | 2.001 | 2.004 | pass | fail | 2.93e-14 |
| hanging | 1 | smooth_var | dirichlet | 1.965 | 1.003 | 0.985 | pass | fail | 1.63e-14 |
| hanging | 2 | smooth_var | dirichlet | 3.023 | 2.002 | 2.016 | pass | fail | 4.42e-14 |
| hanging | 2 | trig_aniso | neumann | 3.017 | 2.005 | 1.955 | pass | fail | 2.32e-14 |
| hanging | 2 | trig_aniso | mixed_lr | 3.017 | 2.003 | 1.975 | pass | fail | 2.72e-14 |
| hanging | 2 | trig_aniso | mixed_bl | 3.016 | 2.001 | 1.991 | pass | fail | 3.47e-14 |
| voronoi_mixed | 1 | trig_aniso | dirichlet | 1.958 | 0.995 | 0.983 | pass | fail | 5.39e-14 |
| voronoi_mixed | 2 | trig_aniso | dirichlet | 3.024 | 1.990 | 1.991 | pass | fail | 1.30e-12 |
| graded_hanging | 1 | trig_aniso | dirichlet | 2.127 | 1.092 | 1.109 | not-guaranteed | not-guaranteed | 1.09e-14 |
| graded_hanging | 2 | trig_aniso | dirichlet | 3.385 | 2.203 | 2.152 | not-guaranteed | not-guaranteed | 2.59e-13 |

**红行说明（结果而非调参理由）：** 通量 L2 观测阶为 r（r=1 ~1、r=2 ~2），比预注册 r+1 少一阶；压力 L2 为 r+1；压力破片 H1 观测阶亦为 r（新增诊断量，非预注册 E1 目标）。未改网格、未加稳定化、未删除失败层、未做结果依赖调参。§4.3 共形细网格 RT 诊断给出 r+1/r+1，支持“宏观 P_r(K) 压力限制导致通量降阶”的归因；这只是数值证据/解释，不是证明。

### 7.5 `nonconvex_l_hanging` 精确补丁（单层；非收敛序列）

非凸 L 形宏胞 + 两个矩形胞、带共线 T-junction 顶点；单层 `h` 固定，故无收敛阶。下表给出每种 r/problem 在四种边界划分上的最大 L2 与 H1 误差（原始误差细分见 §4 与 `results.json`）。

| r | problem | h | max L2 error | max H1 error | 收敛阶 |
|---:|---|---:|---:|---:|---|
| 1 | poly2_iso | 1.4142 | 7.357e-02 | 5.788e-01 | - |
| 1 | poly2_aniso | 1.4142 | 1.339e-01 | 8.635e-01 | - |
| 2 | poly2_iso | 1.4142 | 3.463e-14 | 3.288e-13 | - |
| 2 | poly2_aniso | 1.4142 | 8.826e-14 | 1.419e-12 | - |

## 8. `graded_hanging` 质量指标与压力测试补充

| lv | cells | max d²/A | max edge ratio | min area | max edge |
|---:|---:|---:|---:|---:|---:|
| 0 | 10 | 7.14 | 7.00 | 1.95e-02 | 0.750 |
| 1 | 40 | 15.07 | 15.00 | 2.20e-03 | 0.438 |
| 2 | 160 | 31.03 | 31.00 | 2.44e-04 | 0.234 |
| 3 | 640 | 63.02 | 63.00 | 1.53e-05 | 0.121 |

`nonconvex_l_hanging`/`hanging` 精确补丁：r=2 全部通过=True；r=1 通量红行=16（保留预注册红行）。分级网格的 h 为最大直径；误差/阶数见 §7.3，质量指标见上表。

## 9. 灵敏度：锁定规则 vs +4 辅助规则（仅诊断）

| mesh | lv | r | problem | rule | P locked | P +4 | Q locked | Q +4 | dP sol L2 | dQ sol L2 | dP face max |
|---|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|
| nonconvex_l_hanging | 0 | 1 | trig_aniso | 10→14 | 3.569e-01 | 3.569e-01 | 3.310e+00 | 3.310e+00 | 1.77e-09 | 2.13e-08 | 4.13e-08 |
| nonconvex_l_hanging | 0 | 2 | trig_aniso | 10→14 | 1.327e-01 | 1.327e-01 | 1.922e+00 | 1.922e+00 | 4.17e-08 | 4.30e-07 | 3.48e-07 |
| nonconvex_l_hanging | 0 | 2 | smooth_var | 10→14 | 1.920e-01 | 1.920e-01 | 3.808e+00 | 3.808e+00 | 2.74e-06 | 5.87e-05 | 1.63e-04 |
| nonconvex_l_hanging | 0 | 2 | poly2_aniso | 10→14 | 2.628e-14 | 2.202e-14 | 1.090e-12 | 1.312e-12 | 2.23e-14 | 8.75e-13 | 3.07e-12 |
| hanging | 0 | 2 | trig_aniso | 10→14 | 3.282e-02 | 3.282e-02 | 6.735e-01 | 6.735e-01 | 3.41e-10 | 5.64e-09 | 2.29e-09 |
| hanging | 1 | 2 | trig_aniso | 10→14 | 3.940e-03 | 3.940e-03 | 1.809e-01 | 1.809e-01 | 1.65e-13 | 4.31e-12 | 8.87e-13 |
| voronoi_mixed | 0 | 2 | trig_aniso | 10→14 | 1.405e-02 | 1.405e-02 | 4.623e-01 | 4.623e-01 | 9.82e-12 | 2.64e-10 | 3.88e-11 |

灵敏度汇总：最大压力解差 L2=2.743e-06，最大通量解差 L2=5.868e-05；多项式源对照最大差 P=2.231e-14/Q=8.752e-13（应近机器精度）；创建/使用诊断路径后默认路径最大解差=0.000e+00。`+4` 规则仅由 `quadrature_sensitivity_adapter(degree)` 可达，不能影响默认方案；差异极小（~1e-6 以下）表明锁定规则对光滑源已足够，且未通过选择规则来调参。

## 10. 增量证据与可复现性

- 每次完成用例/层/系列均写回 `results.json` 并带 `partial=True`；全部完成后 `partial=False`。
- 完成 section：`[{'name': 'parameters', 'status': 'ok', 'seconds': 0.23510503768920898}, {'name': 'scope_controls', 'status': 'ok', 'seconds': 0.6921751499176025}, {'name': 'mesh_topology', 'status': 'ok', 'seconds': 7.246335983276367}, {'name': 'voronoi_identity', 'status': 'ok', 'seconds': 3.3674490451812744}, {'name': 'exactness', 'status': 'ok', 'seconds': 1.5814590454101562}, {'name': 'conservation', 'status': 'ok', 'seconds': 3.3574910163879395}, {'name': 'spd_kernel', 'status': 'ok', 'seconds': 1.4162499904632568}, {'name': 'internal_activity', 'status': 'ok', 'seconds': 0.03976583480834961}, {'name': 'convergence', 'status': 'ok', 'seconds': 77.7135238647461}, {'name': 'conforming_fine_diagnostic', 'status': 'ok', 'seconds': 3.2114369869232178}, {'name': 'poor_quality', 'status': 'ok', 'seconds': 0.00030112266540527344}, {'name': 'sensitivity', 'status': 'ok', 'seconds': 1.6641740798950195}]`；错误：`[]`。
- 命令：`~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-polygon-macro/probe.py`；总运行 100.6s。
- 产物：`results.json`（机器可读）、`report.md`、`verdict-num.json`、`probe.log`。
- 上下文安全：`solve(system)` 按 system token 恢复对应装配上下文（不在组装多个算例后误用最后一个 context）；残差/守恒辅助函数使用匹配 context；无 context 的 flux/reconstruct 对已解自由度按存解匹配，对同解多边界缓存或任意自由度明确拒绝。
- 未删除任何失败网格/层/红行；未做结果依赖重调；`quadrature_extra` 已从公开方案构造器移除，仅诊断 helper 保留 `+4`。

## 11. 状态与限制（按 spec §8 区分 (a)–(d)）

- **(a) 旧格式范围拒绝：** `PFRTTriAdapter`、`PFRTQuadAdapter`、`centroid_dual_quad_mesh` 对非协调多边形网格抛出明确 `ValueError`；这是范围控制，不是本候选缺陷。新宏观适配器正常处理这些网格。
- **(b) 宏观单元数值证据：** 参数为空；r=2 精确性/守恒/SPD/压力阶 r+1；r=1 通量精确性与通量阶 r+1 为预注册红行（目标保持锁定，未为通过而修改）；分级网格/混合 Voronoi 的压力与速率已记录；均为有限 E0/E1 证据。
- **(c) 辅助三角形实现细节：** 确定性耳切（无 Steiner/容差）、仓库精确参考 RT_r 与 Piola/质量、T 基转移、`B_macro=B_fine T`、辅助内面抵消与边界匹配审计；辅助网格仅承载通量，原始多边形保留压力/守恒中心。
- **(d) 未测试几何：** 自交/曲面/3D/非流形/零面积、任意一般多边形族未测试；Voronoi 强边比与 graded 强分级仅作压力测试；不声称网格一致 SPD/收敛定理、任意多边形普适定理、条件数界或新颖性。
- **能量配对口径：** 能量为 `1/2 c^T W c`（辅助物理 RT 质量矩阵之和，无稳定化/罚），单值面总通量为 `q_sigma^0`；不声称 `face_flux=dE/dy`。

## 12. Verdict-num 摘要

```json
{
  "schemeStatus": "parameter-free implemented; RED on pre-registered flux exactness (r=1) and flux order r+1 targets; pressure order r+1 and r=2 exactness pass",
  "targetStatus": "limited",
  "evidenceLevel": "E0+E1",
  "parameterAudit": "empty; no penalty/stabilization/weights/thresholds; quadrature_extra removed from the public scheme constructor; +4 auxiliary rule reachable only through the explicitly labelled diagnostic helper",
  "mainResults": {
    "parameter_registry_empty": true,
    "r2_poly2_flux_and_pressure_exact": true,
    "r2_poly2_exact_rows": 24,
    "r1_poly2_flux_exact": false,
    "r1_poly2_flux_red_rows": 24,
    "r1_poly1_diagnostic_exact": true,
    "r1_poly1_diagnostic_max_pressure_l2": 5.53630517381875e-14,
    "r1_poly1_diagnostic_max_flux_l2": 2.6469402158028362e-12,
    "conservation_poly2_all_pass": true,
    "conservation_mutation_red": true,
    "topology_all_pass": true,
    "voronoi_level3_fixed": true,
    "spd_small_patch": {
      "W_ff_positive_all": true,
      "pressure_mass_positive_all": true,
      "pressure_gram_blocks_spd_all": true,
      "T_full_column_rank_all": true,
      "dirichlet_mixed_positive_all": true,
      "neumann_one_zero_second_positive_all": true,
      "neumann_null_vector_constant_all": true,
      "neumann_gauge_zero_all": true
    },
    "internal_activity": {
      "flux_changed_all": true,
      "r2_exactness_destroyed": true
    },
    "e1_pressure_order_target_pass": true,
    "e1_flux_order_target_pass": false,
    "e1_flux_red_series": [
      "hanging-trig_aniso-dirichlet-r1",
      "hanging-trig_aniso-dirichlet-r2",
      "hanging-smooth_var-dirichlet-r1",
      "hanging-smooth_var-dirichlet-r2",
      "hanging-trig_aniso-neumann-r2",
      "hanging-trig_aniso-mixed_lr-r2",
      "hanging-trig_aniso-mixed_bl-r2",
      "voronoi_mixed-trig_aniso-dirichlet-r1",
      "voronoi_mixed-trig_aniso-dirichlet-r2"
    ],
    "observed_hanging_trig_dirichlet_fits": {
      "r1": {
        "pressure_fitted_last3": 1.9842507542212393,
        "pressure_h1_fitted_last3": 1.0061400079599703,
        "flux_fitted_last3": 0.9901560830494467
      },
      "r2": {
        "pressure_fitted_last3": 3.012672609173762,
        "pressure_h1_fitted_last3": 2.0013962847830893,
        "flux_fitted_last3": 2.003735332494709
      }
    },
    "observed_voronoi_trig_dirichlet_fits": {
      "r1": {
        "pressure_fitted_last3": 1.9582617002372937,
        "pressure_h1_fitted_last3": 0.9945949906917896,
        "flux_fitted_last3": 0.9830077603607144
      },
      "r2": {
        "pressure_fitted_last3": 3.023994053921752,
        "pressure_h1_fitted_last3": 1.9899490206437922,
        "flux_fitted_last3": 1.991217081375088
      }
    },
    "pressure_error_norm_definition": "L2 = pressure L2 error; H1 = broken H1 norm sqrt(||p_h-p||_L2^2 + ||grad(p_h-p)||_L2^2) with macro pressure discontinuous across original cells",
    "max_kkt_relative_residual": 1.3014542707215819e-12,
    "max_macro_balance_residual_assembled_load": 4.8677506470085063e-11,
    "sensitivity": {
      "max_pressure_solution_difference_l2": 2.7430788491702094e-06,
      "max_flux_solution_difference_l2": 5.8677382999691336e-05,
      "default_path_unaffected_max_difference": 0.0
    }
  },
  "preRegisteredDeviations": [
    {
      "spec_section": "7.3",
      "target": "r=1 flux reproduced near solver precision (2e-8); r=2 pressure exact",
      "observed": "r=2 flux/pressure pass near precision on all three families and four boundary partitions; r=1 quadratic-pressure flux is NOT exact (24 red rows)",
      "reason": "With macro pressure P_r(K), q* is macro-feasible but not stationary unless u* lies in P_r(K).  For r=1 quadratic u* not in P1(K); the poly1 diagnostic (u in P1) is exact, so this is a pressure-space limitation, not an implementation failure."
    },
    {
      "spec_section": "7.6",
      "target": "pressure/flux order r+1 within 0.25 on non-graded hanging and voronoi_mixed",
      "observed": "pressure r+1 target passes all non-graded series=True; flux r+1 target passes=False (RED: observed flux order r on all 9 non-graded series)",
      "reason": "Offered explanation (numerical evidence, not a proof): the error identity (Lambda^{-1}(q_h-q*),v)=(u_h-u*,div v) with macro P_r(K) pressure yields O(h^{r+1})*h^{-1}.  Conforming fine RT_r on the same auxiliary triangulation gives r+1 for both pressure and flux (diagnostic only)."
    }
  ]
}
```

