# pf-rt-vertex-dual：原始顶点持有的质心对偶 RT/FVE

## 结论

`pf-rt-vertex-dual-v1` 在锁定的 `kershaw`/`sine` 逻辑四边形网格族、直线边严格凸对偶四边形、C1/C2/C3 系数与 r=1/2 范围内，数值裁决为 **`usable-in-scope` / `target limited`**。它是与单元型 `pf-rt-quad-v1` 配对的真正顶点型格式：每个对偶控制体及其压力未知量唯一归属于一个原始顶点，而不是把原单元守恒重新命名。

- 规格 SHA-256：`15873fa8728e556fe9d510f6aded379b9f8aa58bc461fb59197a93080a227a71`。
- 合同：`hofvm-problem-contract-v2`，SHA-256 `60dc3d59df036faf8705c8695d02f74d63ff2273c36d05dadddaf09c28f6fe56`。
- 证据：数值 E0+E1；Lean 仅为一原胞 Cartesian 四对偶胞补丁的 E2 面积、关联与任意状态平衡恒等式。
- **没有**完整网格一致收敛根定理；经验斜率、有限 patch 特征值和抽象 KKT 模板都不能替代该定理。

## 离散构造

内部原始顶点由四个相邻原单元的算术中心围成对偶胞；非角边界顶点使用两个中心与两个边界边中点；角点使用原始角、两个中点与一个中心。边界扇区采用内部参考方向展开极角，避免 `atan2` 分支切口；这只是同一 CCW 多边形的循环起点选择，不引入几何调节。相邻对偶胞共享同一批由 incidence key 唯一标识并复用的顶点与面，禁止三角化、松弛或修复参数。

每个对偶四边形采用张量积 `RT_r(Q)=Q_{r+1,r}×Q_{r,r+1}`、压力 `Q_r` 与双线性逆变 Piola 映射。通量具有共享面矩和真实 RT 内部矩；压力实现保存参考单项式系数 `a`，相应内部矩坐标为 `mu=M a`，其中压力 Gram 块 `M` 对称正定。完整混合 KKT 是鞍点系统；SPD 指消除本质 Neumann 通量后的 `W_ff` 与压力 Schur 补，而不是完整 KKT 矩阵。

参数清单为空：中心、中点、RT/Piola、固定求积规则和纯 Neumann 零均值 gauge 均由规格唯一确定。

## 本轮数值结果

- 两族五层对偶拓扑全部通过：每层对偶胞数为 25、81、289、1089、4225，总面积均为 1；所有共享面流形且反号，所有装配点 `detJ>0`。
- 32 个精确用例覆盖 2 网格族 × r=1/2 × 2 多项式 × 4 边界：最大精确通量 L2 误差 `7.321107507009569e-12`，r=2 最大精确压力误差 `3.321039242108319e-13`；r=1 的二次压力误差是允许的 `Q_1` 投影误差，未伪报为精确复现。
- 五层收敛共 14 个用例，每层 5 个网格并报告全部 4 个相邻阶。末三层拟合范围：r=1 压力 `[1.9701221289724304, 2.0060649247300684]`、通量 `[1.9780593838554956, 1.9972167112869033]`；r=2 压力 `[2.9395591805408445, 2.9832999789204315]`、通量 `[2.952124679324433, 2.980570180565613]`。
- 收敛算例最大 KKT 相对残差 `1.0375138248530646e-12`，最大对偶胞平衡残差 `7.351459441196084e-10`。
- Dirichlet/mixed 小 patch 的广义约化谱正定；纯 Neumann 恰一个数值零模，第二特征值约 `7.484`。这些不是网格一致下界。
- 求积每方向增加 4 点的最大误差差 `8.331226333813113e-15`；高阶压力模态扰动与翻一面通量符号的变异均见红。
- 全量回归本轮复跑：**45 tests，18.957 s，全部通过**。其中包含旧单元型测试，但单元型完整五层探针本轮没有重跑；其五层数字只能引用仓库既有报告。

复现：

```bash
PYTHONPATH=py "$HOME/miniconda3/envs/py312/bin/python" probe/energy/pf-rt-vertex-dual/probe.py --resume
PYTHONPATH=py "$HOME/miniconda3/envs/py312/bin/python" -m unittest discover -s py/tests -p 'test_*.py' -v
```

## Lean 证据与数值桥

`HOFVM/PFRTVertexDual/CentroidDualPatch.lean` 对单位正方形的一原胞→四对偶胞最小补丁证明：

1. 四个显式 CCW 对偶胞面积均为 `1/4`，总面积为 1；
2. 内部面 3、5、7、8 的面编号相同、两胞外法向关联符号相反；
3. 对任意单值面通量与荷载，四个局部残差之和等于外边界通量减总荷载；
4. 若局部平衡均为零，则外边界通量等于总荷载。

单文件 `lean_verify.py check` 通过：5 个无条件定理、0 placeholder/custom axiom，`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。把面积 `1/4` 改为 `1/3` 的变异为 **KILLED**。`test_one_primal_cell_matches_lean_patch` 逐点比较九点坐标、四胞 CCW 排列（允许循环旋转）、12 面、共享面反号与同一组任意通量/荷载的边界平衡。

全量 `lake build` 通过（9215 jobs），但全量 gate **未通过**：第一次达到 300 秒工具上限，第二次因预存在未跟踪 `HOFVM/PFRTTri/ReferenceGlobalMeanZeroGauge.lean` 缺少 `.olean` 而在批量公理导入阶段退出 1，实际公理扫描为 0 定理。本轮没有修改或提交该无关文件；这不改变新模块五定理的独立 check 结论。详见 `probe/energy/pf-rt-vertex-dual/lean-gate.log`。

## 未完成与下一步

一般畸变网格覆盖、实际物理 RT/Piola 算子的 Lean 表达、网格一致 Schur/inf–sup 或 Poincaré 下界、纯 Neumann 核定理、r=1/r=2 的稳定性+逼近+一致性误差根定理均未完成。也没有独立代理审查；本会话禁止 Agent，因此主代理的数学复核不冒充独立审查。

唯一下一步是先把**实际顶点对偶网格的物理 RT/Piola 装配与约化算子**形式化，并证明网格一致稳定性和核，再建立逼近/一致性以得到目标误差阶；不能用添加等价于结论的 binder 来闭合。

详细数据：[`probe/energy/pf-rt-vertex-dual/report.md`](../../../probe/energy/pf-rt-vertex-dual/report.md)、[`results.json`](../../../probe/energy/pf-rt-vertex-dual/results.json)、[`verdict-lean.json`](../../../probe/energy/pf-rt-vertex-dual/verdict-lean.json)。
