# `pf-rt-tri` Lean verification status (2026-12-18 update)

递归 gate（2026-12-18 最新）：112 files，758 theorems，0 failures，placeholders/axioms 0；仅标准三公理。
本报告记录当前 Lean 形式化进展；结论只覆盖列出的定理本身。证据分级：

- **E1**：Lean 编译、`#print axioms` 通过，但仍为符号/参考/局部层；
- **E2**：在 E1 基础上与 Mathlib 一维/迭代区间积分做了单项式或多项式 eval
  链接；
- **E3**：完整物理算子/全局网格/边界/收敛定理；**目前尚未达到**。

## 0. 当前边界（先读）

1. **没有**完成完整 `pf-rt-tri` 的 P3 误差估计、P4 收敛定理或完整 P5 物理算子桥。
2. 已完成的二维测量桥覆盖标量多项式 eval、向量模平方、参考三角形体积
   `1/2`、Taylor 逐点/L2 余项、r=1/r=2 测度级局部守恒、r=1/r=2 能量、
   抽象有限 patch 测度守恒及仿射换元
   `∫_{F(T)}g=|det J|∫_T g∘F`；r=1/r=2 的仿射 Piola 物理能量已等于像三角形上的
   Lebesgue 积分，并与显式 Piola 质量矩阵二次型对齐；未覆盖变系数或一般非欧几何。
3. 已形式化的能量包括常张量参考能量、仿射 Piola 能量、有限 patch 能量正定及
   实际 L2 范数正性；没有一般变系数 `Λ(x)`、真实网格全局装配或共享面 DOF 编号。
4. 约束矩阵仍是参考约束矩阵；仿射 Piola 后的压力基/散度约束变换尚未证明。
5. 已形式化的边界/gauge 是抽象代数定理；没有 Dirichlet/Neumann/mixed/
   pure-Neumann 的实际全局 `B`、右端兼容条件与边界 RHS 装配。

## 1. P0：抽象 KKT 代数

- `HOFVM/PFRTTri/KktAlgebra.lean`
  - `QuadPosDef`、Schur SPD、KKT 单射。
- `HOFVM/PFRTTri/KktBijective.lean`
  - `kktLinear`、`kktMap_bijective`：抽象 SPD `W` + 列满秩 `B` ⇒ KKT 双射。
- `HOFVM/PFRTTri/GaugeAlgebra.lean`
  - `gaugeAugmentedKKT_eq_zero`：抽象纯 Neumann gauge 核为零。
- `HOFVM/PFRTTri/GaugeBijective.lean`
  - 方形 gauge 系统 `(Wc-Bu, -Bᵀc+λg, g·u)` 的零核与双射性。

## 2. `r=1` 参考层与符号/解析矩

- `ReferenceRT1.lean`：参考 `RT_1` 基、`divRT1`、`div_surjective_on_P1`。
- `ReferenceRT1DOF.lean`：显式 8×8 DOF 矩阵、左逆、可逆性。
- `ReferenceRT1Integrals.lean`：符号矩、DOF/质量矩阵同一、矩泛函单射。
- `ReferenceRT1Mass.lean`：6×6 参考质量矩阵 SPD。
- `ReferenceDivergenceCompatibility.lean`：实化散度与显式散度矩阵一致。
- `ReferenceConservation.lean`：单胞/双胞局部通量守恒。
- `ReferenceReproduction.lean`：向量 `P_1` 唯一复现、散度兼容、压力 `P_1`
  散度满射。
- 解析积分基础：
  - `ReferenceEdgeIntegral.lean`：底边/左边 `L0,L1` 区间积分；
  - `ReferenceBetaIntegral.lean`：beta 递推、对角边 `L0,L1,L2`，底边/左边 `L2`；
  - `ReferenceTriangleIntegral.lean`：迭代三角形单项式积分；
  - `ReferenceIntegralCast.lean`：符号矩 ℚ→ℝ cast；
  - `ReferenceEvalIntegral.lean`：任意多项式 eval 的迭代积分等于 `triIntegralR`；
  - `ReferenceRT1PolynomialAnalytic.lean`：r=1 面矩/内部矩的多项式 eval 解析链接。

## 3. `r=2` 参考层

- `ReferenceRT2.lean`：15 维基、散度满射、向量 `P_2` 复现、散度兼容。
- `ReferenceRT2Constraint.lean`：6×15 散度矩阵、15×6 约束矩阵、列满秩。
- `ReferenceRT2DOF.lean`：显式 15×15 DOF 矩阵与左逆。
- `ReferenceRT2Moments.lean`：r=2 符号 face/interior 矩定义；
  `dofMatrixMomentsRT2_eq_dofMatrixRT2`；
  `referenceRT2_unisolvence`、`basisLinRT2_injective`。
- `ReferenceRT2AnalyticMoments.lean`：r=2 边 `L0,L1,L2` 与内部 `1,x,y` 的单项式
  解析积分链接；`interior_weightRT2_polyMoment_eq_eval`。
- `ReferenceRT2PolynomialEdge.lean`：对角/底边/左边任意多项式 eval 面矩链接。
- `ReferenceRT2PolynomialInterior.lean`：内部 `1,x,y` 任意多项式 eval 链接。
- `ReferenceMonomialMass3.lean`：degree≤3 标量单项式 Gram SPD。
- `ReferenceRT2Energy.lean`：`rt2Energy`、显式 15×15 `rt2MassMatrix`、
  二次型一致性、对称性与 `rt2MassMatrix_quadPosDef`。
- `ReferenceRT2KKT.lean`：实约束矩阵列满秩、r=2 参考局部 KKT 双射。
- `AffinePiolaRT2.lean`：r=2 仿射 Piola 局部质量矩阵 SPD 与 KKT 双射
  （仍使用参考约束矩阵）。
- `AffinePiolaMeasure.lean`：r=1 仿射 Piola 物理能量的像三角形二维 Lebesgue
  积分表达。
- `AffinePiolaRT2Measure.lean`：r=2 仿射 Piola 物理能量的像三角形积分、质量
  二次型与正性。
- `ReferenceActualNorms.lean`：RT_1/RT_2 参考场实际 L2 平方积分正性。
- `FinitePatchEnergy.lean`：有限 patch affine-Piola 能量正性。
- `ReferenceReproductionNorms.lean`：实系数 P1/P2 向量场与 P1/P2 压力的实际二维 L2 复现误差为零。
- `ReferenceAffinePullback.lean`：仿射压力基 pullback 的 eval、复合、双射性。
- `ReferenceAffineDerivative.lean`：仿射 pullback 的多项式链式法则。
- `ReferencePiolaDivergence.lean`：Piola 通量拉回的散度恒等式。
- `ReferencePiolaWeakDivergence.lean`：单胞/有限 patch 的 Piola 弱散度积分恒等式。
- `ReferenceWeakNeumannKernel.lean`：零边界面矩下自由弱散度约束矩阵与常数核；
  自由内部通量质量矩阵 SPD。
- `ReferencePureNeumannGauge.lean`：参考单胞 r=1/r=2 纯 Neumann gauge 方阵 KKT
  双射及任意 RHS 存在唯一解。
- `ReferenceWeakNeumannKernelRT2.lean`：r=2 弱散度常数核与自由内部通量质量矩阵
  SPD。
- `ReferenceTriangleVolume.lean`：参考三角形体积 `1/2`、有限/紧性，仿射像体积
  `|det J|/2`。
- `ReferenceTaylorTriangle.lean`：参考三角形 Taylor 逐点/标量 L2/向量 L2 余项界；
  一阶 Taylor 线性化。
- `ReferenceRT1Taylor.lean`：参考三角形上光滑向量场的一阶 Taylor 多项式可由 RT_1
  系数场精确表示，并得到实际 L2 逼近界。
- `ReferenceRT2Taylor.lean`：二阶 Taylor 二次型展开、Hessian 基展开、RT_2 系数
  表示与实际 L2 二阶 Taylor 逼近界。
- `ReferenceAffineTaylorApprox.lean`：仿射像单元上 P1/P2 Taylor 压力的实际 L2
  逼近界。
- `ReferenceAffineRT1Taylor.lean` / `ReferenceAffineRT2Taylor.lean`：仿射 Piola
  运输后的 RT1/RT2 Taylor flux 实际 L2 误差界。
- `ReferenceFinitePatchTaylor.lean`：有限胞 RT1/RT2 flux 与 P1/P2 pressure Taylor
  误差界求和。
- `ReferenceMatrixNorm.lean`：2×2 矩阵乘向量的 Frobenius 范数平方估计。
- `ReferenceUniformScaling.lean`：均匀缩放 `J=hI` 下 RT1/P1 的 `O(h^6)`、RT2/P2 的
  `O(h^8)` 物理 L2 平方误差局部界，以及 `h→0` 时误差趋于零的局部收敛定理。
- `ReferencePhysicalConservation.lean`：单胞与有限 patch 上 Piola 物理散度积分
  到实际参考面矩的守恒链接；内部面配对消去后得到边界参考面矩之和。
- `ReferencePiolaAlgebra.lean`：Piola 压力/通量的加法与数乘齐性、压力常量作用
  与零通量。
- `ReferencePhysicalFaceMoment.lean`：逐边 Piola 物理面矩等于实际参考面矩，
  单胞、双胞与有限 patch 物理散度积分等于物理边界通量面矩之和。
- `ReferenceTranslatedScaling.lean` / `ReferenceTranslatedPressureScaling.lean`：
  固定有限胞集绕平移中心均匀缩小时，RT1/RT2 flux 与 P1/P2 pressure 的局部
  物理 L2 平方误差 `O(h^6)`/`O(h^8)` 及总误差趋于零。
- `ReferenceGrowingPatchConvergence.lean` / `ReferenceGrowingPatchTotalConvergence.lean`：
  在显式计数条件 `N_n h_n² ≤ C` 下，RT1 增殖 patch 及 RT1/RT2 flux 与
  P1/P2 pressure 六项误差总和趋于零。
- `TwoCellRT2.lean`：r=2 双胞乘积能量正定。
- `ReferenceRT2Conservation.lean`：r=2 参考局部守恒与双胞共享面对角守恒。
- `ReferenceRT2PolynomialMoments.lean`：r=2 整体 face/interior 多项式矩解析链接。
- `TwoCellRT2KKT.lean`：r=2 双胞完整共享面矩 KKT 零核、单射、双射及任意 RHS 有解唯一。
- `ReferenceRT2Reproduction.lean`：r=2 通量/压力精确复现。
- `FinitePatchConservation.lean`：有限 patch 组合守恒与其 r=1/r=2 测度级实例。

## 4. 仍未闭合的根义务

### P2 几何/全局

1. 标量/向量-平方/仿射换元的二维 Lebesgue 桥以及 r=1/r=2 局部 Piola 能量
   已完成；变量系数、压力/散度约束与一般非仿射几何仍未完成；
2. 真实网格 cell/face incidence、共享面 DOF 编号与方向符号；
3. 仿射 Piola 后压力基与散度约束矩阵的严格推导；
4. 一般变系数 `Λ(x)` 的积分/求积、SPD 与稳定性；
5. Dirichlet/Neumann/mixed/pure-Neumann 的具体全局 `B`、边界 RHS、
   兼容条件与 gauge 实例；
6. 全局 Schur/KKT 双射、真实网格全局装配与完整边界条件；抽象 r=1/r=2 双胞
   代数 KKT 已证。

### P3/P4/P5

1. 通量/压力局部和全局 L² 误差估计、RT 插值误差、inf-sup 与网格一致常数；
   当前仅有参考三角形 Taylor L2 余项与多项式精确复现；
2. 直接收敛定理（不把 LP 当根假设）；
3. r=1/r=2 局部仿射 Piola 能量测度桥已证；仍需压力/散度约束桥、变系数与完整 P5；
4. 独立审查、变异测试与最终 goal 完成证据。

## 5. 复现/检查

```sh
cd /Users/jage/AI/hofvm
lake build HOFVM
python3 scripts/lean_verify.py check HOFVM/PFRTTri/ReferenceRT2Conservation.lean
python3 scripts/lean_verify.py check HOFVM/PFRTTri/ReferenceRT2KKT.lean
python3 scripts/lean_verify.py check HOFVM/PFRTTri/AffinePiolaRT2.lean
python3 scripts/lean_verify.py check HOFVM/PFRTTri/ReferenceRT1PolynomialAnalytic.lean
```

## 6. 结论

当前形成的是 **r=1 与 r=2 的参考基/矩/局部质量矩阵/局部 KKT、若干双胞代数
装配、解析积分桥（1D 与迭代区间积分）**的 E1/E2 闭环。它仍不是完整
`pf-rt-tri` 验证：二维 Lebesgue/Fubini、物理约束变换、真实全局网格与边界、
一般变系数、P3 误差、P4 收敛、P5 物理桥仍未完成。

## 7. 2026-12-17 新增进展（Round 188–213）

- 递归 gate（2026-12-17 最新）：104 files，674 theorems，0 failures，
  placeholders/axioms 0；全部仅标准三公理 `[propext, Classical.choice,
  Quot.sound]`；theorem-tree sync files=104，missing_files=[]。
- 几何测度/真实网格预备：
  - `ReferenceLineMeasure.lean`：平面仿射直线及其仿射像零测度、参考三角形
    及其仿射像边集零测度、参考/仿射三角形内部面积、仿射像与边集可测；
  - `ReferenceSquareMesh.lean`：单位正方形双三角网格覆盖、零测度对角交集、
    单元面积 1/2、正方形面积 1、普通/分段函数积分分解、上下单元显式刻画；
- 二维双胞全局 P3 合并：
  - `ReferenceSquareRT1Error.lean`：RT1 flux 全局 L2 Taylor 界
    `(M0²+M1²)/4` 两项之和，且局部误差连续/可积；
  - `ReferenceSquareRT2Error.lean`：RT2 flux 全局 L2 Taylor 界
    `(M0²+M1²)/36` 两项之和；
  - `ReferenceSquareP1Error.lean`：P1 pressure 全局 L2 Taylor 界
    `Mup²/8+Mdown²/8`；
  - `ReferenceSquareP2Error.lean`：P2 pressure 全局 L2 Taylor 界
    `Mup²/72+Mdown²/72`；
- 物理场耦合全局界与守恒：
  - `ReferenceSquareRTPhysicalError.lean`：同一物理场的全局导数界控制两胞，
    RT1/RT2 分别得到 `(M0²+M1²)/2`、`(M0²+M1²)/18`；
  - `ReferenceSquarePPhysicalError.lean`：同一压力场全局导数界控制两胞，
    P1/P2 分别得到 `M²/4`、`M²/36`；
  - `ReferenceSquareConservation.lean`：实际双胞正方形 RT1/RT2 物理守恒，
    共享面对矩分别为 `+1/2` 与 `-1/2` 的非零系数对显式满足消去条件；
- 独立审查与测试记录：
  - `pfrttri-reviewer` 确认几何零测度、积分分解、四个全局界常数与 `hshare`
    符号条件一致；指出文档过时与弱共享面对消实例，已修正；
  - RT1/RT2/P1/P2 双胞全局界及其物理场耦合界均已通过变异测试。
- 二进细分预备：
  - `ReferenceTriangleSubdivision.lean`：四个二进仿射子三角形映射、
    坐标公式、像包含于参考三角形、四子覆盖参考三角形，四子面积均为 `1/8`，
    六对两两交叠均零测度（第一层 a.e. 分区）；
  - 仍缺递归网格与全局收敛定理。
- 仍待完成：
  - 多胞/任意真实网格细化、覆盖与共享面 incidence 的 Lean 形式化；
  - Dirichlet/Neumann/mixed/pure-Neumann 全局边界装配与 gauge；
  - 一般变系数 `Λ(x)`、SPD 与稳定性；
  - 真实网格上的全局 P3/收敛 P4 与 P5 物理桥；
  - 最终独立审查与目标完成证据。

## 8. 最终检查点（2026-12-17，Round 254）

- 当前验证状态：`lake build HOFVM` 成功（9152 jobs）；递归 gate 104 files、
  674 theorems、0 failures、0 placeholders/axioms；全部仅标准三公理；
  theorem-tree sync files=104，missing_files=[]。
- 已完成的局部/双胞桥：
  - 参考与仿射 Piola 代数、RT1/RT2/P1/P2 Taylor 局部 L2 界；
  - 单位正方形双三角网格的覆盖、a.e. 零测度交叠、面积、积分分解；
  - 双胞 RT1/RT2/P1/P2 全局平方 L2 界，以及同一物理场/压力导数界下的
    耦合版本；
  - 实际双胞网格 RT1/RT2 物理守恒，含非零异号共享面矩 `+1/2`/`-1/2` 实例；
  - 参考三角形第一层二进细分：四个子映射、覆盖、面积 `1/8` 及六对零测度交叠。
- 仍未完成（不得宣称完成）：
  1. 递归多胞网格、真实网格覆盖/共享面 incidence 与方向符号的 Lean 形式化；
  2. Dirichlet/Neumann/mixed/pure-Neumann 完整边界装配与 gauge；
  3. 一般变系数 `Λ(x)`、SPD/稳定性与真实 RT 插值/离散解算子链接；
  4. 真实网格序列上的全局 P3 误差阶与 P4 零调优收敛定理；
  5. P5 全网格物理桥与最终独立收口。

## 9. 2026-12-18 检查点（二进网格与 P1/P2 压力全局收敛）

- 递归 gate（最新）：110 files，729 theorems，0 failures，placeholders/axioms 0；
  全部仅标准三公理；`lake build HOFVM` 成功（9158 jobs）；
  theorem-tree sync files=110，missing_files=[]。
- 递归二进网格：
  - 深度 `n` 胞为 `Fin n → Fin 4`，`dyadicJ/dyadicV/dyadicMap` 递归定义；
  - 任意深度全部胞图像覆盖参考三角形，任意不同胞两两零测度交叠（递归 a.e.
    分区）；
  - 任意胞 Jacobian 为 `dyadicSign · (1/2)^n · I`，并有拉回导数界
    `((1/2)^d)^n M`；
  - `ReferenceFinitePartition.lean` 提供有限 a.e. 分区积分分解与分段指示
    函数积分引理。
- 二进参考三角形分段 Taylor 误差收敛（压力；非离散格式/一般网格根定理）：
  - `ReferenceDyadicGlobalP1.lean`：分段 P1 压力误差全局积分等于逐胞积分
    之和，闭式上界 `M²/8·((1/2)^d)^4`，并在 `d→∞` 时趋于 0；
  - `ReferenceDyadicGlobalP2.lean`：分段 P2 压力误差全局积分上界
    `M²/72·((1/2)^d)^6`，并在 `d→∞` 时趋于 0；
  - 两条 `tendsto_zero` 定理均通过 `nhds 0 → nhds 1` 变异测试
    （MUTATION KILLED）；
- 仍未完成（不得宣称完成）：
  1. RT1/RT2 二进全局收敛；
  2. 共享面 incidence、方向符号、局部/全局 DOF 装配；
  3. Dirichlet/Neumann/mixed/pure-Neumann 完整边界装配与 gauge；
  4. 一般变系数 `Λ(x)`、SPD/稳定性以及真实 RT 插值与离散解链接；
  5. P5 全网格物理桥、完整 P3/P4 根定理、最终独立审查与 mutation 记录。

## 10. 2026-12-18 检查点（二进 RT1/RT2 全局收敛与 758 定理 gate）

- 递归 gate（最新）：112 files，758 theorems，0 failures，placeholders/axioms 0；
  全部仅标准三公理；`lake build HOFVM` 成功（9160 jobs）；
  theorem-tree sync files=112，missing_files=[]。
- `ReferenceDyadicRT1.lean`：
  - 标量仿射逆映射、标量 Piola 平滑通量连续性与参考场一般缩放导数界；
  - 全局 RT1 分段误差积分等于逐胞积分之和；
  - 闭式上界 `(M0²+M1²)/4·((1/2)^d)^4`，随深度 `d→∞` 趋于 0。
- `ReferenceDyadicRT2.lean`：
  - 全局 RT2 分段误差积分等于逐胞积分之和；
  - 闭式上界 `(M0²+M1²)/36·((1/2)^d)^6`，随深度 `d→∞` 趋于 0。
- 变异测试：
  - P1/P2/RT1/RT2 四条二进全局 `tendsto_zero` 定理均通过
    `nhds 0 → nhds 1` 变异测试（MUTATION KILLED）。
- 正则性去全局界：
  - 二进拉回导数界新增仅需参考三角形上导数界的版本；
  - P1/P2/RT1/RT2 均有 `_of_contDiff` 全局收敛版本，导数界由
    `ContDiff` 与参考三角形紧性自动取得，不再需要全 `Fin 2 → ℝ` 导数界。
- 仍未完成（不得宣称完成）：
  1. 共享面 incidence、方向符号、局部/全局 DOF 装配；
  2. Dirichlet/Neumann/mixed/pure-Neumann 完整边界装配与 gauge；
  3. 一般变系数 `Λ(x)`、SPD/稳定性以及真实 RT 插值与离散解链接；
  4. P5 全网格物理桥、完整 P3/P4 根定理、最终独立审查与收口。
