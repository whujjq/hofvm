# 假设账本（当前参数自由 Lean 树，2026-12-16 重建）

> **旧账本已归档。** 原 LS+SIPG 旧主线的 A1–A9/B1–B3/C1、H1–H13、D1–D5、
> `ηs/η0/hbig/hηle/ηmin/C_grad` 等假设清单保存在
> `archive/lean-penalty-sipg/assumption-ledger-legacy.md`。旧账本中的
> `HOFVM/*.lean` 路径现对应 `archive/lean-penalty-sipg/HOFVM/*.lean`。
> 旧假设不属于当前参数自由方向，不得混入当前证明上下文。

## 0. 当前标准摘要（2026-12-16）

- **P4（硬红线）**：当前 Lean 定理/定义中不得含自由罚参数、稳定化幅度、权重或经验
  阈值；只允许由几何、材料、维度唯一确定或精确代数定义导出的量。若必须有参数，
  必须给出严格闭式/最优估计并证明作用，否则不用。
- **D0**：cell moments 不是必选项；任何真实承载高阶信息/精度的解自由度或机制均可
  （cell/face/edge/flux/trace moments、RT/MFD/HHO 未知量、高阶重构等）。
- **核心**：局部守恒（明确 cell-centered 或 dual-cell 口径）、SPD/核与可解易解性、
  实际误差估计（收敛阶）。
- **关于 LP**：线性保持只是二阶相容的充分性工具，不是收敛阶证明的逻辑前提；
  Lean 根定理应直接由稳定性 + 逼近性 + 一致性/误差方程推出，不把 LP 作为假设。
- **物理算子桥**：抽象模板（如 A4/A5/A6）不是格式证明；必须把自由度、几何、装配、
  荷载、边界行与具体离散算子接起来，并逐条 discharge binder。

## A. 当前库通用模板的假设（`HOFVM/EnergyInfSup.lean`）

当前最高层通用模板 `energy_error_of_infsup` 对任意 `V`（`NormedAddCommGroup V`）
和任意 `a_h : V → V → ℝ` 给出；以下均为**显式 binder**，不是已对任何新格式证明的事实：

| 编号 | Lean 名称 | 精确含义 | 数学性质 | 当前状态 |
|---|---|---|---|---|
| A4 | `Approximates I_h semi u C_app h k` | `‖u - I_h u‖ ≤ C_app * h^k * semi u` | 逼近误差界 | 抽象假设；具体格式需证明 |
| A5 | `InfSup a_h β` | 对每个 `v ≠ 0`，存在 `w ≠ 0` 使 `β ‖v‖ ‖w‖ ≤ |a_h v w|` | 离散 inf–sup 稳定性 | 抽象假设；不要求对称/强制/LP；具体格式需证明 |
| A6 | `DualConsistent R_h semi u C_cons h k` | 对每个 `w`，`|R_h u w| ≤ C_cons * h^k * semi u * ‖w‖` | 对偶范数一致性/截断误差界 | 抽象假设；具体格式需证明 |
| ErrEq | `ErrorEquation a_h I_h R_h u p_h` | 对每个 `w`，`a_h (I_h u - p_h) w = -R_h u w` | 离散误差方程 | 抽象假设；需从具体格式方程推出 |
| 技术条件 | `hβ : 0 < β`、`hCcons : 0 ≤ C_cons`、`hh : 0 ≤ h`、`hsemi : 0 ≤ semi u` | 常数/尺度非负性 | 技术条件，不是 FVM 假设 | 保留 |

`energy_error_of_infsup` 的结论：
`‖u - p_h‖ ≤ (C_app + C_cons/β) * h^k * semi u`。
注意：这里 `‖·‖` 是 `V` 的抽象范数，`semi` 只是抽象函数；`V` 不一定是能量空间，
`a_h` 不一定是双线性 SPD，`semi` 也未被要求是半范数。具体格式必须实例化这些对象并
说明范数含义；抽象模板不能作为能量范数收敛定理。

## B. 强制版模板（`HOFVM/CoerciveInfSup.lean`）

| 编号 | Lean 名称 | 精确含义 | 数学性质 | 状态 |
|---|---|---|---|---|
| Coec | `Coercive a_h α` | `0 < α ∧ ∀ v, α * ‖v‖^2 ≤ a_h v v` | 强制性/椭圆性 | 抽象假设；具体格式需证明 |
| — | `infSup_of_coercive` | `Coercive a_h α → InfSup a_h α`（取 `w=v`） | 通用代数桥 | 已证（条件于 Coec） |
| — | `energy_error_of_coercive` | 强制版误差界（β 以 α 代入） | 通用模板 | 条件于 Coec/A4/A6/ErrEq |

## C. 其他当前库模块的假设与状态

| 模块 | 显式假设/binder | 性质 | 是否已对具体格式 discharge |
|---|---|---|---|
| `P2Energy.lean` | 同 A4/A5/A6/ErrEq（`k=2`）或 Coec/A4/A6/ErrEq | `k=2` 模板特化 | 否；只是模板调用 |
| `BoundaryFace.lean`、`GlobalConsistency.lean` | 无隐藏分析假设；几何/边界对象作为参数 | 组合反对称/望远镜恒等式 | 代数/组合引理，具体边界装配仍需接入 |
| `EnergyGram.lean` | 能量双线性型对称/非负等结构参数 | Gram 对称、正定模板 | 代数模板 |
| `MomentCancellation.lean`、`PkReconstruction.lean`、`Recovery.lean`、`Lagrange1D.lean` | 无调优参数；多项式/矩阵/数据对象为参数 | 矩位移、重构、恢复、对偶基代数 | 代数恒等式；具体网格/自由度需例化 |
| `RecoverySpectral.lean` | `RecoverySpectralBound`（一致谱界 $c_0 I \le A^\top W A \le C_0 I$）；矩余项桥的 Bramble–Hilbert 数据界与 Lipschitz/缩放参数 | 恢复稳定性与余项桥的抽象条件 | 否；谱界、矩余项仍为 binder，需对具体 patch/网格族证明 |
| `Taylor.lean`、`LineRestriction.lean`、`TaylorGeneric.lean`、`BrambleHilbert.lean` | 光滑性/导数界/$C^{k+1}$ 或 Taylor 余项数据等 | 标准 Taylor/Bramble–Hilbert 分析 | 通用分析工具；具体正则性假设需在格式定理中声明 |
| `GaussQuadrature.lean` | 无额外参数；证明 [-1,1] 上 3 点 Gauss 对次数 ≤5 多项式精确 | 精确求积引理 | 通用引理；面几何 transport/具体通量接线未做 |

## D. 当前格式级未闭合义务（尚无具体新格式根定理）

1. **实际格式定义**：参数自由方案的自由度、几何、装配、荷载、边界行、核/规范
   （cell moments 可选用，也可用面/边/通量/迹未知量等；不得含调优参数）。
2. **稳定性**：对实际算子证明 SPD/核或离散 inf–sup，并给出 $h$ 无关常数；
   若用强制路线，需从几何/材料证明 1 个 `Coercive` 实例。
3. **逼近性**：证明该格式的 `Approximates`（或 `RecoverySpectralBound` 等具体版本）。
4. **一致性/误差方程**：证明实际单元残差/面通量/边界项满足 `DualConsistent` 与
   `ErrorEquation`；不得把一致性恒等式作为未证 binder。
5. **直接收敛阶定理**：从以上三步直接推出目标阶，不以 LP 为假设；若 LP 作为
   推论/diagnostic，应另行陈述，不放在根定理前提中。
6. **物理桥与审计**：Lean 定义与锁定 spec 的 DOF/几何/装配/边界一致；
   `#print axioms` 仅标准三公理、无 `sorry`/`admit`/自定义 `axiom`；
   变异测试与独立审查。

当前状态：以上格式级根定理均尚未存在；`HOFVM/` 仅有通用参数自由工具。

**2026-12-16 concrete candidate:** `pf-rt-tri` is numerically `usable-in-scope`
(`probe/energy/pf-rt-tri/`, E0+E1; no scheme-level Lean theorem). Its D0 uses
cell pressure `P_r` moments (optional policy; not a mandatory requirement), its P4
parameter list is empty, and its next Lean obligation is to instantiate the actual
RT_r/Piola face-moment/assembly/boundary operator and prove the scheme-level
stability/approximation/consistency/convergence result without assuming LP.

## E. P0 代数层（`HOFVM/PFRTTri/KktAlgebra.lean`，2026-12-16）

本层新增显式假设（**必须由后续 RT 几何层 discharge，不能作为根定理已证事实**）：

| 编号 | Lean 名称 | 精确含义 | 状态 |
|---|---|---|---|
| P0-W | `QuadPosDef W` | `Wᵀ = W` 且 `∀ x≠0, 0 < x ⬝ᵥ (W x)` | 抽象假设；实际需证明 `W_K = ∫ Λ⁻¹ φᵢ·φⱼ` 对称 PD |
| P0-B | `Function.Injective B.mulVec` | 通量约束矩阵列满秩（Dirichlet/mixed 情形；pure Neumann 需 gauge 后另行证明） | 抽象假设；实际需从 `div RT_r = P_r` 与边界条件证明 |

已证结论（仅标准三公理）：

- `QuadPosDef.isUnit`, `QuadPosDef.mulVec_eq_zero`；
- `schur_quadPosDef`：上述假设 ⇒ `A = Bᵀ W⁻¹ B` 对称正定；
- `kktMap_eq_zero_iff`, `kktMap_injective`：KKT 映射的核为零、单射。

本层**不含**：网格/积分/RT 基/Piola/边界/逼近/离散 inf–sup/误差方程/收敛阶。
下一层目标是参考三角形 RT_1 局部代数与实际几何/装配，逐条 discharge P0-W/P0-B。

## F. PFRTTri 分析层显式假设（2026-12-17）

以下均为定理参数中的显式 binder，不是已对真实网格/边界/变系数 discharge 的事实：

| 编号 | Lean 名称/位置 | 精确含义 | 状态 |
|---|---|---|---|
| F1 | `ReferenceAffineTaylorApprox`、`ReferenceAffineRT1Taylor`、`ReferenceAffineRT2Taylor` 的 `M0/M1` | 光滑参考/物理场在参考三角形上的 `D²`/`D³` 范数上界 | 局部 Taylor 界的显式正则性假设；不是几何假设 |
| F2 | `ReferenceUniformScaling` 的 `hh : 0 < h`、`hs→0` | 均匀缩放参数与极限 | 显式缩放假设；无调优参数 |
| F3 | `ReferenceTranslatedScaling` 的 `v : Cell→Fin2→ℝ` | 各胞平移中心 | 固定有限 patch 的几何参数；真实网格覆盖/不交未证 |
| F4 | `ReferenceGrowingPatch*` 的 `hcount : N_n h_n² ≤ C` | 胞数增长与网格尺度关系 | **显式网格计数假设**；未从真实几何网格生成定理 discharge |
| F5 | `ReferencePhysicalConservation` 的 `hpos`、`hanti`、`mate` | 正 determinant、内部面反对称配对 | 代数/组合守恒假设；物理边界法向积分与真实 incidence 未证 |
| F6 | `ReferencePiolaAlgebra` | 无额外假设；仅 `J.det≠0` | 代数恒等式，已验证只依赖标准三公理 |
| F7 | `ReferenceSquareRTPhysicalError` / `ReferenceSquarePPhysicalError` 的 `M0/M1/M` | 物理场在整个 `Fin 2 → ℝ` 上的 `D²`/`D³` 导数范数界；上下单元共用 | 固定单位正方形 `h=1` 的耦合界显式正则性假设；二进 P1/P2/RT1/RT2 全局收敛已有仅用参考三角形上导数界的版本，并用紧性从 `ContDiff` 自动取得界（`_of_contDiff`），不再需要全局界 |
| F8 | `ReferenceSquareConservation` 的 `hshare` | 双胞共享对角线的零阶 `actualFaceMoment` 消去条件 | 零阶面矩守恒的显式假设；已给出非零异号面矩 `+1/2`/`-1/2` 实例，但尚未一般地从几何 DOF 识别推出 |
| F9 | `ReferenceTriangleSubdivision` / `ReferenceDyadicMesh` | 无额外假设；四个二进子映射、递归胞映射、递归覆盖与**同一深度**任意不同胞两两零测度交叠 | 同深度递归 a.e. 分区已证（不同深度胞嵌套、可正测度重叠）；共享面 incidence、方向符号与全局装配未完成 |
| F10 | `ReferenceVariableEnergyRT1/RT2` 的 `α` 强制性（参考胞显式 `α` 与点态版本） | 参考三角形上连续的四分量变系数；矩阵 W SPD 另需对称 `a01=a10` | 已 discharge：`ReferencePointwiseCoercivity` 由点态严格正 + 紧性推出统一下界，`_of_pointwise` 已证明 r=1/r=2 参考胞变系数矩阵 W SPD，`ReferenceVariableFinitePatch` 给出有限 patch 参考质量能量正性；真实胞物理几何、共享面 incidence 与全局约束装配仍待完成 |

**仍未 discharge 的核心假设/缺口**：真实二维网格生成（覆盖固定区域、互不相交/零测度交叠）、
真实共享面 incidence 与装配、Dirichlet/Neumann/mixed 全部边界及 gauge、一般
变系数 `Λ(x)`、物理边界法向通量积分、真实网格序列的全局 P3/P4 收敛。
不得把 F4 的计数假设或 F3 的有限 patch 结果宣称为全局 P4 完成；
F10 的统一下界也不得在未证明点态 SPD+紧性推出前宣称为一般变系数 W SPD。

**2026-12-17 更新**：`ReferencePhysicalFaceMoment.lean` 已补齐
`physicalFaceMomentRT1/RT2_eq_actual` 与单胞、有限 patch 上物理散度积分到
`physicalFaceMoment` 边界的等式；因此“物理边界法向通量积分”的局部逐边桥
已证。仍缺真实共享面 incidence 的几何实现、边界条件装配与全局网格序列。

## G. PFRTTri 第一层二进、块装配与边界接口（2026-12-18）

| 编号 | Lean 名称/位置 | 精确含义 | 状态 |
|---|---|---|---|
| G1 | `ReferenceGlobalBlockAssembly` | 块对角质量/约束及逐胞乘积 KKT | 已证；**块对角/逐胞乘积**，未施加共享面耦合、压力跨胞耦合或边界 |
| G2 | `ReferenceDyadicIncidence` | 第一层四子面 `faceMate`、六个边界面、三个内部面集相等 | 已证；**仅第一层**；递归多层 incidence 未完成 |
| G3 | `ReferenceDyadicFirstPatchConservation` 的 `hanti` | 共享面 reference **零阶**面矩反号胶合 | 条件假设；仅 zeroth face moment，不是完整 H(div) 面矩/通量连续性；已给出 RT1/RT2 零内部面矩和非零内部零阶面矩显式实例，但一般几何/DOF 自动胶合未证 |
| G4 | `ReferenceRTDofReal` | 实系数 RT1/RT2 矩矩阵双射、任意实矩唯一提升 | 已证；局部参考胞矩代数 |
| G5 | `ReferenceDirichletRT1/RT2`、`ReferenceDirichletKKT` | 面矩数据参数化、面矩提升、局部面矩边界 KKT | 已证；**局部 reference cell**；按锁定 spec 固定 flux 面矩是 **Neumann/essential** 规则（文件名为历史命名），不是 weak Dirichlet；weak Dirichlet 边界泛函 `G_D` 未定义/未形式化 |
| G6 | `ReferencePureNeumannCompatibility` 的 `hcompat` | 压力 RHS 与常数压力核向量正交 | 局部兼容条件；已证此时 gauge 乘子为零并得唯一局部相容解；全局纯 Neumann 兼容/边界数据未证 |
| G7 | `ReferenceReducedKKT` 的 `hF`、`hBF` | 通量子空间参数 `F` 单射、`FᵀB` 单射 | 通用假设；已在 `ReferenceMixedRT1/RT2` 对具体 edge0 essential/Neumann、edges1,2 自由（齐次 weak-Dirichlet）局部实例 discharge；`ReferenceWeakConstraintBridge` 已形式化未加权 `Dᵀ` 到 weak `DᵀM_p` 的压力质量换元桥（局部具体实例）；其他边组合/一般网格未证 |
| G8 | `ReferenceMixedBoundaryData` | 非齐次 essential/Neumann 面矩提升与 reduced mass-RHS shift | 已证；仅局部 RT1/RT2 edge0 essential 数据实例；使用未加权 `Dᵀ`；weak Dirichlet `G_D` 在 `ReferenceWeakDirichletLoad` 中给出局部 edges1,2 版本；constraint 块 shift、跨胞兼容/全局装配未证 |
| G9 | `ReferenceGlobalCoupledAssembly` 的 `hStack` | stacked constraint `Bstack = [blockDiagRect B, C]` 单射 | 通用耦合 KKT 定理以该单射为显式假设；两胞 RT1 + 单条 continuity constraint 的非平凡实例已 discharge；完整多胞共享面全矩 C 的 rank 未证 |
| G10 | `ReferenceGlobalContinuityRT1` | RT1 两胞 edge1 两阶共享面矩 C、Bstack | 两胞 RT1 全两矩连续性实例已证；仅局部两胞、非 RT2/非一般多胞 |
| G11 | `ReferenceGlobalContinuityRT2` | RT2 两胞 edge1 三阶共享面矩 C、Bstack | 两胞 RT2 全三矩连续性实例已证；一般多胞物理 C rank 未证 |
| G12 | `ReferencePhysicalLoad` | 参考胞 P1/P2 load moment 泛函与 reference load KKT | 仅参考胞 symbolic moment/load 泛函；全局 load/边界/真实 analytic/measure 泛函未证 |
| G13 | `ReferenceInterpolationRT1` | 参考胞 RT1 实矩插值/局部 divergence bridge | 仅参考胞 RT1；完整 P1 commuting diagram、pressure L2 projection、global piecewise interpolation 与 RT2 插值未证 |
| G14 | `ReferenceInterpolationRT2` | 参考胞 RT2 实矩插值/局部 divergence bridge | 仅参考胞 RT2；global piecewise/Piola/commuting diagram 未证 |
| G15 | `ReferencePressureProjection` | 参考胞 P1/P2 symbolic Galerkin projection | 仅参考胞 `triIntegralR`；独立 Lebesgue measure bridge 与 global projection 未证 |
| G16 | `ReferenceGlobalLoadAssembly` | 全局 cell load/RHS 与 block/reduced KKT | 仅 cell load/RHS 块；完整 stacked coupled condition C 的 boundary/continuity RHS shift 与 multiplier coupling 未证 |
| G17 | `ReferenceDiscreteErrorEquation` | KKT residual/error 方程 | 精确代数恒等式；解析 residual/consistency/approximation 与 h-independent stability 未证 |
| G18 | `ReferenceMixedConvergenceInterface` 的 stability/approximation/consistency | 抽象 mixed 收敛接口 | 所需具体 global mesh/boundary/插值/稳定性实例未证；不得当作 pf-rt-tri 根定理 |
| G19 | `ReferenceGlobalContinuityFirstLevelRT1` | 第一层四胞 RT1 6 行 C/Bstack | 第一层四胞 RT1 全矩连续性实例已证；仅代数 difference-zero、非物理外法向、非 RT2/一般多胞 |
| G20 | `ReferencePressureProjectionLebesgue` | 实多项式 L2 pairing = triIntegralR | 仅实多项式受限桥；任意 L2 数据与 global projection 未证 |
| G21 | `ReferenceInterpolationResidual` | 参考胞 RT1/RT2 interpolation+projection 残差 | 仅参考胞代数误差方程；无 global consistency/stability/P3 |
| G22 | `ReferenceGlobalContinuityFirstLevelRT2` | 第一层四胞 RT2 9 行 C/Bstack | 第一层四胞 RT2 全矩连续性已证；一般多胞/物理朝向未证 |
| G23 | `ReferenceGlobalBoundary` | 全局边界分类/分区/selectors | 仅 patch-local reference-face 接口；global RHS/边界行/兼容/gauge 未证 |
| G24 | `ReferenceGlobalPressureProjection` | 全局 block P1/P2 压力投影 | 仅 cellwise reference triangle 配对；physical Jacobian/L2 与 global KKT coupling 未证 |
| G25 | `ReferenceGlobalBoundaryRHS` | first-level RT1 / depth2 RT2 全局边界 RHS | 仅 flux 块带宽边界项、selected Neumann selector、局部参考面；压力边界 trace/全局兼容未证 |
| G26 | `ReferenceGlobalPressureProjectionPhysical` | physical affine L2 pressure pairing bridge | 仅 continuous polynomial/affine Jacobian pairing；独立 physical projection normal eq/commuting 未证 |
| G27 | `ReferenceGlobalCoupledRHS` | 全局 stacked RHS shift/lifted error equation | 精确线性代数；解析 consistency/收敛根未证 |
| G28 | `ReferencePhysicalInterpolationRT1` | 物理 affine RT1 Piola 插值 | 仅 affine-cell polynomial flux；global piecewise/收敛未证 |
| G29 | `ReferencePhysicalInterpolationRT2` | 物理 affine RT2 Piola 插值 | 仅 reference/affine-cell；physical moment bridge/global 未证 |
| G30 | `ReferenceDivergenceConsistency` | 局部 weak-divergence residual/consistency | 仅 RT-span vanishing 与 exact residual；analytic O(h^k) bound、global stability 未证 |
| G31 | `ReferenceGlobalInterpolation` | 全局 piecewise 物理插值/局部平衡 | 无共享面连续性/H(div)；boundary-only balance 依赖未证 hanti；无 global interpolation bound |
| G32 | `ReferenceGlobalKKTStability` | 固定有限系统 residual-error 界 | 常数非 h-independent/mesh-uniform；未 discharge MixedResidualStability |
| G33 | `ReferenceGlobalResidualConsistency` | 全局 weak divergence/load residual | 仅精确代数公式；O(h^k) bound、global stability 未证 |

**G 层仍未 discharge 的义务**：递归多层共享面 incidence 与朝向；一般
共享面面矩胶合（非显式系数）；完整压力 Dirichlet/Neumann/mixed 边界语义与
全局边界行；跨胞耦合全局装配；真实 RT/P 插值、离散解误差方程与 P3/P4；
P5 全网格物理桥与最终收口。G 层定理不得单独宣称为一般多边形新格式或全局
离散格式根定理。

## H. PFRTVertexDual 具体补丁的假设边界（2026-12-18）

| 编号 | Lean 名称/位置 | 精确含义 | 状态 |
|---|---|---|---|
| H1 | `CentroidDualPatch.dualPoint` / `dualCell` | 单位正方形的九个显式几何点和四个 CCW 对偶胞 | 固定 Cartesian 几何，无自由参数；每胞面积 `1/4` 与总面积 1 已证 |
| H2 | `incidentFace` / `incidentSign` | 12 个 canonical face 与四胞 outward sign | 显式组合定义；共享面 3/5/7/8 同面反号已证 |
| H3 | `dualPatch_global_balance` 的 `F : Fin 12 → ℝ`、`load : Fin 4 → ℝ` | 任意单值面通量与任意对偶胞荷载 | 不是稳定性/收敛假设；总残差=外边界通量−总荷载已无条件证明 |
| H4 | `dualPatch_conservative_solution` 的 `hlocal` | 四个局部残差分别为零 | 仅用于从局部平衡推出总平衡的显式前提，不冒充 KKT 可解性、SPD 或收敛假设 |

本模块没有引入 `sorry`、`admit`、自定义 axiom 或新的数学 binder 来洗白 SPD/收敛。
仍未 discharge 的格式级义务是：一般许可畸变网格的质心对偶覆盖/流形；实际非仿射
RT/Piola 质量、约束和边界装配；`W_ff`/压力 Schur 的网格一致正定性；纯 Neumann 恰常数核；
RT/压力插值逼近、一致性与误差方程；r=1 二阶、r=2 三阶且常数网格无关的根定理。
数值广义特征值和观测斜率不得 discharge 这些义务。当前会话未使用独立代理审查。

## I. PFRTPolygonMacro 宏观压力 Schur 代数桥的假设边界（2026-12-18）

`HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean` 只证明 cell-centered 多边形宏观 RT/FVE
（`pf-rt-polygon-macro-v1`）的**条件性代数传递**；以下 binder 不是已 discharge 的几何/格式事实：

| 编号 | Lean 名称/位置 | 精确含义 | 状态 |
|---|---|---|---|
| I1 | `macro_schur_quadPosDef` 的 `hW` / `macro_blockTransfer_schur_quadPosDef` 的 `hW` | 辅助 RT 通量质量矩阵（`W` 或消除本质边界后的 `W_ff`）对称正定 | 假设；实际 ear-clipping 辅助三角化上的 `W_ff` SPD 未形式化（数值小 patch 正定仅是有限诊断） |
| I2 | 同上的 `hB` | `B_fine`（或自由行限制后的 `B_f`）列满秩 / `mulVec` 单射 | 假设；实际辅助 RT 约束矩阵、边界行与纯 Neumann gauge 下的列秩未证 |
| I3 | 同上的 `hT` / `macroPressureTransfer_mulVec_injective` | 宏观压力转移 `T` 单射（满列秩） | 由局部块单射 + owner 满射推出；`r=1,2` 由 `h_K≠0 ∧ detJ≠0` 推出；`r≥3` 仅抽象块假设 |
| I4 | `transferBlockRT1/RT2_injective_of_triangle`、`macroPressureTransfer_RT{1,2}_injective` 的 `hh`、`hdet`、`hsurj` | 每个辅助三角形 `det J_τ ≠ 0`、宏压力尺度 `h_K ≠ 0`、每个原始多边形至少拥有一个辅助三角形 | 几何假设；由 ear-clipping 合法性、正面积与 `len(triangles)=len(v)-2` 在 Python 验证，但未在 Lean 从几何算法证明 |
| I5 | `macroPressureTransfer` 的 `owner`/`localBlock` 块结构与 `transferBlockRT1/RT2` | adapter 的 `T` 行 `τ*np+i`、列 `K*np+j`；`r=1,2` 局部系数矩阵按 `Qmons` 顺序与 adapter 一致 | 数值/符号逐块核对 `T` 误差 0.0；Lean 中为定义，未从实际多项式/Piola 求值形式化 |
| I6 | `schur W B_macro = Tᵀ * schur W B_fine * T`、`macro_reduced_equation` | 宏观约束/载荷装配 `B_macro=B_fine*T`、`f_macro=Tᵀ f_fine`；宏观 Schur 是细 Schur 的合同 | 已证代数恒等式；只在正常方程/载荷假设成立时给出 Galerkin 投影 |

本模块没有 `sorry`/`admit`/自定义 axiom；标准三公理。它**不**证明：ear-clipping 几何、
实际 `W_ff/B_f`、边界/纯 Neumann gauge 与宏观装配的连接、网格一致 SPD/Poincaré、inf-sup、
逼近/一致性/误差方程、H¹/L² 收敛、任意多边形普适定理或完整 KKT 鞍点 SPD。数值 E0/E1
（含 r=1 flux exactness 与 flux r+1 两条红目标）不是证明，也不得用来 discharge 上述 binder。
