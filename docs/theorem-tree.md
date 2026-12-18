# HOFVM 定理树（当前参数自由 Lean 树，2026-12-16 重建）

> **旧树已归档。** 原 67 模块的 LS 恢复 + 罚 SIPG 证明树（含根定理
> `fvm_end_to_end_energy`、`fvm_end_to_end_energy_k3/k4`、
> `l2_end_to_end_k3/k4`、`hofvm_energy_convergence` 及其
> `ηs/η0/hbig/hηle/hηmin/C_grad` 等罚参数假设）已整体移入
> `archive/lean-penalty-sipg/`，连同旧定理树与假设账本快照；旧 `CMath/`
> 遗留树移入 `archive/lean-legacy/`。两棵旧树均不由默认 `lake build` 构建，
> 不得作为当前定理树、路线评分或报告依据。需要查阅旧资产时见
> `archive/lean-penalty-sipg/README.md` 与 `archive/lean-penalty-sipg/theorem-tree-legacy.md`。
>
> **构建核验（2026-12-16）**：新 `HOFVM/` 19 模块 `lake build HOFVM` 成功；输出所列
> 定理的 `#print axioms` 仅为 `[propext, Classical.choice, Quot.sound]`。

## 当前方向原则（2026-12-16）

- **零调优参数**：当前定理树不允许出现自由罚参数、稳定化幅度、权重或经验阈值；
  任何此类定理/定义属于归档的 parameter-dependent 方向。
- **cell moments 非必选**：新增解自由度可以由 cell moments、面/边矩、迹矩、通量矩、
  RT/MFD/HHO 未知量或高阶重构承载；D0 不再绑定 cell moments。
- **核心目标**：局部守恒（明确 cell-centered 或 dual-cell 口径）、SPD/核与
  可解易解性、以及实际误差估计。
- **线性保持不是硬前提**：LP 只是二阶相容的一条充分性工具；Lean 中优先直接证明
  收敛阶（稳定性 + 逼近性 + 一致性/误差方程），不以 LP 作为假设。
- **直接证明收敛阶**：不把 A4/A5/A6 或整条误差界作为“已证”呈现，必须对具体参数自由
  格式逐条 discharge；不得用抽象 template 冒充物理算子证明。

## 当前 Lean 库：`HOFVM/`（仅参数自由通用工具）

`lakefile.toml` 当前只定义 `lean_lib HOFVM`，根模块 `HOFVM.lean` 导入以下 19 个模块：

| 模块 | 内容/用途 | 状态 |
|---|---|---|
| `HOFVM/EnergyInfSup.lean` | 抽象 Strang 模板：`Approximates`、`InfSup`、`DualConsistent`、`ErrorEquation`；定理 `energy_error_of_infsup` | 通用模板；A4/A5/A6/误差方程为显式 binder，未绑定任何具体格式；不要求对称/强制/LP |
| `HOFVM/CoerciveInfSup.lean` | `Coercive`、`infSup_of_coercive`、`energy_error_of_coercive` | 通用代数桥 |
| `HOFVM/P2Energy.lean` | `k=2` 的抽象模板特化 `p2_energy_error_of_infsup/coercive` | 通用模板 |
| `HOFVM/BoundaryFace.lean` | 边界单侧面模型、内面反号、`conservation_telescoping`（含边界和） | 通用组合引理 |
| `HOFVM/GlobalConsistency.lean` | 含边界残差配对恒等式、单元平均差界 | 通用组合/分析引理 |
| `HOFVM/EnergyGram.lean` | 能量双线性型/Gram 矩阵对称与正定模板 | 通用代数 |
| `HOFVM/MomentCancellation.lean` | 多项式位移/矩抵消恒等式 | 通用代数（仅在选用矩时有用） |
| `HOFVM/Recovery.lean` | 通用最小二乘恢复代数 | 通用代数 |
| `HOFVM/Lagrange1D.lean` | 一维 Lagrange/对偶基工具 | 通用代数 |
| `HOFVM/RecoverySpectral.lean` | 一致谱界模板与矩余项桥 | 通用模板；谱界/矩余项 binder 尚未对具体格式 discharge |
| `HOFVM/PkReconstruction.lean` | 多项式重构基/唯一可解工具 | 通用代数 |
| `HOFVM/Taylor.lean` | Taylor 余项基础 | 通用分析 |
| `HOFVM/LineRestriction.lean` | 线段限制/导数合成 | 通用分析 |
| `HOFVM/TaylorGeneric.lean` | 泛型 Taylor 余项 | 通用分析 |
| `HOFVM/BrambleHilbert.lean` | Bramble–Hilbert 型逼近工具 | 通用分析 |
| `HOFVM/GaussQuadrature.lean` | [-1,1] 上 3 点 Gauss–Legendre 对次数 ≤5 多项式精确 | 通用求积 |
| `HOFVM/PFRTTri/KktAlgebra.lean` | **P0 新增（2026-12-16）**：对称正定 `W` + 列满秩 `B` ⇒ 约化 `A = Bᵀ W⁻¹ B` 对称正定；KKT 映射 `(c,u) ↦ (W c - B u, -Bᵀ c)` 核为零、单射；`#print axioms` 仅标准三公理 | **代数中间层，不是收敛根定理**；`W` 正定与 `B` 列满秩是显式假设，尚待实际 RT 几何/边界层 discharge |
| `HOFVM/PFRTTri/KktBijective.lean` | **P0 有限维 KKT 双射（2026-12-16）**：`kktLinear`；`kktMap_bijective`：任意 SPD `W` 与列满秩 `B` 的抽象 KKT 映射是有限维线性双射，任意 RHS 唯一解；标准三公理 | 抽象 SPD/列满秩条件已闭合；实际网格/边界/gauge 的 `B` 核结构与物理装配仍待补 |
| `HOFVM/PFRTTri/ReferenceRT1.lean` | **P1a 新增（2026-12-16）**：参考三角形 `RT_1=(P_1)^2+xH_1` 的 8 维缩放单项式基、`div` 线性化、`div RT_1` 对 `a+bξ₀+cξ₁` 的显式满射；标准三公理 | 局部代数第一步；**尚无**面/胞 DOF 矩阵 unisolvence 与局部 `W` SPD 证明，也非收敛根定理 |
| `HOFVM/PFRTTri/ReferenceRT1DOF.lean` | **P1b 部分（2026-12-16）**：显式参考 `RT_1` 面/内部矩 8×8 DOF 矩阵 `dofMatrix`、显式左逆 `dofLeftInverse`，`dofLeftInverse * dofMatrix = 1`（ext+simp+norm_num，无 native_decide）、`dofMatrix_isUnit`；标准三公理 | 矩阵可逆已证；**面/内部矩泛函与矩阵项的具体链接**、局部 `W` SPD 仍待补；不是收敛根定理 |
| `HOFVM/PFRTTri/ReferenceRT1Mass.lean` | **P1b 部分（2026-12-16）**：参考 `RT_1` `Λ=I` 的显式 8×8 质量矩阵 `massMatrixRT1`、有理 `L D Lᵀ` 分解、`massL` 左逆、`massMatrixRT1_quadPosDef` 证明对称正定；标准三公理 | SPD 仅针对显式有理参考矩阵；符号面/内部矩泛函链接与一般常系数/变系数 `W` 仍待补；不是收敛根定理 |
| `HOFVM/PFRTTri/ReferenceRT1Integrals.lean` | **P1b 积分/矩阵链接 + 参考 unisolvence（2026-12-16）**：`monomialIntegral`、`polyMoment`/`triIntegral`、三边法向矩与内部矩泛函；`dofMatrixMoments_eq_dofMatrix`、`massMatrixMoments_eq_massMatrixRT1`；行的加法/数乘线性与 `referenceMomentFun_injective`（标准参考矩在 `RT_1` 系数上单射）；标准三公理 | 参考三角形 `RT_1` 的符号积分/DOF/质量矩阵链接与参考 DOF 单射已闭合；**尚未**证明与 Mathlib `MeasureTheory`/Lebesgue 积分的同一性，也未做仿射 Piola/一般 Λ/P2–P5 |
| `HOFVM/PFRTTri/ReferenceMonomialMass.lean` | **P2 能量积木（2026-12-16）**：`{1,x,y,x²,xy,y²}` 的显式 6×6 参考质量矩阵、有理 `L D Lᵀ` 分解、`monomialMassMatrix_quadPosDef`（SPD）；标准三公理 | 这是标量 Gram 积木；尚未接入一般常系数 `Λ` 的向量 `W_K`、仿射 Piola 或全局装配 |
| `HOFVM/PFRTTri/ReferenceMonomialMass3.lean` | **P2 r=2 标量 Gram 基础（2026-12-16）**：十个标量单项式 `{1,x,y,x²,xy,y²,x³,x²y,xy²,y³}` 的精确参考质量矩阵、有理 `L D Lᵀ` 证书、`monomialMassMatrix3_quadPosDef`（SPD）；标准三公理 | 标量 degree≤3 Gram SPD 已证；尚未构造/证明 `RT_2` 向量局部质量矩阵 SPD 或仿射 Piola 能量 |
| `HOFVM/PFRTTri/ReferenceRT2Energy.lean` | **P2 r=2 常张量质量矩阵（2026-12-16）**：`rt2XVec`/`rt2YVec`、`rt2MassMatrix`（15×15）；`rt2MassMatrix_dotProduct`（与二次能量一致）、`rt2MassMatrix_quadPosDef`（`a>0, ac-b²>0` 时 SPD）；标准三公理 | r=2 参考向量质量矩阵 SPD 已证；r=2 DOF/unisolvence、仿射 Piola 物理能量、全局装配与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceRT2KKT.lean` | **P2 r=2 参考局部混合 KKT（2026-12-16）**：`referenceRT2_kktMap_bijective` 与 `referenceRT2_kktMap_exists_unique`：任意 RHS 的参考 r=2 局部 KKT 有唯一解；标准三公理 | r=2 参考局部 KKT 可解/唯一已证；全局装配/边界/gauge 与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/AffinePiolaRT2.lean` | **P2 r=2 仿射 Piola 局部 KKT（2026-12-16）**：`affinePiolaRT2MassMatrix`；`affinePiolaRT2MassMatrix_quadPosDef`（`detJ>0, LamInv` SPD）；`affinePiolaRT2KKT_bijective`（物理 r=2 局部质量矩阵 + 参考实约束矩阵的 KKT 双射）；标准三公理 | r=2 物理局部质量/KKT 已证；约束仍用参考矩阵，测度换元/物理约束、DOF/unisolvence、全局装配与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceRT2DOF.lean` | **P1b r=2 DOF 矩阵（2026-12-16）**：显式 15×15 `dofMatrixRT2` 与显式左逆 `dofLeftInverseRT2`；`dofMatrixRT2_isUnit` 证明矩阵可逆（对应标准 face/interior 矩的行列排列）；标准三公理 | 显式矩阵可逆性已证；矩泛函链接见 `ReferenceRT2Moments.lean` |
| `HOFVM/PFRTTri/ReferenceRT2Moments.lean` | **P1b r=2 符号矩与 unisolvence（2026-12-16）**：定义 r=2 face `L0,L1,L2` 与 interior `1,x,y` 矩；`dofMatrixMomentsRT2_eq_dofMatrixRT2`；`referenceRT2_unisolvence`（矩映射单射）与 `basisLinRT2_injective`；标准三公理 | r=2 符号矩泛函层 unisolvence 已证；与 Mathlib 解析面矩/内部积分的整体链接、仿射 Piola 与全局装配/边界/P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceRT2AnalyticMoments.lean` | **P1b r=2 面/内部矩解析链接（2026-12-16）**：`legendre2`、`monoExponent`、`interiorTest`；三条边 `L0,L1,L2` 符号权重与 Mathlib 1D 区间积分一致，内部 `1,x,y` 权重与 Mathlib 迭代积分一致；标准三公理 | r=2 单项式层面的面/内部解析链接已补；任意多项式 eval 面矩、DoF/mass Piola 与全局 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceRT2PolynomialEdge.lean` | **P1b r=2 多项式面矩（2026-12-16）**：`diagEdgeEvalMoment`、`bottomEdgeEvalMoment`、`leftEdgeEvalMoment`；三个多项式 eval 边矩链接；标准三公理 | 三条参考边的多项式 eval 面矩链接已补；内部多项式 eval 矩、物理 Piola 与全局 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceRT2PolynomialInterior.lean` | **P1b r=2 多项式内部矩（2026-12-16）**：`interiorTestPoly`、`triIntegralR_mul_X0`/`X1`、`interior_weightRT2_polyMoment_eq_eval`：内部 `1,x,y` 符号矩等于任意多项式 eval 的 Mathlib 迭代积分；标准三公理 | r=2 面矩与内部矩的多项式 eval 解析链接均已完成；后续为物理 Piola/全局装配/P3–P5 |
| `HOFVM/PFRTTri/TwoCellRT2.lean` | **P2 r=2 双胞乘积能量（2026-12-16）**：`twoCellRT2Energy_pos`：两个 r=2 参考胞的实际常张量质量矩阵乘积能量在至少一胞非零时严格正；标准三公理 | r=2 乘积胞能量正性已证；共享面约束、真实网格 incidence、边界/gauge 与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceRT1PolynomialAnalytic.lean` | **P1b r=1 面/内部矩解析链接（2026-12-16）**：权重符号关系、多项式 eval 标量矩链接；`faceMoment_cast_eq_actual` 与 `interiorMoment_cast_eq_actual` 把 r=1 的 `faceMoment`/`interiorMoment` 整体与 `mapRatToReal` 后的实多项式 eval 积分连接；标准三公理 | r=1 面/内部符号矩的整体多项式 eval 解析链接已补；Mathlib 2D Lebesgue/Fubini、物理 Piola、全局装配与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceRT2Conservation.lean` | **P1 r=2 参考局部守恒（2026-12-16）**：`totalFaceFluxRT2`、`divergenceIntegralRT2`；`basis_local_flux_balanceRT2`、`local_flux_balanceRT2` 与共享面对角的 `two_cell_global_flux_balanceRT2`；标准三公理 | r=2 参考局部/双胞守恒已证；真实网格 incidence、Piola、边界/gauge 与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/TwoCellRT2KKT.lean` | **P2 r=2 双胞完整共享面 KKT（2026-12-16）**：`twoCellRT2KKT_bijective` 与 `twoCellRT2KKT_exists_unique`：任意 RHS 有唯一双胞 r=2 解；标准三公理 | r=2 双胞代数有解唯一已证；尚未加入真实网格 incidence、物理 Piola 约束、边界/gauge 与 P3–P5 |
| `HOFVM/PFRTTri/ReferenceRT2PolynomialMoments.lean` | **P1b r=2 整体面/内部矩解析链接（2026-12-16）**：`actualFaceMomentRT2`、`actualInteriorMomentRT2`；`faceMomentRT2_cast_eq_actual` 与 `interiorMomentRT2_cast_eq_actual` 将整体 r=2 矩泛函与 `mapRatToReal` 后的实多项式 eval 积分连接；标准三公理 | r=2 整体 face/interior 多项式矩解析链接已补；Mathlib 2D Lebesgue/Fubini、物理 Piola、全局装配与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceRT2Reproduction.lean` | **P3 r=2 精确复现（2026-12-16）**：`referenceP2_flux_unique`（每个 P2 向量场唯一 RT_2 系数）；`referenceP2Pressure_reproduced`（每个 P2 压力为某参考通量散度）；标准三公理 | r=2 参考通量/压力复现已登记；实际全局误差/P3 阶估计、P4 收敛与 P5 桥仍待补 |
| `HOFVM/PFRTTri/FinitePatchConservation.lean` | **P1/P2 有限 patch 守恒（2026-12-17）**：抽象有限胞配对（ℚ/ℝ）；`finite_patch_flux_balance_real`、`finite_patch_measure_balanceRT1` 与 `finite_patch_measure_balanceRT2` 将 r=1/r=2 的二维 Lebesgue 散度积分与实际边界面矩的有限 patch 守恒连接；标准三公理 | 抽象有限 patch 的测度级守恒已证；真实网格几何/incidence、Piola、边界/gauge 与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceLebesgueTriangle.lean` | **P1b 二维 Lebesgue 桥（2026-12-17）**：`referenceTriangleSet`、`eval_integral_referenceTriangleSet` 证明任意标量多项式 eval 的二维 Lebesgue 积分等于迭代区间积分；`eval_integral_referenceTriangleSet_triIntegralR`、`..._volume` 与 `vec_sq_eval_integral_referenceTriangleSet_volume`；标准三公理 | 标量多项式与向量模平方的二维 Lebesgue 桥已闭合；物理 Piola、变系数与全局收敛仍待补 |
| `HOFVM/PFRTTri/ReferenceMeasureConservation.lean` | **P1 测度级局部守恒（2026-12-17）**：`actual_local_flux_balanceRT1_volume` 与 `actual_local_flux_balanceRT2_volume`：r=1/r=2 的二维 Lebesgue 散度积分等于实际边界面矩之和；标准三公理 | 参考单胞的测度级局部守恒已证；真实网格装配、Piola、边界/gauge 与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceEnergyMeasure.lean` | **P2 测度级参考能量（2026-12-17）**：`scalarBilin_eq_volume_integral`、`rt1Energy_eq_volume_integral`：常张量 r=1 参考能量等于参考三角形上相应二次多项式的二维 Lebesgue 积分；标准三公理 | 参考胞能量已有二维测度表达；物理 Piola 换元、变系数与全局装配仍待补 |
| `HOFVM/PFRTTri/ReferenceAffineChange.lean` | **P5 仿射换元（2026-12-17）**：`referenceTriangleSetFin`、`eval_integral_referenceTriangleSetFin`；`affineMapFin`；`affine_change_of_variables`：对任意可逆 2×2 `J`，`x↦v+Jx` 的二维 Lebesgue 积分按 `|det J|` 换元；标准三公理 | 仿射测度换元桥已证；尚未把 Piola 物理通量/质量矩阵与具体变分式连接 |
| `HOFVM/PFRTTri/AffinePiolaMeasure.lean` | **P5 r=1 仿射 Piola 物理能量桥（2026-12-17）**：`piolaEnergyDensity`、`piolaEnergyDensity_affineMap`、`affinePiolaEnergy_eq_physical_integral`、`affinePiolaEnergy_eq_mass_quadratic`；标准三公理 | r=1 局部物理能量点值/测度/质量桥已证；Piola 压力/散度弱形式、变系数、全局装配与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceMeasureMoments.lean` | **P1b 测度级内部矩（2026-12-17）**：`interiorMoment_volume_eval`；`actualInteriorMomentRT2_volume_eq_cast` 与 `actualInteriorMoment_volume_eq_cast` 将 r=2/r=1 内部矩泛函连接到二维 Lebesgue 积分；标准三公理 | r=1/r=2 内部矩的二维测度表达已证；面矩本身为一维边积分，物理 Piola/全局/P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceMonomialMass3Bridge.lean` | **P1/P2 degree-3 标量 Gram 桥（2026-12-17）**：`scalarMonomials3`、`scalarPoly3`、`scalarMomentMatrix3`；`scalarMomentMatrix3_eq_monomialMassMatrix3` 将十维 degree≤3 单项式的符号 Gram 矩阵与显式 SPD 证书矩阵对齐；标准三公理 | degree-3 标量矩矩阵桥已证；还需把它接到 r=2 向量能量测度表达与物理 Piola 桥 |
| `HOFVM/PFRTTri/ReferenceRT2EnergyMeasure.lean` | **P2 r=2 测度级能量（2026-12-17）**：`rt2Energy_eq_fin_integral`：常张量 r=2 参考能量等于参考三角形上相应二次（degree≤3 分量）多项式的二维 Lebesgue 积分；标准三公理 | r=2 参考能量已有二维测度表达；物理 Piola 换元、约束桥、变系数与全局装配仍待补 |
| `HOFVM/PFRTTri/AffinePiolaRT2Measure.lean` | **P5 r=2 仿射 Piola 物理能量桥（2026-12-17）**：`piolaEnergyDensityRT2`、`piolaEnergyDensityRT2_affineMap`、`affinePiolaRT2Energy_eq_physical_integral`、`affinePiolaRT2Energy_eq_mass_quadratic`、`affinePiolaRT2Energy_pos`；标准三公理 | r=2 局部物理能量点值/测度/质量桥已证；压力/散度弱形式、变系数、全局装配与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceActualNorms.lean` | **P3 参考 L2 范数正性（2026-12-17）**：`referenceL2Sq`、`referenceScalarL2Sq`、`rt1Field`、`rt2Field`；`rt1Field_l2Sq_pos`、`rt2Field_l2Sq_pos`、`referenceScalarL2Sq_scalarPoly_pos`、`referenceScalarL2Sq_scalarPoly3_pos`；标准三公理 | 向量/标量参考 L2 范数正性已证；误差界、插值误差与 P4 收敛仍未完成 |
| `HOFVM/PFRTTri/FinitePatchEnergy.lean` | **P2/P5 有限 patch 物理能量正定（2026-12-17）**：`finite_patch_energy_posRT1/RT2` 以及 `finite_patch_physical_energy_posRT1/RT2`：有限个 affine-Piola cell 的实际物理 Lebesgue 能量和为正；标准三公理 | 有限 patch 未约束 flux 物理能量正性已证；共享面约束、全局 Schur/KKT、变系数与边界仍未完成 |
| `HOFVM/PFRTTri/ReferenceReproductionNorms.lean` | **P3 实际 L2 精确复现（2026-12-17）**：`referenceP1VectorR`/`referenceP2VectorR`；`referenceP1_l2_error_zero`、`referenceP2_l2_error_zero`；`referenceP1Pressure_l2_error_zero`、`referenceP2Pressure_l2_error_zero`：线性/二次通量/压力场的实际二维 L2 复现误差为零；标准三公理 | 通量/压力精确复现误差为零已证；光滑场误差阶、插值估计与 P4 收敛仍未完成 |
| `HOFVM/PFRTTri/ReferenceAffinePullback.lean` | **P5 仿射压力基拉回（2026-12-17）**：`affinePullback`、`eval_affinePullback`、`affineMapFin_surjective`、`affinePullback_injective/surjective/bijective`、`affinePullback_comp`；标准三公理 | 压力基拉回 eval/双射/复合桥已证；尚未接入 Piola 约束矩阵/弱散度变换与全局装配 |
| `HOFVM/PFRTTri/ReferenceAffineDerivative.lean` | **P5 仿射压力拉回链式法则（2026-12-17）**：`pderiv_affinePullback`：`pderiv k (p∘F) = ∑ᵢ Jᵢₖ (pderivᵢ p)∘F`；标准三公理 | 多项式链式法则已证；Piola 压力/散度弱形式与全局装配仍待接入 |
| `HOFVM/PFRTTri/ReferencePiolaDivergence.lean` | **P5 Piola 散度拉回（2026-12-17）**：`affinePullback_divVec`：若 Piola 通量拉回等于 `(det J)⁻¹ J q_ref`，则其散度拉回等于 `(det J)⁻¹ div q_ref`；使用链式法则与矩阵 adjugate/迹恒等式；标准三公理 | Piola 强散度拉回代数桥已证；压力弱形式测试、积分换元与全局装配仍待接入 |
| `HOFVM/PFRTTri/ReferencePiolaWeakDivergence.lean` | **P5 Piola 弱散度（2026-12-17）**：单胞/有限 patch 弱散度恒等式，存在型 `piolaFlux`/`piolaPressure` 及其 `eval_piolaFlux`/`eval_piolaPressure` 点值公式；标准三公理 | 单胞/有限 patch 物理弱散度桥与点值公式已证；一般变系数、实际共享面/全局装配、边界/gauge、P3 误差与 P4 收敛仍待完成 |
| `HOFVM/PFRTTri/ReferenceWeakNeumannKernel.lean` | **P2/B 弱散度核与自由质量（2026-12-17）**：自由弱散度约束矩阵显式计算、`freeWeakConstraintMatrixRT1_kernel` 证明核为常数压力线；`freeMassMatrixRT1_quadPosDef` 证明自由内部通量质量矩阵 SPD；标准三公理 | 单胞弱散度常数核与自由质量 SPD 已证；完整 boundary/gauge KKT、全局装配、变系数与 P3/P4 仍待完成 |
| `HOFVM/PFRTTri/ReferencePureNeumannGauge.lean` | **P2/B 纯 Neumann gauge（2026-12-17）**：r=1/r=2 方阵 KKT 双射与任意 RHS 存在唯一解（`referenceRT1/RT2_pureNeumann_gauge_exists_unique`）；标准三公理 | 单胞零边界面矩下的 r=1/r=2 纯 Neumann gauge 有解唯一性已证；实际多胞共享面/全局装配、变系数与 P3/P4 仍待完成 |
| `HOFVM/PFRTTri/ReferenceWeakNeumannKernelRT2.lean` | **P2/B 弱散度核 r=2（2026-12-17）**：`freeWeakConstraintMatrixRT2_eq`、`freeWeakConstraintMatrixRT2_kernel`、`freeFluxNRT2_mulVec_injective`、`freeMassMatrixRT2_quadPosDef`：RT2 零边界面矩弱散度常数核与自由质量 SPD；标准三公理 | RT2 单胞弱散度常数核与自由质量 SPD 已证；RT2 gauge 与全局装配仍待完成 |
| `HOFVM/PFRTTri/ReferenceAffineTaylorApprox.lean` | **P3 仿射像 P1/P2 Taylor 逼近（2026-12-17）**：`affineImage_P1_taylor_L2_le` 与 `affineImage_P2_taylor_L2_le`：物理仿射像上由 `piolaPressure` 运输的一/二阶 Taylor 压力满足实际 L2 误差界；标准三公理 | 单胞仿射像 P1/P2 Taylor 压力逼近界已证；RT flux 版本、全局网格耦合、P3/P4 收敛仍待完成 |
| `HOFVM/PFRTTri/ReferenceMatrixNorm.lean` | **P3 矩阵范数估计（2026-12-17）**：`matrixNormSq2_mulVec_sq_le` 与 `abs_mul_one_div_sq_eq_one_div_abs`；标准三公理 | 2×2 矩阵范数估计及因子化简已证；可作为后续仿射 RT flux 逼近的度量因子 |
| `HOFVM/PFRTTri/ReferenceAffineRT1Taylor.lean` | **P3 仿射像 RT1 flux Taylor 逼近（2026-12-17）**：`affineImage_RT1_taylor_L2_le` 及其 `_simplified` 版本；标准三公理 | 单胞仿射像 RT1 flux 局部逼近界已证；全局网格耦合、变系数、P3/P4 收敛仍待完成 |
| `HOFVM/PFRTTri/ReferenceAffineRT2Taylor.lean` | **P3 仿射像 RT2 flux Taylor 逼近（2026-12-17）**：`affineImage_RT2_taylor_L2_le` 及其 `_simplified` 版本；标准三公理 | 单胞仿射像 RT2 flux 局部逼近界已证；全局网格耦合、变系数、P3/P4 收敛仍待完成 |
| `HOFVM/PFRTTri/ReferenceFinitePatchTaylor.lean` | **P3 有限 patch Taylor 误差和（2026-12-17）**：RT1/RT2 flux 与 P1/P2 pressure 的局部仿射 Taylor L2 误差界求和；标准三公理 | 有限胞 flux/pressure 误差求和已证；真实网格拓扑、共享面约束、变系数与 P3/P4 全局收敛仍待完成 |
| `HOFVM/PFRTTri/ReferenceUniformScaling.lean` | **P4 局部均匀缩放收敛率（2026-12-17）**：RT1/RT2 通量与 P1/P2 压力在 `hI` 下的 `O(h^6)`/`O(h^8)` 物理 L2 平方误差界，及 `h→0` 误差趋于 0 的 `tendsto` 定理；标准三公理 | 单胞 r=1/r=2 flux/pressure 局部收敛率及趋于零已证；真实网格序列、全局误差与 P4 全局收敛仍待完成 |
| `HOFVM/PFRTTri/ReferencePhysicalConservation.lean` | **P5/P1b 物理局部守恒（2026-12-17）**：单胞、有限 patch 与双胞共享面物理散度积分到参考面矩的守恒链接；标准三公理 | RT1/RT2 单胞/双胞/有限 patch 物理散度积分到参考面矩的链接已证；真实物理边界法向积分、共享面几何组装与 P5 全局桥仍待完成 |
| `HOFVM/PFRTTri/ReferencePiolaAlgebra.lean` | **P5 Piola 代数（2026-12-17）**：仿射拉回与 Piola 压力/通量的加法与数乘、压力常量作用、零通量及 `divVec` 线性；标准三公理 | Piola 压力/通量及散度代数性质已证；P5 连续/全局弱形式仍待完成 |
| `HOFVM/PFRTTri/ReferencePhysicalFaceMoment.lean` | **P5/P1b 物理面矩（2026-12-17）**：逐边 Piola 物理面矩等于 `actualFaceMoment`，零场面矩为零，单胞/双胞/有限 patch 与闭合 patch 的物理通量守恒；标准三公理 | 单胞/双胞/有限 patch/闭合 patch 物理边界通量桥已证；真实全局共享面 incidence、边界条件装配与 P5 全局桥仍待完成 |
| `HOFVM/PFRTTri/ReferenceLineMeasure.lean` | **P4 几何测度预备（2026-12-17）**：仿射直线、参考边集及其仿射像零测度，仿射映射保持零测度（`volume_affine_image_null`），参考/仿射三角形内部面积，仿射像与边集可测；标准三公理 | 零测度、仿射零测度保持、内部面积与可测性工具已证；递归网格覆盖与全局 P4 仍待完成 |
| `HOFVM/PFRTTri/ReferenceSquareMesh.lean` | **P4 单位正方形双三角网格（2026-12-17）**：单位正方形紧且可测、面积为 1，外边界与共享对角线零测度，去对角线/去外边界后面积均为 1，双三角覆盖、交集恰为对角线段、积分分解成立；标准三公理 | 双三角网格覆盖/零测度交叠与积分分解已证；多胞网格细化与全局 P4 仍待完成 |
| `HOFVM/PFRTTri/ReferenceSquareRT1Error.lean` | **P3 双胞 RT1 全局 L2 误差界（2026-12-17）**：两个仿射 RT1 Taylor 局部界经单位正方形分段积分分解合并为 `(M0²+M1²)/4` 之和；局部误差函数由显式 piolaSmoothFlux 公式证明连续并在紧单元上可积；标准三公理 | 双胞物理网格全局 L2 合并与可积性下界已证；多胞细化网格与全局 P4 仍待完成 |
| `HOFVM/PFRTTri/ReferenceSquareP1Error.lean` | **P3 双胞 P1 压力全局 L2 误差界（2026-12-17）**：两个仿射 P1 压力 Taylor 局部界合并为 `Mup²/8+Mdown²/8`，误差函数连续、紧单元可积；标准三公理 | 双胞压力全局 L2 合并已证；多胞细化网格与全局 P4 仍待完成 |
| `HOFVM/PFRTTri/ReferenceSquareP2Error.lean` | **P3 双胞 P2 压力全局 L2 误差界（2026-12-17）**：两个仿射 P2 压力 Taylor 局部界合并为 `Mup²/72+Mdown²/72`，误差函数连续、紧单元可积；标准三公理 | 双胞高阶压力全局 L2 合并已证；多胞细化网格与全局 P4 仍待完成 |
| `HOFVM/PFRTTri/ReferenceSquareRT2Error.lean` | **P3 双胞 RT2 全局 L2 误差界（2026-12-17）**：两个仿射 RT2 Taylor 局部界合并为 `(M0²+M1²)/36` 之和，误差函数连续、紧单元可积；标准三公理 | 双胞高阶向量全局 L2 合并已证；多胞细化网格与全局 P4 仍待完成 |
| `HOFVM/PFRTTri/ReferenceSquareConservation.lean` | **P5/P1b 单位正方形双胞物理守恒（2026-12-17）**：RT1/RT2 物理散度积分等于外边界物理面矩之和，并给出面矩 `+1/2`/`-1/2` 的非零系数对的显式守恒定理；标准三公理 | 实际双胞网格物理守恒与非零异号面矩消去实例已证；一般网格 incidence 与完整边界条件仍待完成 |
| `HOFVM/PFRTTri/ReferenceSquareRTPhysicalError.lean` | **P3 双胞物理场耦合 RT 误差界（2026-12-17）**：上单元取物理场本身、下单元取拉回场 `translatedReferenceField (1,1) (-1) u`，在同一全局导数界下得到 RT1 `(M0²+M1²)/2`、RT2 `(M0²+M1²)/18` 的全局平方 L2 Taylor 界；标准三公理 | 双胞物理场耦合 Taylor 界已证；真实 RT 插值/离散解算子与网格细化仍待完成 |
| `HOFVM/PFRTTri/ReferenceSquarePPhysicalError.lean` | **P3 双胞物理场耦合压力界（2026-12-17）**：同一全局压力导数界控制两胞，P1/P2 全局平方 L2 Taylor 界分别为 `M²/4`、`M²/36`；标准三公理 | 双胞物理场耦合压力界已证；真实插值算子与网格细化仍待完成 |
| `HOFVM/PFRTTri/ReferenceTriangleSubdivision.lean` | **P4 二进细分第一步（2026-12-17）**：四个仿射子三角形映射已定义并给出坐标公式；四者像包含于参考三角形、覆盖整个参考三角形，四个子三角形面积均为 `1/8`，六对两两交集均零测度（a.e. 分区）；同伦角映射 `triQMap/triRMap` 已证与旧 B/C 子图像相等；标准三公理 | 第一层 a.e. 四子分区与同伦角映射等价已证；递归网格、共享面 incidence 与全局 P4 仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicMesh.lean` | **P4 递归二进胞映射（2026-12-18）**：深度 `n` 胞为字 `Fin n → Fin 4`，递归组合四个同伦子映射；同一深度所有胞图像覆盖参考三角形、任意不同胞两两零测度交叠；`dyadicJ_eq` 证明所有胞 Jacobian 为 `sign · (1/2)^n · I`；标准三公理 | 递归映射、同深度 a.e. 分区与标量 Jacobian 已证；共享面 incidence、边界条件与一般网格 P4/P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceFinitePartition.lean` | **P4 有限 a.e. 分区积分分解（2026-12-18）**：可测有限集族若两两交叠零测度、函数在每个集合上可积，则并集积分等于逐块积分之和；标准三公理 | 通用有限 a.e. 分区积分引理已证；递归网格全局误差求和已由后续文件完成 |
| `HOFVM/PFRTTri/ReferenceDyadicScaling.lean` | **P4 二进缩放导数界（2026-12-18）**：标量仿射拉回的高阶导数公式与范数估计；递归胞拉回导数界为 `((1/2)^d)^n M`，并有仅需参考三角形上导数界的 `_on` 版本及紧性自动取界的 `_of_contDiff` 基础；标准三公理 | 递归胞缩放导数界已证；后续全局收敛已完成 |
| `HOFVM/PFRTTri/ReferenceDyadicTaylor.lean` | **P4 二进 P1/P2 压力局部和界（2026-12-18）**：深度 `d` 的全部胞 P1/P2 压力泰勒平方误差之和由逐胞导数界求和控制；导数界仅需参考三角形上成立；标准三公理 | 二进 P1/P2 压力局部和界已证；后续全局误差装配与收敛已完成 |
| `HOFVM/PFRTTri/ReferenceDyadicGlobalP1.lean` | **P4 二进参考三角形 P1 压力分段 Taylor L2 收敛（2026-12-18）**：定义胞指示函数之和形式的分段 P1 误差；全局积分等于逐胞积分之和、闭式上界 `M²/8·((1/2)^d)^4`；`tendsto_zero` 及 `_of_contDiff` 版本；标准三公理 | 仅参考三角形自相似二进网格上的分段 Taylor 误差收敛已证（非离散格式/一般网格根定理）；真实插值/离散解、incidence、边界、变系数与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicGlobalP2.lean` | **P4 二进参考三角形 P2 压力分段 Taylor L2 收敛（2026-12-18）**：分段 P2 误差全局积分等于逐胞积分之和，闭式上界 `M²/72·((1/2)^d)^6`，`tendsto_zero` 与 `_of_contDiff` 版本；标准三公理 | 仅参考三角形自相似二进网格上的分段 Taylor 误差收敛已证（非离散格式/一般网格根定理）；真实插值/离散解、incidence、边界、变系数与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicRT1.lean` | **P4 二进参考三角形 RT1 通量分段 Taylor L2 收敛（2026-12-18）**：标量 RT1 通量连续性、显式 Piola 拉回恒等式与参考场导数界；分段全局 RT1 误差积分等于逐胞积分之和，闭式上界 `(M0²+M1²)/4·((1/2)^d)^4`，`tendsto_zero` 与 `_of_contDiff` 版本；标准三公理 | 仅参考三角形自相似二进网格上的分段 Taylor 误差收敛已证（非离散格式/一般网格根定理）；RT2 已有同类结果；incidence、边界、变系数、P5 与真实离散解链接仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicRT2.lean` | **P4 二进参考三角形 RT2 通量分段 Taylor L2 收敛（2026-12-18）**：标量 RT2 通量连续性与参考场导数界；全局积分等于逐胞积分之和，闭式上界 `(M0²+M1²)/36·((1/2)^d)^6`，`tendsto_zero` 与 `_of_contDiff` 版本；标准三公理 | 仅参考三角形自相似二进网格上的分段 Taylor 误差收敛已证（非离散格式/一般网格根定理）；incidence、边界、变系数、P5 与真实离散解链接仍待完成 |
| `HOFVM/PFRTTri/ReferenceVariableEnergyRT1.lean` | **P2 变系数 RT1 参考能量正性与矩阵 W SPD（2026-12-18）**：连续四分量变系数在统一强制性 `α>0` 与非对角对称 `a01=a10` 下，`rt1VarEnergy_pos` 给出能量严格正；`rt1VarMassMatrix_quadPosDef` 证明对应变系数 RT1 参考质量矩阵 `QuadPosDef`；标准三公理 | 参考胞变系数矩阵 W SPD 在统一强制性+对称假设下已证；点态 SPD→统一强制性与 r=2 变系数矩阵 W 已由后续文件完成；变系数全局装配仍待完成 |
| `HOFVM/PFRTTri/ReferenceVariableEnergyRT2.lean` | **P2 变系数 RT2 参考能量正性与矩阵 W SPD（2026-12-18）**：连续四分量变系数在统一强制性 `α>0` 与非对角对称 `a01=a10` 下，`rt2VarMassMatrix_quadPosDef` 证明变系数 RT2 参考质量矩阵 `QuadPosDef`；标准三公理 | 参考胞变系数 RT2 矩阵 W SPD 在统一强制性+对称假设下已证；点态 SPD→统一强制性已由 `ReferencePointwiseCoercivity` 完成；变系数全局装配仍待完成 |
| `HOFVM/PFRTTri/ReferencePointwiseCoercivity.lean` | **P2 点态 SPD→统一强制性与变系数 W（2026-12-18）**：参考三角形上连续二次型若逐点严格正，则由紧球面上的极小值存在统一 `α>0`；并推出 `rt1VarEnergy_pos_of_pointwise`、`rt1VarMassMatrix_quadPosDef_of_pointwise`、`rt2VarMassMatrix_quadPosDef_of_pointwise` 与 `rt2VarEnergy_pos_of_pointwise`；标准三公理 | 参考胞点态 SPD 推出的统一下界及 r=1/r=2 变系数矩阵 W SPD 已证（对称性仍显式）；真实插值与全局装配仍待完成 |
| `HOFVM/PFRTTri/ReferenceVariableFinitePatch.lean` | **P2 有限 patch 变系数参考质量能量正性（2026-12-18）**：在有限胞集上对每胞使用点态 SPD 的变系数 RT1/RT2 质量矩阵，若某胞通量向量非零则总质量能量严格为正；标准三公理 | 有限 patch 参考质量能量正性已证；真实物理胞几何/共享面 incidence、全局约束装配与边界仍未完成 |
| `HOFVM/PFRTTri/ReferenceGlobalBlockAssembly.lean` | **P2 全局块对角装配与乘积 KKT（2026-12-18）**：块对角质量矩阵对称、二次型正定、块对角约束单射；`finite_patch_product_kkt_bijective` 证明任意有限胞集的局部 KKT 映射乘积双射，并给出变系数 RT1/RT2（参考约束矩阵）的乘积 KKT 双射；标准三公理 | 块对角/乘积 KKT 已证（未施加共享面连续性/incidence、压力跨胞耦合或边界）；实际全局耦合装配、边界与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicIncidence.lean` | **P5 第一层二进面 incidence（2026-12-18）**：定义参考边、四子面集与几何对偶 `faceMate`；证明 `faceMate` 对合、边界集合恰为六个固定面、三个内部面对合相等，且边界子面位于参考三角形外边界；标准三公理 | 第一层二进共享面 incidence/边界集合已证；递归多层 incidence、面朝向/通量反号与一般物理装配仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicFirstPatchConservation.lean` | **P5 第一层二进物理守恒（2026-12-18）**：将显式四子面 incidence 接入有限 patch 物理守恒；在共享面 reference 面矩反号胶合假设下，RT1/RT2 四子物理散度积分之和等于六条边界子面的物理面矩之和；标准三公理 | 第一层二进物理守恒在共享面反号胶合假设下已证；递归多层 incidence、实际系数胶合/朝向证明、真实全局边界与 P5 根定理仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicFirstPatchWitness.lean` | **P5 第一层二进非零物理守恒实例（2026-12-18）**：构造显式有理系数（A 子胞矩行 0 非零、M 子胞仅内部矩非零、B/C 为零），验证共享面面矩反号胶合，得到四子物理散度积分之和等于 1 的非零边界值；标准三公理 | 第一层具体非零物理守恒实例已证；递归多层、一般共享面胶合条件（非本显式系数）、完整边界条件与 P5 根定理仍待完成 |
| `HOFVM/PFRTTri/ReferenceRTDofReal.lean` | **P1b 实系数 RT1/RT2 矩矩阵双射（2026-12-18）**：将有理 DOF 矩阵及左逆 cast 到 ℝ，证明 RT1 8×8、RT2 15×15 实矩矩阵 `mulVec` 双射；任意实 face/interior 矩向量存在唯一系数向量；标准三公理 | 实系数矩数据唯一提升已证（代数参考胞，非边界条件 KKT/全局装配）；与实际边界条件/物理面矩限制的联动仍待完成 |
| `HOFVM/PFRTTri/ReferenceDirichletRT1.lean` | **B 全边界面矩（essential/Neumann-type）参数化（rt=1，2026-12-18）**：`dofMatrixRT1R * freeFluxN = fluxInteriorMomentEmbedding`；`rt1FaceLift` 给出任意六面矩数据的提升；`rt1PrescribedFlux g x` 的 face 矩恰为 `g`；任意 RT1 系数向量唯一分解为该面矩提升加自由内部通量 `freeFluxN x`；标准三公理 | 面矩参数化/分解已证（局部参考胞）；按锁定 spec 固定 flux 矩是 Neumann/essential 规则，不是 weak Dirichlet；weak Dirichlet 边界泛函 `G_D`、全局装配等仍待完成 |
| `HOFVM/PFRTTri/ReferenceDirichletRT2.lean` | **B 全边界面矩（essential/Neumann-type）参数化（rt=2，2026-12-18）**：`dofMatrixRT2R * freeFluxNRT2 = fluxInteriorMomentEmbeddingRT2`；`rt2FaceLift` 给出任意九面矩数据的提升；`rt2PrescribedFlux g x` 的 face 矩恰为 `g`；任意 RT2 系数向量唯一分解为该面矩提升加自由内部通量 `freeFluxNRT2 x`；标准三公理 | 面矩参数化/分解已证（局部参考胞）；同 RT1 命名/边界语义 caveat；不包含 weak Dirichlet `G_D` 或全局装配 |
| `HOFVM/PFRTTri/ReferenceDirichletKKT.lean` | **B 全边界面矩（essential/Neumann-type）局部 gauge KKT（2026-12-18）**：把任意面矩数据的提升项移入自由内部质量方程右端，利用已证 pure-Neumann gauge KKT 双射得到 RT1/RT2 任意 RHS 唯一解；标准三公理 | 局部参考胞 essential flux-moment gauge KKT 已闭合；不是 weak Dirichlet；mixed 边界、非齐次 Neumann 数据、约束 RHS shift、跨胞兼容性与全局装配仍待完成 |
| `HOFVM/PFRTTri/ReferencePureNeumannCompatibility.lean` | **B 局部 pure-Neumann 兼容条件（2026-12-18）**：证明 gauge KKT 解的 gauge 乘子由 `dotProduct r1 constantPressure` 给出；当压力 RHS 与该常数核向量正交时乘子为零，得到 RT1/RT2 局部纯 Neumann 相容零边界面矩问题的唯一解；标准三公理 | 只证 forward 方向且为齐次零边界面矩局部问题；Lean gauge 是 `u_0=0` 而非 `∫u_h=0`；全局纯 Neumann 兼容/非齐次边界数据、mixed 边界与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceReducedKKT.lean` | **B 混合/限制通量空间 reduced KKT（2026-12-18）**：给定通量自由度子空间参数矩阵 `F`，若 `F` 单射且 reduced constraint `Fᵀ B` 单射，则 reduced mass `Fᵀ W F` SPD，reduced KKT 映射双射且任意 RHS 唯一解；标准三公理 | 限制通量空间 reduced KKT 代数层已证；具体 RT1/RT2 混合边界面子空间 `F` 的单射/约束满秩 discharge 与边界数据仍待完成 |
| `HOFVM/PFRTTri/ReferenceMixedRT1.lean` | **B 具体 RT1 mixed 边界面（edge0 固定矩 / edges1,2 自由矩）**：显式 8×6 自由通量矩阵 `F`，证明 `F` 单射、`Fᵀ * constraintMatrixRT1` 显式 6×3 满列秩；得到 reduced KKT 双射及任意 RHS 唯一解；标准三公理 | 按锁定 spec 为 edge0 essential/Neumann、edges1,2 齐次 weak-Dirichlet，而非代码旧称的相反划分；使用未加权 `Dᵀ` 约束约定；其他边组合、weak Dirichlet `G_D`、全局装配与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceMixedRT2.lean` | **B 具体 RT2 mixed 边界面（edge0 固定矩 / edges1,2 自由矩）**：显式 15×12 自由通量矩阵 `FRT2`，证明 `FRT2` 单射、`FRT2ᵀ * constraintMatrixRT2R` 显式 12×6 满列秩；得到 reduced KKT 双射及任意 RHS 唯一解；标准三公理 | 同 RT1：命名为 essential/Neumann edge0 + 齐次 weak-Dirichlet edges1,2；使用未加权 `Dᵀ`；weak Dirichlet `G_D`、其他边组合、全局装配与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceMixedBoundaryData.lean` | **B 非齐次 mixed 边界数据 shift（2026-12-18）**：为 RT1/RT2 的 edge0 essential（Neumann）面矩数据构造 `edge0FaceLift` 与 `mixedRT*FluxWithData`，证明其 edge0 面矩恰为给定数据；将提升项移入 reduced mass RHS 后得到任意数据/任意源项的唯一解；标准三公理 | 局部参考胞非齐次 essential 面矩数据接口已证；仅 shift mass 块（constraint 块可吸收进任意 `rhs1`，未单独陈述）；使用未加权 `Dᵀ`；weak Dirichlet `G_D`、其他边组合、全局装配与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceWeakConstraintBridge.lean` | **B 弱约束约定桥（2026-12-18）**：`weakConstraintMatrixRT* = constraintMatrix * pressureMassMatrix*`；证明 pressure mass P1/P2 `mulVec` 单射，以及一般矩形矩阵乘积的 injectivity bridge；得到 mixed RT1/RT2 在 weak constraint 下的 reduced KKT 双射与任意 RHS 唯一解；标准三公理 | weak/unweighted 约束换元桥与具体 mixed weak KKT 已证（局部 reference cell）；weak Dirichlet `G_D`、其他边组合、全局装配与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceWeakDirichletLoad.lean` | **B 局部 weak-Dirichlet 边界泛函 `G_D`（2026-12-18）**：从参考面矩行构造 edges1,2 的 Dirichlet load `weakDirichletLoadRT1/RT2`；与 weak constraint、edge0 essential/Neumann 面矩提升一起，得到 local weak-Dirichlet + essential-Neumann reduced KKT 唯一解；标准三公理 | 局部 reference cell 的 weak-Dirichlet load 已定义并接入 KKT；仅 edges1,2、局部混合划分；其他边组合、全局边界兼容、装配与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceMixedSpecWeakDirichlet.lean` | **B spec 对齐 mixed 划分（weak-Dirichlet edge0 + essential-Neumann edges1,2，2026-12-18）**：显式 RT1 8×4 `Fspec`（自由矩行 0,1,6,7）与 RT2 15×9 `FRspec2`（自由矩行 0,1,2,9..14）；证明自由参数单射、unweighted/weak reduced constraint 满列秩；得到 reduced KKT 双射与任意 RHS 唯一解；标准三公理 | 具体局部 spec 对齐 weak-Dirichlet/essential-Neumann 划分已证；weak-Dirichlet load 与边界数据 shift、其他边组合、全局装配与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceMixedSpecData.lean` | **B spec 对齐 mixed 边界数据接口（2026-12-18）**：RT1/RT2 固定 edges1,2 essential-Neumann 面矩提升 `cNSpec`；edge0 weak-Dirichlet load `weakDirichletLoadSpec`；`specRT*FluxWithData` 固定面矩正确；将两者移入 weak reduced KKT RHS，得到任意数据/源项唯一解；标准三公理 | 具体局部 spec 对齐 weak-Dirichlet + essential-Neumann 数据接口已证；其他边组合、全局边界兼容/装配、递归 incidence、真实插值/离散解与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicIncidenceDepth2.lean` | **P5 深度 2 二进面 incidence（2026-12-18）**：16 胞/48 面的 `faceMate2` 对合、边界刻画、共享面图像相等；跨父胞边界子面的参数化匹配；标准三公理 | 深度 2 完整 incidence 已证；一般深度 n 的递归 incidence、朝向/通量反号与全局装配仍待完成 |
| `HOFVM/PFRTTri/ReferenceMixedEdge2RT1.lean` | **B RT1 weak-Dirichlet edge2 + essential-Neumann edges0,1（2026-12-18）**：自由矩行 4..7，显式 reduced constraint 满列秩；unweighted/weak KKT 双射；edge0,1 固定面矩提升 + edge2 weak-Dirichlet load 接入 weak reduced KKT；标准三公理 | 具体局部 RT1 edge2 混合划分与数据接口已证；其他边组合、一般深度 incidence、全局边界/装配与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceMixedEdge2RT2.lean` | **B RT2 weak-Dirichlet edge2 + essential-Neumann edges0,1（2026-12-18）**：自由矩行 6..14，显式 reduced constraint 满列秩；unweighted/weak KKT 双射；edge0,1 固定面矩提升 + edge2 weak-Dirichlet load 接入 weak reduced KKT；标准三公理 | 具体局部 RT2 edge2 混合划分与数据接口已证；其他边组合、一般深度 incidence、全局边界/装配与 P5 仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicDepth2PhysicalConservation.lean` | **P5 深度 2 二进物理守恒（2026-12-18）**：深度 2 仿射数据 `depth2J/depth2V` 与 `dyadicMap 2` 的对应、16 胞 det 正性；在 `hanti` 下由深度 2 incidence 得到 RT1/RT2 16 胞物理散度积分到边界面矩的平衡；并给出单胞边界矩为 `1` 的显式非零 witness；标准三公理 | 深度 2 物理守恒与显式 witness 已证；这是现有 incidence 的直接实例，不是新的 scheme-level 全局装配或 P5 根定理；按收口审计不应继续扩展 depth≥3 同类变体 |
| `HOFVM/PFRTTri/ReferenceGlobalCoupledAssembly.lean` | **全局耦合装配第一层（2026-12-18）**：任意有限指标 `QuadPosDefGen` / `kktMapGen` 双射；块对角全局质量 SPD；通用 stacked constraint `Bstack = [blockDiagRect B, C]`；`global_coupled_kkt_bijective/exists_unique`；并给出两胞真实 RT1 质量块 + 单条 continuity constraint 的非平凡实例；标准三公理 | 通用耦合接口与两胞真实 RT1 实例已证；但 generic 定理仍以 `Bstack` 单射为假设；完整多胞共享面全矩连续性矩阵的 rank、全局边界/插值/离散解/P3/P4/P5 根定理仍待完成 |
| `HOFVM/PFRTTri/ReferenceGlobalContinuityRT1.lean` | **全矩共享面连续性 RT1 两胞实例（2026-12-18）**：用 `dofMatrixRT1R` 的 edge1 rows2,3 构造两胞 shared-face difference/equality C（两行）；证明 C 满列秩、stacked Bstack 单射、全局耦合 KKT 双射与任意 RHS 唯一解；标准三公理 | 两胞 RT1 全两矩共享面连续性实例已证；RT2 全矩、一般多胞物理共享面 C 的 rank 与全局装配仍待完成 |
| `HOFVM/PFRTTri/ReferenceRealMomentFunctional.lean` | **实系数 RT1/RT2 解析矩泛函（2026-12-18）**：定义 real polynomial basis、实 face/interior moment 泛函、actual integral 形式与线性性；`referenceMomentRowRT1R/RT2R_basisLinRT1R/RT2R` 与实 cast `dofMatrixRT*R.mulVec` 对齐；real moment map 双射与 rational compatibility；标准三公理 | 参考胞实系数解析矩泛函链已闭合；canonical H(div) RT/P interpolation、Piola pullback 与压力 L2 projection 仍待完成 |
| `HOFVM/PFRTTri/ReferenceGlobalContinuityRT2.lean` | **RT2 两胞全矩共享面连续性实例（2026-12-18）**：`dofMatrixRT2R` edge1 rows3,4,5 构造两胞 difference-zero 连续性 C；证明 C 满列秩、stacked Bstack 单射、global coupled KKT 双射与任意 RHS 唯一解；标准三公理 | 两胞 RT2 全三矩共享面实例已证；一般多胞物理共享面 C rank 仍未证 |
| `HOFVM/PFRTTri/ReferencePhysicalLoad.lean` | **参考胞物理 load 矩（2026-12-18）**：P1/P2 pressure basis、实 load moment/vector/linear functional、pressure-mass/weak-constraint factorization、reference source RHS 与 reference RT1/RT2 load KKT 唯一解；标准三公理 | 参考胞实 load 泛函与局部 KKT 已证；真实 analytic/mesh global load 与全局 error equation 未完成 |
| `HOFVM/PFRTTri/ReferenceInterpolationRT1.lean` | **参考胞 RT1 实矩插值（2026-12-18）**：由 real moment map 双射定义 `referenceInterpolationCoeffsRT1R` / `referenceInterpolantRT1R`；证明 face/interior 矩复原、RT1 空间 reproduction、局部 divergence/flux balance 与 RT1 divergence reproduction；标准三公理 | 参考胞 RT1 插值已证；完整 P1 commuting-diagram、pressure L2 projection、global piecewise interpolation 与 RT2 插值仍待完成 |
| `HOFVM/PFRTTri/ReferenceInterpolationRT2.lean` | **参考胞 RT2 实矩插值（2026-12-18）**：由 real moment map RT2 双射定义 coefficient/interpolant；证明 15 矩/9 面矩/6 内部矩复原、RT2 空间 reproduction、local flux/divergence balance、divergence integral 与 Lebesgue volume 版本；标准三公理 | 参考胞 RT2 插值已证；global piecewise interpolation、transport/Piola 与完整 commuting diagram 未完成 |
| `HOFVM/PFRTTri/ReferencePressureProjection.lean` | **参考胞压力 P1/P2 L2 投影（2026-12-18）**：用 pressureMassMatrix 逆定义 projection coefficients/polynomial/operator；证明 normal/Galerkin equations、orthogonality、uniqueness、idempotence 与线性性（相对于参考 `triIntegralR`）；标准三公理 | 参考胞 symbolic Galerkin projection 已证；与 Lebesgue 积分的独立测度桥及 global piecewise projection 未完成 |
| `HOFVM/PFRTTri/ReferenceGlobalLoadAssembly.lean` | **全局 cell load/RHS 装配（2026-12-18）**：`globalLoadVectorP1/P2`、linear load functional、block-diag load mass matrix、global source RHS 与 block/reduced RT1/RT2 KKT 存在唯一解；标准三公理 | 仅全局 cell load/RHS 块装配；完整 stacked coupled constraint C 的 boundary/continuity RHS shift 与 pressure/continuity multiplier 耦合未完成 |
| `HOFVM/PFRTTri/ReferenceDiscreteErrorEquation.lean` | **代数离散误差方程（2026-12-18）**：Kkt error/residual 定义、`kktMapGen W B (zH-zI)=rhs-kktMapGen W B zI` 及分量/点态形式；全局 coupled KKT 与 block-diag RT1/RT2 source-RHS 误差方程；标准三公理 | 仅精确代数误差方程；解析 consistency/approximation 估计、真实 global interpolation 残差与 h-independent stability 未证 |
| `HOFVM/PFRTTri/ReferenceMixedConvergenceInterface.lean` | **mixed 收敛接口（2026-12-18）**：`MixedConvergenceInterface`、近似/误差方程/残差一致性/稳定性接口；`mixed_declared_order_error` 在显式 stability + approximation + consistency 假设下推出声明阶误差界（无 LP）；标准三公理 | 抽象模板，不是 pf-rt-tri 具体根定理；真实 global mesh/boundary、插值/投影、stability/approximation/consistency 实例仍待完成 |
| `HOFVM/PFRTTri/ReferenceGlobalContinuityFirstLevelRT1.lean` | **第一层四胞 RT1 全矩共享面 C/Bstack（2026-12-18）**：从 depth1 incidence 三个共享面构造 6 行 C（每面 2 矩，difference-zero 约定）；证明 C 满列秩、Bstack 单射、全局耦合 KKT 双射/唯一解；标准三公理 | 第一层四胞 RT1 全矩连续性实例已证；sign 为代数 difference-zero、非物理外法向；RT2 第一层/一般多胞与全局装配仍未完成 |
| `HOFVM/PFRTTri/ReferencePressureProjectionLebesgue.lean` | **P1/P2 压力投影的 Lebesgue 桥（2026-12-18）**：证明实多项式 `referenceL2Pairing = triIntegralR`；实际 L2 basis pairings 等于 pressureMassMatrixP1/P2；转移 normal/Galerkin/orthogonality/uniqueness 至实际 L2 pairing；标准三公理 | 仅实多项式数据/测试的受限 L2 桥；任意 L2 数据扩展、global projection 与完整 commuting diagram 未证 |
| `HOFVM/PFRTTri/ReferenceInterpolationResidual.lean` | **参考胞 RT1/RT2 插值残差与误差方程（2026-12-18）**：定义 RT flux interpolant + P1/P2 pressure projection pair；给出 flux/pressure residual 分量、具体 reference-cell error equation、存在性与 zero-residual 等价；标准三公理 | 仅参考胞精确代数 residual；无 global boundary/coupling、analytic consistency/approximation、h-independent stability 与 P3 根定理 |
| `HOFVM/PFRTTri/ReferenceGlobalContinuityFirstLevelRT2.lean` | **第一层四胞 RT2 全矩共享面 C/Bstack（2026-12-18）**：第一层 incidence 三个共享面 × 3 矩 = 9 行 C；证明 C 满列秩、Bstack 单射、四胞 RT2 全局耦合 KKT 双射/任意 RHS 唯一解；标准三公理 | 第一层四胞 RT2 全矩连续性已证；一般多胞/物理朝向与全局装配未完成 |
| `HOFVM/PFRTTri/ReferenceGlobalBoundary.lean` | **全局边界分区接口（2026-12-18）**：定义 BoundaryCondition/FaceCategory/EdgeBoundaryPartition、first-level/depth2 边界分类与分区；证明深 1/2 边界完备/不交/基数、spec mixed partition、Neumann/weakDirichlet 数据 selector；标准三公理 | 仅 patch-local reference-face 边界分区与 selector；未形成 global RHS/边界行/跨胞兼容/纯 Neumann gauge 全局装配 |
| `HOFVM/PFRTTri/ReferenceGlobalPressureProjection.lean` | **全局 block P1/P2 压力投影（2026-12-18）**：block pressure mass/equiv、projection coefficients、cellwise operator；全局 normal/Galerkin、symbolic 与 reference-L2 orthogonality、线性性、idempotence；标准三公理 | 仅 cellwise reference triangle 配对（无物理 Jacobian）；boundary/global KKT coupling 与 physical-mesh L2 未证 |
| `HOFVM/PFRTTri/ReferenceGlobalBoundaryRHS.lean` | **全局边界数据/RHS 装配（2026-12-18）**：收集 first-level/depth2 Neumann 面矩与 weak-Dirichlet load；Neumann flux lift、boundary flux shift、stacked boundary RHS 与 coupled RHS；线性和支撑性；first-level RT1 / depth2 RT2 KKT 唯一解；标准三公理 | 边界项仅进入 flux 块，压力/continuity multiplier 边界块为零；Neumann selector 仅 first-level RT1/depth2 RT2；完整边界语义/全局兼容仍待完成 |
| `HOFVM/PFRTTri/ReferenceGlobalPressureProjectionPhysical.lean` | **物理 affine 压力 L2 桥（2026-12-18）**：physical cell polynomial、physical L2 pairing、|det J| change-of-measure、physical basis mass; 全局 P1/P2 Galerkin/orthogonality 转移；标准三公理 | 仍是既有 reference-coefficient projection 的物理 pairing 桥；独立 physical operator normal-equations/uniqueness、flux/divergence Piola 与完整 commuting 未证 |
| `HOFVM/PFRTTri/ReferenceGlobalCoupledRHS.lean` | **全局 coupled RHS shift（2026-12-18）**：`kktShiftedRHS`、`globalCoupledRHS`、完整 stacked pressure/continuity RHS shift；lift/correction KKT 等价、lifted residual/error equation、four concrete RT1/RT2 instances；标准三公理 | 精确线性代数 RHS/误差方程；解析 consistency、global solution convergence 与 P3/P4 根定理未证 |
| `HOFVM/PFRTTri/ReferencePhysicalInterpolationRT1.lean` | **物理 affine RT1 插值（2026-12-18）**：componentwise affine pullback、contravariant Piola pullback、piolaVec、physical cofactor face moment；证明 Piola 双侧逆、物理 cofactor 面矩复原、physicalRT1Interpolant face/reference moments、local Piola divergence 因子；标准三公理 | 仅 affine-cell polynomial flux 局部层；global piecewise coupling、physical interior moment 与收敛估计未完成 |
| `HOFVM/PFRTTri/ReferencePhysicalInterpolationRT2.lean` | **物理 affine RT2 插值（2026-12-18）**：inverse Piola pullback matrix/vector、physicalRT2FluxInterpolant、双侧逆、pullback moment/face/interior 复原、reproduction/idempotence、local Piola divergence；标准三公理 | 仅 reference/affine-cell 局部；无 global coupling/convergence、无独立 physical face-integral moment bridge |
| `HOFVM/PFRTTri/ReferenceDivergenceConsistency.lean` | **局部 weak-divergence 一致性残差（2026-12-18）**：RT1/RT2 interpolant divergence coeff、weak moment/residual/load residual；证明 RT-span divergence reproduction、weak moment matrix 公式、residual vanishing on RT span、projection invariance、local boundary flux balance；标准三公理 | 无完整 P1/P2 任意多项式 flux commuting；O(h^k) residual bound 与 mesh-uniform KKT stability 仍为未 discharge 谓词 |
| `HOFVM/PFRTTri/ReferenceGlobalInterpolation.lean` | **全局 piecewise 物理 RT1/RT2 插值（2026-12-18）**：finite-cell per-cell physical interpolant、cellwise moment reproduction、local Piola divergence/weak divergence/local flux balance、global summed weak-divergence 与 flux balance；conditional boundary-only balance；标准三公理 | 无共享面连续性/H(div) conforming；boundary-only balance 依赖未证 hanti；global interpolation error bound 与 gluing 未完成 |
| `HOFVM/PFRTTri/ReferenceGlobalKKTStability.lean` | **有限系统 KKT residual-error 稳定性（2026-12-18）**：`linearEquivInverseConstant`、`kktLinearEquivGen`、`kktStabilityConstantGen`；证明 `‖z‖ ≤ C ‖kktMapGen W B z‖`、误差残差界及 global coupled/two-cell 特化；标准三公理 | 常数是固定有限系统的，非 mesh-family uniform/h-independent；未 discharge MixedResidualStability/StabilityEstimate，不宣称 P3 收敛 |
| `HOFVM/PFRTTri/ReferenceGlobalResidualConsistency.lean` | **全局 weak-divergence/load residual 装配（2026-12-18）**：全局 weak divergence moment/load residual/interpolation residual；cellwise/global 公式、load moment/constraint block 表达、联合线性性、RT span residual vanishing；标准三公理 | 仅精确代数 residual；O(h^k) residual bound、global load residual bound 与 mesh-uniform stability 未证 |
| `HOFVM/PFRTTri/ReferenceDyadicFirstPatchWitnessRT2.lean` | **P5 第一层二进非零物理守恒实例（rt=2，2026-12-18）**：建立 RT2 面矩与 `dofMatrixRT2` 的桥；构造显式系数使内部共享面矩为零，得到四子 RT2 物理散度积分之和等于非零边界值 `1`；标准三公理 | RT2 第一层具体非零物理守恒实例已证；递归多层、一般胶合/朝向、全局边界与 P5 根定理仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicFirstPatchWitnessNonzeroGluing.lean` | **P5 第一层二进非零内部面胶合实例（rt=1，2026-12-18）**：构造 A/M 对角共享面矩分别为 `+1/-1` 的显式系数（其余共享面为零），验证 `hanti` 及四子物理守恒，边界和仍为 `1`；标准三公理 | 第一层非零内部面胶合实例已证；递归多层、一般胶合/朝向、全局边界与 P5 根定理仍待完成 |
| `HOFVM/PFRTTri/ReferenceDyadicFirstPatchWitnessRT2NonzeroGluing.lean` | **P5 第一层二进非零内部面胶合实例（rt=2，2026-12-18）**：构造 A/M 对角共享面矩分别为 `+1/-1` 的显式系数（边界矩行 0 为 `1`），验证 `hanti` 及四子物理守恒，边界和为 `1`；标准三公理 | RT2 第一层非零内部面胶合实例已证；递归多层、一般胶合/朝向、全局边界与 P5 根定理仍待完成 |
 
| `HOFVM/PFRTTri/ReferenceTranslatedScaling.lean` | **P4 平移缩放有限 patch 收敛（2026-12-17）**：RT1 的 `O(h^6)` 与 RT2 的 `O(h^8)` 平移缩放界，及固定有限胞集总物理误差趋于 0；标准三公理 | 固定有限 patch 的 RT1/RT2 平移缩放收敛已证；网格胞数随 h 增长、覆盖固定区域的全局 P4 收敛仍待完成 |
| `HOFVM/PFRTTri/ReferenceTranslatedPressureScaling.lean` | **P4 平移缩放压力收敛（2026-12-17）**：P1 的 `O(h^6)` 与 P2 的 `O(h^8)` 平移缩放压力误差界，及固定有限 patch 总误差趋于 0；标准三公理 | 固定有限 patch 的平移缩放 P1/P2 压力收敛已证；增殖网格与全局 P4 仍待完成 |
| `HOFVM/PFRTTri/ReferenceFinitePatchConvergence.lean` | **P4 有限 patch 综合收敛（2026-12-17）**：`finite_patch_translatedUniformScaling_total_error_tendsto_zero`：固定有限胞集上 RT1/RT2 flux 与 P1/P2 pressure 六项局部物理误差之和随 `h→0` 同时趋于 0；标准三公理 | 固定有限 patch 的四类误差联合收敛已证；增殖网格、共享面几何与全局 P4 仍待完成 |
| `HOFVM/PFRTTri/ReferenceGrowingPatchConvergence.lean` | **P4 增殖 patch 收敛（2026-12-17）**：`growing_patch_translatedUniformScaling_RT1_error_tendsto_zero`：在胞数 `N_n` 满足 `N_n h_n² ≤ C` 时，RT1 物理 L2 平方误差和趋于 0；标准三公理 | 已证网格计数 `O(h⁻²)` 与局部误差 `O(h⁶)` 组合给出趋于零；真实几何覆盖/不交与 P4 全局仍待完成 |
| `HOFVM/PFRTTri/ReferenceGrowingPatchTotalConvergence.lean` | **P4 增殖 patch 全分量联合收敛（2026-12-17）**：在 `N_n h_n² ≤ C` 下，RT1/RT2 flux 与 P1/P2 pressure 双分量误差和同时趋于 0；标准三公理 | 六项局部误差在网格计数条件下联合趋于零；实际网格几何覆盖/不交与 P4 全局仍待完成 |
| `HOFVM/PFRTTri/ReferenceTriangleVolume.lean` | **P1b/P3 参考三角形测度（2026-12-17）**：参考三角形体积 `1/2`、有限性、紧性，以及仿射像体积 `|det J|/2`；标准三公理 | 参考与仿射像体积/紧性已证；Taylor/逼近积分与全局 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceTaylorTriangle.lean` | **P3 Taylor 余项（2026-12-17）**：逐点、标量 L2、向量 L2 Taylor 余项界，以及一阶 Taylor 多项式线性化 `taylorPolyAt_one_eq_linear`；标准三公理 | 参考三角形逐点/L2 Taylor 余项与一阶线性化已证；还需接入 RT 插值误差与全局收敛 |
| `HOFVM/PFRTTri/ReferenceRT1Taylor.lean` | **P3 参考 RT1 Taylor 逼近（2026-12-17）**：`referenceP1TaylorCoeffR` 用一阶 Taylor 导数给出 RT1 系数；`referenceP1_taylor_L2_le` 给出参考三角形上对光滑向量的实际 L2 逼近误差界；标准三公理 | 参考 RT1 局部 Taylor 逼近界已证；全局网格缩放、RT2 与 P3/P4 收敛仍待完成 |
| `HOFVM/PFRTTri/ReferenceRT2Taylor.lean` | **P3 参考 RT2 Taylor 逼近（2026-12-17）**：二阶 Taylor 展开、Hessian 基展开、`referenceP2TaylorCoeffR` 与 `referenceP2_taylor_L2_le` 的实际 L2 逼近界；标准三公理 | 参考 RT2 二阶 Taylor 表示与局部 L2 逼近界已证；真实仿射网格缩放、全局一致性与 P3/P4 收敛仍待完成 |
| `HOFVM/PFRTTri/ScalarMonomialEnergy.lean` | **P2 标量能量链接（2026-12-16）**：`R2PolyR`、六标量单项式、实符号矩 `triIntegralR`；`scalarPoly` 的乘法展开、平方展开 `triIntegralR (p*p)=dᵀGd`、`triIntegralR_scalarPoly_sq_pos`（非零系数向量给出正平方积分）与 `scalarMomentMatrix_quadPosDef`；标准三公理 | 标量平方积分正性已证；尚未接入一般常系数向量 `W_K`/仿射 Piola/全局装配 |
| `HOFVM/PFRTTri/ReferenceTensorEnergy.lean` | **P2 常系数向量能量 SPD（2026-12-16）**：`RT_1` 系数向量到标量分量系数映射、标量双线性形式、`rt1Energy`；构造实际参考质量矩阵 `rt1MassMatrix`，证明 `rt1MassMatrix_dotProduct`（与二次型一致）及 `rt1MassMatrix_quadPosDef`（当 `a>0, ac-b²>0` 时 SPD）；标准三公理 | 参考胞/常系数实际 `W` SPD 已证；**尚非**一般变系数、仿射 Piola 一般化、测度积分或全局能量矩阵定理 |
| `HOFVM/PFRTTri/AffinePiolaEnergy.lean` | **P2 仿射 Piola 常张量能量/质量矩阵（2026-12-16）**：`affinePiolaM = Jᵀ Λ⁻¹ J`；`affinePiolaM_pos`；`affinePiolaEnergy_pos`；`affinePiolaMassMatrix = (1/J.det) • rt1MassMatrix` 与 `affinePiolaMassMatrix_quadPosDef`（物理局部质量矩阵 SPD）；标准三公理 | 仿射 Piola 的代数物理质量矩阵 SPD 已证；测度换元同一性、一般变系数、全局装配/边界/gauge 仍待补 |
| `HOFVM/PFRTTri/LocalConstraintRT1.lean` | **P2 参考约束矩阵 + 实际 W KKT（2026-12-16）**：`referenceRT1_kktMap_bijective` 与 `referenceRT1_kktMap_exists_unique`（局部参考 KKT 对任意 RHS 有唯一解）；标准三公理 | 参考胞局部混合 KKT 可解/唯一/SPD 已闭合；全局装配、边界/gauge、一般变系数与测度积分仍待补 |
| `HOFVM/PFRTTri/ReferenceConservation.lean` | **P1 参考局部/双胞守恒（2026-12-16）**：`totalFaceFlux`、`divergenceIntegral`；`basis_local_flux_balance`、`local_flux_balance`；`two_cell_global_flux_balance`（共享面矩反号抵消后的双胞全局平衡）；标准三公理 | 单胞与双胞抽象守恒已证；尚需实际网格 incidence、物理 Piola 面矩、全局装配/边界/gauge |
| `HOFVM/PFRTTri/ReferenceReproduction.lean` | **P3 参考多项式复现（2026-12-16）**：`referenceP1Vector`、`referenceP1Coeff`；唯一 `RT_1` 复现；`referenceP1Vector_div`（复现线性场的散度精确）；`referenceP1Pressure_reproduced`（每个 `P_1` 压力是某 `RT_1` 通量的散度）；标准三公理 | 仅参考胞局部 `P_1` 复现与散度兼容；尚无误差阶、Piola 后物理复现或全局收敛定理 |
| `HOFVM/PFRTTri/ReferenceDivergenceCompatibility.lean` | **P2 参考微分兼容（2026-12-16）**：`divergenceMatrixRT1_apply`：将 `divRT1` 作用于缩放 `RT_1` 基后实化，等于显式 `3×8` 散度矩阵给出的 `(1,X0,X1)` 系数组合；标准三公理 | 参考胞散度矩阵与解析散度已对齐；物理 Piola 散度、全局装配/边界与 P3–P5 仍待补 |
| `HOFVM/PFRTTri/ReferenceRT2.lean` | **P1/P3 r=2 参考起始（2026-12-16）**：15 维缩放参考 `RT_2` 基、`div_surjective_on_P2`；向量 `P_2` 复现与 `referenceP2Vector_div`（二次向量场散度精确）；标准三公理 | r=2 参考基、散度满射、向量 `P_2` 复现与散度兼容已证；r=2 DOF、质量矩阵、约束、能量 SPD 与全局验证仍待补 |
| `HOFVM/PFRTTri/ReferenceRT2Constraint.lean` | **P2 r=2 参考约束矩阵（2026-12-16）**：显式 6×15 `divergenceMatrixRT2` 与 15×6 `constraintMatrixRT2`；`divergenceMatrixRT2_apply`（解析散度对齐）与 `constraintMatrixRT2_mulVec_injective`（B₂ 列满秩）；标准三公理 | r=2 参考散度/约束满秩已证；r=2 质量矩阵 SPD、DOF/unisolvence、仿射 Piola 与全局装配仍待补 |
| `HOFVM/PFRTTri/ReferenceEdgeIntegral.lean` | **P2 边积分解析桥梁（2026-12-16）**：用 Mathlib `intervalIntegral`/`integral_pow` 证明参考 bottom/left 边上 `L0,L1` 单项式法向矩的精确区间积分公式；标准三公理 | 只覆盖两条边的 1D 积分；对角边 beta 积分、2D 三角形测度积分与物理 Piola 桥仍待补 |
| `HOFVM/PFRTTri/ReferenceBetaIntegral.lean` | **P2 对角边 beta/L2 积分（2026-12-16）**：`betaInt_formula`；对角边 L0/L1/L2 精确积分公式，以及 bottom/left 的 L2 精确公式；标准三公理 | 参考边的 L0–L2 解析矩已证；2D 三角形测度积分、与符号泛函的整体同一性和物理 Piola 桥仍待补 |
| `HOFVM/PFRTTri/ReferenceTriangleIntegral.lean` | **P2 参考三角形迭代积分（2026-12-16）**：迭代积分公式 `∫₀¹∫₀^{1-x} x^a y^b = a!b!/(a+b+2)!`；`actualMonomialIntegralR_eq` 与 `triIntegralR_eq_actualMonomialPolyMoment` 将符号单项式矩与系数级实际迭代积分连接；标准三公理 | 已连接系数级迭代积分；与 Mathlib 二维 Lebesgue/Fubini 对多项式 eval 的积分、Piola 与全局收敛仍待补 |
| `HOFVM/PFRTTri/ReferenceIntegralCast.lean` | **P1b 符号积分 cast 桥（2026-12-16）**：`mapRatToReal` 系数映射；`monomialIntegralR_eq_cast`；`triIntegralR_mapRatToReal`：有理符号积分 `triIntegral` cast 到实符号积分 `triIntegralR`；标准三公理 | 仅符号系数/泛函的 ℚ→ℝ cast；与 Mathlib 2D `eval` 积分、Piola 与全局装配仍待补 |
| `HOFVM/PFRTTri/ReferenceEvalIntegral.lean` | **P1b 多项式 eval 迭代积分（2026-12-16）**：`iteratedEvalIntegral`；`iteratedEvalIntegral_eq`：参考三角形上 `∫₀¹∫₀^{1-x} eval(x,y) p dy dx = triIntegralR p`；标准三公理 | 已证 Mathlib 迭代区间积分与实符号 `triIntegralR` 对多项式 eval 的同一性；尚未接入 Mathlib 2D Lebesgue/Fubini、Piola 与全局 P3–P5 |
| `HOFVM/PFRTTri/TwoCellKKT.lean` | **P2 双胞 KKT 装配测试（2026-12-16）**：`twoCellKKTFull_bijective`、`twoCellKKTFull_exists_unique`（任意 RHS 有唯一解）与 `twoCellEnergy_pos`；标准三公理 | 双胞代数可解唯一/核与能量正性已过；尚未含真实网格 incidence、物理 Piola、边界/gauge 与 P3–P5 |
| `HOFVM/PFRTTri/GaugeAlgebra.lean` | **P2 纯 Neumann gauge 代数（2026-12-16）**：`gaugeAugmentedKKT` 增加 `g ⬝ u` 规范行；`gaugeAugmentedKKT_eq_zero` 在 `W` SPD、`ker B = span{1}`、`g ⬝ 1 ≠ 0` 下证明规范增广 KKT 核为零；标准三公理 | 抽象 gauge 结构已证；实际全局 `B` 的核刻画、Dirichlet/mixed 边界与右端兼容性仍待装配 |
| `HOFVM/PFRTTri/GaugeBijective.lean` | **P2 方形 gauge KKT 双射（2026-12-16）**：引入标量 gauge 乘子 `λ`，`gaugeSquareKKT` 为 `(Wc-Bu, -Bᵀc+λg, g·u)`；`gaugeSquareKKT_eq_zero` 与 `gaugeSquareKKT_bijective` 在 `W` SPD、`ker B=span{1}`、`g·1≠0` 下证明双射，任意 RHS 唯一解；标准三公理 | 抽象纯 Neumann gauge 可解性已闭合；实际全局 `B` 的核刻画、边界兼容条件与物理装配仍待补 |
| `HOFVM/PFRTTri/AffinePiolaKKT.lean` | **P2 仿射物理局部 KKT（2026-12-16）**：`affinePiolaKKTLinear`；`affinePiolaKKT_bijective`：`detJ>0`、`LamInv` SPD 时，物理局部质量矩阵 + 参考约束矩阵的 KKT 映射双射（任意局部 RHS 唯一解）；标准三公理 | 物理质量矩阵的局部 KKT 可解性已证；约束仍为参考 `B`，测度换元/物理约束变换和全局装配仍待补 |

| `HOFVM/PFRTVertexDual/CentroidDualPatch.lean` | **顶点对偶具体最小补丁（2026-12-18）**：单位正方形一原胞→四原始顶点持有的对偶四边形；显式九点/四胞/12 面；证明每胞面积 `1/4`、总面积 1、共享面 3/5/7/8 同面反号、任意面通量与荷载下全局边界平衡及局部平衡解的总守恒；标准三公理，面积变异 KILLED | 仅 Cartesian 一原胞 E2；与数值九点/四胞/12 面有专项对应测试。未证明一般畸变网格覆盖、实际 RT/Piola 装配、局部/约化 SPD、Neumann 常数核或 r=1/r=2 收敛根定理 |
| `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean` | **宏观多边形压力 Schur 代数桥（2026-12-18）**：20 theorems/lemmas + 4 defs；`congruence_quadPosDef`/`congruence_mulVec_eq_zero_iff`（`A` SPD + `T` 单射 ⇒ `TᵀAT` SPD/核零）；`schur_macro_eq_congruence`（`B_macro=B_fine*T` ⇒ Schur 合同）；`macro_schur_quadPosDef`/`macro_schur_kernel_trivial`；实际块转移 `macroPressureTransfer` 及其单射；`transferBlockRT1/RT2` 与 `macroPressureTransfer_RT1/RT2_injective`（`h_K≠0 ∧ detJ≠0`）；标准三公理；`lake build`/`lean_verify check` PASS，变异 KILLED；与 adapter `T` 逐块误差 0.0 | 仅压力 Schur 代数层；`hW`（实际辅助 RT 质量 SPD）、`hB`（`B_fine` 列满秩）、owner 满射、几何 `detJ/h_K`、边界/gauge 未 discharge；ear-clipping 几何未形式化；无 mesh-uniform 稳定性、逼近/一致性、H¹/L² 收敛根；完整 KKT 鞍点非 SPD；r≥3 仅抽象块假设 |

所有模块均参数自由、只依赖 Mathlib 或当前库内其他参数自由模块。没有从
`archive/` 的旧模块导入任何内容。

## 当前根节点与缺口

- 当前库的**最高层通用模板**是 `EnergyInfSup.energy_error_of_infsup`：
  给定 `Approximates`（逼近）、`InfSup`（离散 inf–sup）、`DualConsistent`
  （对偶范数一致性）与 `ErrorEquation`，推出
  `‖u - p_h‖ ≤ (C_app + C_cons/β) h^k semi u`。
- 这**不是**任何具体 FVM 格式的收敛阶定理；`a_h`、`I_h`、`R_h`、`semi`、`u`、
  `p_h`、常数 β 等均为抽象输入，尚无参数自由新格式实例。
- 当前库**没有**具体格式的根节点；尤其没有：
  1. 实际参数自由格式的自由度/几何/装配/荷载/边界定义；
  2. SPD/核/网格一致稳定性证明（或 inf–sup）；
  3. 具体逼近与一致性/误差方程证明；
  4. 不依赖 LP 假设的直接收敛阶定理；
  5. 物理算子桥与 `#print axioms` 全量审计。

**当前待形式化的数值候选（2026-12-16）：** `pf-rt-tri`（参数自由混合 RT/FVE，仿射三角形，
`probe/energy/pf-rt-tri/`，E0+E1，r=2 观测三阶、全边界通过、36 py tests）。它目前只有
数值证据；下一步需要在当前干净 Lean 树中接入真实 RT_r/Piola/面矩/压力/装配/边界，并直接
证明稳定性 + 逼近 + 一致性收敛阶（不以 LP 为假设）。其数值结论见
`research/energy/candidates/pf-rt-tri/README.md`。

**2026-12-18 顶点型补丁更新：** `pf-rt-vertex-dual-v1` 已有数值 E0/E1 与
`HOFVM/PFRTVertexDual/CentroidDualPatch.lean` 的具体一原胞 E2 几何/守恒证据，并有数值—Lean
九点、四胞、12 面对应测试。该模块不是实际畸变对偶网格上的完整 RT/Piola 装配，也未证明
SPD/核或收敛根定理；因此上述“具体格式根节点尚不存在”的结论不变。候选摘要见
`research/energy/candidates/pf-rt-vertex-dual/README.md`，裁决见
`probe/energy/pf-rt-vertex-dual/verdict-lean.json`。

**2026-12-18 cell-centered 多边形宏观更新：** `pf-rt-polygon-macro-v1` 是当前活动目标
（一般直边简单多边形 + 固定 ear-clipping 辅助三角化；无固定胞形/边数限制；参数表为空）。
数值 probe 完成 12/12 sections（E0+E1），但两条预注册目标红：r=1 二次压力通量精确不可达、
通量观测阶为 r（压力 r+1）；详见 `probe/energy/pf-rt-polygon-macro/verdict-num.json` 与
`research/lean/pf-rt-polygon-macro-audit-2026-12-18.md`。Lean 新增
`HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean`，只闭合“条件性压力 Schur SPD/核 + 实际块转移
单射 + r=1,2 局部块几何单射”这一代数节点，未证明收敛根；实际 `W_ff/B_f` 与几何前提尚未
discharge。候选摘要见 `research/energy/candidates/pf-rt-polygon-macro/README.md`，Lean 证据见
`research/lean/pf-rt-polygon-macro-lean-2026-12-18.md`。

**2026-12-16 学习与 P0：** 已读当前 19 模块全部假设并落盘
`research/lean/paramfree-tree-assumptions-study-2026-12-16.md`；首批 Lean 结果为
`HOFVM/PFRTTri/KktAlgebra.lean` 的 P0 代数核心（`W` PD + `B` 单射 ⇒ Schur/KKT
可逆），但不把 `W/B` 几何义务当已证，也不声称任何收敛阶。

## 旧树的根节点（仅归档引用，非当前）

旧树（`archive/lean-penalty-sipg/HOFVM/`）的最终根节点为：

- `EndToEnd.lean`: `fvm_end_to_end_energy`、`fvm_end_to_end_energy_order2`、
  `fvm_convergence_l2_of_mean`；
- `EndToEndHigh.lean`: `fvm_end_to_end_energy_k3/k4`、`l2_convergence_k3/k4`、
  `l2_end_to_end_k3/k4`；
- `EnergyEndToEnd.lean`: `hofvm_energy_convergence`（仍调用含 `ηs` 的
  `aH`，依赖旧的罚参数算子）；
- `G1Wire.lean`: `fvm_end_to_end_energy_k3/k4_wired(_mom)`。

这些旧根定理的假设与条件性状态记录在
`archive/lean-penalty-sipg/assumption-ledger-legacy.md` 与
`archive/lean-penalty-sipg/README.md`；它们不作为当前定理树节点。
