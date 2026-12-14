# HOFVM 定理树 —— 诚实的高阶紧致有限体积格式（Lean 4）

## Energy-first 新主线 Lean 资产（divmatch-rt，2026-12-15）

`probe/energy/divmatch-rt/probe.lean` 的 26 个定理历史检查通过，`#print axioms` 仅为标准三项。其证明域是抽象 incidence/Gram 内核：面自由度反号、矩平衡行、Schur 核与常数模、投影正交、1/12 缺陷回归。该文件**没有**形式化真实 RT 基函数、参考元散度满射、仿射 Piola 映射或全局网格装配。

| 节点 | 数学内容 | 状态 | 下一缺失桥 |
|---|---|---|---|
| `Topo.p1_divmoment` / `p1_two_cell_antisym` | 抽象共享面矩的散度平衡和方向反号 | ✅ 历史 Lean 检查通过；本轮复跑超时 | 由具体 RT DOF 与单元散度定理推出抽象拓扑模型 |
| `Topo.p2_kerA_eq_kerB` / `p2_conditional_posdef` | (A=B^TW^{-1}B)，正能量等价于 (Bu\ne0) | ✅ 条件代数定理；连通核条件显式 | 对具体 RT 网格证明 `ker B = constants` 与 h 一致广义谱隙 |
| `p3_projection_reproduction` / `p3_death_defect` | L² 正交复现机制与 P₀ 的 1/12 反例 | ✅ Lean 历史检查通过 | 形式化物理单元空间及其投影与离散载荷的对应 |

此节点只记录已有 Lean 资产及其桥接缺口，不把它标为真实 RT-FVM 的 E2 定理。

> **角色更新（2026-12-14）**：本树是已封存 LS+SIPG 主线的**资产台账**（63 模块状态），
> **不再推进 G1–G4**。新主线（高阶 SPD 能量格式）见仓库根 `README.md`。

> 目标：构造**任意高阶**的紧致 FVM 格式，用 Lean 4 机器验证。
> **当前主线与剩余工作见 `../README.md`**（L0–L3 分层 + 缺口 G1–G4）；本文档是定理现状；失败见 `FAILURES-hofvm.md`。
> 本文档是定理树（设计规范 + 完成判据）。每个节点：定义有编号、性质有编号、判据可红灯。
>
> **诚实基线（2026-12-02 审计结论）**：先前两版尝试（`CMath/HighOrder/` 与 `CMath/CIMFVM/`）
> 都在"紧致单边通量 vs 局部守恒"这个数学矛盾上糊了过去——
> HighOrder 用"两胞同矩"空洞假设证守恒、主定理把强制性/一致性当 binder；CIMFVM 把"守恒"
> 重定义成单单元质量平衡（丢弃跨面通量连续）。本工作区**不复制**这两版，只复用真实可用的
> 二阶基础设施（Geometry/Scheme/Stability/FiniteVolume/Mesh，0 sorry），从正确设计重来。
>
> **正确的设计内核**：高阶靠“内部矩 → 二次/高次重构”（reproduction）；紧性与守恒靠
> **单值面通量**（对称平均梯度 + 罚项，SIPG 结构），守恒是一个**定理**（不是假设）。

---

## ★ 新证明路径（2026-12-10：inf–sup 框架，替代强制）

> 依据 `paper/main.tex` §3 重写后的七假设框架（A1–A7）与 `docs/archive/stability-diagnostic.md` 的
> 稳定性判定。核心变化：**稳定性腿从「强制性」改为「离散 inf–sup」**（消元算子一般非对称），
> 逼近腿从「逐点 Taylor」改为「Sobolev/Bramble–Hilbert 阶数计数」，一致性腿显式化为
> **离散对偶范数**（逐面反对称望远镜）。

| 模块（新文件，0 sorry、仅三公理） | 对应 | 核心定理 |
|---|---|---|
| `HOFVM/DualNormConsistency.lean` | 式 (26)/(31) | `directedDefectSum_pairing_jump`（反对称望远镜）、`residualMeans_pairing_jump`、`aH_eq_residual_pairing` |
| `HOFVM/EnergyInfSup.lean` | 定理 8 抽象模板 | `energy_error_of_infsup`：A4+A5+A6 ⟹ ‖u−p_h‖≤(C_app+C_cons/β)h^k‖u‖ |
| `HOFVM/RecoverySpectral.lean` | A3 谱界 | `RecoverySpectralBound`、`normalMatrix_isUnit`、`moment_remainder_le` |
| `HOFVM/ReconApprox.lean` | Prop 6 / A4 | `reconApproxLocal_of_orders`、`reconApprox_local2/3/4`（矩余项→逼近，阶数计数） |
| `HOFVM/EnergyEndToEnd.lean` | 定理 8 端到端 | `hofvm_energy_convergence`：A4+A5+A6+hrow/hmatch ⟹ 能量收敛 |
| `HOFVM/CoerciveInfSup.lean` | P2 强制→Lax–Milgram | `infSup_of_coercive`、`energy_error_of_coercive` |
| `HOFVM/BrambleHilbert.lean` | A4 连续层（C^{k+1}） | `bh_taylor_remainder_le`、`cellAverage_remainder_le`、`moment_remainder_bh_le` |
| `HOFVM/MomentCancellation.lean` | 多项位移恒等（结构） | `binomial_shift`、`shiftedMoment_monomial`、`shiftedMoment_no_first_order`（矩界 O(h^{\|α\|}) 是平凡界，见下方反例更正） |
| `HOFVM/EnergyGram.lean` | A5 Gram 矩阵对称+正定 | `energyBilin_symm`、`gramMatrix_symm`、`energy_posDef`（零能量⇒零向量） |
| `HOFVM/FourierSymbol.lean` | P2 周期 Fourier 稳定性 | `fourier_symbol_ge/pos/trig_pos`（λ≥(14/9)s>0，符号公式数值验证 1e-14） |
| `HOFVM/BoundaryFace.lean` | 单侧边界面模型 | `FaceType`、`InteriorAntisym`、`conservation_telescoping`（含边界和） |
| `HOFVM/GlobalConsistency.lean` | 全局一致性（含边界） | `residual_pairing_identity`（Σ_interior D(w̄_K−w̄_L)+Σ_boundary D·w̄_K）、`cell_average_difference_le` |

**稳定性判定（数值，`experiments/results-l1/infsup_diagnostic.csv`）**：
- P2 小罚（η₀=1,4）**均匀强制**（α_h 稳定 >0）→ 能量定理可走 Lax–Milgram（Mathlib `IsCoercive`）；
- P3 在 tri 上 β_h 快速衰减（Case C）→ 根因是 **1 圈恢复补丁**（`p3tri_rings.csv`：2/3 圈修复 β 且保 ~4 阶收敛）；
- 罚项非 SIPG（大 η 反而破坏强制），与式 (26)/(27) 结构分析一致。

**审计结论（`docs/archive/deepseek-audit/`、`docs/archive/forensic-audit/`，2026-12-10）**：
- **数学审计**：Prop 6 的 O(h^{k+1}) 正确（矩抵消 + 投影参考）；但一致性（A6）与 L² 阶**正则受限**——
  局部残差 O(h^k)（H） / O(h^{k+1}）（W^{k+1,∞}）；全局一致性 O(h^{k-1})（H） / O(h^k)（W）；
  **L² 定理是 O(h^k) 而非 O(h^{k+1})**（对偶加权一致性被单元平均测试空间阻断），已落论文。
- **法证审计**：0 Critical / 0 High / 4 Medium / 6 Low；T1 多项式复现、T2 独立装配、T3 误差源分离全过；
  u2=eˣsin y 谐和（f=0，弱基准）已注记。
- **独立审计更正（2026-12-10）**：Prop 6 的胞平均残差是 **O(h^k)** 非 O(h^{k+1})（`u=x²`、k=1 反例：
  `|(1/\|L\|)∫_L(u−π_Ku)|=h²/3`、`|u|_{H²}=6h` → 比 `h/18=O(h)`；矩恒等 `μ_L(ξ^α)=O(h^{\|α\|})` 是平凡界，
  β=0 项 `Δ^α` 是主项，`|L|^{-1/2}=O(h^{-1})` 归一化把阶降到 h^k）。矩界修正为 O(h^{k-\|α\|})，
  但最终逼近阶 O(h^{k+1})（L²）/ O(h^k)（H¹）**不变**（h 幂重组）。已落论文 Remark `rem:cellavg`。

**未闭合（显式 binder，诚实）**：A4/A6 的连续分析卸载（Bramble–Hilbert / 迹估计）、
G2（hgradCtrl 离散 Poincaré）、对偶正则（A7）、P2 均匀 inf–sup/强制的**解析证明**（数值上
P2 小罚强制、P3 需 2 圈补丁）。这些是条件定理的输入，不作 sorry。

---

## ★ 主干：收敛阶梯 8 站（2026-12-09 重组；导航以本节为准，登记表保留于后）

> 每站：模块 → 核心定理 → 红灯断言。依赖锥核查（49 模块 import 图，无环）确认36 个在
> 最终定理（`fvm_end_to_end_energy_k3/k4`、`l2_end_to_end_k3/k4`）锥内；其余归 §外围。

| 站 | 模块 | 核心定理 | 红灯断言 | 状态 |
|---|---|---|---|---|
| S0 格式定义 | `Basic` | CellMom/reconstruct/gradP/sipgFlux 定义 | type-check + 0 sorry | ✅ |
| S1 重构+守恒通量 | `AvgReconstruction` → `IntegratedFlux` | `cellAverage_reconstructAvg`、`reconstructAvg_exact_quadratic`、`integratedSipgFlux_conservation` | 二次精确 + 逐面抵消 1e-12 | ✅ |
| S2 恢复+装配 | `AverageLeftInverse` → `EliminatedAssembly`/`EliminatedLinearity`/`RouteAAssembly`（`Bilinear` 对称性同站） | `lsLeftInverse_mul`、`global_mass_telescope_directed`、`physicalFlux_antisym`、`sipgA_symm` | 望远镜和 = 0 机器精度 | ✅ |
| S3 误差方程 | `RecoveredErrorEquation` | `recovered_error_equation`、`error_eq_inv_residual` | 恒等式级 | ✅ |
| S4 一致性腿 | `ConsistencyDefect` → `ConsistencyBound` → `Taylor`/`LineRestriction`/`GradientRemainder`/`RemainderBounds`/`RemainderBridge`（←`TaylorGeneric`/`CellMomHigh`）→ `DefectBoundsR`/`FixReview`/`FluxDefectBound`/`GeomBounds` → `ConsistencyAssembly`/`AssemblyConsistency`（`HrowBridge` 双口径桥同站） | `defect_eq_remainder`、`segment_recon_remainder_le`、`physicalFluxDefect_bound_of_parts`、`hrow_of_hrhs`（部分）、`hrow_constField_canonical` | 缺陷界两部分拆分收口 | 🟡 差 G1/G3 |
| S5 稳定性腿 | `Coercivity` → `CoercivityAssembly` → `InfSupStability`/`StabilityPerturbation` → `CoerciveConvergence` | `sipgA_coercivity_reduction`、`hbridge`、`error_bound_of_inf_sup_inverse` | 归约链 + witness 接线 | 🟡 差 G2 |
| S6 能量汇合 | `NormBridge` → `FVMConvergence` → `EndToEnd` | `fvm_end_to_end_energy`(+order2) | 条件定理 #print axioms 三公理 | 🔶 条件 |
| S7 对偶提升 | `L2Duality` | `l2_error_of_dual_k1`、`l2_error_of_dual_residual`（免正交） | 变异测试可红 | 🔶 条件（H7–H10/H13） |
| S8 P3/P4 例化 | `AssemblyHigh` → `EndToEndHigh` | `fvm_end_to_end_energy_k3/k4`、`l2_end_to_end_k3/k4` | 同 S6 + 12 例化分量界 | 🔶 条件 |

## ★ 缺口登记（主干上的断点；收敛阶证明闭合 = G1–G4 全绿）

| # | 缺口 | 内容 | 现状 |
|---|---|---|---|
| **G1** ★新发现 | **hjump 接线** | 「LS 恢复精度 ⇒ `|uJump| ≤ Cj·h⁴`」。**修正（同日核实）**：抽象跳桥早已在 `EndToEndHigh` §2b（`uJump3/4_le_two_bounds` 等，但以 `hU : uJump = RK−RL` 为假设）；真断点是**具体 uJump 定义层**。**2026-12-09 引理层已闭合**：`HOFVM/JumpBounds.lean`（`uJumpOf3/4` 定义 + 跳桥产生 hU + `reconR3/4_geom_bound` 例化 + 主定理 `hjump3/4_of_component_bounds`，Cj:=2·(Cu+4Cm+6CH+8CT[+16CQ])，14 定理 0 sorry 三公理，变异可红）。剩：① faces 携矩数据结构后例化进端到端定理；② 分量界 δ/hstar 假设待 Recovery 侧 discharge | 🟡 引理层已闭合 |
| G2 | H6 hgradCtrl | 离散 Poincaré / 面梯度控制；statement 已形式化（`DiscretePoincare.lean`） | ❌ binder |
| G3 | F1 DualCalMatch | 矩阵口径有向缺陷 = 能量口径误差面通量的反对称化（hrow/hDface 族最小缺口） | ❌ binder |
| G4 | T4 求积 + halign/hrhs | P3/P4 源项/面求积误差界、面-邻对齐、精确平衡（Mathlib 无 Gauss 误差公式） | ❌ binder |

## 外围三类（附录定位；不进主干叙事，代码全保留）

- **A 试金石**（证明路线可行，未消费进主链；G1 接线后才可能入链）：`Recovery`（`reproduction`/`nodal_eq_coeff`）、`RecoveryP1`、`RecoveryP2`、`Lagrange1D`。
- **B 反例/回归**（红灯回归件）：`NstarCounterexample`（nstar 几何反例）。
- **C 历史/设计参考**（superseded 标注）：`Lax`（旧条件收敛模板，superseded by S6）、`FluxAccuracy`（面级精确，superseded by S4 缺陷链）、`FluxGeneral`（面级守恒/对称恒等式）、`PkReconstruction`（系数合成恒等式，零引用已诚实标注）、`MomentRecovery`（抽象矩 reproduction，孤岛，待 Taylor 实例化）、`Compactness`（通量级局部性）、`DiscretePoincare`（= G2 目标件）、`DirDerivNorm`（导数范数工具，未被主链消费）。

---

## 登记表与历史分层（保留不删；导航以主干为准）

---

## L1 进展（2026-12-06，权威文件索引）

| 节点 | 文件 | 已证内容 | 状态 |
|---|---|---|---|
| L1.1 平均保持重构 | `HOFVM/AvgReconstruction.lean` | 真实 `cellAverage`、`meanCenter`、`sigmaAvg`；平均保持、二次精确、梯度精确 | ✅ |
| L1.2 积分法向真实通量 | `HOFVM/IntegratedFlux.lean` | 共享端点反向 ⇒ 守恒；二次场跳零、真实物理通量精确 | ✅ |
| L1.3 平均采样左逆 | `HOFVM/AverageLeftInverse.lean` | 满列秩 ⇔ 正规矩阵可逆；最小二乘左逆；P2 函数/梯度/Hessian 精确恢复 | ✅ |
| L1.4 消元装配 | `HOFVM/EliminatedAssembly.lean` | patch 局部性、行支撑、支撑外零元素、具体有向网格 reindex 与内部面望远镜 | ✅ |
| L1.5 误差方程与扰动/inf-sup 稳定性 | `HOFVM/RecoveredErrorEquation.lean`、`HOFVM/StabilityPerturbation.lean`、`HOFVM/InfSupStability.lean`、`HOFVM/ConsistencyDefect.lean`、`HOFVM/ConsistencyBound.lean`、`HOFVM/RemainderBounds.lean`、`HOFVM/Taylor.lean`、`HOFVM/LineRestriction.lean`、`HOFVM/RemainderBridge.lean`、`HOFVM/GeomBounds.lean`、`HOFVM/DirDerivNorm.lean`、`HOFVM/FluxDefectBound.lean` | 实际 `assembledMatrix`、`A(u-u_h)=Au-f`、`u-u_h=A⁻¹·residual`；Neumann 可逆/逆范数界；inf-sup witness + 负范数一致性给 `Cstab·Ccons·h²`；缺陷可加分解 `defect_eq_remainder`；缺陷两部分拆分 `physicalFluxDefect_eq_parts` 与收口 `physicalFluxDefect_bound_of_parts` | 🟡 分量界全链已缝合（`RemainderBridge.lean`：`segment_recon_remainder_le`）；defect 级 ℝ 化已入库（`DefectBoundsR.lean`，见 L2.9）；inf-sup witness 实例化已闭合（`infSupModel_of_inverse_bound`/`error_bound_of_inf_sup_inverse`）；剩矩阵/energy 两轨衔接，最小缺口 = F1 DualCalMatch（见 L2.7 与 assumption-ledger §F） |

`NeumannModel` 将 `A=S+E`、主部可逆、小扰动和 `ConsistencyBound` 组成明确误差界。
数值诊断已增加对应的扰动比 ρ=‖S⁻¹(A-S)‖，不能把非正规算子默认成 SPD。
进一步 `InfSupModel` 提供对偶 witness，`error_bound_of_inf_sup` 在
`DualConsistencyBound` 下给出 `Cstab·Ccons·h²`，适用于 ρ>1 的路径；
`infSupModel_of_inverse_bound` 构造连续逆转置 witness，
`error_bound_of_inf_sup_inverse` 将其直接接到实际矩阵。
`ConsistencyDefect.lean` 证明两个守恒通量的缺陷也反对称，内部缺陷望远镜抵消。

L1.5 数值诊断见 `experiments/results-l1/operator_diagnostics.csv`：非正规缺陷非零，
σ_min 随细化下降，误差/残差放大率上升；不得默认 SPD，也不得以残差下降冒充稳定性。

验收：`lake build` 3162 jobs 全绿（L1.1–L1.4 验收时；2026-12-09 全量复核 3663 jobs 仍全绿），以上主定理的 `#print axioms`
均仅含标准三项。稳定性与一致性（H6 完整强制、F1 DualCalMatch）仍是当前未闭合主线。

## L2 进展（2026-12-07–08 已入库；2026-12-08 补登记，口径同步）

> 先前漏登记的模块一次性补齐。依据：`paper/main.tex` §5「A conditional convergence ladder in
> three norms」的三层阶梯与 (H1)–(H13) 假设清单；假设/binder 新旧编号对照见
> `docs/assumption-ledger.md` §0。以下均为条件定理或无条件代数件，假设以显式 binder 呈现。

| 节点 | 文件 | 已证内容 | 状态 |
|---|---|---|---|
| L2.1 泛型局部余项 | `HOFVM/TaylorGeneric.lean` | 泛型 (k,j) Taylor 余项 \|δ_j\|≤M·h^{k+1−j}/(k+1−j)!；P3/P4 12 例化 | ✅ |
| L2.2 P3/P4 矩结构 | `HOFVM/CellMomHigh.lean` | CellMom3/4（10/15 分量）、reconstructAvg3/4 平均保持、分量界链 | ✅ |
| L2.3 P3/P4 装配 | `HOFVM/AssemblyHigh.lean` | 泛型幂面缺陷界、hrow3/hrow4（`hrow_of_hrhs` 例化）、hcell3/4、fvm_convergence_P3/P4 | ✅（energy 口径连接为 binder，= H11） |
| L2.4 P3/P4 端到端 | `HOFVM/EndToEndHigh.lean` | `fvm_end_to_end_energy_k3/k4`、`l2_convergence_k3/k4`、`l2_end_to_end_k3/k4` | 🔶 条件定理（H1–H13 binder） |
| L2.5 P2 端到端 | `HOFVM/EndToEnd.lean` | `fvm_end_to_end_energy`(+order2)、`fvm_convergence_l2_of_mean` | 🔶 条件定理（A1–A9+B1–B3+C1） |
| L2.6 L² 对偶提升 | `HOFVM/L2Duality.lean` | Aubin–Nitsche 链 `l2_error_of_dual_k1`（h^k→h^{k+1}）、`l2_error_of_dual_residual`（免正交） | 🔶 条件（对偶五项 = H7–H10/H13） |
| L2.7 双口径桥 | `HOFVM/HrowBridge.lean` | 一般 hrow 形态反例 `hrow_general_form_false`、精确分解 `aH_eq_defectPairing_sub_gradPairing`、constField 口径 `hrow_constField_canonical`/`aH_eq_residual_pairing`（0 假设） | ✅ 0 sorry（含机器验证反例） |
| L2.8 装配一致性 | `HOFVM/AssemblyConsistency.lean` | `hrow_of_hrhs` 最小闭合、hcell、T4 求积 binder | ✅（hrowMat 部分 discharge） |
| L2.9 一致性腿 | `HOFVM/ConsistencyAssembly.lean`、`HOFVM/DefectBoundsR.lean`、`HOFVM/FixReview.lean` | 面缺陷→单元残差→ℓ2；ℝ 层缺陷界（η~1/h 显式）；η/Λ 受控修正界 | ✅ |
| L2.10 强制腿 | `HOFVM/CoercivityAssembly.lean`、`HOFVM/DiscretePoincare.lean`、`HOFVM/CoerciveConvergence.lean` | `hbridge`（FaceGradCtrl→Coercive）、`coercive_convergence`、dgNorm | 🔶 归约已证，完整强制待 H6（hgradCtrl） |
| L2.11 范数接线 | `HOFVM/NormBridge.lean` | `no_l2_energyNorm_equivalence`（常数场反例）、`energyNorm_constField_le_l2` | ✅ |
| L2.12 梯度/Hessian 余项 | `HOFVM/GradientRemainder.lean` | `gradient_remainder_le`/`hessian_remainder_le`（iteratedFDeriv 桥） | ✅ |
| L2.13 路线 A 装配补件 | `HOFVM/RouteAAssembly.lean`、`HOFVM/EliminatedLinearity.lean` | lsRecoveryMatrix 接线、物理通量反对称/望远镜、消元线性性 | ✅ |
| L2.14 ℓ² 口径条件收敛 | `HOFVM/FVMConvergence.lean` | `DualConsistencyK_l2`（ℓ² 负范数一致性）、`consistent_of_dual_l2`、`fvm_convergence_l2`、`fvm_convergence_of_face_bounds_l2`（2026-12-09 check-drift 补登记） | 🔶 条件定理（ℓ² 版强制+一致性 binder） |

**旧层表状态同步说明（不改旧链判据，2026-12-09 改判）**：M2.3（残差界）、M3.2（完整强制）、M4.2（L²）在旧
`nstar`+点值链上的状态已由 ❌ 改判 🔶——**无条件证明仍未做**；路线 A 链的条件性替代件落点分别为
DefectBoundsR/ConsistencyAssembly（M2.3）、CoercivityAssembly（待 H6）+CoerciveConvergence（M3.2）、
L2Duality（对偶五项 binder，含免正交残差线，M4.2），均**不构成旧链的无条件证明**，故不升 ✅。
层 5 的 (A1)/(A2)/(A3) 旧名 ↔ paper H 编号对照见 `docs/assumption-ledger.md` §0。

## 一、格式定义（三件套）

设 `-∇·(Λ∇u) = f` 在多边形网格 `T_h` 上。每单元 `K` 携带**内部矩** DOF：

| 记号 | 含义 | 维数 |
|---|---|---|
| `u_K` | 0 阶矩（形心函数值） | 1 |
| `m_K` | 1 阶矩（梯度） | 2 |
| `H_K` | 2 阶矩（Hessian，对称） | 3 |

**组件 1 — 重构**（`reconstruct`/`gradP`）：`p_K(x) = u_K + m_K·ξ + ½ ξᵀH_K ξ`，`ξ = x − barycenter v`。

**组件 2 — 单值面通量**（`sipgFlux`）：
`F̂_σ = -{{Λ∇p}}·n_σ + η·[p]`，`{{Λ∇p}} = (Λ∇p_K + Λ∇p_L)/2`（平均）、`[p] = p_K − p_L`（跳）。

**组件 3 — 更新**：守恒量 `u_K` 由 `Σ_σ F̂_σ = f_K|K|` 更新；矩 `(m_K, H_K)` 由局部恢复
（从邻居 `u` 最小二乘）独立闭合。

---

## 二、定理树（节点 = 文件，判据 = 红灯断言）

**红灯断言（每个节点"完成"的唯一判据）**：
```
lake build 退出 0
  ∧ 该节点所有 theorem 的 #print axioms ⊆ {propext, Classical.choice, Quot.sound}
  ∧ 无 sorry / admit
  ∧ 无同义反复定理（结论 ≢ 假设；不把格式的关键输入当 binder）
```

### 层 0（基础，已在 `HOFVM/Basic.lean`）

| 节点 | 内容 | 判据 |
|---|---|---|
| M0.1 矩空间 | `HessMom`、`CellMom`（6 标量，二次） | 定义 |
| M0.2 重构 | `xi`、`gradP`、`reconstruct` | 定义 |
| M0.3 单值通量 | `sipgFlux`（两侧矩，平均+罚） | 定义 |

**G1 几何法向红灯（2026-12-04 P0，`CMath/Geometry/PolygonCell.lean` + `HOFVM/NstarCounterexample.lean`）**：

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| G1.0 反例回归 | `nstar_not_reversed`/`nstar_not_perpendicular` | K/L 精确反例：`nstar` 不垂直于边、共享边不反向（`norm_num` 求值证明） | ✅ 反例已固化（红灯回归） |
| G1.1 积分法向 | `integratedNormal := rot90 (edgeVector v σ)` | 无根号的边法向 | ✅ 定义 |
| G1.2 垂直性 | `integratedNormal_dot_edge` | `dot N*_σ e_σ = 0` | ✅ 已证 |
| G1.3 共享边反向 | `integratedNormal_shared_edge_reversed(_of_endpoints)` | 边向量反向 ⇒ 法向反向（前提显式） | ✅ 已证 |

### 层 1（代数内核，`HOFVM/Basic.lean`）

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| M1.1 守恒 | `sipgFlux_conservation` | `F̂(K,L)+F̂(L,K)=0`，两胞**不同矩** + 共享边中点 + **额外法向假设** | ✅ 已证（⚠️ `hn : nstar w τ = -nstar v σ` 是额外假设而非几何推论，见 G1 反例；只能称“额外法向假设下的面级恒等式”） |
| M1.2 reproduction | `reconstruct_exact_quadratic` | 二次场 + 精确矩 ⇒ 重构逐点精确 | ✅ 已证 |
| M1.3 梯度精确 | `gradP_exact_quadratic` | 同上，梯度精确 | ✅ 已证 |

### 层 1'（**任意阶**，`HOFVM/PkReconstruction.lean`）★ 阶段 1

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| P1.1 P_k 空间 | `monomEval`/`reconPk` | `MvPolynomial (Fin 2) ℚ` 系数合成（无 k 指标） | ✅ |
| P1.2 系数合成恒等式 | `reconPk_eq_eval` | `reconPk q ξ = q.eval ξ`（系数→多项式 = 其本身，`as_sum`） | ⚠️ **真定理但平凡**（非 reproduction，见下） |
| P1.3 低阶实例 | `reconPk_const`/`reconPk_linear` | 常数/线性合成恒等式 | ✅ 真但平凡 |
| P1.4 阶无关守恒/对称 | `faceFlux_conservation`/`faceBilin_symm`（FluxGeneral） | 任意重构下守恒/对称（仅**面级**恒等式） | ✅ 真（无网格级） |

### 层 1''（**真 reproduction**，`HOFVM/Recovery.lean`）★★ 阶段 1 核心

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| R1 数据/算子 | `nodal`/`interp`/`DualBasis` | 点值数据 + 插值 + 对偶基（unisolvency） | ✅ |
| R2 **真 reproduction** | `reproduction` | 从**点值数据**经对偶基恢复 P_k，插值精确（非恒等式） | ✅ **已证，0 公理** |
| R3 系数-点值对偶 | `nodal_eq_coeff` | 对偶基下 P_k 节点点值 = 系数（reproduction 内核） | ✅ 已证 |

**真 reproduction 与 P1.2 恒等式的区别**：P1.2（`reconPk_eq_eval`）输入是多项式**自身系数**（恒等）；
R2（`reproduction`）输入是**物理数据**（节点点值 `nodal q`），经**对偶基**（`hdual : ℓ_j(node_i)=δ_ij`）
恢复系数再合成——从离散数据恢复 DOF，这是 FVM/DG 的真 reproduction 难点。

**⚠ 诚实边界（更新 2026-12-03）**：`reproduction` 的 `hdual`（对偶基/unisolvency）是**显式命名假设**
（标准 Lagrange 对偶，非“结论当假设”）。**对偶基本身的存在性**已在 P_1 具体实例证明（见 R4）；
一般 P_k 的对偶基构造（多元 Lagrange/Vandermonde）待做。

### 层 1'''（**unisolvency 具体证明**，`HOFVM/RecoveryP1.lean`）

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| R4.1 对偶基 | `p1_dual` | P_1 Lagrange 基 `ℓ={1−x₀−x₁,x₀,x₁}` 在 `{(0,0),(1,0),(0,1)}` 上 `ℓ_j(node_i)=δ_ij` | ✅ **unisolvency 已证** |
| R4.2 具体 reproduction | `p1_reproduction`/`p1_reproduction_linear` | P_1 线性场由 3 点值精确恢复（**非条件**） | ✅ 已证，0 公理 |

**链路已闭合（P_1）**：`p1_dual`（unisolvency，构造 Lagrange 对偶基）→ `p1_reproduction`
（具体 reproduction）→ 线性场重现。这把 reproduction 从“条件性”推到“具体完整”。
**一般 P_k 的对偶基构造**（unisolvency）是剩余推广步。

### 层 1''''（**unisolvency 试金石 P_2**，`HOFVM/RecoveryP2.lean`）★

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| R5.1 对偶基 | `p2_dual` | P_2 Lagrange 基（3 顶点+3 边中点，形状函数 `λᵢ(2λᵢ−1),4λᵢλⱼ`）上 `ℓ_j(node_i)=δ_ij` | ✅ **unisolvency 已证**（36 例） |
| R5.2 具体 reproduction | `p2_reproduction`/`p2_nodal_eq_coeff` | P_2 二次场由 6 节点点值精确恢复 | ✅ 已证，0 公理 |

**P_2 = 任意阶试金石**：二次对偶基构造/证明闭合 ⇒ 一般 P_k 套路已验证可行
（节点 = 标准 P_k 节点集，ℓ = P_k 形状函数，对偶性由计算或多元 Lagrange 公式给出）。
剩余推广：一般 P_k 的对偶基存在性（多元 Lagrange/Vandermonde，N_k 节点）。

### 层 1'''''（**真·任意阶**，`HOFVM/Lagrange1D.lean`）★★★

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| R6.1 任意阶对偶基 | `lagrange1d_dual` | 一维乘积公式 Lagrange 基 `L_i(x)=∏_{m≠i}(x−x_m)/(x_i−x_m)` 上 `L_i(x_j)=δ_ij`，**k 为变量** | ✅ **任意 k unisolvency 已证** |
| R6.2 任意阶 reproduction | `reproduction1d` | 任意 k：多项式场由 k+1 节点点值精确恢复（**真·任意阶，非具体次数**） | ✅ **已证，0 公理** |
| R6.3 对偶基包装 | `lagrange1d_dualBasis` | `DualBasis (lagrange1d k) (nodes1d k)` 任意 k | ✅ |

**真·任意阶 vs 具体 P_k**：P_1/P_2/P_3 是具体次数；`reproduction1d` 的 **k 是变量**（`∀ k`），
乘积公式对任意 k 给出对偶基，对偶性 `L_i(x_j)=δ_ij` 由乘积结构（`i=j` 得 1，`i≠j` 因 `x_j−x_j=0` 得 0）
直接证明。这是**真正的任意高阶 reproduction**（一维）。
**张量化到 2D（Q_k 张量积，`ℓ_{ij}=L_i(x)L_j(y)`）即得任意阶二维重构**——下一步。

### 支线·紧性（`HOFVM/Compactness.lean`）★ 初始目标第一半（节点号 C1/C2）

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| C1 单面紧性 | `faceCore_compact`/`sipgFlux_compact` | 面通量只读共享两格内部矩，改其它格不影响 | ✅ 已证，0 公理 |
| C2 局部 stencil | `cellFlux_compact` | 单元通量只依赖局部 stencil `{K}∪N(K)`，无远场；阶无关（α 任意） | ✅ 已证，0 公理 |

**紧性 = 局部性（非同义反复）**：区别于旧版 `compactness_evidence`（`rfl`，结论=公式本身），
本紧性是**关于数据指派的局部性**（改远场数据不影响 K 通量），结论≠假设。
**阶无关**：数据类型 α = 内部矩向量（任意阶），stencil 恒 2 格/面，不随阶增长。
**⚠ 强弱边界**：这是**通量级局部性**（邻居无关）；更强的**装配级稀疏**（全局矩阵只耦合面邻格，
`A[i,j]=0` 除非 i,j 共面）需网格拓扑 + 装配模型，是下一步。

### 支线·内部矩 → 高阶（`HOFVM/MomentRecovery.lean`）★ 初始目标第二半（节点号 MR1–MR3）

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| MR1 内部矩数据 | `MomentData`/`DualBasisLF`/`interpLF` | 矩泛函数据 `λ_i q`（Taylor 矩/点值/积分矩）+ 对偶基 + 插值 | ✅ |
| MR2 **内部矩 reproduction** | `reproductionLF` | 任意线性矩泛函（**含 Taylor 矩**）下，从内部矩数据恢复 P_k，任意阶 | ✅ **已证，0 公理** |
| MR3 矩=系数 | `moment_eq_coeff` | 线性+对偶下 P_k 场的内部矩 = 其系数 | ✅ |

**内部矩 → 高阶（fix 2）**：`reproductionLF` 的数据是**内部矩**（`mu_i q`，任意线性泛函：
Taylor 矩 `D^α`、点值、积分矩都是特例），非点值。线性 (`hlin`) + 对偶 (`hdual`, unisolvency)
⟹ 从内部矩精确恢复 P_k（任意阶）——**高阶由内部矩促成**，对上目标第二半。
**下一步（具体化）**：Taylor 矩实例化（`mu=D^α(形心)`，对偶基 `ell_β=(x−c)^β/β!`）。
**另**：内部矩**自由性**（fix 3，不被守恒锁定）待证。
**依赖图核查（2026-12-09）**：本文件当前是**孤岛**（零内部 import、零下游消费者），
与 `DiscretePoincare`/`NstarCounterexample`/`PkReconstruction` 同列；前两者属设计中的
待证目标/回归件，本文件待 Taylor 矩实例化后接入 `RemainderBridge` 系。

**⚠ 三方对抗审查（2026-12-03）修正**：P1.2 **不是** reproduction——`reconPk` 输入就是
`q` 自己的单项式系数，`reconPk q = q.eval` 是求值=求值的展开恒等式（`as_sum`+`eval_monomial`）。
真 FVM reproduction = 从单元平均/点值等**物理数据**恢复 DOF，该步**全项目不存在**；`reconPk` 在
任何通量/装配中**零引用**。“任意阶”是类型（`MvPolynomial` 无次数截断）给的，不是证的——
无 k 指标、无 k 阶精度结论。**真正的任意阶格式本体（P_k 矩计算、通量、装配、DOF 恢复）未构造。**

### 层 2（一致性：从**精确矩**直接推导，非 binder）〔精确注：不吃 `Recovery.reproduction`，
而是假设精确矩（`quadData c g H`）；recovery 精度 → 矩误差 → 缺陷的桥在 `RemainderBridge`/`DefectBoundsR`，2026-12-09 依赖图核查修正〕

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| M2.1 通量精确 | `sipgFlux_exact_quadratic`（`HOFVM/FluxAccuracy.lean`） | 二次场 + 精确矩 ⇒ `F̂_σ` = 精确面通量 | ✅ 已证 |
| M2.2 跳零 | `jump_zero_quadratic`（`HOFVM/Bilinear.lean`） | 二次场 + 精确矩 ⇒ 共享面跳 = 0（罚项消失） | ✅ 已证 |
| M2.3 残差界 | `|R_σ| ≤ C·h³`（光滑 u） | Taylor 展开 + 矩恢复 O(h²) | 🔶 **无条件仍未做**（层 5）；条件替代件：`HOFVM/DefectBoundsR.lean`/`HOFVM/ConsistencyAssembly.lean`（binder 下） |

### 层 3（稳定性 / 强制）

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| M3.1 对称性 | `sipgA_symm`（`HOFVM/Bilinear.lean`） | 两个交叉梯度项 + 罚项 ⇒ `a_σ(d,e)=a_σ(e,d)` | ✅ 已证 |
| M3.2 强制归约 | `sipgA_self_eq` / `sipgA_self_lower` / `sipgA_coercivity_reduction`（`HOFVM/Coercivity.lean`） | 自配对二次型分解 + 罚项下界（Sharp）+ 归约到 `hgrad_ctrl` | 🔶 **归约已证**，完整强制待 `hgrad_ctrl` |
| M3.2 完整强制 | `c·|v|²_{1,h} ≤ a_h(v,v)` | 需范数等价 + 离散 Poincaré（吸收面梯度项） | 🔶 **无条件仍未做**（层 5）；条件替代件：`HOFVM/CoercivityAssembly.lean`（`hbridge` 归约）+ `HOFVM/CoerciveConvergence.lean`（`hgradCtrl` binder 下条件版） |

### 层 4（收敛，Lax 模板）

| 节点 | 定理 | 内容 | 状态 |
|---|---|---|---|
| M4.1 Lax 代数步 | `sipg_lax_convergence`（`HOFVM/Lax.lean`） | 误差方程+强制+一致性 ⇒ `|e|²_{1,h} ≤ ((C/c)h^p)²` | ✅ 已证（**条件性**） |
| M4.2 L² | 对偶 ⇒ `‖e‖_{0,h} ≤ C h³` | 需伴随正则（层 5） | 🔶 **无条件仍未做**；条件替代件：`HOFVM/L2Duality.lean`（对偶五项 binder，含免正交残差线） |

**⚠ 诚实边界（2026-12-02；2026-12-09 补注）**：收敛链的**代数核**已建成（reproduction → 通量精确 → 跳零 → 对称 →
Lax 代数步），但 `sipg_lax_convergence` 是**条件性**定理——其两个输入
「一致性（M2.3 残差界 → hconsist）」与「强制性（M3.2）」**尚未卸载**（指无条件形态；
条件替代件落点见上表 🔶 行，仍以显式 binder 呈现）。
不声称收敛阶已证；闭合它需要层 5 连续分析 + M3.2。

### 层 5（连续分析公理化，**诚实标注**）

| 假设 | 内容 | 处理 |
|---|---|---|
| (A1) Bramble–Hilbert | P_k 逼近误差 O(h^{k+1}) | binder 假设，文档声明（不隐藏成 sorry） |
| (A2) 伴随正则 | L² 对偶的正则性 | binder 假设 |
| (A3) 矩恢复精度 | `|m_K − ∇u| = O(h²)`、`|H_K − ∇²u| = O(h)` | binder 假设（或后续波次去公理化） |

**2026-12-08 口径同步**：层 5 的 (A1)/(A2)/(A3) 是**旧名**，paper 以 (H1)–(H13) 为准
（`paper/main.tex` §5）：(A1)≈H3（逼近/恢复精度链）、(A2)=H8（对偶正则性）、
(A3)≈H3 恢复精度接口（δm/δH 族）。**勿与账本 A1–A9、红灯 A1–A4/A3g/A6/A6b 混淆**；
完整新旧对照表见 `docs/assumption-ledger.md` §0。

**纪律**：层 5 的连续分析假设**只能**以 `variable` binder 形式出现在定理签名中，
`#print axioms` 必须仍只列标准三项；**禁止**用 `sorry`/`axiom` 把假设藏进证明体。

---

## 三、任意高阶的推进路线

本工作区从**二次（k=2，阶 3）**起步（诚实、可验证），再推广到任意 k：

1. **k=2 完成**（层 0–5 全绿）——二次重构 + 单值通量 + 守恒 + 一致性 + 收敛，0 sorry。
2. **k 一般化**：`CellMom` 推广为 P_k 系数向量 `Fin N_k → ℚ`（N_k = (k+1)(k+2)/2）；
   重构为 P_k Taylor 多项式；`reconstruct_exact` 归纳到一般 k（用 `Polynomial ℚ` 或系数向量）。
3. **任意阶守恒**：`sipgFlux_conservation` 的结构（平均+跳的对称/反对称）与 k 无关，
   直接对一般 k 成立——这是"任意高阶"在守恒这一环**不随阶退化**的关键。

---

## 四、红灯断言一览

```bash
cd ~/AI/hofvm
lake build                              # 退出 0
lake env lean HOFVM/Basic.lean          # 单文件退出 0
# 每个 theorem：#print axioms 仅标准三项
grep -rnE 'sorry|admit' HOFVM/          # 空
```

## 五、失败账本

沿用 `docs/archive/FAILURES.md` 的纪律：一次尝试一行、不删不覆盖、`WRONG` 反例必须写进 Lean。
本工作区新建 `docs/FAILURES-hofvm.md` 记新格式的失败（不混入二阶的旧账本）。
