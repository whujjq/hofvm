# pf-rt-polygon-macro (cell-centered polygon RT/FVE) convergence spine (SM-VFVM-style) + separate quality obligations

## Quality obligations (not convergence prerequisites)

- `Q_P1b` [proved] P1b 实矩泛函与 DOF 链接（仅辅助参考胞层）
  - 既有参考胞实矩/DOF 泛函与局部矩链接结果已证；仅辅助三角形参考胞层，不覆盖宏观多边形 P_r 压力基、转移 T 或宏观 DOF 链。
- `Q_B` [partial] 完整边界条件语义与宏观边界行
  - 既有参考胞 boundary partition/RHS 局部资产可复用；宏观多边形 Dirichlet/Neumann/mixed/pure-Neumann 非齐次边界行、压力 trace、兼容性与 gauge 未 Lean 形式化；数值 spec §5 要求四类边界与纯 Neumann gauge 测试。
- `Q_L` [partial] 物理 Piola / 宏观物理守恒桥
  - 既有辅助三角形仿射 Piola/物理面矩/局部守恒资产可作辅助层；宏观原始多边形的物理通量/守恒桥（sum s_Kσ F_σ - ∫_K f = 0）未形式化。
- `Q_P5` [partial] P5 宏观全局物理桥与守恒中心
  - 声明的宏观守恒中心是原始多边形；辅助内部面在零阶宏观平衡中成对抵消、不是额外守恒中心；数值 probe 已独立复核 B_macro=B_fine T、f_macro=T^T f_fine、常数行边界面-only、辅助内对角线 0、宏观 balance=细三角聚合（≤2.8e-14）与任意状态 incidence；Lean MacroPressureSchur.lean 已证代数转移与 Schur SPD 传递，但实际几何/物理 Piola 全桥未完成。
- `Q_macro_schur` [partial] 宏观压力 Schur / 压力基转移 Lean 代数桥
  - HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean：20 theorems，证明 congruence SPD/核、B_macro=B_fine T ⇒ schur 恒等、macro 压力 Schur SPD/核、块转移单射、r=1,2 局部块单射与几何蕴含；lake build 与 lean_verify check PASS，仅标准三公理，变异 KILLED。假设 hW/hB/hT、owner 满射、detJ≠0/h_K≠0、边界/gauge 未 discharge；不是收敛根定理。
- `Q_P4` [partial] P4 零调优参数审计（硬红线）
  - 数值侧参数审计通过：方案构造器仅 (degree, spec_hash)，quadrature_extra 传入即 TypeError；+4 仅 quadrature_sensitivity_adapter 诊断 helper，默认路径不影响（0.0）；方案参数登记表为空，无 penalty/stabilization/weights/thresholds；耳切、压力缩放、求积、gauge 均为固定公式；未做结果依赖调参或失败后改网格。尚无 Lean/全局 no-tuning 形式化审计。
- `Q_quadrature` [partial] 固定求积规则与 quadrature_extra 诊断边界
  - spec §6：辅助三角形固定求积 max(10,2r+6)、边界边 max(12,2r+4)、误差积分 2r+8；+4 规则仅由诊断 helper 触发（默认路径 dof_map 标记 diagnostic=False）。数值 probe：灵敏度最大 ΔP=2.74e-6、ΔQ=5.87e-5（smooth r=2），poly2 约 1e-14–1e-13，默认路径不受影响 0.0。源项残差口径：宏观平衡用装配载荷（f_macro=T^T f_fine 常数行），testkit 默认 min_degree=8 仅作诊断；非多项式差异已记录。
- `Q_aux_geometry` [partial] 宏观多边形 admissibility 与辅助 ear-clipping 三角化质量
  - spec §2–§3：原始多边形为一般直边简单 CCW（正面积、≥3 不同顶点；允许非凸；连续共线顶点保留；悬挂节点显式保留）；确定性 ear clipping 无 Steiner/无几何容差，首个 admissible CCW ear，失败即红；辅助三角形正 Jacobian、宏观/辅助面积和=1、宏观归属、共享面单一性与原始边界面一致。数值 probe：28/28 辅助审计通过；Voronoi L3 经固定 12 位顶点恒等键后 576 cells 可构建（0–2 逐位一致，L3 1156→1154 合并 ~1e-16 同一点，非方案参数）；质量指标全部落盘；graded_hanging 仅 stress 族。Voronoi 高阶 W_ff 条件数（r=2 L2 约 1.6e8，最小辅助角 0.05°）由独立审计补充，未作 uniform 界；几何 Lean 未形式化。
- `Q_scope_controls` [partial] 旧受限适配器负向 scope 控制（非目标网格限制）
  - spec §7.1：probe 已记录 PFRTTriAdapter/PFRTQuadAdapter/centroid_dual_quad_mesh 在 nonconvex/hanging/voronoi 多边形输入上的精确 ValueError；旧受限格式仅作负向 scope 证据，不限制目标允许网格类，也不作收敛/稳定性证据；无 Lean 证明。

## Roots

- `R_model` [assumption] 方程、数据、系数与正则性假设（宏观多边形目标）
  - Poisson/扩散精确解（含制造解与声明的正则性类）、统一椭圆系数、源项与边界数据作为显式参数，尚未全局形式化。spec §8 明确：本波只要求数值验证（E1），不作出 Lean 收敛或 mesh-uniform 声明；本 spine 记录未来形式化义务与当前真实状态，不把数值或局部资产当作全局证明。
- `R_mesh` [open] 允许网格类：一般直边简单多边形 + admissibility + h ≤ h0
  - 允许网格类为一般直边简单多边形：任意有限边数、允许非凸、连续共线顶点保留、悬挂节点以粗胞共线顶点显式表示（不投影消除）；admissibility = 简单 CCW、正面积、至少 3 个不同顶点、共享面为唯一有向线段（1–2 个反向 owner）；自交、零面积/零边、曲边、非流形与 3D 在范围外。h ≤ h0 与收敛所需几何质量假设必须显式列出；不得以固定边数或固定胞形限制替代，也不得静默加入形状限制。当前 Lean 仅有辅助参考胞几何资产；多边形 admissibility、hanging-node incidence 与 h ≤ h0 网格族尚未形式化。
- `R_format` [partial] 格式定义：宏观多边形 RT/FVE 的局部能量/通量/装配（spec pf-rt-polygon-macro-v1）
  - 活动目标：cell-centered 宏观多边形 RT/FVE；锁定 spec：research/energy/candidates/pf-rt-polygon-macro/spec.md（spec_id pf-rt-polygon-macro-v1；清单沿用历史路径 pf-rt-tri-*）。每个原始多边形保留一个总次数 P_r 压力块并作为声明的守恒中心；固定确定性 ear-clipping 辅助三角化承载 RT_r 通量（辅助三角形只是宏观格式的内部实现，不是原始网格类限制），辅助内部面在零阶宏观平衡中成对抵消；宏观压力基转移 T、B_macro=B_fine T、f_macro=T^T f_fine 与宏能量 1/2 c^T W c（W 为辅助物理 RT 质量矩阵之和）已有数值独立复核；Lean 已有 MacroPressureSchur.lean 的 T/B 转移与压力 Schur SPD 代数桥（显式 hW/hB/hT 假设），但几何/W_ff/B_f 尚未 discharge。数值 E1 已记录两条预注册红行：r=1 二次压力下通量精确不可达、通量观测阶为 r（压力为 r+1）；不得写成 E1 通过。方案参数登记表为空：无 penalty/stabilization/weights/thresholds；求积为固定公式，quadrature_extra 已移出方案构造器，仅由诊断 helper 可达（见 Q_P4/Q_quadrature）。

## Leaves

- `L_SPD` [partial] SPD / 唯一可解（宏观装配）
  - acceptance: 宏观全局/约化算子 SPD（或声明子空间上 SPD），对宏观压力质量矩阵
  - acceptance: 核与边界条件精确（含 pure-Neumann 零均值 gauge）
  - acceptance: unique KKT/离散解
- `L_H1` [open] H1/energy 收敛阶（r=1/2）
  - acceptance: 显式 admissibility 与 h ≤ h0 的一般直边简单多边形网格族（任意有限边数，无固定胞形限制）
  - acceptance: 无 LP 假设；无 penalty/stabilization/weights/thresholds 等方案参数
  - acceptance: 显式 regularity/几何质量常数（与 h 无关）
  - acceptance: H1/energy error 达声明阶（原预注册 r+1 被数值通量观测阶 r 挑战；需在 spec 层修订或重新论证后才能作为验收）
- `L_L2` [open] L2 收敛阶（r=1/2）
  - acceptance: 对偶/等价稳定性论证
  - acceptance: L2 error 达声明阶 r+1（r=1/2；若声明更高则须先锁定 spec）
  - acceptance: 边界/数据兼容（Dirichlet/Neumann/mixed/pure-Neumann）

## Links (highest priority first)

- E_Rmodel_consistency [open, p1] R_model -> S_consistency: 精确解正则性/系数/源项/边界数据假设进入宏观逼近与 consistency 界
  - next: 对声明的解正则性类给出 P_r/T 逼近与 consistency 的显式依赖；不得隐含更强正则性，也不得把结论当假设
  - acceptance: explicit solution/data regularity class; consistency/approximation constants depend only on declared data
- E_coerc_error [open, p1] S_coercivity -> S_error: 强制性与宏观误差方程共同给出稳定性估计
  - next: 证明 energy stability estimate（h-independent）
  - acceptance: energy stability estimate; h-independent stability constant
- E_consistency_error [open, p1] S_consistency -> S_error: 宏观 consistency/插值误差与数据/边界残差进入 error equation
  - next: 组装含边界/连续性 RHS shift 与压力基转移 T 的宏观 concrete global error equation，并与 consistency residual 对接
  - acceptance: concrete macro global error equation; residual terms matched to consistency/approximation bounds
- E_error_h1 [open, p1] S_error -> S_h1: 由误差方程与稳定性得到 H1/energy 阶
  - next: 结合 error equation、coercivity 与 consistency 得 r=1/2 H1/energy order；先处理数值通量阶 r 对原 r+1 目标的挑战
  - acceptance: H1/energy declared order consistent with the revised spec (current numeric flux/energy order r vs pressure r+1); no LP hypothesis
- E_global_coerc [open, p1] S_global_spd -> S_coercivity: 从宏观全局 SPD/核常数推出离散 Poincaré/强制性
  - next: 证明 h-independent discrete Poincaré/coercivity，常数仅依赖显式 admissibility/质量假设与椭圆系数
  - acceptance: h-independent coercivity; explicit constant dependencies (no hidden h-dependent constants)
- E_h1_l2 [open, p1] S_h1 -> S_l2: 由 H1 稳定性与对偶论证得 L2 高阶收敛
  - next: 证明 duality/L2 estimate（或等价稳定性）；声明所需正则性与边界兼容性
  - acceptance: L2 order estimate; explicit regularity/boundary compatibility for duality
- E_h1_leaf [open, p1] S_h1 -> L_H1: H1/energy 收敛根（宏观多边形 r=1/2）
  - next: 在显式 admissibility + h ≤ h0 的允许多边形网格族上闭合 r=1/2 root theorem
  - acceptance: H1 convergence root for r=1/2; explicit admissibility/quality and regularity hypotheses
- E_l2_leaf [open, p1] S_l2 -> L_L2: L2 收敛根（宏观多边形 r=1/2）
  - next: 闭合 r=1/2 L2 root theorem
  - acceptance: L2 convergence root for r=1/2; declared norms/orders and data compatibility
- E_mesh_consistency [open, p1] R_mesh -> S_consistency: 显式 admissibility/quality + h ≤ h0 网格假设进入宏观逼近与 consistency 界
  - next: 声明收敛所需几何质量假设（如 shape regularity 或有限质量参数）并证明其足以约束辅助三角化/宏观 P_r 逼近常数；不得静默加入形状限制
  - acceptance: explicit geometric quality assumptions for the admissible polygon family; h-independent approximation/consistency constants under those assumptions
- E_mesh_global [open, p1] R_mesh -> S_global_spd: 网格几何/admissibility 与装配保证宏观全局矩阵结构
  - next: 形式化显式 admissibility + h ≤ h0 的允许多边形网格族与 incidence/装配条件（任意有限边数；无固定胞形限制）；证明其保证全局矩阵结构与 mesh-uniform 常数
  - acceptance: admissible polygon mesh family formalized (arbitrary finite edge count; nonconvex/collinear/hanging allowed); mesh-to-assembly incidence and h ≤ h0 conditions sufficient for global SPD structure
- E_Rformat_flux [partial, p1] R_format -> S_flux: 从宏观格式定义提取通量一致性与误差表示（原始多边形为守恒中心）
  - next: 把辅助 RT 局部通量/散度恒等式经 T 接到宏观 cell balance sum_{σ⊂∂K} s_Kσ F_σ - ∫_K f = 0；证明辅助内部面成对抵消
  - acceptance: macro flux consistency interface; macro-cell balance and auxiliary internal-face cancellation identities
- E_Rformat_linear [partial, p1] R_format -> S_linear: 从宏观格式定义证明仿射/线性（及 r=2 多项式）保持与 exactness
  - next: 经压力基转移 T 把辅助三角形 RT/Piola reproduction/exactness 提升到宏观多边形；先锁定 r=1 二次压力通量精确这一数学不可达目标的处理（修订 spec 或改空间），不得把它算作通过
  - acceptance: macro-level affine/linear and r=2 polynomial exactness (r=2 numeric 24/24 pass; r=1 poly1 diagnostic 48/48 pass); r=1 quadratic-pressure flux exactness target is mathematically unattainable with macro P_1(K) pressure and is recorded RED; spec revision or space redesign required
- E_Rformat_local [partial, p1] R_format -> S_local: 从宏观格式定义提取最小局部重建/通量/能量对象（辅助三角化 RT_r + 宏观 P_r/T 转移）
  - next: 形式化宏观能量 1/2 c^T W c（辅助物理 RT 质量矩阵之和）、压力基转移 T 与 local flux/weak divergence；复用辅助参考胞资产，不引入稳定化或罚参数
  - acceptance: macro local energy/flux/divergence definitions; interface to auxiliary RT/Piola reference-cell assets; no scheme parameter introduced (P4)
- E_cellspd_global [partial, p1] S_cell_spd -> S_global_spd: 由局部/压力 Schur 结构与核常数做宏观全局装配 SPD
  - next: 从局部 W_ff/宏观 Schur 与核常数证明全局（约化）矩阵 SPD（或声明子空间）；对齐抽象 KKT/Schur 代数
  - acceptance: global assembled SPD on declared subspace; kernel/constant-pressure consistency
- E_flux_consistency [partial, p1] S_flux -> S_consistency: 宏观通量误差/残差进入 consistency bound
  - next: 从辅助/参考胞 residual 与宏观插值/投影证明 consistency bound；数值 E1 显示压力 O(h^{r+1})、通量 O(h^r)，原 r+1 通量目标红，解析阶须按空间选择重审并给显式常数
  - acceptance: macro-level analytic consistency bound with honest flux/pressure orders; no LP hypothesis required
- E_global_SPD_leaf [partial, p1] S_global_spd -> L_SPD: 宏观全局 SPD/核/唯一可解闭合
  - next: 在 MacroPressureSchur.lean 条件性 Schur 传递与有限谱诊断基础上，补实际 W_ff/B_f 的 mesh-uniform SPD 与边界/核精确性（含 pure-Neumann gauge）；区分抽象代数/有限诊断与宏观装配证据
  - acceptance: global SPD and unique solvability on declared subspace; kernel and boundary/gauge exactness
- E_linear_flux [partial, p1] S_linear -> S_flux: 线性/多项式保持推出宏观通量一致性与精确性
  - next: 从 exactness 入口证明线性/多项式复现推出宏观通量 consistency；数值 E1 阶只作证据，不作为定理
  - acceptance: linear/polynomial-preserving macro flux consistency; exactness-to-consistency link
- E_local_cellspd [partial, p1] S_local -> S_cell_spd: 由宏观局部能量导出单元/压力 Schur 对称 SPD 与核
  - next: MacroPressureSchur.lean 已证条件性传递（W SPD + B_fine 单射 + T 单射 ⇒ schur W (B_fine T) SPD/核）；下一步 discharge 实际辅助 RT 的 hW、hB、owner 满射与 detJ/h_K 几何前提，并接入边界/纯 Neumann gauge；不添加稳定化
  - acceptance: abstract macro pressure Schur SPD/kernel transfer proved under explicit hW/hB/hT (MacroPressureSchur.lean); actual W_ff/B_fine and geometry premises discharged or explicitly listed; no stabilization/penalty
- E_local_flux [partial, p1] S_local -> S_flux: 由局部重建导出宏观通量/弱散度与原始多边形平衡
  - next: 把 local flux balance、宏观原始多边形 balance 与 arbitrary-state incidence 恒等式接入统一 flux consistency
  - acceptance: macro-cell local flux/weak-divergence formulas; arbitrary-state incidence/balance identity
