# pf-rt-tri convergence spine (SM-VFVM-style) + separate quality obligations

## Quality obligations (not convergence prerequisites)

- `Q_P1b` [proved] P1b 实矩泛函与 DOF 链接
  - ReferenceRealMomentFunctional 等局部参考胞结果已证；仅局部层。
- `Q_B` [partial] 完整边界条件语义与全局边界行
  - boundary partition/RHS 局部资产已有；压力 trace/全局兼容/gauge 仍缺。
- `Q_L` [partial] 物理 Piola / 物理守恒桥
  - physical face moment/affine interpolation/L2 bridge 已有；全局物理桥未完成。
- `Q_P5` [partial] P5 全局物理桥/全矩共享面
  - depth1/2 local conservation/witness、first-level C 已有；全局物理收敛桥未完成。
- `Q_P4` [open] P4 零调优参数审计
  - spec 声明无调优参数；尚无专门 Lean no-tuning 全局审计。
- `Q_frozen_local` [partial] 冻结的局部 mask/witness 变体
  - 不再作为收敛 spine 前置；仅在需要时由质量义务单独引用。

## Roots

- `R_model` [assumption] 方程、数据、系数与正则性假设
  - Poisson/扩散精确解、统一椭圆系数、源项/边界数据；作为显式参数，尚未全局形式化。
- `R_mesh` [partial] 网格族与 shape regularity
  - reference/affine cell、depth1/2 dyadic incidence 已证；一般 h_n→0 网格族与 shape regularity 未完整定义。
- `R_format` [partial] 格式定义：局部能量/梯度/通量与装配
  - 当前已有参考胞 RT/interpolation/energy/质量/约束定义与 generic assembly；SM-VFVM 式 energy-first 格式定义仍需整理为最小 spine。

## Leaves

- `L_SPD` [partial] SPD / 唯一可解
  - acceptance: 全局装配矩阵 SPD（或声明子空间上 SPD）
  - acceptance: 核与边界条件精确
  - acceptance: unique KKT/离散解
- `L_H1` [open] H1/energy 一阶收敛
  - acceptance: h_n→0
  - acceptance: 无 LP 假设
  - acceptance: 显式 regularity/shape constants
  - acceptance: H1/energy error 达声明阶
- `L_L2` [open] L2 二阶/高阶收敛
  - acceptance: 对偶/稳定性论证
  - acceptance: L2 error 达声明阶
  - acceptance: 边界/数据兼容

## Links (highest priority first)

- E_coerc_error [open, p1] S_coercivity -> S_error: 强制性与误差方程共同给出稳定性估计
  - next: prove energy stability estimate
  - acceptance: energy stability estimate
- E_error_h1 [open, p1] S_error -> S_h1: 由误差方程与稳定性得到 H1/energy 阶
  - next: combine error equation, coercivity and consistency
  - acceptance: H1/energy declared order
- E_global_coerc [open, p1] S_global_spd -> S_coercivity: 从全局 SPD/核常数推出离散 Poincaré/强制性
  - next: prove discrete Poincaré/coercivity with h-independent constant
  - acceptance: h-independent coercivity
- E_h1_l2 [open, p1] S_h1 -> S_l2: 由 H1 稳定性与对偶论证得 L2 二阶
  - next: prove duality/L2 estimate
  - acceptance: L2 order estimate
- E_h1_leaf [open, p1] S_h1 -> L_H1: H1/energy 一阶收敛根
  - next: close root theorem on h_n→0 mesh family
  - acceptance: H1 convergence root
- E_l2_leaf [open, p1] S_l2 -> L_L2: L2 高阶收敛根
  - next: close L2 root theorem
  - acceptance: L2 convergence root
- E_Rformat_flux [partial, p1] R_format -> S_flux: 从格式定义提取通量一致性与误差表示
  - next: 把 exact local flux/divergence 公式接到通量 consistency 接口
  - acceptance: flux consistency interface
- E_Rformat_linear [partial, p1] R_format -> S_linear: 从格式定义证明仿射/线性保持
  - next: 整理 RT/P reproduction 与 affine Piola 的 exactness 入口
  - acceptance: affine/linear exactness 定理
- E_Rformat_local [partial, p1] R_format -> S_local: 从格式定义提取最小局部重建/通量/能量对象
  - next: 把 SM-VFVM energy→flux→Hessian 路径与现有参考胞资产对齐
  - acceptance: 明确局部 energy/flux/Hessian 定义; 与现有 RT/P 资产接口
- E_cellspd_global [partial, p1] S_cell_spd -> S_global_spd: 由单元 Hessian 与核常数做全局装配 SPD
  - next: 从局部 Hessian/kernel 证明全局矩阵 SPD（或声明子空间）
  - acceptance: global assembled SPD
- E_consistency_error [partial, p1] S_consistency -> S_error: consistency/插值误差进入 error equation
  - next: 组装 concrete global error equation with residual
  - acceptance: global error equation
- E_flux_consistency [partial, p1] S_flux -> S_consistency: 通量误差/残差进入 consistency bound
  - next: 从 local residual 与 interpolation/projection 证明 O(h^k) consistency bound
  - acceptance: analytic consistency bound
- E_global_SPD_leaf [partial, p1] S_global_spd -> L_SPD: 全局 SPD/核/唯一可解闭合
  - next: 补 mesh-uniform SPD 与边界/核精确性
  - acceptance: global SPD and unique solvability
- E_linear_flux [partial, p1] S_linear -> S_flux: 线性保持推出通量的一致性/精确性
  - next: prove linear-preserving flux exactness from exactness endpoint
  - acceptance: linear-preserving flux consistency
- E_local_cellspd [partial, p1] S_local -> S_cell_spd: 由局部能量导出单元 Hessian 对称/SPD
  - next: 统一 mass/Hessian SPD 与核常数接口
  - acceptance: cell Hessian SPD and kernel statement
- E_local_flux [partial, p1] S_local -> S_flux: 由局部重建导出 flux/weak divergence
  - next: 把 local flux balance 与 RT-span residual vanishing 接入统一 flux consistency
  - acceptance: local flux/w divergence formulas
- E_mesh_global [partial, p1] R_mesh -> S_global_spd: 网格几何/装配保证全局矩阵结构
  - next: 定义 h_n→0 网格族与装配条件
  - acceptance: mesh-family assembly assumptions
