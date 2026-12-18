# 代理交接（energy-format 新主线，2026-12-16 更新）

> 进门顺序：`AGENTS.md` → 本文 → `docs/energy-format-workflow.md` → `README.md` §1。
> 旧主线交接见 `docs/archive/agent-handoff-2026-12-14.md`（G1–G4，已封存）。

## 0. 2026-12-16 最新状态（当前从这里开始）

### 0.1 方向与标准（用户最新澄清）

- **cell moments 非必选**：任何真实高阶解自由度/机制均可（cell/face/edge/flux/trace moments、
  RT/MFD/HHO 未知量、高阶重构等）；D0 不再绑定 cell moments。
- **P4 零调优参数硬红线**：不得有罚参数、稳定化幅度、经验权重/阈值；除非给出可证明的闭式
  最优/几何估计（默认不用）。
- **核心目标**：声明的局部守恒口径（cell-centered 单值面通量或 dual-cell/vertex-centered
  平衡）、SPD/核与有解易解、实际误差估计。
- **LP 是充分性工具而非硬前提**：Lean 中优先直接由实际离散定义证明稳定性+逼近性+
  一致性/误差方程 ⇒ 收敛阶，不以 LP 为假设。

### 0.2 Lean 树已物理隔离（2026-12-16）

- 旧 67 模块 LS+SIPG 罚参数树（含 `EndToEnd*`/`EnergyEndToEnd` 与
  `ηs/η0/hbig/hηle/hηmin/C_grad`）已移到 `archive/lean-penalty-sipg/`（含旧 theorem-tree/
  assumption-ledger 快照），冻结、不构建、不能作为当前证明。
- 旧 `CMath/` 已移到 `archive/lean-legacy/`。
- 当前 `HOFVM/` 有 19 个经依赖清洗的参数自由模块（16 个通用模块 + 3 个 PFRTTri P0/P1 模块；抽象 Strang/强制模板、
  boundary telescoping、EnergyGram、moment/recovery/reconstruction 代数、
  Taylor/Bramble–Hilbert、Gauss 求积）；`HOFVM/README.md` 明确范围；`lake build HOFVM`
  已成功，报告定理的 `#print axioms` 仅标准三公理。
- 当前**尚无具体新格式的 Lean 收敛根定理**；`docs/theorem-tree.md` 与
  `docs/assumption-ledger.md` 已改写成当前参数自由树，旧快照在 archive。

### 0.3 新候选 `pf-rt-tri`（2026-12-16，数值通道）

- 规格：`research/energy/candidates/pf-rt-tri/spec.md`，镜像
  `probe/energy/pf-rt-tri/spec.md`，SHA-256
  `056d7308b43732d6d3a9e1fc0e3acb49ded7710a6f52f64dfecdba99574a544b`。
- 定义：无参数混合 RT/FVE 互补能量——共享 `RT_r` 面通量矩、胞压力 `P_r` 矩、硬约束
  `(div q, χ)_K=(f,χ)_K`、规范 `W_K=∫_K Λ^{-1} φ_i·φ_j`；无罚/稳定化/权重参数。
- 声明域：仿射三角形（合同 `triangular` 与 `kershaw`/`sine` 的对角三角化），5 层，
  C1/C2/C3，r=1/2，四种边界（含非齐次数据与 pure-Neumann gauge）。
- 证据：E0 精确 patch（通量复现 ~1e-14，r=2 压力 ~1e-15，守恒 ≤2.3e-13，KKT 对称 0，
  任意 DOF 平衡恒等式 ~7e-15）；小 patch SPD/核（Dirichlet/mixed 正定，Neumann 恰一零模，
  gauge ~2e-16）；5 层 E1：r=1 末段 ~2.00，r=2 末段 ~3.00，含 nonhomogeneous
  Neumann/mixed 与 C3 光滑变系数；稀疏直接求解残差 1.42e-13；4 个 adapter 测试 + 既有 32
  个 = **36 py tests 全绿**（加入 `pf-rt-quad` 回归后共 **39 tests 全绿**）。
- 结论：`schemeStatus=usable-in-scope`，`targetStatus=limited`；无一般非仿射四边形/
  多边形、无误差定理（E1 only）、无网格一致条件数证明、无物理 Lean 桥、新颖性不主张；
  能量配对是混合互补 `Wq=Bu`，不是 `face_flux=dE/dy`。
- 产物：`probe/energy/pf-rt-tri/{report.md,results.json,verdict-num.json,probe.log}`；
  实现 `py/fvm_research/adapters/pf_rt_tri.py`；测试 `py/tests/test_pf_rt_tri.py`；
  候选摘要 `research/energy/candidates/pf-rt-tri/README.md`。

### 0.4 当前唯一下一步

在干净的参数自由 Lean 树中，针对 `pf-rt-tri`（或后续扩展）**接入实际 RT_r/Piola/面矩自由度、
胞压力空间、装配/边界**，并直接证明：
1. 实际离散稳定性（混合 inf–sup 或等价 Brezzi 条件/常数核），常数与 h 无关但需证明或
   作为明确待 discharge binder；
2. 实际逼近性/一致性（各向异性/变系数按声明正则性）；
3. 直接推出 r=1 二阶、r=2 三阶（或声明的）误差定理，**不以 LP 为假设**；
4. 同时扩展数值到一般非仿射四边形/多边形并验证（如可行），再做独立审查与发布。

### 0.5 通用契约已升级 v2（2026-12-16）

`hofvm-problem-contract-v2` 已锁定：`research/energy/problem-contract.md` +
`py/fvm_research/contract.py`，manifest SHA-256
`60dc3d59df036faf8705c8695d02f74d63ff2273c36d05dadddaf09c28f6fe56`。
v1→v2 只更新 D0/P4/LP/守恒口径文字（cell moments 可选、零调参、LP 非硬前提、声明的
cell-centered 或 dual-cell 守恒）；PDE/网格/制造解/边界/系数类/阶数公式不变。
旧 v1 记录保留其历史 manifest 语义；新运行记录 v2。

### 0.6 Lean 学习与 P0 首步（2026-12-16）

- 已逐模块阅读当前 19 个 Lean 模块的定理/定义/假设，学习笔记：
  `research/lean/paramfree-tree-assumptions-study-2026-12-16.md`。
  结论：当前树只有通用代数/分析工具；没有网格/积分/RT/Piola/边界或离散 inf–sup；
  `EnergyInfSup` 的单空间标量模板不直接匹配两变量混合鞍点；`RecoverySpectral` 是 LS 恢复，
  不是 RT 稳定性；`BoundaryFace/GlobalConsistency` 仅标量面/平均模型；`GaussQuadrature`
  仅 1D 3 点；Taylor/Bramble–Hilbert 可复用但需 RT/压力投影的专门逼近引理。
- 首个 Lean 文件已加入：`HOFVM/PFRTTri/KktAlgebra.lean`（P0 代数核心）：
  定义 `QuadPosDef`，在显式假设 `W` 对称正定、`B.mulVec` 单射下证明
  `schur W B = Bᵀ W⁻¹ B` 对称正定，KKT 映射核为零并单射；直接编译通过，`#print axioms`
  仅标准三公理；`lake build HOFVM` 成功；`lean_verify.py mutate` 对
  `QuadPosDef (schur W B)` 结论的破坏变异已 KILLED（红）。**`W` 正定与 `B` 列满秩
  尚未 discharge**，本文件不是收敛根定理。
- 下一步：P1 参考三角形 `RT_1` 局部代数（8 维基、面矩/内部矩 unisolvence、
  `div RT_1 = P_1`、局部 W 对称 PD），再向仿射三角形网格/边界装配和误差分析推进。

### 0.7 一般多边形扩展可行性审计（2026-12-16，E0）

- 子代理 `polygon-general-audit` 已完成独立审计（未改现有代码/账本）；产物：
  `research/lean/polygon-feasibility-audit-2026-12-16.md`、
  `probe/energy/pf-rt-polygon/`（probe.py/results.json/report.md/probe.log）。
- 当前 `pf-rt-tri` 的 adapter 有边数门禁 `len(cell)==3`；仿射四边形、非仿射四边形、
  凸五边形 patch 均抛 `ValueError`，合同 `kershaw`/`sine` 只是先被对角三角化。
- **E0 容量障碍**：若沿用多项式 `V_r=(P_r)^2+xH_r` 和每边 `deg≤r` 法向矩，
  `dim V_r=(r+1)(r+3)`，必须 `n_e≤r+3`；五边形 r=1 面矩秩 8<10，六边形 r=1/r=2
  秩 8<12、15<18；`div` 像仍满射（rank=dim P_r），所以障碍是面矩容量。
- **MFD 路线**：五/六边形 r=1 的 DOF/DIV/N/R 精确代数闭合，但局部度量
  `M_E=M_0+μ_E(I-...)` 有自由 `μ_E`；`μ=tr(M_0)` 与 `μ=2tr(M_0)` 都 SPD、同满足
  `M N=R` 但矩阵不同。故 MFD 与 P4 空参数 registry 直接冲突；必须锁定一个规则并
  另证网格无关谱界，不能把 MFD 当现成无参数答案。
- **三角化后处理**不是一般多边形胞格式：D0 变成三角胞矩、P1 只到多边形零阶总平衡、
  P4 有剖分选择非 canonical、高阶是三角网格高阶；不能据此声称原多边形覆盖。
- 下一步最小实验（尚未做）：2-cell 精确有理多边形 patch，锁定 `μ=tr(M_0)` 做 MFD
  r=1 装配，检查通量/压力复现、四边界与 pure-Neumann gauge，并比较 `μ` vs `2μ`
  精确解差异。真四边形扩展由 `polygon-quad-test` 完成，见 §0.8。

### 0.8 真四边形扩展 `pf-rt-quad` 数值完成（2026-12-16）

- 子代理 `polygon-quad-test` 完成真正非仿射四边形（`kershaw`/`sine` 真四边形，**无对角三角化**）
  扩展：`py/fvm_research/adapters/pf_rt_quad.py` 新增；规格
  `probe/energy/pf-rt-quad/spec.md`（sha256 `b48b1d08…870a`）；摘要
  `research/energy/candidates/pf-rt-quad/README.md`；报告 `probe/energy/pf-rt-quad/report.md`。
- 方法：张量积 `RT_r(Q)=Q_{r+1,r}×Q_{r,r+1}`、压力 `Q_r=Q_{r,r}`、bilinear map +
  contravariant Piola、`W_K=∫Λ⁻¹φ_i·φ_j`、硬 div match；固定张量 Gauss `n=2r+8`
  （仅 r 的函数）；无 penalty/stabilization/weight 参数；完整四边界与 pure-Neumann gauge。
- 结果：E0 精确 flux 复现全通过（≤`1.38e-11`；r=2 压力 ≤`4.97e-13`）；守恒/KKT 对称/
  任意 DOF 平衡恒等式通过；局部 W SPD（min eig ≥`1.36e-2`）；Dirichlet/mixed 约化正定；
  pure Neumann 恰 1 零模、gauge `~3e-16`/`2e-13`；5 层真四边形收敛 r=1 拟合
  `2.001–2.012`、r=2 `3.000–3.016`（kershaw/sine、全四边界、C3 smooth_var）；求积差
  ≤`5.44e-14`；最大 KKT 残差 `8.71e-13`；39 py tests 全绿。
- 限制：仅直线边凸四边形（无一般多边形/曲边/3D/C4）；非仿射积分含 `1/detJ` 为有理函数，
  固定高阶 Gauss 非精确；无误差/inf-sup/网格一致条件数定理、无物理 Lean 桥；新颖性不主张
  （标准张量积 RT/Piola 混合法）；能量配对仍不是 `face_flux=dE/dy`。

### 0.9a Goal Round 2 进展：P1a 参考 RT_1 局部代数（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT1.lean` 并接入 `HOFVM.lean`：
  - 定义参考三角形 `RT_1=(P_1)^2+xH_1` 的 8 维缩放单项式基（`xH_1` 方向用 `C(1/3)` 归一化）；
  - 定义向量多项式除 `divRT1`、系数到场的线性映射 `basisLin`、其散度 `divBasisLin`；
  - 证明 `div_basisRT1`（8 个基向量的显式散度）；
  - 证明 `div_surjective_on_P1`：对任意 `a+bξ₀+cξ₁` 给出 `RT_1` 基系数原像；
  - 直接编译通过；P1a 定理 `#print axioms` 仅标准三公理。
- 仍未完成 P1 剩余义务：
  - 面矩/内部矩 8×8 DOF 矩阵及其 unisolvence；
  - 常系数局部 `W_K` 对称正定证明。
- 下一步：在 `HOFVM/PFRTTri/ReferenceRT1.lean` 或新文件中定义参考面/胞矩泛函、DOF 矩阵并证明可逆；然后证明 `W` SPD。

### 0.9b Goal Round 3 进展：P1b DOF 矩阵可逆（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT1DOF.lean` 并接入 `HOFVM.lean`：
  - `dofMatrix : Matrix (Fin 8) (Fin 8) ℚ`：标准参考面矩（3 边×2 Legendre 模态）+ 内部 `∫q_x,∫q_y` 的精确有理矩阵；
  - `dofLeftInverse`：显式有理左逆；
  - `dofLeftInverse_mul : dofLeftInverse * dofMatrix = 1`：用 `ext` + `simp` + `norm_num` 证明（**不用 `native_decide`**，避免自定义 axiom）；
  - `dofMatrix_mulVec_injective`、`dofMatrix_isUnit`；
  - 编译通过，`#print axioms` 仅标准三公理。
- **仍需补的文件内缺口**：把“面/内部矩泛函”从符号积分公式明确定义，并证明它们作用于 `basisRT1` 得到的矩阵正是 `dofMatrix`；目前文件把矩阵项作为“由精确参考矩计算”的显式常量，不能把这部分说成已完成的积分链接。
- 下一步：完成上述泛函链接，然后证明参考 `W_K`（Λ=I 或常系数）对称正定。

### 0.9b2 Goal Round 4 进展：参考 `RT_1` 质量矩阵 SPD（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT1Mass.lean` 并接入 `HOFVM.lean`：
  - `massMatrixRT1`：参考三角形 `RT_1` 在 `Λ=I` 下的显式 8×8 质量矩阵；
  - 显式有理 `massL`、`massLinv`、`massD` 与 `mass_decomp : massMatrixRT1 = massL * diag massD * massLᵀ`；
  - `massMatrixRT1_quadPosDef : QuadPosDef massMatrixRT1`（对称正定，利用 `Lᵀ` 单射与正对角和平方和）；
  - 直接编译通过，`#print axioms` 仅标准三公理。
- 仍待：从符号面/内部矩泛函到 `dofMatrix`/`massMatrixRT1` 的积分定义链接；
  一般常系数/变系数 `W_K` 的 SPD/求积证明；P2–P5。

### 0.9b3 Goal Round 5 进展：参考积分泛函第一层（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT1Integrals.lean` 并接入 `HOFVM.lean`：
  - `monomialIntegral : (Fin 2 →₀ ℕ) → ℚ`，`a! b! / (a+b+2)!`；
  - `triIntegral : R2Poly → ℚ`（按 `p.support` 线性延拓）；
  - `triIntegral_monomial`：`triIntegral (monomial s c) = c * monomialIntegral s`；
  - 直接编译通过，`#print axioms` 仅标准三公理。
- 仍待：把 `basisRT1` 分量改写为显式 `monomial`；定义边/面矩泛函并证明
  `dofMatrix`、`massMatrixRT1` 与符号积分逐项一致；一般常系数/变系数 `W` 与 P2–P5。

### 0.9b4 Goal Round 6 进展：P1b 符号积分/矩阵链接完成（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT1Integrals.lean`：
  - `polyMoment` 改为按 `p.coeff.sum` 定义，并证明 `polyMoment_monomial`、`polyMoment_add`、`polyMoment_one`、`polyMoment_zero`；
  - 定义三边法向矩权重（bottom/diag/left，含 Legendre 模态）与内部 `∫q_x,∫q_y`；
  - 定义 `dofMatrixMoments`、`massMatrixMoments`；
  - 8 个 `basisRT1` 分量的显式 monomial 表示；
  - 证明 `dofMatrixMoments_eq_dofMatrix` 与 `massMatrixMoments_eq_massMatrixRT1`；
  - 直接编译通过，`#print axioms` 仅标准三公理。
- **证据边界**：`triIntegral` 是符号精确积分（按系数 + 单项式公式定义）；
  与 Mathlib `MeasureTheory`/Lebesgue 积分的同一性尚未形式化；这一步也不是
  仿射 Piola、一般常系数/变系数 `W_K` 或收敛定理。
- 下一步：证明参考积分与 Mathlib 测度积分的同一性；再做仿射三角形
  Piola/一般 `Λ` 的 `W_K`、全局装配、边界/gauge、P2–P5。

### 0.9b5 Goal Round 7 进展：参考 DOF 线性与 unisolvence（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT1Integrals.lean`：
  - `polyMoment_smul`（证明时需分 `a=0`，并用 `Finsupp.support_smul_eq` 处理标量乘的支撑）；
  - `referenceMomentRow_add`、`referenceMomentRow_smul`；
  - `referenceMomentRow_basisLin`：实际符号参考矩 `referenceMomentRow i (basisLin c)` 等于 `(dofMatrixMoments.mulVec c) i`；
  - `referenceMomentFun_injective`：标准参考面/胞矩泛函在 `RT_1` 系数向量上单射；
  - 标准三公理。
- 这一步把“矩阵可逆”接到了“实际符号矩泛函单射”；与 `dofMatrixMoments_eq_dofMatrix` 和 `dofMatrix_isUnit` 形成闭合参考代数链。
- 仍待：Mathlib 测度积分同一性、仿射 Piola/一般 `Λ` 的 `W_K` SPD、全局装配/边界/gauge、P2–P5。

### 0.9b6 Goal Round 8 进展：标量二次单项式质量矩阵 SPD（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceMonomialMass.lean` 并接入 `HOFVM.lean`：
  - `monomialMassMatrix`：`{1,x,y,x²,xy,y²}` 的显式 6×6 参考质量矩阵；
  - 有理 `monoScalarL`、`monoScalarLinv`、`monoScalarD` 分解；
  - `monomialMassMatrix_quadPosDef`（Sylvester/`L D Lᵀ` 证书）；
  - 标准三公理，`lake build HOFVM` 成功。
- 用途：为下一步一般常系数 `Λ`/仿射 Piola 的向量能量正定性提供标量 Gram 积木；
  目前尚未把它接到实际 `W_K` 或全局装配。

### 0.9b7 Goal Round 9 进展：实标量矩矩阵与 SPD 证书链接（2026-12-16）

- 新增 `HOFVM/PFRTTri/ScalarMonomialEnergy.lean` 并接入 `HOFVM.lean`：
  - `R2PolyR` 上的六标量单项式 `{1,x,y,x²,xy,y²}`；
  - 实符号矩 `monomialIntegralR`、`polyMomentR`、`triIntegralR`；
  - 证明 `scalarMomentMatrix_eq_monomialMassMatrix`；
  - 证明 `scalarMomentMatrix_quadPosDef`（由显式 `L D Lᵀ` 证书转移）；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：标量平方展开 `triIntegralR (p*p)=dᵀGd`、一般常系数向量 `W_K` 的 SPD、
  仿射 Piola、测度积分同一性和全局装配/边界/gauge/P2–P5。

### 0.9b8 Goal Round 10 进展：标量平方正性（2026-12-16）

- 在 `HOFVM/PFRTTri/ScalarMonomialEnergy.lean` 中新增：
  - `polyMomentR_add`、`polyMomentR_smul`、`polyMomentRLinear`；
  - `scalarPoly d = ∑ d_i m_i` 与 `scalarPoly_mul`；
  - `triIntegralR_scalarPoly_mul`、`triIntegralR_scalarPoly_sq`（`dᵀ G d`）；
  - `triIntegralR_scalarPoly_sq_pos`：非零系数向量 `d` 的标量平方积分严格为正；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：将标量平方正性组装成一般常系数 2×2 SPD 张量的向量能量 SPD、
  仿射 Piola、测度积分同一性、全局装配与 P2–P5。

### 0.9b9 Goal Round 11 进展：参考 RT_1 常张量向量能量 SPD（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceTensorEnergy.lean` 并接入 `HOFVM.lean`：
  - 将 8 维 `RT_1` 系数向量映射到 `x/y` 分量的六个标量单项式系数
    `rt1D0/rt1D1`，并给出显式左逆 `rt1CoeffOfD`；
  - 定义参考积分诱导的标量双线性形式 `scalarBilin`；
  - 定义常张量能量 `rt1Energy a b c v = a∫q_x² + 2b∫q_x q_y + c∫q_y²`；
  - 证明配平方 `rt1Energy_completeSquare`；
  - 证明 `rt1Energy_pos`：当 `a>0`、`a*c-b²>0` 时，对任意非零系数向量能量严格正；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是**参考胞、常系数对称张量**的二次型正性；尚未做仿射 Piola、
  一般变系数、Mathlib 测度积分同一性、全局矩阵 SPD/边界/gauge，也不是收敛定理。

### 0.9b10 Goal Round 12 进展：仿射 Piola 常张量拉回能量（2026-12-16）

- 新增 `HOFVM/PFRTTri/AffinePiolaEnergy.lean` 并接入 `HOFVM.lean`：
  - `affinePiolaM J LamInv = Jᵀ * LamInv * J`；
  - `posDef_fin2_entries`：实对称 SPD 2×2 矩阵的对角元/行列式正性；
  - `affinePiolaM_pos`：`0 < J.det` 与 `LamInv.PosDef` ⇒ `M.PosDef`；
  - `affinePiolaEnergy J LamInv v = (1/J.det) * rt1Energy (M₀₀) (M₀₁) (M₁₁) v`；
  - `affinePiolaEnergy_pos`：非零参考系数上拉回能量严格正；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是**仿射 Piola 的代数拉回**步骤；尚未证明与 Mathlib 测度积分/2D
  换元公式的同一性，也未做一般变系数、全局装配、边界/gauge 或 P3–P5。

### 0.9b11 Goal Round 13 进展：参考约束矩阵 B 列满秩（2026-12-16）

- 新增 `HOFVM/PFRTTri/LocalConstraintRT1.lean` 并接入 `HOFVM.lean`：
  - `divergenceMatrixRT1`：`P_1` 基 `(1,x,y)` 下的 3×8 散度矩阵；
  - `constraintMatrixRT1 = divergenceMatrixRT1ᵀ`（8×3 混合约束 B）；
  - `constraintMatrixRT1_mulVec_injective`：B 列满秩；
  - `constraintMatrixRT1_schur_quadPosDef` 与 `constraintMatrixRT1_kktMap_injective`：
    对任意 SPD `W` 的 Schur SPD/KKT 单射推论；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：从 `rt1Energy` 构造实际参考质量矩阵 `W` 并证明其 `QuadPosDef`；
  接入仿射 Piola/一般 Λ、全局装配、边界/gauge 与 P3–P5。

### 0.9b12 Goal Round 14 进展：实际参考质量矩阵 W 与局部 KKT 闭合（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceTensorEnergy.lean`：
  - 定义标准系数基 `rt1BasisVec`、`rt1MassMatrix a b c`；
  - 证明 `rt1MassMatrix_dotProduct`：`v ⬝ᵥ (W *ᵥ v) = rt1Energy a b c v`；
  - 证明 `rt1MassMatrix_quadPosDef`：`a>0, ac-b²>0` ⇒ 实际 `W` 对称正定。
- 扩展 `HOFVM/PFRTTri/LocalConstraintRT1.lean`：
  - 将实际 `rt1MassMatrix` 接入 P0 结果；
  - `referenceRT1_schur_quadPosDef`：实际参考 `B` 与 `W` 的 Schur 补 SPD；
  - `referenceRT1_kktMap_injective`：参考胞常张量实际混合 KKT 单射；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：仿射 Piola 下的物理 `W` 矩阵（不仅是二次型拉回）、一般变系数、
  测度换元同一性、全局装配、Dirichlet/Neumann/mixed/gauge 与 P3–P5。

### 0.9b13 Goal Round 15 进展：仿射 Piola 物理质量矩阵 SPD（2026-12-16）

- 扩展 `HOFVM/PFRTTri/AffinePiolaEnergy.lean`：
  - `quadPosDef_smul`：正数标量乘 SPD 矩阵仍 SPD；
  - 定义 `affinePiolaMassMatrix J LamInv = (1/J.det) • rt1MassMatrix (M00)(M01)(M11)`；
  - 证明 `affinePiolaMassMatrix_quadPosDef`：`0<J.det`、`LamInv` SPD 时，物理局部质量矩阵 SPD；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是物理局部质量矩阵的代数拉回/显式矩阵定理；尚未证明其与
  Mathlib 测度积分换元的同一性，也未做一般变系数、全局装配与 P3–P5。

### 0.9b14 Goal Round 16 进展：参考局部通量平衡（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceConservation.lean` 并接入 `HOFVM.lean`：
  - `totalFaceFlux`：三边常数法向矩之和；
  - `divergenceIntegral = triIntegral (divRT1 q)`；
  - `basis_local_flux_balance` 与 `local_flux_balance`：
    任意参考 `RT_1` 系数向量的总外边通量等于其散度积分；
  - `faceMoment`/`totalFaceFlux`/`divergenceIntegral` 的线性引理；
  - 标准三公理，`lake build HOFVM` 成功。
- 这是**单胞参考局部守恒**；共享面反号抵消、全局装配、Dirichlet/Neumann/mixed/gauge
  仍未形式化。

### 0.9b15 Goal Round 17 进展：双胞全局守恒（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceConservation.lean`：
  - 新增 `triIntegral` 的线性/常数/线性多项式引理；
  - `two_cell_global_flux_balance`：当共享面（edge 1）两边矩反号抵消时，
    两胞局部平衡求和给出全局散度平衡；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是**抽象双胞守恒**，尚未构造实际网格 incidence、物理 Piola 面矩、
  全局装配矩阵或 Dirichlet/Neumann/mixed/gauge 条件。

### 0.9b16 Goal Round 18 进展：参考 RT_1 的 P1 向量复现（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceReproduction.lean` 并接入 `HOFVM.lean`：
  - `referenceP1Vector a b c d e f`：显式线性分量向量场；
  - `referenceP1Coeff`：对应 `RT_1` 系数；
  - `referenceP1Vector_reproduced` 与 `referenceP1_mem_RT1`：
    `(P_1)^2` 向量场包含于参考 `RT_1` 张成；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是**局部参考胞的向量 `P_1` 复现**，不是 P3 误差阶、物理 Piola 后
  复现或全局收敛定理；压力/通量误差分析仍未开始。

### 0.9b17 Goal Round 19 进展：参考局部 KKT 双射/可解（2026-12-16）

- 扩展 `HOFVM/PFRTTri/LocalConstraintRT1.lean`：
  - `referenceKKTLinear`：参考局部混合 KKT 的线性映射；
  - `referenceRT1_kktMap_bijective`：当 `a>0, ac-b²>0` 时，实际参考质量矩阵
    `rt1MassMatrix a b c` 与参考约束矩阵 `constraintMatrixRT1` 的局部 KKT
    映射是有限维双射（单射 + 满射），即任意局部 RHS 存在唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：全局装配/共享面 DOF、物理 Piola 后的局部约束、Dirichlet/Neumann/mixed、
  pure-Neumann gauge、一般变系数、测度积分与 P3–P5。

### 0.9b18 Goal Round 20 进展：参考散度矩阵与解析散度对齐（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceDivergenceCompatibility.lean` 并接入 `HOFVM.lean`：
  - `divergenceMatrixRT1_apply`：对任意基指标，将 `divRT1 (basisRT1 j)`
    实化后等于
    `C (B₀ⱼ) + C (B₁ⱼ) * X₀ + C (B₂ⱼ) * X₁`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：参考胞的微分兼容（解析散度与显式散度矩阵一致）已证；
  物理 Piola 散度、全局装配、边界/gauge、一般变系数和 P3–P5 仍未完成。

### 0.9b19 Goal Round 21 进展：参考基单射与唯一 P1 复现（2026-12-16）

- 在 `ReferenceRT1Integrals.lean` 中新增 `basisLin_injective`：参考 `RT_1`
  系数到向量多项式的映射单射（由参考矩单射 + DOF 矩阵链接推出）。
- 在 `ReferenceReproduction.lean` 中新增 `referenceP1_flux_unique`：
  每个线性分量向量场在参考 `RT_1` 中有唯一系数表示。
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：压力/通量误差估计、物理 Piola 复现、全局装配、边界/gauge 与 P3–P5。

### 0.9b20 Goal Round 22 进展：双胞混合 KKT 装配测试（2026-12-16）

- 新增 `HOFVM/PFRTTri/TwoCellKKT.lean` 并接入 `HOFVM.lean`：
  - `sharedMomentRow`：`dofMatrix` 的第 2 行（对角边 `L₀` 矩）的实向量；
  - `TwoCellState` 与 `twoCellKKT`：两个参考 `RT_1` 胞 + 一个共享面标量矩的
    23 维 KKT 系统；
  - `twoCellKKT_eq_zero`：当 `a>0, ac-b²>0` 时，齐次双胞 KKT 残差只有零解；
  - 证明使用了实际 `rt1MassMatrix` SPD、`constraintMatrixRT1` 列满秩、
    共享面行的坐标 0 检测，以及共享面约束的能量抵消；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是**一个共享标量面矩的双胞代数装配测试**；尚未处理每个共享面的
  全部 `r+1` 个矩、实际网格 incidence、物理 Piola、Dirichlet/Neumann/mixed/gauge。

### 0.9b21 Goal Round 23 进展：双胞完整 r=1 面矩 KKT（2026-12-16）

- 扩展 `HOFVM/PFRTTri/TwoCellKKT.lean`：
  - `sharedMomentRows : Fin 2 → Fin 8 → ℝ`：对角边 `L_0,L_1` 两行参考矩；
  - `TwoCellStateFull`、`twoCellKKTFull`：含两个共享面矩乘子的双胞 KKT；
  - `twoCellKKTFull_eq_zero`：`a>0, ac-b²>0` 时齐次双胞 KKT 残差只有零解；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：参考双胞、完整 r=1 共享面矩的代数 KKT 测试；真实网格 incidence、
  物理 Piola、边界/gauge、一般变系数与 P3–P5 仍待完成。

### 0.9b22 Goal Round 24 进展：纯 Neumann 规范增广代数（2026-12-16）

- 新增 `HOFVM/PFRTTri/GaugeAlgebra.lean` 并接入 `HOFVM.lean`：
  - `gaugeAugmentedKKT`：在 KKT 残差上增加规范行 `g ⬝ u`；
  - `gaugeAugmentedKKT_eq_zero`：若 `W` SPD、`ker B = span{1_m}` 且
    `g ⬝ 1_m ≠ 0`，则规范增广齐次 KKT 只有零解；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是**抽象 gauge 代数**；尚未证明实际全局约束矩阵 `B` 的核为常数
  压力线，也未做 Dirichlet/mixed 的具体边界装配与右端兼容性。

### 0.9b23 Goal Round 25 进展：仿射物理局部 KKT 可解性（2026-12-16）

- 新增 `HOFVM/PFRTTri/AffinePiolaKKT.lean` 并接入 `HOFVM.lean`：
  - `affinePiolaKKTLinear`：物理局部质量矩阵 `affinePiolaMassMatrix` 与参考
    约束矩阵的 KKT 线性映射；
  - `affinePiolaKKT_bijective`：`0<J.det`、`LamInv` SPD 时，该局部 KKT
    映射是双射，任意局部 RHS 有唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：物理局部质量矩阵的 KKT 可解性已证；约束矩阵仍用参考 `B`，
  尚未形式化 Piola 后的压力基/散度约束变换、测度换元、全局装配、边界/gauge
  或 P3–P5。

### 0.9b24 Goal Round 26 进展：Lean 验证状态汇总（2026-12-16）

- 新增 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`，
  汇总当前 r=1 参考/局部/双胞 Lean 定理和新旧模块，并逐项列出 P2–P5 未闭合义务；
- 不改任何 Lean 定义/定理；保持 `lake build HOFVM` 9080 jobs 成功状态。
- 仍待：测度积分、实际网格全局装配、一般变系数、边界/gauge 实例、r=2、
  P3 误差/P4 收敛/P5 物理桥。

### 0.9b25 Goal Round 27 进展：线性场复现的散度兼容与压力复现（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceReproduction.lean`：
  - `referenceP1Vector_div`：复现的线性向量场 `(a+bx+cy, d+ex+fy)`
    的散度等于 `C (b+f)`；
  - `referenceP1Pressure_reproduced`：任何 `P_1` 压力可写成某 `RT_1`
    通量的散度（显式转述/复用 `div_surjective_on_P1`）；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：P3 误差阶、Piola 后物理复现、全局装配/边界/gauge 与 P4/P5。

### 0.9b26 Goal Round 28 进展：双胞乘积通量能量正定（2026-12-16）

- 在 `HOFVM/PFRTTri/TwoCellKKT.lean` 中新增 `twoCellEnergy_pos`：
  对两个参考胞的实际常张量质量矩阵 `rt1MassMatrix a b c`，若
  `a>0, ac-b²>0` 且 `(v0,v1)≠(0,0)`，则乘积胞通量能量
  `v0ᵀ W v0 + v1ᵀ W v1 > 0`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：实际网格共享面 DOF 装配、物理 Piola 约束/压力变换、Dirichlet/
  Neumann/mixed/pure-Neumann 边界、一般变系数与 P3–P5。

### 0.9b27 Goal Round 29 进展：双胞完整 KKT 单射（2026-12-16）

- 扩展 `HOFVM/PFRTTri/TwoCellKKT.lean`：
  - 为 `TwoCellStateFull` 定义加法/零/数乘运算及分量引理；
  - `twoCellKKTFull_add`、`twoCellKKTFull_smul`；
  - `twoCellStateSub` 与 `twoCellKKTFull_sub`；
  - `twoCellKKTFull_injective`：由齐次核为零 + 线性性推出完整双胞 KKT 映射单射；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：双胞满射/可解性、真实网格 incidence/物理 Piola 约束、边界/gauge 与 P3–P5。

### 0.9b28 Goal Round 30 进展：r=2 参考 RT_2 基与散度满射（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2.lean` 并接入 `HOFVM.lean`：
  - `divRT2`；显式 15 维缩放参考 `RT_2` 基 `basisRT2`；
  - `basisLinRT2` 与显式压力系数 `coeffP2`；
  - `div_surjective_on_P2`：`divRT2` 从参考 `RT_2` 满射到 6 维 `P_2`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：仅 `r=2` 参考基与散度满射；`r=2` 的 DOF/积分/质量矩阵/约束、
  能量 SPD、仿射 Piola 与全局 P3/P4/P5 尚未形式化。

### 0.9b29 Goal Round 31 进展：r=2 参考散度/约束矩阵（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2Constraint.lean` 并接入 `HOFVM.lean`：
  - `divergenceMatrixRT2`（6×15）与 `constraintMatrixRT2`（15×6）；
  - `divergenceMatrixRT2_apply`：`divRT2` 作用于 `basisRT2` 后与显式矩阵
    的 `(1,x,y,x²,xy,y²)` 系数组合一致；
  - `constraintMatrixRT2_mulVec_injective`：`B_2` 列满秩；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：r=2 参考 DOF/积分/质量矩阵 SPD、仿射 Piola、全局装配/边界/gauge 与 P3–P5。

### 0.9b30 Goal Round 32 进展：r=2 向量 P₂ 复现（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT2.lean`：
  - `referenceP2Vector`：显式二次分量向量场；
  - `referenceP2Coeff`：在 15 维参考 `RT_2` 基中的显式系数；
  - `referenceP2Vector_reproduced` 与 `referenceP2_mem_RT2`：`(P_2)^2` 含于
    参考 `RT_2` 张成；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：r=2 参考 DOF/质量矩阵/DOF unisolvence/能量 SPD、仿射 Piola、
  全局装配与 P3–P5。

### 0.9b31 Goal Round 33 进展：参考边积分的解析桥梁（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceEdgeIntegral.lean` 并接入 `HOFVM.lean`：
  - 用 Mathlib `intervalIntegral`/`integral_pow` 证明
    `∫₀¹ t^a dt = 1/(a+1)`；
  - 证明 `∫₀¹ t^a(2t-1) dt = a/((a+1)(a+2))`；
  - 证明 left-edge 的 `∫₀¹ t^b(1-2t) dt` 公式；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是参考 bottom/left 两边的 1D 解析积分；对角边 beta 积分、
  2D 三角形测度积分、物理 Piola 与全局收敛仍未完成。

### 0.9b32 Goal Round 34 进展：对角边 beta 积分（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceBetaIntegral.lean` 并接入 `HOFVM.lean`：
  - `betaInt` 与 `beta_succ`：积分分部分递推；
  - `betaInt_formula`：
    `∫₀¹ t^a(1-t)^b = a!b!/(a+b+1)!`；
  - `diagonal_edge_L0_integral` / `diagonal_edge_L1_integral`：
    对角边 `(1-t)^a t^b` 与 `(1-t)^a t^b(2t-1)` 的精确积分；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：参考三边（bottom/left/diagonal）的 1D 解析矩都已证；但 2D
  三角形测度积分、与符号 `triIntegral` 的整体同构和物理 Piola 面矩桥仍未完成。

### 0.9b33 Goal Round 35 进展：参考三角形迭代积分（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceTriangleIntegral.lean` 并接入 `HOFVM.lean`：
  - `iterated_inner_integral`：内层 `∫₀^{1-x} y^b` 公式；
  - `iterated_triangle_monomial`：
    `∫₀¹ ∫₀^{1-x} x^a y^b dy dx = a!b!/(a+b+2)!`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：仍是 Mathlib 迭代 `intervalIntegral` 层面；尚未证明与
  `MeasureTheory` 二维 Lebesgue 测度/Fubini 的同一性，也尚未连接到符号
  `triIntegral` 或物理 Piola 积分。

### 0.9b34 Goal Round 36 进展：符号矩与实际迭代单项式积分的系数级连接（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceTriangleIntegral.lean`：
  - `actualMonomialIntegralR s`：参考单项式的实际迭代区间积分；
  - `actualMonomialIntegralR_eq`：等于符号 `monomialIntegralR`；
  - `triIntegralR_eq_actualMonomialPolyMoment`：
    `triIntegralR p = polyMomentR actualMonomialIntegralR p`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：两边的多项式泛函目前是按系数求和连接的系数级迭代积分；尚缺
  Mathlib 2D Lebesgue/Fubini 下的 `eval` 整体积分同一性、符号 `triIntegral`
  （ℚ）到实解析的完整 cast 桥、物理 Piola 与全局 P3–P5。

### 0.9b35 Goal Round 37 进展：符号积分的 ℚ→ℝ cast 桥（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceIntegralCast.lean` 并接入 `HOFVM.lean`：
  - `mapRatToReal : R2Poly →+* R2PolyR`；
  - `monomialIntegralR_eq_cast`；
  - `triIntegralR_mapRatToReal`：
    `triIntegralR (mapRatToReal p) = (triIntegral p : ℝ)`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：只完成符号系数/泛函的 ℚ→ℝ cast；Mathlib 2D `eval` 积分、
  仿射 Piola、全局装配/边界/gauge 与 P3–P5 仍待补。

### 0.9b36 Goal Round 38 进展：多项式 eval 的迭代积分同一性（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceEvalIntegral.lean` 并接入 `HOFVM.lean`：
  - `iteratedEvalIntegral`：对 `MvPolynomial.eval` 作 Mathlib 迭代积分；
  - `eval_eq_sum_coeff`：系数形式的 eval 展开；
  - `iteratedEvalIntegral_eq`：
    `∫₀¹∫₀^{1-x} eval(x,y) p dy dx = triIntegralR p`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：已闭合 Mathlib 迭代区间积分与实符号 `triIntegralR` 对多项式的
  `eval`；尚未接入 Mathlib 2D Lebesgue/Fubini、仿射 Piola 与全局 P3–P5。

### 0.9b37 Goal Round 39 进展：r=2 二次向量场散度兼容（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT2.lean`：
  - `referenceP2Vector_div`：由 `RT_2` 系数复现的二次向量场
    `(p₀,p₁)` 的散度精确等于
    `C(b+i) + C(2d+k) X₀ + C(e+2l) X₁`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：r=2 参考 DOF/质量矩阵/DOF unisolvence/能量 SPD、仿射 Piola、
  全局装配/边界/gauge 与 P3–P5。

### 0.9b38 Goal Round 40 进展：抽象有限维 KKT 双射（2026-12-16）

- 新增 `HOFVM/PFRTTri/KktBijective.lean` 并接入 `HOFVM.lean`：
  - `kktLinear`：抽象 KKT 的有限维线性映射；
  - `kktMap_bijective`：`W` SPD、`B.mulVec` 单射时，抽象 KKT 映射是
    有限维线性双射，因此任意 RHS 存在唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：仅抽象代数定理；实际网格/边界/gauge 的 `B` 核结构、
  物理 Piola、r=2 质量/DOF 与 P3–P5 仍待补。

### 0.9b39 Goal Round 41 进展：方形纯 Neumann gauge KKT 双射（2026-12-16）

- 新增 `HOFVM/PFRTTri/GaugeBijective.lean` 并接入 `HOFVM.lean`：
  - `gaugeSquareKKT`：方形系统 `(W c - B u, -Bᵀ c + λ g, g ⬝ u)`；
  - `gaugeSquareKKT_eq_zero`：齐次核为零；
  - `gaugeSquareKKT_bijective`：在 `W` SPD、`ker B=span{1}`、
    `g ⬝ 1 ≠ 0` 下为有限维双射，任意 RHS 唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：实际全局 `B` 的核刻画、边界 RHS 兼容条件、物理 Piola 与
  r=2 质量/DOF 及 P3–P5。

### 0.9b40 Goal Round 42 进展：r=2 标量 degree≤3 Gram SPD（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceMonomialMass3.lean` 并接入 `HOFVM.lean`：
  - 十个标量单项式 `{1,x,y,x²,xy,y²,x³,x²y,xy²,y³}` 的精确参考质量矩阵；
  - 显式有理 `L D Lᵀ` 证书与正对角 `D`；
  - `monomialMassMatrix3_quadPosDef`：该标量 Gram 矩阵 SPD；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：只完成标量 Gram SPD；尚未构造 `RT_2` 向量局部质量矩阵并证明
  SPD、仿射 Piola 能量、全局装配与 P3–P5。

### 0.9b41 Goal Round 43 进展：r=2 常张量二次能量正定（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2Energy.lean` 并接入 `HOFVM.lean`：
  - `rt2XVec`/`rt2YVec`：把 15 维参考 `RT_2` 系数嵌入十维标量 degree≤3
    单项式空间；
  - `quadForm3_cross`：标量三次 Gram 的交叉二次型公式；
  - `rt2Energy_pos`：`a>0, ac-b²>0`、`v≠0` 时
    `a<u,u> + b(<u,w>+<w,u>) + c<w,w> > 0`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：目前是二次型正定；尚未定义显式 15×15 `rt2MassMatrix` 并证明
  `QuadPosDef`，也尚未接入仿射 Piola/全局装配与 P3–P5。

### 0.9b42 Goal Round 44 进展：r=2 显式 15×15 质量矩阵 SPD（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT2Energy.lean`：
  - `rt2XMap`/`rt2YMap` 与 `rt2MassMatrix`（15×15）；
  - `rt2MassMatrix_dotProduct`：矩阵二次型等于先前已证的 `rt2Energy`；
  - `rt2MassMatrix_quadPosDef`：`a>0, ac-b²>0` 时 `rt2MassMatrix` SPD；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：r=2 参考向量质量矩阵 SPD 已证；仍缺 r=2 DOF/unisolvence、
  仿射 Piola 物理能量、全局装配/边界/gauge 与 P3–P5。

### 0.9b43 Goal Round 45 进展：r=2 参考局部混合 KKT 双射（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2KKT.lean` 并接入 `HOFVM.lean`：
  - 实约束矩阵 `constraintMatrixRT2R`（15×6）；
  - `constraintMatrixRT2R_mulVec_injective`：列满秩；
  - `referenceRT2_kktMap_bijective`：`a>0, ac-b²>0` 时参考 r=2
    局部混合 KKT 映射双射，任意 RHS 唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：r=2 参考 DOF/unisolvence、仿射 Piola 约束/质量、全局装配、
  边界/gauge 与 P3–P5。

### 0.9b44 Goal Round 46 进展：r=2 仿射 Piola 局部 KKT（2026-12-16）

- 新增 `HOFVM/PFRTTri/AffinePiolaRT2.lean` 并接入 `HOFVM.lean`：
  - `affinePiolaRT2MassMatrix` 与缩放恒等式；
  - `affinePiolaRT2MassMatrix_quadPosDef`：`detJ>0`、`LamInv` SPD 时物理
    r=2 局部质量矩阵 SPD；
  - `affinePiolaRT2KKT_bijective`：与参考实约束矩阵组成局部 KKT 双射；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：仍用参考约束矩阵；物理压力基/约束变换、测度换元、r=2
  DOF/unisolvence、全局装配/边界/gauge 与 P3–P5 仍待补。

### 0.9b45 Goal Round 47 进展：r=2 显式 DOF 矩阵可逆（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2DOF.lean` 并接入 `HOFVM.lean`：
  - `dofMatrixRT2`：按 bottom/diagonal/left 三面 L0,L1,L2 与 interior
    `1,x,y` 矩排列的显式 15×15 有理矩阵；
  - `dofMatrixRT2_mulVec_injective` 与 `dofMatrixRT2_isUnit`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是显式矩阵的可逆性；尚未证明 `dofMatrixRT2` 等于
  `basisRT2` 上符号 face/interior 矩泛函的矩阵，因此 r=2 unisolvence
  仍不能宣称闭合；下一步必须补矩泛函链接。

### 0.9b46 Goal Round 48 进展：r=2 边 L2 解析矩公式（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceBetaIntegral.lean`：
  - `diagonal_edge_L2_integral`：对角边 `L2` 精确积分；
  - `bottom_edge_L2_integral` 与 `diagonal_left_L2_integral`；
  - 标准三公理，`lake build HOFVM` 成功；
- 这是 r=2 面矩朝向符号矩/解析矩链接的解析基础；r=2 DOF 矩阵目前仍只有
  显式可逆性，尚未与符号矩泛函逐项同一。

### 0.9b47 Goal Round 49 进展：r=2 符号矩矩阵与显式 DOF 矩阵同一（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2Moments.lean` 并接入 `HOFVM.lean`：
  - `edgeBottomWeightRT2`、`edgeDiagWeightRT2`、`edgeLeftWeightRT2`；
  - `interiorWeightRT2`（`1,x,y` modes）；
  - `referenceMomentRowRT2`、`dofMatrixMomentsRT2`；
  - `dofMatrixMomentsRT2_eq_dofMatrixRT2`：符号 face/interior 矩矩阵等于显式
    `dofMatrixRT2`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：由该等式 + 矩映射线性/单射推出 r=2 逐项 unisolvence；解析面矩与符号
  泛函的整体评估链接、仿射 Piola/全局装配与 P3–P5。

### 0.9b48 Goal Round 50 进展：r=2 符号 unisolvence（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT2Moments.lean`：
  - `referenceMomentRowRT2_add`/`smul` 与 `referenceMomentRowRT2Linear`；
  - `referenceMomentRowRT2_basisLin`；
  - `referenceRT2_unisolvence`：r=2 符号 face/interior 矩映射在系数上单射；
  - `basisLinRT2_injective`：15 维参考 `RT_2` 基线性无关；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这只是**符号矩泛函层**的 unisolvence；尚未证明这些符号权重与
  Mathlib 解析面矩/内部 eval 积分逐项等同；仿射 Piola、全局装配/边界/gauge
  与 P3–P5 仍待补。

### 0.9b49 Goal Round 51 进展：r=2 边矩的解析链接（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2AnalyticMoments.lean` 并接入 `HOFVM.lean`：
  - 定义 `legendre2` 与 `monoExponent`；
  - `diagonal_weightRT2_eq_integral`、`bottom_weightRT2_eq_integral`、
    `left_weightRT2_eq_integral`：三条边的 `L0,L1,L2` 符号权重等于 Mathlib
    1D 区间积分（含边上的零延拓分支）；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：完成的是 r=2 边矩的**单项式层面**解析链接；内部 `1,x,y` 矩的
  解析链接、任意多项式 eval 面矩、物理 Piola 与全局 P3–P5 仍待补。

### 0.9b50 Goal Round 52 进展：r=2 内部矩解析链接（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT2AnalyticMoments.lean`：
  - `interiorTest`；
  - `interior_weightRT2_eq_integral`：r=2 内部 `1,x,y` 权重等于 Mathlib
    迭代三角形积分；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：目前 r=2 的边矩（diagonal/bottom/left 的 L0,L1,L2）与内部
  `1,x,y` 矩都完成了**单项式层面**的符号—解析链接；任意多项式 eval 面矩、
  物理 Piola、全局装配/边界/gauge 与 P3–P5 仍待补。

### 0.9b51 Goal Round 53 进展：r=2 多项式对角面矩（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2PolynomialEdge.lean` 并接入 `HOFVM.lean`：
  - `continuous_legendre2`、`monoExponent_finsupp`；
  - `diagEdgeEvalMoment`；
  - `diagonal_weightRT2_polyMoment_eq_eval`：把对角边单项式恒等式提升到
    任意实参考多项式 eval 积分；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：底边/左边的任意多项式 eval 面矩链接、物理 Piola、全局装配/边界/gauge
  与 P3–P5。

### 0.9b52 Goal Round 54 进展：r=2 多项式底边面矩（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT2PolynomialEdge.lean`：
  - `bottomEdgeEvalMoment`；
  - `bottom_weightRT2_polyMoment_eq_eval`：底边任意多项式 eval 面矩与符号
    系数泛函的同一性；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：左边多项式 eval 面矩、内部 `1,x,y` 多项式 eval 面矩、物理 Piola、
  全局装配/边界/gauge 与 P3–P5。

### 0.9b53 Goal Round 55 进展：r=2 多项式左边面矩（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT2PolynomialEdge.lean`：
  - `left_weightRT2_polyMoment_eq_eval`：左边任意多项式 eval 面矩与符号
    系数泛函的同一性；
  - 对角/底边/左边三条参考边的多项式 eval 面矩链接均已闭合；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：边面矩多项式层已连接；内部 `1,x,y` 的多项式 eval 版本、物理
  Piola、全局装配/边界/gauge 与 P3–P5 仍待补。

### 0.9b54 Goal Round 56 进展：r=2 多项式内部矩链接（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2PolynomialInterior.lean` 并接入 `HOFVM.lean`：
  - `interiorTestPoly` 与 `eval_interiorTestPoly`；
  - `triIntegralR_mul_X0` / `triIntegralR_mul_X1`；
  - `interior_weightRT2_polyMoment_eq_eval`：内部 `1,x,y` 符号矩等于任意
    实参考多项式 eval 的 Mathlib 迭代积分；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：至此 r=2 的**面矩与内部矩**在任意多项式 eval 层都完成了
  符号—Mathlib 迭代区间积分链接；物理 Piola、全局装配/边界/gauge 与 P3–P5
  仍待补。

### 0.9b55 Goal Round 57 进展：r=2 双胞乘积能量正定（2026-12-16）

- 新增 `HOFVM/PFRTTri/TwoCellRT2.lean` 并接入 `HOFVM.lean`：
  - `twoCellRT2Energy_pos`：对两个参考 r=2 胞，`a>0, ac-b²>0` 且至少一胞
    系数非零时乘积能量严格正；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：只是两个独立参考胞的乘积能量正性；尚未加入共享面约束/真实
  网格 incidence/物理 Piola/边界/gauge 与 P3–P5。

### 0.9b56 Goal Round 58 进展：r=1 多项式面/内部矩解析链接（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT1PolynomialAnalytic.lean` 并接入 `HOFVM.lean`：
  - `fin2ToFin3` 与 r=1/r=2 边权重符号关系；
  - `polyMoment_cast_map` 将 ℚ 符号矩 cast 为 ℝ 符号矩；
  - `bottom_polyMoment_cast`、`diagonal_polyMoment_cast`、
    `left_polyMoment_cast`、`interior_polyMoment_cast`：r=1 符号面矩/内部矩
    与任意多项式 eval 的 Mathlib 迭代积分一致；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：r=1 与 r=2 的符号面矩/内部矩都已在任意多项式 eval 层连接到
  Mathlib 迭代区间积分；仍未接入 Mathlib 2D Lebesgue/Fubini、物理 Piola、
  全局装配/边界/gauge 与 P3–P5。

### 0.9b57 Goal Round 59 进展：r=2 参考局部守恒（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2Conservation.lean` 并接入 `HOFVM.lean`：
  - `totalFaceFluxRT2`、`divergenceIntegralRT2`；
  - `basis_local_flux_balanceRT2`：15 个参考 RT_2 基向量的局部通量平衡；
  - `local_flux_balanceRT2`：任意 r=2 参考系数的局部通量平衡；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：r=2 参考局部守恒已证；真实网格/双胞共享面装配、物理 Piola、
  边界/gauge 与 P3–P5 仍待补。

### 0.9b58 Goal Round 60 进展：r=2 双胞守恒（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT2Conservation.lean`：
  - `two_cell_global_flux_balanceRT2`：在两个参考 RT_2 胞共享对角面的
    常数面矩反号抵消时，双胞外部通量和等于两胞散度积分之和；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格 incidence/共享面 DOF 编号、物理 Piola、边界/gauge 与 P3–P5。

### 0.9b59 Goal Round 61 进展：Lean 状态报告刷新（2026-12-16）

- 重写 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`，按 E1/E2 证据
  分级汇总 r=1、r=2、P0–P2 与解析积分桥的现有定理；
- 明确列出仍未完成的二维 Lebesgue/Fubini、Piola 约束变换、真实全局网格/
  边界/gauge、一般变系数、P3 误差/P4 收敛/P5 物理桥；
- 未改任何 Lean 定义/定理，保持 `lake build HOFVM` 9101 jobs 成功状态。
- 仍保持目标 active；下一步应先处理真实全局装配与 Piola 约束桥，或继续推进
  Mathlib 二维测度与 P3–P5。

### 0.9b60 Goal Round 62 进展：r=2 双胞完整共享面 KKT（2026-12-16）

- 新增 `HOFVM/PFRTTri/TwoCellRT2KKT.lean` 并接入 `HOFVM.lean`：
  - `sharedMomentRowsRT2`：对角面 L0/L1/L2 三行共享矩；
  - `twoCellRT2KKT_eq_zero`：在两个参考 RT_2 胞共享完整三面矩时，齐次
    双胞 KKT 系统只有零解；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：r=2 双胞代数 KKT 测试已过；仍缺真实网格 incidence、共享面
  DOF 编号、物理 Piola 约束、边界/gauge 与 P3–P5。

### 0.9b61 Goal Round 63 进展：r=2 双胞 KKT 单射（2026-12-16）

- 扩展 `HOFVM/PFRTTri/TwoCellRT2KKT.lean`：
  - 加法/零/数乘实例与分量引理；
  - `twoCellRT2KKT_add`、`twoCellRT2KKT_smul`、`twoCellRT2KKT_sub`；
  - `twoCellRT2KKT_injective`：由齐次核为零推出完整双胞 r=2 KKT 映射单射；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：双胞满射/可解性、真实网格 incidence/物理 Piola 约束、边界/gauge、
  P3–P5。

### 0.9b62 Goal Round 64 进展：r=1 整体面/内部矩解析链接（2026-12-16）

- 扩展 `HOFVM/PFRTTri/ReferenceRT1PolynomialAnalytic.lean`：
  - `actualFaceMoment`、`actualInteriorMoment`；
  - `faceMoment_cast_eq_actual`：r=1 整体 `faceMoment` 与 `mapRatToReal` 后的
    任意多项式 eval 实际积分一致；
  - `interiorMoment_cast_eq_actual`：r=1 整体内部矩与实际迭代积分一致；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：Mathlib 2D Lebesgue/Fubini、物理 Piola、全局装配/边界/gauge、P3–P5。

### 0.9b63 Goal Round 65 进展：r=2 整体面/内部矩解析链接（2026-12-16）

- 新增 `HOFVM/PFRTTri/ReferenceRT2PolynomialMoments.lean` 并接入 `HOFVM.lean`：
  - `actualFaceMomentRT2`、`actualInteriorMomentRT2`；
  - `faceMomentRT2_cast_eq_actual`、`interiorMomentRT2_cast_eq_actual`：
    r=2 整体 face/interior 矩泛函与 `mapRatToReal` 后的实多项式 eval 积分一致；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：Mathlib 二维 Lebesgue/Fubini、物理 Piola 约束/压力变换、全局装配/
  边界/gauge 与 P3–P5。

### 0.9b64 Goal Round 66 进展：r=2 双胞 KKT 双射（2026-12-16）

- 扩展 `HOFVM/PFRTTri/TwoCellRT2KKT.lean`：
  - 为 `TwoCellRT2State` 补齐 AddCommMonoid/Module/AddCommGroup 实例；
  - 定义有限维线性编码 `twoCellRT2ToProd` 并建立 `FiniteDimensional` 实例；
  - `twoCellRT2KKT_bijective`：`a>0, ac-b²>0` 时 r=2 双胞完整共享面 KKT
    映射为有限维线性双射；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格 incidence/共享面 DOF、物理 Piola 约束、边界/gauge、P3–P5。

### 0.9b65 Goal Round 67 进展：r=1 双胞 KKT 双射（2026-12-17）

- 扩展 `HOFVM/PFRTTri/TwoCellKKT.lean`：
  - `TwoCellStateFull` 的 AddCommMonoid/Module/AddCommGroup 实例；
  - 有限维线性编码 `twoCellStateFullToProd` 与 `FiniteDimensional` 实例；
  - `twoCellKKTFullLinear`、`twoCellKKTFull_bijective`：r=1 双胞完整共享面
    KKT 映射为有限维线性双射；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格 incidence/共享面 DOF、物理 Piola 约束、边界/gauge、P3–P5。

### 0.9b66 Goal Round 68 进展：r=2 精确复现登记（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceRT2Reproduction.lean` 并接入 `HOFVM.lean`：
  - `referenceP2_flux_unique`：每个 P2 向量场有唯一 RT_2 系数；
  - `referenceP2Pressure_reproduced`：每个 P2 压力是某个参考 RT_2 通量的散度；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是 r=2 参考复现陈述；没有一般误差界、P4 收敛、P5 物理桥或
  全局网格/边界。

### 0.9b67 Goal Round 69 进展：有限 patch 全局守恒（2026-12-17）

- 新增 `HOFVM/PFRTTri/FinitePatchConservation.lean` 并接入 `HOFVM.lean`：
  - `finite_patch_flux_balance`：有限 cell 集 + 内面配对 involution + 配对通量反号
    ⇒ 全部胞散度之和等于边界面通量之和；
  - `finite_patch_flux_balanceRT2`：r=2 参考系数实例；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：仍是抽象有限 patch 组合定理；真实网格几何/incidence、Piola、
  边界/gauge 与 P3–P5 仍待补。

### 0.9b68 Goal Round 70 进展：二维 Lebesgue 三角形积分桥（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceLebesgueTriangle.lean` 并接入 `HOFVM.lean`：
  - `referenceTriangleSet` 的 closed/compact/subset rectangle 证明；
  - `eval_integral_referenceTriangleSet`：任意标量多项式 eval 的
    `volume.prod volume` 三角形积分等于迭代区间积分（使用 `setIntegral_prod`,
    indicator, Icc/Ioc 转换与 `intervalIntegral`）；
  - `eval_integral_referenceTriangleSet_triIntegralR` 与
    `eval_integral_referenceTriangleSet_volume` 连到 `triIntegralR` / 2D `volume`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：标量多项式 eval 的二维 Lebesgue/Fubini 桥已闭合；向量/物理
  Piola、变系数、全局网格/边界/gauge 与 P3–P5 仍待补。

### 0.9b69 Goal Round 71 进展：测度级参考局部守恒（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceLebesgueTriangle.lean`：
  - `vec_sq_eval_integral_referenceTriangleSet_volume`：向量多项式模平方的
    二维 Lebesgue 积分桥；
- 新增 `HOFVM/PFRTTri/ReferenceMeasureConservation.lean` 并接入 `HOFVM.lean`：
  - `actual_local_flux_balanceRT1_volume`；
  - `actual_local_flux_balanceRT2_volume`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：r=1/r=2 参考单胞的二维 Lebesgue 散度积分与实际边界面矩
  局部守恒已证；真实网格装配、Piola、边界/gauge 与 P3–P5 仍待补。

### 0.9b70 Goal Round 72 进展：测度级参考能量（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceEnergyMeasure.lean` 并接入 `HOFVM.lean`：
  - `scalarBilin_eq_volume_integral`：标量双线性形式等于参考三角形上的二维
    Lebesgue 积分；
  - `rt1Energy_eq_volume_integral`：常张量 r=1 参考能量等于实际二维 Lebesgue
    积分表达；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：参考能量已有二维测度表达；物理 Piola 换元、变系数、全局装配/
  边界/gauge 与 P3–P5 仍待补。

### 0.9b71 Goal Round 73 进展：有限 patch 测度级守恒（2026-12-17）

- 扩展 `HOFVM/PFRTTri/FinitePatchConservation.lean`：
  - 实数版 `finite_patch_flux_balance_real`；
  - `finite_patch_measure_balanceRT2`：二维 Lebesgue 散度积分与真实面矩的
    有限 patch 全局守恒；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：组合式有限 patch 的测度级守恒已证；真实网格几何/incidence、
  物理 Piola、边界/gauge 与 P3–P5 仍待补。

### 0.9b72 Goal Round 74 进展：仿射测度换元（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceAffineChange.lean` 并接入 `HOFVM.lean`：
  - `referenceTriangleSetFin` 与 `eval_integral_referenceTriangleSetFin`；将
    参考三角形传到 `Fin 2 → ℝ` 并有二维 Lebesgue 标量积分桥；
  - `affineMapFin`、`affine_change_of_variables`：对任意可逆 2×2 `J` 和
    `x ↦ v + J x`，`∫_{F(T)} g(y) dy = |det J| ∫_T g(F x) dx`；
  - 使用 Mathlib `integral_image_eq_integral_abs_det_fderiv_smul`；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：仿射测度换元桥已证；尚未完成具体 Piola 物理通量/质量矩阵的
  变分连接、边界/gauge、真实全局装配与 P3–P5。

### 0.9b73 Goal Round 75 进展：r=1 仿射 Piola 物理能量测度桥（2026-12-17）

- 新增 `HOFVM/PFRTTri/AffinePiolaMeasure.lean` 并接入 `HOFVM.lean`：
  - `rt1Energy_eq_fin_integral`：r=1 参考能量在 `Fin 2 → ℝ` 坐标下的二维
    Lebesgue 积分表达；
  - `piolaEnergyDensity`：利用 `Function.invFun` 定义物理仿射像上的 Piola
    能量密度；
  - `affinePiolaEnergy_eq_physical_integral`：r=1 常张量参考能量等于仿射像
    三角形上该物理能量密度的二维 Lebesgue 积分；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：r=1 局部物理能量测度桥已证；Piola 压力/散度约束、r=2、变系数、
  边界/gauge、真实全局装配与 P3–P5 仍待补。

### 0.9b74 Goal Round 76 进展：r=1 测度级有限 patch 守恒与报告同步（2026-12-17）

- 扩展 `HOFVM/PFRTTri/FinitePatchConservation.lean`：
  - `finite_patch_measure_balanceRT1`：r=1 测度级有限 patch 守恒；
- 同步 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`，更新二维 Lebesgue
  桥、仿射换元、r=1 Piola 物理能量桥及剩余义务；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：r=2 物理 Piola 能量/约束桥、变系数、真实网格 incidence/边界/gauge、
  P3 误差/P4 收敛/P5 完整桥。

### 0.9b75 Goal Round 77 进展：测度级内部矩（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceMeasureMoments.lean` 并接入 `HOFVM.lean`：
  - `interiorMoment_volume_eval`：多项式乘 `interiorTest` 的二维 Lebesgue
    积分等于 `triIntegralR (p * interiorTestPoly i)`；
  - `actualInteriorMomentRT2_volume_eq_cast` 与
    `actualInteriorMoment_volume_eq_cast`：r=2/r=1 内部矩泛函的测度级链接；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：r=2 物理 Piola 能量/压力/散度约束桥、变系数、真实网格 incidence/
  边界/gauge、P3 误差、P4 收敛、P5 完整桥。

### 0.9b76 Goal Round 78 进展：degree-3 标量 Gram 桥（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceMonomialMass3Bridge.lean` 并接入 `HOFVM.lean`：
  - `scalarMonomials3`、`scalarPoly3`、`scalarMomentMatrix3`；
  - `scalarMomentMatrix3_eq_monomialMassMatrix3`：十维 degree≤3 单项式的符号
    Gram 矩阵等于显式 SPD 矩阵 `monomialMassMatrix3`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：将该桥接到 r=2 向量能量测度表达、仿射 Piola 物理能量/约束、变系数、
  真实网格/边界/gauge 与 P3–P5。

### 0.9b77 Goal Round 79 进展：r=2 参考能量测度表达（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceMonomialMass3Bridge.lean`：
  - `scalarPoly3_mul`、`triIntegralR_scalarPoly3_mul/sq/sq_pos`；
- 新增 `HOFVM/PFRTTri/ReferenceRT2EnergyMeasure.lean` 并接入 `HOFVM.lean`：
  - `dot_monomialMassMatrix3_sq/mul`；
  - `rt2Energy_eq_fin_integral`：常张量 r=2 参考能量等于参考三角形上的二维
    Lebesgue 积分；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：r=2 仿射 Piola 物理能量/压力/散度约束桥、变系数、真实网格/边界/gauge
  与 P3–P5。

### 0.9b78 Goal Round 80 进展：r=2 仿射 Piola 物理能量桥（2026-12-17）

- 新增 `HOFVM/PFRTTri/AffinePiolaRT2Measure.lean` 并接入 `HOFVM.lean`：
  - `affinePiolaRT2Energy`、`piolaEnergyDensityRT2`；
  - `affinePiolaRT2Energy_eq_physical_integral`：r=2 物理能量等于仿射像三角形上
    能量密度的二维 Lebesgue 积分；
  - `affinePiolaRT2Energy_eq_mass_quadratic`：与显式 `affinePiolaRT2MassMatrix`
    的二次型相等；
  - `affinePiolaRT2Energy_pos`：由 Piola 质量矩阵 SPD 得到正性；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：Piola 压力/散度约束桥、变系数、真实网格/边界/gauge、P3 误差、P4
  收敛、P5 完整物理算子桥。

### 0.9b79 Goal Round 81 进展：参考 L2 范数正性（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceActualNorms.lean` 并接入 `HOFVM.lean`：
  - `referenceL2Sq`、`rt1Field`、`rt2Field`；
  - `rt1Field_l2Sq_pos`、`rt2Field_l2Sq_pos`：RT_1/RT_2 非零系数场的实际二维
    Lebesgue L2 平方积分严格正；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：已有实际 L2 范数正性；仍未给出误差界、插值误差、网格一致稳定性
  与 P4 收敛。

### 0.9b80 Goal Round 82 进展：有限 patch 仿射 Piola 能量正定（2026-12-17）

- 新增 `HOFVM/PFRTTri/FinitePatchEnergy.lean` 并接入 `HOFVM.lean`：
  - `finite_patch_energy_posRT1` 与 `finite_patch_energy_posRT2`：任意有限个
    正则 affine-Piola cell 的局部 SPD 能量和，在至少一个 cell flux 非零时
    严格正；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：共享面约束、全局 Schur/KKT、变系数、边界/gauge 与 P3–P5。

### 0.9b81 Goal Round 83 进展：实际 L2 复现误差为零（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceReproductionNorms.lean` 并接入 `HOFVM.lean`：
  - 实系数 `referenceP1VectorR`/`referenceP2VectorR` 与对应系数；
  - `rt1Field_referenceP1VectorR`、`rt2Field_referenceP2VectorR`；
  - `referenceP1_l2_error_zero`、`referenceP2_l2_error_zero`：线性/二次向量场
    的实际二维 L2 复现误差为零；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：仅有精确复现（误差为零）；一般光滑场的 P3 误差阶估计、P4 收敛
  和 P5 完整物理算子桥仍待补。

### 0.9b82 Goal Round 84 进展：状态报告同步（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记 r=1/r=2 仿射 Piola 物理能量的二维测度/质量二次型桥；
  - 登记有限 patch 能量正定、实际 L2 范数正性与 P1/P2 实际 L2 复现误差为零；
  - 将剩余 P3/P4/P5 义务保持明确；
- 未改 Lean 定义/定理；最新 `lake build HOFVM` 为 9117 jobs 成功。
- 仍待：Piola 压力/散度约束桥、一般变系数、真实网格/边界/gauge、P3 误差、
  P4 收敛与 P5 完整桥。

### 0.9b83 Goal Round 85 进展：r=1 Piola 质量二次型对齐（2026-12-17）

- 扩展 `HOFVM/PFRTTri/AffinePiolaMeasure.lean`：
  - `affinePiolaEnergy_eq_mass_quadratic`：r=1 仿射 Piola 能量等于显式
    `affinePiolaMassMatrix` 的二次型；
- 同步报告中的实际 L2 复现模块记录；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：Piola 压力/散度约束桥、变系数、真实网格/边界/gauge、P3 误差、
  P4 收敛与 P5 完整桥。

### 0.9b84 Goal Round 86 进展：标量实际 L2 范数正性（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceActualNorms.lean`：
  - `referenceScalarL2Sq` 与 `referenceScalarL2Sq_eq_triIntegralR`；
  - `referenceScalarL2Sq_scalarPoly_pos`、`referenceScalarL2Sq_scalarPoly3_pos`：
    degree≤2/3 非零标量多项式的实际二维 L2 平方积分严格正；
  - 另检查：`python3 scripts/lean_verify.py check HOFVM/PFRTTri/AffinePiolaRT2Measure.lean`
    为 PASS（0.17s，占位/公理失败为 0）；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：误差界、插值估计、P4 收敛、Piola 约束/压力桥、真实网格/边界/gauge。

### 0.9b85 Goal Round 87 进展：完整 Lean gate 审计通过（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS；
  - `lake build` PASS；
  - 16 files audited；
  - placeholders/axioms 0；
  - 106 theorems checked，0 failures；
  - 94 unconditional，12 conditional；
  - cross-file orphans 98（报告为信息项）；
  - theorem-tree sync 报告有 unmatched theorem 名称（非失败项）。
- 审计确认当前 106 条 #print axioms 无失败；完整 P3/P4/P5 目标仍未完成。

### 0.9b86 Goal Round 88 进展：仿射压力基拉回（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceAffinePullback.lean` 并接入 `HOFVM.lean`：
  - `affinePullback`：以 `MvPolynomial.aeval` 定义标量多项式在
    `y = v + J x` 下的拉回；
  - `eval_affinePullback`：证明其 eval 等于在仿射坐标 `v + J x` 处的 eval；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：Piola 压力/散度约束矩阵变换、变系数、真实网格/边界/gauge、P3 误差、
  P4 收敛与 P5 完整桥。

### 0.9b87 Goal Round 89 进展：仿射压力拉回单射性（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceAffinePullback.lean`：
  - `affineMapFin_surjective`；
  - `affinePullback_injective`：对非零 `det J`，标量多项式 pullback
    `p ↦ p ∘ (v+J·)` 单射；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：Piola 压力/散度约束弱形式桥、变系数、真实网格/边界/gauge、P3 误差、
  P4 收敛与 P5 完整桥。

### 0.9b88 Goal Round 90 进展：仿射压力拉回复合律（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceAffinePullback.lean`：
  - `affinePullback_comp`：
    `affinePullback J1 v1 (affinePullback J2 v2 p) =
     affinePullback (J2 * J1) (v2 + J2.mulVec v1) p`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：Piola 压力/散度弱形式约束、变系数、真实网格/边界/gauge、P3 误差、
  P4 收敛与 P5 完整桥。

### 0.9b89 Goal Round 91 进展：仿射压力拉回双射（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceAffinePullback.lean`：
  - `affinePullback_id`；
  - `affinePullback_surjective`：对 `det J ≠ 0`，标量多项式 pullback 满射；
  - `affinePullback_bijective`：结合已证单射，pullback 是双射；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：Piola 压力/散度弱形式约束、变系数、真实网格/边界/gauge、P3 误差、
  P4 收敛与 P5 完整桥。

### 0.9b90 Goal Round 92 进展：参考三角形体积（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceTriangleVolume.lean` 并接入 `HOFVM.lean`：
  - `volume_referenceTriangleSetFin_real`：二维参考三角形 Lebesgue 测度为
    `1/2`；
  - 由二维积分桥和 `triIntegralR 1` 得出；
  - 标准三公理，`lake build HOFVM` 成功。
- 证据边界：这是 P3 逼近误差积分所需的体积因子；全局网格、边界/gauge、
  P3 误差、P4 收敛与 P5 完整物理桥仍未完成。

### 0.9b91 Goal Round 93 进展：参考三角形 Taylor 余项（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceTaylorTriangle.lean` 并接入 `HOFVM.lean`：
  - `referenceTriangleSetFin_starConvex`、`referenceTriangleSetFin_norm_le_one`；
  - `referenceTriangle_taylor_remainder_le`：在 `Fin 2 → ℝ` 参考三角形上复用
    `HOFVM.BrambleHilbert` 的 `bh_taylor_remainder_on_le`，得到
    `|u x - taylorPolyAt u k 0 x| ≤ M h^{k+1}/(k+1)!`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：把逐点 Taylor 误差积分成实际 L2 误差、接入 RT 插值误差、全局网格
  与 P3/P4/P5 完整收敛。

### 0.9b92 Goal Round 94 进展：参考三角形 Taylor L2 余项（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTaylorTriangle.lean`：
  - `referenceTriangle_taylor_remainder_L2_le`：将逐点 Taylor 余项积分成实际
    二维 L2 平方积分界
    `∫ (u-πu)^2 ≤ (M h^{k+1}/(k+1)!)² · (1/2)`；
  - 使用参考三角形体积 `1/2` 以及 `norm_setIntegral_le_of_norm_le_const`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT 插值误差、全局网格/边界/gauge、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b93 Goal Round 95 进展：向量 Taylor L2 余项（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTaylorTriangle.lean`：
  - `referenceTriangle_vecTaylor_remainder_L2_le`：两个标量分量同时 Taylor 逼近时，
    实际二维 L2 平方误差以两个分量导数上界平方和计；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT 插值误差、全局网格/边界/gauge、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b94 Goal Round 96 进展：有限 patch 物理能量正性（2026-12-17）

- 扩展 `HOFVM/PFRTTri/FinitePatchEnergy.lean`：
  - `finite_patch_physical_energy_posRT1`；
  - `finite_patch_physical_energy_posRT2`；
  - 将有限 patch 的局部质量矩阵能量正性通过 `affinePiolaEnergy_eq_physical_integral`
    与 `affinePiolaRT2Energy_eq_physical_integral` 转为实际二维物理积分正性；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：共享面约束/全局 Schur/KKT、变系数、边界/gauge、P3 误差阶、P4 收敛与
  P5 完整桥。

### 0.9b95 Goal Round 97 进展：状态报告同步 Taylor/压力基结果（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记参考三角形体积、逐点/标量 L2/向量 L2 Taylor 余项；
  - 登记仿射压力 pullback 的 eval/复合/双射；
  - 登记 P1/P2 压力实际 L2 复现误差为零；
- 最新 `lake build HOFVM` 为 9120 jobs 成功；
- 仍待：RT 插值误差、共享面约束/全局 Schur/KKT、变系数、边界/gauge、P3
  误差阶、P4 收敛与 P5 完整桥。

### 0.9b96 Goal Round 98 进展：有限测度与第二次 gate（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTriangleVolume.lean`：
  - `volume_referenceTriangleSetFin_lt_top`：参考三角形体积有限；
  - 标准三公理，`lake build HOFVM` 成功。
- 运行第二次 `python3 scripts/lean_verify.py gate`：
  - Overall PASS；`lake build` PASS；
  - 16 files audited，106 theorems checked，0 failures，0 placeholder/axiom；
  - 12 conditional/interface 记录与 98 cross-file orphans 为信息项。
- 仍待：RT 插值误差、共享面约束/全局 Schur/KKT、变系数、边界/gauge、P3
  误差阶、P4 收敛与 P5 完整桥。

### 0.9b97 Goal Round 99 进展：一阶 Taylor 多项式线性化（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTaylorTriangle.lean`：
  - `taylorPolyAt_one_eq_linear`：
    `taylorPolyAt u 1 0 x = u 0 + fderiv ℝ u 0 x`；
  - 使用 `taylor_within_apply`、区间内迭代导数与线限制公式；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT 插值误差、共享面约束/全局 Schur/KKT、变系数、边界/gauge、P3
  误差阶、P4 收敛与 P5 完整桥。

### 0.9b98 Goal Round 100 进展：参考 RT1 的 Taylor 逼近误差（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceRT1Taylor.lean` 并接入 `HOFVM.lean`：
  - `referenceP1TaylorCoeffR`：用 `u(0)` 与 `fderiv u 0` 在一组基向量上的值
    构造 RT1 系数；
  - `eval_rt1Field_referenceP1TaylorCoeffR` / `_snd`：RT1 场精确表示一阶 Taylor
    多项式；
  - `referenceP1_taylor_L2_le`：对光滑向量场给出参考三角形上的实际 L2 逼近界
    `((M0 h²/2)² + (M1 h²/2)²)·(1/2)`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：将参考三角形 `h` 缩放接到真实仿射网格、RT2 版本、全局一致性与
  P3/P4 收敛。

### 0.9b99 Goal Round 101 进展：二阶 Taylor 二次型展开（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceRT2Taylor.lean` 并接入 `HOFVM.lean`：
  - `taylorPolyAt_two_eq_quadratic`：
    `taylorPolyAt u 2 0 x = u 0 + fderiv u 0 x + (1/2) D²u(0)(x,x)`；
  - 证明使用 `taylor_within_apply`、区间迭代导数、线限制桥；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：将二阶 Taylor 二次型表示为 `RT_2` 系数场并证明实际 L2 逼近；
  真实仿射网格缩放、全局一致性与 P3/P4 收敛。

### 0.9b100 Goal Round 102 进展：状态报告同步参考 RT1/RT2 Taylor（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记 `ReferenceRT1Taylor.lean` 的实际 L2 逼近界；
  - 登记 `ReferenceRT2Taylor.lean` 的二阶 Taylor 二次型展开；
  - 保留完整 P3/P4/P5 未完成边界；
- 最新 `lake build HOFVM` 为 9122 jobs 成功；
- 仍待：RT2 Taylor 系数场、参考三角形到真实仿射网格缩放、共享面约束/全局
  Schur/KKT、变系数、边界/gauge、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b101 Goal Round 103 进展：参考 RT2 二阶 Taylor 逼近（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceRT2Taylor.lean`：
  - `hessian_expand_basis`：二阶 Fréchet 导数在坐标基上的二次型展开；
  - `referenceP2TaylorCoeffR`：由值、一阶导与 Hessian 系数构造 RT2 系数；
  - `eval_rt2Field_referenceP2TaylorCoeffR` / `_snd`：RT2 场精确表示二阶
    Taylor 二次多项式；
  - `referenceP2_taylor_L2_le`：对光滑向量场的实际 L2 逼近界，导数上界为
    三阶导，阶数为 `h^3/(3!)`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：参考三角形到真实仿射网格缩放、共享面约束/全局 Schur/KKT、变系数、
  边界/gauge、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b102 Goal Round 104 进展：状态报告同步 RT2 Taylor 逼近（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记 `ReferenceRT2Taylor.lean` 的 RT_2 系数表示与实际 L2 逼近界；
  - 保持完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9122 jobs 成功；
- 仍待：参考三角形到真实仿射网格缩放、共享面约束/全局 Schur/KKT、变系数、
  边界/gauge、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b103 Goal Round 105 进展：仿射压力拉回链式法则（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceAffineDerivative.lean` 并接入 `HOFVM.lean`：
  - `pderiv_affinePullback`：
    `pderiv k (affinePullback J v p) =
      ∑ i, C (J i k) * affinePullback J v (pderiv i p)`；
  - 使用 `MvPolynomial.induction_on`、仿射替换的乘法律与线性形式导数；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：用链式法则完成 Piola 压力/散度弱形式约束变换、变系数、真实网格/
  边界/gauge、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b104 Goal Round 106 进展：状态报告同步仿射链式法则（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记 `ReferenceAffineDerivative.lean` 的仿射 pullback 多项式链式法则；
  - 仍保持完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9123 jobs 成功；
- 仍待：Piola 压力/散度弱形式变换、变系数、真实网格/边界/gauge、P3 误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b105 Goal Round 107 进展：Piola 散度拉回（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferencePiolaDivergence.lean` 并接入 `HOFVM.lean`：
  - `divVec` 与 `affinePullback_divVec`：
    在 `affinePullback J v (qphys j) = (det J)⁻¹ ∑ₗ J_jl qref_l` 下，
    `affinePullback J v (div qphys) = (det J)⁻¹ div qref`；
  - 证明使用仿射链式法则、多项式矩阵 `A*J = (detJ)⁻¹ J*B`、adjugate
    与迹的循环恒等式；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：把强制散度拉回接入压力测试弱形式、积分换元、一般变系数、真实网格/
  边界/gauge、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b106 Goal Round 108 进展：Piola 弱散度积分恒等式（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferencePiolaWeakDivergence.lean` 并接入 `HOFVM.lean`：
  - `eval_affineMapFin_eq_eval_affinePullback`；
  - `piola_weak_divergence_eq`：对定向仿射 Jacobian、Piola 通量关系与拉回压力，
    物理域上的
    `∫_{F(T)} div(q_phys) p_phys = ∫_T div(q_ref) p_ref`；
  - 证明使用 `affine_change_of_variables`、`affinePullback_divVec` 与积分换元；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：一般变系数、真实多胞/全局装配、边界/gauge、P3 误差阶、P4 收敛与
  P5 完整桥。

### 0.9b107 Goal Round 109 进展：Piola 场的存在型弱散度桥（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePiolaWeakDivergence.lean`：
  - `piolaReferenceFluxComponent`、`piolaFlux`、`piolaPressure`；
  - `affinePullback_piolaFlux` / `affinePullback_piolaPressure`；
  - `piola_weak_divergence_transport_eq`：任意参考通量/压力均可选取满足 Piola
    拉回关系的物理多项式场，且单胞物理弱散度积分等于参考弱散度积分；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：一般变系数、真实多胞/全局装配、边界/gauge、P3 误差阶、P4 收敛与
  P5 完整桥。

### 0.9b108 Goal Round 110 进展：有限 patch 弱散度求和（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePiolaWeakDivergence.lean`：
  - `finite_patch_piola_weak_divergence_eq`：有限个仿射胞的物理 Piola
    弱散度配对之和等于对应参考弱散度配对之和；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：实际共享面/全局耦合约束、变系数、边界/gauge、P3 误差阶、P4 收敛与
  P5 完整桥。

### 0.9b109 Goal Round 111 进展：状态报告同步 Piola 弱散度（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记 Piola 散度拉回与单胞/有限 patch 弱散度积分恒等式；
  - 保持完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9125 jobs 成功；
- 仍待：共享面/全局耦合约束、变系数、边界/gauge、P3 误差阶、P4 收敛与
  P5 完整桥。

### 0.9b110 Goal Round 112 进展：Piola 场点值公式（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePiolaWeakDivergence.lean`：
  - `eval_piolaFlux`：物理 Piola 通量在 `F x` 处的值等于
    `(det J)⁻¹ ∑ₗ J_jl q_ref,l(x)`；
  - `eval_piolaPressure`：拉回压力点值公式；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：实际共享面/全局耦合、变系数、边界/gauge、P3 误差阶、P4 收敛与
  P5 完整桥。

### 0.9b111 Goal Round 113 进展：弱散度约束的常数核（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceWeakNeumannKernel.lean` 并接入 `HOFVM.lean`：
  - `pressureMassMatrixP1`、`weakConstraintMatrixRT1`；
  - `freeFluxN` 与 `freeWeakConstraintMatrixRT1`；
  - `freeWeakConstraintMatrixRT1_eq`：
    `freeWeakConstraintMatrixRT1 = !![0, -1, 0; 0, 0, -1]`；
  - `freeWeakConstraintMatrixRT1_kernel`：零边界面矩下弱散度约束核恰为常数压力；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：完整 boundary/gauge KKT、真实多胞全局装配、变系数、P3 误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b112 Goal Round 114 进展：自由内部通量质量矩阵 SPD（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceWeakNeumannKernel.lean`：
  - `freeFluxN_mulVec_injective`；
  - `freeMassMatrixRT1`；
  - `freeMassMatrixRT1_quadPosDef`：零边界面矩下自由内部通量质量矩阵
    为 2 维 SPD；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：完整 boundary/gauge KKT、真实多胞全局装配、变系数、P3 误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b113 Goal Round 115 进展：参考胞纯 Neumann gauge 双射（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferencePureNeumannGauge.lean` 并接入 `HOFVM.lean`：
  - 一般化 `gaugeSquareKKT_eq_zero_of_kernel_vec` 与
    `gaugeSquareKKT_bijective_of_kernel_vec`；
  - `referenceRT1_pureNeumann_gauge_bijective`：零边界面矩下自由内部 flux
    与常数压力核，以及 gauge 乘子组成的方阵 KKT 双射；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实多胞/共享面全局装配、变系数、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b114 Goal Round 116 进展：状态报告同步纯 Neumann gauge（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记 `ReferenceWeakNeumannKernel.lean` 的弱散度常数核与自由质量 SPD；
  - 登记 `ReferencePureNeumannGauge.lean` 的参考胞纯 Neumann gauge 双射；
  - 保留完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9127 jobs 成功；
- 仍待：真实多胞/共享面全局装配、变系数、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b115 Goal Round 117 进展：纯 Neumann gauge 任意 RHS 有解唯一（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePureNeumannGauge.lean`：
  - `referenceRT1_pureNeumann_gauge_exists_unique`：对方程右端任意 RHS，
    参考单胞纯 Neumann gauge 方阵 KKT 系统有唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实多胞/共享面全局装配、变系数、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b116 Goal Round 118 进展：状态报告同步 gauge 有解唯一性（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记 `referenceRT1_pureNeumann_gauge_exists_unique`；
  - 保留完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9127 jobs 成功；
- 仍待：真实多胞/共享面全局装配、变系数、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b117 Goal Round 119 进展：Piola 能量密度的点值公式（2026-12-17）

- 扩展 `AffinePiolaMeasure.lean` 与 `AffinePiolaRT2Measure.lean`：
  - `piolaEnergyDensity_affineMap`；
  - `piolaEnergyDensityRT2_affineMap`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实多胞/共享面全局装配、变系数、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b118 Goal Round 120 进展：RT2 弱散度常数核（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceWeakNeumannKernelRT2.lean` 并接入 `HOFVM.lean`：
  - `pressureMassMatrixP2`、`weakConstraintMatrixRT2`；
  - `freeFluxNRT2` 与 `freeWeakConstraintMatrixRT2`；
  - `freeWeakConstraintMatrixRT2_eq` 与 `freeWeakConstraintMatrixRT2_kernel`：
    零边界面矩下 RT2 自由弱散度约束的核恰为常数压力线；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT2 自由质量 SPD、RT2 gauge、实际多胞/共享面全局装配、变系数、
  P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b119 Goal Round 121 进展：RT2 自由内部通量质量矩阵 SPD（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceWeakNeumannKernelRT2.lean`：
  - `freeFluxNRT2_mulVec_injective`；
  - `freeMassMatrixRT2`；
  - `freeMassMatrixRT2_quadPosDef`：零边界面矩下 RT2 6 维自由内部通量质量
    矩阵 SPD；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT2 gauge、实际多胞/共享面全局装配、变系数、P3 误差阶、P4 收敛与
  P5 完整桥。

### 0.9b120 Goal Round 122 进展：RT2 纯 Neumann gauge 双射（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePureNeumannGauge.lean`：
  - `referenceRT2_pureNeumann_gauge_bijective`；
  - `referenceRT2_pureNeumann_gauge_exists_unique`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：实际多胞/共享面全局装配、变系数、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b121 Goal Round 123 进展：r=1/r=2 局部 KKT 有解唯一（2026-12-17）

- 扩展 `LocalConstraintRT1.lean` 与 `ReferenceRT2KKT.lean`：
  - `referenceRT1_kktMap_exists_unique`；
  - `referenceRT2_kktMap_exists_unique`；
  - 任意 RHS 下参考 r=1/r=2 局部混合 KKT 有唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实多胞/共享面全局装配、一般变系数、P3 误差阶、P4 收敛与
  P5 完整桥。

### 0.9b122 Goal Round 124 进展：仿射像三角形体积（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTriangleVolume.lean`：
  - `volume_affineImage_referenceTriangleSetFin_real`：
    仿射像三角形体积为 `|det J|/2`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实多胞/全局装配、变系数、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9b123 Goal Round 125 进展：仿射像 P1 Taylor 逼近（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceAffineTaylorApprox.lean` 并接入 `HOFVM.lean`：
  - `referenceP1ScalarPoly` 与 `eval_referenceP1ScalarPoly`；
  - `affineImage_P1_taylor_L2_le`：物理仿射像上由 `piolaPressure` 运输的一阶
    Taylor 压力满足实际 L2 误差界；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT flux 版本、真实多胞/全局装配、变系数、P3/P4 收敛与 P5 完整桥。

### 0.9b124 Goal Round 126 进展：仿射像 P2 Taylor 逼近（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceAffineTaylorApprox.lean`：
  - `referenceP2ScalarPoly` 与 `eval_referenceP2ScalarPoly`；
  - `affineImage_P2_taylor_L2_le`：物理仿射像上二阶 Taylor 压力的实际 L2
    逼近界；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT flux 版本、真实多胞/全局装配、变系数、P3/P4 收敛与 P5 完整桥。

### 0.9b125 Goal Round 127 进展：状态报告同步仿射 Taylor 逼近（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记 `ReferenceAffineTaylorApprox.lean` 的仿射像 P1/P2 Taylor 压力实际 L2
    逼近界；
  - 保留完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9129 jobs 成功；
- 仍待：RT flux 版本、真实多胞/全局装配、变系数、P3/P4 收敛与 P5 完整桥。

### 0.9b126 Goal Round 128 进展：参考三角形紧性（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTriangleVolume.lean`：
  - `referenceTriangleSetFin_isCompact`：参考三角形紧致；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT flux 版本、真实多胞/全局装配、变系数、P3/P4 收敛与 P5 完整桥。

### 0.9b127 Goal Round 129 进展：状态报告同步测度结果（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记参考三角形有限/紧性与仿射像体积 `|det J|/2`；
  - 保留完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9129 jobs 成功；
- 仍待：RT flux 版本、真实多胞/全局装配、变系数、P3/P4 收敛与 P5 完整桥。

### 0.9b128 Goal Round 130 进展：状态报告同步 RT2 gauge 与弱核（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记 r=1/r=2 纯 Neumann gauge 双射与任意 RHS 有解唯一；
  - 登记 r=2 弱散度常数核与自由内部通量质量 SPD；
  - 保留完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9129 jobs 成功；
- 仍待：RT flux 版本、真实多胞/全局装配、变系数、P3/P4 收敛与 P5 完整桥。

### 0.9b129 Goal Round 131 进展：2×2 矩阵范数估计（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceMatrixNorm.lean` 并接入 `HOFVM.lean`：
  - `matrixNormSq2`；
  - `matrixNormSq2_mulVec_sq_le`：
    `∑ j, (J.mulVec x j)² ≤ ||J||_F² (x₀²+x₁²)`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT flux 仿射 Taylor 版本、真实多胞/全局装配、变系数、P3/P4 收敛与
  P5 完整桥。

### 0.9b130 Goal Round 132 进展：仿射像 RT1 flux Taylor 逼近（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceAffineRT1Taylor.lean` 并接入 `HOFVM.lean`：
  - `piolaSmoothFlux`、`rt1FieldComponent`；
  - `affineImage_RT1_taylor_L2_le`：参考 RT1 Taylor 场经 Piola 运输到仿射像后，
    物理 L2 误差由参考 Taylor 误差与 Jacobian Frobenius 范数控制；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实多胞/共享面全局装配、变系数、P3 全局误差阶、P4 收敛与 P5 完整桥。

### 0.9b131 Goal Round 133 进展：仿射像 RT2 flux Taylor 逼近（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceAffineRT2Taylor.lean` 并接入 `HOFVM.lean`：
  - `rt2FieldComponent`；
  - `affineImage_RT2_taylor_L2_le`：RT2 二阶 Taylor 场经仿射 Piola 运输后的
    物理 L2 误差界；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实多胞/共享面全局装配、变系数、P3 全局误差阶、P4 收敛与 P5 完整桥。

### 0.9b132 Goal Round 134 进展：有限 patch Taylor 误差和（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceFinitePatchTaylor.lean` 并接入 `HOFVM.lean`：
  - `finite_patch_RT1_taylor_L2_le`；
  - `finite_patch_RT2_taylor_L2_le`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格拓扑、共享面约束、变系数、P3 全局误差阶、P4 收敛与 P5 完整桥。

### 0.9b133 Goal Round 135 进展：状态报告同步 RT flux Taylor 与 patch 求和（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记仿射 Piola RT1/RT2 Taylor flux 实际 L2 误差界；
  - 登记有限胞 RT1/RT2 Taylor 误差求和；
  - 保留完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9133 jobs 成功；
- 仍待：真实网格拓扑、共享面约束、变系数、P3 全局误差阶、P4 收敛与 P5 完整桥。

### 0.9b134 Goal Round 136 进展：双胞 KKT 有解唯一（2026-12-17）

- 扩展 `TwoCellKKT.lean` 与 `TwoCellRT2KKT.lean`：
  - `twoCellKKTFull_exists_unique`；
  - `twoCellRT2KKT_exists_unique`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格 incidence、共享面物理 Piola、边界/gauge、P3 全局误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b135 Goal Round 137 进展：状态报告同步矩阵范数与双胞唯一解（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记 2×2 矩阵范数估计；
  - 登记 r=2 双胞共享面 KKT 任意 RHS 有解唯一；
  - 保留完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9133 jobs 成功；
- 仍待：真实网格 incidence、共享面物理 Piola、边界/gauge、P3 全局误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b136 Goal Round 138 进展：PFRTTri 禁用项审计（2026-12-17）

- 对 `HOFVM/PFRTTri/**/*.lean` 检索 `sorry`/`admit`/`native_decide`/自定义 `axiom`：
  无匹配；
- 运行 `python3 scripts/lean_verify.py check HOFVM/PFRTTri/ReferenceAffineRT1Taylor.lean`：
  PASS（placeholders/axioms 0）；
- 最新 `lake build HOFVM` 为 9133 jobs 成功；
- 仍待：真实网格 incidence、共享面物理 Piola、边界/gauge、P3 全局误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b137 Goal Round 139 进展：有限 patch 压力 Taylor 误差和（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceFinitePatchTaylor.lean`：
  - `finite_patch_P1_pressure_taylor_L2_le`；
  - `finite_patch_P2_pressure_taylor_L2_le`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格 incidence、共享面物理 Piola、边界/gauge、P3 全局误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b138 Goal Round 140 进展：状态报告同步有限 patch 压力误差和（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md`：
  - 登记有限胞 RT1/RT2 flux 与 P1/P2 pressure Taylor 误差界求和；
  - 保留完整 P3/P4/P5 未完成边界。
- 最新 `lake build HOFVM` 为 9133 jobs 成功；
- 仍待：真实网格 incidence、共享面物理 Piola、边界/gauge、P3 全局误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b139 Goal Round 141 进展：仿射 RT1 Taylor 界变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceAffineRT1Taylor.lean
  --find "≤ |J.det| * (1 / J.det ^ 2) * matrixNormSq2 J *" --replace "≤ 0 *"`：
  **MUTATION KILLED**（预期失败，错误定位到 `calc` step），确认该误差界定理不是
  空证明；
- 最新 `lake build HOFVM` 为 9133 jobs 成功；
- 仍待：真实网格 incidence、共享面物理 Piola、边界/gauge、P3 全局误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b140 Goal Round 142 进展：递归 Lean gate 全量审计通过（2026-12-17）

- 更新 `scripts/lean_verify.py`：
  - 文件发现改为递归 `HOFVM/**/*.lean`；
  - 修复带撇号定理名的 `#print axioms` 解析；
  - 跳过 `private` 辅助引理以避免批量 `#print axioms` 不可见名称；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 85；
  - Placeholders/axioms 0；
  - 488 theorems checked，0 failures；
  - 467 unconditional、21 conditional；
  - cross-file orphans 331（信息项）。
- 仍待：真实网格 incidence、共享面物理 Piola、边界/gauge、P3 全局误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b141 Goal Round 143 进展：矩阵因子化简与审计路径同步（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceMatrixNorm.lean`：
  - `abs_mul_one_div_sq_eq_one_div_abs`：`|d| * (1/d²) = 1/|d|`；
  - 标准三公理，`lake build HOFVM` 成功。
- 更新 `scripts/lean_verify.py` 的 theorem-tree 文件路径正则，支持
  `HOFVM/PFRTTri/...` 子目录登记统计；
- 仍待：真实网格 incidence、共享面物理 Piola、边界/gauge、P3 全局误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b142 Goal Round 144 进展：仿射 RT flux 界的简化因子版本（2026-12-17）

- 扩展 `ReferenceAffineRT1Taylor.lean` 与 `ReferenceAffineRT2Taylor.lean`：
  - `affineImage_RT1_taylor_L2_le_simplified`；
  - `affineImage_RT2_taylor_L2_le_simplified`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格 incidence、共享面物理 Piola、边界/gauge、P3 全局误差阶、
  P4 收敛与 P5 完整桥。

### 0.9b143 Goal Round 145 进展：均匀缩放局部收敛率（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceUniformScaling.lean` 并接入 `HOFVM.lean`：
  - `scaledReferenceField`、`contDiff_scaledReferenceField`、
    `iteratedFDeriv_scaledReferenceField` 与范数估计；
  - `uniformScaling_RT1_taylor_L2_le`：对固定光滑物理通量、均匀仿射缩放
    `J=hI`，Piola RT1 物理 L2 平方误差 `≤ (h^6/4)(M0²+M1²)`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格序列、共享面/边界/gauge、变系数、P4 全局收敛与 P5 完整桥。

### 0.9b144 Goal Round 146 进展：均匀缩放误差趋于零（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceUniformScaling.lean`：
  - `uniformScalingRT1Error`；
  - `uniformScaling_RT1_error_tendsto_zero`：若 `h_n→0` 且 `h_n>0`，则单胞
    Piola RT1 误差积分趋于 0；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格序列、共享面/边界/gauge、变系数、P4 全局收敛与 P5 完整桥。

### 0.9b145 Goal Round 147 进展：RT2 均匀缩放收敛率（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceUniformScaling.lean`：
  - `uniformScaling_RT2_taylor_L2_le`：RT2 物理 L2 平方误差 `O(h^8)`；
  - `uniformScaling_RT2_error_tendsto_zero`：`h_n→0` 时 RT2 误差趋于 0；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格序列、共享面/边界/gauge、变系数、P4 全局收敛与 P5 完整桥。

### 0.9b146 Goal Round 148 进展：均匀缩放压力 Taylor 收敛（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceUniformScaling.lean`：
  - `scaledPressureField` 及导数缩放/范数引理；
  - `uniformScaling_P1_pressure_taylor_L2_le`（`O(h^6)`）与
    `uniformScaling_P2_pressure_taylor_L2_le`（`O(h^8)`）；
  - `uniformScaling_P1_pressure_error_tendsto_zero` 与
    `uniformScaling_P2_pressure_error_tendsto_zero`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格序列、共享面/边界/gauge、变系数、P4 全局收敛与 P5 完整桥。

### 0.9b147 Goal Round 149 进展：递归 gate 全量通过 505 定理（2026-12-17）

- 调整 `scripts/lean_verify.py` 的根文件 Lean elaboration timeout 为 300 秒；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 86；
  - Placeholders/axioms 0；
  - 505 theorems checked，0 failures；
  - 484 unconditional、21 conditional；
  - theorem-tree sync files=86，missing_files=[]。
- 更新状态报告登记均匀缩放局部收敛结果；
- 仍待：真实网格序列、共享面/边界/gauge、变系数、P4 全局收敛与 P5 完整桥。

### 0.9b148 Goal Round 150 进展：均匀缩放压力界变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceUniformScaling.lean
  --find "≤ (h ^ 6 / (8 : ℝ)) * M ^ 2" --replace "≤ 0"`：
  **MUTATION KILLED**（预期失败），确认 P1 均匀缩放压力误差界定理不是空证明；
- 最新 `lake build HOFVM` 为 9134 jobs 成功；
- 仍待：真实网格序列、共享面/边界/gauge、变系数、P4 全局收敛与 P5 完整桥。

### 0.9b149 Goal Round 151 进展：物理局部守恒链接（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferencePhysicalConservation.lean` 并接入 `HOFVM.lean`：
  - `realVec` 与 `mapRatToReal_pderiv`；
  - `divVec_realVec`/`divVec_realVecRT2`；
  - `piolaPressure_one`；
  - `physical_local_flux_balanceRT1` 与 `physical_local_flux_balanceRT2`：
    Piola 物理通量散度的实际面积分等于参考面矩实际积分之和；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实物理边界法向积分、共享面组装、变系数、P4 全局收敛与 P5 完整桥。

### 0.9b150 Goal Round 152 进展：有限 patch 物理守恒（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePhysicalConservation.lean`：
  - `finite_patch_physical_measure_balanceRT1`；
  - `finite_patch_physical_measure_balanceRT2`；
  - 将单胞物理散度积分与实际面矩配对消去后，得到边界参考面矩之和；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实物理边界法向积分、真实共享面组装、变系数、P4 全局收敛与
  P5 完整桥。

### 0.9b151 Goal Round 153 进展：递归 gate 通过 513 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 87；
  - Placeholders/axioms 0；
  - 513 theorems checked，0 failures；
  - 490 unconditional、23 conditional；
  - theorem-tree sync files=87，missing_files=[]；
- 更新状态报告登记物理守恒结果；
- 仍待：真实物理边界法向积分、真实共享面组装、变系数、P4 全局收敛与
  P5 完整桥。

### 0.9b152 Goal Round 154 进展：禁用项扫描扩展与物理守恒变异测试（2026-12-17）

- 扩展 `scripts/lean_verify.py` 的占位/禁用项扫描，纳入 `native_decide`；
- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferencePhysicalConservation.lean
  --find "∑ x ∈ boundary, actualFaceMoment x.2 0 (basisLin (coeff x.1)) := by"
  --replace "0 := by"`：
  **MUTATION KILLED**（预期失败），确认有限 patch 物理守恒定理非空证明；
- 最新 `lake build HOFVM` 为 9135 jobs 成功；
- 仍待：真实物理边界法向积分、真实共享面组装、变系数、P4 全局收敛与
  P5 完整桥。

### 0.9b153 Goal Round 155 进展：Piola 压力/通量加性与常量作用（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferencePiolaAlgebra.lean` 并接入 `HOFVM.lean`：
  - `affinePullback_add`；
  - `piolaPressure_add`、`piolaFlux_add`；
  - `piolaPressure_const`、`piolaFlux_zero`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实物理边界法向积分、真实共享面组装、变系数、P4 全局收敛与
  P5 完整桥。

### 0.9b154 Goal Round 156 进展：Piola 压力数乘齐性（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePiolaAlgebra.lean`：
  - `affinePullback_smul`；
  - `piolaPressure_smul`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实物理边界法向积分、真实共享面组装、变系数、P4 全局收敛与
  P5 完整桥。

### 0.9b155 Goal Round 157 进展：Piola 通量数乘齐性（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePiolaAlgebra.lean`：
  - `piolaFlux_smul`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实物理边界法向积分、真实共享面组装、变系数、P4 全局收敛与
  P5 完整桥。

### 0.9b156 Goal Round 158 进展：递归 gate 通过 521 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 88；
  - Placeholders/axioms 0；
  - 521 theorems checked，0 failures；
  - 498 unconditional、23 conditional；
  - theorem-tree sync files=88，missing_files=[]；
- 更新状态报告登记 Piola 代数结果；
- 仍待：真实物理边界法向积分、真实共享面组装、变系数、P4 全局收敛与
  P5 完整桥。

### 0.9b157 Goal Round 159 进展：双胞物理共享面守恒（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePhysicalConservation.lean`：
  - `two_cell_physical_flux_balanceRT1`；
  - `two_cell_physical_flux_balanceRT2`；
  - 显式双胞共享面配对消去，得到外边界参考面矩之和；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：物理边界法向积分、真实网格共享面几何组装、变系数、P4 全局收敛与
  P5 完整桥。

### 0.9b158 Goal Round 160 进展：平移缩放有限 patch 收敛（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceTranslatedScaling.lean` 并接入 `HOFVM.lean`：
  - `translatedReferenceField` 与平移缩放导数引理；
  - `translatedUniformScaling_RT1_taylor_L2_le`；
  - `finite_patch_translatedUniformScaling_RT1_error_tendsto_zero`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：胞数随 h 增长的网格序列、覆盖固定区域的全局 P4 收敛、共享面几何、
  变系数与 P5 完整桥。

### 0.9b159 Goal Round 161 进展：平移缩放 P1 压力有限 patch 收敛（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceTranslatedPressureScaling.lean` 并接入
  `HOFVM.lean`：
  - `translatedPressureField` 与导数缩放引理；
  - `translatedUniformScaling_P1_pressure_taylor_L2_le`；
  - `finite_patch_translatedUniformScaling_P1_error_tendsto_zero`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：P2 压力平移缩放、胞数随 h 增长的网格序列、全局 P4 收敛、共享面几何、
  变系数与 P5 完整桥。

### 0.9b160 Goal Round 162 进展：平移缩放 P2 压力有限 patch 收敛（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTranslatedPressureScaling.lean`：
  - `translatedUniformScaling_P2_pressure_taylor_L2_le`；
  - `finite_patch_translatedUniformScaling_P2_error_tendsto_zero`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：胞数随 h 增长的网格序列、全局 P4 收敛、共享面几何、变系数与
  P5 完整桥。

### 0.9b161 Goal Round 163 进展：平移缩放 RT2 通量有限 patch 收敛（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTranslatedScaling.lean`：
  - `translatedUniformScaling_RT2_taylor_L2_le`；
  - `finite_patch_translatedUniformScaling_RT2_error_tendsto_zero`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：胞数随 h 增长的网格序列、全局 P4 收敛、共享面几何、变系数与
  P5 完整桥。

### 0.9b162 Goal Round 164 进展：递归 gate 通过 537 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 90；
  - Placeholders/axioms 0；
  - 537 theorems checked，0 failures；
  - 514 unconditional、23 conditional；
  - theorem-tree sync files=90，missing_files=[]；
- 更新状态报告登记平移缩放四类误差收敛；
- 仍待：胞数随 h 增长的网格序列、全局 P4 收敛、共享面几何、变系数与
  P5 完整桥。

### 0.9b163 Goal Round 165 进展：有限 patch 六项误差联合收敛（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceFinitePatchConvergence.lean` 并接入 `HOFVM.lean`：
  - `finite_patch_translatedUniformScaling_total_error_tendsto_zero`；
  - 将 RT1/RT2 flux 与 P1/P2 pressure 的双分量误差合并，随 `h→0` 同时趋于 0；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：胞数随 h 增长的网格序列、全局 P4 收敛、共享面几何、变系数与
  P5 完整桥。

### 0.9b164 Goal Round 166 进展：网格计数条件下的增殖 patch 收敛（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceGrowingPatchConvergence.lean` 并接入
  `HOFVM.lean`：
  - `growing_patch_translatedUniformScaling_RT1_error_tendsto_zero`；
  - 在显式网格计数条件 `N_n h_n² ≤ C` 下，RT1 误差和由 `O(h⁴)` 上界控制并趋于 0；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实几何覆盖/不交、完整网格生成、共享面几何、变系数与 P5 完整桥。

### 0.9b165 Goal Round 167 进展：递归 gate 通过 539 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 92；
  - Placeholders/axioms 0；
  - 539 theorems checked，0 failures；
  - 516 unconditional、23 conditional；
  - theorem-tree sync files=92，missing_files=[]；
- 更新状态报告登记增殖 patch 收敛；
- 仍待：真实几何覆盖/不交、完整网格生成、共享面几何、变系数与 P5 完整桥。

### 0.9b166 Goal Round 168 进展：增殖 patch 收敛界变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceGrowingPatchConvergence.lean
  --find "C * (((M0 ^ 2 + M1 ^ 2) / 4) * (hs n) ^ 4)" --replace "0"`：
  **MUTATION KILLED**（预期失败），确认显式网格计数条件下的收敛界并非空证明；
- 最新 `lake build HOFVM` 为 9140 jobs 成功；
- 仍待：真实几何覆盖/不交、完整网格生成、共享面几何、变系数与 P5 完整桥。

### 0.9b167 Goal Round 169 进展：增殖 patch 六项误差联合收敛（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceGrowingPatchTotalConvergence.lean` 并接入
  `HOFVM.lean`：
  - `growing_patch_translatedUniformScaling_total_error_tendsto_zero`；
  - 在 `N_n h_n² ≤ C` 下，RT1/RT2 flux 与 P1/P2 pressure 双分量误差和同时趋于 0；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实几何覆盖/不交、完整网格生成、共享面几何、变系数与 P5 完整桥。

### 0.9b168 Goal Round 170 进展：递归 gate 通过 544 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 93；
  - Placeholders/axioms 0；
  - 544 theorems checked，0 failures；
  - 521 unconditional、23 conditional；
  - theorem-tree sync files=93，missing_files=[]；
- 更新状态报告登记增殖 patch 全分量联合收敛；
- 仍待：真实几何覆盖/不交、完整网格生成、共享面几何、变系数与 P5 完整桥。

### 0.9b169 Goal Round 171 进展：增殖 patch 全分量收敛界变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceGrowingPatchTotalConvergence.lean
  --find "C * ((hs n) ^ 4 * ((3 / 8 : ℝ) * (M02 ^ 2 + M12 ^ 2))"
  --replace "0 * ((hs n) ^ 4 * ((3 / 8 : ℝ) * (M02 ^ 2 + M12 ^ 2))"`：
  **MUTATION KILLED**（预期失败），确认六项误差联合收敛界并非空证明；
- 最新 `lake build HOFVM` 为 9141 jobs 成功；
- 仍待：真实几何覆盖/不交、完整网格生成、共享面几何、变系数与 P5 完整桥。

### 0.9b170 Goal Round 172 进展：假设账本补记 PFRTTri 分析层（2026-12-17）

- 在 `docs/assumption-ledger.md` 新增 §F：
  - 登记 Taylor 导数界、均匀缩放、平移中心、网格计数 `N_n h_n² ≤ C`、
    面配对反对称等显式 binder；
  - 明确 F4 计数假设和 F3 有限 patch 不能宣称为全局 P4；
- 最新 `lake build HOFVM` 为 9141 jobs 成功；
- 仍待：真实网格覆盖/不交、完整网格生成、共享面几何、变系数与 P5 完整桥。

### 0.9b171 Goal Round 173 进展：散度代数线性（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePiolaAlgebra.lean`：
  - `divVec_add`、`divVec_smul`、`divVec_zero`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实网格覆盖/不交、完整网格生成、共享面几何、变系数与 P5 完整桥。

### 0.9b172 Goal Round 174–175 进展：物理面矩草稿失败回滚（2026-12-17）

- 尝试新增 `ReferencePhysicalFaceMoment.lean`，把 Piola 物理面矩写为参考边上的
  1D 积分并化归到 `actualFaceMoment`；
- 局部矩阵恒等式 `piola_dot_cofactor` / `eval_piolaFlux_dot_cofactor` 可证，
  但 `fin_cases edge` 后积分目标中的 lambda 未 beta 归约导致 `rw` 失配；
- 按协议将失败写入 `docs/FAILURES-hofvm.md` 与
  `research/lean/proof_attempts.jsonl`，删除未提交草稿，工作区恢复 clean；
- 下一步：拆成三条边独立引理，先显式 `change` 被积函数再走 `piola_dot_cofactor`。

### 0.9b173 Goal Round 176 进展：P5 物理面矩逐边等式完成（2026-12-17）

- 按失败记录的下一步重构并新增 `HOFVM/PFRTTri/ReferencePhysicalFaceMoment.lean`：
  - `cofactor2`、`edgeParam`、`edgeMeasure`；
  - `piola_dot_cofactor` 与 `eval_piolaFlux_dot_cofactor`；
  - 三条边独立引理 `physicalFaceMoment_edge0/1/2`；
  - `physicalFaceMomentRT1_eq_actual`、`physicalFaceMomentRT2_eq_actual`；
  - 关键修正：物理通量在 `affineMapFin J v (edgeParam edge t)`（不是参考边点）
    处取值，并逐边而非一次 `fin_cases` 展开；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实共享面几何与完整边界装配、变系数与 P5 全局桥。

### 0.9b174 Goal Round 177 进展：单胞物理边界通量桥（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePhysicalFaceMoment.lean`：
  - `physical_local_flux_balance_physicalFaceRT1`；
  - `physical_local_flux_balance_physicalFaceRT2`；
  - 单胞物理散度积分等于 `physicalFaceMoment` 三条边之和；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实共享面 incidence、边界条件装配、变系数与 P5 全局桥。

### 0.9b175 Goal Round 178 进展：有限 patch 物理面矩守恒（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePhysicalFaceMoment.lean`：
  - `finite_patch_physical_measure_balance_physicalFaceRT1`；
  - `finite_patch_physical_measure_balance_physicalFaceRT2`；
  - 有限 patch 上内部面物理面矩配对消去，物理散度积分等于物理边界通量面矩之和；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实共享面 incidence 与边界条件装配、变系数与 P5 全局桥。

### 0.9b176 Goal Round 179 进展：递归 gate 通过 558 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 94；
  - Placeholders/axioms 0；
  - 558 theorems checked，0 failures；
  - 533 unconditional、25 conditional；
  - theorem-tree sync files=94，missing_files=[]；
- 更新状态报告登记物理面矩桥；
- 仍待：真实共享面 incidence 与边界条件装配、变系数与 P5 全局桥。

### 0.9b177 Goal Round 180 进展：双胞物理面矩边界通量守恒（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePhysicalFaceMoment.lean`：
  - `two_cell_physical_flux_balance_physicalFaceRT1`；
  - `two_cell_physical_flux_balance_physicalFaceRT2`；
  - 双胞共享面物理面矩消去后得到物理外边界通量之和；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实共享面几何 incidence、边界条件装配、变系数与 P5 全局桥。

### 0.9b178 Goal Round 181 进展：递归 gate 通过 560 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 94；
  - Placeholders/axioms 0；
  - 560 theorems checked，0 failures；
  - 535 unconditional、25 conditional；
  - theorem-tree sync files=94，missing_files=[]；
- 更新状态报告登记双胞物理面矩边界通量守恒；
- 仍待：真实共享面几何 incidence、边界条件装配、变系数与 P5 全局桥。

### 0.9b179 Goal Round 182 进展：物理面矩等式变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferencePhysicalFaceMoment.lean
  --find "= actualFaceMoment edge i q := by" --replace "= 0 := by"`：
  **MUTATION KILLED**（预期失败），确认物理面矩到实际参考面矩的等式并非空证明；
- 最新 `lake build HOFVM` 为 9142 jobs 成功；
- 仍待：真实共享面几何 incidence、边界条件装配、变系数与 P5 全局桥。

### 0.9b180 Goal Round 183 进展：README 当前构建/边界声明同步（2026-12-17）

- 更新 `HOFVM/README.md` 的 Build status：
  - 9142 jobs；
  - 递归 gate 94 files / 560 theorems / 0 failures；
- 明确真实网格生成/incidence、完整边界/gauge、变系数 `Λ(x)` 与全局
    P3/P4/P5 根定理仍未完成，不宣称完成；
- 仍待：真实共享面几何 incidence、边界条件装配、变系数与 P5 全局桥。

### 0.9b181 Goal Round 184 进展：状态报告写入最新递归 gate 计数（2026-12-17）

- 在 `research/lean/pf-rt-tri-lean-status-2026-12-16.md` 写入：
  - 递归 gate：94 files，560 theorems，0 failures，placeholders/axioms 0；
  - 仅标准三公理；
- 最新 `lake build HOFVM` 为 9142 jobs 成功；
- 仍待：真实共享面几何 incidence、边界条件装配、变系数与 P5 全局桥。

### 0.9b182 Goal Round 185 进展：物理面矩零场规则（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePhysicalFaceMoment.lean`：
  - `physicalFaceMoment_zero`：零参考向量场的物理面矩为零；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实共享面几何 incidence、边界条件装配、变系数与 P5 全局桥。

### 0.9b183 Goal Round 186 进展：递归 gate 通过 561 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 94；
  - Placeholders/axioms 0；
  - 561 theorems checked，0 failures；
  - 536 unconditional、25 conditional；
  - theorem-tree sync files=94，missing_files=[]；
- 状态报告 gate 计数更新为 561；
- 仍待：真实共享面几何 incidence、边界条件装配、变系数与 P5 全局桥。

### 0.9b184 Goal Round 187 进展：闭合 patch 物理守恒（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferencePhysicalFaceMoment.lean`：
  - `closed_patch_physical_measure_balance_physicalFaceRT1`；
  - `closed_patch_physical_measure_balance_physicalFaceRT2`；
  - 无边界闭合 patch 上内部物理面矩反对称消去，物理散度积分总和为 0；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实共享面几何 incidence、边界条件装配、变系数与 P5 全局桥。

### 0.9b185 Goal Round 188 进展：平面仿射直线零测度工具（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceLineMeasure.lean` 并接入 `HOFVM.lean`：
  - `volume_line_eq_zero`：非退化仿射直线 `{x | a x₀ + b x₁ = c}` 在
    `Fin 2 → ℝ` 上具有二维 Lebesgue 零测度；
  - 证明用 `LinearMap.ker`、`Measure.addHaar_submodule` 与平移不变性；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：由该工具推进真实三角网格覆盖/零测度交叠与全局 P4 收敛。

### 0.9b186 Goal Round 189 进展：参考三角形边集零测度（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceLineMeasure.lean`：
  - `volume_three_reference_lines_eq_zero`；
  - `volume_referenceTriangle_edges_eq_zero`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：仿射像边界的零测度、真实三角网格覆盖与内部零测度交叠、全局 P4 收敛。

### 0.9b187 Goal Round 190 进展：递归 gate 通过 566 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 95；
  - Placeholders/axioms 0；
  - 566 theorems checked，0 failures；
  - 539 unconditional、27 conditional；
  - theorem-tree sync files=95，missing_files=[]；
- 状态报告 gate 计数更新为 566；
- 仍待：真实三角网格覆盖、仿射边界零测度、变系数与 P4/P5 全局桥。

### 0.9b188 Goal Round 191 进展：仿射像边界零测度（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceLineMeasure.lean`：
  - `volume_affine_image_line_eq_zero`：仿射直线像零测度；
  - `volume_affine_image_referenceTriangle_edges_eq_zero`：参考三角形边集的
    仿射像零测度；
  - 证明用线性子空间零测度、平移不变性和显式仿射线方程；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实三角网格覆盖与内部零测度交叠、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b189 Goal Round 192 进展：参考三角形内部面积（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceLineMeasure.lean`：
  - `volume_referenceTriangleSetFin_sdiff_edges`：参考三角形去除三边后的实际二维
    面积为 `1/2`；
  - 使用 `measure_sdiff_null'` 与现有的三角形边零测度；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实三角网格覆盖与内部零测度交叠、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b190 Goal Round 193 进展：仿射三角形内部面积（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceLineMeasure.lean`：
  - `volume_affineImage_sdiff_edges_real`：仿射像三角形去除仿射像边后的实际
    二维面积为 `|det J|/2`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实三角网格覆盖与内部零测度交叠、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b191 Goal Round 194 进展：递归 gate 通过 570 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 95；
  - Placeholders/axioms 0；
  - 570 theorems checked，0 failures；
  - 543 unconditional、27 conditional；
  - theorem-tree sync files=95，missing_files=[]；
- 状态报告 gate 计数更新为 570；
- 仍待：真实三角网格覆盖、内部零测度交叠、共享面/边界装配、变系数与 P4/P5 全局桥。

### 0.9b192 Goal Round 195 进展：README 构建状态与几何工具同步（2026-12-17）

- 更新 `HOFVM/README.md` Build status：
  - 9143 jobs；
  - 递归 gate 95 files / 570 theorems / 0 failures；
  - 补充记录闭合 patch 物理守恒与平面直线/三角形零测度几何工具；
  - 保留真实网格、完整边界/gauge、变系数与全局 P3/P4/P5 未完成声明；
- 仍待：真实三角网格覆盖、内部零测度交叠、共享面/边界装配、变系数与全局桥。

### 0.9b193 Goal Round 196 进展：仿射像与边集可测性（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceLineMeasure.lean`：
  - `measurableSet_affineImage_referenceTriangleSetFin`；
  - `measurableSet_affineImage_referenceTriangle_edges`；
  - 用紧集在连续仿射映射下的像由 `IsCompact.image` 得到可测；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实三角网格覆盖与内部零测度交叠、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b194 Goal Round 197 进展：单位正方形双三角网格几何（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceSquareMesh.lean` 并接入 `HOFVM.lean`：
  - `unitSquare`、`upImage`、`downImage`；
  - `unitSquare_eq_union`：单位正方形为两个仿射参考三角形之并；
  - `upImage_inter_downImage_subset_diagonal` 与
    `volume_upImage_inter_downImage_eq_zero`：交集包含于对角线 `x₀+x₁=1`，
    测度为零；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b195 Goal Round 198 进展：递归 gate 通过 580 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 96；
  - Placeholders/axioms 0；
  - 580 theorems checked，0 failures；
  - 553 unconditional、27 conditional；
  - theorem-tree sync files=96，missing_files=[]；
- 状态报告 gate 计数更新为 580；
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b196 Goal Round 199 进展：单位正方形面积为 1（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareMesh.lean`：
  - `volume_unitSquare_real`：单位正方形实际二维测度为 1；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b197 Goal Round 200 进展：双三角网格积分分解（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareMesh.lean`：
  - `volume_upImage_real`、`volume_downImage_real`：两个单元面积均为 `1/2`；
  - `setIntegral_unitSquare_eq_sum`：正方形上的可积函数积分等于两个单元积分之和；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b198 Goal Round 201 进展：递归 gate 通过 584 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 96；
  - Placeholders/axioms 0；
  - 584 theorems checked，0 failures；
  - 557 unconditional、27 conditional；
  - theorem-tree sync files=96，missing_files=[]；
- 状态报告 gate 计数更新为 584；
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b199 Goal Round 202 进展：参考三角形包含与上三角单元恒等（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareMesh.lean`：
  - `referenceTriangleSetFin_subset_unitSquare`；
  - `upImage_eq_referenceTriangleSetFin`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b200 Goal Round 203 进展：下三角单元显式刻画（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareMesh.lean`：
  - `downImage_eq`：下三角单元等于正方形中 `x₀+x₁ ≥ 1` 的部分；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b201 Goal Round 204 进展：递归 gate 超时修复（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate` 时在 `#print axioms` 批量审计阶段
  触发 180 秒子进程超时（不是 Lean 定理失败）；
- 将 `scripts/lean_verify.py` 的批量 axiom 超时从 180 秒提高到 600 秒，
  单文件 `check` 的 Lean elaboration 超时从 120 秒提高到 300 秒；
- 本轮未重新完成全量 gate 运行，不宣称新的 gate PASS；下一次继续运行。

### 0.9b202 Goal Round 205 进展：递归 gate 通过 587 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 96；
  - Placeholders/axioms 0；
  - 587 theorems checked，0 failures；
  - 560 unconditional、27 conditional；
  - theorem-tree sync files=96，missing_files=[]；
  - 耗时 469.53s，600 秒批量审计超时设置生效；
- 状态报告 gate 计数更新为 587；
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b203 Goal Round 206 进展：分段函数的正方形积分分解（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareMesh.lean`：
  - `upDownPiecewise`；
  - `setIntegral_unitSquare_piecewise_eq_sum`：可积的上下单元分段函数在单位
    正方形上的积分等于两个单元积分之和；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b204 Goal Round 207 进展：分段积分分解变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceSquareMesh.lean
  --find "= (∫ y in upImage, fup y ∂volume)" --replace "= 0"`：
  **MUTATION KILLED**（预期失败），确认双三角网格分段积分分解并非空证明；
- 最新 `lake build HOFVM` 为 9144 jobs 成功；
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b205 Goal Round 208 进展：双胞 RT1 全局 L2 合并（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceSquareRT1Error.lean` 并接入 `HOFVM.lean`：
  - `rt1TaylorErrorFunction`：统一表示单个仿射 RT1 Taylor 误差积分项；
  - `Jdown_det_ne_zero`；
  - `two_cell_unitSquare_RT1_taylor_L2_le`：将单位正方形上下两个仿射 RT1
    Taylor 局部界合并为 `(Muu0²+Muu1²)/4 + (Mud0²+Mud1²)/4`；
  - 局部误差可积性目前作为显式假设 `hintUp`/`hintDown`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：消除可积性技术假设、多胞细化网格、共享面/边界装配、变系数与 P4/P5。

### 0.9b206 Goal Round 209 进展：消除双胞 RT1 可积性假设（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareRT1Error.lean`：
  - `affineMapFin_down_invFun`、`piolaSmoothFlux_one_zero_apply`、
    `piolaSmoothFlux_down_apply`；
  - `continuous_piolaSmoothFlux_one_zero`、`continuous_piolaSmoothFlux_down`、
    `continuous_rt1TaylorErrorFunction`；
  - `integrableOn_up_rt1TaylorErrorFunction`、`integrableOn_down_rt1TaylorErrorFunction`；
  - `two_cell_unitSquare_RT1_taylor_L2_le` 现在不再需要
    `hintUp`/`hintDown` 技术假设，局部误差在紧单元上可积由连续性推出；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b207 Goal Round 210 进展：双胞 P1 压力全局 L2 界（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceSquareP1Error.lean` 并接入 `HOFVM.lean`：
  - `p1TaylorErrorFunction`；
  - `continuous_p1TaylorErrorFunction`；
  - `integrableOn_up_p1TaylorErrorFunction`、
    `integrableOn_down_p1TaylorErrorFunction`；
  - `two_cell_unitSquare_P1_taylor_L2_le`：两个仿射 P1 压力 Taylor 局部界
    合并为 `Mup²/8 + Mdown²/8`，不含额外可积性假设；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b208 Goal Round 211 进展：双胞 P2 压力全局 L2 界（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceSquareP2Error.lean` 并接入 `HOFVM.lean`：
  - `p2TaylorErrorFunction`；
  - `continuous_p2TaylorErrorFunction`；
  - `integrableOn_up_p2TaylorErrorFunction`、
    `integrableOn_down_p2TaylorErrorFunction`；
  - `two_cell_unitSquare_P2_taylor_L2_le`：两个仿射 P2 压力 Taylor 局部界
    合并为 `Mup²/72 + Mdown²/72`，无额外可积性假设；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b209 Goal Round 212 进展：双胞 RT2 全局 L2 界（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceSquareRT2Error.lean` 并接入 `HOFVM.lean`：
  - `rt2TaylorErrorFunction`；
  - `continuous_rt2TaylorErrorFunction`；
  - `integrableOn_up_rt2TaylorErrorFunction`、
    `integrableOn_down_rt2TaylorErrorFunction`；
  - `two_cell_unitSquare_RT2_taylor_L2_le`：两个仿射 RT2 Taylor 局部界合并为
    `(Muu0²+Muu1²)/36 + (Mud0²+Mud1²)/36`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b210 Goal Round 213 进展：递归 gate 通过 610 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 100；
  - Placeholders/axioms 0；
  - 610 theorems checked，0 failures；
  - 583 unconditional、27 conditional；
  - theorem-tree sync files=100，missing_files=[]；
- 状态报告 gate 计数更新为 610；
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b211 Goal Round 214 进展：状态报告同步近期资产（2026-12-17）

- 在 `research/lean/pf-rt-tri-lean-status-2026-12-16.md` 新增 §7，
  记录 Round 188–213 的几何测度工具、单位正方形双三角网格、四种二维
  双胞全局 P3 L2 界，并保留多胞网格、边界装配、变系数与全局 P4/P5
  未完成清单；
- 提交记录。

### 0.9b212 Goal Round 215 进展：单位正方形紧性与可测性（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareMesh.lean`：
  - `unitSquare_eq_Icc`；
  - `isCompact_unitSquare`；
  - `measurableSet_unitSquare`；
  - 原有单位正方形体积证明复用 `unitSquare_eq_Icc`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、共享面/边界装配、变系数与全局 P4/P5。

### 0.9b213 Goal Round 216 进展：双胞正方形物理守恒实例（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceSquareConservation.lean` 并接入 `HOFVM.lean`：
  - `squareJ`、`squareV`、`squareJ_det_pos`；
  - `two_cell_unitSquare_physical_flux_balanceRT1` 与
    `two_cell_unitSquare_physical_flux_balanceRT2`：将通用双胞物理守恒实例化到
    两个三角形覆盖的单位正方形；共享对角线为 edge 1，在显式 `hshare` 条件下
    消去；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：一般网格 incidence、边界条件装配、变系数与全局 P4。

### 0.9b214 Goal Round 217 进展：单位正方形外边界零测度（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareMesh.lean`：
  - `volume_unitSquare_edges_eq_zero`：单位正方形四条外边界组成的集合具有
    二维零测度；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、完整边界条件装配、变系数与全局 P4/P5。

### 0.9b215 Goal Round 218 进展：递归 gate 通过 617 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 101；
  - Placeholders/axioms 0；
  - 617 theorems checked，0 failures；
  - 590 unconditional、27 conditional；
  - theorem-tree sync files=101，missing_files=[]；
- 状态报告 gate 计数更新为 617；
- 仍待：多胞细化网格、完整边界条件装配、变系数与全局 P4/P5。

### 0.9b216 Goal Round 219 进展：非零共享面对消 RT1 系数（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareConservation.lean`：
  - `squareSharedCancelCoeff`：含非零系数的 RT1 系数；
  - `basisLin_squareSharedCancelCoeff_sum_zero`；
  - `actualFaceMoment_squareSharedCancelCoeff`；
  - `squareSharedCancelCoeff_one` 与 `squareSharedCancelCoeff_hshare`：
    确认该非零系数满足共享对角线消去条件；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：一般网格 incidence、完整边界条件、变系数与全局 P4。

### 0.9b217 Goal Round 220 进展：非零共享面对消 RT2 系数（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareConservation.lean`：
  - `squareSharedCancelCoeffRT2`；
  - `basisLinRT2_squareSharedCancelCoeff_sum_zero`；
  - `actualFaceMomentRT2_squareSharedCancelCoeff`；
  - `squareSharedCancelCoeffRT2_one` 与
    `squareSharedCancelCoeffRT2_hshare`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：一般网格 incidence、完整边界条件、变系数与全局 P4。

### 0.9b218 Goal Round 221 进展：非零 RT1/RT2 显式守恒推论（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareConservation.lean`：
  - `two_cell_unitSquare_physical_flux_balanceRT1_sharedCancel`；
  - `two_cell_unitSquare_physical_flux_balanceRT2_sharedCancel`；
  - 将非零共享面对消系数直接代入双胞物理守恒定理；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：一般网格 incidence、完整边界条件、变系数与全局 P4。

### 0.9b219 Goal Round 222 进展：双胞 RT1 全局界变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceSquareRT1Error.lean
  --find "≤ (Muu0 ^ 2 + Muu1 ^ 2) / 4 + (Mud0 ^ 2 + Mud1 ^ 2) / 4" --replace "≤ 0"`：
  **MUTATION KILLED**（预期失败）；
- 确认双胞 RT1 全局 L2 界不是空证明；
- 仍待：一般网格 incidence、完整边界条件、变系数与全局 P4。

### 0.9b220 Goal Round 223 进展：双胞 P1 全局界变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceSquareP1Error.lean
  --find "≤ Mup ^ 2 / 8 + Mdown ^ 2 / 8" --replace "≤ 0"`：
  **MUTATION KILLED**（预期失败）；
- 确认双胞 P1 压力全局 L2 界不是空证明；
- 仍待：一般网格 incidence、完整边界条件、变系数与全局 P4。

### 0.9b221 Goal Round 224 进展：P2/RT2 全局界变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceSquareP2Error.lean
  --find "≤ Mup ^ 2 / 72 + Mdown ^ 2 / 72" --replace "≤ 0"`：
  **MUTATION KILLED**；
- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceSquareRT2Error.lean
  --find "≤ (Muu0 ^ 2 + Muu1 ^ 2) / 36 + (Mud0 ^ 2 + Mud1 ^ 2) / 36" --replace "≤ 0"`：
  **MUTATION KILLED**；
- 四个双胞全局 L2 界（RT1/RT2/P1/P2）均已有变异测试记录；
- 仍待：一般网格 incidence、完整边界条件、变系数与全局 P4。

### 0.9b222 Goal Round 225 进展：递归 gate 通过 627 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 101；
  - Placeholders/axioms 0；
  - 627 theorems checked，0 failures；
  - 600 unconditional、27 conditional；
  - theorem-tree sync files=101，missing_files=[]；
- 状态报告 gate 计数更新为 627；
- 仍待：多胞细化网格、完整边界条件、变系数与全局 P4/P5。

### 0.9b223 Goal Round 226 进展：正方形对角线零测度与去对角线面积（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareMesh.lean`：
  - `volume_unitSquare_diagonal_eq_zero`；
  - `volume_unitSquare_sdiff_diagonal_real`：单位正方形去除对角线后实际面积为 1；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、完整边界条件、变系数与全局 P4/P5。

### 0.9b224 Goal Round 227 进展：双胞交集恰好为对角线段（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareMesh.lean`：
  - `upImage_inter_downImage_eq_diagonal`：上、下三角单元交集恰好是单位
    正方形中 `x₀+x₁=1` 的对角线段；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：多胞细化网格、完整边界条件、变系数与全局 P4/P5。

### 0.9b225 Goal Round 228 进展：递归 gate 通过 630 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 101；
  - Placeholders/axioms 0；
  - 630 theorems checked，0 failures；
  - 603 unconditional、27 conditional；
  - theorem-tree sync files=101，missing_files=[]；
- 状态报告 gate 计数更新为 630；
- 仍待：多胞细化网格、完整边界条件、变系数与全局 P4/P5。

### 0.9b226 Goal Round 229 进展：去外边界后的单位正方形面积（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareMesh.lean`：
  - `volume_unitSquare_sdiff_edges_real`：单位正方形去除四条外边界后的实际
    面积为 1；
  - 标准三公理，`lake build HOFVM` 成功；
- 已启动独立审查子代理 `pfrttri-reviewer`，审查几何/全局 L2/守恒定理的假设
  与陈述完整性。

### 0.9b227 Goal Round 229 补充：独立审查与文档/实例修正（2026-12-17）

- 独立审查确认几何零测度、双三角积分分解、四个全局平方 L2 界常数、
  `hshare` 符号条件及当前不完整声明均一致；
- 修正 `ReferenceSquareRT1Error.lean` 中关于“仍保留可积性假设”的过时
  docstring（该假设已在 Round 209 消除）；
- 为共享面消去增加真正的非零异号面矩系数对：
  - `squareSharedPosCoeff` / `squareSharedNegCoeff`，其 RT1 共享面矩分别为
    `+1/2` 与 `-1/2`，满足 `squareSharedPosCoeff_hshare`；
  - `squareSharedPosCoeffRT2` / `squareSharedNegCoeffRT2`，其 RT2 共享面矩分别
    为 `+1/2` 与 `-1/2`，满足 `squareSharedPosCoeffRT2_hshare`；
- 标准三公理，`lake build HOFVM` 成功。

### 0.9b228 Goal Round 230 进展：递归 gate 通过 641 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 101；
  - Placeholders/axioms 0；
  - 641 theorems checked，0 failures；
  - 614 unconditional、27 conditional；
  - theorem-tree sync files=101，missing_files=[]；
- 状态报告 gate 计数更新为 641；
- 仍待：一般网格 incidence、完整边界条件、变系数与全局 P4/P5。

### 0.9b229 Goal Round 231 进展：异号共享面矩显式守恒定理（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceSquareConservation.lean`：
  - `two_cell_unitSquare_physical_flux_balanceRT1_oppositeMoments`；
  - `two_cell_unitSquare_physical_flux_balanceRT2_oppositeMoments`；
  - 对应共享面对矩分别为 `+1/2` 与 `-1/2` 的非零系数对，给出实际
    守恒等式；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：一般网格 incidence、完整边界条件、变系数与全局 P4。

### 0.9b230 Goal Round 232 进展：异号面矩守恒定理变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceSquareConservation.lean
  --find "squareSharedPosCoeff squareSharedNegCoeff squareSharedPosCoeff_hshare"
  --replace "squareSharedPosCoeff squareSharedPosCoeff squareSharedPosCoeff_hshare"`：
  **MUTATION KILLED**；
- 确认显式异号面矩守恒定理依赖非零异号系数对，并非空证明；
- 仍待：一般网格 incidence、完整边界条件、变系数与全局 P4。

### 0.9b231 Goal Round 233 进展：双胞物理场耦合 RT 误差界（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceSquareRTPhysicalError.lean` 并接入 `HOFVM.lean`：
  - `norm_iteratedFDeriv_translatedReferenceField_neg_one`；
  - `two_cell_unitSquare_RT1_physical_taylor_L2_le`；
  - `two_cell_unitSquare_RT2_physical_taylor_L2_le`；
  - 上单元使用物理场本身，下单元使用拉回场
    `translatedReferenceField (1,1) (-1) u`，即 `u ↦ -u(1-x)`；
    同一全局导数界控制两胞，RT1/RT2 全局平方 L2 Taylor 界分别为
    `(M0²+M1²)/2` 与 `(M0²+M1²)/18`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实 RT 插值/离散解算子链接、网格细化、边界条件与 P4/P5。

### 0.9b232 Goal Round 234 进展：双胞物理场耦合压力界（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceSquarePPhysicalError.lean` 并接入 `HOFVM.lean`：
  - `norm_iteratedFDeriv_down_pullback_le`；
  - `two_cell_unitSquare_P1_physical_taylor_L2_le`：`M²/4`；
  - `two_cell_unitSquare_P2_physical_taylor_L2_le`：`M²/36`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实插值/离散解算子、网格细化、边界条件与 P4/P5。

### 0.9b233 Goal Round 235 进展：递归 gate 通过 649 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 103；
  - Placeholders/axioms 0；
  - 649 theorems checked，0 failures；
  - 622 unconditional、27 conditional；
  - theorem-tree sync files=103，missing_files=[]；
- 状态报告 gate 计数更新为 649；
- 仍待：一般网格 incidence、边界条件、变系数与全局 P4/P5。

### 0.9b234 Goal Round 236 进展：物理场耦合 RT1 界变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceSquareRTPhysicalError.lean
  --find "≤ (M0 ^ 2 + M1 ^ 2) / 2" --replace "≤ 0"`：
  **MUTATION KILLED**；
- 确认物理场耦合 RT1 全局界不是空证明；
- 仍待：一般网格 incidence、边界条件、变系数与全局 P4/P5。

### 0.9b235 Goal Round 237 进展：物理场耦合 P1 界变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceSquarePPhysicalError.lean
  --find "≤ M ^ 2 / 4" --replace "≤ 0"`：
  **MUTATION KILLED**；
- 确认物理场耦合 P1 全局界不是空证明；
- 仍待：一般网格 incidence、边界条件、变系数与全局 P4/P5。

### 0.9b236 Goal Round 238 进展：报告同步耦合界与独立审查（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md` §7：
  - gate 更新为 103 files / 649 theorems；
  - 记录物理场耦合 RT1/RT2/P1/P2 全局界、显式异号面矩守恒定理；
  - 记录独立审查结论、已修正的文档/实例问题及变异测试结果；
  - 保留多胞细化、边界条件、变系数与全局 P4/P5 未完成清单。

### 0.9b237 Goal Round 239 进展：二进细分第一角子三角形（2026-12-17）

- 新增 `HOFVM/PFRTTri/ReferenceTriangleSubdivision.lean` 并接入 `HOFVM.lean`：
  - `triHalfMap`：`x ↦ x/2` 的仿射映射；
  - `triHalfMap_image_subset`：其像包含于参考三角形；
  - `volume_triHalfMap_image_real`：角子三角形实际面积为 `1/8`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：四子三角形完整覆盖、递归网格、边界条件、变系数与全局 P4/P5。

### 0.9b238 Goal Round 240 进展：二进四个子三角形映射（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTriangleSubdivision.lean`：
  - `triBMatrix` / `triBMap` / `triBMap_apply`；
  - `triCMatrix` / `triCMap` / `triCMap_apply`；
  - `triMMatrix` / `triMMap` / `triMMap_apply`；
  - 四个子三角形映射均已有坐标公式；标准三公理，`lake build HOFVM` 成功。
- 仍待：四子覆盖/零测度交叠、递归网格、边界条件、变系数与全局 P4/P5。

### 0.9b239 Goal Round 241 进展：二进子三角形包含关系（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTriangleSubdivision.lean`：
  - `triBMap_image_subset`；
  - `triCMap_image_subset`；
  - `triMMap_image_subset`；
  - 与已有 `triHalfMap_image_subset` 合并后，四子三角形均包含于参考三角形；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：四子覆盖/零测度交叠、递归网格、边界条件、变系数与全局 P4/P5。

### 0.9b240 Goal Round 242 进展：参考三角形四子覆盖（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTriangleSubdivision.lean`：
  - `referenceTriangle_cover_four`：四个二进子三角形像的并等于参考三角形；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：四子零测度交叠、递归网格、边界条件、变系数与全局 P4/P5。

### 0.9b241 Goal Round 243 进展：递归 gate 通过 659 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 104；
  - Placeholders/axioms 0；
  - 659 theorems checked，0 failures；
  - 632 unconditional、27 conditional；
  - theorem-tree sync files=104，missing_files=[]；
- 状态报告 gate 计数更新为 659；
- 仍待：四子零测度交叠、递归网格、边界条件、变系数与全局 P4/P5。

### 0.9b242 Goal Round 244 进展：报告同步二进细分覆盖（2026-12-17）

- 更新 `research/lean/pf-rt-tri-lean-status-2026-12-16.md` §7：
  - 记录二进四个子三角形映射、包含关系与覆盖定理；
  - 记录角子三角形面积 `1/8`；
  - 保留四子零测度交叠、递归网格与全局 P4 未完成声明。

### 0.9b243 Goal Round 245 进展：二进覆盖定理变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceTriangleSubdivision.lean
  --find "triHalfMap '' referenceTriangleSetFin ∪ triBMap" --replace "∅ ∪ triBMap"`：
  **MUTATION KILLED**；
- 确认四子覆盖定理依赖角子三角形非空贡献，并非空证明；
- 仍待：四子零测度交叠、递归网格、边界条件、变系数与全局 P4/P5。

### 0.9b244 Goal Round 246 进展：报告 gate 计数同步（2026-12-17）

- 修正状态报告 §7 中滞后的 gate 计数：
  - 104 files；
  - 659 theorems；
  - theorem-tree sync files=104；
  - 仍保留二进四子覆盖与零测度交叠未完成声明。

### 0.9b245 Goal Round 247 进展：README 构建状态最新化（2026-12-17）

- 更新 `HOFVM/README.md` Build status：
  - `lake build HOFVM` 9152 jobs；
  - 递归 gate 104 files / 659 theorems / 0 failures；
  - 补充两胞正方形耦合 RT1/RT2/P1/P2 界与二进四子细分预备；
  - 保留真实网格、递归细化、完整边界/gauge、变系数与全局 P3/P4/P5
    未完成声明。

### 0.9b246 Goal Round 248 进展：物理场耦合 P2 界变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceSquarePPhysicalError.lean
  --find "≤ M ^ 2 / 36" --replace "≤ 0"`：
  **MUTATION KILLED**；
- 确认物理场耦合 P2 全局界不是空证明；
- 已启动第二轮独立审查子代理 `pfrttri-reviewer-2`，审查二进细分与物理场
  耦合界文件。

### 0.9b247 Goal Round 248 补充：第二轮审查与四子面积（2026-12-17）

- 第二轮独立审查确认耦合 RT/P 界的定义域、导数阶与常数正确，四子覆盖
  定理正确且不声称分区；指出假设账本滞后与 B/C/M 子面积未记录；
- 扩展 `ReferenceTriangleSubdivision.lean`：
  - `volume_triBMap_image_real`；
  - `volume_triCMap_image_real`；
  - `volume_triMMap_image_real`；
  - 四个二进子三角形面积均为 `1/8`；
- 更新 `docs/assumption-ledger.md` §F，新增 F7（全空间导数界）、F8
  （`hshare` 零阶面矩）与 F9（第一层二进覆盖无额外假设）；
- 标准三公理，`lake build HOFVM` 成功。

### 0.9b248 Goal Round 249 进展：递归 gate 通过 662 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 104；
  - Placeholders/axioms 0；
  - 662 theorems checked，0 failures；
  - 635 unconditional、27 conditional；
  - theorem-tree sync files=104，missing_files=[]；
- 状态报告 gate 计数更新为 662；
- 仍待：四子零测度交叠、递归网格、边界条件、变系数与全局 P4/P5。

### 0.9b249 Goal Round 250 进展：二进四子两两零测度交叠（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceTriangleSubdivision.lean`：
  - 四条顶点/边约束引理；
  - 六对两两交集零测度定理：
    `volume_triHalf_inter_triB_eq_zero`、
    `volume_triHalf_inter_triC_eq_zero`、
    `volume_triHalf_inter_triM_eq_zero`、
    `volume_triB_inter_triC_eq_zero`、
    `volume_triB_inter_triM_eq_zero`、
    `volume_triC_inter_triM_eq_zero`；
  - 第一层四子三角形形成 a.e. 分区；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归网格、共享面 incidence、边界条件、变系数与全局 P4/P5。

### 0.9b250 Goal Round 257 进展：同伦角子映射 B/C（2026-12-18）

- 扩展 `HOFVM/PFRTTri/ReferenceTriangleSubdivision.lean`：
  - `triQMap`：`v=(1/2,0)`、`J=(1/2)I`，坐标公式；
  - `triRMap`：`v=(0,1/2)`、`J=(1/2)I`，坐标公式；
  - 用于后续把四个二进子映射统一为标量同伦形式；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：同伦角映射与旧 B/C 图像相等、递归网格、边界条件与全局 P4/P5。

### 0.9b251 Goal Round 258 进展：同伦角映射与旧 B/C 图像等价（2026-12-18）

- 扩展 `HOFVM/PFRTTri/ReferenceTriangleSubdivision.lean`：
  - `mem_triBMap_image_of_half_le`、`triQMap_image_subset_region`、
    `triQMap_image_eq_triBMap_image`；
  - `mem_triCMap_image_of_half_le`、`triRMap_image_subset_region`、
    `triRMap_image_eq_triCMap_image`；
  - 确认标量同伦角映射与旧 B/C 子映射图像一致；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归网格、共享面 incidence、边界条件与全局 P4/P5。

### 0.9b252 Goal Round 258 补充：仿射映射保持零测度（2026-12-18）

- 扩展 `HOFVM/PFRTTri/ReferenceLineMeasure.lean`：
  - `volume_affine_image_null`：非退化仿射映射的像保持零测度；
  - 证明使用 `Measure.addHaar_image_linearMap`、行列式与平移不变性；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归网格、共享面 incidence、边界条件与全局 P4/P5。

### 0.9b253 Goal Round 259 进展：递归二进胞映射（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicMesh.lean` 并接入 `HOFVM.lean`：
  - `dyadicChildJ`、`dyadicChildV`、`dyadicChildMap` 及四个单步映射等式；
  - `affineMapFin_comp`：仿射映射复合公式；
  - 深度 `n` 胞索引 `Fin n → Fin 4`；
  - `dyadicJ`、`dyadicV`、`dyadicMap` 递归定义；
  - `dyadicMap_succ`：递归单步组合公式；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归覆盖/零测度交叠、共享面 incidence、边界条件与全局 P4/P5。

### 0.9b254 Goal Round 260 进展：递归映射顺序修正与子图像覆盖（2026-12-18）

- 修正 `ReferenceDyadicMesh.lean` 递归组合顺序为“父映射 ∘ 子映射”：
  `dyadicMap_succ` 现为
  `dyadicMap (n+1) c = fun x => dyadicMap n (tail c) (dyadicChildMap (c 0) x)`；
  `dyadicJ`/`dyadicV` 同步修正；
- 新增 `dyadicChildSet`、`dyadicChildSet_union` 与
  `dyadicChildSet_pairwise_null`：四个二进子映射图像覆盖参考三角形，任意
  两个不同子图像交叠零测度；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归层的覆盖/零测度交叠、共享面 incidence、边界条件与全局 P4/P5。

### 0.9b255 Goal Round 261 进展：递归二进覆盖（2026-12-18）

- 扩展 `HOFVM/PFRTTri/ReferenceDyadicMesh.lean`：
  - `dyadicChildSet_subset`；
  - `dyadicMap_zero_apply`；
  - `dyadicCellSet_subset`：任意深度、任意胞图像包含于参考三角形；
  - `dyadicCellSet_cover`：任意深度 `n` 的全部 `4^n` 个胞图像并集等于参考三角形；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归层两两零测度交叠、共享面 incidence、边界条件与全局 P4/P5。

### 0.9b256 Goal Round 262 进展：递归二进 a.e. 分区（2026-12-18）

- 扩展 `HOFVM/PFRTTri/ReferenceDyadicMesh.lean`：
  - `dyadicChildJ_det_ne_zero`、`dyadicJ_det_ne_zero`、`dyadicMap_injective`；
  - `dyadicCellSet_succ`：深度 `n+1` 胞图像为父胞图像下的一步子图像；
  - `dyadicCellSet_pairwise_null`：深度 `n` 任意两个不同胞图像交集零测度；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：共享面 incidence、边界条件、变系数与全局 P4/P5。

### 0.9b257 Goal Round 263 进展：有限 a.e. 分区积分分解（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceFinitePartition.lean` 并接入 `HOFVM.lean`：
  - `integrableOn_iUnion_finset`；
  - `setIntegral_iUnion_eq_sum_of_pairwise_null`：有限可测集族两两零测度交叠时，
    并集上的积分等于逐块积分之和；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归网格全局误差求和、共享面 incidence、边界条件与全局 P4/P5。

### 0.9b258 Goal Round 264 进展：递归胞 Jacobian 标量结构（2026-12-18）

- 扩展 `HOFVM/PFRTTri/ReferenceDyadicMesh.lean`：
  - `triMMatrix_scalar`；
  - `dyadicChildJ_eq`；
  - `dyadicSign` 递归定义；
  - `dyadicJ_eq`：任意深度 `n`、任意胞的 Jacobian 均为
    `dyadicSign n c * (1/2)^n • 1`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归网格全局误差求和、共享面 incidence、边界条件与全局 P4/P5。

### 0.9b259 Goal Round 265 进展：二进缩放导数界（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicScaling.lean` 并接入 `HOFVM.lean`：
  - `affineMapFin_scalar_apply`；
  - `iteratedFDeriv_affineMapFin_scalar`；
  - `norm_iteratedFDeriv_affineMapFin_scalar_le`；
  - `abs_dyadicSign`；
  - `dyadicMap_eq_scalar`；
  - `norm_iteratedFDeriv_dyadicMap_pullback_le`：递归深度 `d` 胞的拉回导数界为
    `((1/2)^d)^n M`；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：全局局部误差求和、共享面 incidence、边界条件与全局 P4/P5。

### 0.9b260 Goal Round 266 进展：二进 P1 压力局部和界（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicTaylor.lean` 并接入 `HOFVM.lean`：
  - `contDiff_affineMapFin`、`contDiff_dyadicMap`；
  - `dyadic_P1_pressure_sum_le`：用有限 patch P1 Taylor 定理与二进缩放
    导数界，给出深度 `d` 全部胞的 P1 压力平方误差之和界；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：全局误差函数装配、其他阶/向量局部和界、共享面 incidence、边界
  条件与全局 P4/P5。

### 0.9b261 Goal Round 267 进展：二进 P1 压力全局误差（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicGlobalP1.lean` 并接入 `HOFVM.lean`：
  - `dyadicCellSet_measurable`、`dyadicCellSet_compact`；
  - `integrableOn_indicator_dyadicCellSet`；
  - `dyadicP1GlobalError`；
  - `dyadicP1GlobalError_integral_eq_sum`；
  - `dyadicP1GlobalError_integral_le`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：显式 `tendsto_zero` 收敛定理、其他阶/向量全局误差、共享面 incidence、
  边界条件与全局 P4/P5。

### 0.9b262 Goal Round 268 进展：二进 P1 压力全局 P4 收敛（2026-12-18）

- 扩展 `HOFVM/PFRTTri/ReferenceDyadicGlobalP1.lean`：
  - `abs_det_dyadicJ`；
  - `dyadicP1GlobalError_integral_le_closed`：全局误差上界为
    `M²/8 * ((1/2)^d)^4`；
  - `dyadicP1GlobalError_integral_tendsto_zero`：随深度 `d → ∞` 全局
    P1 压力平方 L2 误差趋于 0；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：P2/RT1/RT2 二进全局收敛、共享面 incidence、完整边界条件、变系数与
  P5 全局桥。

### 0.9b263 Goal Round 264 补充：二进 P2 压力全局 P4 收敛（2026-12-18）

- 扩展 `HOFVM/PFRTTri/ReferenceDyadicTaylor.lean`：
  - `dyadic_P2_pressure_sum_le`（深度 `d` 全部胞的二进 P2 压力积分和界）；
- 新增 `HOFVM/PFRTTri/ReferenceDyadicGlobalP2.lean` 并接入 `HOFVM.lean`：
  - `dyadicP2GlobalError`、`dyadicP2GlobalError_integral_eq_sum`；
  - `dyadicP2GlobalError_integral_le_closed`：上界 `M²/72·((1/2)^d)^6`；
  - `dyadicP2GlobalError_integral_tendsto_zero`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT1/RT2 二进全局收敛、共享面 incidence、完整边界条件、变系数与 P5
  全局桥。

### 0.9b264 Goal Round 264 补充：递归 gate 通过 729 定理（2026-12-18）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 110；
  - Placeholders/axioms 0；
  - 729 theorems checked，0 failures；
  - 702 unconditional、27 conditional；
  - theorem-tree sync files=110，missing_files=[]；
- 更新 `HOFVM/README.md` Build status 与状态报告 §9：
  - `lake build HOFVM` 9158 jobs；
  - 递归二进 a.e. 分区、标量 Jacobian 与导数界；
  - 二进 P1/P2 压力全局 P4 收敛；
  - 明确 RT1/RT2 全局收敛、incidence、边界、变系数、P5 与最终 mutation
    记录仍未完成。

### 0.9b265 Goal Round 264 补充：二进 P1/P2 收敛变异测试（2026-12-18）

- 对 `ReferenceDyadicGlobalP1.lean` 的
  `dyadicP1GlobalError_integral_tendsto_zero` 做 `nhds 0 → nhds 1` 变异：
  **MUTATION KILLED**；
- 对 `ReferenceDyadicGlobalP2.lean` 的
  `dyadicP2GlobalError_integral_tendsto_zero` 做同类变异：
  **MUTATION KILLED**；
- 确认两条二进压力全局 P4 收敛定理不是空/弱证明；
- 仍待：RT1/RT2 二进全局收敛、共享面 incidence、完整边界、变系数、P5 与
  最终独立收口。

### 0.9b266 Goal Round 265 进展：二进 RT1 通量全局 P4 收敛（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicRT1.lean` 并接入 `HOFVM.lean`：
  - `norm_iteratedFDeriv_translatedReferenceField_abs_le`；
  - 标量仿射逆映射公式、标量 Piola RT1 平滑通量连续性；
  - `dyadic_RT1_flux_sum_le`；
  - `dyadicRT1GlobalError_integral_eq_sum`；
  - `dyadicRT1GlobalError_integral_le_closed`：上界
    `(M0²+M1²)/4·((1/2)^d)^4`；
  - `dyadicRT1GlobalError_integral_tendsto_zero`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：RT2 二进全局收敛、共享面 incidence、完整边界、变系数、P5 与最终
  独立收口。

### 0.9b267 Goal Round 265 进展：二进 RT2 通量全局 P4 收敛（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicRT2.lean` 并接入 `HOFVM.lean`：
  - `continuous_rt2TaylorErrorFunction_dyadic`；
  - `dyadic_RT2_flux_sum_le`；
  - `dyadicRT2GlobalError_integral_eq_sum`；
  - `dyadicRT2GlobalError_integral_le_closed`：上界
    `(M0²+M1²)/36·((1/2)^d)^6`；
  - `dyadicRT2GlobalError_integral_tendsto_zero`；
  - 标准三公理，`lake build HOFVM` 成功。
- 至此 RT1/RT2/P1/P2 四类物理场在递归二进网格上均有全局平方 L2
  泰勒误差趋于 0 的 P4 结果；
- 仍待：共享面 incidence、完整边界、变系数、P5 全局桥、mutation/gate
  更新与最终独立收口。

### 0.9b268 Goal Round 265 补充：RT1/RT2 收敛变异测试与 750 定理 gate（2026-12-18）

- 对 `ReferenceDyadicRT1.lean` / `ReferenceDyadicRT2.lean` 的
  `dyadicRT1GlobalError_integral_tendsto_zero` /
  `dyadicRT2GlobalError_integral_tendsto_zero` 做 `nhds 0 → nhds 1` 变异：
  均 **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 112；
  - Placeholders/axioms 0；
  - 750 theorems checked，0 failures；
  - 723 unconditional、27 conditional；
  - theorem-tree sync files=112，missing_files=[]；
- 更新 `HOFVM/README.md` 与状态报告 §10：
  - `lake build HOFVM` 9160 jobs；
  - 四类场（RT1/RT2/P1/P2）在递归二进网格上的分段 Taylor L2 误差收敛
    （非离散格式/一般网格根定理）；
- 仍待：共享面 incidence、完整边界、变系数、P5 全局桥与最终独立收口。

### 0.9b269 Goal Round 265 补充：二进收敛的紧性正则性去全局界（2026-12-18）

- 新增/改进：
  - `ReferenceDyadicScaling.lean`：`norm_iteratedFDeriv_dyadicMap_pullback_le_on`
    （导数界仅需在参考三角形上）；`exists_norm_iteratedFDeriv_bound_on_referenceTriangle`
    （由 `ContDiff` 与紧性自动取得 `M`）；
  - `ReferenceDyadicTaylor.lean`：P1/P2 局部和界仅需参考三角形上的导数界；
  - `ReferenceDyadicGlobalP1/P2` 与 `ReferenceDyadicRT1/RT2`：全局收敛定理均改为
    参考三角形上的导数界，并新增 `_of_contDiff` 无条件版本（无全局
    `Fin 2 → ℝ` 导数界假设）；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：共享面 incidence、完整边界、变系数、P5 全局桥、最终 gate 与独立
  收口。

### 0.9b270 Goal Round 265 补充：758 定理最终 gate 与正则性去全局界记录（2026-12-18）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 112；
  - Placeholders/axioms 0；
  - 758 theorems checked，0 failures；
  - 731 unconditional、27 conditional；
  - theorem-tree sync files=112，missing_files=[]；
- 更新 `HOFVM/README.md` 与状态报告 §10：
  - `lake build HOFVM` 9160 jobs；
  - 二进 P1/P2/RT1/RT2 收敛包括 `_of_contDiff` 版本（无全局导数界假设）；
- 仍待：共享面 incidence、完整边界、变系数、P5 全局桥、最终独立审查与
  收口。

### 0.9b271 Goal Round 266 补充：二进收敛独立审查（2026-12-18）

- 独立审查 `pfrttri-dyadic-reviewer` 结论：**无 blocker**；
  - 递归胞映射顺序、同深度 a.e. 分区、缩放导数界与闭式常数均正确；
  - `_on` 与 `_of_contDiff` 真正去掉了全局导数界假设；
  - P1/P2/RT1/RT2 全局误差确为参考三角形上的分段 Taylor L2 误差，
    RT 标量 Piola 拉回选择正确；
  - 主要 issue 是范围表述：这些定理不是离散格式/一般网格根定理；
- 本次处理：
  - `ReferenceDyadicRT1.lean` 新增显式标量 Piola 拉回恒等式
    `piolaSmoothFlux_scalar_translatedReferenceField`；
  - theorem-tree 111–118 行改写为“参考三角形自相似二进网格上的分段
    Taylor 误差收敛”，并同步 F9 为“同一深度”两两零测度交叠；
  - 状态报告与 handoff 同步限定 scope；
- 仍待：真实 RT/P 插值与离散解、共享面 incidence、完整边界、变系数、P5
  全局桥与最终收口。

### 0.9b272 Goal Round 266 补充：759 定理 gate 与审查修复记录（2026-12-18）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 112；
  - Placeholders/axioms 0；
  - 759 theorems checked，0 failures；
  - 732 unconditional、27 conditional；
  - theorem-tree sync files=112，missing_files=[]；
- 更新 README/状态报告计数，并保留独立审查的范围限定（参考三角形自相似
  二进网格分段 Taylor L2 收敛，非离散格式/一般网格根定理）；
- 仍待：真实插值/离散解、共享面 incidence、完整边界、变系数、P5 全局桥与
  最终收口。

### 0.9b273 Goal Round 267 进展：变系数 RT1 参考能量正性（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceVariableEnergyRT1.lean` 并接入 `HOFVM.lean`：
  - `rt1Eval0/rt1Eval1` 及连续性；
  - `rt1VarIntegrand`、`rt1VarEnergy`；
  - `rt1VarEnergy_pos`：连续四分量变系数若存在统一强制性 `α>0`，则任意
    非零 RT1 系数向量的参考二次能量严格为正；
  - 证明用 `rt1Energy_eq_volume_integral` 与 `rt1Energy_pos` 的
    `rt1Energy 1 0 1` 正性作下界；标准三公理，`lake build HOFVM` 成功。
- 假设 F10 已记账：统一下界尚未由点态 SPD + 紧性推出，尚未构造矩阵 `W` 或
  全局装配；
- 仍待：真实插值/离散解、共享面 incidence、完整边界、变系数矩阵 W/全局
  装配、P5 全局桥与最终收口。

### 0.9b274 Goal Round 267 补充：变系数能量正性变异测试与 762 定理 gate（2026-12-18）

- 对 `ReferenceVariableEnergyRT1.lean` 的 `rt1VarEnergy_pos` 做
  `0 < rt1VarEnergy ...` → `0 < 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 113；
  - Placeholders/axioms 0；
  - 762 theorems checked，0 failures；
  - 734 unconditional、28 conditional；
  - theorem-tree sync files=113，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：真实插值/离散解、共享面 incidence、完整边界、变系数矩阵 W/全局
  装配、P5 全局桥与最终收口。

### 0.9b275 Goal Round 268 进展：变系数 RT2 参考能量正性（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceVariableEnergyRT2.lean` 并接入 `HOFVM.lean`：
  - `rt2EvalX/rt2EvalY` 及连续性；
  - `rt2VarIntegrand`、`rt2VarEnergy`；
  - `rt2VarEnergy_pos`：连续四分量变系数若存在统一强制性 `α>0`，则任意
    非零 RT2 系数向量的参考二次能量严格为正；
  - 标准三公理，`lake build HOFVM` 成功。
- 假设 F10 已扩展覆盖 r=1/r=2；仍待真实插值/离散解、共享面 incidence、
  完整边界、变系数矩阵 W/全局装配、P5 全局桥与最终收口。

### 0.9b276 Goal Round 268 补充：变系数 RT2 变异测试与 765 定理 gate（2026-12-18）

- 对 `ReferenceVariableEnergyRT2.lean` 的 `rt2VarEnergy_pos` 做
  `0 < rt2VarEnergy ...` → `0 < 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 114；
  - Placeholders/axioms 0；
  - 765 theorems checked，0 failures；
  - 736 unconditional、29 conditional；
  - theorem-tree sync files=114，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：真实插值/离散解、共享面 incidence、完整边界、变系数矩阵 W/全局
  装配、P5 全局桥与最终收口。

### 0.9b277 Goal Round 269 进展：变系数 RT1 质量矩阵 W SPD（2026-12-18）

- 扩展 `HOFVM/PFRTTri/ReferenceVariableEnergyRT1.lean`：
  - `rt1Eval0/rt1Eval1` 线性性、基展开；
  - `rt1VarCrossIntegrand`、`rt1VarMassMatrix`；
  - `continuous_rt1VarCrossIntegrand`；
  - `rt1VarMassMatrix_quadPosDef`：在连续、统一强制性 `α>0` 与
    `a01=a10` 对称条件下，变系数 RT1 参考质量矩阵对称正定；
  - 证明通过将该矩阵的二次型展开为 `rt1VarEnergy` 并调用
    `rt1VarEnergy_pos`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：点态 SPD→统一强制性、RT2 变系数矩阵 W、真实插值/离散解、
  共享面 incidence、完整边界、变系数全局装配、P5 全局桥与最终收口。

### 0.9b278 Goal Round 269 补充：变系数 RT1 W SPD 变异测试与 775 定理 gate（2026-12-18）

- 对 `ReferenceVariableEnergyRT1.lean` 的
  `rt1VarMassMatrix_quadPosDef` 做结论 `QuadPosDef (rt1VarMassMatrix ...)`
  → `QuadPosDef 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 114；
  - Placeholders/axioms 0；
  - 775 theorems checked，0 failures；
  - 745 unconditional、30 conditional；
  - theorem-tree sync files=114，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：点态 SPD→统一强制性、RT2 变系数矩阵 W、真实插值/离散解、共享面
  incidence、完整边界、变系数全局装配、P5 全局桥与最终收口。

### 0.9b279 Goal Round 270 进展：点态 SPD→统一强制性与变系数 W 点态版本（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferencePointwiseCoercivity.lean` 并接入 `HOFVM.lean`：
  - `exists_uniform_coercivity_of_pointwise_pos_on`：任意紧集上的连续逐点
    严格正二次型存在统一 `α>0`；证明在紧球面上取最小值；
  - `rt1VarMassMatrix_quadPosDef_of_pointwise`：点态 SPD + 对称性直接推出
    变系数 RT1 质量矩阵 W SPD；
  - `rt2VarEnergy_pos_of_pointwise`：点态 SPD 直接推出变系数 RT2 能量正性；
  - 标准三公理，`lake build HOFVM` 成功。
- 假设 F10 已更新：显式 `α` 版本现可由点态 SPD + 紧性推出；r=1 矩阵 W SPD
  与 r=2 能量正性已 discharge；
- 仍待：r=2 变系数矩阵 W、真实插值/离散解、共享面 incidence、完整边界、
  变系数全局装配、P5 全局桥与最终收口。

### 0.9b280 Goal Round 270 补充：点态 SPD 推论变异测试与 780 定理 gate（2026-12-18）

- 对 `ReferencePointwiseCoercivity.lean` 的
  `rt1VarMassMatrix_quadPosDef_of_pointwise` 做结论 → `QuadPosDef 0` 变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 115；
  - Placeholders/axioms 0；
  - 780 theorems checked，0 failures；
  - 750 unconditional、30 conditional；
  - theorem-tree sync files=115，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：r=2 变系数矩阵 W、真实插值/离散解、共享面 incidence、完整边界、
  变系数全局装配、P5 全局桥与最终收口。

### 0.9b281 Goal Round 271 进展：变系数 RT2 矩阵 W SPD 与点态 discharge（2026-12-18）

- 扩展 `ReferenceVariableEnergyRT2.lean`：
  - `rt2BasisVec`、`rt2XVec/rt2YVec` 基展开；
  - `scalarPoly3` 线性性与 `rt2EvalX/Y_eq_sum`；
  - `rt2VarCrossIntegrand`、`rt2VarMassMatrix`、`continuous_rt2VarCrossIntegrand`；
  - `rt2VarMassMatrix_quadPosDef`：统一强制性 + 对称 `a01=a10` 推出变系数
    RT2 参考质量矩阵 SPD；
  - 标准三公理，`lake build HOFVM` 成功。
- 扩展 `ReferencePointwiseCoercivity.lean`：
  - `rt2VarMassMatrix_quadPosDef_of_pointwise`：点态 SPD + 对称性直接推出
    RT2 变系数矩阵 W SPD；
- 假设 F10 现对 r=1/r=2 参考胞矩阵 W SPD（连续性 + 点态 SPD + 对称性）
  discharge；仍待真实插值/
  离散解、共享面 incidence、完整边界、变系数全局装配、P5 全局桥与最终收口。

### 0.9b282 Goal Round 271 补充：变系数 RT2 W SPD 变异测试与 789 定理 gate（2026-12-18）

- 对 `ReferencePointwiseCoercivity.lean` 的
  `rt2VarMassMatrix_quadPosDef_of_pointwise` 做结论 → `QuadPosDef 0` 变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 115；
  - Placeholders/axioms 0；
  - 789 theorems checked，0 failures；
  - 758 unconditional、31 conditional；
  - theorem-tree sync files=115，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：真实插值/离散解、共享面 incidence、完整边界、变系数全局装配、P5
  全局桥与最终收口。

### 0.9b283 Goal Round 272 进展：有限 patch 变系数参考质量能量正性（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceVariableFinitePatch.lean` 并接入 `HOFVM.lean`：
  - `finite_patch_rt1VarMass_energy_pos`；
  - `finite_patch_rt2VarMass_energy_pos`；
  - 对任意有限胞集，若每胞系数点态 SPD 且对称，则总变系数参考质量
    能量在某胞通量向量非零时严格为正；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实插值/离散解、共享面 incidence、完整边界、物理几何/全局约束
  装配、P5 全局桥与最终收口。

### 0.9b284 Goal Round 272 补充：有限 patch 变系数能量变异测试与 791 定理 gate（2026-12-18）

- 对 `ReferenceVariableFinitePatch.lean` 的
  `finite_patch_rt1VarMass_energy_pos` 做 `v c ≠ 0 → v c = 0` 变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 116；
  - Placeholders/axioms 0；
  - 791 theorems checked，0 failures；
  - 760 unconditional、31 conditional；
  - theorem-tree sync files=116，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：真实插值/离散解、共享面 incidence、完整边界、物理几何/全局约束
  装配、P5 全局桥与最终收口。

### 0.9b285 Goal Round 273 补充：变系数结果独立审查与 792 定理 gate（2026-12-18）

- 独立审查 `pfrttri-varcoefficient-reviewer` 结论：**无 blocker、无数学
  major error**；范围是参考胞变系数能源/质量矩阵；
  - 矩阵方向、基展开、积分常数、紧性强制性、点态推论与有限 patch 求和
    均检查正确；
  - 指出 F10 与 theorem-tree 上“完全 discharge”易被过度解读，需要限定为
    固定参考胞、连续性 + 点态 SPD + 对称性；
- 本次处理：
  - 新增 `rt1VarEnergy_pos_of_pointwise`，补齐 r=1 点态能源 API；
  - 更新 theorem-tree 119–121 行与 handoff/F10 范围表述；
  - 运行 gate：116 files、792 theorems、0 failures；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：真实 RT/P 插值与离散解、共享面 incidence、完整边界、物理几何/
  全局约束装配、P5 全局桥与最终收口。

### 0.9b286 Goal Round 274 进展：块对角全局装配（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceGlobalBlockAssembly.lean` 并接入 `HOFVM.lean`：
  - `blockDiagMatrix`、`blockDiagMatrix_dotProduct`；
  - `blockDiagMatrix_symm`、`blockDiagMatrix_quadratic_pos`；
  - `blockDiagRect`、`blockDiagRect_mulVec_injective`；
  - 变系数 RT1/RT2 块对角质量矩阵的具体对称与二次型正性推论；
  - 标准三公理，`lake build HOFVM` 成功。
- 该层是块对角/未耦合装配；共享面连续性（incidence）、约束耦合、边界与
  P5 仍需后续完成。

### 0.9b287 Goal Round 274 补充：块对角装配变异测试与 800 定理 gate（2026-12-18）

- 对 `ReferenceGlobalBlockAssembly.lean` 的 `blockDiagMatrix_quadratic_pos`
  做 `v ≠ 0 → v = 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 117；
  - Placeholders/axioms 0；
  - 800 theorems checked，0 failures；
  - 769 unconditional、31 conditional；
  - theorem-tree sync files=117，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：共享面 incidence、耦合全局装配、完整边界、真实插值/离散解、P5
  全局桥与最终收口。

### 0.9b288 Goal Round 275 进展：有限 patch 乘积 KKT 双射（2026-12-18）

- 扩展 `HOFVM/PFRTTri/ReferenceGlobalBlockAssembly.lean`：
  - `finite_patch_product_kkt_bijective`：任意有限胞局部 KKT 映射的乘积
    双射；
  - `finite_patch_product_kkt_exists_unique`：任意胞逐点 RHS 有唯一解；
  - `finite_patch_rt1Var_product_kkt_bijective`：
    变系数 RT1 质量矩阵 + 参考约束矩阵 `constraintMatrixRT1` 的乘积 KKT
    双射；
  - `finite_patch_rt2Var_product_kkt_bijective`：
    变系数 RT2 质量矩阵 + 参考约束矩阵 `constraintMatrixRT2R` 的乘积 KKT
    双射；
  - 标准三公理，`lake build HOFVM` 成功。
- 该层是逐胞乘积 KKT（无共享面连续性/incidence、无压力跨胞耦合、无边界）；
  仍待真实全局耦合装配、边界、真实插值/离散解与 P5。

### 0.9b289 Goal Round 275 补充：乘积 KKT 变异测试与 804 定理 gate（2026-12-18）

- 对 `finite_patch_rt1Var_product_kkt_bijective` 做
  `constraintMatrixRT1 → 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 117；
  - Placeholders/axioms 0；
  - 804 theorems checked，0 failures；
  - 773 unconditional、31 conditional；
  - theorem-tree sync files=117，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：共享面 incidence、耦合全局装配、完整边界、真实插值/离散解、P5
  全局桥与最终收口。

### 0.9b290 Goal Round 276 进展：第一层二进面 incidence（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicIncidence.lean` 并接入 `HOFVM.lean`：
  - `referenceEdge`、`dyadicChildFace`；
  - `faceMate`：`(0,1)↔(3,1)`、`(1,2)↔(3,2)`、`(2,0)↔(3,0)`；
  - `faceMate_mate`、`mem_dyadicBoundary_iff`、`dyadicBoundary_eq`；
  - 三个内部共享面子集相等：
    `dyadicChildFace_0_1_eq_3_1`、`dyadicChildFace_1_2_eq_3_2`、
    `dyadicChildFace_2_0_eq_3_0`；
  - `dyadicChildFace_subset_referenceBoundary`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归多层 incidence、面朝向/通量反号、共享面 DOF 耦合、完整边界、
  真实全局装配、P5 全局物理桥与最终收口。

### 0.9b291 Goal Round 276 补充：第一层 incidence 变异测试与 815 定理 gate（2026-12-18）

- 对 `dyadicChildFace_0_1_eq_3_1` 做 `(3,1) → (3,2)` 变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 118；
  - Placeholders/axioms 0；
  - 815 theorems checked，0 failures；
  - 784 unconditional、31 conditional；
  - theorem-tree sync files=118，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：递归多层 incidence、面朝向/通量反号、共享面 DOF 耦合、完整边界、
  真实全局装配、P5 全局物理桥与最终收口。

### 0.9b292 Goal Round 277 进展：第一层二进物理守恒（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicFirstPatchConservation.lean` 并接入
  `HOFVM.lean`：
  - `dyadicChildJ_det_pos`；
  - `first_level_dyadic_physical_balanceRT1`；
  - `first_level_dyadic_physical_balanceRT2`；
  - 通过 `dyadicBoundary`、`faceMate` 接入有限 patch 物理守恒；
  - 标准三公理，`lake build HOFVM` 成功。
- 该守恒定理仍显式假设共享面 reference 面矩反号胶合 `hanti`；
  递归多层 incidence、实际系数胶合/朝向证明、真实全局边界与 P5 根定理仍
  待完成。

### 0.9b293 Goal Round 277 补充：第一层物理守恒变异测试与 818 定理 gate（2026-12-18）

- 对 `first_level_dyadic_physical_balanceRT1` 的边界和结论做变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 119；
  - Placeholders/axioms 0；
  - 818 theorems checked，0 failures；
  - 785 unconditional、33 conditional；
  - theorem-tree sync files=119，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：递归多层 incidence、实际系数胶合/朝向证明、真实全局边界与 P5
  全局根定理、真实插值/离散解与最终收口。

### 0.9b294 Goal Round 278 进展：第一层非零物理守恒实例（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicFirstPatchWitness.lean` 并接入
  `HOFVM.lean`：
  - `dofMatrix_mul_left_inverse`；
  - `actualFaceMoment_basisLin_eq`：把 RT1 系数向量的面矩连接到
    `dofMatrix.mulVec`；
  - 显式系数 `firstPatchCoeffA/M`（构造矩向量 `e0` / `e6` 的逆像）及
    `firstPatchCoeff`；
  - `firstPatchCoeff_hanti`：所有内部共享面面矩反号（为零）成立；
  - `first_level_dyadic_physical_balanceRT1_witness`：四子物理散度积分之和
    等于非零边界值 `1`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归多层 incidence、一般共享面胶合条件/朝向、完整边界、真实
  插值/离散解、P5 全局根定理与最终收口。

### 0.9b295 Goal Round 279 补充：非零物理守恒变异测试与 827 定理 gate（2026-12-18）

- 对 `first_level_dyadic_physical_balanceRT1_witness` 的结论 `= 1` 做
  `= 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 120；
  - Placeholders/axioms 0；
  - 827 theorems checked，0 failures；
  - 794 unconditional、33 conditional；
  - theorem-tree sync files=120，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：递归多层 incidence、一般共享面胶合/朝向、完整边界、真实插值/
  离散解、P5 全局根定理与最终收口。

### 0.9b296 Goal Round 280 进展：实系数 RT1/RT2 矩矩阵双射（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceRTDofReal.lean` 并接入 `HOFVM.lean`：
  - `dofMatrixRT1R` / `dofLeftInverseRT1R` 及实左右逆；
  - `dofMatrixRT1R_mulVec_bijective`、`dofMatrixRT1R_exists_unique`；
  - `dofMatrixRT2R` / `dofLeftInverseRT2R`；
  - `dofMatrixRT2R_mulVec_bijective`、`dofMatrixRT2R_exists_unique`；
  - 任意实 face/interior 矩向量存在唯一 RT1/RT2 系数向量；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：把实矩双射与具体边界条件/边界 DOF 限制、物理面矩、全局装配与
  P5 根定理连接。

### 0.9b297 Goal Round 280 补充：实矩双射变异测试与 835 定理 gate（2026-12-18）

- 对 `dofMatrixRT1R_exists_unique` 的结论 `mulVec c = m` 做 `= 0` 变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 121；
  - Placeholders/axioms 0；
  - 835 theorems checked，0 failures；
  - 802 unconditional、33 conditional；
  - theorem-tree sync files=121，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：把实矩双射与具体边界条件/边界 DOF 限制、物理面矩、全局装配与
  P5 根定理连接。

### 0.9b298 Goal Round 281 进展：RT1 面矩边界数据参数化（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDirichletRT1.lean` 并接入 `HOFVM.lean`：
  - `dofMatrixRT1R_mul_freeFluxN`；
  - `faceDataEmbeddingRT1`、`rt1FaceLift`、`rt1PrescribedFlux`；
  - `rt1PrescribedFlux_faceMoment`：任意面矩数据 `g` 与自由内部通量 `x`
    构造的 RT1 系数向量其六个面矩恰为 `g`；
  - `rt1_flux_decomposition`：任意 RT1 系数向量唯一分解为面矩提升 +
    `freeFluxN` 自由内部通量；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：完整局部 Dirichlet/mixed KKT（而非仅面矩参数化）、RT2 面矩参数化、
  边界 RHS 兼容、全局装配与 P5。

### 0.9b299 Goal Round 281 补充：面矩边界参数化变异测试与 839 定理 gate（2026-12-18）

- 对 `rt1PrescribedFlux_faceMoment` 的结论 `= g j` 做 `= 0` 变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 122；
  - Placeholders/axioms 0；
  - 839 theorems checked，0 failures；
  - 806 unconditional、33 conditional；
  - theorem-tree sync files=122，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：完整局部 Dirichlet/mixed KKT、RT2 面矩参数化、边界 RHS 兼容、
  全局装配与 P5。

### 0.9b300 Goal Round 282 进展：RT2 面矩边界数据参数化（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDirichletRT2.lean` 并接入 `HOFVM.lean`：
  - `dofMatrixRT2R_mul_freeFluxNRT2`；
  - `faceDataEmbeddingRT2`、`rt2FaceLift`、`rt2PrescribedFlux`；
  - `rt2PrescribedFlux_faceMoment`：任意九个面矩数据 `g` 与自由内部通量
    `x` 构造的 RT2 系数向量其九个面矩恰为 `g`；
  - `rt2_flux_decomposition`：任意 RT2 系数向量唯一分解为面矩提升 +
    `freeFluxNRT2` 自由内部通量；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：完整局部 Dirichlet/mixed KKT、边界 RHS 兼容、全局装配与 P5。

### 0.9b301 Goal Round 282 补充：RT2 边界参数化变异测试与 843 定理 gate（2026-12-18）

- 对 `rt2PrescribedFlux_faceMoment` 的结论 `= g j` 做 `= 0` 变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 123；
  - Placeholders/axioms 0；
  - 843 theorems checked，0 failures；
  - 810 unconditional、33 conditional；
  - theorem-tree sync files=123，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：完整局部 Dirichlet/mixed KKT、边界 RHS 兼容、全局装配与 P5。

### 0.9b302 Goal Round 283 进展：局部 Dirichlet 面矩 KKT（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDirichletKKT.lean` 并接入 `HOFVM.lean`：
  - `rt1_dirichlet_local_kkt_exists_unique`；
  - `rt2_dirichlet_local_kkt_exists_unique`；
  - 将任意面矩数据的 `rt1FaceLift` / `rt2FaceLift` 贡献移入自由内部质量
    方程右端，使用已证 pure-Neumann gauge KKT 双射得到任意 RHS 唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：mixed 边界、非齐次 Neumann 数据、跨胞兼容性、真实全局装配、真实
  插值/离散解、P5 全局根定理与最终收口。

### 0.9b303 Goal Round 283 补充：局部 Dirichlet KKT 与 845 定理 gate（2026-12-18）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 124；
  - Placeholders/axioms 0；
  - 845 theorems checked，0 failures；
  - 812 unconditional、33 conditional；
  - theorem-tree sync files=124，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：mixed 边界、非齐次 Neumann 数据、跨胞兼容性、真实全局装配、真实
  插值/离散解、P5 全局根定理与最终收口。

### 0.9b304 Goal Round 284 进展：局部 pure-Neumann 兼容条件（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferencePureNeumannCompatibility.lean` 并接入
  `HOFVM.lean`：
  - `gaugeSquareKKT_multiplier_zero_of_compatible`；
  - `freeWeakConstraintMatrixRT1/RT2_mulVec_constantPressureVec*`；
  - `referenceRT1_pureNeumann_compatible_exists_unique`；
  - `referenceRT2_pureNeumann_compatible_exists_unique`；
  - 压力 RHS 与常数核向量正交时 gauge 乘子为零，得到 pure-Neumann 相容
    唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：全局纯 Neumann 兼容/边界数据、mixed 边界、跨胞兼容性、真实全局
  装配、P5 与最终收口。

### 0.9b305 Goal Round 284 补充：pure-Neumann 兼容性 gate（2026-12-18）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 125；
  - Placeholders/axioms 0；
  - 852 theorems checked，0 failures；
  - 819 unconditional、33 conditional；
  - theorem-tree sync files=125，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：全局纯 Neumann 兼容/边界数据、mixed 边界、跨胞兼容性、真实全局
  装配、P5 与最终收口。

### 0.9b306 Goal Round 285 进展：reduced KKT 代数层（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceReducedKKT.lean` 并接入 `HOFVM.lean`：
  - `reduced_kkt_bijective`：通量限制子空间参数 `F` 单射、`FᵀB` 单射时，
    `FᵀWF` SPD，reduced KKT 双射；
  - `reduced_kkt_exists_unique`：任意 reduced RHS 唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：为具体 RT1/RT2 mixed 边界面子空间选择 `F` 并 discharge
  `F` 单射与 `FᵀB` 单射，接入边界数据与全局装配。

### 0.9b307 Goal Round 285 补充：reduced KKT 变异测试与 854 定理 gate（2026-12-18）

- 对 `reduced_kkt_exists_unique` 的结论 `kktMap ... z = rhs` 做 `= 0`
  变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 126；
  - Placeholders/axioms 0；
  - 854 theorems checked，0 failures；
  - 819 unconditional、35 conditional；
  - theorem-tree sync files=126，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：为具体 RT1/RT2 mixed 边界面子空间选择 `F` 并 discharge `F` 与
  `FᵀB` 单射，接入边界数据与全局装配。

### 0.9b308 Goal Round 286 进展：具体 RT1 mixed 边界面 reduced KKT（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceMixedRT1.lean` 并接入 `HOFVM.lean`：
  - 显式 8×6 自由通量矩阵 `F`（Dirichlet edge0，Neumann edge1/2）；
  - `dofMatrixRT1R_mul_F`：8×6 selection 矩阵；
  - `F_mulVec_injective`；
  - `F_transpose_mul_constraintMatrixRT1`：显式 6×3 reduced constraint；
  - `F_transpose_constraintMatrixRT1_mulVec_injective`；
  - `mixed_rt1_kkt_bijective`、`mixed_rt1_kkt_exists_unique`；
  - 标准三公理，`lake build HOFVM` 成功。
- 该层是具体局部 mixed 边界面 reduced KKT；面矩 RHS shift、RT2 mixed、跨胞
  兼容/全局装配与 P5 仍待完成。

### 0.9b309 Goal Round 286 补充：mixed RT1 变异测试与 862 定理 gate（2026-12-18）

- 对 `mixed_rt1_kkt_exists_unique` 的结论 `kktMap ... z = rhs` 做 `= 0`
  变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 127；
  - Placeholders/axioms 0；
  - 862 theorems checked，0 failures；
  - 827 unconditional、35 conditional；
  - theorem-tree sync files=127，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：面矩 RHS shift、RT2 mixed、跨胞兼容/全局装配、真实插值/离散解、
  P5 与最终收口。

### 0.9b310 Goal Round 287 进展：具体 RT2 mixed 边界面 reduced KKT（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceMixedRT2.lean` 并接入 `HOFVM.lean`：
  - 显式 15×12 自由通量矩阵 `F`（Dirichlet edge0，Neumann edge1/2）；
  - `dofMatrixRT2R_mul_F`：15×12 selection 矩阵；
  - `F_mulVec_injective`；
  - `F_transpose_mul_constraintMatrixRT2R`：显式 12×6 reduced constraint；
  - `F_transpose_constraintMatrixRT2R_mulVec_injective`；
  - `mixed_rt2_kkt_bijective`、`mixed_rt2_kkt_exists_unique`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：面矩 RHS shift、非齐次边界数据、跨胞兼容/全局装配、真实插值/
  离散解、P5 与最终收口。

### 0.9b311 Goal Round 287 补充：mixed RT2 变异测试与 870 定理 gate（2026-12-18）

- `ReferenceMixedRT2.lean` 的自由通量矩阵改名为 `FRT2`，避免与 RT1 的
  `F` 在 `HOFVM.PFRTTri` 下重名；`lake build HOFVM` 恢复成功；
- 对 `mixed_rt2_kkt_exists_unique` 的结论 `kktMap ... z = rhs` 做 `= 0`
  变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 128；
  - Placeholders/axioms 0；
  - 870 theorems checked，0 failures；
  - 835 unconditional、35 conditional；
  - theorem-tree sync files=128，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：面矩 RHS shift、非齐次边界数据、跨胞兼容/全局装配、真实插值/
  离散解、P5 与最终收口。

### 0.9b312 Goal Round 288 进展：非齐次 mixed 边界数据 shift（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceMixedBoundaryData.lean` 并接入 `HOFVM.lean`：
  - `edge0DataEmbeddingRT1/RT2`、`edge0FaceLiftRT1/RT2`；
  - `mixedRT1FluxWithData` / `mixedRT2FluxWithData`；
  - `mixedRT1FluxWithData_faceMoment` / `mixedRT2FluxWithData_faceMoment`：
    给定 edge0 面矩数据 `g` 与自由内部通量参数构造的通量其 edge0 面矩
    恰为 `g`；
  - `mixed_rt1_kkt_with_edge0_data_exists_unique` /
    `mixed_rt2_kkt_with_edge0_data_exists_unique`：将 lift 的质量贡献移入
    reduced KKT RHS，任意数据/源项唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：其他边/边组合、通用边拓扑、跨胞兼容/全局装配、真实插值/离散解、
  P5 与最终收口。

### 0.9b313 Goal Round 288 补充：mixed 边界数据变异测试与 874 定理 gate（2026-12-18）

- 对 `mixedRT1FluxWithData_faceMoment` 的结论 `= g j` 做 `= 0` 变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 129；
  - Placeholders/axioms 0；
  - 874 theorems checked，0 failures；
  - 839 unconditional、35 conditional；
  - theorem-tree sync files=129，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：其他边/边组合、通用边拓扑、跨胞兼容/全局装配、真实插值/离散解、
  P5 与最终收口。

### 0.9b314 Goal Round 289 进展：RT2 第一层非零物理守恒实例（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicFirstPatchWitnessRT2.lean` 并接入
  `HOFVM.lean`：
  - `faceRowRT2`、`actualFaceMomentRT2_basisLin_eq`；
  - `dofMatrixRT2_mul_right_inverse`；
  - 显式系数 `firstPatchCoeffART2/MRT2` 与 `firstPatchCoeffRT2`；
  - `firstPatchCoeffRT2_hanti`；
  - `first_level_dyadic_physical_balanceRT2_witness`：四子 RT2 物理散度积分
    之和等于非零边界值 `1`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归多层 incidence/胶合、全局边界、真实插值/离散解、P5 根定理与
  最终收口。

### 0.9b315 Goal Round 289 补充：RT2 物理守恒变异测试与 883 定理 gate（2026-12-18）

- 对 `first_level_dyadic_physical_balanceRT2_witness` 的结论 `= 1` 做
  `= 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 130；
  - Placeholders/axioms 0；
  - 883 theorems checked，0 failures；
  - 848 unconditional、35 conditional；
  - theorem-tree sync files=130，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：递归多层 incidence/胶合、全局边界、真实插值/离散解、P5 根定理与
  最终收口。

### 0.9b316 Goal Round 290 进展：非零内部面胶合第一层实例（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceDyadicFirstPatchWitnessNonzeroGluing.lean`
  并接入 `HOFVM.lean`：
  - 显式系数 `firstPatchCoeffA2/M2` 与 `firstPatchCoeff2`；
  - A/M 对角共享面矩分别为 `+1` / `-1`，其余共享面为零；
  - `firstPatchCoeff2_hanti`；
  - `first_level_dyadic_physical_balanceRT1_nonzero_internal_gluing`：
    四子物理散度积分之和仍等于非零边界值 `1`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：递归多层 incidence/胶合、一般胶合/朝向、全局边界、真实插值/
  离散解、P5 根定理与最终收口。

### 0.9b317 Goal Round 290 补充：非零胶合变异测试与 891 定理 gate（2026-12-18）

- 对 `first_level_dyadic_physical_balanceRT1_nonzero_internal_gluing` 的
  结论 `= 1` 做 `= 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 131；
  - Placeholders/axioms 0；
  - 891 theorems checked，0 failures；
  - 856 unconditional、35 conditional；
  - theorem-tree sync files=131，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：递归多层 incidence/胶合、一般胶合/朝向、全局边界、真实插值/
  离散解、P5 根定理与最终收口。

### 0.9b318 Goal Round 291 进展：RT2 非零内部面胶合实例（2026-12-18）

- 新增
  `HOFVM/PFRTTri/ReferenceDyadicFirstPatchWitnessRT2NonzeroGluing.lean`
  并接入 `HOFVM.lean`：
  - 显式系数 `firstPatchCoeffA2RT2/M2RT2` 与 `firstPatchCoeff2RT2`；
  - A/M 对角共享面矩分别为 `+1` / `-1`，另有边界矩行 0 为 `1`；
  - `firstPatchCoeff2RT2_hanti`；
  - `first_level_dyadic_physical_balanceRT2_nonzero_internal_gluing`：
    四子 RT2 物理散度积分之和等于 `1`；
  - 标准三公理，`lake build HOFVM` 成功。
- 更新 `docs/assumption-ledger.md` 的 G 层（块装配、第一层 incidence、
  hanti、实矩双射、局部边界接口、pure-Neumann 兼容、reduced KKT 的精确
  scope）。
- 仍待：递归多层 incidence/胶合、一般胶合/朝向、全局边界、真实插值/
  离散解、P5 根定理与最终收口。

### 0.9b319 Goal Round 291 补充：RT2 非零胶合变异测试与 900 定理 gate（2026-12-18）

- 对 `first_level_dyadic_physical_balanceRT2_nonzero_internal_gluing` 的
  结论 `= 1` 做 `= 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 132；
  - Placeholders/axioms 0；
  - 900 theorems checked，0 failures；
  - 865 unconditional、35 conditional；
  - theorem-tree sync files=132，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：递归多层 incidence/胶合、一般胶合/朝向、全局边界、真实插值/
  离散解、P5 根定理与最终收口。

### 0.9b320 Goal Round 293 进展：weak-constraint 约定桥（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceWeakConstraintBridge.lean` 并接入
  `HOFVM.lean`：
  - `mulVec_mul_injective`：矩形矩阵乘积的 injectivity bridge；
  - `pressureMassMatrixP1/P2_mulVec_injective`；
  - `F_transpose_weakConstraintMatrixRT1/RT2_mulVec_injective`；
  - `mixed_rt1_kkt_weak_bijective` / `mixed_rt2_kkt_weak_bijective`；
  - `mixed_rt1_kkt_weak_exists_unique` /
    `mixed_rt2_kkt_weak_exists_unique`；
  - 标准三公理，`lake build HOFVM` 成功。
- 记录独立审查报告 `research/lean/pf-rt-tri-boundary-incidence-review-2026-12-18.md`：
  - 无 Lean 定理错误/blocker；
  - 已按审查修正 docs 中 “Dirichlet” 命名、constraint 约定、hanti 零阶面矩、
    pure-Neumann 单向兼容与 gauge 差异等 scope 描述。

### 0.9b321 Goal Round 293 补充：weak-constraint bridge 变异测试与 911 定理 gate（2026-12-18）

- 对 `mixed_rt1_kkt_weak_exists_unique` 的结论 `kktMap ... z = rhs` 做
  `= 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 133；
  - Placeholders/axioms 0；
  - 911 theorems checked，0 failures；
  - 876 unconditional、35 conditional；
  - theorem-tree sync files=133，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：weak Dirichlet `G_D`、其他边组合、递归 incidence/胶合、全局装配、
  真实插值/离散解、P5 与最终收口。

### 0.9b322 Goal Round 294 进展：局部 weak-Dirichlet load `G_D`（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceWeakDirichletLoad.lean` 并接入
  `HOFVM.lean`：
  - `weakDirichletLoadRT1/RT2`：由参考面矩行构造的 edge1,2 局部
    Dirichlet load；
  - `weakDirichletLoadMixedRT1/RT2`；
  - `mixed_rt1_weak_dirichlet_neumann_exists_unique` /
    `mixed_rt2_weak_dirichlet_neumann_exists_unique`：将 edge0 essential
    Neumann 提升与 edges1,2 weak-Dirichlet `G_D` 同时移入 weak reduced
    KKT RHS，得到唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：其他边组合、全局弱 Dirichlet/Neumann 兼容与边界装配、递归
  incidence、真实插值/离散解、P5 与最终收口。

### 0.9b323 Goal Round 294 补充：weak-Dirichlet load 变异测试与 913 定理 gate（2026-12-18）

- 对 `mixed_rt1_weak_dirichlet_neumann_exists_unique` 的面矩结论
  `= gN j` 做 `= 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 134；
  - Placeholders/axioms 0；
  - 913 theorems checked，0 failures；
  - 878 unconditional、35 conditional；
  - theorem-tree sync files=134，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：其他边组合、全局弱 Dirichlet/Neumann 兼容与边界装配、递归
  incidence、真实插值/离散解、P5 与最终收口。

### 0.9b324 Goal Round 295 进展：spec 对齐 mixed weak-Dirichlet 划分（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceMixedSpecWeakDirichlet.lean` 并接入
  `HOFVM.lean`：
  - RT1 `Fspec` 8×4：自由矩行 `0,1,6,7`（edge0 weak-Dirichlet，edges1,2
    essential-Neumann）；
  - RT2 `FRspec2` 15×9：自由矩行 `0,1,2,9..14`；
  - 证明 `Fspec`/`FRspec2` 单射、unweighted 与 weak reduced constraint
    满列秩；
  - `mixed_spec_rt1/rt2_kkt_bijective` 与 weak 版本、及任意 RHS 唯一解；
  - 标准三公理，`lake build HOFVM` 成功。
- 该划分与锁定 spec 的 weak-Dirichlet/essential-Neumann 约定一致；边界 load
  `G_D`/Neumann 数据 shift 接入该具体划分、其他边组合、全局装配与 P5 仍待
  完成。

### 0.9b325 Goal Round 295 补充：spec 划分变异测试与 935 定理 gate（2026-12-18）

- 对 `mixed_spec_rt1_kkt_exists_unique` 的结论 `kktMap ... z = rhs` 做
  `= 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 135；
  - Placeholders/axioms 0；
  - 935 theorems checked，0 failures；
  - 900 unconditional、35 conditional；
  - theorem-tree sync files=135，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：该 spec 对齐划分的边界 load/数据 shift、其他边组合、递归
  incidence/胶合、全局装配、真实插值/离散解、P5 与最终收口。

### 0.9b326 Goal Round 296 进展：spec 对齐划分的边界数据接口（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceMixedSpecData.lean` 并接入 `HOFVM.lean`：
  - `neumannEmbeddingSpecRT1/RT2`、`cNSpecRT1/RT2`；
  - `weakDirichletLoadSpecRT1/RT2`（edge0 weak-Dirichlet load）；
  - `specRT1FluxWithData` / `specRT2FluxWithData` 及固定面矩定理；
  - `mixed_spec_rt1_weak_dirichlet_neumann_exists_unique` /
    `mixed_spec_rt2_weak_dirichlet_neumann_exists_unique`；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：其他边组合、全局边界兼容/装配、递归 incidence/胶合、真实插值/
  离散解、P5 与最终收口。

### 0.9b327 Goal Round 296 补充：spec 边界数据变异测试与 945 定理 gate（2026-12-18）

- 对 `specRT1FluxWithData_fixed_faceMoment` 的固定面矩结论 `= gN j`
  做 `= 0` 变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 136；
  - Placeholders/axioms 0；
  - 945 theorems checked，0 failures；
  - 910 unconditional、35 conditional；
  - theorem-tree sync files=136，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：其他边组合、全局边界兼容/装配、递归 incidence/胶合、真实插值/
  离散解、P5 与最终收口。

### 0.9b328 Goal Round 328 进展：蜂群子代理并行推进（2026-12-18）

- 三个并行子代理分别产出独立新文件并全部编译通过：
  - `HOFVM/PFRTTri/ReferenceDyadicIncidenceDepth2.lean`：
    - 16 胞/48 面深度 2 `faceMate2` 对合、边界刻画、跨父胞边界子面匹配；
    - `depth2Face_faceMate2` 给出全部深度 2 共享面图像相等；无 missing case；
    - 仅剩一般深度 n 的递归推广。
  - `HOFVM/PFRTTri/ReferenceMixedEdge2RT1.lean`：
    - RT1 weak-Dirichlet edge2 / essential-Neumann edges0,1；
    - 自由 rows 4..7，unweighted/weak KKT 双射；
    - edge0,1 固定面矩提升 + edge2 weak-Dirichlet load；
    - `mixed_rt1_edge2_weak_dirichlet_neumann_exists_unique`。
  - `HOFVM/PFRTTri/ReferenceMixedEdge2RT2.lean`：
    - RT2 同划分，自由 rows 6..14；
    - unweighted/weak KKT 双射与数据接口；
    - `mixed_rt2_edge2_weak_dirichlet_neumann_exists_unique`。
- 标准三公理；无 `sorry`/`admit`/native_decide；接入 `HOFVM.lean` 后
  `lake build HOFVM` 成功。

### 0.9b329 Goal Round 328 补充：蜂群产物变异测试与 1015 定理 gate（2026-12-18）

- 对 `depth2Face_faceMate2` 的结论做变异：**MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 139；
  - Placeholders/axioms 0；
  - 1015 theorems checked，0 failures；
  - 980 unconditional、35 conditional；
  - theorem-tree sync files=139，missing_files=[]；
- 更新 README/状态报告计数；
- 仍待：一般深度 n 的递归 incidence、其他边组合、全局边界兼容/装配、
  真实插值/离散解、P5 与最终收口。

### 0.9b330 Goal 收口审计与深度 2 P5（2026-12-18）

- New reset goal is in effect: stop local-interface proliferation and move toward
  closure.
- Added `research/lean/pf-rt-tri-closure-gap-audit-2026-12-18.md`:
  - current assets are local/reference-cell/local-diagnostic;
  - scheme-level gaps remain: global coupled assembly, global boundary semantics,
    true RT/P interpolation, discrete error equation, P3/P4 root theorem, P5
    global bridge;
  - frozen local-variant families: more local mixed-boundary/spec partitions,
    depth-3+/depth-2 witness or conservation variants, local Taylor/SPD/Gram/
    gauge variants, local boundary data interfaces and local conservation
    witnesses;
  - recommended next closure path: global coupled assembly over a generic
    finite mesh/incidence interface with a non-vacuous depth-1/2 instance.
- Added `HOFVM/PFRTTri/ReferenceDyadicDepth2PhysicalConservation.lean` and
  imported it:
  - depth-2 `depth2J/depth2V` matches `dyadicMap 2`;
  - 16-cell det positivity and depth-2 RT1/RT2 physical conservation under
    zeroth-moment hanti;
  - explicit single-cell boundary witnesses with divergence sum `1`;
  - this is a direct instance of the existing incidence, not a new global P5
    root theorem; do not extend to depth≥3 variants under the new goal.

### 0.9b331 Goal 收口启动补充：深度 2 P5 验证与 1032 定理 gate（2026-12-18）

- 对 `depth2_dyadic_physical_balanceRT2_witness` 做 `= 1 → = 0` 变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 140；
  - Placeholders/axioms 0；
  - 1032 theorems checked，0 failures；
  - 995 unconditional、37 conditional；
  - theorem-tree sync files=140，missing_files=[]；
- 更新 README/状态报告计数；
- 收口审计建议的下一优先级：generic finite mesh/incidence interface 上的
  global coupled assembly；不再扩展 depth≥3 局部变体。

### 0.9b332 Goal Round 331 进展：全局耦合装配第一层（2026-12-18）

- 新增 `HOFVM/PFRTTri/ReferenceGlobalCoupledAssembly.lean` 并接入
  `HOFVM.lean`：
  - `QuadPosDefGen`、`kktMapGen`（任意有限指标）；
  - `blockDiagMatrix_quadPosDefGen`；
  - `stackedConstraint B C` 与 `stackedConstraint_mulVec`；
  - `global_coupled_kkt_bijective` / `global_coupled_kkt_exists_unique`：
    在 `Bstack` 单射假设下，块对角质量 SPD + 全局 stacked constraint KKT
    双射；
  - 非平凡具体实例：两胞 RT1 质量块 + 真实 continuity row
    `flux(0,0) - flux(1,0)=0`，证明 `Bstack` 单射与 KKT 双射；
  - 标准三公理，`lake build HOFVM` 成功。
- 这是收口审计建议的 global coupled assembly 第一步；generic 定理仍以
  `Bstack` 单射为显式假设，完整物理共享面全矩 C 的 rank、全局边界、真实
  插值/离散解、P3/P4/P5 仍待完成。

### 0.9b333 Goal Round 331 补充：全局耦合 KKT 变异测试与 1050 定理 gate（2026-12-18）

- 对 `global_coupled_kkt_exists_unique` 的结论做 `= rhs → = 0` 变异：
  **MUTATION KILLED**；
- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 141；
  - Placeholders/axioms 0；
  - 1050 theorems checked，0 failures；
  - 1013 unconditional、37 conditional；
  - theorem-tree sync files=141，missing_files=[]；
- 更新 README/状态报告计数；
- 下一关卡：完整物理共享面全矩连续性矩阵 C 的单射/秩及与 depth-1/2
  incidence 的实例化；不再回到局部边界 mask 扩展。

### 0.9b334 Proof-obligation graph tool 与子代理推进（2026-12-18）

- 新增 `research/lean/pf-rt-tri-proof-obligations.json` 与
  `scripts/proof_obligation_tool.py`：根/中间桥/叶节点及链接优先级、
  状态、证据、验收条件、工作包生成、报告和 Mermaid。
- 生成工作包目录 `research/lean/obligation-packets/`，当前队列优先：
  `E_global_P2`、`E_Rmodel_error`、`E_Rmodel_interp`、`E_error_P3`、
  `E_global_error`。
- 两个子代理按工作包推进：
  - `ReferenceGlobalContinuityRT1.lean`：两胞 RT1 edge1 两阶共享面矩 C、
    C 满列秩、Bstack 单射、全局耦合 KKT 双射/唯一解；
  - `ReferenceRealMomentFunctional.lean`：RT1/RT2 实系数多项式 basis、
    实 face/interior moment/actual integral、线性性、real-cast DOF bridge、
    real moment map 双射与 rational compatibility。
- 标准三公理；无 sorry/admit/native_decide；接入 `HOFVM.lean`。

### 0.9b335 Proof-obligation 验证收口（2026-12-18）

- `ReferenceRealMomentFunctional.lean` 的
  `referenceMomentRowRT1R_basisLinRT1R` 变异测试：**MUTATION KILLED**；
- `lake build HOFVM` 成功（9191 jobs）；
- 全量 gate PASS：143 files，1095 theorems checked，0 failures，
  placeholders/axioms 0，1058 unconditional / 37 conditional；
- 义务图更新：
  - `I_P1b` / `L_P1b` 标为 proved（参考胞实矩泛函链闭合）；
  - `I_interp` 改为 partial（实矩泛函已闭，canonical RT/P 插值/投影仍缺）；
  - `E_global_P2` 改为 partial（两胞 RT1 edge1 全两矩 C/Bstack 已证，RT2/多胞仍未证）；
- 剩余 open/partial 工作包继续由 `scripts/proof_obligation_tool.py next/queue` 管理。

### 0.9b336 队列推进：RT2 全矩连续性、物理 load、RT1 插值（2026-12-18）

- 三个子代理分别产出并接入：
  - `ReferenceGlobalContinuityRT2.lean`：两胞 RT2 edge1 rows3,4,5 全三矩 C；
    C 满列秩、Bstack 单射、global coupled KKT 双射/唯一解；
  - `ReferencePhysicalLoad.lean`：P1/P2 reference pressure basis、实 load
    moment/linear functional、pressure-mass/weak constraint factorization、
    reference source RHS 与 RT1/RT2 reference load KKT 唯一解；
  - `ReferenceInterpolationRT1.lean`：实矩插值 `referenceInterpolantRT1R`、
    face/interior moment reproduction、RT1 reproduction、局部 flux/divergence
    balance 与 divergence reproduction；
- 标准三公理，`lake build HOFVM` 成功。
- 注意：RT2 文件中的同名 `sharedFaceMoment*` 已统一加 `RT2` 后缀，避免与
  RT1 文件在同一 namespace 冲突。

### 0.9b337 队列推进验证：1160 定理 gate（2026-12-18）

- `ReferenceInterpolationRT1.lean` 的
  `referenceInterpolantRT1R_moment` 变异测试：**MUTATION KILLED**；
- `lake build HOFVM` 成功（9194 jobs）；
- 全量 gate PASS：146 files，1160 theorems checked，0 failures，
  placeholders/axioms 0，1123 unconditional / 37 conditional；
- 义务图状态更新：`I_error` 从 open 降为 partial（reference load 已定义），
  `I_interp` 仍 partial（reference RT1 插值已证，global compression/RT2 未完成）；
  当前节点状态 1 assumption / 1 open / 17 partial / 2 proved；
  链接状态 3 open / 18 partial / 2 proved。

### 0.9b338 队列推进：RT2 插值、压力投影、全局 load 装配（2026-12-18）

- 三个子代理分别产出并接入：
  - `ReferenceInterpolationRT2.lean`：RT2 15 矩插值、face/interior/span
    reproduction、local flux/divergence balance 与 volume divergence；
  - `ReferencePressureProjection.lean`：P1/P2 压力投影、normal/Galerkin
    equations、orthogonality、idempotence、linearity（`triIntegralR`）；
  - `ReferenceGlobalLoadAssembly.lean`：global cell load vector/functional、
    block-diag load matrix、global source RHS、block/reduced KKT 唯一解；
- 标准三公理，`lake build HOFVM` 成功。
- 仍待：完整 P1 commuting diagram/Lebesgue bridge、global piecewise
  interpolant/projection、stacked coupled constraint 的 boundary/continuity
  RHS shift 与离散误差方程。

### 0.9b339 队列推进验证：1253 定理 gate（2026-12-18）

- `referenceInterpolantRT2R_moment` 变异测试：**MUTATION KILLED**；
- `lake build HOFVM` 成功（9197 jobs）；
- 全量 gate PASS：149 files，1253 theorems checked，0 failures，
  placeholders/axioms 0，1215 unconditional / 38 conditional；
- 义务图：`E_global_error` 更新为 partial；open 链接缩至 2 条：
  `E_error_P3`、`E_interp_error`。

### 0.9b340 队列推进：代数误差方程与 mixed 收敛接口（2026-12-18）

- 新增 `ReferenceDiscreteErrorEquation.lean`：Kkt error/residual 定义、
  `kktMapGen W B (zH-zI)=rhs-kktMapGen W B zI` 分量/点态形式、全局 coupled
  KKT 与 block-diag RT1/RT2 source-RHS 误差方程；仍仅代数层；
- 新增 `ReferenceMixedConvergenceInterface.lean`：显式 stability/approx/
  consistency 假设下的 `mixed_declared_order_error`、flux/pressure 误差界；
  接口模板不等于 pf-rt-tri 具体根定理；
- 标准三公理，无 sorry/admit/native_decide；接入 `HOFVM.lean`。

### 0.9b341 队列推进验证：1274 定理 gate（2026-12-18）

- `ReferenceDiscreteErrorEquation.lean` 的 `kkt_error_equation_gen`
  变异测试：**MUTATION KILLED**；
- `lake build HOFVM` 成功（9199 jobs）；
- 全量 gate PASS：151 files，1274 theorems checked，0 failures，
  placeholders/axioms 0，1236 unconditional / 38 conditional；
- 义务图状态：所有 open 链接已推进为 partial；当前 2 proved / 21 partial，
  节点 2 proved / 18 partial / 1 assumption。剩余工作为具体实例化而非接口缺失。

### 0.9b342 队列推进：第一层四胞连续性、Lebesgue 投影桥、插值残差（2026-12-18）

- 新增并接入：
  - `ReferenceGlobalContinuityFirstLevelRT1.lean`：第一层四胞 RT1 全六矩
    C/Bstack、C 满列秩、Bstack 单射、耦合 KKT 双射/唯一解；
  - `ReferencePressureProjectionLebesgue.lean`：实多项式 L2 pairing 与
    `triIntegralR` 一致，P1/P2 Galerkin/正交性/唯一性转移到实际 L2 pair；
  - `ReferenceInterpolationResidual.lean`：参考胞 RT1/RT2 flux interpolant
    + pressure projection 残差分量、具体参考胞代数误差方程；
- 标准三公理，无 sorry/admit/native_decide；`lake build HOFVM` 成功。
- 独立 graph 审查见 `research/lean/pf-rt-tri-obligation-graph-review-2026-12-18.md`：
  - 当前义务图语义上过宽，L_P3 最小路径与 spec 质量义务需分开；
  - `E_error_P3` 仅抽象模板，已恢复为 open；`L_P4`/`E_Rformat_P4` 恢复 open；
  - 收敛真实主干：format/mesh → interpolation/projection → error equation →
    global stability/consistency/approximation → h_n→0 root；
  - P1b/SPD/boundary/physical bridge/P5 是 spec 质量义务，不全是收敛前提。

### 0.9b343 队列推进与独立 graph 审查验证（2026-12-18）

- `firstLevelRT1_kkt_exists_unique` 变异测试：**MUTATION KILLED**；
- `lake build HOFVM` 成功（9202 jobs）；
- 全量 gate PASS：154 files，1333 theorems checked，0 failures，
  placeholders/axioms 0，1295 unconditional / 38 conditional；
- graph 审查报告：
  `research/lean/pf-rt-tri-obligation-graph-review-2026-12-18.md`；
  - `E_error_P3` 恢复 open（抽象模板不能算 concrete root progress）；
  - `L_P4`/`E_Rformat_P4` 恢复 open（无专门 Lean no-tuning 定理）；
  - 当前节点状态 2 proved / 17 partial / 1 assumption / 1 open；
    链接状态 2 proved / 19 partial / 2 open。

### 0.9b344 队列推进：RT2 第一层连续性、边界分区、全局压力投影（2026-12-18）

- 新增并接入：
  - `ReferenceGlobalContinuityFirstLevelRT2.lean`：四胞 RT2 9 行 C、满列秩、
    Bstack 单射、KKT 双射/唯一解；
  - `ReferenceGlobalBoundary.lean`：BoundaryCondition/FaceCategory、first/depth2
    边界分类、完备/不交分区、spec mixed partition、Neumann/weakDirichlet
    selector；
  - `ReferenceGlobalPressureProjection.lean`：全局 block pressure mass/equiv、
    projection coefficients、normal/Galerkin、symbolic/L2 orthogonality、
    linearity/idempotence；
- 标准三公理，无 sorry/admit/native_decide；`lake build HOFVM` 成功。

### 0.9b345 队列推进验证：1436 定理 gate（2026-12-18）

- `firstLevelRT2_kkt_exists_unique` 变异测试：**MUTATION KILLED**；
- `lake build HOFVM` 成功（9205 jobs）；
- 全量 gate PASS：157 files，1436 theorems checked，0 failures，
  placeholders/axioms 0，1398 unconditional / 38 conditional；
- 义务图状态仍为 2 proved / 17 partial / 1 assumption / 1 open 节点，
  2 proved / 19 partial / 2 open 链接；新增边界分区/全局压力投影已更新证据文件。

### 0.9b346 队列推进：全局边界 RHS、物理 L2 桥、coupled RHS shift（2026-12-18）

- 新增并接入：
  - `ReferenceGlobalBoundaryRHS.lean`：first-level RT1/depth2 RT2 边界数据
    汇总、Neumann lift、boundary shift、stacked/coupled RHS 与 KKT 唯一解；
  - `ReferenceGlobalPressureProjectionPhysical.lean`：物理 affine cell
    polynomial、physical L2 pairing、`|det J|` change-of-measure 与 P1/P2
    Galerkin/orthogonality 转移；
  - `ReferenceGlobalCoupledRHS.lean`：完整 stacked pressure/continuity RHS
    shift、lifted KKT 等价、lifted residual/error equation 与四个具体 RT1/RT2
    实例；
- 标准三公理，无 sorry/admit/native_decide；`lake build HOFVM` 成功。
- 仍待：其他边界组合/压力 trace/全局兼容、真实 physical flux interpolation、
  P1 commuting diagram、解析 consistency/stability 与 P3/P4 根定理。

### 0.9b347 队列推进验证：1545 定理 gate（2026-12-18）

- 三个新模块的所有声明 `#print axioms` 均为标准三公理，无占位符/自定义 axiom；
- `lake build HOFVM` 成功（9208 jobs）；
- 全量 gate PASS：160 files，1545 theorems checked，0 failures，
  placeholders/axioms 0，1507 unconditional / 38 conditional；
- 义务图状态不变：2 proved / 19 partial / 2 open 链接；新增证据已写入报告/
  packets，未把抽象模板或局部物理桥误标为 P3 根定理。

### 0.9b348 队列推进：物理 RT1/RT2 插值与 divergence consistency（2026-12-18）

- 新增并接入：
  - `ReferencePhysicalInterpolationRT1.lean`：contravariant Piola pullback、
    physical cofactor face moment、physical RT1 interpolant、moment reproduction
    与 local Piola divergence；
  - `ReferencePhysicalInterpolationRT2.lean`：inverse Piola pullback、physical
    RT2 flux interpolant、15 moment reproduction、idempotence 与 local divergence；
  - `ReferenceDivergenceConsistency.lean`：RT1/RT2 weak divergence residual、
    RT-span divergence reproduction、weak moment matrix、projection invariance
    与 local boundary flux balance；
- 标准三公理，无 sorry/admit/native_decide；`lake build HOFVM` 成功。
- 仍待：full P1/P2 commuting for arbitrary polynomial flux、O(h^k) residual
  bound、global piecewise interpolation 与 mesh-uniform KKT stability。

### 0.9b349 队列推进验证：1629 定理 gate（2026-12-18）

- `physicalRT1Interpolant_face` 变异测试：**MUTATION KILLED**；
- `lake build HOFVM` 成功（9211 jobs）；
- 全量 gate PASS：163 files，1629 theorems checked，0 failures，
  placeholders/axioms 0，1591 unconditional / 38 conditional；
- 义务图仍为 2 proved / 19 partial / 2 open 链接；新增物理插值/散度残差证据
  已写入 report/packets，未宣称 P3 根定理。

### 0.9b350 队列推进：全局 piecewise 插值、KKT 稳定性、全局 residual（2026-12-18）

- 新增并接入：
  - `ReferenceGlobalInterpolation.lean`：piecewise physical RT1/RT2
    interpolant、cellwise moment reproduction、local divergence/weak-divergence/
    flux balance、global summed weak-divergence/flux balance；boundary-only
    formula 条件依赖 hanti；
  - `ReferenceGlobalKKTStability.lean`：有限系统 KKT linear equivalence 与
    residual-to-error bound、global coupled/two-cell 特化；常数固定有限系统、
    非 mesh-uniform；
  - `ReferenceGlobalResidualConsistency.lean`：global weak-divergence/load
    residual、load/constraint block 公式、联合线性性、RT-span vanishing；
- 标准三公理，无 sorry/admit/native_decide；`lake build HOFVM` 成功。
- 仍待：共享面 H(div) 连续性、global interpolation/consistency 的 O(h^k)
  bound、mesh-uniform stability；这些完成后才能组装 P3/P4 根定理。

### 0.9b351 队列推进验证：1717 定理 gate（2026-12-18）

- `piecewisePhysicalRT1Interpolant_face` 变异测试：**MUTATION KILLED**；
- `lake build HOFVM` 成功（9214 jobs）；
- 全量 gate PASS：166 files，1717 theorems checked，0 failures，
  placeholders/axioms 0，1677 unconditional / 40 conditional；
- 义务图仍为 2 proved / 19 partial / 2 open 链接；物理插值、固定系统稳定性
  与全局 residual 证据已写入 report/packets；仍不宣称 P3 根定理。

### 0.9b250 Goal Round 251 进展：递归 gate 通过 674 定理（2026-12-17）

- 运行 `python3 scripts/lean_verify.py gate`：
  - Overall PASS，`lake build` PASS；
  - Files audited 104；
  - Placeholders/axioms 0；
  - 674 theorems checked，0 failures；
  - 647 unconditional、27 conditional；
  - theorem-tree sync files=104，missing_files=[]；
- 状态报告 gate 计数更新为 674；
- 仍待：递归网格、共享面 incidence、边界条件、变系数与全局 P4/P5。

### 0.9b251 Goal Round 252 进展：报告同步第一层 a.e. 二进分区（2026-12-17）

- 更新状态报告 §7 与 `HOFVM/README.md` Build status：
  - gate 更新为 104 files / 674 theorems；
  - 记录四子面积 `1/8`、覆盖与六对两两零测度交叠；
  - 明确递归细化仅完成第一层 a.e. 分区，后续层与全局 P4 仍未完成。

### 0.9b252 Goal Round 253 进展：二进交叠零测度定理变异测试（2026-12-17）

- 运行
  `python3 scripts/lean_verify.py mutate --file HOFVM/PFRTTri/ReferenceTriangleSubdivision.lean
  --find "volume (triHalfMap '' referenceTriangleSetFin ∩ triBMap '' referenceTriangleSetFin) = 0"
  --replace "volume (triHalfMap '' referenceTriangleSetFin ∩ triBMap '' referenceTriangleSetFin) = 1"`：
  **MUTATION KILLED**；
- 确认二进子三角形两两交叠零测度定理不是空证明；
- 仍待：递归网格、共享面 incidence、边界条件、变系数与全局 P4/P5。

### 0.9b253 Goal Round 254 进展：最终检查点（2026-12-17）

- 工作区干净，最新提交 `aeea942`；
- 状态报告新增 §8 最终检查点：
  - `lake build HOFVM` 9152 jobs；
  - 递归 gate 104 files / 674 theorems / 0 failures；
  - 汇总已完成几何、全局界、守恒与第一层二进分区；
  - 明确列出递归网格、完整边界、变系数、真实插值/离散解链接与全局
    P3/P4/P5 未完成，未宣称目标完成。

### 0.9b254 Goal Round 255 进展：最终工作区核对（2026-12-17）

- `git status --short` 为空，最新提交 `1c343ee`；
- 自最近一次 gate（104 files / 674 theorems / 0 failures）后没有新增 Lean
  代码改动；最终检查点记录仍有效；
- 目标仍未完成，保持 active；不得把当前结果声称为完整 `pf-rt-tri` 验证。

### 0.9b90 Goal Round 92 进展：压力实际 L2 复现误差为零（2026-12-17）

- 扩展 `HOFVM/PFRTTri/ReferenceReproductionNorms.lean`：
  - `referenceP1Pressure_l2_error_zero`；
  - `referenceP2Pressure_l2_error_zero`；
  - 将 P1/P2 压力复现与实际二维 L2 误差联系；
  - 标准三公理，`lake build HOFVM` 成功。
- 仍待：变系数、真实全局网格/边界/gauge、P3 误差阶、P4 收敛与 P5 完整桥。

### 0.9c Compatible local flux spaces 研究任务完成（2026-12-16）

- 按用户要求用 6 个子代理完成 `research/energy/compatible-flux-spaces/`：
  `01_local_space_audit.md`–`06_lean_formalization_plan.md` +
  `FINAL_RECOMMENDATION.md`；子代理只写新目录，未修改现有实现/spec/README/账本。
- 关键裁决：
  - 抽象最小兼容空间存在 `d_min=n_e(r+1)+n_r-1`，但能量不唯一；
  - 经典 RT 在严格凸 `n_e>r+3` 时面矩容量不足（精确秩证书）；
  - moment-only 富集可修复容量但次数随 `n_e` 增长且失去强 `H(div)`；
  - strict H(div) 固定 trace 次数在五/六边形测试范围秩饱和，增加次数只增 bubble；
  - MFD-inspired 任意凸多边形局部代数闭合，但自由 `μ_E` 与 P4 冲突；
  - HHO 是 hybrid/primal，不满足严格离解 P1，不是 genuine FVM；
  - 最小实现推荐：锁定规则的 MFD-inspired r=1 多边形候选，先做 2-cell 精确
    patch + 统一 `(S1)` 证明；若不行再考虑其他 canonical energy 或顶点/对偶胞。
- 01 审计指出的既有表述问题已修正：
  - 原 polygon audit 把满射必要维数条件写成“单射/满秩”，已改为满射条件；
  - `probe/energy/pf-rt-polygon/probe.py` 的 kernel/cokernel 与 MFD face_dofs
    字段已修正并重跑；
  - `docs/theorem-tree.md`/HOFVM README 的模块计数已更新为 19。
- 研究任务不改变 `pf-rt-tri` 主线验证队列；下一步仍是完成 P1b 泛函链接、W SPD、
  P2–P5，然后按新任务继续推荐候选的精确验证。

### 0.9 排队任务（用户指令 2026-12-16，自动接续）

**先完成 `pf-rt-tri` 完全验证并记录报告，完成后自动开始任意多边形新格式研究。**
当前不得跳到新格式的完成性承诺；`pf-rt-tri` 的 E0/E1 数值与 P0 代数已具备，
剩余门槛如下（按顺序）：

1. **P1**：参考三角形 `RT_1` 局部代数——8 维基、面矩/内部矩 DOF unisolvence、
   `div RT_1=P_1`、常系数局部 `W` 对称 PD；
2. **P2**：仿射三角形网格/几何、Piola、全局装配、Dirichlet/Neumann/mixed/pure-Neumann；
   证明实际 `W` 对称 PD、`B` 列满秩或 gauge 后满秩；
3. **P3**：RT 插值/压力逼近、离散 inf–sup 或约化压力算子 `h` 一致稳定；
4. **P4**：从实际离散定义直接证明收敛阶（`r=1` 二阶、`r=2` 三阶；**不以 LP 为假设**）；
5. **P5**：物理算子桥与 `#print axioms`/变异测试/独立审查，更新报告、README、
   theorem-tree、assumption-ledger、REGISTRY、numerical-experiments。

**自动接续条件（必须满足后才开始）**：上述 P1–P5 完成、报告已记录并提交。
之后开始任意多边形新格式研究：

- 可使用顶点型/对偶胞/凸包局部 patch；允许它们绕开 `V_r` 的面矩容量障碍；
- 但 **D0、声明的 P1 局部守恒口径、P2 SPD/核、P3 误差阶、P4 零调优参数、B 全边界、
  L 物理 Lean 桥均不放松**；
- 首步必须是锁定 spec（含参数 registry 为空或严格闭式规则）+ 最小 E0 patch，
  不得用三角化后处理冒充多边形胞格式，不得用 MFD 自由 `μ_E` 冒充无参数。


## 1. 方向切换的决策链（本次会话，按序）

1. 旧主线（内部矩 FVM + LS 恢复 + 罚 SIPG）结构性弱点确认：W1 恢复依赖、W3 非对称、
   W4 罚脆弱、W7 对偶被阻断（`docs/archive/hofvm2-design-study.md` §1）。
2. 用户要求 **SPD 或保正**；裁决：SPD 可走（DG/矩全局）或能量路线；**保正**与高阶原理性冲突
   （Godunov 障碍：线性+单调 ⟹ ≤1 阶），SPD ≠ 保正。
3. 用户以 `~/AI/SM-VFVM-cm/` 的能量→通量→Hessian FVM 为参照，并明确高阶须由更多真实解自由度承载，首选单元矩；RT 混合弱形式推导的方案仍可属于有限体积元法（FVE），不能因推导起点而排除。
4. 裁决：**高阶 + SPD + 面局部守恒 = 构造合理的能量/有限体积元算子**；真正卡人的是
   **P1 能量梯度=单值守恒面通量**（面基变量设计）与 **P2 核的均匀凸化**（谱界/OP-1 重影），
   SPD 本身最便宜。
5. 用户要求设计**多子代理可复用工作流**（构造 ∥ 数值验证 ∥ Lean 验证，失败 Lean 证反）——
   已交付 `docs/energy-format-workflow.md` + `scripts/workflows/energy-format.js`（语法通过，**未实跑**）。

## 2. 当前状态（2026-12-15 更新）

| 线 | 状态 |
|---|---|
| round 1 战役（`wf_c1d6b666f566`） | **已完成**：3/3 证伪（ring-hi1/aug-cond/mimetic-flux），各固化 Lean 反例定理；账本与历史 README campaign log 已入库（`e3614b4`/`a5a44aa`） |
| 能量格式堆 | **21 点位**：首批 10（hke/fe/aug/mim/seed 各 2）+ 第二批 8（mix/dual/lsf/cart 各 2）+ 反例修复 3（divmatch-rt/hdg-schur/wg-stab）；登记 `research/energy/candidates/REGISTRY.md` |
| 统一验证波（`wf_9d3cab7e7e5f`） | **丢失（从未产出）**：首批 10 候选目录仅 spec.md，零验证产物；判丢失不重跑（审计 W7 禁新波） |
| 修复件车道 | wg-stab **P1 证伪**；hdg-schur **字面 P1 证伪**；divmatch-rt 限域数值可复跑，抽象 Lean 内核有旧成功日志，但新 gate 超时、物理 RT 几何桥未形式化；完整审计见 `research/energy/divmatch-rt-closeout.md` |
| 喂料车道 | 已全部入库（`ace7906`）：OP-1 证伪（反例可复跑）/ SM-VFVM 配方 / MFD 调研 |
| 判前结论 | 残差能量与「F=∂E/∂u」结构性互斥（常数盲性）；矩全局=DG（构造级证明）；cell-moment hybrid FVE/HHO 是当前高可行基线方向，incidence-Gram 仍需先过精确荷载/边界可行性门 |
| M1 通用问题契约（2026-12-15 本轮） | **已锁定** `hofvm-problem-contract-v1`：`research/energy/problem-contract.md` + `py/fvm_research/contract.py`（manifest SHA-256 `832791217f…`）；3 网格族×5 层、4 制造解×4 边界（Dirichlet/Neumann/mixed_lr/mixed_bl）、DOF/阶/范数/求预定标全定；Neumann 弱形式符号 `-∫g_N v` 已修正并有恒等式测试；20 个 harness 测试 + 12 既有测试全绿（32 total） |
| M2 文献+资产审计（本轮） | **已完成**：`research/energy/literature/notes/{hho-fve,mfd,rt-divmatch}.md`（页码/公式/定理定位）；综合表见 `literature/README.md`。HHO：守恒只在解上、stabilization 形式非唯一、仅齐次 Dirichlet、无 dE/dy；MFD：D0 过、μ_E 自由/稳定假设、仅非齐次 Dirichlet、无凝聚/dE/dy；divmatch：**有界结构化**（非周期）全 Dirichlet 弱+齐次纯 Neumann、锁定 spec sha256 `c6de7013…` |
| 审计修正（本轮） | ① SM-VFVM 的 per-cell flux **不是**共享面单值通量（`smvfvm-recipe/face-flux-audit.md`：interior mismatch ~ flux scale，解上也如此；仅 vertex-balance/telescoping），route P1 3→1（31→25）；② divmatch 记录中「周期」措辞全部改为有界结构化，候选 spec 与 probe spec 同步为同一 hash；③ divmatch Lean 物理 RT1 桥因界面基数不匹配（7/9 通量、2 乘子行 vs 8/12、3/4）必须先换接口 |
| 标准 HHO 严格 P1 屏幕（本轮） | **E0 证否**：`probe/energy/hybrid-p1/`（精确 ℚ 两四边形 k=1 patch）标准 HHO 的 one-sided flux 离解不反号（witness `e[0]`: `S_K1=(6,0)`, `S_K2=(0,0)`），守恒/通量连续只是解上方程；face trace 梯度在解上=0 而 one-sided flux≠0；incidence-coupled face-difference 修改在 patch 上恢复 `r=D^T F` 恒等、W/H SPD/核=常数，但 W 非规范规则、荷载自伴配对与边界闭合未解。route 1 P1 3→1（46→40） |
| incidence-Gram 可行性屏幕（本轮） | **E0 不可行**：`probe/energy/r3g-salvage/`（精确 ℚ）dual-load 在 1D n=1 行一致但强制 `W[m2,m2]=0`（永不正定；Dirichlet `A_h` nullity 1），2D 单位正方形 P2 全 Dirichlet 不一致（rank 39/40，Farkas `y^TA=0`,`y^Tb=1/6`）。route 4 P2 1→0、P3 2→1、B 1→0（31→24），按 allocation rule 停止；唯一定义修复：去掉常矩坐标 + 2D 边界用面矩/精确边界泛函，再用最小 patch 重测 |

**固定仪式（每波验证完成后）**：README §11 campaign log 补经验 → 更新相关账本与路线评分 → commit。

## 2.1 工作区与历史

- 工作区已清理：旧方向彻底封存入 `docs/archive/`（含 paper 草稿、hofvm2 三方向、双审计）；
  /tmp 旧探针收编 `research/lean/probes-archive/`（6 件 G1–G4 原件）其余删除。
- 代码与账本：旧 `HOFVM/` 63 模块（LS+SIPG 罚参数）已于 2026-12-16 移到
  `archive/lean-penalty-sipg/`；当前 `HOFVM/` 是新的 19 模块参数自由库。
  `py/cim_fvm` 作反面对照保留。
- 工作流就绪待跑：`SubagentWorkflow({name: 'energy-format', args: {round: 1, timestamp: '…'}})`。

## 3. 已知的坑与悬而未决

- **OP-1 三分定理已裁决（2026-12-14，`research/energy/op1-hunt/`，探针可复跑已验证）**：
  **反例成立，OP-1 为假**（含「一般网格」强版本）。1D：经典两点通量即 SPD+守恒+单元平均+
  P₂ 逐面精确反例；2D：非正交 quad 上 5×5 面 stencil 可行域非空且含 SPD 点（再现 ~1e-15），
  3×3 stencil 不可行（缺口 ~1e-4）。含义：**「仅单元平均 + SPD + 守恒 + P2 精确」不需加面/顶点未知**，
  省 DOF 能量路线活了。受限类不可能性仍在：纯两点（对角面跳跃）能量精确缺口 >0，须面-面交叉项。
  遗留：实例系数 → 局部几何规则化、条件数正则、一般多边形推广；反例的 Lean 形式化待排（WRONG 反例必须写进 Lean）。
- **SM-VFVM 是二阶**：高阶化是本战役的真增量；mimetic/MFD（`docs/fvm-literature-comparison.md`
  #4）是高阶 SPD 既有领地，新颖性必须在「认证/Lean 形式化」层辩护。
- **保正没做**：SPD ≠ M-矩阵；哪天需要非负性，叠非线性限制层（Blanc 2024 机制），与能量路线兼容。
- Lean 侧素材复用点：`EnergyGram.lean`（对称+正定模板）、`sipgA_symm`、平均保持重构、
  强制性区间结论；`theorem-tree.md` 当**资产台账**读，不再推进 G1–G4。

## 4. 当前裁决与下一步（2026-12-15；按最新用户目标更新）

> **2026-12-16 deliverable:** the comprehensive numerical-analysis-style scheme report is at
> `reports/hofvm-scheme-report-2026-12-16.pdf` (LaTeX source `reports/hofvm-scheme-report-2026-12-16.tex`
> with `horeport-{results,history,discussion}.tex`; extraction notes under `reports/paper-notes/`; Chinese version `reports/hofvm-scheme-report-2026-12-16-zh.pdf` with `hozh-{results,history,discussion}.tex`; parameter-free filtered Chinese report `reports/hofvm-scheme-report-paramfree-2026-12-16-zh.pdf` with `hopz-body.tex`).
> It catalogs every scheme, exact screen, baseline and archived historical method, and records the
> corrected route-score arithmetic (route 1 40/54, route 5 25/54, route 4 24/54).

`divmatch-rt` 是有限体积元（混合 RT）参考方法，不能仅因弱形式推导而排除；但当前互补能量梯度 `Wq=Bu` 不是物理面通量 q，`∇_u Ê=Bᵀq` 是胞残差，因此尚未满足面差变量的能量梯度契约。`r3t-1b-v2` 关闭为周期原型/Dirichlet 未达标路线（详见 `research/energy/r3t-1b-v2-closeout.md`）。

最新目标纠正（2026-12-16 更新）：**cell moments 是选项而非必选；高阶须由真实新增解自由度或声明的高阶机制承载；核心是声明的局部守恒口径、SPD/核与有解易解；P4 零调优参数是硬红线；LP 是充分性工具而非收敛阶前提；不得把研究限定为周期或全 Dirichlet。** README/AGENTS 已按这一要求更新；工作路线保留 hybrid FVE/HHO、mixed RT/FVE、MFD 与能量梯度路线，所有候选都要覆盖声明的 Dirichlet、Neumann、混合边界并验证守恒、SPD/核、高阶误差与无手调参数。具体验收标准以根 `README.md` 为当前权威；`smvfvm-q3-patch-design.md` 降为 vertex-only 比较资产，不作为主线限制。

**本轮之后的唯一下一步（下个代理从这里开始）**：
> 本轮新增硬结论：标准 primal HHO **不满足严格离解 P1**（`probe/energy/hybrid-p1/`：one-sided flux
> 离解不反号；守恒/通量连续只对离散解成立），不能直接作为满足 P1 的候选；incidence-Gram 的
> dual-load salvage 在锁定定义下也已 E0 不可行（`probe/energy/r3g-salvage/`：1D 强制
> `W[m2,m2]=0` 永不正定，2D rank 39/40 Farkas）。因此下一步**先选一个能结构性命中 P1 的能量/通量
> 配对**，再锁 spec；不要先写一个标准 HHO 或旧 incidence-Gram 规格。
1. **候选项设计的硬前置（P0 之前）**：二选一并给精确 patch 证据：
   (a) **混合互补能量（shared face-flux moments + cell moment multipliers）**，如
   $E(q,m)=\tfrac12 q^\top W q - q^\top B m + l^\top m$（`divmatch-rt`/MFD 结构，参数无自由时
   $W=\int \Lambda^{-1}\varphi_i\cdot\varphi_j$）；在 M1 契约的三角形/非仿射四边形上用参考元
   Piola（或明确的多边形局部乘积 + 唯一几何规则）组装，先验证：对任意 DOF `r_cell=-B^T q+f` 单值、
   对称/PSD 约化算子、常数核、Dirichlet 强/弱与 Neumann 本质面矩/混合边界闭合、pure-Neumann
   兼容与 gauge；或
   (b) **修正后的 incidence-coupled face-difference 能量**（`z=[Dū;m]`）：先按
   `probe/energy/r3g-salvage/report.md` §9 做定义修复——矩坐标去掉常数方向（零均值/正交矩），
   2D 边界用面矩或精确边界泛函（不要 face-average 单值）——再在最小 1D/2D patch 上精确求解
   consistency+load，拿可行 rational witness + PD 证书，或 Farkas 证书；没有 witness 不再升 patch。
   注意两路都仍须处理：W 的**唯一几何/材料规则**（P4）与自伴荷载配对（`r3g` 旧死因）。
2. **spec 锁定后**：写 `research/energy/candidates/<id>/spec.md`（含 spec_id/version/SHA-256、
   M1 契约引用当前 `hofvm-problem-contract-v2` 与 manifest hash、DOF 计数/unisolvence、能量/通量/残差、
   load/boundary、参数清单、预测阶、可证伪断言、红变异、与 MFD/RT/HHO 的等价/新颖性风险），
   再开数值 ∥ Lean 双通道。
3. 实现窄 adapter（只做 `py/fvm_research` 的 `SchemeAdapter`；不复制测试套件），先过 P0 patch
   精确检查（DOF 计数/unisolvence/moment activity、局部平衡恒等式、能量-Hessian 等价、SPD/核、
   Neumann 兼容），再跑 5 层 × 2 网格族 × 边界类的收敛实验；所有记录带 contract_id、spec_hash。
4. 平行有界任务：divmatch 的物理 RT1 Lean 参考元桥（按 `literature/notes/rt-divmatch.md` §6
   步骤 2；先换接口：三角 8 通量 DOF/3 乘子行、矩形 12/4）可独立推进。

以下 2026-12-14 的 round-3/ cart-1 下一步记录保留为历史计划，不再视为最新快照。

## 4.1 历史计划（2026-12-14）

**（更新 18:5x）** round-3 构造简报已定：`research/energy/possible-energy-definitions.md`（能量定义菜单，
主推 incidence-coupled Gram 能量 z=[Dū;m]——r=D^TF̂ 为构造恒等）。开工前必须补两条：
①边界闭合+荷载泛函列为 spec 一等公民章节（wex-1/anq-1/cart-1 三案死因）；
②均匀稳定证书（广义特征值、h 一致）升为 P2 强制项；P3 拆三分（能量精确/残差平衡/通量精确-可选）。
等波 3（wf_5543abb6ee6f）收口后按此简报开 round 3。

**补齐 cart-1 的有限域闭合与荷载泛函**（`research/energy/candidates/cart-1/spec-canonical.md` §LOAD/§BOUNDARY）：
显式 Dirichlet 闭合 + 荷载构造，精确有理算术验证对称/核=常数/边界单侧项/多项式精确平衡，
变异可红。成功判据与细节见 `reports/energy-workflow-audit-2026-12-14.md` §6。

（历史：原下一步“定第一轮种子候选”已执行完毕；round 1 已收口，验证波 wf_9d3cab7e7e5f 判丢失，
修复件车道（divmatch-rt/hdg-schur/wg-stab）仍在跑——收口前不启新波/冒烟。）

### 0.10 顶点型对偶候选完成本轮验证（2026-12-18）

- 用户要求重试“单元型+顶点型、高阶、SPD、内部矩、数值+Lean”。本轮不重走已封存 LS+罚 SIPG：
  单元型配对基线使用仓库既有 `pf-rt-quad-v1`（spec hash `b48b1d086a9c92217c9fa93f5e78803b173dd1e4d516ee714e49d118487da70a`），
  新增真正原始顶点持有的 `pf-rt-vertex-dual-v1`（spec hash `15873fa8728e556fe9d510f6aded379b9f8aa58bc461fb59197a93080a227a71`）。
- 新实现 `py/fvm_research/dual_meshes.py`：内部顶点四中心、非角边界两中心+两边中点、角点原始角+两中点+中心；
  无三角化/几何松弛/调参。边界扇区使用内部参考方向排序以解决 `atan2` 分支切口；两族五层对偶胞数
  25/81/289/1089/4225、总面积 1、共享面反号、detJ 全正。
- 数值：32 精确用例与 14 个五层收敛用例完整落盘；最大精确通量误差 `7.321e-12`，r=2 精确压力
  `3.321e-13`；r=1/r=2 末三层压力与通量均约二/三阶；四边界、C1–C3、有限 patch SPD/常数核、
  固定求积 +4 敏感度和高阶模态/翻面变异均验证。完整 KKT 是鞍点，SPD 指 `W_ff` 与压力 Schur；
  压力系数不冒充矩值，内部矩坐标 `mu=M a`，Gram SPD。数值裁决 `usable-in-scope / target limited`。
- 本轮复跑全量 **45 tests / 18.957 s 全绿**。单元型完整五层探针未重跑，只复验其回归测试；其五层数字是
  仓库既有报告证据，不能写成本轮实测。
- Lean：`HOFVM/PFRTVertexDual/CentroidDualPatch.lean` 仅证明显式一原胞 Cartesian 四对偶胞的面积、
  共享面反号与任意状态边界平衡，共 5 个无条件定理；直接编译与单文件 check 通过，仅标准三公理，
  面积 `1/4→1/3` 变异 KILLED。专项数值测试逐点对应九点/四胞/12 面及面朝向。
- 全量 Lean gate 边界：第一次在 300 秒工具上限被终止；第二次 `lake build` 通过（9215 jobs），递归静态扫描 168 文件/1772 定理、0 placeholder，但批量公理导入因预存在未跟踪
  `HOFVM/PFRTTri/ReferenceGlobalMeanZeroGauge.lean` 缺少 `.olean` 而失败，公理扫描 0 定理，**全量 gate 未通过**。该无关文件未修改且不得纳入本轮提交；新模块的五定理单文件 check 与变异结论独立有效。证据 `probe/energy/pf-rt-vertex-dual/{lean-gate.log,lean-gate.json}`。
- **仍未完成**：一般畸变对偶网格覆盖定理、实际物理 RT/Piola 全装配 Lean 桥、网格一致 Schur/inf–sup/
  Poincaré、Neumann 常数核、r=1/r=2 稳定性+逼近+一致性误差根定理。现有抽象 KKT/收敛接口和固定系统
  稳定性不能 discharge 这些义务，经验斜率也不是 E3。
- 本会话禁止 Agent，因此没有独立代理审查；主代理复核已明确记录，不冒充规则 9 的独立重建。
- 唯一下一步：从该候选的实际畸变对偶网格和物理 RT/Piola 装配出发，先证明网格一致稳定性与核，
  再补逼近/一致性和高阶误差根定理；不得通过新增等价于结论的假设闭合。

### 0.11 cell-centered 一般多边形宏观 RT/FVE 验证波（2026-12-18，多代理团队）

- 用户要求：聚焦 cell-centered/单元型格式；不限制网格胞形状（不能要求三角形/四边形/固定边数），
  允许一般直边简单多边形，至多限制 `h ≤ h0`；无 penalty/stabilization/weights/thresholds/调参参数；
  重点为数值实验、Lean 高阶收敛/SPD/核；暂不使用 goal 工具；只聚焦本工作区。
- 团队：Lead + `queue-planner`（manifest/report）、`polygon-auditor`（只读独立审计）、
  `numeric-probe`（参数清理+完整数值 probe）、`lean-macro`（Lean 代数桥）；持久协作记录在
  `.mimo-team/{roster.md,board.md,inbox/,outbox/}`（审计轨迹，未纳入提交）。
- 候选 `pf-rt-polygon-macro-v1`（spec sha256 `0c150109…ae12c`；合同 v2）：
  原始直边简单多边形保留 `P_r(K)` 压力块为守恒中心；固定 ear-clipping 辅助三角化承载 RT_r/Piola；
  `B_macro=B_fine T`、`f_macro=T^T f_fine`；`quadrature_extra` 已移出方案构造器，+4 仅诊断 helper；
  参数表为空。数值产物 `probe/energy/pf-rt-polygon-macro/`（12/12 sections，partial=false，errors=0，100.6s）；
  `16` unittest OK（1 expected failure，r=1 预注册红断言）；新增 `pressure_h1_errors` 回归测试。
- **两条预注册红行（必须保留）**：
  1. §7.3：r=2 二次压力/通量 24/24 通过；r=1 二次压力通量精确不可达（24/24 红，0.284–1.518），
     因精确压力不在 `P_1(K)`；`poly1` 诊断（u∈P1）48/48 通过。
  2. §7.6：压力 r+1 目标 9/9 通过（r=1 ~1.98，r=2 ~3.01）；通量 r+1 目标 9/9 红，观测阶 r
     （r=1 ~0.99，r=2 ~2.00）；共形细 RT 对照给 r+1/r+1。结论：`usable-in-scope / target limited`，
     **不能写成 E1 通过**；需先决策修订 spec 的 flux 目标或重设计空间。
- 数值报告已按用户要求改为**按网格分类**（`hanging` / `voronoi_mixed` / `graded_hanging` /
  `nonconvex_l_hanging`），主表列为 `网格尺度 h — L2 误差 — H1 误差 — 收敛阶`（每层相邻阶与末三点拟合）；
  误差定义：L2=压力 L2，H1=压力破片 H1 范数 `sqrt(‖p_h−p‖²+‖∇(p_h−p)‖²)`。新增 H1 诊断拟合：
  hanging r=1/2 `1.006/2.001`，voronoi `0.995/1.990`（即 H1 阶 r，非 r+1）；graded `1.092/2.203`。
  通量 L2 与预注册 E1 判定保留在报告 §7.4，避免与主表混淆。报告：`probe/energy/pf-rt-polygon-macro/report.md` §7。
- 其他通过：r=2 exactness/守恒（16/16，变异 0.955 红）/有限 patch SPD与 Neumann 常数核/gauge；
  独立审计 `research/lean/pf-rt-polygon-macro-audit-2026-12-18.md` 复核 `T/B/f/Gram/constant-row`
  到 1e-14–1e-16，并记录 Voronoi L3 条件数 ~1.6e8（未作 uniform 界）。
- Lean：`HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean`（20 theorems/4 defs）证明 congruence SPD/核、
  `B_macro=B_fine T` 下 Schur 合同、实际块转移单射、r=1,2 局部块几何单射；`lake build` 与
  `lean_verify check` PASS（标准三公理），statement-falsifying 变异 KILLED；与 adapter `T` 误差 0.0。
  全量 `python3 scripts/lean_verify.py gate` **PASS**（169 files / 1792 theorems / 1790 axiom checks /
  0 failures / 0 placeholders，189s；需先显式 build 前序未跟踪 `ReferenceGlobalMeanZeroGauge.lean`，
  该文件未纳入本轮提交；证据 `probe/energy/pf-rt-polygon-macro/lean-gate.txt`）。
  **未证**：ear-clipping 几何、实际 `W_ff/B_f`、owner 满射/`detJ/h_K` 前提、边界/gauge 连接、
  mesh-uniform 稳定性、逼近/一致性/误差、H1/L2 收敛根、完整 KKT SPD。T4 入 theorem-tree/
  assumption-ledger/manifest（`Q_macro_schur`）；Lean 证据 `research/lean/pf-rt-polygon-macro-lean-2026-12-18.md`。
- 集成文档：candidate `README.md`；`verdict-lean.json`；`research/lean/pf-rt-tri-proof-obligations.json`
  已改 target 为 `pf-rt-polygon-macro`（节点/边/质量义务共 16/19/9，validate VALID），并更新
  numerical/failure/registry/route/README campaign log。
- 未纳入提交：`.mimo-team/`、`tmp6yywgiwz.lean`、`HOFVM/PFRTTri/ReferenceGlobalMeanZeroGauge.lean`
  （后者为前序未跟踪文件；不得误带入本轮 commit）。
- 唯一下一步：先决定是否修订 `pf-rt-polygon-macro` 的 flux 目标（保留红记录）或重设计压力/通量空间；
  之后才能推进 actual `W_ff/B_f`/几何/gauge discharge 与稳定性+逼近+一致性+H1/L2 根定理。

### 0.12 Lean 收敛代码瘦身草稿（2026-12-19）

- 用户指出库中无关定理过多，要求先筛选直接证明收敛可能需要的 Lean code。已落盘草稿：
  `research/lean/pf-rt-polygon-macro-convergence-draft-2026-12-19.md`；
  机器可读 keep/drop：`research/lean/pf-rt-polygon-macro-convergence-keep-2026-12-19.json`；
  可编译的 44 文件 import 边界：`research/lean/pf-rt-polygon-macro-convergence-imports-draft.lean`。
- 筛选结果：全库 169 个 `HOFVM` 模块；最小不可省 2（`KktAlgebra` + `MacroPressureSchur`）；
  推荐局部核 22；若复用旧 Taylor 逼近则 43；加可选根模板 `ReferenceMixedConvergenceInterface` 共 44；
  建议排除 125（旧 tri 全局链单文件闭包 29–74 个、dyadic/witness/square/variable/vertex-dual/未用通用工具）。
- 新根计划：在 `HOFVM/PFRTPolygonMacro/` 新写 7 个模块（`MacroMesh`, `MacroSpaces`,
  `MacroErrorEquation`, `MacroStability`, `MacroApproximation`, `MacroConsistency`,
  `MacroConvergence`），不 import 旧全局链；R1 先闭合 `压力 L2 + 压力破片 H1 + 通量 L2 ≤ C h^r`，
  R2 再用对偶提压力 L2 到 `h^{r+1}`；**MacroStability（网格一致 Schur/inf-sup/能量强制）是主攻坚**。
- 当前只做草稿，**未移动/删除任何 125 个排除模块**；等新根在 44 文件边界内编译后再归档。
  草稿 import 边界已用 `lake env lean` 编译通过（无 sorry/axiom/占位，也不含任何收敛定理）。
