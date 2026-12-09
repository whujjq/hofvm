# HOFVM：内部矩有限体积格式与 Lean 形式化

> **当前定位（2026-12-09）**：L0 已闭合；P2 代数/装配链（L1.1–L1.4）完成；L1.5 建立了
> 误差方程与稳定性/一致性框架，但**两张底牌未翻**（一致性腿 = 面型残差界 / F1 DualCalMatch；
> 稳定性腿 = H6 hgradCtrl 或 inf-sup witness 真实化）。P3/P4 的**条件收敛机器已提前建成**
> （theorem-tree「L2 进展」L2.1–L2.13，条件以 H1–H13 显式 binder 呈现，0 sorry）；论文
> （paper/main.tex）已按「三范数条件收敛阶梯」组织。数值侧：η0 诊断已裁明欠阶是罚参数伪影
> （η0=1 恢复 4.3–4.7 阶），全系列 1/256 战役基建就绪备而未发。
> **当前唯一门控与下一步见 §7**（单一视图，勿在他处另立清单）。
>
> **不再预设的结论**（继续有效）：不能声称任意高阶格式已完整实现、不能声称任意阶收敛已由
> Lean 无条件证明、不能声称固定 patch 对所有次数保持 unisolvency。Neumann 小扰动路线已被
> 数值否定为通用稳定性证明；稳定性主路径 = 离散 inf-sup。

---

## 1. 项目目标与当前研究层级

项目的长期设想是研究高阶、紧致、守恒的内部矩有限体积格式，并用 Lean 验证其核心数学性质。根据现有证据，将目标重新分为四层：

| 层级 | 目标 | 当前定位 |
|---|---|---|
| **L0：证据可信** | 修复数值诊断和规格不一致，使现有实验可以支撑结论 | **✅ 已完成（2026-12-06）** |
| **L1：P2 闭环** | 完成平均保持重构、真实 recovery、消元装配、守恒、稀疏性及稳定性研究 | **进行中：L1.1–L1.4 已完成，L1.5 剩稳定性证书与一致性界（§7 主攻）** |
| **L2：P3 判定** | 检验高阶求积、采样秩、病态度和实际收敛阶是否支持继续推广 | **⚠️ 门控已越并追认（2026-12-09）**：原定"L1.5 闭合后启动"，实际 12-07–08 已提前建成 P3/P4 条件机器（L2.1–L2.13）；数值判定：结构网格 P3≈4.3、P4 于 η0=1 达 4.3–4.7，已构成 go 侧证据。本文档自此改为如实状态，不再声称门控未被触碰 |
| **L3：任意阶** | 在 P3 成功后研究一般 Pk 构造与误差理论 | **条件性长期目标；一维任意阶对偶基已证（Lagrange1D），多元 unisolvency 与求积误差界未做** |

论文近期应围绕 **"三范数条件收敛阶梯"（P2/P3/P4 + H1–H13 显式假设）** 组织（paper/main.tex
已按此成稿），而不是以“任意高阶 + 完整 Lean 收敛证明”为题。~~原“P2 单篇”计划~~已被阶梯
论文取代（2026-12-09 追认，见 §5）。

---

## 2. 已完成的客观工作

### 2.1 Lean 局部定理

早期已建立（条件性/抽象层级）：

- P2 Taylor 重构及精确性：`reconstruct_exact_quadratic`、`gradP_exact_quadratic`；
- 面通量代数：`faceFlux_conservation`、`faceBilin_symm`、`sipgA_symm`；
- 抽象 recovery：`Recovery.reproduction`、`MomentRecovery.reproductionLF`；
- 具体低阶对偶基：`p1_dual`/`p1_reproduction`、`p2_dual`/`p2_reproduction`；
- 一维任意阶 Lagrange：`lagrange1d_dual`、`reproduction1d`；
- 弱形式的数据局部性和条件性 Lax 代数模板。

### 2.1b 路线 A 主链定理（2026-12-06–07 新增，均为无条件定理）

| 文件 | 主要定理 |
|---|---|
| `AvgReconstruction.lean` | `cellAverage_quad`、`cellAverage_reconstructAvg`、`reconstructAvg_exact_quadratic`、`gradAvg_exact_quadratic` |
| `IntegratedFlux.lean` | `integratedSipgFlux_conservation`、`integratedSipgFlux_jump_zero_quadratic`、`integratedSipgFlux_exact_quadratic` |
| `AverageLeftInverse.lean` | `averageSampling_injective_iff`、`normal_det_unit_iff_fullColumnRank`、`lsLeftInverse_mul`、`lsRecover_comb`、`lsRecover_p2_*` |
| `EliminatedAssembly.lean` | `elimMom_eq_of_agreeOn`、`elimIntegratedFlux_local`、`assembledRow_eq_of_agreeOn`、`assemblyCoefficient_zero_of_not_mem`、`directed_reindex`、`global_mass_telescope_directed` |
| `EliminatedLinearity.lean` | `elimIntegratedFlux_zero/_add/_smul/_linear` |
| `RouteAAssembly.lean` | `lsRecoveryMatrix_mulVec`、`elimMom_lsRecoveryMatrix`、`physicalFlux_antisym`、`physical_reindex`、`physical_global_mass_telescope`、`routeA_assembledMatrix_mulVec` |
| `RecoveredErrorEquation.lean` | `recovered_error_equation`、`assembledMatrix_mulVec`、`error_eq_inv_residual` |
| `StabilityPerturbation.lean` | `isUnit_det_add_of_norm_lt_one`、`inverse_mulVec_norm_bound`、`error_bound_of_neumann(_model)`、`symmetricMain_add_recoveryPerturbation` |
| `InfSupStability.lean` | `error_bound_of_inf_sup`、`infSupModel_of_inverse_bound`、`error_bound_of_inf_sup_inverse` |
| `ConsistencyDefect.lean` | `fluxDefect_antisym`、`global_defect_telescope`、`exactPhysicalFlux_antisym`、`quadratic_fluxDefect_zero` |

`lean_verify.py audit`（2026-12-07 执行）：HOFVM 24 文件、120 定理（93 无条件 / 27 条件接口），0 占位，
全部 `#print axioms` 仅标准三项；`docs/theorem-tree.md` 同步无缺漏。
**口径同步（2026-12-08）**：`HOFVM/` 已增至 48 文件；后入库模块（EndToEnd/EndToEndHigh/
TaylorGeneric/CellMomHigh/AssemblyHigh/L2Duality/HrowBridge/AssemblyConsistency 等）
已补登记进 `docs/theorem-tree.md`「L2 进展」表（2026-12-09 对账：30+ 登记条目全部对上代码）。

### 2.2 P0 几何修复

已完成：

- `HOFVM/NstarCounterexample.lean`：用精确 ℚ 坐标固化 `nstar` 反例；
- `integratedNormal := rot90 (edgeVector ...)`；
- `integratedNormal_dot_edge`；
- `integratedNormal_shared_edge_reversed` 及共享端点版本。

当前复核结果（2026-12-07）：

- `lake build`：**3663 个任务全部成功**（2026-12-09 全量复核；原 3218 为 12-07 口径）；
- `lake env lean HOFVM.lean` 退出 0；
- `HOFVM/` 实际代码中未发现 `sorry` / `admit`（`CMath/` 遗留 42 处占位另有边界标注，见 `docs/LEGACY-CMath.md`）；
- 新增关键定理的 `#print axioms` 只有 `[propext, Classical.choice, Quot.sound]`。

旧 `sipgFlux_conservation` 已明确降格为“额外法向假设下的面级恒等式”，不再被解释为一般网格上的全局守恒定理。

### 2.3 路线 A 数值实现与实验矩阵（2026-12-06–07）

已形成 `py/cim_fvm/` 和 `docs/numerical-scheme-spec.md`，主要组件为：

- 单元平均作为守恒未知量；
- 平均保持的二次重构（含 $\Sigma_K$ 二阶中心矩修正）；
- 单值 SIPG 型面通量（$h_\sigma=\max(h_K,h_L)$，L0.3 裁决）；
- 邻域单元平均的最小二乘矩恢复（按 $h_K$ 尺度化基）；
- 消元后的稀疏线性系统；
- 非调和二次场回归测试；
- 多网格、各向异性、守恒和稀疏性实验。

红灯套件 A1–A4、A3g、A6、A6b 全绿；变异测试可红（A6b 抓诊断截断 bug，
A6 抓消融空转）。`py/tests/` 12 项单测全过（`test_scheme.py` 7 + `test_fvm_lab.py` 5）。

- **数据异常披露（4 项）**：扰动族各层独立扰动、层间非嵌套（rate 不可信、细层为负）；
  Kershaw P3 粗层前渐近（n≤32 负阶，32→64 恢复正阶）；tri/u2 P4 重构口径 L² 阶 3.24 与
  平均口径 4.90 末段分叉（待诊断）；sine（amplitude=0.1 畸变）网格 P4 的 n=32 异常
  （L²/H¹ 相邻对阶 2.67→−3.04 / 2.23→−3.64，L2 从 2.4e-3 突增到 1.2e-2，5 倍；疑似特定 n 下
  退化单元或恢复秩不足（`Recovery` 扩环到 5 环仍 RankError 风险），待诊断）。
  见 `paper/main.tex` §5 “Numerical evidence for the ladder (P3/P4)”（该处如实披露）与
  `docs/FAILURES-hofvm.md`（m6/m7 核对表 + 「SM-VFVM 网格适配」节 sine 异常行）。

**尺度化全矩阵（`experiments/results-l1/`，Windows 逐点落盘）**：

- M1：4 网格族 × P1/P2 × u1/u2 × n=8..128，共 80 点；
  L² 渐近阶 1.95–2.54，Hessian 贡献为**梯度阶 1→2**（P1 1.00–1.22 vs P2 1.95–2.57）；
- M2：Λ∈{I,diag(1,10),diag(1,100),rot10} × η0∈{1,4,10,40}，全配置稳定二阶；
- M3：局部残差 9e-14..2.6e-11，全局质量残差 1.7e-12..3.1e-10（双指标分列）；
- M4：nnz/row 饱和 quad ≤21、tri ≤25（紧致性数值证实）；
- M5：h_σ=min/max 单变量裁决，统一取 max。

**标准 P2-SIPG-DG 基线对照（`experiments/results-l1/baseline_sipg.csv`）**：
同网格同算例下 DG 的 L² 阶约 3、H¹ 阶约 2，但 n=128 时 DOF=196608，是路线 A 的 6 倍。
两者近似空间与算子结构不同，不作同型声称。

这些数值结果**不是** Lean 收敛证明，也不能替代稳定性分析与面型一致性界。

---

## 3. 当前不能越过的证据边界

### 3.1 P1 消融诊断（✅ 已修复重跑，2026-12-06，L0.1）问题原貌：P1 装配时虽然令 Hessian 为零，
但 `run_one` 和 `face_fluxes` 曾使用完整 `sch.rec.recover(u)`，没有把诊断用的 Hessian
同步清零——旧 M1 中 P1 的重构 L²、broken H¹ 和通量诊断不能用于比较 P1/P2。

现处置：`Scheme.recover(u)` 为唯一恢复入口（P1 清零 Hessian），全部诊断经它；M1 全 80 点
重跑（`experiments/results-l0/m1.csv`）。诚实结论（详见账本）：**Hessian 的真实贡献是
梯度阶 1→2**（grad rate P1 1.00–1.22 vs P2 1.95–2.57）；L2 阶两者皆 ~2，“Hessian 带来
L2 高阶”不成立。红灯 A6b（诊断 == H=0 截断参考）与 A6（消融不得空转）均可变红，
变异证据见 FAILURES 账本。

### 3.2 罚参数口径（✅ 已裁决统一，2026-12-06，L0.3）问题原貌：规格写 $h_\sigma=\min(h_K,h_L)$ 而代码用
$\max$。M5 单变量对照（其余全冻结，4 网格 × n=8..128）：等距网格两者相同；非均匀网格
max 误差常数持平或更优（err(min)/err(max) = 1.000/1.000/1.146/1.005），速率与稳定性无差。
**裁决：统一 $h_\sigma=\max(h_K,h_L)$**（规格 §1.2、代码默认、账本三处一致）；若 L1.5 强制性
证明要求 $h_{\min}$，用 `h_sigma_mode` 开关单变量切回。

### 3.3 局部残差与全局质量（✅ 已分列记录，2026-12-06，L0.2）

旧 A3 记录的是：

```python
max(abs(A @ u - rhs))
```

这是逐单元方程残差，不是规格中的全局质量残差。当前一个二次场算例的补充实测为：

```text
local_equation_max = 4.628e-14
global_mass_sum    = 1.082e-13
```

该结果很好，但全实验矩阵仍需正式记录局部和全局两种指标。

**✅ 已分列全矩阵记录（2026-12-06，L0.2）**：M3 全 16 配置输出
`local_residual`/`global_mass_residual` 两列（实测 local 9e-14..2.6e-11、global-mass
1.7e-12..3.1e-10），红灯 A3/A3g 独立验收；规格 A3l/A3g、论文、账本的“全局守恒”误标已全部更正。

### 3.4 固定 patch 存在明确的维数上限

二维三角形上的 \(P_k\) 维数为：

\[
N_k=\frac{(k+1)(k+2)}2.
\]

当前路线 A 的全局未知量只有单元平均，内部矩由邻域平均采样恢复。要从这些采样恢复全部 Pk 系数，至少需要 \(N_k\) 个独立采样。

所以：

> 当 \(N_k\) 超过固定 patch 的采样数时，设计矩阵必然不能满列秩。

因此必须区分：

- **逐阶紧致**：对每个固定 \(k\)，patch 可依赖 \(k\)，但不随网格规模 \(h\) 增长；
- **阶无关紧致**：patch 大小对所有 \(k\) 都有统一上界。

按当前“仅使用单元平均采样”的格式，第二种目标在任意高阶下不成立。若要坚持阶无关紧致，必须增加独立内部数据或改变矩的更新机制，那将构成另一种格式。

### 3.5 Pk reproduction 不等于 Pk 收敛阶

当前 P2 面中点通量较适合线性梯度。对 P3 及更高次数：

- 面梯度次数至少为二次；
- 中点求积一般不再精确；
- 必须提高面、边界和源项求积阶数；
- 必须控制恢复矩阵病态度和消元后算子的稳定性。

故不能用“任意阶多项式可精确恢复”直接推出“光滑解具有任意阶收敛”。

---

## 4. 重新安排后的研究任务

## L0：恢复证据可信度（立即执行）

### L0.1 修复 P1 自由度截断

给 `Scheme` 增加唯一恢复入口：

```python
def recover(self, u):
    rec = self.rec.recover(u)
    if self.degree == "P1":
        rec = rec.copy()
        rec[:, 3:] = 0.0
    return rec
```

`run_one`、`face_fluxes` 和后续所有诊断统一调用该入口。

**红灯断言：**

1. 对非调和二次场，P1 与 P2 的重构诊断必须不同；
2. 若两者完全相同，测试失败；
3. 修复后重跑 M1，再判断 Hessian 矩的实际贡献。

### L0.2 分开局部方程残差与全局质量残差

统一记录：

```python
r = A @ u - rhs
local_residual = np.abs(r).max()
global_mass_residual = np.abs(r.sum())
```

**红灯断言：**

- 两个指标分别进入 M3 CSV；
- 不得再把局部残差最大值单独命名为“全局守恒”；
- 面反对称、局部平衡和全局质量三个概念分别验收。

### L0.3 裁决罚参数 min/max

只改变 `min ↔ max`，其余配置冻结，比较：

- 收敛阶；
- 误差常数；
- 求解稳定性；
- 非均匀及扰动网格表现。

**完成判据：** 规格、代码和实验账本使用同一罚参数定义。

### L0.4 固化可复现证据

- 将最终 CSV、表格和复现命令从 `/tmp` 归档到工作区持久目录；
- 旧 P2-DG/SIPG 与路线 A 内部矩 FVM 分开标记；
- 旧 P1 消融数据标记为“诊断修复前，不作结论”。

---

## L1：完成 P2 数学与 Lean 闭环（近期主目标）

### L1.1 平均保持重构

**进展（2026-12-06）**：已新增 `HOFVM/AvgReconstruction.lean`，实现
`cellAverage`（重心扇三角 + 三边中点二次精确求积）、`meanCenter`、`sigmaAvg`、
`reconstructAvg` / `gradAvg` 和 `quadDataAvg`。以下三条已编译，且公理仅为标准三项：

1. `cellAverage_reconstructAvg`：真实单元平均 = `d.u`；
2. `reconstructAvg_exact_quadratic`：真实平均与真实导数矩下二次场逐点精确；
3. `gradAvg_exact_quadratic`：梯度精确。

核心求积恒等式为 `cellAverage_quad`；`meanCenter` 的一阶中心矩为零也已证明。
非退化要求显式写为 `area v ≠ 0`。以下保留原设计陈述作为定义依据：

路线 A 使用：

\[
p_K(x)=u_K-\frac12\operatorname{tr}(H_K\Sigma_K)
+m_K\cdot\xi+\frac12\xi^\top H_K\xi.
\]

Lean 新增 `reconstructAvg` 和二阶中心矩 `Sigma`，依次证明：

1. `cellAverage (reconstructAvg d) = d.u`；
2. 真实单元平均和真实导数矩下，二次场逐点精确；
3. 常数修正不影响梯度精确性。

现有 `reconstruct_exact_quadratic` 使用 `u=q(x_K)`，不能直接替代上述平均保持定理。

### L1.2 使用积分法向的真实通量

**进展（2026-12-06）**：已新增 `HOFVM/IntegratedFlux.lean`，在 L1.1 平均保持重构上
定义 `integratedSipgFlux`。以下三条已编译且公理仅为标准三项：

- `integratedSipgFlux_conservation`：由共享端点反向同时推出中点一致和法向反向，
  不再额外假设 `nstar w τ = -nstar v σ`；
- `integratedSipgFlux_jump_zero_quadratic`：同一二次场跨面跳为零；
- `integratedSipgFlux_exact_quadratic`：等于真实二次梯度的积分法向物理通量。

以下保留原设计与后续路线：

新增 `integratedSipgFlux`，从共享边几何证明：

```lean
theorem integratedSipgFlux_conservation
    ...
    (hedge : edgeVector w τ = -edgeVector v σ) :
    integratedSipgFlux ... + integratedSipgFlux ... = 0
```

证明链：

```text
hedge
→ integratedNormal_shared_edge_reversed
→ 平均梯度对称 + 跳反对称
→ ring
```

随后证明二次精确场的跳零与物理通量精确。罚项先在 ℚ 代数层保留抽象参数，在 ℝ 分析层再连接实际尺度。

### L1.3 超定平均采样的左逆 recovery

**进展（2026-12-06）**：已新增 `HOFVM/AverageLeftInverse.lean`，实现
`averageSample`、`averageDesignMatrix`、`FullColumnRank`、`lsLeftInverse` 和
`lsRecover`。已证明且公理仅为标准三项：

- `averageSampling_injective_iff`：系数采样单射 ⇔ 设计矩阵满列秩；
- `normal_det_unit_iff_fullColumnRank`：利用 `ker (AᵀA)=ker A`，满列秩 ⇔
  `IsUnit (AᵀA).det`；
- `lsLeftInverse_mul`：`(AᵀA)⁻¹Aᵀ * A = 1`；
- `lsRecover_comb`：超定平均采样精确返回原系数；
- `lsRecover_p2_reproduction` / `_gradient` / `_hessian`：P2 函数、梯度与 Hessian
  均精确恢复。

以下保留原设计陈述：

路线 A 不是同维节点对偶，而是：

- P2 有 6 个基系数；
- patch 平均采样数通常大于 6；
- 最小二乘恢复矩阵是采样矩阵的左逆。

建议抽象为：

```text
sample       : P2 → Fin M → ℚ
recover      : (Fin M → ℚ) → P2
leftInverse  : recover (sample q) = q
```

证明顺序：

1. 单元平均采样在 P2 上单射；
2. 等价于设计矩阵满列秩；
3. 最小二乘构造左逆；
4. 对任意二次场恢复梯度和 Hessian 精确；
5. 恢复算子对全局单元平均线性与局部。

### L1.4 消元装配、全局守恒和稀疏性

**进展（2026-12-06）**：已新增 `HOFVM/EliminatedAssembly.lean`，以
`elimMom : d_K = C_K u` 和 `elimIntegratedFlux` 显式实现 `F ∘ C`。已证明且公理仅为
标准三项：

- `elimMom_eq_of_agreeOn`：恢复只读取本 patch；
- `elimIntegratedFlux_local`：通量只读取两侧 patch；
- `assembledRow_eq_of_agreeOn`：装配行只读取 `rowSupport`；
- `assemblyCoefficient_zero_of_not_mem`：支撑外矩阵元素严格为零；
- `face_pair_sum_zero`、`global_mass_telescope`：内部面成对抵消，全局质量与边界残差分离；
- `directed_reindex`、`global_mass_telescope_directed`：具体 `left/right` 有向面网格上，
  按单元求和严格重索引为按无向面求和，内部面质量残差因此消失。

局部通量所需的 `RowLocal` 证书均显式列为前提，没有从结论倒塞假设。以下保留后续稳定性路线：

真实算子为：

\[
d_K=C_Ku,\qquad A_{\mathrm{FVM}}=F\circ C.
\]

需要证明：

1. `support (C_K) ⊆ patch K`；
2. 面通量只读取两个相关 patch；
3. 装配行只耦合这些 patch 的并集；
4. 非相关位置的矩阵元素为零；
5. 内部面通量望远镜抵消；
6. 全局质量等于源项加边界通量。

### L1.5 恢复后 FVM 的稳定性与一致性

**进展（2026-12-06，第一步）**：已新增 `HOFVM/RecoveredErrorEquation.lean`，定义
`assembledMatrix` 与 `truncationResidual`，证明 `assembledMatrix_mulVec`（矩阵作用就是
实际逐单元通量和）和 `recovered_error_equation`（`A(u-u_h)=Au-f`）。误差方程已经引用
真实 `F ∘ C` 装配，不是条件性 Lax 外壳。新增
`py/cim_fvm/operator_diagnostics.py` 实测对称缺陷、非正规缺陷、奇异值和条件数；
小网格已观察到非零非正规缺陷，故不得默认 SPD。新增
`error_eq_inv_residual`：可逆时 `u-u_h = A⁻¹ · truncationResidual`，稳定性分析对象明确为
真实装配矩阵逆。

**进展（Neumann 路线）**：`HOFVM/StabilityPerturbation.lean` 已证明
`isUnit_det_add_of_norm_lt_one`（`‖S⁻¹E‖<1 ⇒ S+E` 可逆）、
`inverse_mulVec_norm_bound`（`‖(S+E)⁻¹r‖ ≤ (1-‖S⁻¹E‖)⁻¹‖S⁻¹‖‖r‖`）、
`error_bound_of_neumann` 与 `error_bound_of_neumann_model`。证书只需
`A=S+E`、主部可逆和小扰动三项；不再需要预设 SPD 或另设抽象 `hcoer`。
`NeumannModel` 将实际算子、逆范数界和一致性界接入同一误差估计。
数值诊断已同步计算 `neumann_rho = ‖S⁻¹(A-S)‖`，用于判定该路线适用范围。

初步诊断：σ_min 持续下降、误差/残差放大率上升，残差下降不能替代稳定性证明；
η₀ 过大时对称主部可转负，需限制参数或改走 inf-sup。进一步的 ρ 扫描显示，只有
quad/η₀=4/n=4 满足 ρ<1，细化后 ρ 持续增大，故 Neumann 不能作为通用证明。
已新增 `HOFVM/InfSupStability.lean`：`InfSupModel` 为每个误差向量给出非退化测试
witness，`DualConsistencyBound` 控制残差配对，`error_bound_of_inf_sup` 直接给出
`‖u-u_h‖ ≤ Cstab·Ccons·h²`，不需要对称性或 Neumann 小扰动。
`infSupModel_of_inverse_bound` 进一步用连续逆转置构造 witness，
`error_bound_of_inf_sup_inverse` 将常数显式化为 `‖toEuclideanCLM(A⁻¹ᵀ)‖`。
另新增 `HOFVM/ConsistencyDefect.lean`：两个各自反对称的通量，其缺陷也反对称，
`global_defect_telescope` 保证内部面缺陷抵消；`exactPhysicalFlux_antisym` 与
`quadratic_fluxDefect_antisym` 给出精确通量实例，`quadratic_fluxDefect_zero`
进一步证明二次场缺陷逐点为零。
**进展（2026-12-07，缺陷可加分解）**：`HOFVM/ConsistencyBound.lean` 证明
`CellMom` 数据的重构/通量线性（`gradAvg_add`、`reconstructAvg_add`、
`integratedSipgFlux_add`）、真实通量梯度线性（`exactPhysicalFlux_add`）和
`physicalFluxDefect_add`；`defect_eq_remainder` 给出收口定理：二次部分缺陷为零 ⇒
一般缺陷严格等于残余部分缺陷。
**进展（2026-12-07，缺陷两部分拆分）**：`absNorm`（ℚ 层绝对值和范数）与
`abs_dot_le`（点积控制）给出估计骨架；`physicalFluxDefect_eq_parts` 将缺陷严格拆为
**梯度部分 + 跳跃部分**（`fluxDefectGrad` / `fluxDefectJump`），各自有具名绝对值界
（`abs_fluxDefectGrad_le`、`abs_fluxDefectJump_le`）；`physicalFluxDefect_bound_of_parts`
收口：两部分各自受控 ⇒ 总缺陷受控。一致性证明只剩两个具名待估量
（`RemainderDefectBound`，需 Taylor 余项 / Bramble–Hilton 型估计于 ℝ 分析层完成）。
**进展（2026-12-07，分量界）**：`HOFVM/RemainderBounds.lean`（ℚ 代数层）把两个具名量的界
从整体残余缺陷**拆到分量误差**（δu、δm、δH、δg）：`absNorm_gradAvg_le`（梯度重构分量界）、
`abs_reconstructAvg_le`（重构值分量界）、`abs_second_moment_le` / `abs_linear_term_le` /
`abs_quad_term_le`（矩项逐项界）、`abs_sub_add3_le`（五项拆绝对值）。
**ℝ 分析层待估目标收口为逐分量 Taylor 余项界**（|δu|≲h³、|δm|≲h²、|δH|≲h、|δg|≲h²），
其余全是 ℚ 代数。全部 5 定理 0 `sorryAx`。
**进展（2026-12-07，ℝ 层 Taylor 基础设施）**：`HOFVM/Taylor.lean`（0 sorryAx）落地
Bramble–Hilton 所需的一元核心：`taylorWithinEval_one`/`taylorWithinEval_two`（一/二阶显式展开）、
`abs_taylor_remainder_le`（Lagrange 余项界 `|Rₙ| ≤ C·|x−x₀|^{n+1}/(n+1)!`，任意 n），
以及三个具名界：`abs_taylor2_value_remainder_le`（δu 型，h³）、`abs_deriv_remainder_le`
（δm/δg 型，h²）、`abs_deriv2_remainder_le`（δH 型，h）。基于 Mathlib
`taylor_mean_remainder_lagrange_iteratedDeriv`，全局 `ContDiff` 假设。
**进展（2026-12-07，沿线段二元化）**：`HOFVM/LineRestriction.lean`（0 sorryAx）落地路线 (a)：
方向导数三级定义（`dirDeriv`/`dirDeriv2`/`dirDeriv3`）、线段限制链式法则
（`hasDerivAt_line` 系列 + `deriv_line`/`deriv2_line`/`deriv3_line` 显式等式），
以及 **segment 级三具名界**：`segment_value_remainder_le`（δu，C/6）、
`segment_grad_remainder_le`（δm/δg，C/2）、`segment_hess_remainder_le`（δH，C）。
对任意实赋范空间 E 成立（应用时取 `Fin 2 → ℝ`），长度信息吸收进三阶方向导界 C。
**进展（2026-12-07，ℝ 桥接收口）**：`HOFVM/RemainderBridge.lean`（0 sorryAx）建立
ℝ 标量镜像 `reconR`/`gradR`（与 `reconstructAvg`/`gradAvg` 同形），`reconR_cast` 把镜像与
ℚ 定义钉死（变异测试意义）；ℝ 版分量界 `abs_reconR_le`/`absNorm_gradR_le` 与
`reconR_bound_of_component_bounds`（δu/δm/δH 分量上界 ⇒ 残余重构值界）；
缝合定理 `segment_recon_remainder_le`：segment Taylor 界（C/6、C/2、C）代入分量传播，
得 `|残余重构值| ≤ C·(1/6 + 2|ξ| + 6(|Σ|+|ξ|²))`。
设计细化记录：真实函数数据为 ℝ 值，故桥接采用 ℝ 标量镜像而非单纯 `Rat.cast` 提升；
旧 ℚ 文件零改动。
**进展（2026-12-07，几何量界）**：`HOFVM/GeomBounds.lean`（0 sorryAx）落地缺口 3：
形状正则假设 `ShapeRegular v h`（非退化 + 重心扇一致定向 + 顶点/形心局部坐标 ≤ h），
`xiAvg_mid_le`/`xiAvg_cellMid_le`（面中点局部坐标 `|ξ_i| ≤ h`）、`triAvg_xi_mul_le`/`sigmaAvg_le`
（二阶中心矩 `|Σ_ij| ≤ h²`）。这是收敛证明的几何地基。
**进展（2026-12-07，缺口 4 标度与范数界）**：`HOFVM/DirDerivNorm.lean`（0 sorryAx）
证明方向导对方向的 1/2/3 次齐次性（`dirDeriv_smul`/`dirDeriv2_smul`/`dirDeriv3_smul`），
并给出光滑性常数到线段界的传递 `dirDeriv3_line_bound_of_smooth`：
`|dirDeriv3 f d x| ≤ M·‖d‖³` 与 `‖d‖ ≤ h` 组合得沿线段三阶导 `≤ M·h³`。
光滑性常数 `M`（三阶导范数）与网格尺寸 `h` 分离，是 `C = M·h³` 的 Lean 化表述
（等价于 `‖fderiv³ f‖` 一致有界，论文中的标准光滑性假设）。
**进展（2026-12-07，缺口 1 链式法则 + 障碍记录）**：`HOFVM/GradientRemainder.lean`（0 sorryAx）
落地梯度限制的一/二阶链式（`fderiv_line_hasDeriv`/`fderiv_line_hasDeriv2`）。
**已知障碍**：梯度/Hessian 余项范数界需取 `‖fderiv³ f x‖`，但 Mathlib 的三重
`ContinuousLinearMap`（`E →L E →L E →L ℝ`）**无 Norm 实例**（synthInstanceFailed，加
CompleteSpace 亦然）；出路是改用 `iteratedFDeriv ℝ 3 f`（ContinuousMultilinearMap，有 opNorm）
重写，正并行探索中。
**进展（2026-12-07，梯度/Hessian 余项范数界）**：`HOFVM/GradientRemainder.lean` 突破
三重 CLM 无 Norm 障碍（经 `iteratedFDeriv_three_apply` 桥接），证成
`gradient_remainder_le`（‖∇f(x)−(∇f(c)+Hf(c)(x−c))‖ ≤ M‖x−c‖²）与
`hessian_remainder_le`（‖Hf(x)−Hf(c)‖ ≤ M‖x−c‖），均 0 sorryAx。
这是缺口 1 的 ℝ 分析地基：δm=O(h²)、δH=O(h) 的向量值范数形式。
**进展（2026-12-07，梯度/Hessian 缺陷界）**：`HOFVM/FluxDefectBound.lean`（0 sorryAx）
把余项范数界打包成缺陷界：`gradient_defect_le`（‖∇p(x)−∇u(x)‖ ≤ M‖ξ‖²）、
`hessian_defect_le`（‖Hp(x)−Hu(x)‖ ≤ M‖ξ‖）。值余项 δu=O(h³) 由
`RemainderBridge.segment_recon_remainder_le` 覆盖。缺口 1 的 ℝ 分析层已齐。
**进展（2026-12-07，P4 面通量求积修复）**：数值诊断锁定 P4 收敛阶不足的根因——
**面通量单点中点求积**（`|σ|·g(mid)` 代替 `∫_σ g ds`），修复为 3 点 Gauss 面求积后
P4 quad u1 L² 阶 2.8→3.85（回升）、P3 保持 ~4 阶、四次多项式保持机器精度（3.95e-14）。
记账见 `docs/FAILURES-hofvm.md`。这是构造 3/4 阶格式的关键突破。
**方向修正（2026-12-07，强制性框架）**：审查确认「裸 2-范数 inf-sup 常数 ‖A⁻¹ᵀ‖ ~h⁻² 发散」，
收敛证明改用 **FVM 标准的「离散能量范数 + 强制性」框架**（非线性系统稳定性）：
* `HOFVM/CoerciveConvergence.lean`：`coercive_convergence`（`hcoer` + `hcons` → `‖u−u_h‖ ≤ (Ccons/c)·h^k`）、
  `dgNorm`（|K| 加权离散能量范数）、`sipg_matrix_convergence`（经 recovered_error_equation 真实接入）；
* `HOFVM/DefectBoundsR.lean`：ℝ 层缺陷界（梯度/跳跃/面缺陷 ≤ C·h²·|σ|，罚参数 η~1/h 显式）；
* `HOFVM/DiscretePoincare.lean`：离散 Poincaré / 面值控制 / `hgrad_ctrl_of_poincare`（作显式假设）。
`hcoer`、`hgrad_ctrl`（离散 Poincaré）是 FVM 文献常见假设，作 binder。
**收敛定理拼装完成（2026-12-08，条件形式）**：正确框架的完整条件收敛定理已落地（40 文件、260 定理、0 sorry）：
* `HOFVM/ConsistencyAssembly.lean`：面缺陷→单元残差→全局 ℓ2→DualConsistencyK（一致性腿）；
* `HOFVM/CoercivityAssembly.lean`：`hbridge`（FaceGradCtrl → Coercive energyNorm）+ η 足够大（强制性腿）；
* `HOFVM/FVMConvergence.lean`：`fvm_convergence_l2`（ℓ2 口径，`hcoer`+`hcons`→`‖u−u_h‖_{ℓ2}≤(Ccons/c)·h^k`）、
  `fvm_convergence_of_face_bounds_l2`（面界+基数+强制性→k 阶端到端）。
范数统一为 ℓ2（`Fin C→ℝ` 默认 sup 范数下 Cauchy–Schwarz 不成立，已修正）。
**进展（2026-12-08，范数接线）**：`HOFVM/NormBridge.lean`（0 sorryAx）解决两腿范数错位：
证明 `no_l2_energyNorm_equivalence`（energyNorm 是跳**半**范数，常数场核——`energyNorm(1)=0`
而 `l2(1)=√C>0`，故 l2 界不可由 energyNorm 推出）+ `energyNorm_constField_le_l2`（正向控制）；
主定理 `fvm_convergence_energy`（energyNorm 口径收敛）+ `fvm_convergence_energy_of_gradCtrl`
（hbridge 两腿接线，c=coerConst）。**用户决策：主定理 energyNorm 口径 + l2 作推论（带平均模控制假设）**。
**端到端条件收敛定理完成（2026-12-08，三方向并行整合）**：`HOFVM/EndToEnd.lean`（0 sorryAx）
主定理 `fvm_end_to_end_energy`（energyNorm 口径，`Cface = 2·rowAbsSum Λ·M3 + Cj·η0/L0`，
h-标度 h³ + 面基数 ⇒ 有效二阶）+ 推论 `fvm_convergence_l2_of_mean`（带 hmean 平均模假设）+
旁支 `residual_dual_l2_of_face_bounds`（矩阵口径 hrowMat 已由 `AssemblyConsistency.hrow_of_hrhs` 部分 discharge）。
`HOFVM/AssemblyConsistency.lean`：hrow 最小闭合（hrow_of_hrhs）+ hcell 组装 + T4 求积 binder。
假设账本 13 项见 `docs/assumption-ledger.md`（statement/文献来源/从零证明路径/现状）。
论文的假设总清单是 `paper/main.tex` §5「Explicit hypotheses」的 **(H1)–(H13)**；
与账本 A/B/C/D/E/F 旧编号（含 horth/hB/hrow/hrhs 等 binder 旧名）的逐一对照见账本 §0
（两套均为 13 项但分解不同，H1–H13 含对偶腿）。
**L² 全局收敛对偶腿完成（2026-12-08）**：`HOFVM/L2Duality.lean`（0 sorryAx，Aubin–Nitsche）：
`l2_error_of_dual_k1`：能量范数界 `C_E·h^k` ⇒ **L² 界 `C·h^{k+1}`**（对偶提升一阶，
与 P3 实测 L²≈4.3 = k+1 吻合）；副线 `l2_error_of_dual_residual`（免正交，残差口径）。
命名 binder：hdual（对偶可解，=H7）、hdualreg（对偶正则性——离散 H² 正则，Chen–Luskin 1981 /
Ewing–Russell–Wheeler 1983 标准，=H8）、happrox（对偶插值，=H9）、horth（正交，=H10）、
hB（有界性，=H10）；L²-lift 复述项 = H13（见 paper/main.tex §5）。
**论文 P3/P4 分析入稿（2026-12-08）**：论文 12 页——新增「三层收敛阶梯」独立节
（局部 δ 系列 → 能量 h^k → L² h^{k+1}，Pk 阶数对照表）+ 高阶 rates 数据对照；
按纪律压缩 §3 Lean 定理清单（40 行删净，只留 machine-checked 一句 + 公理卫生声明）。
**P3/P4 装配一致性完成（2026-12-08）**：`HOFVM/AssemblyHigh.lean`（0 sorryAx）：
泛型幂面缺陷界（p 阶，P2 退化）+ hrow3/hrow4（`hrow_of_hrhs` D-参数化例化，零新证）+
hcell3/hcell4（|r_K| ≤ 2·M·C3·h⁴ / 2·M·C4·h⁵）+ fvm_convergence_P3/P4。
P3/P4 主定理链闭合：TaylorGeneric（局部）→ CellMomHigh（分量）→ AssemblyHigh（面/单元）→
EndToEndHigh（energy h³/h⁴）→ L2Duality 例化（L² h⁴/h⁵）。
**P3/P4 端到端条件定理（2026-12-08）**：`HOFVM/EndToEndHigh.lean`（0 sorryAx）：
`fvm_end_to_end_energy_k3`（energyNorm ≤ C·h³）/ `_k4`（≤ C·h⁴）+ L² 提升例化
`l2_convergence_k3`（L² ≤ C·h⁴）/ `_k4`（≤ C·h⁵，经 `l2_error_of_dual_k1` 泛型 k 提升）。
命名 binder hrow3/hrow4（P3/P4 装配一致性，=paper H11）+ hDface3/4（=H12）+ 对偶五项（=H7–H10/H13）。
**泛型 k 阶局部余项完成（2026-12-08）**：`HOFVM/TaylorGeneric.lean`（0 sorryAx）：
`abs_taylor_component_remainder_le`（泛型 (k,j) 族，|δ_j| ≤ M·h^{k+1−j}/(k+1−j)!，sharp 阶乘）、
`iteratedDeriv_line_eq`（任意 j 的沿线链式桥）、E 层 `value/gradient/hessian_remainder_generic_le`、
P3/P4 例化 12 个 corollary（δu≤Mh⁴/24、δm≤Mh³/6、δH≤Mh²/2、δT≤Mh；k=4 同型 h⁵/120 起）。
与 GradientRemainder 并列（P2 显式 fderiv 链 vs 泛型 taylorWithinEval）。
**P3/P4 矩结构例化完成（2026-12-08）**：`HOFVM/CellMomHigh.lean`（0 sorryAx）：`CellMom3`/`CellMom4`
（10/15 分量，(k+1)(k+2)/2 例化）、`reconstructAvg3/4`（Pk 平均保持重构，胞平均=d.u 已证）、
`reconR3/4` 镜像 + 分量界链（`bound_of_component_bounds` 五通道 Au/Am/AH/AT/AQ →
`segment_*_le_fixed` → O(h⁴)/O(h⁵)）。ofP2/ofP3 嵌入后=现有 reconstructAvg，P2 零改动。
**三层收敛口径已明确分立**：局部重构余项（喂一致性）≠ 全局能量范数（h^k）≠ 全局 L²（h^{k+1}，对偶）。
剩余待 discharge binder（2026-12-08 口径同步）：~~hrow 连接引理~~ 已闭合——
`aH_eq_residual_pairing`（0 假设）且一般 `∀ v` 形态已证伪（`hrow_general_form_false`，
`HOFVM/HrowBridge.lean`）；余下为 **DualCalMatch（F1，双口径面通量匹配）**、
hDface（=H12）、hmeanspectral/hmeanembed、hgrad_ctrl（=H6）、网格基数（=H2）、
η 足够大（=H4）、taylorGAvg 识别、对偶五项（=H7–H10/H13）——均显式假设（FVM 文献标准），
非无条件定理；完整清单以 `paper/main.tex` §5 的 H1–H13 为准（对照表见
`docs/assumption-ledger.md` §0）。

以下保留原研究要求：

当前算子不是所有 DG 自由度共同参与的标准 SIPG 双线性型，而是恢复消元后的算子。因此：

- 不默认其对称或 SPD；
- 不直接套用标准 SIPG 强制性；
- 需要研究恢复后能量、单元平均范数和误差方程；
- 数值上补充条件数、奇异值及非正规算子诊断；
- Lean 中最终从格式推导 Lax 所需的稳定性和一致性，而不是继续作为 `hcoer` / `hconsist` 输入。

**L1 完成判据：** P2 的代数精确性、真实 recovery、消元装配、全局守恒、稀疏性及适定性形成同一条可核验链；收敛声明与实际证明范围一致。

---

## L2：P3 强制 go/no-go 试金石

只有 L0 的证据修复完成，且 P2 的基本算子定义稳定后，才开展 P3。

### L2.1 代数与采样可行性

P3 在二维三角形上有 10 个系数。必须：

- 构造平均保持 P3 重构；
- 检查平均采样矩阵满列秩；
- 记录每个 patch 的采样数、扩圈率和相对奇异值；
- 使用尺度化、尽量正交的基，避免直接用病态单项式基掩盖问题。

**红灯断言：**

- 非调和三次场 reproduction 误差 `< 1e-9`；
- 所有测试单元满足既定秩阈值；
- patch 大小对固定 P3 不随网格细化增长；
- 若固定 patch 不满秩，必须判红，不得静默扩大后仍称原 stencil 不变。

### L2.2 高阶求积

将面、边界和源项求积提升到与 P3 相匹配的精度，并证明或数值验证：

- 三次场下的精确性；
- 共享边两侧在同一物理点求值；
- 求积改变是单变量实验，不与其他格式变化混合。

### L2.3 数值阶判定

使用修正后的 degree 诊断，对 P1/P2/P3 做真正的消融：

- 至少两类网格；
- 至少两个非平凡制造解，包含非调和场；
- 分别报告重构 L²、单元平均误差和 broken H¹；
- 预先固定渐近区和判据，不在看到结果后裁剪数据。

**继续任意阶研究的最低建议门槛：**

- P3 在上述测试中稳定复现；
- P3 的 L² 渐近阶建议达到 **≥2.85**，并在相同测试中明确优于 P2；
- 不出现随 \(h\to0\) 恶化的秩或病态度失控。

该门槛用于判断是否值得继续，不等于预先宣称理论阶已经证明。

### L2.4 决策表

| P3 结果 | 后续决策 |
|---|---|
| 精确、稳定且明确超过 P2 阶数 | 进入一般 Pk 研究 |
| 精确但仍是二阶 | 停止任意阶扩张，转查通量/一致性瓶颈，聚焦 P2 论文 |
| 固定 patch 失秩 | 承认阶无关紧致不成立；选择 patch 随 \(k\) 增长或修改格式 |
| 病态度或稳定性失控 | 先研究正交基、加权和恢复稳定性；未解决则不进入 Pk |
| 仅个别网格或算例提高 | 只记为提示性证据，不进入一般阶声称 |

---

## L3：仅在 P3 成功后开展任意阶研究

若 P3 通过，再研究：

1. 多重指标 Pk 基及平均保持公式；
2. 维数 \(N_k\) 与采样数/patch 规模的显式关系；
3. 高阶面、边界和源项求积；
4. 恢复矩阵病态度与左逆稳定性；
5. 恢复消元后算子的稳定性和一致性；
6. 对每个固定 \(k\) 的误差界，允许常数依赖 \(k\)。

任意阶结论必须采用类似形式：

```text
对每个固定 k，在明确网格、采样、求积、解正则和稳定性假设下，
格式具有某种误差阶。
```

不得将“对所有 \(k\) 统一紧致、统一稳定常数、统一收敛常数”作为默认结论。

---

## 5. 论文路线调整

### 近期可发展的论文主题

> **实际成稿（2026-12-09）：「三范数条件收敛阶梯」（paper/main.tex，H1–H13 显式假设）**。
> 下面的 P2 单篇框架保留作备选/拆分方案，不再是当前主稿的描述。

> **一种二次内部矩有限体积格式：构造、数值验证与部分 Lean 形式化**

可使用的贡献点：

- 平均保持的内部矩重构；
- 单值守恒通量与局部最小二乘恢复；
- 多网格和各向异性数值验证；
- `nstar` 反例、`integratedNormal` 及局部代数定理的机器验证。

### 投稿前仍需补足（2026-12-07 状态）

1. ✅ 修复并重跑 P1/P2 消融（L0.1，Hessian 贡献 = 梯度阶 1→2）；
2. ✅ 正式记录全局质量账本（L0.2，双指标分列）；
3. ✅ 统一罚参数和格式规格（L0.3，h_σ=max）；
4. ✅ 增加标准 P2-SIPG-DG 同网格基线对照（DOF/误差/稀疏性）；
5. 🟡 分析恢复消元后算子的适定性和误差机制——Neumann/inf-sup 两条路线已定理化，
   但真实 `F ∘ C` 的逆范数证书与面型一致性界尚未卸载；
6. ✅ 明确 Lean 已证明与未证明的边界（theorem-tree、LEGACY-CMath、论文均标注）；
7. ✅ 提供可复现代码、配置和结果表（experiments/results-l1/、REPRO.md、win_* 脚本）；
8. ⬜ hbig vs η0=1 张力裁决（§7 P3），罚参数段落才自洽；
9. ⬜ 两处引文核实（MathSciNet/馆藏：Chen–Luskin、Cheng–Wu–Zhang）；
10. ⬜ P2 仅 ~2 阶的解释段（或降理论预期的表述）；
11. ⬜ sine 网格异常可复现（归档原始脚本或降级为"未复现记录"）。

**当前不宜作为论文标题或摘要结论的内容：**

- “任意高阶格式已经实现”；
- “任意阶收敛已由 Lean 证明”；
- “固定 stencil 对所有次数均适用”；
- “Hessian 矩是现有二阶结果的已证实来源”；
- “旧 A3 已完整证明全局守恒”。

---

## 6. 统一验收纪律

每个研究节点必须同时回答：

1. **编译/实验是否通过？**
2. **定理或指标是否真正表达了目标？**
3. **是否引用了实际格式，而非抽象同名外壳？**
4. **是否被下游根定理或论文结论实际使用？**
5. **是否有能变红的反例或变异测试？**

Lean 节点：

```bash
cd ~/AI/hofvm
lake build
lake env lean HOFVM.lean
```

关键定理检查：

```lean
#print axioms HOFVM.<theorem_name>
```

数值节点：

- 账本记录：实验、配方、关键指标、与断言比较、红/绿、排除了什么；
- 一次只改变一个核心变量；
- 数值结果用于交叉验证，Lean 证明用于形式化判据；
- **探针（一次性脚本）**：只回答一个数值问题、文件名显式、打印中间量、不入正式代码；
  写完自查变量遮蔽（循环变量不得复用外层名——实测踩过 `n` 被面循环改写的坑）；
- **后台/远程作业交班**：收工报告必须列「还在跑的进程 + 输出路径 + 谁收尾」；长任务一律
  托管（bg_run / 远端 Start-Process 重定向），禁止裸进程交班（通知不会再来，成果会丢）；
- **文档对账**：定期 `bash scripts/check-drift.sh`，引用失效即修；编号/状态/计数类数字
  过期视同 bug（历史教训：3162 jobs 陈旧数、三套编号撞名、n=16/n=32 笔误矛盾）。
- 命题或规格错误必须写入 `docs/FAILURES-hofvm.md`，不能用额外假设或静默调参掩盖。

### 远程作业运行方式

Windows 上的实验必须用**逐点落盘**的方式跑（详见 `docs/win-remote-runs.md`）：

```bash
scripts/win_run.sh m1 8,16,32,64,128   # 同步代码 + 计划任务启动，SSH 断开不被杀
scripts/win_status.sh                  # 随时查：done/total、ETA、当前点、末指标
scripts/win_watch.sh                   # 盯到推进/结束/卡住才返回（供 bg_run 汇报）
```

每个算例点跑完即写 `<module>.csv` / `progress.json` / `progress.log`；中断后重跑会自动续上，
不会丢已完成的结果。不要再用"跑完才写一次 CSV"的方式提交长作业。

---

## 7. 唯一下一步（当前门控单一视图，2026-12-09 重排）

**重心只有一个：把条件变定理。** P3/P4 条件机器已建成（不再扩建）；数值网格加深只是
渐近区佐证，不是瓶颈。按优先序：

### P1 · 一致性腿（论文强度收益最大）
1. **★ G1 hjump 接线**：引理层已闭合（2026-12-09，`HOFVM/JumpBounds.lean`：具体 `uJumpOf3/4` +
   跳桥 + geom 例化 + `hjump3/4_of_component_bounds`，0 sorry 三公理）——**收敛阶的“阶”
   已有机器证明的来源**；剩两步：faces 携矩后例化进端到端定理、分量界 δ/hstar 假设待
   Recovery 侧 discharge；
2. **面型残差一致性界**：从二次缺陷为零（`quadratic_fluxDefect_zero`）出发，用 Taylor
   余项估计光滑解的通量缺陷，证成 `DualConsistencyBound`（负范数界）；
3. **F1 DualCalMatch**：双口径反对称化匹配（矩阵口径有向缺陷 = 能量口径误差面通量的
   反对称化）——HrowBridge 已把缺口收窄到这一步，是 hrow/hDface 族 binder 的最后闭合点。

### P2 · 稳定性腿（两条路选一主攻）
4. **H6 hgradCtrl（离散 Poincaré / 面梯度控制）**：statement 已形式化（`DiscretePoincare.lean`）
   + 归约已证（`hbridge`）；证出它即得完整强制性；或：
5. **inf-sup witness 真实化**：把 `infSupModel_of_inverse_bound` 的逆转置 witness 接到
   `assembledMatrix` 的实际 `IsUnit A.det` 与范数估计。

### P3 · 口径裁决（论文表述自洽的前提）
6. **hbig vs η0=1 张力**：经验最优 η0=1 与理论下界 `4·C_grad<η_σ` 矛盾（spec §1.2.1 列了
   三种可能），需裁决或明示适用域；否则罚参数段落前后打架。

### 次级（并行低成本，防审稿人戳洞）
7. P2 实测仅 ~2 阶 vs 条件 L² 预测 3 阶的解释（论文已披露未解释）；
8. sine 网格族异常的可复现性（原始脚本未入库，FAILURES-hofvm「SM-VFVM」节）；
9. 两处不可核实引文（投稿前查 MathSciNet/纸质馆藏，paper 内 TODO 已标）；
10. P0.3：Lean 侧 `reconstruct` 平均口径改造（消"两个口径"差异）。

**纪律**：在 P1/P2 真正落地之前，不宣称 P2 收敛主定理闭合；不再扩建条件机器；
1/256 数值战役（基建已就绪）只在需要渐近区证据时启动，不为加网格而加网格。

---

## 8. 后续研究建议（Gemini Suggestion · 2026-12-06）

> **[Gemini Suggestion]** 以下内容基于对当前数值代码、实验 CSV、论文表格及 Lean 4 定理树的逐项核验后补充，用于明确后续研究优先级与待修隐患。

### 8.1 当前核验确认（无隐藏错漏，但存在若干工程与文档缝隙）

1. **数值与实验链核验结果**：
   - 红灯套件（`python -m cim_fvm.redlights`）A1–A4、A3g、A6、A6b 全部通过；基线单测（`py/tests/test_scheme.py`）7 项全部通过。
   - `experiments/make_tables.py` 从 `experiments/results-l0/` 重建的 `table_m1.tex`–`table_m5.tex` 与 `paper/tables/` 逐字节一致；`README.md`、`docs/numerical-experiments.md`、`paper/main.tex` 中引用的收敛阶、残差与稀疏性指标均与 CSV 一致。
   - `py/cim_fvm/operator_diagnostics.py` 在 `n=4,8` 上复跑结果与 `experiments/results-l1/operator_diagnostics.csv` 一致。
2. **Lean 定理树核验结果**：
   - `lake build`（3163 jobs）与 `lake env lean HOFVM.lean` 全绿通过；`HOFVM/` 内无 `sorry`、`admit` 或自定义 `axiom`，所有检查定理的 `#print axioms` 仅依赖 `[propext, Classical.choice, Quot.sound]`。
3. **发现的具体缝隙（建议优先清理）**：
   - **实验脚本默认值隐患**：`py/cim_fvm/run_experiments.py` 中 `run_point` 默认 `h_sigma_mode=None`（而 `results-l0/` 当时记录为 `"max"`）；若直接重跑 M1–M4，CSV 该列会写为空值，导致 `make_tables.py` 的 `h_sigma_mode == "max"` 过滤不到行。
   - **恢复基未做尺度化**：`py/cim_fvm/quadrature.py` 的 `basis_avg` 使用未按 $h_K$ 归一化的单项式 `[1, ξ₁, ξ₂, ξ₁², ξ₁ξ₂, ξ₂²]`，导致 `experiments/results-l0/m1.csv` 中 `kershaw` 在 `n=128` 时相对最小奇异值已降至 `smin_rel = 1.19e-08`（虽仍高于 `1e-10`，但再细化或升阶到 $P_3$ 极易触发病态）。
   - **文档版本分叉**：`docs/ROADMAP.md` 仍停留在 2026-12-03 口径（将任意阶 $P_k$ 作为阶段 1 主线，并预期 $k=2$ 的 $L^2$ 三阶），与当前 `README.md` / `docs/theorem-tree.md` 的 L0–L3 分层口径不一致，易造成方向混淆。
   - **Lean 模块尚未完全对接**：`HOFVM/` 目前分为两条未彻底合流的链——早期 `Basic` / `FluxAccuracy` / `Bilinear` / `Coercivity` / `Lax`（基于 `nstar` 与点值 `reconstruct`，未耦合恢复算子 $C_K$），以及路线 A 主链 `AvgReconstruction` → `IntegratedFlux` → `AverageLeftInverse` → `EliminatedAssembly` → `RecoveredErrorEquation`；其中 `EliminatedAssembly` 的 `R` 与 `global_mass_telescope_directed` 尚未直接实例化为 `lsLeftInverse` 与 `integratedSipgFlux`，`RecoveredErrorEquation` 也仍假设 `LinearFlux` 与 `IsUnit A.det`。

### 8.2 后续研究优先级建议（Gemini Suggestion）

**本轮执行进展（2026-12-06）**：`run_point` 默认已统一为 `h_sigma_mode="max"`；
恢复基已按 `h_K` 尺度化（Kershaw n=128 的 `smin_rel` 从 1.19e-8 提升到 2.108e-4，
红灯全绿）；`docs/ROADMAP.md` 已标记历史归档。Lean 新增
`EliminatedLinearity.lean`（具体 `LinearFlux`）与 `RouteAAssembly.lean`
（`lsRecoveryMatrix`、物理面反对称、全局质量望远镜），主链结构对接已落地。
`operator_diagnostics.py` 已补负范数和对称主部最小特征值：err/dual 目前为 O(1)，
但 tri n=16 对称主部最小特征值为 −1.097e-3，后续应走 inf-sup/扰动控制而非标准 SPD。

#### 方向一（最高优先级）：闭合 L1.5 —— 恢复消元算子 $A = F \circ C$ 的稳定性与一致性

1. **数值诊断深化（先弄清 $A^{-1}$ 的正确范数尺度）**：
   - 当前 `operator_diagnostics.py` 显示 `σ_max` 为 $O(1)$、`σ_min` 按 $O(h^2)$ 下降（如 `quad`: $2.175 \to 0.502 \to 0.092$；`tri`: $1.028 \to 0.214 \to 0.043$），这是因为装配行直接对通量求和 $\sum_\sigma \hat F_{K,\sigma} = |K| f_K$（隐含 $|K| \sim h^2$ 权重），二阶椭圆算子在该尺度下本身就对应 $\|A^{-1}\|_2 \sim O(h^{-2})$。
   - 建议在 `operator_diagnostics.py` 中补充两项诊断：① 检验**截断残差的离散对偶/负范数**（而非仅看 $L^2$ 范数 `residual_l2`）与 `error_l2avg` 的比值是否随 $h\to 0$ 保持 $O(1)$；② 检验离散能量形式 $\langle A u, u \rangle$（对称部 $\frac12(A+A^\top)$ 的最小特征值、Gårding/inf-sup 常数）在非正规情形下是否仍一致下有界。
2. **Lean 侧主链贯通与稳定性卸载**：
   - 先做结构对接：证明 `elimIntegratedFlux` 满足 `LinearFlux`，并将 `AverageLeftInverse.lsLeftInverse` 与 `IntegratedFlux.integratedSipgFlux_conservation` 直接实例化到 `EliminatedAssembly` / `RecoveredErrorEquation`，使整个路线 A 成为一条无缝定理链。
   - 再攻克稳定性与一致性：不要强行对非对称/非正规的 $A = F \circ C$ 套用标准对称 `sipgA_coercivity_reduction`，而应基于“对称主部强制性 + 恢复扰动控制”或离散 inf-sup 条件，把 `IsUnit A.det` 与 $\|A^{-1}\|$ 界以及面型截断残差的一致性界显式接入 `error_eq_inv_residual`。

#### 方向二（工程与基线加固，并行低成本完成）

1. **修复脚本与基函数尺度**：
   - 将 `run_point` 默认参数修正为 `h_sigma_mode="max"`；
   - 在 `quadrature.py` 中为 `basis_avg` 引入胞尺度归一化基 $[1, \xi_1/h_K, \xi_2/h_K, (\xi_1/h_K)^2, \xi_1\xi_2/h_K^2, (\xi_2/h_K)^2]$（并验证与现有 P2 数值结果一致），消除 `kershaw` 细网及未来高阶试验的条件数隐患。
2. **统一路线文档**：将 `docs/ROADMAP.md` 标记为历史归档或同步更新至 L0–L3 口径，避免后续工作再受旧目标误导。

#### 方向三（P2 论文收尾，可与 L1.5 分析同步推进）

- 补全 `paper/main.tex` 中的作者、定理总表（对应 L1.1–L1.5 实际定理名）及参考文献条目；
- 按投稿要求补入至少一种同问题基线方法（如标准 P1/P2 恢复型 FVM 或标准 SIPG-DG）的同网格精度/自由度/稀疏性对照；
- 在正文与结论中明确展示 $F \circ C$ 的非对称/非正规诊断边界与 Lean 已证/待证边界，反而能形成严谨的方法论亮点。

#### 方向四（条件性远期：L2 —— $P_3$ Go/No-Go 试金石）

- 严格遵守“**L1.5 明确有解后再开 L2**”的门控纪律。
- 开启 L2 时，建议重点检验一个核心科学问题：**在仅保留每胞 1 个守恒未知量 $u_K$、并用单值中点/高阶面通量 + 局部最小二乘恢复的框架下，$P_3$ 究竟能否突破当前 P2 的 $L^2$ 二阶收敛，还是会因为单元平均投影本身或面通量格式而停留在二阶？**（这直接决定后续是走“一般 $P_k$ 高阶格式”，还是专注“二阶紧致内部矩格式的稳定理论与工程推广”。）

### 8.3 新增开发与验证工具（Created by Gemini · 2026-12-06）

为降低新格式设计与多算例试验成本、并升级 pi agent 的 Lean 4 数学验证闭环，新增以下两套独立工具（**不修改已有 `py/cim_fvm/` 口径**，保障 L0 复现性）：

1. **数值格式设计与试验工具包：`py/fvm_lab/` + `scripts/fvm_dev.py`**
   - 可插拔组件：`PolynomialBasis`（支持任意 $P_k$ 自动平均保持 + $h_K$ 尺度归一化）、`LeastSquaresRecovery`（可选 `vertex_ring`/`face_ring` 模板与权重）、`FaceFlux`（内置 `SIPGFlux` 任意边 Gauss 求积、`OneSidedFlux`）、`Problem`（支持解析或自动微分制造解，内置 `u1_sin`–`u5_gauss` 算例）。
   - 单命令 CLI：
     ```bash
     ~/miniconda3/envs/py312/bin/python scripts/fvm_dev.py list
     ~/miniconda3/envs/py312/bin/python scripts/fvm_dev.py check --scheme p2_sipg --problem u3_quad --mesh quad --n 8
     ~/miniconda3/envs/py312/bin/python scripts/fvm_dev.py compare --schemes p1_sipg,p2_sipg,p3_sipg_q2 --problem u1_sin --mesh tri --levels 8,16,32
     ~/miniconda3/envs/py312/bin/python scripts/fvm_dev.py opdiag --scheme p2_sipg --problem u1_sin --mesh quad --levels 4,8,16
     ```
   - 配套单测：`py/tests/test_fvm_lab.py`。
2. **Lean 4 数学验证工具与 pi-agent 流程：`scripts/lean_verify.py` + `docs/pi-lean-workflow.md`**
   - `check <file.lean>`：单文件类型检查 + 自动对文件内**全部**定理执行 `#print axioms` 扫描；
   - `audit [--build] [--json-out <path>]`：全库 `sorry`/`admit`/自定义公理扫描、批量 `#print axioms` 审计、显式假设 binder 识别（区分无条件定理与条件接口模板）、跨文件孤立定理统计及 `docs/theorem-tree.md` 同步检查；
   - `mutate --file <f> --find <old> --replace <new>`：自动化 Lean 红灯变异测试（断言被破坏时必须 `MUTATION KILLED`）；
   - `gate [--json-out <path>]`：pi-agent 目标级门禁命令（整合 `lake build`、`HOFVM.lean` 与全量审计，输出 JSON 证据）。
