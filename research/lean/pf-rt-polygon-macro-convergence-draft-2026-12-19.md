# `pf-rt-polygon-macro` 收敛证明草稿：先瘦身 Lean 代码

> 状态：**draft only**（2026-12-19）。尚未证明任何收敛根定理；尚未移动、删除任何现有 Lean 模块。
> 目标：把直接证明 `pf-rt-polygon-macro` 实际离散解收敛所需的最小 Lean 代码筛出来；机器可读清单见
> `research/lean/pf-rt-polygon-macro-convergence-keep-2026-12-19.json`。

## 0. 结论先行

全库当前 **169 个 `HOFVM/**/*.lean`**。按直接收敛证明的需要筛选：

| 层级 | 文件数 | 作用 |
|---|---:|---|
| 最小不可省（Tier 0） | 2 | `KktAlgebra` + `MacroPressureSchur` 的代数/Schur 传递 |
| 推荐局部核（Tier 1） | 22 | 参考 `RT1/RT2`、DOF、质量、Piola、参考积分 |
| 复用 Taylor 逼近时（Tier 2） | 43 | 在 Tier 1 上增加参考胞 Taylor/RT 逼近资产 |
| 可选根模板 | +1 | `ReferenceMixedConvergenceInterface`（无 HOFVM import；仅作根陈述模板） |
| **推荐保留并集** | **44** | 建议本轮收敛证明只围绕这 44 个文件 + 新建 7 个宏胞模块 |
| **建议排除（暂不删除）** | **125** | 旧 tri 全局链、dyadic/witness、正方形特例、变量系数、顶点对偶、通用未用模块等 |

关键判断：**不能从旧的全局链出发。** 旧模块单独 import 就会拉入大量依赖：
`ReferenceDiscreteErrorEquation` 51 个、`ReferenceGlobalKKTStability` 52 个、
`ReferenceGlobalInterpolation` 74 个、`ReferenceGlobalCoupledRHS` 62 个、
`ReferenceGlobalResidualConsistency` 66 个、`ReferenceDivergenceConsistency` 63 个。
这些依赖主要是三角形/二进/固定 patch 的历史资产，与宏胞多边形收敛根不是同一条最小证明链。

**建议动作（待确认）**：
1. 先只在这 44 个文件的边界内写新模块，不改旧文件；
2. 新根文件编译通过、依赖闭包稳定后，再把 125 个排除项从 `HOFVM` 构建树移到 `archive/`（不删除，保留可复现性）；
3. 在新根用旧全局链之前，必须先证明“确实需要它”，否则一律重写小引理，避免再次被 103 文件闭包拖住。

## 1. 目标根定理是什么

`pf-rt-polygon-macro-v1` 的实际格式：

- 原始网格：一般直边简单多边形（任意有限边数、非凸、共线/悬挂显式保留；无固定胞形限制）；
- 原始多边形 `K` 上压力空间 `P_r(K)`（`r=1,2`）；`K` 是声明守恒中心；
- 固定 ear-clipping 辅助三角化上 `RT_r` 通量 + Piola + 物理质量；
- `B_macro = B_fine * T`、`f_macro = T^T * f_fine`、能量 `1/2 c^T W c`；
- 无 penalty/stabilization/weights/thresholds；
- 边界：Dirichlet、Neumann、mixed、pure-Neumann gauge（按优先级分阶段）。

数值报告（2026-12-19 按网格分类）给出的实际观测：

| 误差 | 观测阶 | 结论 |
|---|---|---|
| 压力 L2 `‖p_h-p‖_L2` | `r+1`（r=1 ~2，r=2 ~3） | 高阶 L2 目标 |
| 压力破片 H1 `sqrt(‖p_h-p‖²+‖∇(p_h-p)‖²)` | `r`（r=1 ~1，r=2 ~2） | 不是 r+1 |
| 通量 L2 `‖q_h-q‖_L2` | `r`（r=1 ~1，r=2 ~2） | 预注册 flux r+1 目标红行 |

因此根定理分两级，**不把数值未达到的 flux r+1 当证明目标**：

- **R1（第一根，先闭合）**：在显式 admissible macro mesh family / 显式几何质量常数 / 显式解正则性下，
  `‖p_h-p‖_L2 + |p_h-p|_{H1} + ‖q_h-q‖_L2 ≤ C h^r * dataNorm`，
  其中 `C` 只依赖显式几何/椭圆系数/正则性常数，不依赖 `h`。
- **R2（压力 L2 提阶）**：在不额外假设结论的前提下，用对偶/Aubin–Nitsche 论证把压力 L2 提到
  `C h^{r+1} * dataNorm`；所需对偶正则性作为显式定理条件列出。

说明：R1 的 `H1` 是压力破片 H1 范数，与数值报告 §7 一致；不是把通量 L2 偷换成“H1”。若后续能证明通量 L2 更高阶，再升级 R1 的 flux 部分，但不预先写成结论。

## 2. 筛选后的现有 Lean 代码

### 2.1 Tier 0：最小不可省（2 files，闭包 = 2）

| 文件 | 直接复用的声明 | 用途 |
|---|---|---|
| `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean` | `congruence_quadPosDef`, `schur_macro_eq_congruence`, `macro_schur_quadPosDef`, `macro_schur_kernel_trivial`, `macroPressureTransfer_RT1_injective`, `macroPressureTransfer_RT2_injective` | 宏观压力 Schur/转移、块单射 |
| `HOFVM/PFRTTri/KktAlgebra.lean` | `QuadPosDef`, `schur_quadPosDef`, `kktMap_eq_zero_iff`, `kktMap_injective` | 鞍点/SPD/核代数 |

如果局部积分、Piola、质量全部按宏胞重写，只保留这 2 个文件即可。

### 2.2 Tier 1：推荐局部核（22 files，精确 import 闭包）

在 Tier 0 基础上加入参考 `RT1/RT2`、DOF、质量、Piola、参考积分；它们是宏胞辅助三角形实现的最小局部代数/积分底座：

```text
HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean
HOFVM/PFRTTri/KktAlgebra.lean
HOFVM/PFRTTri/ReferenceRT1.lean
HOFVM/PFRTTri/ReferenceRT2.lean
HOFVM/PFRTTri/ReferenceRT1DOF.lean
HOFVM/PFRTTri/ReferenceRT2DOF.lean
HOFVM/PFRTTri/ReferenceRT1Mass.lean
HOFVM/PFRTTri/ReferenceRT2Energy.lean
HOFVM/PFRTTri/ReferencePiolaAlgebra.lean
HOFVM/PFRTTri/ReferencePiolaDivergence.lean
HOFVM/PFRTTri/ReferencePiolaWeakDivergence.lean
HOFVM/PFRTTri/AffinePiolaEnergy.lean
HOFVM/PFRTTri/ReferenceAffineChange.lean
HOFVM/PFRTTri/ReferenceAffineDerivative.lean
HOFVM/PFRTTri/ReferenceAffinePullback.lean
HOFVM/PFRTTri/ReferenceBetaIntegral.lean
HOFVM/PFRTTri/ReferenceEdgeIntegral.lean
HOFVM/PFRTTri/ReferenceEvalIntegral.lean
HOFVM/PFRTTri/ReferenceLebesgueTriangle.lean
HOFVM/PFRTTri/ReferenceMonomialMass.lean
HOFVM/PFRTTri/ReferenceMonomialMass3.lean
HOFVM/PFRTTri/ReferenceTriangleIntegral.lean
```

关键可复用声明：

- RT 空间/散度：`div_basisRT1`、`div_surjective_on_P1`、`div_surjective_on_P2`、`referenceP2_mem_RT2`；
- DOF 单射：`dofMatrix_mulVec_injective`、`dofMatrixRT2_mulVec_injective`；
- 质量 SPD：`massMatrixRT1_quadPosDef`、`rt2MassMatrix_quadPosDef`、`rt1MassMatrix_quadPosDef`、`affinePiolaMassMatrix_quadPosDef`；
- Piola 弱散度：`piola_weak_divergence_eq`、`piola_weak_divergence_transport_eq`、`affinePullback_divVec`；
- 参考积分：`triIntegralR_monomial`、`triIntegralR_scalarPoly_mul`、`eval_integral_referenceTriangleSet`。

### 2.3 Tier 2：仅在复用旧 Taylor 逼近时加入（43 files）

Tier 1 加以下入口及其闭包共 43 个文件（新增 21 个）：

```text
HOFVM/Taylor.lean
HOFVM/TaylorGeneric.lean
HOFVM/BrambleHilbert.lean
HOFVM/LineRestriction.lean
HOFVM/PFRTTri/ReferenceTaylorTriangle.lean
HOFVM/PFRTTri/ReferenceRT1Taylor.lean
HOFVM/PFRTTri/ReferenceRT2Taylor.lean
HOFVM/PFRTTri/ReferenceActualNorms.lean
HOFVM/PFRTTri/ReferenceIntegralCast.lean
HOFVM/PFRTTri/ReferenceEnergyMeasure.lean
HOFVM/PFRTTri/ReferenceRT1Integrals.lean
HOFVM/PFRTTri/ReferenceRT2EnergyMeasure.lean
HOFVM/PFRTTri/ReferenceRT2Moments.lean
HOFVM/PFRTTri/ReferenceRT2Reproduction.lean
HOFVM/PFRTTri/ReferenceReproduction.lean
HOFVM/PFRTTri/ReferenceReproductionNorms.lean
HOFVM/PFRTTri/ReferenceTensorEnergy.lean
HOFVM/PFRTTri/ReferenceTriangleVolume.lean
HOFVM/PFRTTri/ReferenceMonomialMass3Bridge.lean
HOFVM/PFRTTri/AffinePiolaMeasure.lean
```

可复用声明示例：`referenceP1_taylor_L2_le`、`referenceP2_taylor_L2_le`、`uniformScaling_RT1_error_tendsto_zero`、`uniformScaling_RT2_error_tendsto_zero`、`uniformScaling_P1_pressure_error_tendsto_zero`、`uniformScaling_P2_pressure_error_tendsto_zero`。

但注意：Tier 2 是**参考/仿射三角形局部 Taylor**，不是 `pf-rt-polygon-macro` 的宏观多边形 `P_r(K)` 逼近，也不是离散解误差定理。若新写宏胞逼近更干净，就只保留 Tier 1，不从旧 Taylor 链 import。

### 2.4 可选：一个根陈述模板（1 file）

`HOFVM/PFRTTri/ReferenceMixedConvergenceInterface.lean`（无 HOFVM import）可作根陈述的接口样式参考：
`ApproximationEstimate`、`ResidualConsistency`、`StabilityEstimate`、`MixedResidualStability`、
`mixed_declared_order_error`。**它不是根定理，也不作为最终证明的假设入口**；最终每个接口字段都必须用宏胞实际对象实例化。

### 2.5 建议排除的 125 个文件

完整列表见 JSON 的 `drop_candidates`。主要类别：

| 类别 | 代表文件/范围 | 排除原因 |
|---|---|---|
| 旧 tri 全局装配/误差/边界链 | `ReferenceGlobalCoupledAssembly`, `ReferenceGlobalLoadAssembly`, `ReferenceGlobalKKTStability`, `ReferenceGlobalInterpolation`, `ReferenceGlobalResidualConsistency`, `ReferenceGlobalCoupledRHS`, `ReferenceGlobalBoundary*` | 单文件闭包 29–74 个；绑定旧 tri/固定 patch；宏胞需重写小定义 |
| dyadic 网格/收敛/incidence | `ReferenceDyadic*`（15 files） | 参考三角形自相似二进特例，不是一般多边形宏胞 |
| 旧 witness/deep incidence | `ReferenceDyadicFirstPatchWitness*`, `ReferenceDyadicDepth2*` | 历史局部 witness；与根无直接依赖 |
| 正方形特例 | `ReferenceSquare*`（8 files） | 固定 unit-square/两胞特例 |
| 变量系数/点态 | `ReferenceVariableEnergy*`, `ReferencePointwiseCoercivity`, `ReferenceVariableFinitePatch` | 第一根先覆盖声明椭圆系数类；后续可单独加 |
| 顶点对偶 | `PFRTVertexDual/CentroidDualPatch` | 另一格式的 Cartesian E2 patch |
| 旧边界/gauge/mixed 特例 | `ReferenceGlobalMeanZeroGauge`, `ReferencePureNeumann*`, `ReferenceMixedSpec*`, `ReferenceMixedEdge2*` | 旧 tri 的局部边界实例；宏胞边界在 `MacroBoundary` 新定义（第一根先 Dirichlet，后续 mixed/Neumann） |
| 通用但未用工具 | `Recovery*`, `PkReconstruction`, `MomentCancellation`, `Lagrange1D`, `GlobalConsistency`, `EnergyInfSup`, `CoerciveInfSup`, `P2Energy`, `BoundaryFace`, `EnergyGram`, `GaussQuadrature` | 当前根证明链未依赖；保留在库中，但不纳入根 import 闭包 |

## 3. 需要新写的 7 个宏胞模块（草稿；只为根定理服务，不是先铺基础设施）

建议都放在 `HOFVM/PFRTPolygonMacro/`，只 import Tier 1（必要时 Tier 2），不 import 旧全局链：

| 顺序 | 新文件 | 核心内容 | 依赖 |
|---:|---|---|---|
| 1 | `MacroMesh.lean` | 有限多边形宏胞 mesh/face/incidence/owner/辅助三角化、`h`、显式 admissibility 与几何质量谓词；`h_n→0` 网格族 | Mathlib + 少量宏胞定义 |
| 2 | `MacroSpaces.lean` | 宏观 `P_r(K)`、辅助 `RT_r`、压力转移 `T`、`B_macro=B_fine*T`、`f_macro=T^T f_fine`、`W=ΣW_T`；从参考质量 SPD 得局部/宏观 `W_ff` SPD | Tier 0/1 |
| 3 | `MacroErrorEquation.lean` | 实际离散 KKT 解、精确解、误差方程、边界/载荷残差；用 `KktAlgebra` 重写小版本，不 import `ReferenceDiscreteErrorEquation` | `MacroSpaces`, `KktAlgebra` |
| 4 | `MacroStability.lean` | **最硬的新定理**：宏胞装配的网格一致稳定性（Schur/inf-sup 下界或等价强制常数）；显式常数；失败则给出反例/最小几何条件 | `MacroSpaces`, `MacroPressureSchur` |
| 5 | `MacroApproximation.lean` | 宏观 `P_r(K)` 压力逼近 + 辅助 `RT_r` 通量逼近；显式常数与正则性；可复用 Tier 2 的局部 Taylor | Tier 1/2 (`MacroMesh`) |
| 6 | `MacroConsistency.lean` | 组装弱散度/载荷残差界；接口到 `MacroErrorEquation` | `MacroApproximation`, `MacroErrorEquation` |
| 7 | `MacroConvergence.lean` | R1/R2 根定理；`mixed_declared_order_error` 可选作证明骨架，但所有假设由前 6 个宏胞定义 discharge | 全部 |

### 根证明依赖链（草稿）

```text
MacroMesh (geometry/incidence/h_n→0)
  └─ MacroSpaces (P_r, RT_r, T, B_macro, f_macro, W, SPD)
       ├─ MacroErrorEquation (actual KKT error equation + boundary residual)
       ├─ MacroStability (uniform Schur/inf-sup or equivalent energy coercivity)  ← 主攻坚
       ├─ MacroApproximation (P_r pressure + RT_r flux approximation)
       └─ MacroConsistency (weak-divergence/load residual bounds)
            └─ MacroConvergence
                 R1: ‖p-p_h‖_L2 + |p-p_h|_{H1} + ‖q-q_h‖_L2 ≤ C h^r * dataNorm
                 R2: ‖p-p_h‖_L2 ≤ C h^{r+1} * dataNorm  (duality, explicit regularity)
```

### 根陈述草稿（数学 + Lean 签名示意，尚未编译）

```lean
/-- R1: energy/H1/flux convergence, order r (r = 1 or 2).
    No LP, no penalty/stabilization, no h-dependent constant. -/
theorem macro_R1_convergence
    (r : ℕ) (hr : r = 1 ∨ r = 2)
    (mesh : ℕ → PolygonMacroMesh) (h : ℕ → ℝ)
    (u : ℕ → PressureExact) (q : ℕ → FluxExact)
    (uh : ∀ n, MacroPressure (mesh n) r)
    (qh : ∀ n, MacroFlux (mesh n) r)
    (h_adm : AdmissibleMacroMeshFamily mesh r h)
    (h_reg : RegularityClass u q)      -- explicit constants/class
    (h_sol : ∀ n, IsDiscreteKKTSolution (mesh n) r u q uh qh)
    (h_h : Tendsto h atTop (𝓝 0))
    (h_family : ...) :
    ∃ C > 0, ∀ n,
      pressureL2Error (mesh n) u uh +
      pressureH1Seminorm (mesh n) u uh +
      fluxL2Error (mesh n) q qh ≤
        C * (h n) ^ r * dataNorm u q

/-- R2: sharp pressure L2 estimate, assuming explicit duality regularity. -/
theorem macro_R2_pressure_l2_convergence
    ... :
    ∃ C > 0, ∀ n,
      pressureL2Error (mesh n) u uh ≤ C * (h n) ^ (r + 1) * dataNorm u q
```

说明：上面 `...` 与谓词是**草稿占位**，不是可编译 Lean；正式实现时必须把 `AdmissibleMacroMeshFamily`、`RegularityClass`、`IsDiscreteKKTSolution`、误差定义全部落成实际 `def`，且不得引入等价于结论的假设。`MacroStability` 的常数必须由显式几何/系数/正则性常数给出，而不是作为自由参数。

## 4. 实施顺序与停止规则

**根定理优先（root-first）**：`MacroMesh` 和 `MacroSpaces` 不是交付物，它们只是把实际离散解 `u_h` 和网格尺度 `h` 定义出来；没有它们，`theorem ... convergence` 没有可陈述的对象。若某个定义模块不能进入根定理陈述或证明，就不写。

0. **Step 0（先锁定陈述）**：在 `MacroConvergence.lean` 中先写出 R1/R2 的 Lean 定理陈述和误差定义（此时允许暂时只定义、不证明；不把未证明的定理标成已证）。
1. **Step 1（最小定义）**：只补根陈述直接需要的 `MacroMesh` + `MacroSpaces` 定义与装配恒等式：`B_macro=B_fine*T`、`f_macro=T^T f_fine`、局部 `W` SPD → `W_ff` SPD；不引入旧全局链。
2. **Step 2（核心证明）**：`MacroStability`。建议先尝试：
   - 细辅助网格 `RT_r/P_r` 的一致 inf-sup（需要显式几何质量假设）；
   - 压力子空间/转移 `T` 单射 ⇒ 宏观 Schur 下界；
   - 若在“任意直边简单多边形 + 仅 h≤h0”上不成立，先给出明确反例或最小几何条件，不偷偷加假设。
3. **Step 3**：`MacroApproximation` + `MacroConsistency`（先局部，后全局求和；显式常数）。
4. **Step 4**：`MacroConvergence` R1；闭合后再做 R2 对偶。
5. **停止规则**：新模块之外不再加局部 bridge/witness/条件模板；同一目标连续 2 次策略失败就写结构化 blocker（目标、上下文、缺的引理/反例），不再无限换 tactic 或扩库。

## 5. 需要确认的取舍

- **默认建议**：先按 R1 闭合“压力 L2/H1 + 通量 L2 的 h^r 端到端定理”，再以 R2 提压力 L2 到 h^{r+1}；这样与数值证据一致，也避免把 flux r+1 的未达标写成证明目标。
- 若要求第一条根定理就必须同时给压力 L2 `h^{r+1}`，则 R2 的对偶正则性/误差方程必须在同一轮完成，工作量更大。
- 旧 125 个文件**暂不删除/移动**；等新根在 44 文件边界内编译通过后，再执行归档（保留历史证据）。

## 6. 相关文件

- 机器可读筛选清单：`research/lean/pf-rt-polygon-macro-convergence-keep-2026-12-19.json`
- 数值报告（按网格分类）：`probe/energy/pf-rt-polygon-macro/report.md` §7
- 现有 Lean 证据：`research/lean/pf-rt-polygon-macro-lean-2026-12-18.md`
- 独立审计：`research/lean/pf-rt-polygon-macro-audit-2026-12-18.md`
- 证明义务图：`research/lean/pf-rt-tri-proof-obligations.json`（历史文件名保留）
