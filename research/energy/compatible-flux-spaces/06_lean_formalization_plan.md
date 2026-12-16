# 06 Lean 形式化计划：compatible local flux spaces

**状态**：计划稿（2026-12-16）。本文只新增本文件，**不修改**任何 Lean 文件、README、定理树、假设账本或现有 probe。
**适用对象**：`research/energy/compatible-flux-spaces/` 的兼容局部通量空间研究；目标是把“局部空间维数/边界矩/散度兼容/局部 SPD/全局核与边界/收敛”逐层变成可编译、可审计的 Lean 定理，而不是只写抽象模板或把数值现象改写成假设。
**输入核对**：已读本目录 `README.md`、`docs/theorem-tree.md`、`docs/assumption-ledger.md`、`docs/agent-handoff.md`、`docs/energy-format-workflow.md`、`HOFVM/PFRTTri/{KktAlgebra,ReferenceRT1,ReferenceRT1DOF}.lean`、`research/lean/polygon-feasibility-audit-2026-12-16.md`、`probe/energy/pf-rt-polygon/{report.md,probe.py,results.json}` 以及相关通用模块的声明。`01_local_space_audit.md`–`05_numerical_validation.md` 由并行任务产出；本计划不依赖其具体结论，只依据给定输入与当前仓库事实，并为候选实例化留出槽位（§2.4，§7）。
**当前判据**：`HOFVM/` 只有参数自由通用工具；`HOFVM/PFRTTri/` 的 P0/P1a/P1b 是有限的局部代数结果。**本计划不宣称已有任何 scheme-level 收敛根定理。**

---

## 0. 执行摘要

### 0.1 路线

采用 **“两层类型 + 两轨道 + 四阶段”**：

1. **精确代数层（ℚ）**：先在有理数上用有限维矩阵/多项式完成维数、DOF 矩阵、秩、核、unisolvence、精确散度恒等式、精确能量证书。这一层可以完全可计算、完全透明，适合 Lean 的 `Fin n`、`Matrix`、`MvPolynomial` 和 `norm_num`。
2. **分析层（ℝ）**：在明确隔离的 `AnalyticBridge` 中把精确矩函数证明为真正的 Lebesgue/多项式积分、把迹/边界泛函接到实际积分、再讨论 Sobolev 逼近与 `h` 一致稳定性。未完成这一桥之前，不得把 ℚ 上的矩函数称为实际积分，更不得声称 PDE 收敛。
3. **两轨道**：
   - **Track A（锚点，优先）**：`pf-rt-tri` 参考/仿射三角形：补全 P1b 泛函链接 → 局部 DOF/散度 → 局部 W SPD → 仿射 Piola/装配/边界 → 误差模板。
   - **Track B（一般多边形）**：精确有理多边形模型 → `V_r` 面矩容量反例 → MFD 的 DOF/散度/N/R/metric → P4 非唯一性证书 → 仅在候选锁定后进入全局/收敛。
4. **四阶段**严格按 §3–§6：Stage 1 有限维局部代数；Stage 2 微分兼容与积分桥；Stage 3 能量对称/正定/局部稳定；Stage 4 全局核/边界/收敛。

### 0.2 直接可执行的第一步

最先做的不是“写收敛定理”，而是三个小而硬的目标：

- **M1**：定义参考三角形上的实际矩泛函，证明它们作用于 `basisRT1` 得到的就是现有 `dofMatrix`；从而把 P1b 从“矩阵可逆”推进到“实际 DOF 泛函可逆/unisolvent”。（§3，§7 M1）
- **M2**：用 `finrank` 证明 `V_r=(P_r)^2+xH_r` 的维数，并证明当 `n_e>r+3` 时任意 `V_r→ℚ^{n_e(r+1)}` 的线性面矩映射都不可能满射；对五边形 r=1、六边形 r=1/2 给出精确实例。（§3.4，M2）
- **M3**：先证明抽象 MFD 局部 metric 的 SPD/一致性/μ-非唯一性，再落实五/六边形的精确有理矩阵证书；P4 的“自由 μ”在这里作为反例或待锁定规则被明确形式化。（§3.3、§3.5，M3）

### 0.3 硬纪律

- 所有新定理最终必须无 `sorry`/`admit`/自定义 `axiom`/`opaque`，`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`；对矩阵恒等式沿用现有 `dofLeftInverse_mul` 的 `ext + simp + norm_num` 风格，避免用 `native_decide` 作为最终证明。
- **E1 数值观测不是证明**：探针里的收敛斜率、浮点谱、概率性/随机化检查、蒙特卡洛或有限样本检查只能作为目标动机或精确有理证书的线索，不能作为定理假设或全称命题的证明。
- **P4（零调优参数）是硬红线**：MFD 的自由 `μ_E` 必须被显式处理：要么候选不使用它，要么锁定一个由几何/材料闭式决定的规则并证明其性质；不能把“通常取 trace”当作无参数事实。边界/gauge 同样不得引入罚参数。
- **LP 不是收敛阶默认假设**：根收敛定理的 binder 中不得出现 `LinearPreservation`/`LP`。LP 只能作为另行陈述的充分性诊断或由已证逼近/一致性推出的推论。
- 不把抽象模板当格式定理：`EnergyInfSup` 的 A4/A5/A6/ErrEq 仍是 binder；未对具体格式逐条 discharge 前，根定理状态只能是 `conditional/open`。

---

## 1. 证据、现有资产与缺口

### 1.1 现有 Lean 资产（可复用范围）

| 模块/声明 | 现有内容 | 可复用点 | 不能替代/当前缺口 |
|---|---|---|---|
| `HOFVM/PFRTTri/KktAlgebra.lean` | `QuadPosDef`、`QuadPosDef.isUnit`、`schur`、`schur_quadPosDef`、`kktMap`、`kktMap_eq_zero_iff`、`kktMap_injective` | Stage 3/4 的约化 SPD 与 KKT 单射；只需 discharge `W` SPD、`B` 列满秩 | `W` 和 `B` 仍是显式假设；无 RT/几何/积分/边界/逼近/收敛 |
| `HOFVM/PFRTTri/ReferenceRT1.lean` | `R2Poly`、`VecPoly`、`divRT1`、`basisRT1`、`basisLin`、`divBasisLin`、`div_basisRT1`、`div_surjective_on_P1` | 参考 `RT_1` 的显式 8 个多项式向量、散度线性化和到 `P_1` 的满射 | 未证 `basisRT1` 线性无关/`basisLin` 单射；无面/胞矩泛函；无 W；无“散度像=压力空间”的矩阵兼容 |
| `HOFVM/PFRTTri/ReferenceRT1DOF.lean` | `dofMatrix : Matrix (Fin 8) (Fin 8) ℚ`、显式 `dofLeftInverse`、`dofLeftInverse_mul`、`dofMatrix_mulVec_injective`、`dofMatrix_isUnit` | P1b 矩阵可逆与左逆证书；作为 Stage 1 的精确目标矩阵 | **矩阵项是硬编码常量**，尚未从面/内部矩泛函定义并证明链接；无实际积分；无 W SPD |
| `HOFVM/EnergyGram.lean` | `energyBilin_symm`、`gramMatrix_symm`、`energy_posDef` 等 | 对称/正定证明模式；可作局部能量二次型模板 | 面向标量 `Fin n→ℝ` 系数；不是 RT/DOF 矩阵类型，不能直接当格式 W |
| `HOFVM/EnergyInfSup.lean`、`CoerciveInfSup.lean` | `Approximates`、`InfSup`、`DualConsistent`、`ErrorEquation`、`energy_error_of_infsup`、`energy_error_of_coercive` | Stage 4 单空间/约化算子的误差模板；`Coercive` ⇒ `InfSup` 的代数桥 | 单项模板；不匹配两变量混合鞍点；A4/A5/A6/ErrEq 是 binder；未绑定任何具体 FVM |
| `HOFVM/BoundaryFace.lean`、`GlobalConsistency.lean` | 标量面反对称、`sum_flux_eq_boundaryFlux`、`conservation_telescoping`、`residual_pairing_identity` 等 | Stage 4 装配/守恒/残差配对的组合引理；按面矩模式包装后可复用 | 只有单值标量面通量 `F : Fin M → Fin C → ℝ`；无 D/N/mixed 标签、无方向符号表、无矩空间、无几何 |
| `HOFVM/GaussQuadrature.lean` | 1D 3 点 Gauss–Legendre 对次数 ≤5 精确、线段仿射精确 | 若需把数值积分器接到精确矩，可作为 1D 边/面求积引理 | 只有一维；无三角形/多边形求积规则，也无 Piola/积分桥 |
| `MomentCancellation.lean`、`PkReconstruction.lean`、`Recovery.lean`、`Lagrange1D.lean`、`RecoverySpectral.lean` | 位移矩、标量重构、1D 对偶基、LS 恢复谱模板 | 局部基变换/一维多项式工具的候选；不要把 LS 恢复谱界当 RT 稳定性 | 多为标量/一维；需针对向量 RT/MFD 专项化 |
| `Taylor.lean`、`LineRestriction.lean`、`TaylorGeneric.lean`、`BrambleHilbert.lean` | Taylor 余项、线段限制、Bramble–Hilbert 标量工具 | Stage 4 逼近误差的分析素材 | 尚未提供 RT/Piola/压力向量的 Sobolev 逼近、迹估计与网格一致常数 |

### 1.1b Mathlib 可复用结果（按用途；具体名字以实现时当前 rev 的 `#check` 为准）

| 用途 | Mathlib/现有代码中可用的工具 | 说明 |
|---|---|---|
| 矩阵乘向量/可逆 | `Matrix.mulVec_*`、`Matrix.mulVec_mulVec`、`Matrix.mul_nonsing_inv`、`Matrix.nonsing_inv_mul`、`Matrix.mulVec_injective_iff_isUnit`、`Matrix.isUnit_iff_isUnit_det` | 已在 `KktAlgebra` 使用；Stage 1/3 的矩阵恒等式继续复用 |
| 有限维秩/核 | `LinearMap.ker`、`LinearMap.range`、rank-nullity（`LinearMap.finrank_range_add_finrank_ker` 或同义 API）、`Module.finrank` | 用于 `BoundaryIndependent`、`Unisolvent`、`ker DIV` 的精确维数 |
| 多项式代数 | `MvPolynomial`、`pderiv`、`eval`、`coeff`、`support`、`C`、`X`、`C_mul`、`pderiv_X`、`pderiv_mul` | 已在 `ReferenceRT1` 使用；用于 `div`、仿射拉回、单项式矩 |
| 有限型/矩阵求和 | `Fin.sum_univ_succ`、`Finset.sum`、`Matrix.mul_apply`、`ext`、`fin_cases`、`norm_num`、`ring` | 现有 `ReferenceRT1DOF` 的 8×8 精确证书风格；避免 `native_decide` |
| 实数分析与积分 | `MeasureTheory.integral`、`MeasureTheory.Measure`、区间积分/迭代积分接口、`NormedAddCommGroup`、`ContDiff` | 仅 `AnalyticBridge`/Stage 4 使用；三角形/多边形单项式积分需自行组装（当前缺口） |
| 抽象误差模板 | `HOFVM.EnergyInfSup.*`、`HOFVM.CoerciveInfSup.*` | 见 §1.1 限制；只能作为模板，不是具体格式证明 |

### 1.2 证据分级（本计划必须坚持）

| 证据 | 来源 | 本计划处理 |
|---|---|---|
| **E0 精确代数事实** | `probe/energy/pf-rt-polygon` 的精确有理积分/秩/SPD、五边形/六边形 DOF 计数、两个 μ 的精确度量不同 | 可以作为 Lean Stage 1 的目标；必须在 Lean 中用定义/证书重证，不能只引用 JSON |
| **E1 数值观测** | `pf-rt-tri`/`pf-rt-quad` 的网格族误差斜率、浮点谱与条件数 | 只用于选目标范数/阶数；**不进入定理假设**；不能证明收敛、SPD 或 `h` 一致稳定性 |
| **文献陈述** | Gyrya–Lipnikov–Manzini 2016 的 MFD DOF/误差定理/μ 说明 | 只作为构造灵感；Lean 中仍须自证；论文的 Dirichlet 结论不自动覆盖 Neumann/mixed/gauge |
| **设计提议** | 01–05 中尚未锁定的候选、本文的模块与接口 | 状态为 planned/open；候选锁定后只替换实例模块，不把提议当已证 |

### 1.3 当前缺口清单（按阻塞程度）

1. **G1 实际积分泛函缺失**：`ReferenceRT1DOF.lean` 的行被描述为“精确参考矩计算”，但没有定义面/胞积分泛函，也没有证明其值等于 `dofMatrix`。必须先补 `refFaceMoment`、`refCellMoment` 的定义及线性性，再证 `refDofMatrix = dofMatrix`。真实 Lebesgue 积分与精确公式的桥是独立的 Stage 2 大缺口。
2. **G2 P1b 链接未完成**：矩阵可逆不等于矩泛函 unisolvent。需证明 `basisLin` 单射/`basisRT1` 线性无关，以及面矩+内部矩联合映射单射；并将 `B/∂` 等边界符号、面法向/边参数化与 spec 完全对齐。
3. **G3 `W` SPD 未证明**：`KktAlgebra` 的 `QuadPosDef W` 是显式假设；没有 `W_K = ∫_K Λ^{-1} φ_i·φ_j` 的定义、对称性、严格正定、常系数/变系数或 Piola 缩放处理。
4. **G4 几何/多边形/积分模型缺失**：没有 `RatPolygon`、顶点循环、边 conormal、面积/面积矩、扇三角化精确积分、一般多边形面上的参数化与 Legendre 基。没有非仿射 Piola 或一般多边形网格的 shape regularity 定义。
5. **G5 装配/全局 DOF 缺失**：没有局部基到全局共享面矩 DOF 的 incidence/符号装配、边界 partition（Dirichlet/Neumann/mixed）、荷载矩、单值面通量约束。
6. **G6 微分兼容/压力空间未闭合**：没有从实际离散定义证明离散散度与 `div` 的交换图、压力空间 `Q_K=div V_K`/`P_r` 的精确关系、`DIV` 的满射与核维数（参考三角形之外）。
7. **G7 边界/gauge 未形式化**：Dirichlet 弱边界项、Neumann 本质固定面矩、mixed 组合、pure-Neumann 兼容条件 `∫f−∫g=0`、常数核与 zero-mean gauge、gauge 后唯一性均未做成 Lean 定理。
8. **G8 稳定性/inf-sup 缺失**：没有全局 `B` 列满秩、约化算子 `A=BᵀW⁻¹B` 的网格一致下界或离散 inf-sup。`EnergyInfSup` 只提供“给定 β”的代数结论，β 本身未证。
9. **G9 逼近/一致性/误差方程缺失**：没有 RT 插值、压力投影、迹估计、离散残差或真实误差方程；`Taylor`/`BrambleHilbert` 只有标量工具，且没有和 RT/Piola 接上。
10. **G10 P4 未形式化**：MFD 的自由 `μ_E` 在探针中是精确事实；必须显式保留“非唯一性”反例或锁定闭式规则；边界/gauge/求积的“无参数”也需结构化审计。
11. **G11 LP 与非证明证据的边界**：现有数值 LP 精确性检查是 E0/E1 线索，不是收敛证明；当前没有 LP 进入 Lean 根定理的理由或位置。

### 1.4 `pf-rt-polygon` 的精确事实（待 Lean 化）

这些是 **E0**，不是 Lean 定理；它们给出 Stage 1 的具体目标数据：

- 有理五边形 `[(0,0),(2,0),(3,1),(1,3),(0,2)]`，面积 `6`；有理六边形 `[(0,0),(2,0),(3,1),(2,3),(0,3),(-1,2)]`，面积 `9`。
- `V_r(K)=(P_r(K))^2+xH_r(K)`：`dim V_r=(r+1)(r+3)`；每边 `deg≤r` 法向矩共 `n_e(r+1)` 个，独立表示的必要条件为 `n_e≤r+3`。五边形 r=1 面矩秩 `8<10`；六边形 r=1/2 为 `8<12`、`15<18`；所有测试中 `div` 像维数仍等于 `dim P_r`。
- MFD r=1：
  - 五边形：面 DOF `15`、胞通量 DOF `2`、`dim X=17`、`rank(DIV)=3`、`dim ker(DIV)=14`、`N` 列数 `9`/秩 `9`、`NᵀR` 精确 SPD、`μ*=1598192869976048929/85524588149133000`，`μ*` 与 `2μ*` 均 SPD 且 metric 不同。
  - 六边形：面 DOF `18`、胞通量 DOF `2`、`dim X=20`、`rank(DIV)=3`、`dim ker(DIV)=17`、`N` 列数 `9`/秩 `9`、`NᵀR` 精确 SPD、`μ*=13858573064962571010491/548903171990419803000`，两 μ 同样给出不同 SPD metric。
- 这些数值的复跑入口是 `probe/energy/pf-rt-polygon/probe.py`；本计划不修改它。Lean 的目标是把上述“精确有理事实”变成带证明的常量/矩阵定理，而不是把十进制近似或 `results.json` 作为证明输入。

---

## 2. 类型策略、接口与精确有理方法

### 2.1 类型策略（避免过大类型层级）

1. **不新建 typeclass 体系**：不使用自定义 `FluxSpace`/`Polygon` typeclass、不编 category、不把矩阵性质实例化为 typeclass。用普通的 `structure` + 显式 `Prop` + `finrank`/`Injective`/`Surjective` 表达义务。
2. **具体有限类型优先**：先用 `Fin 8`、`Fin 15`、`Fin 3`、`Fin 6` 等具体索引完成 r=1/2 和五/六边形实例；只有这些稳定后才考虑 `Fin ((r+1)*(r+3))` 的一般 `r`。这与当前研究实际需要（r=1,2；五/六边形审计）一致，减少 elaboration 风险。
3. **两层类型**：
   - 精确层：`ℚ`、`MvPolynomial (Fin 2) ℚ`、`Matrix (Fin m) (Fin n) ℚ`、`Fin n → ℚ`；
   - 分析层：只在隔离模块中使用 `ℝ`、`MeasureTheory.integral`、`NormedAddCommGroup`、`ContDiff` 等 Mathlib 分析类型；
   - 两层之间只通过显式的 `algebraMap ℚ ℝ`/多项式 `map` 引理连接，不在同一个定义中混用浮点和抽象域。
4. **多项式只作恒等式工具**：`MvPolynomial` 用于定义 `div`、`pderiv`、基函数和精确矩；对外接口尽量暴露系数向量/矩阵，避免依赖复杂的 `Finsupp`/`Submodule` 嵌套。`Fin` 向量用 `Matrix`/`LinearMap` 表示。
5. **不写无意义的 P4 命题**：“无参数”不是一个纯数学谓词。Lean 中只形式化其可检查后果：
   - 候选记录中没有自由数值字段（由结构定义和接口直接体现）；
   - 若存在参数族（MFD 的 μ），证明其非唯一性/不同矩阵/不同解；
   - 若采用某个闭式规则（如 `μ=tr(M_0)`），把它写成由几何/矩阵唯一导出的 `def`，并证明其稳定性/正性。
6. **命名空间**：新代码建议放 `HOFVM.CompatibleFlux`；P1b 的补充可放 `HOFVM.PFRTTri`（与现有文件同 namespace）或新 namespace 后显式引用 `HOFVM.PFRTTri.*`。**实现时**记得把新模块纳入 `HOFVM.lean` 的 import 与 `docs/theorem-tree.md`（后者的账本更新由主代理统一做，本文不代改）。

### 2.2 公共接口骨架（示意，非已编译文件）

以下代码块表示建议的**类型/定理签名**；具体 Mathlib lemma 名和 `MvPolynomial` elaboration 以实现时当前 rev 的 `#check` 为准。没有 `sorry` 的文件才可进入 `HOFVM/`。

```lean
namespace HOFVM.CompatibleFlux

/-- 精确层的有理 SPD 谓词（避免把 ℚ 矩阵强制当作 ℝ 矩阵）。 -/
def RatQuadPosDef {n : ℕ} (W : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  Wᵀ = W ∧ ∀ x : Fin n → ℚ, x ≠ 0 → 0 < dotProduct x (W.mulVec x)

/-- 矩阵乘向量作为线性映射，显式暴露，不依赖不确定的 Mathlib 别名。 -/
def matVecLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun := M.mulVec
  map_add' := by intro x y; simp [Matrix.mulVec_add]
  map_smul' := by intro a x; simp [Matrix.mulVec_smul]

/-- 局部通量 DOF 的纯代数接口：
`nq`=局部通量自由度；`nb`=边界面矩；`ni`=内部/通量矩；
`np`=压力检验自由度。`bdry`/`cell`/`div` 的归一化必须在候选 spec 中锁定。 -/
structure LocalFluxDOF (nq nb ni np : ℕ) where
  bdry : Matrix (Fin nb) (Fin nq) ℚ
  cell : Matrix (Fin ni) (Fin nq) ℚ
  div  : Matrix (Fin np) (Fin nq) ℚ

/-- 完整 DOF 映射单射：零矩向量 ⇒ 零系数（零函数）。
注意：这不是“边界面矩满射”。 -/
def Unisolvent {nq nb ni np : ℕ} (D : LocalFluxDOF nq nb ni np) : Prop :=
  Function.Injective (fun c : Fin nq → ℚ =>
    (matVecLin D.bdry c, matVecLin D.cell c))

/-- 边界面矩独立可实现：任意边界矩向量都可由局部通量实现（满射）。 -/
def BoundaryIndependent {nq nb ni np : ℕ} (D : LocalFluxDOF nq nb ni np) : Prop :=
  Function.Surjective (matVecLin D.bdry)

/-- 离散散度到压力检验空间满射（局部 div 兼容的代数必要条件）。 -/
def Divergent {nq nb ni np : ℕ} (D : LocalFluxDOF nq nb ni np) : Prop :=
  Function.Surjective (matVecLin D.div)

-- 关键的不同概念：
-- Unisolvent  ≠  BoundaryIndependent
-- r=1 参考三角形：nb=6, ni=2, nq=8，full DOF 可逆 ⇒ 二者可同时成立；
-- 五边形 V_1 若只取 10 个面矩（ni=0, nq=8），面矩映射可单射但不可满射。

end HOFVM.CompatibleFlux
```

**约定**：

- 面通量采用**未归一化 conormal**：对 CCW 边 `a→b`，令 `tangent=(dx,dy)`，`conormal=(dy,-dx)`；则
  `∫_e (q·n_unit) L ds = ∫_0^1 (q_x·dy − q_y·dx) L(2t−1) dt`（或按 `L(t)` 归一化，取决于 spec），全程是 `ℚ`，不出现 `√2`。这与现有 `dofMatrix` 的边行一致（例如单位参考三角形对角边的 conormal 为 `(1,1)`，左边界为 `(-1,0)`）。
- `B := D.divᵀ`（若 `D.div` 为 pressure×flux 的离散散度矩阵）。`KktAlgebra` 中 `W c − B u = rhs` 与 `Bᵀ c = f_r` 的 `B` 正是这个转置；因此 `B.mulVec` 单射等价于 `D.div` 满射（有限维秩关系）。实现时在文件头写死这一约定，并用 `B.mulVec_injective_iff` 类引理或显式矩阵证明关联。
- 所有 DOF 归一化（是否除以 `|K|`、`|e|`、是否用对偶基、Legendre 权重 `(2l+1)`）写在候选 spec/模块注释中；**交换图 `DIV(projV v)=projQ(div v)` 是归一化一致性的硬检验**，不得在未校验归一化时声称兼容。

### 2.3 精确有理小例子方法（一般多边形）

一般多边形不先建 measure-theoretic 积分，而是先用可计算透明的方法：

1. **几何对象**：只用 `RatPolygon n`（`Fin n → Fin 2 → ℚ` 的顶点表、CCW/凸性的可判定条件可选）和两个具体实例 `convexPentagon`、`convexHexagon`。边 `i` 的向量、conormal 由顶点之差定义；循环索引用一个小辅助函数，不引入几何 typeclass。
2. **参考单纯形矩**：
   ```text
   refMoment(a,b) = a! b! / (a+b+2)!  ∈ ℚ
   ```
   它是参考三角形 `{(ξ,η): ξ≥0, η≥0, ξ+η≤1}` 上单项式积分的精确有理公式。
3. **多边形面积矩的扇三角化**：以 `v0` 为扇心，把凸 n 边形拆成 `n−2` 个有向三角形；对每个三角形用仿射替换
   `x = v0 + J (ξ,η)`，把单项式 `x^a y^b` 拉回为 `R2Poly` 后用 `refMoment` 线性组合，乘 `det J` 求和。即
   ```text
   polyMoment(P,a,b) = Σ_{i=1}^{n-2} detJ_i * refMomentEval(affinePullback_i (X0^a * X1^b))
   ```
   全部运算在 `ℚ` 上，可用 `Finset.sum`、`MvPolynomial` 和 `refMoment` 定义。任意多边形不需要单独实现积分理论；也不需要 `sympy`/浮点。
4. **边矩**：边参数化 `p_e(t)=a+t(b−a)`；把 `q` 的两个分量限制到边上得多项式，乘以显式 `L_0=1, L_1=2t−1, L_2=6t²−6t+1` 与 conormal，再用
   `segIntegral(p) = Σ_k p.coeff k / (k+1)`
   积分。r=1/2 只需 L0–L2；不要一开始引依赖具体 Mathlib 名字的 Legendre API。
5. **矩阵即定义**：`refDofMatrix`/`polyFaceMatrix`/`N`,`R`,`DIV` 等从上述泛函在显式基上求值得到，**不是先硬编码再声称来自积分**。若为了 elaboration 先写字面矩阵，必须同时证明“计算定义 = 字面矩阵”的链接定理（同 P1b 目标）。
6. **证书优先于搜索**：
   - 可逆/满秩：给显式左逆/右逆（如现有 `dofLeftInverse_mul`）或逐行/逐列证书；不要写通用高斯消元证明。
   - SPD：给有理 `LDLᵀ` 分解证书 `W = L D Lᵀ`、`D` 对角项严格正；于是对任意实数/有理数 `x`，
     `xᵀ W x = Σ_i d_i (Lᵀ x)_i² > 0`（由某个坐标非零）。这比求特征值更适合 Lean。
   - 不满秩/非唯一：给显式零向量、Farkas 证书或两个参数值的矩阵差。
7. **不用的东西**：不在 Stage 1 引入 `MeasureTheory`；不用 `native_decide`；不在定理陈述中使用 `Float`；不把 `results.json` 中的十进制 `μ*` 直接当作证明；必要时把精确分数作为常量并用 `norm_num` 验证与计算定义的一致性。

这个方法同时服务两个目的：给 Lean 提供小而确定的 ℚ 实例；也给 01–05 的构造者一个“可在 Lean 复现的最小数据格式”。一般 `n`/`r` 的维数定理仍应先于具体实例：实例用于避免空想，维数定理用于说明容量障碍对任意多边形成立。

### 2.4 建议模块地图（未创建）

| 模块（计划） | 归属阶段 | 内容 |
|---|---|---|
| `HOFVM/CompatibleFlux/Core.lean` | Stage 1 | `RatQuadPosDef`、`matVecLin`、`LocalFluxDOF`、`Unisolvent`、`BoundaryIndependent`、`Divergent`、通用秩/核引理 |
| `HOFVM/CompatibleFlux/RefSimplexMoment.lean` | Stage 1 | `refMoment`、`refSegmentIntegral`、边 conormal、`refFaceMoment`/`refCellMoment` 线性泛函 |
| `HOFVM/CompatibleFlux/RT1DOFLink.lean` | Stage 1 | `refDofMatrix`、链接现有 `dofMatrix`、`basisRT1` 线性无关、参考 RT_1 unisolvent/boundary/div |
| `HOFVM/CompatibleFlux/Polygon.lean` | Stage 1 | `RatPolygon`、面积矩、边矩、五/六边形精确实例 |
| `HOFVM/CompatibleFlux/PolyCapacity.lean` | Stage 1 | `V_1`,`V_2` 维数、面矩容量障碍、精确秩证书（可选加强） |
| `HOFVM/CompatibleFlux/MFD.lean` | Stage 1 | MFD r=1 的 DOF/DIV/N/R、抽象 metric、P4 非唯一性 |
| `HOFVM/CompatibleFlux/DivGrad.lean` | Stage 2 | 参考三角形/多边形的精确散度恒等式、交换图、荷载/压力兼容 |
| `HOFVM/CompatibleFlux/AnalyticBridge.lean` | Stage 2 | 精确矩 = 真实积分、边迹积分桥、求积与多项式精确性链接 |
| `HOFVM/CompatibleFlux/MassMatrix.lean` | Stage 3 | 参考 W、仿射 Piola W、ℓ/ℚ SPD 证书、约化 Schur SPD |
| `HOFVM/CompatibleFlux/Stability.lean` | Stage 3 | MFD metric SPD、canonical μ（若采用）、局部稳定性接口 |
| `HOFVM/CompatibleFlux/Assembly.lean` | Stage 4 | 全局 DOF/面 incidence/符号装配、守恒包装 |
| `HOFVM/CompatibleFlux/BoundaryGauge.lean` | Stage 4 | D/N/mixed 边界、pure-Neumann 兼容、gauge、唯一性 |
| `HOFVM/CompatibleFlux/GlobalKernel.lean` | Stage 4 | 全局 B/W/A 核、Dirichlet/mixed/Neumann 可解性 |
| `HOFVM/CompatibleFlux/Approximation.lean` | Stage 4 | RT/压力逼近、迹估计、离散残差、误差方程 |
| `HOFVM/CompatibleFlux/Convergence.lean` | Stage 4 | 目标根定理；如需两场模板另设 `MixedTemplate.lean` |
| `HOFVM/CompatibleFlux/DiagnosticLP.lean` | 仅诊断 | LP 的独立推论/检查，不被根定理 import 或作为 binder |

---

## 3. Stage 1：有限维局部代数

### 3.1 目标

对一个已经锁定的局部通量候选，形式化：

1. 局部空间维数 `dim V_K`；
2. 边界面矩泛函、内部矩泛函是线性映射；
3. 面矩矩阵/DOF 矩阵的秩与核；
4. **两种不同的性质**：
   - `Unisolvent`：完整 DOF 映射单射（所有 DOF 为零 ⇒ 局部函数为零）；
   - `BoundaryIndependent`：边界面矩映射满射（任意指定边界矩都可由局部函数实现）。
5. `DIV : V_K → Q_K` 的定义、满射与核维数（若 `Q_K` 为压力检验空间；参考 RT_1 的 `div RT_1=P_1` 已在 `ReferenceRT1` 中部分完成）。
6. 一般多边形的容量障碍；MFD 局部 DOF 代数作为现有最完整的多边形实例（但 P4 待裁决）。

### 3.2 参考三角形 P1b 补全（第一优先）

在 `RefSimplexMoment.lean`／`RT1DOFLink.lean` 中：

```lean
namespace HOFVM.PFRTTri

/-- 参考三角形上的精确多项式矩函数（代数定义，暂不声称 Lebesgue 积分）。 -/
noncomputable def refMoment (a b : ℕ) : ℚ :=
  ((Nat.factorial a * Nat.factorial b : ℕ) : ℚ) /
    ((Nat.factorial (a + b + 2) : ℕ) : ℚ)

noncomputable def refIntegralQ (p : R2Poly) : ℚ :=
  ∑ s in p.support, p.coeff s * refMoment (s 0) (s 1)

/-- 边参数化 / conormal / Legendre 受限后的段积分。 -/
noncomputable def segIntegral (p : Polynomial ℚ) : ℚ :=
  ∑ k in p.support, p.coeff k / (k + 1 : ℚ)

/-- 三条参考边上的面矩泛函；具体边顺序必须与现有 dofMatrix 行一致。 -/
noncomputable def refFaceMoment (e : Fin 3) (i : Fin 2) : VecPoly →ₗ[ℚ] ℚ :=
  -- e: 0 底边, 1 对角边, 2 左边；i: 0→L0, 1→L1；用 conormal 积分
  sorry

/-- 两个内部矩：∫_T q_x, ∫_T q_y。 -/
noncomputable def refCellMoment (j : Fin 2) : VecPoly →ₗ[ℚ] ℚ :=
  -- j=0: (refIntegralQ ∘ Prod.fst), j=1: (refIntegralQ ∘ Prod.snd)
  sorry

/-- 由 8 个矩泛函在 basisRT1 上求值得到的矩阵。 -/
noncomputable def refDofMatrix : Matrix (Fin 8) (Fin 8) ℚ :=
  -- 行 0..5 = refFaceMoment (edge) (leg)，行 6..7 = refCellMoment
  sorry

theorem refDofMatrix_eq_dofMatrix : refDofMatrix = HOFVM.PFRTTri.dofMatrix := by
  -- ext i j; fin_cases i <;> fin_cases j <;> simp [...] <;> norm_num
  sorry

theorem basisRT1_linearIndependent : LinearIndependent ℚ basisRT1 := by
  -- 可由 refDofMatrix_mulVec_injective（链接后）推出，或直接按系数比较
  sorry

theorem refRT1_unisolvent : Unisolvent refRT1DOFData := by
  -- 由 refDofMatrix_eq_dofMatrix 与 dofMatrix_mulVec_injective 得到
  sorry

theorem refRT1_boundaryIndependent : BoundaryIndependent refRT1DOFData := by
  -- 若 nq = nb + ni 且 full DOF 单射，则边界子映射满射
  sorry

theorem refRT1_divergent : Divergent refRT1DOFData := by
  -- 由 div_surjective_on_P1 与压力矩阵/基的链接得到
  sorry

end HOFVM.PFRTTri
```

> 上面两块 `sorry` 只是**骨架占位，禁止进入仓库**；实现时先证明面/胞泛函线性、逐行算出 8×8 矩阵，再用现成 `dofMatrix_mulVec_injective`/`dofMatrix_isUnit`。`basisRT1_linearIndependent` 可先直接证明（比较 `MvPolynomial` 系数），也可以作为 `refRT1_unisolvent` 的推论；不要把现有 `dofMatrix_isUnit` 误写成已经证明了实际泛函的 unisolvence。

**Stage 1 参考三角形验收定理清单**：

| 定理名（建议） | 陈述 | 依赖 | 说明 |
|---|---|---|---|
| `refIntegralQ_linear` | `refIntegralQ` 是 `R2Poly →ₗ[ℚ] ℚ` | 无 | 保证矩泛函线性 |
| `refIntegralQ_monomial` | `refIntegralQ (X0^a * X1^b) = a!b!/(a+b+2)!` | 阶乘/代数 | 公式核对 |
| `refFaceMoment_apply` | `refFaceMoment e i` 在 `basisRT1 j` 上取值与 `dofMatrix` 对应项一致 | 边参数化、L0/L1 | **P1b 链接核心** |
| `refCellMoment_apply` | 同上（内部两行） | `refIntegralQ` | 同上 |
| `refDofMatrix_eq_dofMatrix` | 计算定义 = 现有字面矩阵 | 上述逐项引理 | 避免“硬编码矩阵谎言” |
| `basisRT1_linearIndependent` | 8 个 `basisRT1` 线性无关 | 系数比较或等价的 DOF 单射 | 补现有 P1a 未证部分 |
| `refRT1_unisolvent` | 8 个面/胞矩的联合映射单射 | 上两条 + `dofMatrix_mulVec_injective` | 实际泛函 unisolvence |
| `refRT1_boundaryIndependent` | 6 个面矩满射 | unisolvent + `nq=nb+ni` 的通用引理 | 面矩可独立指定 |
| `refRT1_divergent` | `div` 映射 8→3 满射 | `div_surjective_on_P1` + 压力基链接 | 局部 div 兼容 |
| `refRT1_ker_div_finrank` | `finrank ℚ (ker div) = 5` | 上条 + rank-nullity | 秩/核显式值 |

通用引理（`Core.lean`）：

```lean
theorem boundaryIndependent_of_unisolvent
    {nq nb ni np : ℕ} (D : LocalFluxDOF nq nb ni np)
    (h : Unisolvent D) (hcard : nq = nb + ni) :
    BoundaryIndependent D := by
  -- 方阵/等维满射维数论证：full DOF 单射且 nq = nb+ni ⇒ 双射；
  -- 给定边界目标，补全 n_i 个内部目标为 0，解出系数。
  sorry

theorem finrank_ker_div_of_surjective
    {nq nb ni np : ℕ} (D : LocalFluxDOF nq nb ni np)
    (h : Divergent D) :
    Module.finrank ℚ (LinearMap.ker (matVecLin D.div)) = nq - np := by
  -- rank-nullity：rank = np
  sorry
```

### 3.3 MFD r=1 的局部代数与 P4 证书

MFD 的 flux 空间是 **DOF 空间**（论文 A §A.3；没有从 DOF 向量到完整胞内多项式通量的唯一重建）。因此 Stage 1 不能偷偷假设“存在一个 `DOF → VecPoly` 的满秩多项式重建”。推荐把 MFD 局部结构定义为以下有限代数对象：

```lean
namespace HOFVM.CompatibleFlux

/-- MFD 的局部 consistency 数据；列数是 nonconstant P_{r+2} 测试的个数。 -/
structure MFDData (nX nC : ℕ) (nQ : ℕ) where
  N : Matrix (Fin nX) (Fin nC) ℚ  -- DOF-vector of (projected) K∇q
  R : Matrix (Fin nX) (Fin nC) ℚ  -- integration-by-parts functional on X
  DIV : Matrix (Fin nQ) (Fin nX) ℚ
  P : Matrix (Fin nQ) (Fin nQ) ℚ   -- pressure basis / Gram（归一化按 spec）

noncomputable def mfdM0 {nX nC} (N R : Matrix (Fin nX) (Fin nC) ℚ) :
    Matrix (Fin nX) (Fin nX) ℚ :=
  R * (Nᵀ * R)⁻¹ * Rᵀ

noncomputable def mfdProjector {nX nC} (N : Matrix (Fin nX) (Fin nC) ℚ) :
    Matrix (Fin nX) (Fin nX) ℚ :=
  1 - N * (Nᵀ * N)⁻¹ * Nᵀ

noncomputable def mfdMetric {nX nC} (N R : Matrix (Fin nX) (Fin nC) ℚ) (μ : ℚ) :
    Matrix (Fin nX) (Fin nX) ℚ :=
  mfdM0 N R + μ • mfdProjector N

-- 目标定理（符号/转置需按实际实现统一）：
-- mfdMetric_symm
-- mfdMetric_consistency : Nᵀ * R 对称且可逆 ⇒ mfdMetric N R μ * N = R
-- mfdMetric_quadPosDef : N 单射 ∧ NᵀR SPD ∧ 0<μ ⇒ QuadPosDef (cast (mfdMetric N R μ))
-- mfdMetric_nonunique : μ1 ≠ μ2 ∧ mfdProjector N ≠ 0 ⇒ mfdMetric N R μ1 ≠ mfdMetric N R μ2
-- mfdCanonical_trace : mfdMetric N R (trace (mfdM0 N R))  -- 由几何唯一导出，不是自由参数

end HOFVM.CompatibleFlux
```

实现顺序建议：

1. 先证明 **抽象** `mfdMetric` 的对称、`M N = R`、`M(μ)` SPD（在 `NᵀN`、`NᵀR` 可逆/SPD，`N` 单射，`μ>0` 假设下）；这里可复用 `KktAlgebra` 的矩阵算术与 `EnergyGram` 的平方和证明模式，但不要把它误写成具体几何已经 discharge。
2. 对五/六边形 r=1，把 `N`,`R`,`DIV` 作为从 `polyMoment`/边矩计算出的矩阵；证明 `dim P_1=3`、`dim X=17/20`、`DIV` 满射（显式右逆或列证书）。
3. 证明 `N` 的单射/秩、`NᵀR` 的 SPD（用精确有理 LDLᵀ 证书或 Sylvester 顺序主子式证书；探针已给精确结果），再实例化 `M(μ*)` 与 `M(2μ*)` 的 SPD 和矩阵差。
4. P4 结论只能是以下之一：
   - **候选拒绝 μ 自由**：保留 `mfdMetric_nonunique` 为反例，不把 MFD 原始族称作无参数；
   - **锁定规则**：定义 `mfdCanonical := mfdMetric N R (trace (mfdM0 N R))`（或 01–05 锁定的其他闭式规则），并证明 `trace(M0)>0`、SPD、必要的网格一致界；此时 `μ` 不再作为外部字段出现。不能只凭“通常取 trace”就跳过证明。

### 3.4 一般多边形 `V_r` 的容量障碍（Lean 化）

目标定理（数学陈述）：

> 设 `V_r=(P_r)^2+xH_r` 为 2D 多边形上的多项式向量空间，`dim V_r=(r+1)(r+3)`；若每边取 `deg≤r` 的 `r+1` 个法向矩，共 `n_e(r+1)` 个线性泛函，则当 `n_e>r+3` 时，面矩映射不可能满射。

Lean 规划：

```lean
/-- 任意线性映射，定义域维数小于值域维数，则不可能满射（纯线性代数）。 -/
theorem not_surjective_of_finrank_lt
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (f : V →ₗ[ℚ] W) (h : Module.finrank ℚ V < Module.finrank ℚ W) :
    ¬ Function.Surjective f := by
  -- 使用 range/ker 的 rank-nullity 或 surjective ⇒ finrank W ≤ finrank V
  sorry

-- 建议先做 r=1,2 的具体维数：
-- Vr1_finrank : Module.finrank ℚ (Vr 1) = 8
-- Vr2_finrank : Module.finrank ℚ (Vr 2) = 15
-- 一般式可选：Vr_finrank (r) : finrank (Vr r) = (r+1)*(r+3)

theorem rt1_pentagon_face_capacity_obstruction :
    ¬ Function.Surjective (faceMomentMap (Vr 1) convexPentagon) := by
  -- 10 = 5*(1+1) 个面矩；dim V_1 = 8 < 10
  sorry

theorem rt2_hexagon_face_capacity_obstruction :
    ¬ Function.Surjective (faceMomentMap (Vr 2) convexHexagon) := by
  -- 18 = 6*(2+1) 个面矩；dim V_2 = 15 < 18
  sorry
```

**实现策略与边界**：

- 维数引理优先做 `r=1,2` 的具体 `Fin 8`/`Fin 15` 基：`V_1` 的 8 个向量与 `basisRT1` 相同，`V_2` 的 15 个向量为 `(P_2)^2` 的 12 个加 `xH_2` 的 3 个。线性无关用 `MvPolynomial` 系数比较或显式基变换；不要在未证 `V_2` 前就写一般 `r` 的维数定理。
- 一般 `r` 可稍后通过 `V_r=(P_r)^2 ⊕ xH_r` 的线性等价证明，其中 `dim P_r=(r+1)(r+2)/2`、`dim H_r=r+1`；实现时注意 `H_r` 的 “homogeneous” 定义/`MvPolynomial` API，若 elaboration 过重则保持为 `theorem` 的显式假设 `hVdim` 直到 r=1,2 完成。
- 如需比“非满射”更强的精确秩结论（探针中的 `rank=8`），可用显式左逆证书或选择 8 个独立面矩行证明满层；但**非满射已足以证明“边界矩不能独立指定”**，不要把秩证书作为容量障碍的必要前置。
- 同一章还应明确：五边形 r=2 的面矩满秩、五边形 r=2 没有内部通量 DOF 等只是局部秩事实，**不能**推出稳定性/收敛；相关命题只作为 Stage 1 记录，不得命名为 convergence。

### 3.5 Stage 1 里程碑/门

- **M1（P1b 链接）**：`RefSimplexMoment.lean` + `RT1DOFLink.lean`；出口为 `refDofMatrix_eq_dofMatrix`、`basisRT1_linearIndependent`、`refRT1_unisolvent`、`refRT1_boundaryIndependent`、`refRT1_divergent`；全部 `lake env lean` 通过、`#print axioms` 仅标准三公理、变异测试可变红。
- **M2（多边形实例与容量）**：`Polygon.lean` + `PolyCapacity.lean`；出口为五/六边形面积/矩定义、`Vr1_finrank`/`Vr2_finrank`、两个容量障碍定理；不引入 `MeasureTheory`。
- **M3（MFD 局部代数/P4）**：`MFD.lean`；出口为抽象 metric 定理、五/六边形精确矩阵/秩/SPD 证书、`mfdMetric_nonunique` 或锁定规则的正性/一致性定理。若精确矩阵 elaboration 超时，先完成抽象定理和 pentagon r=1，再扩到 hexagon；按 A–E 失败分类记录，不用未证明的数值代替。

---

## 4. Stage 2：微分兼容（离散散度、压力空间、commuting）

### 4.1 目标与定义

把 Stage 1 的矩/DOF 数据与多项式微分算子连接起来：

```lean
namespace HOFVM.CompatibleFlux

/-- 对给定局部 DOF 模型，定义通量矩投影和压力矩投影的交换图。
注意：MFD 的 flux 空间是 DOF 空间；projV/projQ 是“从多项式/光滑场取矩”，
不是假设存在一个 DOF 向量的多项式重建。 -/
structure DifferentialModel {nq nb ni np : ℕ} (D : LocalFluxDOF nq nb ni np) where
  projV : Vec2Poly →ₗ[ℚ] (Fin nq → ℚ)   -- 面矩 + 胞通量矩
  projQ : R2Poly →ₗ[ℚ] (Fin np → ℚ)     -- 压力检验矩/投影
  commuting : ∀ v : Vec2Poly,
    matVecLin D.div (projV v) = projQ (divPoly v)

end HOFVM.CompatibleFlux
```

- 上式中 `∀ v : Vec2Poly` 的量化域必须由候选 spec 锁定；如果某个候选的 `projV` 只保留了低阶矩，不足以覆盖任意多项式，就把 `Vec2Poly` 显式换成该候选声明、且积分分部所要求的测试空间（通常可用 `MvPolynomial.totalDegree ≤ d` 的子空间表示）。不得把 r=1 的交换图无条件外推到 r=2、MFD 或更高阶。

- `D.div` 的构造必须来自**实际离散定义**：RT 从 `div` 基函数矩阵；MFD 从分部积分公式
  `(DIV v)_i = (1/|E|)(-∫_E v·∇χ_i + Σ_e ∫_e (n·v) χ_i)`
  和面/胞矩定义。`commuting` 的证明就是验证该公式对相应多项式空间与压力检验空间成立。
- 对 MFD，**不要**引入“`eval : Fin nX → VecPoly` 是唯一多项式重建”的额外字段；文献只给 lifting/face trace，没有唯一胞内通量重建。报告和 Lean 注释中都要写清这一点，避免把论文未定义的映射当作既有对象。
- 对 RT 参考三角形，`projV v` 取 `v` 的面/内部矩（对任意多项式 `v` 都有定义），`projQ` 取压力矩；`DIV(projV v)` 与 `projQ(div v)` 的等式由精确分部积分验证，而不是只在 `RT_1` 基上验证。实现时用 8 个基与线性性扩张，并注意 `projQ` 是**矩投影**而非“多项式系数”。

### 4.2 关键定理

| 定理名（建议） | 陈述 | 依赖 | 状态/说明 |
|---|---|---|---|
| `ref_divergence_theorem` | 对参考三角形上多项式 `v,χ`：`∫_T (div v) χ = -∫_T v·∇χ + Σ_e ∫_e (v·n) χ`（精确代数矩版本） | `refMoment`、`refFaceMoment`、`pderiv` | Stage 2a，纯 ℚ；用显式多项式恒等式/Green 公式 |
| `polygon_divergence_theorem` | 对 `RatPolygon` 的多项式向量场/标量测试同样成立 | `polyMoment`、边矩、扇三角化 | Stage 2a；与 `ref_divergence_theorem` 通过仿射拉回连接 |
| `refDOF_div_commutes` | `DIV_ref (refDOF v) = pressureMoment (div v)` | `ref_divergence_theorem`、Stage 1 链接 | 参考三角形兼容性的核心 |
| `mfdDIV_commutes` | MFD 的 `DIV(projV v) = projQ(div v)`（r=1，按其归一化/对偶基） | `polygon_divergence_theorem`、MFD 定义 | 一般多边形兼容性的核心；不假设唯一 flux 重建 |
| `ref_pressure_div_surjective` | 实际压力矩空间上 `DIV` 满射且 `dim ker = dim V - dim P_r` | Stage 1 + 上述 | 秩/核从“基上”升级到“实际泛函上” |
| `load_consistent_of_poly` | 对多项式 `f`，荷载矩 `(f,χ)_K` 与精确矩定义一致 | `polyMoment` | 先用精确代数版；非多项式 `f` 留给分析桥 |
| `refIntegralReal_eq_refIntegralQ` | 参考三角形上真实积分 = 精确有理矩（经 `ℚ→ℝ`） | `MeasureTheory.integral`、仿射/迭代积分 | **Stage 2b 大缺口，见 §4.4** |
| `polygonIntegralReal_eq_fan` | 一般有理多边形的真实积分等于扇三角化精确矩 | 上述 + 仿射变量替换 | Stage 2b；可能先限于直线边凸多边形 |

### 4.3 压力空间与 `commuting` 的准确含义

- 压力空间 `Q_K` 用**矩/对偶基**表示，`dim Q_K = (r+1)(r+2)/2`（r=1→3，r=2→6）。`DIV` 是 `X_K→Q_K` 的离散散度；对偶 Pairing 采用 `(DIV v, χ)` 的基变换。若要使用“系数空间”形式，须证明压力矩映射与单项式系数空间的基变换可逆（该变换是 Jacobian 的行列式由维数确定的显式矩阵）。
- `commuting` 不是“对任意 `v` 有 `DIV(eval c)=eval(...)` 的循环定义”；它是一个**可证恒等式**：右侧 `projQ(div v)` 由 `pderiv`/精确积分独立定义，左侧 `DIV(projV v)` 由 Stage 1 的离散矩阵和投影定义。证明后用 `ext`/线性性从基扩张到任意多项式。
- 对 MFD，`commuting` 必须在积分分部形式下证明；`N`/`R` 矩阵的归一化/符号要与 `DIV` 一致。若发现 `NᵀR` 不对称或交换图缺因子，先视为 **B/E 类问题**：检查归一化（是否除以 `|E|`、`|e|`、是否乘 `(2l+1)`），不要通过改数学定义“凑”出证明。

### 4.4 真实积分桥（最大 D/C 风险）

**当前事实**：现有 Lean 中没有把 `MvPolynomial` 面/胞矩函数与 Mathlib 的 Lebesgue 积分连接起来；`GaussQuadrature` 只有一维 3 点公式。Stage 2 必须把它作为显式义务，而不是默默假定：

- 定义 `refTriangleSet : Set (Fin 2 → ℝ)` 或 `EuclideanSpace ℝ (Fin 2)` 上的三角形，定义 `refPolyIntegralReal p := ∫ x in refTriangleSet, p.eval x`；证明对任意 `p : MvPolynomial (Fin 2) ℚ`，`refPolyIntegralReal (map p) = algebraMap ℚ ℝ (refIntegralQ p)`。
- 证明策略：对单项式 `x^a y^b` 做迭代积分（先对 `y∈[0,1−x]`，再对 `x∈[0,1]`），得到 `a!b!/(a+b+2)!`，再用多项式线性性。所需 Mathlib 引理（如区间积分幂函数、迭代积分/Fubini 的应用）在实现时必须用当前 rev 的 `#check`/Loogle 核对；若某个引理缺失，按 D 类记录最小缺失引理并给出替代路线，不用 `sorry` 假装完成。
- 多边形真实积分：用扇三角化与仿射变量替换（`det J`、`J`）建立；如果 Mathlib 仿射变量替换接口不足，则把一般多边形真实积分桥留作 open，并限制 Lean 中已证内容为精确有理模型；**此时不得把精确矩模型称为“连续 PDE 的积分”**。
- 边迹积分（`∫_e (v·n) L_i ds`）同样需要参数化 + 1D 积分桥；`GaussQuadrature` 的线段精确性可用于数值规则与精确矩的一致性（如果 spec 使用 Gauss 求积），但三角形/多边形内部积分没有现成 Mathlib 规则可用，优先用精确单项式公式。
- 求积参数审计：求积阶数必须是 `r` 的固定函数（按精确性锁定），不能按问题/网格调参；若实现采用 Gauss，需证明对相应多项式次数精确，而不是把 “高阶” 当证明。

### 4.5 Stage 2 里程碑/门

- **M4（代数兼容）**：完成 `DivGrad.lean` 中参考三角形/多边形的精确散度恒等式、`refDOF_div_commutes`、`mfdDIV_commutes`、压力满射/核维数、精确荷载矩。出口：纯 ℚ 定理、无 `MeasureTheory` 依赖，axioms/mutation 通过。
- **M5（分析桥）**：`AnalyticBridge.lean` 至少完成参考三角形多项式积分的桥；多边形/边迹求积为 M5b。出口：真实积分定义与精确矩一致、无 `sorry`；若无法完成，明确标记为 **open blocker**，阻断 M9 的连续收敛根定理，但不阻断 M1–M4/M6 的代数定理。

---

## 5. Stage 3：能量对称、正定与局部稳定性

### 5.1 目标

形式化实际离散能量，而不是只保留 `KktAlgebra` 的抽象 `QuadPosDef W`：

```text
W_K(v,w) = ∫_K (Λ^{-1} v)·w dx,
```

并在候选能量为通量二次型 `E(q)=1/2 qᵀ W q` 时证明：

- `Wᵀ=W`（对称）；
- `x≠0 ⇒ xᵀ W x >0`（严格正定）；
- `W` 与几何/材料/基的唯一确定性（P4：无额外标量参数）；
- 可复用 `KktAlgebra.schur_quadPosDef` 推出约化压力算子 `A = Bᵀ W⁻¹ B` 的 SPD；
- 局部稳定性：`W` 的 SPD + 必要的界/一致性；若声称 `h` 一致稳定性，必须证明网格无关常数，不能只写 `∃ C_h`。

### 5.2 建议定义与定理

```lean
namespace HOFVM.CompatibleFlux

/-- 精确层：以有理材料矩阵 `Λinv` 和显式参考基构造质量矩阵；
具体实现可用 `polyMoment`/`refMoment` 逐项定义。 -/
noncomputable def refMassMatrix (Λinv : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix (Fin 8) (Fin 8) ℚ :=
  -- (i,j) ↦ ∫_T (Λinv * φ_j)·φ_i 的精确矩线性组合，φ_i = basisRT1 i
  sorry

theorem refMassMatrix_symm (Λinv : Matrix (Fin 2) (Fin 2) ℚ) (hΛ : (Λinv)ᵀ = Λinv) :
    (refMassMatrix Λinv)ᵀ = refMassMatrix Λinv := by
  sorry

theorem refMassMatrix_ratQuadPosDef (Λinv : Matrix (Fin 2) (Fin 2) ℚ)
    (hΛ : RatQuadPosDef Λinv) :
    RatQuadPosDef (refMassMatrix Λinv) := by
  -- 用精确构造成分/平方和证书（不是浮点特征值）
  sorry

/-- 仿射 Piola 缩放后的质量矩阵；具体矩阵表达由几何 J 和材料 Λinv 的唯一公式给出。 -/
noncomputable def affineMassMatrix (J Λinv : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix (Fin 8) (Fin 8) ℚ :=
  sorry

theorem affineMassMatrix_quadPosDef (J Λinv : Matrix (Fin 2) (Fin 2) ℚ)
    (hdet : 0 < J.det) (hΛ : RatQuadPosDef Λinv) :
    RatQuadPosDef (affineMassMatrix J Λinv) := by
  sorry

-- 常系数/仿射版本的 `QuadPosDef` 转移：
-- RatQuadPosDef.cast_quadPosDef :
--   RatQuadPosDef W → QuadPosDef (W.map (algebraMap ℚ ℝ))

end HOFVM.CompatibleFlux
```

**Stage 3 关键定理**：

| 定理名（建议） | 陈述 | 依赖 | 说明 |
|---|---|---|---|
| `refMassMatrix_eq_integral_model` | 精确矩定义的 `refMassMatrix` 与 `∫_T` 模型（Stage 2 bridge 后）一致 | M5 | 未完成 M5 前只能称“精确矩质量矩阵” |
| `refMassMatrix_ratQuadPosDef` | 常系数 `Λinv` SPD ⇒ `W` 有理对称严格正定 | P1b 链接、basis 线性无关、平方和/证书 | 参考三角形第一块实际 W |
| `affineMassMatrix_quadPosDef` | 仿射 Piola 下 `W_phys` 的 SPD（`detJ>0`，`Λinv` SPD） | 上条 + Piola 公式 | 三角形网格的局部 Piola |
| `ref_schur_quadPosDef` | `W` SPD + `DIV` 满射（等价 `B` 单射）⇒ `schur W B` SPD | `KktAlgebra.schur_quadPosDef`、Stage 1/2 | 局部约化压力 SPD |
| `local_energy_symm` | 局部能量双线性型对称 | `EnergyGram.energyBilin_symm` 模式/直接展开 | 注意 Kkt 版本用实矩阵 `QuadPosDef` |
| `local_energy_posDef` | 局部能量在非零 DOF 上严格正 | W SPD + basis 单射 | 与 `EnergyGram.energy_posDef` 的零能量判据对应 |
| `mfdMetric_quadPosDef` | MFD `M(μ)` 在 `N` 单射、`NᵀR` SPD、`μ>0` 时 SPD | `mfdM0/mfdProjector` 代数 | Stage 3 的 MFD 版本 |
| `mfdCanonical_quadPosDef` | 若采用 `μ=tr(M0)`，证明其为正且合法（至少正性；稳定性另证） | `mfdTraceRule`、具体证书 | P4 规则锁定的 Lean 后果 |
| `variableCoeff_mass_quadPosDef` | 变系数 `Λ(x)`（一致椭圆）下 W SPD | Stage 2 分析桥 + 逐点 SPD/积分正性 | **open**；需实际积分/连续性/正性，不能仅靠常数矩阵证书 |

### 5.3 局部稳定性与“不能偷换”的边界

- `W` 的 SPD 是**局部**性质。它不自动推出全局 SPD：后者需要边界约束使 `B` 单射（Dirichlet/mixed）或 gauge（pure Neumann），需要网格连通性和装配的正确性。VEM/HHO 式的稳定化项如果引入，需单独审计 P4；本项目当前候选的 W 无稳定化参数。
- **不把局部 SPD 当全局稳定性**：不把 `QuadPosDef W` 与 `A` 的网格一致下界混写；`A` 的下界需要 inf-sup/离散 Poincaré，属于 Stage 4 的 open 分析工作。`EnergyGram` 的体量项/边界项模板只提供 proof pattern，不提供网格一致常数。
- **不把数值谱当 SPD 证明**：浮点最小特征值/随机向量测试只能作为 E1 线索；Lean 的 `QuadPosDef` 需要精确证书或解析证明。若使用 `LDLᵀ` 证书，务必证明 `xᵀ W x = Σ d_i (Lᵀ x)_i²` 的恒等式并把 `d_i>0` 逐项检验。
- **变系数/非仿射**：Stage 3b 只在完成 Stage 2 实际积分桥后启动；非仿射 Piola 下的 `1/detJ` 使积分成为有理函数，不能把常数仿射公式直接搬运。先限定为“仿射三角形 + 常系数”的 W SPD；一般多边形/变系数作为显式 open。

---

## 6. Stage 4：全局核、边界/gauge 与收敛

### 6.1 全局装配与守恒（S4.1）

建议用有限 incidence 数据，不引入抽象网格 category：

```lean
namespace HOFVM.CompatibleFlux

/-- 面-胞 incidence/方向的最小数据；只保留证明需要的字段。
`faceCells σ` 两端为内面两侧；边界面第二项为 none（或单独标签）。 -/
structure MeshIncidence (C F : ℕ) where
  cellFaces : Fin C → Finset (Fin F)
  faceCells : Fin F → Fin 2 → Option (Fin C)
  orient : Fin F → Fin C → ℚ   -- 内面两侧 ±1，边界面按外向法向
  antisym : ∀ σ K L, faceCells σ = ... → orient σ L = - orient σ K

end HOFVM.CompatibleFlux
```

**目标**：

- 定义局部 DOF 到全局共享面矩 DOF 的映射；内面共享唯一面矩向量，两侧符号由 `orient` 给出。证明对任意全局状态，面通量在两侧反对称；从而 `face_moment_single_valued`（单值面通量）是结构性恒等式，不是解上等式。
- 包装 `BoundaryFace`/`GlobalConsistency`：对每个压力检验基（或每个通量矩模式），把标量引理应用到 `F σ K`；证明 `cellBalance` 的局部/全局望远镜与带边界残差配对。保留现有引理名称：`sum_flux_eq_boundaryFlux`、`conservation_telescoping`、`residual_pairing_identity` 的复用关系写进模块注释。
- 证明**离散平衡**：对装配的全局系统，压力行给出 `(div q, χ)=(f,χ)`（解上）；同时区分“任意状态的通量反对称/单值性”与“解上才成立的 PDE 平衡”。不要把两者混成一个定理。

### 6.2 边界分区与 gauge（S4.2）

```lean
inductive BoundaryKind | dirichlet | neumann

structure BoundaryData (F : ℕ) where
  kind : Fin F → Option BoundaryKind  -- none 表示内面
  -- 数据按面矩/基表示；具体边界基由 r 锁定
  gD : Fin F → (Fin 3 → ℚ)          -- 仅示意：Dirichlet 弱数据
  gN : Fin F → (Fin 3 → ℚ)          -- 仅示意：Neumann 面矩数据
```

**需要的形式化**：

1. **Dirichlet**：边界通量矩保持为未知；方程中的 Dirichlet 项是弱边界泛函 `-⟨g_D, τ·n⟩_{Γ_D}`，其实现用精确边矩（Stage 2）定义，并证明符号与 orientation 一致。
2. **Neumann**：边界法向矩作为本质约束固定为 `q_σ^i = ε_σ ∫_σ g_N L_i`，测试函数在 `Γ_N` 上零法向迹；`ε_σ` 的 ±1 来自面方向/外法向；证明 `ε²=1` 和邻面符号一致。
3. **Mixed**：按 `kind` 把两种规则组合，面集合互斥且覆盖边界；不引入混合/罚参数。
4. **Pure Neumann**：
   - 兼容条件 `∫_Ω f = Σ_{Γ_N} ∫_Γ g_N`（符号按子域/外法向锁定）；形式化为 `Compatibility data : Prop`。
   - 证明兼容性是 Neumann 解存在必要条件（由 `χ=1` 的离散平衡 + 边界项望远镜得到）；在合适假设下证明约化算子核恰为常数模态 `ker A = span{1}`（需要网格连通性/形状正则等显式假设，不能空手证明）。
   - **Gauge**：取 canonical zero-mean `∫_Ω u_h = 0`（在矩坐标中为 `1ᵀ M_Q u = 0`），把它作为显式增广行/约束；证明 gauge 后唯一的常数模态被移除、混合系统（含 gauge 乘子）可解且对称/正定（在 Lagrange 约束意义下）。不把 gauge 乘子写成自由罚参数。
   - 证明 pure Neumann 的 gauge 选择与具体标量 `c` 无关：所有物理解相差常数，zero-mean 选唯一代表。
5. **性质边界**：Dirichlet/mixed 下全局 `B` 的单射性需要从离散定义证明（通常需要非空 Dirichlet 边界与连通网格）；不能仅由局部 `DIV` 满射自动得出。若证明尚缺，作为 `hB` 显式 binder 保留在中间定理，但**最终根定理必须说明哪些已 discharge、哪些是待证假设**。

### 6.3 全局核与良定性（S4.3）

建议定理：

```lean
-- 以 B = DIVᵀ 为约束矩阵；W 对称 SPD（Stage 3）。
theorem dirichlet_global_B_injective
    (M : GlobalModel) (hD : HasNonemptyDirichlet M) :
    Function.Injective M.B.mulVec := by
  sorry

theorem dirichlet_wellposed
    (M : GlobalModel) (hD : HasNonemptyDirichlet M)
    (hW : QuadPosDef M.W) (hB : Function.Injective M.B.mulVec) :
    IsUnit M.KKT := by
  -- 复用 KktAlgebra.kktMap_eq_zero_iff / schur_quadPosDef
  sorry

theorem pure_neumann_kernel_eq_constants
    (M : GlobalModel) (hCompat : Compatibility M) :
    LinearMap.ker M.reducedA = Submodule.span ℝ {M.constOne} := by
  sorry

theorem gauge_removes_constant_kernel
    (M : GlobalModel) (hCompat : Compatibility M) :
    Function.Injective M.gaugeAugmentedB.mulVec := by
  sorry

theorem mixed_wellposed
    (M : GlobalModel) (hMixed : HasDirichletAndNeumann M) : ... := by
  sorry
```

- `KktAlgebra` 的复用点：一旦实际 `W` 的 `QuadPosDef` 和 `B` 的 `Function.Injective B.mulVec` discharge，即得 `schur_quadPosDef` 与 `kktMap_injective`；对 pure Neumann，先用 gauge 限制/增广，再套用同一引理（或直接对约化算子证明核）。
- 全局面矩的单值性/通量守恒由 `Assembly.lean` + `BoundaryFace` 包装给出；`GlobalConsistency` 的残差配对用于后续误差方程，不要在本步骤提前当成收敛证明。

### 6.4 逼近、稳定性与收敛（S4.4–S4.6）

**目标根定理必须由以下三块实际 discharge**，不能把模板 binder 留在最终根上：

1. **逼近性**：RT/压力投影误差（或被声明格式的逼近算子）在声明范数下满足 `≤ C_app h^k semi`；常数不依赖 `h`。对一般多边形/MFD，需额外观测/插值/迹/patch 条件；文献的 h 误差结论只能作为目标，必须在 Lean 中重证。
2. **稳定性**：离散 inf-sup（混合）或约化压力算子的强制下界，β/α 与 `h` 无关；由实际 `B`/`W`/网格正则性证明，不能用“存在 β_h”冒充。若需要，新增显式的 `MixedTemplate.lean` 两场模板；现有 `EnergyInfSup` 只适用于单空间，**不能**把两场混合问题硬塞进去后称已证收敛。
3. **一致性/误差方程**：构造与格式定义一致的离散误差方程（含边界/荷载/gauge），证明残差对偶范数界 `DualConsistent`（或混合版本）。不能把误差方程作为未证 binder 留到最后。

**两条实现路线（建议二选一，不要混称）**：

- **Route R（约化压力）**：消去 flux，`A = Bᵀ W⁻¹ B`；在 `B` 单射/边界条件下 `A` SPD（`KktAlgebra`）。对 `A` 的强制性和压力逼近/残差证明后，使用 `CoerciveInfSup.energy_error_of_coercive`（必要时对压力空间取适当 norm）；flux 由 `c = W^{-1}(B u + rhs)` 恢复并单独给误差估计。优点：直接复用现有单空间模板；难点：`A` 的 h 一致下界等价于 inf-sup，仍需分析证明。
- **Route M（混合两场）**：新增 `MixedTemplate.lean` 形式化 Brezzi 型 inf-sup + kernel coercivity + 逼近 + 一致性 ⇒ flux/pressure 误差；更贴合鞍点结构，但需要新模板与更多分析。无论哪条路线，`EnergyInfSup` 的 A4/A5/A6/ErrEq 都必须被具体定理替换，不能原样作为根定理的假设。

**阶数（goal, not assumption）**：

- 计划用统一记号 `h^k` 陈述逼近/收敛模板；具体 `k` 由候选 spec 与已证逼近阶决定。当前 `pf-rt-tri` 的 E1 摘要（r=1 约 2 阶、r=2 约 3 阶）只是数值观测，**不能**直接写成 Lean 定理的 `k=2/3`；M9 必须证明对应逼近/一致性阶和常数，或者把阶数留作显式参数但明确尚未证明。
- 对一般多边形 MFD r=1 的文献阶数/误差阶只作为目标参考；在 shape regularity、系数正则性、边界/gauge 定义和候选锁定前，不写“多边形收敛”根定理。

**LP 专门条款**：

- 根定理 `..._convergence` 的签名不得包含 `LinearPreservation`/`LP`/`linear_preserving` 参数；LP 不是稳定性或逼近性的替代。
- 若需要在 Lean 中记录 LP，放在独立诊断定理（如 `DiagnosticLP.lean` 中的 `linear_preservation_of_approximation_and_consistency`），仅由已证事实推出，作为充分性检查；或作为单独引理展示“某些格式在满足 LP 时也有界”，不得放进该格式的总收敛定理前提。
- 数值探针中的“任意 DOF 的 LP 精确性”可以继续作为 E0/E1 测试，但它不是误差阶定理；不允许在 Lean 中把有限测试样本编码成 `∀` 命题。

### 6.5 Stage 4 里程碑/门

- **M6（全局装配/边界/gauge）**：`Assembly.lean`、`BoundaryGauge.lean`、`GlobalKernel.lean`；出口：任意状态的面反对称/单值性、带边界残差配对、D/N/mixed 定义、Neumann 兼容与 gauge 唯一性定理（在声明假设下）、Dirichlet/mixed 良定性（在 `hB` 等显式假设下）。
- **M7（分析逼近/稳定性）**：`Approximation.lean`、需要的 `MixedTemplate.lean`；出口：具体格式的逼近、inf-sup/约化强制下界、离散残差/误差方程，全部为实际定理；M5 未完成则只能保留为 open/conditional。
- **M8（根定理）**：`Convergence.lean`；仅在 M6+M7 完成后命名根定理（例如 `pf_rt_tri_convergence` 或锁定候选名），其陈述必须列明所有域假设、范数、阶数和常数一致性；运行独立数学审查、`#print axioms`、变异测试、`lake build`。若未完成，状态只能是 `conditional/open`，不得写“已证”。

---

## 7. 依赖 DAG 与里程碑

### 7.1 依赖 DAG（节点对应 §2.4 的模块/阶段）

```mermaid
flowchart TD
  P0["P0 KktAlgebra"] --> CORE["S1.0 Core interface"]
  P1a["P1a ReferenceRT1"] --> MOM["S1.1 Ref moments + P1b link"]
  P1b["P1b ReferenceRT1DOF"] --> MOM
  CORE --> MOM
  MOM --> DOF["S1.2 RT1 DOF unisolvence/boundary/div"]
  MOM --> POLY["S1.4 Rational polygon model"]
  POLY --> CAP["S1.5 Capacity obstruction"]
  POLY --> MFD["S1.6 MFD DOF/DIV/N/R"]
  MFD --> MET["S1.7 MFD metric + P4 witness"]
  DOF --> DIVG["S2.1 Divergence theorem + commuting"]
  POLY --> DIVG
  MFD --> DIVG
  DIVG --> ANA["S2.2 Analytic integral bridge"]
  DOF --> MAS["S3.1 Reference W SPD"]
  MAS --> AFF["S3.2 Affine Piola W SPD"]
  MET --> LSTAB["S3.3 Local MFD stability / canonical mu"]
  CORE --> ASSEM["S4.1 Assembly + conservation"]
  MFD --> ASSEM
  ASSEM --> BC["S4.2 Boundary partition + gauge"]
  AFF --> KERNEL["S4.3 Global kernel + wellposedness"]
  BC --> KERNEL
  LSTAB --> KERNEL
  ANA --> APPR["S4.4 Approximation + consistency"]
  KERNEL --> APPR
  ANA --> INFSUP["S4.5 Inf-sup / reduced coercivity"]
  KERNEL --> INFSUP
  APPR --> ROOT["S4.6 Root convergence (no LP)"]
  INFSUP --> ROOT
```

> 若 01–05 最终选择的不是 MFD 而是 enriched RT/HHO/自定义空间，只需替换 `S1.6`–`S1.7` 的候选实例，并让 `S4` 使用对应 DOF/几何；**不要**改 `CORE`、证据纪律和 DAG 的依赖方向。若候选空间没有多项式 `eval`，Stage 2 仍按 `projV/projQ` 的矩交换图定义，不引入不存在的重建。

### 7.2 里程碑总表

| 里程碑 | 阶段/模块 | 依赖 | 出口（必须全部满足） | 证据级别/状态 |
|---|---|---|---|---|
| M0 | 基线 | 现有树 | 重新确认 16 通用模块 + P0/P1a/P1b 的 axioms/build；不改旧文件 | 已有（E2 local only） |
| M1 | Stage 1/P1b 链接 | M0 | `refDofMatrix_eq_dofMatrix`、`basisRT1_linearIndependent`、`refRT1_unisolvent/boundaryIndependent/divergent` | 计划，可立即开始 |
| M2 | Stage 1/多边形 + 容量 | M1 | 五/六边形精确矩/面积、`Vr1_finrank`/`Vr2_finrank`、容量障碍 | 计划；不依赖 M5 |
| M3 | Stage 1/MFD + P4 | M1,M2 | 抽象 MFD metric 定理、五/六边形精确矩阵/秩/SPD 证书、μ 非唯一或锁定规则证书 | 计划；与 M2 部分并行 |
| M4 | Stage 2/代数兼容 | M1,M2,M3 | `ref/polygon_divergence_theorem`、`refDOF_div_commutes`、`mfdDIV_commutes`、压力满射/核 | 计划；纯 ℚ |
| M5 | Stage 2/分析桥 | M4 | 参考三角形真实积分=精确矩；多边形/边迹/求积桥（可拆 M5b） | **最高风险**；未完成则阻断 M8 |
| M6 | Stage 3/W SPD | M1,M4 | 参考 W、仿射 Piola W 的 ℚ/ℝ SPD 证书；约化 Schur SPD（`KktAlgebra` 复用） | 计划；代数版可先于 M5 |
| M7 | Stage 3/局部稳定/P4 | M3,M6 | MFD metric SPD/一致性、canonical μ 的正性/稳定性（若采用）；变系数留 open | 计划；变系数需 M5 |
| M8 | Stage 4/全局 | M6,M7,M4 | 装配/守恒、D/N/mixed、Neumann 兼容/gauge、全局核/良定性 | 计划；需实际几何与 `hB` 分析 |
| M9 | Stage 4/收敛 | M5,M8 | 实际逼近、inf-sup、残差/误差方程，根收敛定理（无 LP/无 sorry） | **open**；不得提前宣称 |

### 7.3 建议排期与并行边界

- **先 M1 与 M2**：M1 补 P1b 的泛函链接，M2 只需 `Polygon.lean` 的精确矩与维数引理；两者可由不同 worker 并行（M2 不依赖 M1 的矩阵结论，只需共享 `refMoment` 公式）。
- **M3 在 M2 后**：五/六边形 MFD 矩阵较大，建议先完成抽象 `mfdMetric` 定理，再逐步扩展到 pentagon/hexagon；若 M3 的精确矩阵 elaboration 失败，先交给 M4 的代数兼容部分，但必须记录 blocker。
- **M4 与 M6** 在 M2/M1 后可并行：M4 纯代数分部积分；M6 的质量矩阵证书。M5 的分析桥可以与 M6 并行，但任何连续 PDE 结论必须等 M5。
- **M7/M8/M9 不设自动通过**：Stage 4 的每一步都可能是新的分析研究；M8 的边界/gauge 定理需要明确的网格连通性、边界非空、形状正则等假设，不能靠改定义消除。

---

## 8. P4、边界/gauge、LP 与证据纪律的验收条款

### 8.1 P4（零调优参数）在 Lean 中的可检查形式

1. **接口层**：候选局部/全局记录不得包含自由罚参数、稳定化幅度、经验权重或阈值字段。`r` 是声明的多项式次数，`Λ`/顶点/边界数据是问题数据，不是调参。
2. **MFD μ**：必须在两条路中明确选择：保留 `mfdMetric_nonunique` 作为“原 MFD 不是空参数”的 Lean 证据；或者锁定一个闭式规则（如 `μ=tr(M0)`）并证明其正性、稳定性/谱界。若采用 `μ=tr(M0)`，`mfdCanonical` 的签名中不再有自由 μ；若只定义却未证稳定性，不得称该候选满足 P4 的完整要求。
3. **边界/gauge**：Dirichlet/Neumann/mixed 只通过边界分区和固定数据定义；pure-Neumann gauge 只通过精确零均值行/乘子定义，不含缩放/罚系数；兼容条件作为问题数据的可证条件。
4. **求积**：若用 Gauss/节点规则，阶数按精确性由 `r` 固定，不按网格/问题调参；相关精确性定理必须单独存在。精确代数模型中直接用精确矩，不把数值求积误差混入 P4 证明。
5. **审计**：P4 的“无自由参数”不是纯数学定理，但其可检验后果（无字段、参数非唯一反例、闭式规则已证性质）在 Lean 与 spec 审计中都要有位置。不得在报告中以“通常这样取”代替证明。

### 8.2 边界/gauge 必须形式化的条目

- `compatibility_pure_neumann`：`∫_Ω f = Σ_{Γ_N} ∫_Γ g_N` 为数据条件，且是存在性必要条件；
- `pure_neumann_kernel_eq_constants`：约化算子核恰为常数模态（需连通/形状假设）；
- `gauge_zero_mean`：`∫_Ω u_h=0` 的选择与唯一性；gauge 后系统可解；
- `dirichlet_boundary_injective`/`mixed_boundary_injective`：非空 Dirichlet 边界下 `B` 单射；
- `boundary_sign_consistency`：两胞反对称、Neumann 固定矩符号、Dirichlet 弱项符号与 `orientation` 一致；
- **不遗漏 nonhomogeneous 数据**：Dirichlet/Neumann 的非齐次边界项都在泛函/固定矩中显式出现；不能在 Lean 中只证明齐次版本却声称覆盖格式。

### 8.3 LP 条款

- 根定理中**禁止** `LinearPreservation`、`LP`、`linear_reproduction` 等作为假设；
- LP 若被证明，只能放在诊断/推论位置；其证明需从实际逼近/一致性推出，或明确单独假设并标明它**不是**根定理的逻辑前提；
- 数值 LP 检查是 E0/E1 诊断；不得把有限样本写成 `∀`，不得以 LP 代替 `h^k` 逼近/一致性证明。

### 8.4 证据纪律

- 定理必须全称量化（或明确固定的有限实例），不能使用随机种子、浮点估计、有限样本均值为“概率上成立”的证明。
- `E0` 精确有理结果只有在 Lean 中重证后才进入定理树；`E1` 观测不进入假设；`E3` 文献结论不自动成为 Lean 定理。
- 任何涉及 `Float`/`native_decide`/外部 JSON 的检查不得成为最终定理依赖；若后续需要性能，可在非最终测试中临时使用，但必须保留无 `native_decide` 的证明版本。

---

## 9. 风险、失败分类与验证命令

### 9.1 风险登记（A–E 分类）

| 风险 | 表现 | 类别 | 缓解/决策点 |
|---|---|---|---|
| R1 P1b 链接 elaboration | `MvPolynomial`/Legendre 展开巨大、`simp` 慢或超时 | C/E | 逐行分引理、先算小矩阵、用显式左逆/`norm_num`；按 `proof_attempts.jsonl` 记录 |
| R2 `basisRT1`/一般 `Vr` 线性无关 | `MvPolynomial` 系数比较/`H_r` 分解接口难 | B | r=1 直接系数比较；r=2 显式 15 基；一般 r 延后并显式假设 `hVdim` |
| R3 多边形/MFD 精确矩阵规模 | 17×17/20×20 矩阵展开、`NᵀR` 行列式超时 | E | 先抽象代数定理；分块/证书；具体矩阵可由生成脚本产生字面量后链接定义；不用 `native_decide` |
| R4 真实积分桥 | Mathlib 缺三角形迭代积分/仿射变换便利接口 | D | 隔离 `AnalyticBridge`；只对需要的多项式次数做；缺引理写最小缺口；未完成则阻断连续根定理 |
| R5 全局 `B` 单射/核 | 局部满射不足以保证全局；pure Neumann 常数核/gauge 需连通性 | A/B | 证明显式假设；在 DAG 中把边界非空/网格连通列出来；不能把未证 `hB` 藏起来 |
| R6 inf-sup/`h` 一致界 | 只有浮点条件数/数值谱，无理论证明 | A/D | 作为 Stage 4 研究任务；先做约化 SPD 的代数形式，再做统一界；不把 `∃ C_h` 写进根定理 |
| R7 变系数/非仿射几何 | `Λ(x)`/`1/detJ` 积分不再是有限 polynomial 证书 | D/E | 明确限制早期阶段为常系数仿射；一般情形只在 M5 后尝试，必要时保留 open |
| R8 P4/MFD `μ` | 规则未锁定，或 trace 规则缺稳定性证明 | A | 主代理/研究负责人裁决；Lean 保留非唯一性反例，不自行把 μ 固定为“无参数” |
| R9 验证工具作用域 | `scripts/lean_verify.py gate` 只枚举顶层 `HOFVM/*.lean`，子目录模块不由其扫描 | 工程 | 每个新文件单独 `check` + `lake env lean HOFVM.lean`；需要时由主代理扩展 verifier 的递归扫描（不在本任务内改脚本） |
| R10 失败重复 | 同一目标反复试错 | 工程 | 按 AGENTS 规则 4：同错 3 次停、5 次结构化 blocker、10 次停；失败记录 `research/lean/proof_attempts.jsonl`（由实现阶段主代理合并） |

### 9.2 验证命令（实现阶段使用）

```bash
cd /Users/jage/AI/hofvm

# 单文件检查（语法 + 占位符/公理/依赖审计；具体新文件路径按实际模块名）
python3 scripts/lean_verify.py check HOFVM/CompatibleFlux/RT1DOFLink.lean

# 直接编译单文件
lake env lean HOFVM/CompatibleFlux/RT1DOFLink.lean

# 根导入与构建（新模块必须加入 HOFVM.lean 后才算进入树）
lake env lean HOFVM.lean
lake build HOFVM

# 全量门禁（注意：当前脚本顶层扫描，子目录模块需另行 check/root 验证）
python3 scripts/lean_verify.py gate

# 变异测试示例：确认关键结论可红
python3 scripts/lean_verify.py mutate \
  --file HOFVM/CompatibleFlux/RT1DOFLink.lean \
  --find 'refDofMatrix_eq_dofMatrix' \
  --replace 'refDofMatrix_fake'
```

**验收红线**：

- 新文件不得含 `sorry`/`admit`/`axiom`/`opaque`；
- 所有报告的定理 `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`；
- 每个里程碑至少一条能变红的变异/反例测试；包含反例的定理（容量障碍、μ 非唯一、未满足兼容条件）必须保留为回归件；
- 不改 Lean 定义来逃避证明；若必须修改候选定义，回到 01–05 的 spec 审查并记录版本/hash，不能悄悄改；
- 最终根定理提交前按 AGENTS 规则 9 做独立数学审查（陈述、假设、范数、常数一致性、算子与数值实现一致性、依赖环、反例），并核对定理陈述 diff 未被弱化。

### 9.3 本文范围声明

- 本文没有创建或修改任何 Lean 文件、README、`docs/theorem-tree.md`、`docs/assumption-ledger.md`、probe 或 `06_artifacts/`。
- 文中所有 `sorry` 只出现于**计划骨架**，不是可提交代码；实现时必须删除并由证明替换。
- 文中所有“计划/目标/open”定理在实现并审计前不属于当前定理树，不能作为已有成果引用。
- 本计划与 01–05 的关系：01–05 负责候选构造、局部/能量/收敛策略与数值验证；本文负责把这些主张转成上述接口与 Lean 义务。若 01–05 锁定不同候选或改变 `r`/边界/归一化，先更新候选实例和 spec 版本/hash，再按本 DAG 替换实现模块；**不改变**“实际积分桥、W SPD、全局核/gauge、无 LP 假设、无自由参数”的验收标准。
