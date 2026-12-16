# 当前参数自由 Lean 树：假设、依赖与 `pf-rt-tri` 证明路线

日期：2026-12-16  
范围：`HOFVM/` 当前 16 个模块（`lake build HOFVM` 成功；无 `sorry`/`admit`/自定义 `axiom`）。
目的：在开始证明 `pf-rt-tri` 前，把所有已有定理的假设与可复用边界读清楚，避免把抽象模板
误当成格式定理。

---

## 1. 一句话结论

当前树是一个**参数自由的通用代数/分析工具箱**，不是任何 PDE 离散格式的证明。
对 `pf-rt-tri` 而言，目前**没有**：

- 网格、单元、面、坐标、积分、Piola 映射、RT 空间、面矩/压力空间的实际定义；
- 局部 RT 基的 unisolvence、`div RT_r = P_r`、局部质量矩阵 `W` 的 SPD 证明；
- 全局装配、Brezzi/混合 inf-sup、离散 Poincaré/迹不等式、`h` 一致稳定常数；
- RT 插值/交换图/逼近误差，具体边界闭合与纯 Neumann gauge 的离散核证明；
- 具体格式的误差方程与收敛根定理。

已有模板（A4/A5/A6、`Coercive`、`RecoverySpectralBound` 等）只能作为**条件包装层**；
必须由具体离散定义逐条 discharge，不能直接充当根定理。

---

## 2. 依赖图（实际 import）

```text
EnergyInfSup ──► CoerciveInfSup ──► P2Energy
BoundaryFace ──► GlobalConsistency
Taylor ──► LineRestriction ──► TaylorGeneric ──► BrambleHilbert
Recovery ──► Lagrange1D
EnergyGram（独立）
MomentCancellation（独立）
PkReconstruction（独立）
RecoverySpectral（独立，含矩阵/谱）
GaussQuadrature（独立）
```

当前 `HOFVM.lean` 直接导入这 16 个模块；`lakefile.toml` 只构建 `HOFVM`。
没有任何模块导入 `archive/`，也没有任何模块导入旧 `CMath/`。

---

## 3. 逐模块假设表

### 3.1 `EnergyInfSup.lean` — 抽象 Strang 模板

定义：

- `Approximates I_h semi u C_app h k`:
  `‖u - I_h u‖ ≤ C_app * h^k * semi u`
- `InfSup a_h β`:
  `∀ v ≠ 0, ∃ w ≠ 0, β * ‖v‖ * ‖w‖ ≤ |a_h v w|`
- `DualConsistent R_h semi u C_cons h k`:
  `∀ w, |R_h u w| ≤ C_cons * h^k * semi u * ‖w‖`
- `ErrorEquation a_h I_h R_h u p_h`:
  `∀ w, a_h (I_h u - p_h) w = -R_h u w`

定理假设：以上四项 + 技术条件
`0 < β`、`0 ≤ C_cons`、`0 ≤ h`、`0 ≤ semi u`、`V` 是 `NormedAddCommGroup`。
结论：`‖u - p_h‖ ≤ (C_app + C_cons / β) * h^k * semi u`。

学习要点：

1. `V` 只有范数结构，没有内积/能量空间/双线性要求；`a_h` 是任意二元函数。
2. `semi` 只是任意实函数，**不是**半范数；没有 `semi(0)=0`、齐次/三角/范数等价。
3. 不要求 `a_h` 对称、强制、双线性；但也没有证明解存在唯一。
4. 对 `pf-rt-tri` 的挑战：混合 RT/FVE 是**两变量鞍点问题** `(q,u)`，自然稳定性是
   Brezzi 的 inf-sup/sup-inf（或以约化算子表述），不是单空间 `InfSup` 形式。
   若硬套单空间模板，需先定义乘积空间、乘积范数，并把离散误差向量、残差、
   投影和误差方程全部嵌入；尤其要避免把压力 L2 范数/能量范数在半范数上偷换。
5. 该模块只能作为最后的“套壳”候选；不能在根定理中把 A4/A5/A6 当假设支付。

### 3.2 `CoerciveInfSup.lean` / `P2Energy.lean`

- `Coercive a_h α := 0 < α ∧ ∀ v, α * ‖v‖² ≤ a_h v v`；
- 已证 `infSup_of_coercive : Coercive a_h α → InfSup a_h α`；
- `energy_error_of_coercive` 是强制版模板；
- `P2Energy` 只是把 k 固定为 2 的调用。

学习要点：`Coercive` 是 `a_h v v` 对抽象范数的下界；对约化压力算子 `A = Bᵀ W⁻¹ B`，
若用 L2 范数，常数通常含 `h`（离散 Poincaré）；不能直接假设为与 `h` 无关。
若改用 `A`-范数，则下界是 1 但属于重言式，**不能**用它反推 `A` 对 L2/能量范数的稳定性。
`CoerciveInfSup` 文件注释也明确没有接入 Lax–Milgram 存在唯一性。

### 3.3 `BoundaryFace.lean`

定义：`FaceType C`（`interior K L` 或 `boundary K`）、
`InteriorAntisym`、`FaceSupport`、`cellBalance`、`boundaryFlux`。

定理假设（`sum_flux_eq_boundaryFlux` / `conservation_telescoping`）：

- `hdistinct : interior K L → K ≠ L`
- `hsupp : FaceSupport ftype F`
- `hanti : InteriorAntisym ftype F`

结论：逐面坍缩和全体单元平衡的望远镜恒等式。

学习要点：这是**标量面通量**的组合模型，没有法向/朝向几何、没有面矩、没有边界条件
数据、没有局部守恒的构造性来源（`hanti/hsupp` 是假设）。对 `pf-rt-tri` 的标量
总面通量部分（i=0 面矩）可复用其组合骨架，但多面矩/多单元线性和边界项需新定义。
另外 `hanti` 并不是自动成立；虽然对共享面单值通量在本格式中可由构造证明，仍需显式
写出。

### 3.4 `GlobalConsistency.lean`

- `faceDefectContrib`、`residual`：由标量面缺陷 `D : Fin M → ℝ` 自动构造两侧反号/单侧边界贡献；
- `residual_pairing_identity`：无额外假设的代数恒等式（含边界项）；
- `cell_average_difference_le`：显式假设
  `hpoincare`（`|w̄_K - traceAvg K σ| ≤ gradNorm K`）、
  `htrace`（`|traceAvg K σ - traceAvg L σ| ≤ (1/√h) jumpNorm σ`），
  以及 `h > 0`, `Cest ≥ 1` 等。
- `cell_average_le_boundary` 同样假设 `hpoincare`/`hbdy`。

学习要点：配对恒等式可复用；但“平均差估计”只是把 Poincaré/迹界作为 binder 搬进来，
没有证明它们。`pf-rt-tri` 需要的是 RT 通量误差/压力矩误差的混合估计，不能直接靠这个
标量平均差界。

### 3.5 `EnergyGram.lean`

- `energyBilin`, `energyQ`, `gramMatrix`；
- `energyBilin_symm` 假设逐项对称 `hq/hb`；
- `gramMatrix_symm` 是推论；
- `energy_posDef` 假设：每项非负、`q` 全零 ⇒ 常数、常数非零时边界项严格正。
- 结论：`Q(v)=0 → v=0`。

学习要点：只证明抽象二次型的对称与“零能量 ⇒ 零向量”；不证明 `W_K` 来自积分，
不证明 `W_K` 的核/正定性来自 `Λ ≻ 0`。若要把它用于 `pf-rt-tri` 约化算子，需要
先证明 `A` 的二次型属于该结构（非负、核=常数、边界严格正），不能直接假设。

### 3.6 `MomentCancellation.lean`

- 定义单项式 `monomial`、多项式位移 `monomial (ξ+Δ)` 的组合恒等式；
- `binomial_shift`、`shiftedMoment_monomial`、`shiftedMoment_no_first_order`。

学习要点：纯组合/代数，不涉及积分/网格/尺度；若使用 cell moments，可用于矩坐标平移；
对当前 `pf-rt-tri` 的 RT 基/矩约束不是直接必需。没有误差阶分析。

### 3.7 `Recovery.lean` / `Lagrange1D.lean`

- `DualBasis ell nodes := ∀ i j, ell j (nodes i) = if j = i then 1 else 0`；
- `reproduction` 假设 `hdual` 和 `q = Σ c_j ell_j`，结论 `interp … (nodal q nodes) = q`；
- `Lagrange1D` 在一维节点 `0..k` 上证明 `lagrange1d_dual`、`lagrange1d_dualBasis`、
  `reproduction1d`。

学习要点：这是插值/对偶基的通用代数，且 `Lagrange1D` 的节点/域是 ℚ 上的 1D；
`pf-rt-tri` 的 RT 面矩/压力空间需要二维三角形上的 unisolvence 和矩投影，不能直接调用。
`reproduction` 的 `hdual` 是假设，不是二维 RT 基已证。

### 3.8 `RecoverySpectral.lean`

- `RecoverySpectralBound A W` 结构假设存在 `0 < c0`, `0 < C0` 使
  `c0 * ‖d‖² ≤ (Aᵀ W A d)·d ≤ C0 * ‖d‖²`；
- 在该假设下证明正定、可逆、恢复稳定性、`lsLeftInverseW`、`lsRecoverW` 等；
- `moment_remainder_le` 还假设线性泛函 `μ` 的平方 Lipschitz 界 `hμ` 和缩放数据界
  `hdata`。

学习要点：这是**最小二乘采样恢复**的谱分析，不是 RT 混合元的稳定性。`pf-rt-tri`
不使用 LS 恢复；pressure 是 P_r 空间而非 LS 重构。除非后续选择 LS 重构方案，否则
此模块不应进入 `pf-rt-tri` 主链。其矩阵/谱证明模式可作为“写作风格”参考，但谱界本身
对 RT 仍需另证。

### 3.9 `PkReconstruction.lean`

- 在 `MvPolynomial (Fin 2) ℚ` 上定义 `monomEval`、`reconPk`；
- `reconPk_eq_eval`、`reconPk_const`、`reconPk_linear`。

学习要点：纯代数多项式重构；不处理积分矩、不处理三角形基的 unisolvence 度量；
可在定义压力 P_r 多项式时参考，但不证明任何逼近阶。

### 3.10 `Taylor.lean` / `LineRestriction.lean` / `TaylorGeneric.lean`

- `Taylor.lean`：1D Taylor 余项界，假设 `ContDiff ℝ (n+1) f` 和导数界
  `|f^{(n+1)}| ≤ C`；
- `LineRestriction.lean`：线段限制、方向导数、线段余项，假设 `ContDiff` 阶数；
- `TaylorGeneric.lean`：泛型 `value_remainder_le`、`gradient_remainder_generic_le`、
  `hessian_remainder_generic_le`，假设 `ContDiff ℝ (k+1)` 和逐点导数界 `hM`。

学习要点：这些是**真实分析引理**，可作为 `u` 的 Taylor/Bramble–Hilbert 逼近来源；
但它们是逐点导数界口径，不自动给 RT 插值误差、不自动给三角形 L2 投影误差，
也不含 Sobolev 半范数/网格 patch 几何。使用时要显式给 `ContDiff`、patch 星形/直径、
导数界等，并证明所需几何条件（例如三角形凸/星形、直径 ≤ h）。

### 3.11 `BrambleHilbert.lean`

依赖 `TaylorGeneric` + 测度平均；主要定理：

- `bh_taylor_remainder_le`：线段版逐点 Taylor 余项；
- `cellAverage_remainder_le`：假设 `ContDiff`、星形 `ωK`、直径 `≤ h`、导数界、
  `volume K` 有限非零，得单元平均 Taylor 余项；
- `moment_remainder_bh_le`：给定逐胞平均余项、矩矩阵有界、权重有界，推出
  `sqNorm (Aᵀ W (b - A d_ref)) ≤ E²`。

学习要点：有真实测度/星形/Taylor 结构，但它是 LS 采样数据的矩余项桥，不是 RT
插值/混合格式的压力矩误差；`K ⊆ ωK`、`StarConvex`、`volume` 条件需要针对具体网格
证明。可直接复用 Taylor 逐点余项和平均技巧，但需要自己扩展/替换到 RT/P_r 投影。

### 3.12 `GaussQuadrature.lean`

- 3 点 Gauss–Legendre 在 `[-1,1]` 对次数 ≤5 多项式精确；
- 还证明仿射线段 `[s0,s1]` 的精确性。

学习要点：**一维** 3 点规则；对 r=1/2 的双变量积分、三角形面积分和 Piola 几何没有
直接覆盖；`gauss3` 不能自动替代二维求积。只可作为边/面求积的一个构件；若我们的
离散定义采用精确积分/符号积分，需另外定义二维求积或使用解析积分恒等式。

---

## 4. 对 `pf-rt-tri` 的证明需要哪些新假设/定义

必须区分“数学假设”和“中间待证引理”；最终根定理不应把后者当 binder。

### 4.1 必须新建的物理离散定义

1. **网格/几何**：仿射三角形网格、`Fin C` 单元、`Fin F` 面、顶点坐标、`h_K`、
   形状正则性、面积/边长、面法向/朝向；
2. **系数**：`Λ : Ω → Matrix (Fin 2) (Fin 2) ℝ` 对称一致正定；先 C1/C2 常系数，
   再做 C3 光滑变系数；
3. **积分/测度**：`∫_K`、`∫_σ` 及 L2/边范数；
4. **RT 空间与基**：参考三角形 `RT_r` 基、仿射 Piola 映射、面矩自由度、
   内部通量矩自由度；`P_r` 压力空间/基；
5. **组装**：局部 `W_K`、`B_K`、面/内部 DOF 索引、全局 `W,B`、边界分区与数据、
   KKT/约化算子 `A = B_fᵀ W_ff⁻¹ B_f`；
6. **离散范数**：压力 L2/矩范数、通量 L2/面矩范数，及彼此关系；不能偷换成半范数。

### 4.2 必须证明的格式定理

- **局部代数**：
  - RT_r 基与面矩/内部矩 DOF 的 unisolvence；
  - `div RT_r = P_r`（三角）；
  - `W_K = ∫ Λ⁻¹ φᵢ·φⱼ` 对称正定（先 Λ=I/常系数，再变系数）；
  - `B` / 约化算子 `A` 的满列秩/SPD/常数核（Dirichlet/mixed vs pure Neumann gauge）。
- **全局离散稳定性**：
  - 混合 inf-sup/sup-inf 或等价的离散 Brezzi 条件，常数与 h 无关（形状正则下）；
  - pure Neumann 的核恰为常数、兼容条件、gauge 去除核；
  - 若走约化算子，证明 `A` 在适当压力范数下的 h 一致下界（不是重言式 A-范数）。
- **逼近性**：
  - RT 插值 `Π_h^RT` 的通量 L2/div 误差；
  - 压力 L2 最佳逼近/投影误差；
  - 先用 smooth u 的 `P_{r+1}` 类或 Taylor/BH 逐点界推导，显式记录正则性。
- **一致性/误差方程**：
  - 精确解满足混合弱形式（含 Dirichlet 弱项、Neumann 本质面矩）；
  - 离散误差方程及残差项；精确积分/求积误差需单独处理或假设精确积分；
  - 边界项不能只证内部面望远镜。
- **收敛根定理**：
  - 从上述实际离散定义直接推出 `L2` 压力/通量阶 `r+1`（r=1→2，r=2→3）；
  - `LinearPreserving` 不作为假设；LP 最多作为推论/诊断；
  - 所有常数 `h` 无关并逐项给出依赖。

### 4.3 `EnergyInfSup` 模板与本格式的适配性

`pf-rt-tri` 的直接形式是混合鞍点系统，包含两个空间 `Q_h`（通量）和 `U_h`（压力）。
标准混合误差分析需要两个 inf-sup 条件（或 Brezzi 条件）与各自范数；当前
`EnergyInfSup` 的单一 `a_h : V → V → ℝ`、单一范数、单一误差向量不是直接匹配。
可行策略：

- 方案 A：在 `Q_h × U_h` 上定义乘积空间/乘积范数和混合误差向量，定义包含两个方程的
  混合残差；证明实际 Brezzi 条件后，使用一个适配的混合 Strang 模板。注意误差范数
  必须与压力/通量实际范数一致，不能把 `semi` 偷换成范数。
- 方案 B：经静态凝聚消去通量，得到压力算子 `A`；先在能量/格点范数下证明 `A` 的
  h 一致等价与误差方程，再推出 L2/通量误差。**不能**通过选择 `A`-范数作为范数来
  让强制常数变成 1；必须另行证明 `A` 的定量下界。
- 现有 `EnergyInfSup` 只能作为最外层包装；A4/A5/A6 必须由实际离散证明 discharge。

---

## 5. 建议的证明顺序（最小风险路径）

### P0（第一目标）：混合 KKT 的精确代数核心

在不引入几何分析的情况下，先把格式的线性代数部分写成 Lean：

- 设 `W : Matrix (Fin nq) (Fin nq) ℝ` 对称正定（`quadPosDef`），
  `B : Matrix (Fin nq) (Fin nu) ℝ` 列满秩（`B.mulVec` 单射）；
- 证明 `A = Bᵀ W⁻¹ B` 对称正定；
- 证明 KKT 映射 `(c,u) ↦ (W c - B u, -Bᵀ c)` 核为零（因而有限维方阵可逆）；
- 之后处理 pure Neumann 的常数核与 gauge（如 `B` 的秩差 1，增加约束后同上）。

价值：这是 `pf-rt-tri` 的实际 KKT 结构（Python 与 spec 中就是这个系统），不是
“A4/A5/A6”式条件模板；但需明确 **`W` 正定和 `B` 列满秩仍未 discharge**，
它们是后续实际 RT 几何/边界工作的义务。此目标只验证代数核心与 Mathlib 接口。

### P1：参考三角形 RT_r 局部代数（先 r=1）

- 定义参考三角形 `RT_1` 的 8 维向量多项式基；
- 面矩 DOF（6）+ 内部矩 DOF（2）的 unisolvence；
- 证明 `div RT_1 = P_1`；
- 对 `Λ=I`（或常对称正定 Λ）计算/证明局部质量矩阵 `W` 对称正定；
- 用 `PkReconstruction`/Taylor 的代数模式辅助，但不假设积分恒等式。

### P2：仿射三角形网格与全局装配

- 定义网格/面/边界分区（先 C1 常系数、先 Dirichlet；再加 Neumann/mixed）；
- 定义 Piola 映射与物理局部 W、B；
- 证明形状正则条件下常数一致性；建立 KKT 及约化算子；
- 证明 Dirichlet/mixed 下 `B` 列满秩；pure Neumann 下核=常数、gauge 后满秩。

### P3：离散稳定性与逼近

- 证明 RT 插值/压力投影误差（先 smooth `P_{r+1}`/多项式复现，再 Taylor/BH 一般）；
- 证明混合 inf-sup 或约化压力算子的 h 一致下界（需要离散 Poincaré/迹界——
  当前树**没有**这些，需从几何/测度层新建）；
- 处理求积：当前 `GaussQuadrature` 只有 1D 3 点；r=2 需要更多/二维精确规则或
  采用解析多项式积分定义。

### P4：误差方程与收敛根定理

- 从弱形式推出误差方程；
- 将稳定性 + 逼近 + 一致性组合，得到 `r=1` 二阶、`r=2` 三阶的 L2 误差界
  （压力/通量分别声明范数与常数依赖）；
- 不用 LP 作为假设；不把内部面望远镜当完整边界证明；
- 与 Python `pf-rt-tri` spec 的 DOF/面矩/压力系数/边界数据逐项对照，记录 spec hash。

### P5：物理 Lean 桥与审计

- 定义与锁定 spec 完全一致的离散对象（含有限域/系数/荷载/边界）；
- `#print axioms` 仅标准三公理；无 sorry/admit/custom axiom；
- 变异测试确认关键断言可红；独立审查证明的范数、常数与边界完备性。

---

## 6. 当前明确“不应该做”的事

1. 不要把 `EnergyInfSup` 的 A4/A5/A6 直接当作 `pf-rt-tri` 已证假设，签一个条件根定理
   然后称完成；
2. 不要用 `Coercive` 的抽象范数或 `A`-范数把常数变成 1，掩盖 L2/能量范数的
   h 一致下界；
3. 不要把 `RecoverySpectralBound` 当 RT 稳定性；不要把它作为 `pf-rt-tri` 主链；
4. 不要在 `h` 依赖常数、半范数、抽象 `semi` 上“证明”收敛阶；
5. 不要把旧参数树/旧 CMath 作为当前证明依赖（已归档、不导入）。

---

## 7. 本轮结论与下一步

- 已完整阅读当前 16 模块的实际声明与假设、依赖关系和可复用边界；
- 确认当前树**没有任何具体格式的根定理或物理几何/RT 定义**；
- 找到最关键的理论接口缺口：混合鞍点稳定性与 RT 局部代数/几何/逼近/边界均需新建；
- 第一 Lean 目标定为 **P0 混合 KKT 精确代数核心**（`W` 对称 PD、`B` 列满秩 ⇒
  `A=BᵀW⁻¹B` SPD、KKT 核为零），作为实际 `pf-rt-tri` 系统的代数基础，明确其
  未 discharge 的 `W/B` 几何义务；随后 P1 参考三角形 RT_1 局部代数。
