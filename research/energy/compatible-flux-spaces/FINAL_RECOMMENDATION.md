# FINAL RECOMMENDATION — compatible local flux spaces

日期：2026-12-16（Asia/Shanghai）  
范围：`research/energy/compatible-flux-spaces/README.md` 定义的七项交付的最终裁决。
本文只做研究裁决；**不修改现有实现、不宣称任何新格式已完成或满足完整项目目标**。

---

## 0. 直接回答研究问题

> **能否构造一个“极小、适用于多边形、边界法向矩可独立表示、散度与标量空间兼容、
> 离散能量稳定 SPD”的高阶 FVM 局部通量空间？**

**部分肯定，但不是一个已经闭合的高阶 SPD FVM：**

1. **抽象离散空间层面：存在**一个达到维数下界的相容通量空间
   \[
   d_{\min}=n_e(r+1)+n_r-1,\qquad
   X_{\min}=\{(b,f):\ \langle f,1\rangle_K=\langle b,1\rangle_{\partial K}\}.
   \]
   它的边界矩映射和散度映射可满射，见
   [`02_candidate_space_constructions.md`](02_candidate_space_constructions.md) §5.1–5.2。
2. **但“极小空间 + 唯一 canonical 能量 + 强 `H(div)` 多项式实现”不能同时自动得到。**
   `X_min` 上满足局部一致性的 SPD 能量不唯一；MFD 的 `μ_E` 家族给出精确非唯一证据。
   要成为确定的无调优格式，必须额外锁定一个规则（如 `μ_E=tr(M_0)` 或另一个
   闭式几何/材料规则）并证明网格无关稳定谱界。
3. **因此当前没有一个候选同时满足**：任意凸多边形、最小/固定维数、边界矩独立满秩、
   内部 flux DOF、div 兼容、局部/全局 SPD、P1 声明的局部守恒、P2 稳定、P3 收敛阶、
   P4 零调优参数、B 全边界和 L 物理 Lean 桥。

这不是单个“多项式次数不够”的结论；而是**局部空间、边界矩、内部矩、离散散度和
能量度量之间的兼容性缺口**。

---

## 1. 关键数学结论（按证据分级）

以下精确结果来自 `01`–`06` 与对应 artifacts；详细矩阵/证书与可复跑命令在各文件
及 `01_artifacts/`、`02_artifacts/`、`03_artifacts/`、`05_artifacts/`。

### 1.1 经典 RT 空间不是任意多边形的答案（E0 obstruction）

对 `V_r(K)=(P_r)^2+xH_r`，`dim V_r=(r+1)(r+3)`，每条边取 `deg≤r`
法向矩共 `n_e(r+1)` 个。精确有理秩结果（01/05 独立复现）：

| cell | order | boundary moments | dim V_r | exact boundary rank | cokernel |
|---|---:|---:|---:|---:|---:|
| pentagon | 1 | 10 | 8 | 8 | 2 |
| hexagon | 1 | 12 | 8 | 8 | 4 |
| hexagon | 2 | 18 | 15 | 15 | 3 |
| pentagon | 2 | 15 | 15 | 15 | 0 |

- 对严格凸 `n_e` 边形，测试范围内 `rank T_r = min(dim V_r, n_e(r+1))`，
  `rank div = dim P_r`；障碍是**边界矩满射容量**，不是 `div` 像。
- 五边形 `r=1` 是**单射但不满射**（`ker=0, coker=2`）；把“满射必要条件”写成
  “单射条件”是错误表述，已在 `01_local_space_audit.md` 记录。
- `dim` 比较只是必要条件，秩才是判定；`n_e≤r+3` 是满射必要维数条件，
  不能自动当作充分性。
- 严格凸假设不可省：共线切边三角形反例使面矩秩从 8 降到 6。

### 1.2 富集 RT 不是“调高次数就解决”

- **moment-only** 富集 `W_m={v∈(P_m)^2: div v∈P_r}` 可修复部分容量
  （五边形 `r=1`、`(P_2)^2` 面矩秩 10/10），但它是**moment-only**，
  不是强 `H(div)` 有限元；且次数下界随 `n_e` 增长，不能对任意多边形用固定 `r`。
- **strict `H(div)`（trace 次数≤r 且 div∈P_r）**：五边形 `r=1` 在 `m=2..6`
  面矩秩始终为 8；六边形 `r=1` 在 `m=2..7` 始终为 9；继续加维落入零迹/零散度
  bubble。测试范围内固定 `r` 无法靠提高 `m` 修复边界矩容量（有限范围 E0；
  全 `m` 一般定理仍开放）。
- 五边形 `r=2,m=3` 还有“维数够但合并秩不够”的例子（`rank(F,D)=19<20`），
  再次说明维数比较不够。

### 1.3 MFD-inspired 空间：多边形局部代数可行，但 P4 未闭合

- 对任意凸 `n_e` 边形，MFD 的 DOF 布局（边矩 + 胞 flux 矩）有
  \[
  \dim X_E=n_e(r+2)+n_r-1,
  \]
  不受 `n_e≤r+3` 限制；五/六边形 `r=1` 精确构造通过
  `dim X=17/20`、`rank DIV=3`、`N^TR` SPD 等检查。
- 但局部度量
  \[
  M_E=M_0+\mu_E(I-\cdots)
  \]
  含自由标量 `μ_E`。精确有理实验显示 `μ=tr(M_0)` 与 `μ=2tr(M_0)`
  都 SPD、都满足局部一致性 `M N=R`，但矩阵不同。
- 因此：
  - MFD 不是现成的“无参数答案”；
  - `μ=tr(M_0)` 可以作为**新锁定的闭式规则**，但必须另证网格无关
    `(S1)` 双边界/一致性谱界，并证明该规则下的全局 inf-sup；
  - 未锁规则前只能给出条件于 `(S1)` 的最弱代数结论，不能宣称 P2/P3/P4 或收敛。
- 原始文献只覆盖 Dirichlet；Neumann/mixed、兼容条件、gauge 和完整静态凝聚
  是本项目仍需新定义/新证明的义务。

### 1.4 Hybrid/HHO：不是 genuine FVM，且严格 P1 未过

- 标准 HHO 的 face 未知量是单值 trace，不是有向面差；通量单值/局部守恒只在
  离散解处成立。既有两胞 E0 patch 的 `e[0]` witness 给出 `(6,0)` vs `(0,0)`，
  不满足离解单值通量 P1。
- 强 Dirichlet 下局部稳定化公式族可锁定为无自由数值（但公式非唯一）；
  弱 Dirichlet 的 `ζ` 是自由罚参数，违反 P4；文献只有齐次 Dirichlet，
  mixed/Neumann/gauge 需新设计。
- 因此它只能作为 hybrid/primal 候选或对照，不能作为当前 genuine FVM 目标的答案。

### 1.5 Custom energy-compatible：最小维数可构造，但能量不唯一

- 抽象下界：若 `T:V→B_r` 满射、散度 `D` 满足 `D(ker T)=Q_r^0`，则
  `dim V≥d_min`。`X_min` 达到下界（E2）。
- 但 `X_min` 上任何 SPD 矩阵都可作为局部能量；局部一致性只固定
  `M N=R` 的 `span(N)` 部分，不唯一确定能量。MFD 的 `μ` 家族即精确证据。
- 物理 Gram `W_K=∫Λ^{-1}φ_i·φ_j` 在选定独立多项式子空间上是无参数 SPD，
  但：
  1. 子空间选择本身需锁定（非 canonical）；
  2. 该实现不是强 `H(div)` 全局协调；
  3. 全局稳定性/边界/gauge 未证。
- 早期的 incidence-coupled face-difference Gram 仍有 1D `W[m2,m2]=0`、
  2D `rank 39/40`/Farkas 不一致的 E0 障碍；最弱仅条件代数定理。

---

## 2. 横向裁决

| Criterion | Classic RT | Enriched RT | MFD-inspired | Hybrid/HHO | Custom energy-compatible |
|---|---|---|---|---|---|
| Boundary trace capacity | **Fails** on tested polygons (`n_e>r+3`) | Moment-only can fix; strict H(div) fixed trace saturates | **Works** on arbitrary convex polygons (local) | Solution-level only; strict P1 fails | Abstract `X_min` works; polynomial H(div) open |
| Interior DOFs | Nonzero only when feasible; pentagon r=2 zero | Can be designed; not automatic | Yes (cell flux moments) | Yes (cell/face traces) | Abstract yes; canonical polynomial realization open |
| Local unisolvence | Fails when rank deficit | Needs rank+D matrix proof | Local DOF/div algebra closed | Local trace space defined | `X_min` abstract unisolvent; energy underdetermined |
| Divergence compatibility | Fails capacity, `div` image often full | Wait for joint rank; moment-only not H(div) | **Yes** by construction | Yes (weak) | Abstract yes by construction |
| Local energy SPD | Not enough local DOFs on polygons | Only after locking subspace + Gram | SPD possible for all `μ>0` under `N^TR` SPD; not unique | PSD on raw space; quotient SPD; depends on stabilization | SPD possible; **not unique** |
| Global SPD | Conditional on actual W/B and boundary | Open | Open: needs uniform (S1), boundary/gauge | Strong Dirichlet conditioned; mixed/Neumann open | Open; needs canonical energy |
| High-order consistency | Standard RT theory only when capacity holds | Need new consistency/approximation | Standard MFD theory literature; not repo theorem | Literature Dirichlet; strict P1 obstruction | Only after energy/lifting and approximation fixed |
| Polygon flexibility | Limited by `n_e≤r+3` | Degree grows with `n_e` (moment-only) | **High** | High, but hybrid classification | High abstractly, implementation open |
| DOF efficiency | Fails strict convex multi-edge capacity | Depends on enrichment; often higher dim | Moderate (`n_e(r+2)+n_r-1`) | Face+cell traces; comparable | Theoretical minimum `d_min` (no extra face moments) |
| P4 zero-tuning | No parameter but fails capacity | Subspace choice risk | **Free `μ_E` until locked** | Stabilization family; boundary `ζ` risk | Energy nonunique; rules need lock |
| Lean formalizability | P0/P1a/P1b exist; actual integrals open | Requires rank/enrichment definitions | MFD moments + μ algebra formalizable | Larger trace/stabilization hierarchy | Abstract X_min small; physical realization larger |
| Implementation complexity | Existing tri/quad but not general polygon | New degree/subspace choices | Concrete finite-dimensional DOF layout | More unknowns; stabilization/boundary | Minimal space simple abstractly; polynomial reconstruction complex |

**裁决：**

- **不能推荐经典 RT、固定次数 strict H(div) enrichment 或标准 HHO**作为一般多边形
  项目的首选答案；它们分别有已证容量/满秩障碍或严格 P1 失败。
- **最有希望的下一步不是继续寻找“自然出现”的唯一空间，而是锁定一个可证、可实现的
  canonical 规则**：
  1. 以 MFD-inspired 的边矩 + 胞 flux 矩 DOF 布局为最具体、已验证局部代数的实现；
  2. 或从抽象 `X_min` 出发，但必须额外锁定一个几何/材料闭式规则来唯一化能量；
  3. 不能把“存在很多 SPD 度量”隐去，也不能把 `μ=tr(M_0)` 等规则当成无证明的免费参数。

---

## 3. 推荐的最小可行实现（MVI）

**推荐方向：锁定规则的 MFD-inspired 最小多边形候选（r=1 先导），以精确 2-cell
多边形 patch 为第一实现对象。**

理由：

- 它是目前唯一在任意凸 `n_e` 边形上局部 DOF/边界矩/散度/一致性代数均已精确闭合的
  路线；
- 比 enriched RT 更不依赖随 `n_e` 增大的多项式次数；
- 比 HHO 更接近“通量空间 + 能量 + 局部守恒”的项目目标；
- 比抽象 `X_min` 更容易落到有限的精确矩阵和 Lean Stage 1。

但是，**在下列三项完成前不得把它称为一个完成的高阶 SPD FVM**：

1. **锁定能量规则**：明确写出 `μ_E` 的闭式规则（候选：`μ_E=tr(M_0)`），
   或改用另一个有闭式定义的 canonical lifting/metric；规则必须写入 spec，
   且 P4 registry 中不再出现自由标量。若无法证明该规则稳定，应保持条件候选，
   不能宣称通过 P2/P4。
2. **证明局部/全局稳定性**：给出网格形状正则下的 `(S1)` 双侧谱界、全局
   inf-sup/核刻画；不能用数值特征值作为 SPD 证明。
3. **闭合边界与离散桥**：先做 Dirichlet/纯 Neumann 的精确 2-cell patch，
   再加入 nonhomogeneous Neumann、mixed、compatibility 与 gauge；所有定义必须与
   Python/Lean 的 spec 一致。

### 为什么不是抽象 `X_min`、不是 enriched RT、不是 HHO？

- `X_min` 是重要的下界和理论参照，但它本身不唯一决定能量；没有 canonical
  energy/lifting 就不能定义为确定的格式。它的价值是防止把非最小结构误认为必要。
- enriched RT 的 moment-only 变体可以容量满秩，但牺牲了强 `H(div)` 协调并需要随
  `n_e` 增大的次数；strict H(div) 版本在测试范围内又不恢复面矩容量。
- HHO 是 hybrid/primal，强 Dirichlet 之外边界未闭合，且严格离解 P1 已有反例；
  它不是当前项目 genuine FVM 合同的直接解。

---

## 4. 关键限制与诚实边界

- 当前所有候选均**没有 scheme-level E2/E3 收敛定理**；本目录新增的主要是 E0
  精确秩/SPD 证书、抽象 E2 代数结论和条件证明路线；不得把数值观测/局部代数
  当成全局收敛定理。
- `pf-rt-tri`/`pf-rt-quad` 的 E0/E1 数值证据仍有效，但分别只限仿射三角形和
  直线边凸四边形；它们不是一般多边形定理，也不自动继承 MFD/顶点型结论。
- MFD 的 `μ` 锁定规则即使选定，仍需新的 `(S1)`/全局稳定性证明；文献
  Dirichlet 定理不是本仓库定理。
- 富集 RT 的 `W_m` 只在有限测试范围展示 rank 可行；全 `m`/一般多边形定理、
  强 `H(div)` 实现、全局稳定性和 P4 都未闭合。
- 顶点型/对偶胞/凸包局部 patch 是允许的替代方向，但不在本次六份报告的核心
  结论中；若要采用，需作为新的候选重新定义局部 flux/边界/能量并做同样的
  秩、SPD、边界和 Lean 审计。
- 所有数值特征值仅作诊断；精确 SPD 需要 Sylvester/LDL/显式 Gram 证书或解析证明。

---

## 5. 下一步三个具体任务

### Task 1（最高优先）：锁定 `cfs-mfd-r1` 规格并做 2-cell 精确 patch

- 规格：`research/energy/candidates/cfs-mfd-r1/spec.md`（新候选，先不修改
  `pf-rt-tri/quad`）；锁定：
  - 边矩阶数 `r+1`（即 `r+2` 个/边）与胞 flux 矩；
  - `μ_E` 的闭式规则（建议先比较 `tr(M_0)`、几何 trace/median 等可闭式定义的规则，
    但只允许在 spec 中固定一个）；
  - 压力 `P_r` 矩/系数、div、Dirichlet/Neumann/mixed、pure-Neumann compatibility/gauge；
  - 参数 registry 中不允许自由标量。
- 第一实验：两个有理凸多边形（如五边形+四边形）的精确 patch：
  - boundary trace rank、interior kernel、full DOF rank、DIV rank；
  - exact local W/M SPD certificate（有理 Sylvester/LDL）；
  - `μ` 规则 vs 另一规则解差异（证明必须锁定）；
  - 最小 Dirichlet/Neumann/mixed/pure-Neumann 组装与 gauge。
- 退出条件：E0 精确证书或明确 blocker；不得只用浮点特征值。

### Task 2（与 Task 1 并行，理论）：证明/寻找 canonical energy 的网格无关稳定性

- 对候选锁定规则证明局部 `(S1)` 双侧谱界：
  \[
  c\|v\|^2\le v^TM(\mu)v\le C\|v\|^2
  \]
  在形状正则凸多边形族上与 `h` 无关；
- 证明 `B`/约化 Schur 的 inf-sup、常数核与 gauge 增广非奇异；
- 若 `μ=tr(M_0)` 不能给出统一界，记录精确反例/最小失败 patch，并转向另一个
  canonical lifting/metric；不要把失败规则调参修补。

### Task 3（实现前必须准备）：Lean Stage 1 精确证书与边界/收敛桥

- 先用精确有理矩阵形式化：
  - MFD/最小空间的 DOF、DIV、N、R、`M(μ)` 和 `μ` 非唯一性的 E0 证书；
  - 目标候选在 2-cell patch 上的局部 W SPD证书；
  - gauge/边界闭合的有限维代数；
- 再按 `06_lean_formalization_plan.md` 的 M1–M9 推进真实积分泛函、Piola/几何桥、
  全局核、稳定性与收敛；不把 LP 当根定理假设，不引入未 discharge binder。

---

## 6. 证据入口

- [`01_local_space_audit.md`](01_local_space_audit.md)
- [`02_candidate_space_constructions.md`](02_candidate_space_constructions.md)
- [`03_energy_spd_analysis.md`](03_energy_spd_analysis.md)
- [`04_convergence_proof_strategy.md`](04_convergence_proof_strategy.md)
- [`05_numerical_validation.md`](05_numerical_validation.md)
- [`06_lean_formalization_plan.md`](06_lean_formalization_plan.md)

**最终结论（简版）：** 极小抽象兼容空间存在，MFD 是最具体的局部多边形候选；
但当前没有满足全部项目目标的纯参数自由高阶 SPD FVM。下一步应锁定一个 MFD
闭式能量规则（或同等 canonical custom rule），先过 2-cell 精确 patch 和统一
谱界，再做边界/装配/收敛证明；在此之前不应修改现有实现或宣称新格式完成。
