# divmatch-rt — Lean 形式化验证 findings（P1–P4）

**候选**：div 匹配 RT 互补能量（乘子空间 $Q_K=\operatorname{div}(RT_r(K))$）——
mimetic-flux 1/12 死因修复版。
**裁决**：**proved**（代数内核层全部闭合；d 维 RT 单元理论缺口 = D 类，如实标注不计入本探针义务）。
**验证命令**：`lake env lean probe/energy/divmatch-rt/probe.lean` → **exit 0**（输出落盘 `lean-output.txt`）。
零 sorry/admit/axiom；26 条 `#print axioms` 全部仅 `[propext, Classical.choice, Quot.sound]`。

## 形式化模型（诚实边界）

r=1 规范形（死因回归配置 RT₁/P₁，矩空间 `Fin 2`）：面矩行 (σ,i) = 矩跳跃 `u_{L,i} − u_{R,i}`
（div 匹配：两矩都可见）+ 气泡行 (K) = 线性矩 `u_{K,1}`（常数模正交补探测）；
对照行集 `B0` = mimetic-flux 的 χ=1 均值跳跃行。抽象跳跃/气泡模型 **不是** RT 单元理论的
形式化——实际 RT 空间上的 `div RT_r = Q_K`、`∇P_{r+1} ⊂ RT_r`、h 一致 λ₂ 界（M2）为 **D 类缺口**（继承
mimetic-flux verdict），本探针证的是这些事实的代数内核。数学论证先行，已补写入
`spec.md` §mathSketch 补全（含 P2『ker A = 常数』的边界行读法修正）。

## P1 能量梯度 = 单值面通量 + 两胞反对称（全部 proved）

| 定理 | 内容 |
|---|---|
| `Topo.p1_two_cell_antisym` / `p1_face_balance` | `F̂^i_{K,σ} + F̂^i_{L,σ} = 0` 恒等（共享面自由度 + n_K=−n_L；任意状态，非仅解上） |
| `Topo.p1_hessian_symm` / `energy_cross` | `A = BᵀW⁻¹B` 对称 = Hessian 恒等式 |
| `Topo.p1_energy_gradient_face_flux` | `Au − f` 逐胞 = 面矩通量定向和（+气泡矩）——能量梯度的面分量即面自由度本身 |
| `Topo.p1_first_variation` | `Ê(u+v)−Ê(u) = (Au−f)ᵀv + ½vᵀAv` ⇒ ∂Ê/∂u = Au = Bᵀq |
| `Topo.p1_conservation_chi1` | χ=1 行 = 守恒 `Σ_σ ±q_σ^0 = (f,1)_K`（硬约束，机器精度恒等） |
| `Topo.p1_divmatch_row` | j=1 行 = div 匹配新增行（mimetic-flux 缺失项） |
| `Topo.p1_kkt_iff` | KKT 等价刻画 `(Wq=Bu ∧ Bᵀq=f) ↔ (q=W⁻¹Bu ∧ Au=f)` |

## P2 核刻画 / 条件正定（全部 proved；binder = W.PosDef + 网格连通 + 非空，无结论当假设）

| 定理 | 内容 |
|---|---|
| `Topo.p2_energy_formula` / `p2_energy_eq_primal` | `uᵀAu = (Bu)ᵀW⁻¹(Bu) = qᵀWq`（Legendre 恒等式） |
| `Topo.p2_kerA_eq_kerB` | `Au=0 ↔ Bu=0`（无条件代数层；W SPD） |
| `Topo.p2_kerB_eq_constMode` | **核刻画**：`Bu=0 ↔ 常数模`（面行+分离 ⇒ 全场同矩；气泡行 ⇒ 线性矩 0） |
| `Topo.p2_conditional_posdef` | `0 < uᵀAu ↔ u 非常数模`；无稳定项、无罚参数 |
| `Topo.p2_boundary_spd` | Dirichlet 面矩代入（单侧边界行）⇒ `ker = 0` ⇒ A SPD |
| `p2_unmatched_spurious`（对照） | 行集只有 χ=1 时全场 e₁ 模是**非常数核模**（`ker ⊋ 常数模`）——核侧死因，div 匹配正是核声称的来源 |

**spec 阅读修正（已写入 spec 补全）**：『ker A = 常数』须在「内面行成对相消（跳跃形式）+
气泡行 + 纯 Neumann（边界面矩固定）」读法下成立；Dirichlet 面矩代入激活单侧边界行 ⇒ SPD。
纯代数 `ker A = ker B` 无条件成立。语句未作假设洗白：连通性/非空/SPD 均为显式 binder。

## P3 多项式复现（proved；d 维 RT 度数包含 = D 类缺口）

| 定理 | 内容 |
|---|---|
| `p3_projection_reproduction` | `(Π_P u, χ) = (u, χ)`（Mathlib 正交投影矩复现） |
| `p3_defect_orthogonal` | `(u − Π_P u, χ) = 0`——复现缺陷由 L² 正交精确归零 |
| `p3_reproduction_family` | 测试族逐分量矩复现 ⇒ 离散方程残差 = 0 |
| `p3_exact_pairing` | 死因回归精确值 `∫₀¹ x(x−1/2) = 1/12` |
| `p3_p0_pairing` | P₀ 乘子 `(Π₀u, χ₀) = ∫₀¹ (1/2)(x−1/2) = 0` |
| `p3_death_defect` | 缺陷 `(u−Π₀u, χ₀) = ∫₀¹ (x−1/2)² = 1/12`（**恰 1/12**，falsifiable #1 判决点） |
| `p3_p1_defect_zero` | Π₁u = u ⇒ 缺陷 = 0（**修复验证：死因判决回归通过**） |
| `p3_death_defect_eq` | 缺陷 = 精确 − P₀ = 1/12 − 0（双路核对，精确 ℚ 恒等式） |
| `p3_flux_degree` | `∇P_{r+1} ⊂ RT_r` 的 1D 影子（d 维版 D 类） |

## P4 无手调参数（proved）

- `Topo.p4_parameter_free_conservation`：守恒恒等式对任意拓扑/任意 q 成立，陈述零可调常数。
- `p4_solution_determinacy`：KKT 解由 (W,B,f) 唯一决定（通量唯一、压强模常数模唯一）。

## 变异测试（规则 8，两次均 KILLED 且指对位置）

| 变异 | 结果 | 变红位置 |
|---|---|---|
| `Topo.sign` 常数 −1 → −2 | KILLED | `sign_right`（常数消费点）+ 连锁 `sum_sign_mul`（`mutation1-sign.txt`） |
| `p3_death_defect` 常数 1/12 → 1/13 | KILLED | `p3_death_defect` 本体（norm_num 导 False）+ 连锁 `p3_death_defect_eq`（`mutation2-constant.txt`） |

## 失败分类备忘（规则 3）

- **D 类（缺库引理，如实标注，不阻塞本探针）**：d 维 RT 单元理论（`div RT_r = Q_K` 的
  拓扑化、`∇P_{r+1} ⊂ RT_r`）；h 一致 λ₂ 界（雾区 M2，binder 入假设账本，禁止 h 依赖常数洗白）；
  变系数 Λ（M3）、求积阶（M4）、一般多边形（M1）均在探针外。
- **C 类（本轮工程，已闭环）**：Lean 4 绑定变量 ite 的 rw 匹配、`sum_eq_single` 侧条件绑定数、
  `fin_cases` 字面量错位、字段语法 `t.w_isUnit`（t 未入参）、`inner ℝ` 显式标量、
  intervalIntegral 分拆须先造同形 have——已记入 `research/lean/proof_attempts.jsonl`。
- **A 类**：无。候选 P1–P4 的代数内核未发现反例；『ker A = 常数』字面表述需边界行读法
  （已补入 spec），其余按 spec 逐字验证成立。

## 文件清单

- `probe.lean` — 定理与证明（26 条 #print axioms 全绿）
- `lean-output.txt` — 最终 `lake env lean` 输出（exit 0）
- `mutation1-sign.txt` / `mutation2-constant.txt` — 变异测试红灯证据
- `../divmatch-rt/spec.md` — 候选规格（mathSketch 补全节为本轮新增）
