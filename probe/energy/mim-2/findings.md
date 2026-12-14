# mim-2（SpecGram-k2）Lean 形式化验证 · findings

**候选**：mim-2（SpecGram-k2 可判定谱界 MFD Gram 能量）· **通道**：LeanVerifier
**目标文件**：`probe/energy/mim-2/probe.lean` · **构建日志**：`probe/energy/mim-2/lean-build.log`
**结论**：**proved（代数内核层，binder 显式）**——40 条定理全绿、0 `sorry`/`admit`/自定义 `axiom`、
`#print axioms` 40/40 仅 `[propext, Classical.choice, Quot.sound]`、变异测试 1/1 KILLED 指对位置。

## 0. 验证事实

| 项 | 结果 |
|---|---|
| `lake env lean probe/energy/mim-2/probe.lean` | **exit 0**（lean-build.log，0 error） |
| sorry/admit/自定义 axiom（grep 证据） | 仅文件头注释提及字样；代码区 **0**（`grep -n sorry` 命中 1 行=注释；`axiom` 声明 0） |
| `#print axioms` | 40/40 仅标准三公理（lean-build.log 尾部） |
| 变异测试 | `Eu` 常数 1/2 → 1/3 ⇒ **p1_grad_E 精确变红**（probe.lean:726，证明体上下文可辨）；恢复后 exit 0（mutation-test.log） |
| 失败记录 | `proof_attempts.local.jsonl` 6 行（全 C 类工程，均 superseded；未动 research/lean/proof_attempts.jsonl） |

## 1. 契约实例化（面基未知，mim-1 探针同口径）

u = 全局面基矩（Face × Fin 2）；z = G_h u = 逐胞 gather（`zOf`，ε 定向在通量/胞残差层）；
φ = A_K z_K（显式收缩式 `phi`）；r = G_h^T φ（`p1_fhat_eq_GhT_phi`）；
**F̂（显式构造）**= 单值界面通量 = 两侧局部共轭的链式合成 `Σ_{K∋σ}φ_{K,σ,j}`（`fhat`），
其 = ∇_u E 由一阶变分证明（`p1_grad_E`，非「F=∂E/∂u」记号）；**胞残差 rCell = D_h^T F̂**。
**如实记录**：逐胞共轭 φ_{K,σ}、φ_{L,σ} 一般不相等（两个局部能量的导数）；「单值」的严格形态是
链式合成 F̂；若把「单值」读成逐胞共轭相等，恒等式级为假（wg-stab 死因同型，spec conservation
省略的两步构造已在探针内显式化——任务书：链式法则本身不给出这个分解）。

## 2. 定理清单（按 P1–P4）

### P1 incidence 分解（结构恒等式）
| 定理 | 内容 | 状态 |
|---|---|---|
| `p1_rCell_eq_DhT_fhat` | **r = D_h^T F̂**：胞残差 = incidence 矩阵（Dm）作用于显式构造的单值面通量 | **proved**（无条件） |
| `p1_fhat_eq_GhT_phi` | r = G_h^T φ 链式法则层（gather 关联 Ghm 转置收缩） | **proved**（无条件） |
| `p1_fhat_local` | 面局部单值：F̂ 只依赖各面基矩值（stencil 局部性，每 (σ,j) 一个数） | **proved**（无条件） |
| `p1_grad_E` + `p1_grad_unique` | F̂ = ∇_u E（一阶变分 + 梯度唯一；对称即势） | **binder** hsym（A_K 对称） |
| `p1_two_end_antisym` | 两端反号：同一数 F̂_σ 两端共享、贡献互反（恒等式级、全自由度） | **binder** hface（ε 两胞反号） |
| `p1_boundary_single_sided` | 边界面单侧项：单侧面只进一胞 | **proved**（hypothesis 形） |
| `p1_conservation` / `p1_telescope_closed` | 望远镜 Σ_K rCell = Σ_σ(列和)F̂；闭网格 = 0 | **proved**（无条件） |
| `DT_dot_eq`、`sum_eps_interior`、`nonzero_at_most_two` | 伴随恒等式、内部面列和 0、面至多两胞 | **proved / binder**（hshape/hface） |

### P2 核刻画（binder 显式）
| 定理 | 内容 | 状态 |
|---|---|---|
| `p2_kerAτ_eq_const_local` / `p2_kerA_eq_const_local` | **ker A_K(τ) = Z_K ∩ C_K = span{U(1)}，dim = 1**（Z∩C 交论证；τ > 0） | **binder**（hW/hMomInj/hM1/hP/hPk/hL/hτ） |
| `p2_kerA_tau_invariant` | τ > 0 只改补空间强度、不改核 | **binder**（同上） |
| `p2_kerA_eq_kerG` | 契约形 **ker A_h = ker G_h** | **binder** hpd（局部块 PosDef） |
| `p2_kerGh_zero_of_zero` | gather 满覆盖 ⇒ ker G_h = 0 侧 | **binder** hcov |
| `p2_cell_ker_global` | A_h u = 0 ⇒ 逐胞 z_K ∈ span{U(1)} | **binder** hAk |
| `p2_const_in_kerA` | 常数迹在核中（反向包含） | **binder** hAk/hMom0 |
| `p2_kerA_eq_const` | **ker A_h = span{常数迹}**（周期/Neumann = PSD + 常数核；零均值商空间才写 SPD） | **binder** hAk/hMom0/**hprop**（网格连通传播） |
| `p2_A_psd`、`p2_quad_zero`、`p2_kerN_eq_kerG`、`p2_kerS0_eq_C`、`p2_kerSTau_eq_C` | PSD、零二次型⇒核、ker N=ker G、**ker S_0 = C_K 精确** | **proved/binder**（Gram 正定 binder） |

注：hprop（逐胞常数迹 ⇒ 全局常数）为显式 binder——网格连通传播的几何内容，严格弱于结论；
均匀稳定**未拿裸欧氏 λ_min 顶替**（P4 的广义 Rayleigh 口径见证 `p4_certified_gen_eigen_lo/hi`）。

### P3 复现
| 定理 | 内容 | 状态 |
|---|---|---|
| `p3_ls_exact` / `p3_reproduction_residual` | LS 复现 R·Mom = 1（多项式零残差，Gm ≻ 0 由 W ≻ 0 + unisolvency） | **binder**（hW/hMomInj） |
| `p3_grad_exact` | **G·Mom = gradD**（G_K 对 P₂(K) 精确） | **binder**（同上） |
| `p3_S0_annihilates` | **S_τ 湮灭 C_K**（Π v = 0 ⇒ S_0 v = 0） | **proved**（无条件，Gram 形给的） |
| `p3_AK_eq_NK_on_CK` | 稳定项不扰动 P₂ 数据：A_K(τ)v = N_K v on C_K | **proved** |
| `p3_flux_quadratic` | P₂ 迹矩提升 + G_K 精确 ⇒ A_K(τ)qLift = GᵀM₁∇q（通量二次精确） | **binder** hexact/hq |

### P4（mim-2 区分点：可判定谱界 + argmax-τ）
| 定理/定义 | 内容 | 状态 |
|---|---|---|
| `certBand` | 谱界证书：Pᵀ(A − σ_*M)P ≻ 0 ∧ Pᵀ(σ^*M − A)P ≻ 0（1^⊥ 基 P；ℚ 上 LDLᵀ 可判） | 定义（R2 形状） |
| `R2` | σ_* = 1/10、σ^* = 10 显式有理常数，对 Suite 一致（红灯陈述） | 定义；Suite 逐胞判定 = 数值通道（域外） |
| `Tspec` | τ 网格 {2^j : j = −10..10}（有理） | 定义 |
| `IsTauChoice` | argmax-certified-σ_*、平手取小 | 定义 |
| `p4_tau_choice_unique` / `_exists` / `p4_rule_total` / `p4_tie_break_smallest` | 规则全函数、唯一、确定、平手取小 | **proved** |
| `p4_certified_gen_eigen_lo/hi` | 证书 ⇒ 广义特征值/Rayleigh 口径界（禁裸 λ_min） | **proved** |
| 零人工参数 | 规则输出只依赖 (T, score, 证书)，无连续旋钮 | proved（确定性 = 唯一性） |

## 3. binder 账本（binder = 条件定理，不当无条件 pass）

`Loc` 结构：hW（LS 权 Gram ≻ 0）· hMomInj（unisolvency）· hM1（P₁² Gram ≻ 0）·
hP/hPk（Π 幂等 + ker Π = C_K = im Mom 精确）· hL（M_K Gram ≻ 0）· hτ（0 < τ）。
定理级：hsym · hshape/hface（ε 形状/两胞反号）· hpd · hAk · hMom0 · hcov · **hprop**（连通传播）·
hexact/hq。均为网格/几何/格式定义级要求（spec：伴随恒等式「写进格式定义」），严格弱于结论。

## 4. 域外（如实声明，不当 pass）

- **R2 Suite 数值红灯**（逐胞腔 certified 判定、畸变 δ 族均匀性）——ℚ 精确判定在数值通道；
  Lean 侧持 certBand/R2 形状与 τ 规则（可判定 LDLᵀ 的分母膨胀可行性属 E 级）。
- h 一致广义特征值下界（均匀稳定本体）；k>2 升阶；Schur 凝聚核（spec 明示可选）。
- 逐胞共轭相等（φ_{K,σ} = φ_{L,σ}）不主张——恒等式级为假（wg-stab 型），P1 的单值口径是链式合成 F̂。

## 5. 经验（写入 proof_attempts.local.jsonl，6 行 C 类）

1. `/-- -/` 不能放在 `variable` 前（解析报 expected 'lemma'）。
2. section variable 只按**语句**进签名——证明体引用即 Unknown identifier；重假设打包成 `Loc` 结构。
3. #34 实例遮蔽复现：库 `mulVec_mulVec` 永不匹配 def 体里的 `*`——逐项 rfl 引理 + 自证 `expand_mulVec`。
4. `isUnit_iff_isUnit_det` 在 root；带 `.mp` 的点号名整体解析——用 `Iff.mp (...)` 显式。
5. `rw [Finset.sum_comm]` 全量替换会打到两侧/嵌套和——显式 step 等式 + 单侧 rw。
6. argmax 存在性见证取 `(T.image score).max'`（分值极值），不是 `T.max'`（值极值）。
