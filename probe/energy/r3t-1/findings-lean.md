# r3t-1 Lean 形式化验证 findings（probe/energy/r3t-1/probe.lean）

> **契约审计更正（2026-12-15）**：旧解释容易把凝聚梯度 `A u=Bᵀq` 说成“面通量等于能量梯度”。该定理只证明胞残差可写成面矩通量的定向散度；它不证明物理面通量是对面差变量求能量导数。Lean 定理陈述及历史编译证据未改。

> 候选规格 `spec.md`（= research/energy/candidates/r3t-1/spec.md 拷贝）。
> 契约口径：**z = G_h u · φ = ∂E/∂z = Wz · r = G_hᵀφ · P1 = r = D_hᵀF̂**（F̂ = −φ）。
> **E := ½zᵀWz**（½ 口径钉死进定理陈述，`p1_grad_E_half` 钉链式法则、`p1_grad_E_full` 钉 M7 锚）。
> 禁用口径「F=∂E/∂u」全文未出现 ✓。

## 0. 验证证据（硬性要求逐条）

| 项 | 证据 |
|---|---|
| `lake env lean probe/energy/r3t-1/probe.lean` | **EXIT=0**（3 轮修错：round1 11 错 → round2 2 错 → round3 全绿），`lean-build.log` |
| 0 sorry/admit/自定义 axiom | `grep -nE '\bsorry\b|\badmit\b|^\s*axiom\b' probe.lean` 无命中 |
| #print axioms 仅标准三项 | 43 条定理全部 `[propext, Classical.choice, Quot.sound]`（lean-build.log 逐条） |
| 变异测试 | **KILLED ✓**：M-D2 = eWinJ 的 `(h²/3)`→`(h²/4)`，`p1b_d2_boundary_half` / `p1_interior_pair_half` / `eWinJ_eq_recon` 全红（残余 goal 180↔192 系数失配，指对位置 = 横质量 1/3 定标）；`mutation-test.log` |
| 失败记录 | `proof_attempts.local.jsonl`（7 行，schema 同 research/lean/README.md；**未写** research/lean/proof_attempts.jsonl，由 Judge 聚合） |
| mathSketch 先行 | `proof-sketch.md`（D2 半权重闭式先在纸上推导并与 anq-1 findings §4.2 oracle 逐字核对后才动手） |

## 1. P1：r = D_hᵀ F̂ incidence 分解（结构恒等式）——闭合 ✓

| 定理 | 内容 | 状态 |
|---|---|---|
| `p1_Gh_eq_neg_Dh` / `p1_z_eq_Gh_mulVec` | G_h = −D_h 逐字；z = G_h u | proved |
| **`p1_grad_E_half`** | E=½zᵀWz、W 对称 ⇒ E(z+tv)=E(z)+t(Wz)·v+½t²(v·Wv) ⇒ **φ=∂E/∂z=Wz** | **binder（W.IsSymm）** |
| `p1_grad_E_full` / `p1_half_convention` | M7 锚：全量口径梯度=2Wz、E'=2E（F̂=−2p′ 判红口径） | binder / proved |
| `p1_r_eq_DhT_fhat` | **r = D_hᵀ F̂**（F̂=−φ） | proved |
| `p1_phi_blocks` | 混合块读出 φ^x = W^{xx}z^x + W^{xy}z^y | proved |
| `p1_two_end_antisym` | 面局部单值 + 两端反号（恒等式级，与 W 块结构无关） | proved |
| `p1_cell_balance` / `p1_sum_zero` | 逐胞通量差形式；1ᵀr=0 | proved |
| `p1b_boundary_row_zero/last/single` + `p1b_load_split` | **边界面单侧项**（1D 开链影子）；ĝ 进荷载侧 r = Au − GᵀWĝ | proved |

## 2. D2 边界半权重机制（r3t-1 主战场，新证）——闭合 ✓

| 定理 | 内容 | 状态 |
|---|---|---|
| `eWinJ` / `eWinJ_eq_recon` | 跳变量逐胞能量 ½h[a₁²+(h²/3)a₂²]，与 recon1d 的 (a₁,a₂) 逐字对接 | proved |
| **`p1b_d2_boundary_half`** | 边界槽单侧共轭 = **½(a₁ − a₂h/3)**（eWinJ(zl+s) 展开的线性系数）——与 anq-1 findings §4.2 oracle 逐字相符；单胞消费 ⇒ 半份 | proved |
| `p1_interior_pair_half` | 内部面两半之和 = ½(a₁ᴸ+a₁ᴿ) + (h/6)(a₂ᴸ−a₂ᴿ)（「两胞各半恰好凑满」的代数本体） | proved |
| `p1_interior_pair_exact` | Q₂ 数据（跳=h·p′(f) 三连）⇒ 两半之和 = p′(面心) **精确** | proved |
| `p1b_d2_rescale_defect` | 2×单侧 − 精确 = (2/3)a₂h ≠ 0 ⇒ B1 的 q_σ(ĝ) 项结构上必需 ⇒ **P1-boundary 只能报「定义级」**（spec 分级合同的数学根据） | proved |
| `p4_b1_scale_unique` | B1 定标常数 c=2 唯一（权重账 c·½=1；非手调） | proved |

## 3. P2：ker A_h = ker G_h = 常数（binder 显式）——闭合 ✓

| 定理 | 内容 | 状态 |
|---|---|---|
| `p2_psd` | W 半正定 ⇒ E ≥ 0 | **binder（W.PosSemidef）** |
| `p2_kerA_eq_kerG` | W 正定 ⇒ ker A_h = ker G_h | **binder（W.PosDef）** |
| `p2_kerGh_eq_const` | 周期：ker G_h = 常数（ZMod 平移归纳，构造级） | proved |
| `p2_kernel_char` / `p2_E_zero_iff` | 合成核刻画；E=0 ↔ u=常数 | binder（W.PosDef） |
| `p2_kerGh_open_zero` | **Dirichlet 侧**：开链 ker G_h = {0} | proved |
| `p2_dirichlet_spd` | u ≠ 0 ⇒ uᵀA_h u > 0（「Dirichlet 上才谈 SPD」的 Dirichlet 半边；周期侧只称 PSD+常数核） | **binder（Wb.PosDef）** |
| `p2_Ah_scale` / `p2_gen_eig_scale` | A_{tW}=t·A_W ⇒ 广义特征值比 ≡ t = λ_min(Λ)=λ_max(Λ)，与 h/N 无关——**禁裸欧氏 λ_min**，给的是对参考 Gram 的广义 Rayleigh 商精确恒等（1D 标量 Λ 锚） | proved / **binder（W.PosSemidef, t>0）** |

## 4. P3：复现定理（三分立）

| 定理 | 内容 | 状态 |
|---|---|---|
| `p3_moment_even/odd`、`p3_cell_average`、`p3_cell_energy` | 矩规则 h^{2k+1}/(4^k(2k+1))、胞平均、逐胞能量（2 点 Gauss） | proved |
| `p3_recon_exact` / `p3_recon_quadratic` | 反平均映射对二次胞平均窗口精确复现 (p,p′,c₂) | proved |
| `p3_jump_exact` / `p3_flux_exact` / `p3_flux_face` | 跳=h·p′(面心)；W^1D 面模板 = p′(面心) | proved |
| `p3_residual_exact` | F̂ᴿ−F̂ᴸ = −h·p″ = −∫div∇p | proved |
| **`p3_repro_1d`** | **1D 锚全链端到端（无条件）**：Q₂ 胞平均 → 跳 → W^1D 模板 → F̂=−a·p′（**½ 口径锚：F̂=−p′ 不是 −2p′**）→ r = −a·2c₂h = −∫_K div(Λ∇p)。制造解离散精确复现 | proved |
| **`p3_repro_2d_cond`** | 2D 常张量 Λ=[[a,b],[b,c]] 复现代数：**通量精确性显式 binder**（hX/hY）⇒ r = −h_xh_y(a·2k₃+**2b·k₄**+c·2k₅) = −∫div(Λ∇p)，混合块项逐位在场 | **binder（hX/hY：fX/fY=精确面通量读数）** |

**不洗白声明**：`p3_repro_2d_cond` 是条件定理——binder 把「面通量=精确读数」（P3c 水位）作为前提，
兑现依赖重构+求积（数值波 F1/F2）；P3b/P3c 的分立主张、边界行按 B1/B2 路线的复现均不在此定理内。

## 5. P4：零手调参数——闭合 ✓

- `p4_gamma_unique`（γ=1/12 唯一强制；**binder**：逐胞恒等式前提）；
- `p4_W1D_stencil`（W^1D=(1/6h)tridiag(1,4,1) 面模板逐字）；
- `p4_b1_scale_unique`（B1 边界定标 c=2 唯一）。
- ½ 不是参数是口径（`p1_grad_E_half` 钉死）；Λ 是数据非参数；k 是族指标；求积 k+1 点是规则非参数。

## 6. binder 清单（条件定理，不得当无条件 pass）

`p1_grad_E_half`、`p1_grad_E_full`（W.IsSymm）· `p2_psd`（W.PosSemidef）·
`p2_kerA_eq_kerG`/`p2_kernel_char`/`p2_E_zero_iff`/`p2_dirichlet_spd`（W(​b).PosDef）·
`p2_gen_eig_scale`（W.PosSemidef, t>0）· `p3_repro_2d_cond`（hX/hY 通量精确性）·
`p4_gamma_unique`（逐胞恒等式前提）。
其余定理的非退化侧条件（h≠0、NeZero nx/ny、m>0）仅为定义域条件，不构成数学假设。

## 7. 探针边界（如实标注，留给数值波/后续探针）

1. **2D 张量积 Q_k 全装配 W**（rank-1 张成 + 双变量矩、混合块逐项展开）不在本探针闭合
   ——组合代数（B 形式化成本），非数学障碍（anq-1 同款标注）；`p3_repro_2d_cond` 的
   binder 就是这条缝的显式化。
2. k≥3 族求积 deg≥2k 的 −1/2800 反例（F7）与 M8 变异 = 数值波。
3. B2 边界能量项可行性（ℚ 满秩/Farkas，F6d）= 候选侧义务；B2 下 W̃ 的 PSD/nullity/bracket
   重证（F5c）= 数值波。
4. 2D 张量 Λ 均匀稳定 bracket [λ_min(Λ),λ_max(Λ)]（F5）= 数值波；本探针只给 1D 标量 Λ
   精确恒等 + 口径声明。
5. B1 边界行 P1 判词已按 spec 分级合同标「定义级」（`p1b_d2_rescale_defect` 给出数学根据），
   P3c 边界行单独测。

## 8. 失败账本摘要（详见 proof_attempts.local.jsonl，7 行全 superseded）

全部失败为 **C 工程障碍**（Lean 4 elaboration/模式匹配细节），零数学/形式化障碍：
Pi.add/smul 应用形包住 mulVec 应用 · Finset.mul_sum 领头因子模式 · sum_ite_eq 两变体方向 ·
大段照抄行文错位 · 内联 omega 遇 Fin.val 投影 + `Nat.succ_lt_succ` 方向用反 ·
`Ghb m ᵀ` 转置后缀结合优先级 · Matrix 标量乘实例与 Pi.smul_apply 模式不一致。
可复用教训（已回填 next_strategy）与 proof_attempts.jsonl 历史 #34/#37/#72 同族。
