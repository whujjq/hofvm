# mim-1（CondDDR-k2）Lean 形式化验证 — findings

**日期** 2026-12-15 · **验证者** Lean 形式化验证者（mimo-v2.6-pro-ultraspeed）
**目标文件** `probe/energy/mim-1/probe.lean` · **构建日志** `probe/energy/mim-1/lake-lean-output.txt`
**编译** `lake env lean probe/energy/mim-1/probe.lean` **exit 0** · `#print axioms` 23/23 仅 `[propext, Classical.choice, Quot.sound]`
**占位** 0 sorry / 0 admit / 0 自定义 axiom（唯一 `sorry|admit` grep 命中是头部注释句）
**变异测试** 已做，红灯指对位置 → `mutation-log.txt`

## 1. 契约实例化（z/G_h/φ/r/D_h，面基未知；详见 probe.lean 头部）

mim-1 全局未知是**面基矩** u ∈ R^{2F}（spec §variables），单元均值 c_K 进局部系统后被精确凝聚。
契约实例化：z = G_h u = 逐胞有向面变量（定向 gather + 凝聚均值）；φ = ∂E/∂z = 逐胞面共轭
（spec fluxRule「凝聚后 φ_K = A^cond u_K 同式」）；r = ∇_u E = G_h^T φ（链式法则残差，面基）；
F̂ = 显式构造的单值界面通量 = ∂E/∂u = 两侧贡献合成；rCell := D_h^T F̂ = incidence 收缩（胞残差）。
定理命名与陈述全程契约口径，无「F = ∂E/∂u」字样。

**如实记录（spec 用词精度）**：逐胞共轭 φ_{K,σ} 与 φ_{L,σ} 一般不逐 DOF 相等（两个不同局部能量的导数）；
「单值」在 mim-1 的严格形态是**链式合成的共享导数** F̂（一数一面，`p1_flux_single_valued`）。
spec conservation 第 2 步「r_K = Σ ±φ_{K,σ}，内部面成对相消」按**逐胞导数**读法在解外不成立；
按**合成单值 F̂ + ε 定向**读法成立（`p1_conservation` 望远镜 ✓）。两端反号由 ε_{Kσ} = −ε_{Lσ} 在
胞残差层给出，恒等式级、全自由度（`p1_two_end_antisym`）。这正是任务书「链式法则本身不给出这个分解」
的位置：F̂ 的构造（`p1_flux_single_valued`）与 incidence 分解（`p1_r_eq_DT_fhat`）是显式定理。

## 2. P1–P4 定理清单（23 条全绿；含 binder = 条件定理）

| 定理 | 内容 | 状态 |
|---|---|---|
| DT_dot_eq | ⟨D_h^T f, c⟩ = ⟨f, D_h c⟩ 伴随恒等式（无假设） | proved |
| sum_eps_interior / sum_eps_boundary | 内部面列和 0（成对相消）/ 边界面 ±1（单侧） | binder(hface/hshape) |
| p1_conservation | 望远镜 Σ_K rCell_K = Σ_σ(Σ_K ε_{Kσ})F̂_σ | proved |
| p1_two_end_antisym | 同一 F̂ 进两胞残差反号（全 DOF 恒等式） | binder(hface) |
| p1_boundary_single_sided | 不持有该面的胞无该项 | proved |
| p1_grad_chain | r = G_h^T φ（链式法则 = 逐胞共轭组装） | proved |
| p1_flux_single_valued | F̂ = ∂E/∂u = 两侧贡献合成（构造定理） | proved |
| p1_r_eq_DT_fhat | r = D_h^T F̂ incidence 分解 + F̂ = r | proved |
| p1_cell_mean_balance | 凝聚均值精确满足 ∂E_K/∂c_K = 0（核对 cell-mean balance） | proved |
| p2_grad_kernel / _span | **D a = 0 ⟺ a = a₀e₀**（ℚ 逐项可判；R1 的计算内核） | proved |
| p3_ls_exact / p3_reproduction_residual | R·M = 1（LS 零残差复现） | binder(hW/hMomInj) |
| p3_grad_exact | G·M = D（p_K 对 P₂ 精确） | binder |
| p2_kerN_eq_kerG / p2_kerS_eq_C | ker N = ker G；**ker S = C_K 精确**（im M） | binder(hM1/hPk) |
| p2_kerA_eq_const | **ker A = Z∩C = span{U(1)}，dim = 1**（Z∩C 交论证） | binder |
| p2_schur_apply | A·[x;c*(x)] = [A^cond x; 0]（凝聚分块恒等式） | proved(hAcc 前提) |
| p2_acc_pos | A_cc > 0（spec「由 S_K 保」→ 实为核刻画推论） | binder |
| p2_cond_kernel | **ker A^cond = span{面基常数迹}**（凝聚保核，dim 1） | binder |
| p2_kerAh_eq_const | **ker A_h = span{1}**（PSD + 常数核，周期/Neumann 口径，不写 SPD） | binder(hconn/hcov/hfk/…) |
| p2_zero_mean_spd | 零均值商空间严格正定（SPD 口径的约束侧） | binder |
| p3_flux_reproduction | 多项式数据 A·U(q) = GᵀM₁∇q（S 湮灭 C_K，通量精确） | binder |
| p4_scaling_canonical | κ = |K|/h_K² 的 h→λh 缩放齐次性（定标唯一，零手调参数） | proved |

P4 参数清单为空（spec parameters：空）；能量链只含几何矩阵（Mom/W/M₁/P/L/κ）。

## 3. binder 账本（规则 5；binder = 条件定理，不作无条件 pass）

hW（LS 权 Gram 正定）· hMomInj（矩提升单射 = unisolvency）· hMom0（Mom·e₀ = 常数迹 (1,0,…;1)）·
hM1（P₁² Gram 正定）· hPk（**ker P = C_K 精确**）· hL（L²(∂K) Gram 正定）· hκ（κ = |K|/h_K² > 0）·
hshape/hface（ε ∈ {0,±1}、两胞反号）· hfk（胞面枚举单射）· hconn（面邻接连通）· hcov（面被胞覆盖）·
hn（每胞面数 ≥ 1）。均为几何/网格性质或格式定义级要求（spec：伴随恒等式「写进格式定义」），严格弱于结论。

**声明适用域**：均匀 patch（所有胞共享同一局部几何代数 Mom/W/M₁/P/L/κ）；逐胞变几何、Suite 畸变族
数值红灯、k>2 升阶为域外。**均匀稳定（对参考离散 H1/Gram 的广义特征值下界）不在本探针域内**——
spec kernel 节明言这是 mim-2 的对象；不拿裸欧氏 λ_min 顶替（禁令遵守 ✓）。

## 4. 变异测试（mutation-log.txt）

M-CONST-1：gradD 行0 的 x-分量常数 1 → 0 → `gradD_mulVec` 红（`case 0: ⊢ 0 = a 1`，
红灯正指被变异常数）→ 下游 p2_grad_kernel / p2_kerA_eq_const（R1 核维数判据）连锁红。
还原后 exit 0 复验 ✓。对应 spec mutation 表「LS 重建丢 u¹ / M₁ 换对角 → P₂ 复现残差红」族：
gradD 内核是 R1 的 ℚ 计算内核，常数破坏即红 ✓。

## 5. 失败账本（proof_attempts.local.jsonl，6 行，全 C 类已 superseded）

Fin.lastCases motive 的 Nat 统一（elab_as_elim）→ forall_fin_succ' 定参绕行；section variable
auto-binding → include 全电池；rw 自引用污染（ha0）→ congrArg 构造；Finset.mul_sum 高阶模式
→ 逐项整形再抽取；set/rw 句法失配 → defeq-exact/文字形；Fin 槽位强转 → 显式构造子 + omega。

## 6. 判定

- **schemeStatus**：conditional（P1–P4 结构恒等式全绿但均在显式 binder 之下；均匀稳定与逐胞变几何域外）。
- **targetStatus**：limited（k=2 面基起步、零手调参数、R1 核维数判据已可红灯认证；h 一致谱界 = mim-2 对象）。
- 未覆盖义务：h 一致广义谱界（mim-2）· Suite 畸变族数值红灯（数值通道）· k>2 升阶 · 逐胞变几何凝聚。
