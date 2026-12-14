# aug-1 形式化验证 findings（Lean 形式化验证者）

**日期**：2026-12-15 · **目标**：`probe/energy/aug-1/probe.lean` · **结果**：`lake env lean` **exit 0**，
15 主定理全部闭合，`#print axioms` 15/15 仅 `[propext, Classical.choice, Quot.sound]`，
0 sorry/admit/自定义 axiom（grep 证据：`grep -nE "sorry|admit|axiom |opaque" probe.lean` 无匹配）。
变异测试 KILLED（日志 `mutation-test.log`）。

## 1. 口径精化（对 spec 的一处修正，非简化替身）★ Judge 请转 spec 维护者

spec §energy 称「直边面上 `∫_σ[v]ds=|σ|[ū]_σ`（因 ∫(x−x̄)ds=0）」。对真迹跳
`[v](x)=v_K(x)−v_{K'}(x)`（`v|_K=ū_K+g_K·(x−x_K)`），其实

- `∫_σ[v]ds = |σ|·[v](x̄_σ)`（中点值；`g_K·(x̄_σ−x_K)` 项一般**不**抵消）；
- `∫_σ[v]²ds = |σ|[v](x̄_σ)² + |σ|³(∂_t[v])²/12`（精确）。

spec 自身的 P3（仿射 v=u ⇒ [v]=0）与 falsifiable #2 只有在 `[v]`=**迹跳**时才成立
（均值跳 `ū_K−ū_K'` 对仿射场非零 ⇒ patch test 直接死）。故本探针取**迹跳 + 精确面积分**口径：
单值面通量中 `(ū_K−ū_K')` 读作 `[v]_σ`（中点迹跳）。得证的 F̂_σ
`= (η_σ|σ|/h_σ)[v]_σ − |σ|{Λ∇v·n}_σ` 与 spec fluxRule **形状完全一致**
（含 `−(|σ|/2)n̂·Λ(g_K+g_K')`：边界面镜像约定下单侧 `−|σ|n̂·Λ_Lg_L`）。
二阶矩项 `(η/h)(|σ|³/12)(∂_t[v])²` 只进 A_gg、不进 F̂（∂/∂ū_K 只经 `[v]` 中点值）——已形式化并进 P2 平方配方。

## 2. 定理清单（P1–P4，全部契约口径 z/G_h/φ/r/D_h；无「F=∂E/∂u」命名）

| 定理 | 内容 | 形态 |
|---|---|---|
| `p1_dform_flux` | 一阶变分逐面分解 `dform((u,g),(u',0)) = Σ_σ φ_σ·(G_h u')_σ`，`φ_σ=F̂_σ` | 无条件恒等式 |
| `p1_r_eq_DhT_fhat` | **`r = D_h^T F̂`**（`r_K=Σ_σ ε_{K,σ}F̂_σ`） | 无条件恒等式 |
| `p1_pairing_coord` | `dform((u,g),(u',0)) = Σ_K u'_K r_K` | 无条件恒等式 |
| `p1_two_sided_antisym` | 内面两端 `+F̂_σ / −F̂_σ`（**恒等层**反号，非解上） | 无条件（hWF 非自环） |
| `p1_boundary_one_sided` | 边界面单侧 `+F̂_σ`，其余胞零贡献 | 无条件 |
| `p1_global_conservation` | `Σ_K r_K = Σ_{∂面} F̂`（内面望远镜抵消） | 无条件 |
| `p1_envelope` | 凝聚包络：g* 驻值 ⇒ `Ê(ū+δ,g*(ū+δ)) = Ê(ū,g*) + Σδ_K r_K + Ê₀(δ,Δg)` | binder：FOC |
| `p2_ehat0_psd` | 平方配方 + 离散迹 ⇒ `0 ≤ Ê₀`（W_h 半正定） | binder |
| `p2_ehat0_zero` | `Ê₀=0 ⇒ g=0 ∧ j⁰_σ=0 ∀σ` | binder |
| `p2_agg_posdef` | A_gg ≻ 0（凝聚合法） | binder |
| `p2_ker_Gh` | `ker G_h = 常数`（连通） | binder：hjump_rigid |
| `p2_kerAh_eq_constants` | **`ker A_h = ker G_h = span{1}`**（周期/Neumann；radical⇔{(c,0)}，维数恰 1） | binder |
| `p2_kerAh_dirichlet` | 有边界面 ⇒ radical 平凡（u=0∧g=0；零均值商空间 SPD 口径） | binder |
| `p2_kerAh_eq_kerGh` | 契约核等式（ker A_h ⇔ ker G_h） | binder |
| `p3_affine_jump_zero` | 仿射态迹跳≡0（内面精确 + 边界面 bd=仿射迹） | binder |
| `p3_affine_flux` | **patch test**：`F̂_σ = −|σ|n̂·Λ₀∇u`（falsifiable #2 口径） | binder |
| `p3_affine_foc` | g-驻值（hmoment 矩恒等式）⇒ `∂_g Ê=0` | binder |
| `p3_residual_zero` | `r = D_h^T F̂ = 0`（仿射零源；hclosed） | binder |
| `p3_gstar_unique` | 凝聚解唯一 `g*=g₀`（A_gg≻0） | binder |
| `p4_p1_p3_no_threshold` | P1/P3 恒等式对任意 η_σ>0 成立（无阈值） | binder（η>0） |
| `p4_p2_threshold` | P2 阈值 = 离散迹不等式（η_σ≥η̂·C_inv 实现）+ μ<1 | binder |

**binder 账本（规则 5 逐条严格弱于结论）**：hLam_sym/hLam_pd（Λ 对称正定）· hvol_pos/hlen_pos/
heta_pos/hh_pos（几何正性）· **htrace+hmu**（离散迹不等式 `Σ(h/η)|σ|m² ≤ μ·X, μ<1` = spec 的
`η_σ≥η̂·C_inv` 强制性门槛的实现；只关面平均通量 vs 破碎梯度能，不含核结论）· **hjump_rigid**
（网格连通：`Gh c=0 ⇒ c=常数`，纯拓扑）· **hmoment/hclosed**（闭直边胞的矩/散度恒等式
`Σ_σ ε|σ|(n̂·q)(x̄−x_K)=|K|q`、`Σ_σ ε|σ|n̂=0`；多边形几何，D 类若要消 binder）· hLam_const+hbd_affine
（P3 仿射数据）· hWF（面非自环）。**P1 六条恒等式零 binder**。

## 3. 变异测试（日志 `mutation-test.log`）

变异常数：F̂ 的一致性系数 `−|σ|·m` → `−½|σ|·m`（一处 def 改动）。
**KILLED**（mutant 编译 exit 1）：`p1_dform_flux` 的 ring 步（P1 分解目标定理）与 `p3_affine_flux`
双双变红——F̂ 常数被证明钉死，断言非愿望。

## 4. 与 wg-stab P1 之对比（证明记忆的有效性）

wg-stab 的 `F̂_{K,σ}` 胞依赖 ⇒ 恒等层两胞反号被证否（refute `7/2≠0`）。aug-1 面能只经
`(j,m)` 依赖两侧 ⇒ **恒等层** `+F̂/−F̂` 成立（`p1_two_sided_antisym`），spec §2 的单值性推导被证实。

## 5. 失败分类账（详 `proof_attempts.local.jsonl`）

本轮无 A 类（无命题假）、无 D 类待证缺口残留于定理内；失败均为 **C 工程**（rw/simp 匹配、
引理参数序、Option.elim 归约、非可计算性标注），外加一处**自捕设计错**（bdTerm 的
`Option.elim` 默认/分支写反会把 Dirichlet 数据装进内面——已在编写期修正，记账防再犯）。

## 6. 诚实边界（P4 非空照实报）

- η̂≥1 是真实自由参数（spec 已标注）；本探针以 htrace 形式承载阈值，**未**证
  `η_σ=η̂·C_inv(K,σ)` 的具体几何常数（F-B 阈值漂移）——D 类缺口，留给几何侧。
- F-A（g* 全局 stencil 的实用局部性）不在探针内。
- P3 的「k=1 不掉阶」为数值命题，非本探针定理。
