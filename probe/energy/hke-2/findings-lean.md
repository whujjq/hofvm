# hke-2 · Lean 形式化验证 findings（P1–P4）

日期：2026-03。目标：`probe/energy/hke-2/probe.lean`。构建：`lake env lean` **exit 0**
（日志 `lean-build.log`）；29 条定理 `#print axioms` 全部 **仅 [propext, Classical.choice, Quot.sound]**；
0 sorry/admit/自定义 axiom（grep 证据见下）。变异测试：fhat 常数 ½→⅓ ⇒ p1_r_eq_DhT_fhat 变红
（`mutation-test.log`）。

## 0. 总判定

| 义务 | 结果 | 性质 |
|---|---|---|
| P1 r = D_hᵀ F̂ incidence 分解 | **proved** | 显式构造 F̂=½Az，面局部单值+两端反号+边界单侧项 |
| P1 canonical cell-面分解 F_{K,σ}=−F_{L,σ} | **counterexample (A)** | 反例方向已写，留给证反代理 |
| P2 ker A_h = ker G_h（样本梯度核） | **proved** | Λ 正定 + ω>0 binder |
| P2 ker G_h = 常数 | **proved** | 完全配对集，无连通性赌注 |
| P2 ker A_h = 常数 | **binder** | `hjoint`（spec §6.1 承重未证断言） |
| P3 LSQ 复现（系数/梯度/求积能量） | **proved** | poised（ginv 双侧逆）+ 数据来自基 |
| P4 权重不进一致性（任意权重 + 缩放不变） | **proved** | G6 定理化 |

**整体 = partial**：P1 主线（incidence 恒等式）全绿，但 P1 的 canonical cell-面形态是反例、
P2 的 "=常数" 是条件定理（binder）——按任务规则不许当无条件 pass 上报。

## 1. 契约口径落实（z/G_h/φ/r/D_h；禁「F=∂E/∂u」）

- `z = G_h u`：有向面变量 z_{ab} = u_b − u_a（`p1_z_eq_Gh_mulVec` 逐字）。
- `G_h = −D_h`（`p1_Gh_eq_neg_Dh` 逐字）；D_h f c = [src f = c] − [tgt f = c]。
- `φ = ∂E/∂z = −½Az`（`phi` 定义 + `p1_fhat_eq_neg_phi`：F̂ = −φ，无任何「F=∂E/∂u」口径）。
- `r = ∇_u E = rform(u, e_c)`（`p1_grad_polar` 极化恒等式给出有限差分精确梯度）。
- **P1 显式构造**：`fhat u (a,b) = ½ A_{ab} z_{ab}`，`p1_r_eq_DhT_fhat`：r = D_hᵀ F̂。
- **面集诚实声明**：hke-2 全局未知是顶点值，B_K 在 P_K×P_K 稠密 ⇒ 真实有向面 =
  patch 耦合对（`Face = Node × Node`）；spec §1 的网格面 δ 只是记账量。网格边面上的
  分解非典范（`p1_fhat_nonunique` 已证不唯一）。

## 2. P1 降级的精确化（spec §5）

- **proved**：`p1_fhat_two_end_antisym`（F̂(b,a)=−F̂(a,b)）、`p1b_boundary_one_sided`
  （单入射面 ⇒ 单侧项，一般式）、`p1_sum_zero`（Σ_c r_c=0，G3 形式）、
  `p1_Ah_symm`（A=Aᵀ，G4）、`p1_fhat_nonunique`（F̂+t 仍解 ⇒ 分解非唯一——
  spec「任何人为分解都不唯一」的定理化）。
- **counterexample (A 类，留给证反代理）**：canonical cell-面分解 F_{K,σ}=−F_{L,σ}。
  **反例方向**：三角形 K（3 顶点）+ 一环邻胞顶点 d ∉ K，k=1 LSQ（V=[1,x,y]、正权重、
  Λ=I、≥2 点求积）。取 u≡0 与 u′=e_d：K 的面变量 z|_{faces(K)} 相同（皆 0），但
  E_K(u′)>0（拟合梯度非零）⇒ E_K 不经 K 的面变量分解 ⇒ 逐胞面通量不存在。
  全局 r=D_meshᵀF̂ 仍存在（1ᵀr=0+连通 ⇒ 秩论证）但非典范、不唯一、非 cell-局部。

## 3. P2 核刻画（SPD 口径）

- 半正定 = Λ 半正定（二次型口径 `hLamPSD`）+ ω>0 ⇒ `p2_psd`（E≥0）。
- `p2_kerA_eq_kerG`：r(u)=0 ↔ 全部重构梯度样本 g_{Kq}(u)=0（Λ 正定 binder；
  非负和归零逐项归零 → 反证）。
- `p2_kerGh_eq_const`：配对跳跃核 = 常数（无条件）。
- `p2_const_in_kerA`：常数复现 ⇒ 常数 ∈ ker A（无条件）。
- **`p2_kernel_char` / `p2_kerA_eq_kerGh` = binder（hjoint）**：spec §6.1 明言联合零模
  「ker A = 常数」**未证**（LSQ 盲空间：拟合为常数 ⇏ 数据为常数）——
  本探针把它显式化为 binder `hjoint`（全部样本梯度为零 ⇒ 全场同值），
  **条件定理，不作无条件 pass**。均匀稳定（广义特征值 h 一致下界）不进本探针（D 类缺口；
  契约禁裸欧氏 λ_min 顶替——如实标注 not-run）。

## 4. P3/P4（复现与参数）

- `lsq_normal_eq`：G_K c_K(u) = Vᵀ(w⊙u)（正规方程 = LSQ argmin FOC，实际方程）。
- `p3_repro_coeff/grad/energy`：u|_patch = V a ⇒ c=a ⇒ g_{Kq}=D_{Kq}a ⇒ E_K=求积层
  精确能量。前提仅：数据来自基 + poised（ginv 双侧逆）。积分层（求积精确 ⇒ 真能量）
  需 deg Q ≥ 2(k−1)+deg Λ 假设——**D 类缺口如实标注，不在本探针**。
- `p4_repro_any_weights` + `p4_weight_scale_invariant`（w→λw、ginv→λ⁻¹ginv ⇒ c 不变）：
  权重形状/半径是条件数参数、不是精度参数（G6）的定理化。

## 5. binder 账本（规则 5）

`hLam`（Λ 对称）· `hLamPSD`/`hLamPD`（Λ 半正定/正定，二次型口径）· `hom`（ω>0）·
`hwsupp`（w 支撑 = patch）· `hconstbasis`（基含常数、梯度为零——任何 P_k 基的实际性质）·
**`hjoint`（联合零模 = 常数——承重未证断言，spec §6.1）**。poisedness 进 PatchLSQ 数据
（ginv 双侧逆 hginv/hginv'）。

## 6. 验证证据

- 构建：`probe/energy/hke-2/lean-build.log`（exit=0，0 error）。
- 公理审计：29 条 `#print axioms` 全部 `[propext, Classical.choice, Quot.sound]`。
- 占位符：`grep -n "sorry\|admit" probe.lean` = 0；`grep "^axiom\|opaque"` = 0。
- 变异：`mutation-test.log`（M1：fhat ½→⅓ KILLED，指对位置）。

## 7. 尚未做（如实标注）

- 数值波对照（verdict-num 已有 probe.py 结果，与本形式化未交叉核对）。
- 网格边面上的存在性定理（1ᵀr=0 + 连通 ⇒ ∃F̂）——需秩论证/生成树构造，未形式化。
- 积分层求积精确性、均匀稳定 λ₂ h 一致下界：D 类缺口。
