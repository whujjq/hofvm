# hke-2 · mathSketch（形式化口径补全，规则 1：先数学后 Lean）

> 本文件补全 spec.md §9 mathSketch 的**形式化层**数学论证：把 P1–P4 的每条定理在
> 动手前写成精确的有限维线性代数命题，并指出哪些是恒等式、哪些是 binder、哪些是反例。
> 契约口径：z = G_h u（有向面变量）· φ = ∂E/∂z · r = ∇_u E = G_hᵀφ · P1 = r = D_hᵀ F̂
> （面局部单值、两端反号、边界面单侧项）。禁用「F = ∂E/∂u」口径。

## 0. 变量与实际方程（候选 spec §1–2 的逐字形式化）

- 全局未知 `u : Node → ℝ`（**仅顶点值**，不扩边矩组——spec §1 钉死）。
- 每胞 patch LSQ 数据：设计矩阵 `V_K : Node × BIdx → ℝ`（V_K(i,a) = φ_a(x_i)）、
  权重 `w_K : Node → ℝ`（支撑 = patch，patch 外为 0；patch 内 > 0）、
  Gram `G_K(a,b) = Σ_i V_K(i,a) w_K(i) V_K(i,b)`（= VᵀWV，**不引入矩阵乘法 `*`**，
  避 anq-1 记录的 CStarMatrix 实例坑——逐项定义为二重和）。
- LSQ 系数（实际方程 = 正规方程）：`c_K(u) = G_K⁻¹ · (V_Kᵀ (w_K ⊙ u))`，
  即 `G_K c_K(u) = Σ_i V_K(i,·) w_K(i) u(i)`。poisedness（设计矩阵列满秩）=
  binder `Invertible G_K`（spec §6.2 σ_min 红灯的代数形式）。
- 求积梯度样本 `g_{Kq}(u) = D_{Kq} c_K(u) ∈ ℝ²`（D_{Kq} = 基函数在求积点 x_{Kq} 的
  梯度矩阵 `gradB K q : Fin 2 × BIdx`，真实几何数据，非自由参数）。
- 能量（spec §2 逐字）：`E_K(u) = ½ Σ_q ω_{Kq} g_{Kq}(u)ᵀ Λ_{Kq} g_{Kq}(u)`；
  `E = Σ_K E_K`；`rform(u,v) = Σ_{Kq} ω g(u)ᵀ Λ g(v)`（对称双线性型，Λ 对称）；
  `E(u) = ½ rform(u,u)`；残差 `r_c(u) = rform(u, e_c)`。

## 1. P1（incidence 分解）——数学论证

**链式法则层（先行，但不够）。** 极化恒等式 `E(u+v) = E(u) + rform(u,v) + E(v)`
（Λ 对称 ⇒ rform 对称）⇒ `∂E/∂u_c = rform(u, e_c) = r_c(u)`。链式法则只给出
`r = G_hᵀ φ` 的**代数重排**，不给出面局部分解——契约明言。

**面集的选择（诚实声明）。** hke-2 的全局未知是顶点值，能量经 patch LSQ 耦合
**patch 顶点对**（B_K 在 P_K×P_K 上稠密）⇒ 该能量的真实有向面 = 耦合对
`Face = Node × Node`（src = a，tgt = b），`z_{ab} = u_b − u_a`（= spec §1 的记账量
δ = u_ν − u_ν+ 推广到耦合对）。网格边面是其真子集，其上的分解非典范（见 §1c）。
记 `A_{ab} := rform(e_a, e_b)`（装配刚度 = Hessian 逐项）。

**构造 F̂（显式，面局部单值）：**
```
F̂(a,b) := ½ A_{ab} (u_b − u_a) = ½ A_{ab} z_{ab}
```
（唯一用到的性质：A 对称 + 行和为零。）

**(a) r = D_hᵀ F̂（结构恒等式）。** `D_h(a,b)(c) = [a=c] − [b=c]`，G_h = −D_h。则
```
(D_hᵀ F̂)(c) = Σ_b F̂(c,b) − Σ_b F̂(b,c)
            = Σ_b ½ A_{cb}(u_b−u_c) + Σ_b ½ A_{bc}(u_b−u_c)      （A 对称）
            = Σ_b A_{cb}(u_b − u_c)
            = (A u)_c − u_c Σ_b A_{cb}
            = rform(e_c, u) − 0 = r_c(u)。                       （行和为零）
```
行和为零来自**常数复现**：常数数据 ⇒ LSQ 拟合 = 常数多项式（G_K 可逆）⇒
∇p_K(x_q) = 0 ⇒ g(1) = 0 ⇒ A·1 = 0。**两端反号**：F̂(b,a) = −F̂(a,b)（A 对称 +
z 反对称）+ 关联符号；**边界面单侧项**：1D 开链影子，端点行恰一个单侧项。
全局守恒（telescoping）`Σ_c r_c = 0` 由 `1ᵀ D_hᵀ = 0` 无条件给出。

**(b) 非唯一性（spec §5「任何人为分解都不唯一」的定理化）。**
`D_hᵀ(1) = 0`（每面在 src/tgt 各计一次）⇒ `F̂ + t·1` 仍是解 ⇒ 分解非唯一。
这正是 P1「降级」的精确含义：分解**存在**（上面构造）但**不唯一、不 cell-局部**。

**(c) 反例方向（refute，failureClass A）：canonical cell-面分解。**
命题：`∃ F_{K,σ}`（每胞-面一个数）`F_{K,σ} = −F_{L,σ}`（共享面反号），
`r_ν = Σ_{K,σ} …` 逐胞贡献只经 K 自己的面。**假**。反例方向：取最小 patch
（三角形 K + 一环邻胞顶点 d ∉ K），k = 1 LSQ。u, u′ 在 K 顶点上相同（K 的面变量
z|_{faces(K)} 相同），u′(d) ≠ u(d)。拟合多项式变 ⇒ ∇p_K 变（G_K 可逆 ⇒ 系数
c_K(u) 依赖 w_d V_d · u(d) 项）⇒ E_K 变 ⇒ ∂E_K/∂u_d ≠ 0，而 d 不在 K 任何面上。
⇒ E_K 不经 K 的面变量分解，逐胞面通量 F_{K,σ} = −F_{L,σ} 不存在。证反代理可按
此方向在具体数值实例（3+1 顶点、显式 V/w/Λ/ω）上固化 ¬P（Lean 或数值皆可）。
注：全局 r = D_meshᵀ F̂ 在网格边面上仍**存在**（1ᵀr = 0 + 连通 ⇒ 秩论证），但非典范、
不唯一、非 cell-局部——(b) 已证不唯一。

## 2. P2（核刻画）——数学论证

- `E(u) = ½ Σ ω gᵀΛg ≥ 0`（Λ 半正定 + ω > 0 逐项）⇒ A_h 半正定（contract：
  半正定 = Λ 半正定，对称 = Λ 对称——逐点口径）。
- **ker A_h = ker G_h**：`rform(u,u) = 0` ⇒ 逐项 `ω g_{Kq}(u)ᵀΛg_{Kq}(u) = 0`（非负和）
  ⇒ `g_{Kq}(u) = 0`（Λ 正定 + ω > 0）；反之显然。即 `ker r = {u : g_{Kq}(u) = 0 ∀K,q}`
  = 重构梯度算子 Gr 的核。**ker G_h（配对跳跃算子）= 常数**：z = 0 ⇒ 全部顶点值相等
  （完全配对集上平凡，无连通性赌注）。
- **ker A_h = 常数（承重断言，binder）**：`hjoint`（联合零模/单值性）：
  `∀u, (∀K,q, g_{Kq}(u) = 0) → u = 常数`。spec §6.1 明言**未证**（LSQ 盲空间：
  拟合为常数 ⇏ 数据为常数；一般非结构网格 unisolvency 开放）。⇒ 本条是
  **条件定理（binder）**，不是无条件 pass。可证无条件半边：常数 ∈ ker A（常数复现）。
- 均匀稳定（广义特征值 h 一致下界）**不进本探针**（需参考 H1/Gram 离散，D 类缺口）；
  禁止拿裸欧氏 λ_min 顶替（契约明文）——如实标注 not-run。

## 3. P3（复现）——数学论证（spec §7/§9(i) 的形式化）

**LSQ 复现引理**：设 `u|_{P_K} = V_K a`（数据来自 P_k）。则
`rhs(c) = Vᵀ(w ⊙ u) = Vᵀ(w ⊙ (V a)) = G_K a`（w 支撑 = patch，patch 外 w = 0）
⇒ `c_K(u) = G_K⁻¹ G_K a = a`（G_K 可逆）⇒ `g_{Kq}(u) = D_{Kq} a` = 多项式真梯度。
⇒ `E_K(u) = ½ Σ_q ω (D a)ᵀΛ(D a)` = **求积层精确能量**。
前提只有两条：(i) 常数/多项式在基中（数据=基组合）；(ii) poised（G_K 可逆）。
**权重不进一致性**（G6）：上述推导对**任意权重值**成立（positivity 只进 P2 与
条件数）⇒ 换权重族复现不变——P4 的定理化。
积分层（求积精确 ⇒ ½∫|∇u|²_Λ）需 deg Q ≥ 2(k−1)+deg Λ 的精确性假设，
本探针以求积层恒等式结账，积分层如实标注 D 类缺口（留给数值波/后续探针）。

## 4. P4（参数）——数学论证

无手调参数：P3 复现对任意正权重成立（`p4_repro_any_weights`），权重形状/patch 半径
只进 σ_min（条件数）不进一致性；能量-矩阵同规则（同一 ω/Λ 供 E 与 A）⇒
换权重族不动复现与结构恒等式。全部结构定理不含任何自由倍数。
（ρ=1.5、Wendland 为运行规范，非格式参数，不进定理陈述。）

## 5. 定理清单（probe.lean 目标；P = proved，B = binder，R = counterexample/refute）

| # | 定理 | 状态 | 性质 |
|---|---|---|---|
| P1-1 | `p1_grad_polar`：E(u+v)=E(u)+rform(u,v)+E(v) | P | 极化（Λ 对称 binder） |
| P1-2 | `p1_z_eq_Gh_mulVec` / `p1_Gh_eq_neg_Dh` | P | z = G_h u，G_h = −D_h |
| P1-3 | `p1_r_eq_GhT_phi`：r = G_hᵀφ（φ = −½Az = ∂E/∂z） | P | 链式法则层 |
| P1-4 | **`p1_r_eq_DhT_fhat`**：r = D_hᵀ F̂，F̂ = ½Az | P | **核心结构恒等式**（binder：hLam+hwsupp+hconstbasis） |
| P1-5 | `p1_fhat_two_end_antisym`：F̂(b,a) = −F̂(a,b) | P | 两端反号 |
| P1-6 | `p1_cell_balance`：r_c = Σ_f D_h(f,c) F̂(f) | P | 逐胞展开 |
| P1-7 | `p1_sum_zero`：Σ_c r_c = 0 | P | 全局守恒（binder：常数复现 hwsupp+hconstbasis） |
| P1-8 | `p1b_boundary_one_sided`：开链影子单侧项 | P | 边界面单侧项 |
| P1-9 | `p1_fhat_nonunique`：F̂+t 仍解 | P | 降级的精确化 |
| P1-10 | canonical cell-面分解 F_{K,σ}=−F_{L,σ} | **R (A)** | 反例方向见 §1c，留给证反代理 |
| P2-1 | `p2_psd`：E ≥ 0（Λ PSD、ω>0 binder） | P | 半正定口径 |
| P2-2 | `p2_kerA_eq_kerG`：ker r = {g=0}（Λ PD binder） | P | ker A_h = ker G_h |
| P2-3 | `p2_kerGh_eq_const`：配对跳跃核 = 常数 | P | 无条件 |
| P2-4 | `p2_const_in_kerA`：常数 ∈ ker A | P | 无条件（常数复现） |
| P2-5 | `p2_kernel_char` / `p2_kerA_eq_const` | **B** | binder `hjoint`（承重，spec §6.1 未证） |
| P2-6 | `p2_E_zero_iff` | P | 平方和刻画 |
| P3-1 | `lsq_normal_eq`：G_K c = Vᵀ(w⊙u) | P | 正规方程（实际方程） |
| P3-2 | `p3_repro_coeff`：u=V a ⇒ c=a | P | poised binder |
| P3-3 | `p3_repro_grad`：⇒ g = D a | P | |
| P3-4 | `p3_repro_energy`：⇒ E_K = 求积精确能量 | P | 积分层 D 缺口如实标注 |
| P4-1 | `p4_repro_any_weights`：复现对任意权重 | P | G6 权重不进一致性 |
| P4-2 | `p4_weight_invariance`：两组权重同复现 | P | |
