# r3g-1 mathSketch —— 形式化前的数学论证（规则 1 全文）

候选规格：`research/energy/candidates/r3g-1/spec.md`（incidence-coupled Gram 能量·基线版）。
契约口径（全程一致，禁用「F=∂E/∂u」）：
**z = G_h u**（有向面变量）· **φ = ∂E/∂z**（面共轭）· **r = ∇_u E = G_hᵀ φ**（单元残差）·
**P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂**（面局部单值、两端反号、边界面单侧项）。
SPD 口径：A_h = G_hᵀ W_h G_h；对称 = W_h 对称，半正定 = W_h 半正定（二次型口径）；
严格正定须核刻画 ker A_h = ker G_h = 常数（周期/Neumann = PSD + 常数核；
Dirichlet/零均值商空间上才谈 SPD）。均匀稳定 = 广义特征值下界（本探针不主张，not-run）。

## 0. 实际方程（非简化替身）

- 全局未知 x = (ū, m)：ū : Cell → ℝ（胞均值），m : MIdx → ℝ（缩放零均值中心矩，
  k=2/d=2 时 MIdx = 每胞 5 个矩指标的扁平化——形式化只需 MIdx 为任意 Fintype）。
- 有向面关联 `Incid`：src/tgt : Face → Cell（内部面 σ=K|L，n 由 K 指向 L）、
  isB : Face → Bool（Dirichlet 边界面标志）、ghat : Face → ℝ（面平均 g，ghost 读法）。
- **D_h（= G_h，r3g-1 逐字约定）行**：
  - 内部面（isB=false）：(D_h)_{σ,·} = e_tgt − e_src ⇒ (D_h ū)_σ = ū_L − ū_K；
  - 边界面（isB=true）：(D_h)_{σ,·} = −e_src ⇒ (D_h ū)_σ = −ū_K，(z)_σ = ĝ_σ − ū_K。
- z = [Dū; m]：z_face = D_h ū + g（g = 边界行 ĝ、内部行 0）；矩分量 = m。
  **ĝ 只经 z 进能量**（荷载互斥是数值层义务，形式化只锁「z 的仿射结构」）。
- W_h = [[H, C],[Cᵀ, M]]（块；H : Face×Face，C : Face×MIdx，M : MIdx×MIdx）。
  E(ū,m) := ½ zᵀ W_h z = ½ (z_face ⬅(H z_face + C m) + m ⬅(Cᵀ z_face + M m))（**½ 钉死**）。
- **F̂ := ∂E/∂(Dū) = (φ)_face = H z_face + C m**（每面一个数——面局部单值）；
  ψ := (φ)_moment = Cᵀ z_face + M m；φ = W_h z。
- **r_mean := ∇_ū E = D_hᵀ F̂**（要首查的构造恒等式）。

## 1. P1 的数学论证

**梯度恒等式（发动机）。** 对增量 v 与标量 s：z_face(ū + s v) = z_face ū + s·(D_h v)（ĝ 抵消）。
记 zf = z_face ū、dv = D_h v、m 固定，W 二次型 qW(zf,m) = zf⋅(H zf + C m) + m⋅(Cᵀ zf + M m)：

qW(zf + s·dv, m) = qW(zf,m) + s·[zf⋅H dv + dv⋅H zf + dv⋅C m + m⋅Cᵀ dv] + s²·(dv⋅H dv)

H 对称 ⇒ dv⋅(H zf) = zf⋅(H dv)（转置点积引理）；m⋅(Cᵀ dv) = (C m)⋅dv。于是 s 系数
= 2(H zf + C m)⋅dv = 2 F̂⋅(D_h v) = 2 (D_hᵀ F̂)⋅v。故

**E(ū + s v, m) = E(ū,m) + s·(r ⋅ v) + s²·q_H(v)**，q_H(v) = ½ (D_h v)⋅(H D_h v)，r = D_hᵀ F̂。

即 r = ∇_ū E，且 F̂ 显式 = H z_face + C m。为使「r = D_hᵀ F̂」是**定理**而非定义，
r 用中心差分定义：r_c := (E(ū+e_c,m) − E(ū−e_c,m))/2（二次多项式精确），
s=±1 两次代入梯度恒等式相减 ⇒ r_c = (D_hᵀ F̂)⋅e_c = (D_hᵀ F̂)_c。

**incidence 分解（结构恒等式）。** (D_hᵀ F̂)_K = Σ_σ D_h(σ,K) F̂_σ——面局部单值（每面一个值，
两端消费同一值）；

- 两端反号（内部面 σ=K|L，src=K、tgt=L、K≠L）：D_h(σ,K) = −1、D_h(σ,L) = +1
  ⇒ K 行含 −F̂_σ、L 行含 +F̂_σ，**同一数两端反号**（恒等式级）；
- 边界面单侧（σ⊂∂K，isB=true）：D_h(σ,·) = −e_K ⇒ 只进 K 行，贡献 −F̂_σ；
  **边界反应通量 R_σ := −F̂_σ**（外向物理通量，显式符号读法）；
- 逐胞守恒式：r_K = Σ_σ D_h(σ,K) F̂_σ（有限体积通量差形式）；
- **全局平衡**：Σ_c D_h(σ,c) = 0（内部行，反号自动消）/ = −1（边界行）⇒
  1ᵀ r = −Σ_{σ⊂∂Ω} F̂_σ = Σ_∂ R_σ（精确恒等，无需解上成立）。

## 2. P2 的数学论证（ker A_h = ker G_h = 常数；binder 显式）

A_h = G_hᵀ W_h G_h，作用在齐次量（无 ĝ）：(A x) = (D_hᵀ(H D_h ū + C m), Cᵀ D_h ū + M m)。
二次型恒等：ū⋅(A x)_ū + m⋅(A x)_m = qW(D_h ū, m) =: qA(ū,m)（**无需 W 对称**）。

- **ker A_h = ker G_h**：A x = 0 ⇒ xᵀAx = 0 ⇒ qW(D_h ū,m) = 0（hWpd：W_h 正定二次型）
  ⇒ D_h ū = 0 ∧ m = 0；⇐ 由线性直接代入。
- **ker G_h 刻画**：(D_h ū)_σ = 0 ⇒ 内部行 ū_tgt = ū_src、边界行 ū_src = 0（逐行可读）。
- **周期/Neumann（无边界行）**：D_h ū = 0 ⇒ 跳跃全零 ⇒ 沿邻接边 ū 常值；
  连通性 = 图事实（ReflTransGen 邻接闭包，**binder hconn**——网格拓扑假设，不是结论洗白）；
  ⇒ ker A_h = {(常数, 0)} = span{(1,0)}。**PSD + 常数核口径，不写 SPD**。
  常数 ∈ ker（hnb 下 D_h·1 = 0 行和归零）。
- **Dirichlet（ĝ=0 齐次）**：覆盖 binder hdircov（每胞至少一个边界面入射）⇒
  D_h ū = 0 ⇒ ū = 0 ⇒ ker A_h = 0，且 qA > 0 于 (ū,m) ≠ 0：**A_h SPD**。
- **零均值商空间**：周期情形 + Σ ū = 0 ⇒ 常数模被杀 ⇒ (ū,m)=0（商空间上 SPD 读法）。
- 均匀稳定证书（A_h ⪰ c·A_ref 广义下界）**不进本探针**（D 类缺口，如实 not-run；
  契约禁裸欧氏 λ_min 顶替）。

## 3. P3 的数学论证（复现定理）

z_face 仿射 ⇒ r、ψ 对 (ū,m) 是**仿射**：差分线性——
r(ū,m) − r(ū_p,m_p) = (A(ū−ū_p, m−m_p))_ū，ψ 同理（ĝ 在差分中抵消）。

**复现定理（条件）**：设 P3b 行精确（binder hP3b：r(ū_p,m_p)=b、ψ(ū_p,m_p)=ℓ），
且 (ū,m) 解同一离散系统（r(ū,m)=b、ψ(ū,m)=ℓ）。则 A(ū−ū_p, m−m_p)=0：

- Dirichlet（SPD 链）：ū−ū_p = 0 ∧ m−m_p = 0 ⇒ **(ū,m) = (ū_p,m_p) 唯一复现**；
- 周期（常数核）：ū−ū_p = 常数、m−m_p = 0 ⇒ 复现**模常数**。

P3a/P3c（能量行/通量行精确）是数值层行组义务，不进代数复现链（三分立纪律）；
复现是 P3b + 核刻画的**推论、单列可红**。

## 4. P4 的数学论证（P4=∅ 的定理化）

零手调参数 ⇒ 可证内容 = 结构定理无自由倍数：

- **W 缩放不变**：W → λW ⇒ F̂、ψ、r、E 全部 → λ·(…)；P1 恒等式、ker 刻画不变
  （λ≠0 时 ker(λA) = ker A）。「若验证逼出常数 ⇒ 复审」由缩放不变性定理承载。
- **梯度唯一**：若 r' 也满足 ∀ s v: E(ū+s v) = E(ū) + s(r'⋅v) + s²q_H(v)，则 r' = r
  （取 s=1 比较 ⇒ r'⋅v = r⋅v ∀v ⇒ r' = r）——incidence 分解的面通量构造被梯度唯一钉死，
  无自由倍数（anq-1 factor-2 教训的正面对应）。

## 5. binder 账本（规则 5；全部 variable/显式 binder，条件定理如实上报）

| binder | 内容 | 用途 |
|---|---|---|
| `hHsymm` | H ᵀ = H（W_h 对称的面块；M 对称不进本探针链） | P1 梯度恒等式 |
| `hWpsd` | ∀ zf m, 0 ≤ qW zf m（W_h 半正定，二次型口径） | P2 PSD |
| `hWpd` | qW zf m = 0 → zf = 0 ∧ m = 0（W_h 正定） | P2 核链 |
| `hnt` | 内部面 src ≠ tgt（非退化，两端反号前提） | P1 两端 |
| `hnb` | ∀ f, isB f = false（周期/Neumann：无 Dirichlet 行） | P2 常数核 |
| `hconn` | ∀ K L, ReflTransGen (adj) K L（网格图连通——拓扑事实） | P2 ker G = 常数 |
| `hdircov` | 每胞有边界面入射（Dirichlet 覆盖） | P2 SPD / P3 唯一复现 |
| `hP3b` | P3b 行精确：r(ū_p,m_p)=b ∧ ψ(ū_p,m_p)=ℓ | P3 复现前提 |

均匀稳定证书（W_h ⪰ t* W_0 ⇒ 广义特征值下界）不在本探针：D 类缺口，not-run。

## 6. 变异计划（先变异后断言）

- **M½**：E 显示公式常数 ½ → ⅓（anq-1 factor-2 教训对应变异）⇒
  `p1_grad_identity` 与 `p1_r_eq_DhT_fhat`（中心差分）**必须变红**——
  ½ 是梯度恒等式 s 系数与中心差分归一的唯一自由常数。
- **M3（备用负对照）**：边界符号 −1 → +1（wex-1 死因）⇒ 边界单侧项、全局平衡变红。
