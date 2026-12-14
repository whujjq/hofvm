# seed-2（GeoRule-5）P1–P4 数学论证（规则 1：先于 Lean 动手）

合同口径（全程）：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；r = ∇_u E = G_h^T φ（单元残差）。
P1 = 显式构造 F̂ 并证 r = D_h^T F̂（面局部单值、两端反号、边界面单侧项）。
候选实际方程见 `spec.md`（t_σ = t^ex + N c^sym、t^ex = C^+ d、C t^ex = d、C N = 0、
F_σ = t_σ·ū|_{B(σ)}、(Au)_K = Σ_{σ⊂∂K} F_σ、E = ½ūᵀAū、A_{KL}=A_{LK} ⟸ M_patch c = b_patch）。

## 0. 记号实例化（seed-2 的 z/G_h/φ 是什么）

- 槽位 Slot = Fin 25（5×5 块），Q₂ 单项式基 MBasis = Fin 6。
- C_σ ∈ ℝ^{6×25}：(C_σ)_{m,i} = avg_m(slotCell σ i)（m 在槽 i 单元上的平均）。
- t_σ = t^ex_σ + N_σ c^sym_σ ∈ ℝ^{25}；F̂_σ(ū) = Σ_i t_σ,i · ū_{slotCell σ i}（面通量规则，单值）。
- z = G_h u：面基变量 z_σ = u|_{B(σ)} ∈ ℝ^{Slot}（ū→z 线性）；(G_h^T φ)_K = Σ_σ Σ_i [slot σ i = K] φ_{σ,i}。
- E = ½ūᵀAū，A = D_h^T T（面通量散度装配）；e_σ = ½ (D_h u)_σ F̂_σ ⇒ E = Σ_σ e_σ（逐面分解）。
- φ_{σ,i} := ∂e_σ/∂z_{σ,i} = ½(ε_{slot(σ,i),σ} F̂_σ + t_{σ,i} (D_h u)_σ)（面共轭，显式）。
- r := G_h^T φ（链式法则给出的残差）。

## 1. P1（核心，结构恒等式）：r = D_h^T F̂

**主张**：链式法则给出的 r = G_h^T φ（25 槽位共轭的散布和）**坍缩**为单值面通量的
incidence 散度 D_h^T F̂。逐胞计算：

    r_K = Σ_σ Σ_i [slot σ i = K] φ_{σ,i}
        = ½ Σ_σ [ n(σ,K) ε_{Kσ} F̂_σ + s(σ,K) (D_h u)_σ ]          (n = 槽位命中数, s(σ,K)=Σ_{i:slot=K} t_{σ,i})

- 由 hinj（块内 25 单元互异）+ hadjIn（块含全部相邻胞）：n(σ,K)·ε_{Kσ} = ε_{Kσ}（命中一次；
  K 不在块内时 ε_{Kσ}=0）⇒ 第一项 = Σ_σ ε_{Kσ} F̂_σ = (D_h^T F̂)_K。
- 第二项 = Σ_σ s(σ,K) Σ_L ε_{Lσ} u_L = Σ_L (Σ_σ ε_{Lσ} s(σ,K)) u_L = Σ_L A_{L,K} u_L = (Aᵀ u)_K。
- A_{K,L} := Σ_σ ε_{Kσ} s(σ,L)（= (D_h^T T)_{KL}，逐字装配）；(A u)_K = Σ_L A_{K,L} u_L（引理 L4）。
- M_patch 对称匹配系统的内容 = A_{KL} = A_{LK}（binder hsym）⇒ Aᵀu = Au ⇒ r = A u = D_h^T F̂。∎

即：**A 对称 ⟺ 一阶变分坍缩为单值通量分解**——这正是"链式法则本身不给出这个分解"的所指：
需要构造 F̂（= t_σ·ū|_{B(σ)}，来自系数规则而非 ∂E/∂u）并验证：
(i) 面单部单值：F̂_σ 只依赖 u|_{B(σ)}，两端共享同一数；
(ii) 两端反号：ε_{Kσ}=+1, ε_{Lσ}=−1 ⇒ 两端贡献 ±F̂_σ（恒等式级，非解上）；
(iii) 边界面单侧项：单侧 ε 的面只进一格方程；
(iv) 守恒：Σ_K r_K = Σ_σ (Σ_K ε_{Kσ}) F̂_σ，闭网格（每面 Σ_K ε=0）⇒ 0。

梯度口径：E(u+v) = E(u) + ⟨r,v⟩ + E(v)（IsGrad 刻画）；r 的唯一性（e_K 基测试）⇒
∇_u E = r = D_h^T F̂（r = G_h^T φ 的读法由 φ 定义逐字给出）。

## 2. P2：ker A_h = ker G_h = 常数（binder 显式）

- **计数（无条件）**：rank C_σ ≤ 6 ⇒ dim ker C_σ ≥ 25−6 = 19——25 槽位 ⇒ 零空间恒 ≥19 维，
  与网格无关（零空间修正 N_σ(19 列) 的结构根源；3×3 仅 3 维吸收不了对称失配）。
- **矩条件（由定义方程推出）**：C_σ t^ex = d、C_σ N_σ = 0 ⇒ C_σ t_σ = d_σ。
- **常数 ∈ ker（无条件）**：C 的常数行 ≡ 1（havg_one）、d 的常数行 = 0（∇1 = 0，hd_zero）
  ⇒ Σ_i t_{σ,i} = 0 ⇒ 常数场通量为零 ⇒ A·1 = 0、行和为零。⟸ spec『常数∈ker（精确部分保证）』。
- **ker G_h = 常数**：G_h = −D_h（z = 有向面差）；FaceTwo + 连通（hface/hconn）⇒
  D_h u = 0 ↔ u 逐胞相等（面传播，拓扑事实）。
- **ker A = 常数（binder）**：链 Ah u = 0 →(hdivfree) F̂(u)=0 →(hkerT) u=常数。
  hkerT = 通量算子 T 的核刻画（系数堆叠的秩条件，F2『核维数≠1 判红』的对象）；
  hdivfree = 无离散无散通量（ker D_h^T ∩ im T = {0}）。两条都是逐网格代数秩条件，
  **严格弱于结论**（只谈 T/D_h 的像与核，不谈 A 的核）；合取即 spec『块重叠⇒全局常数』
  的可证形态。⚠ 诚实边界：spec mathSketch(2)『ker(E)={u:块内 Q₂ 重构全为常数}⇒重叠⇒全局常数』
  字面论证有缺口——重构常数（C⁺(ū|_B) 常数）不蕴含块上 ū 恒定（块数据中 ker C 的 19 维
  高频分量对重构不可见）；真正承重的是堆叠算子的秩条件，本探针把它显式化为 hkerT。
- **SPD 口径**：半正定 = hpsd（q_A ≥ 0；W_h 半正定侧，由 e_σ 逐面 PSD 保证，属几何侧，
  数值 F2 逐网格验证）；严格正定只在 Dirichlet/零均值商空间谈：
  p2_zero_mean_spd：∑_K u_K = 0 ∧ u ≠ 0 ⇒ q_A(u) > 0（= ker A = 常数 + PSD 的推论）。
  周期/Neumann = PSD + 常数核（p2_periodic_psd_const_ker），陈述禁写 SPD。
  **均匀稳定（广义特征值 h 一致下界）不证**——裸欧氏 λ_min 禁用；属 F2 数值义务。

## 3. P3：复现定理（flux 级 Q₂ 精确 ⇒ residual 级 P₂ 精确）

制造数据：p = Σ_m a_m·m ∈ Q₂，ū_K = 胞平均（polyData a K := Σ_m a_m·avg_m K）。
- **flux 级（无条件，纯线性代数）**：F̂_σ(polyData a) = Σ_i t_{σ,i} Σ_m a_m C_{σ,m,i}
  = Σ_m a_m (C_σ t_σ)_m = Σ_m a_m d_{σ,m} = −∫_σ Λ∇p·n（矩条件 C t = d 的内容，ℚ 线性）。
- **residual 级（无条件）**：r(polyData a) = D_h^T(dFlux(a))，即 (Au)_K = Σ_σ ε_{Kσ}(dFlux)_σ。
- 诚实边界（binder/不证）：连续散度定理 Σ_{σ⊂∂K}∫_σ Λ∇p·n = ∫_K div(Λ∇p) 与
  Bramble–Hilbert 型 O(h²) 截断界不在本探针（G4/T4 同族缺口）；变系数 Λ 只在
  「Λ∇p 仿射」类上精确（spec consistency 明示）；Λ 间断（OP-5）未覆盖。

## 4. P4：无自由参数（唯一性）

- t^ex：最小范数解唯一——若 C t = d 且 t ∈ range Cᵀ（伪逆最小范数特征），
  则 t = t^ex（ker C ∩ range Cᵀ = {0}：w = Cᵀv ∧ Cw = 0 ⇒ ‖w‖² = vᵀCw = 0）。
- c^sym：M_patch c = b_patch 在 M_patch 单射（正宽度网格可逆性假设，spec mathSketch(3)）
  下唯一。
- ⇒ 整条规则 t = t^ex + N c^sym 由 (geom, Λ) 闭式唯一确定：无拟合自由度、无调参口
  （稳定权 W 因子定为 1 是设计选择，非拟合参数）。

## 5. 变异测试设计

- M-a：p2_slot_nullspace 的常数 19 → 20（25−6 计数）⇒ 该定理必红（19 是锐界）。
- M-b：phiOf 的 (2:ℝ)⁻¹ → (3:ℝ)⁻¹ ⇒ p1_r_eq_DT_fhat 的坍缩恒等式破裂 ⇒ 主定理红。

## 6. 预检前提（S4 雾区清单）

已定：槽位数 25、Q₂ 基 6、t 规则三件套（t^ex/N/c^sym）、ε 两胞/单侧形状、A 装配 = D_h^T T。
未定（binder）：hsym（A 对称 = M_patch 系统的合同内容）、hkerT/hdivfree（逐网格秩条件）、
hpsd（e_σ 逐面 PSD，几何侧）、hface/hconn（拓扑）、M_patch 可逆（hMinv 字段，结构性假设）。
出族前提（不形式化）：退化单元（零面积/共线）、Λ 间断、求积误差（T4）。
