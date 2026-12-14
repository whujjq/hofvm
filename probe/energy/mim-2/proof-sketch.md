# mim-2（SpecGram-k2）P1–P4 数学论证（规则 1：脱离 Lean，先于形式化）

> 与 `spec.md` mathSketch 衔接；本文补全 P1–P4 的逐条论证与 binder 清单。
> 契约口径：**z = G_h u（有向面变量）· φ = ∂E/∂z（面共轭）· r = ∇_u E = G_h^T φ（单元残差）·
> P1 = 显式构造 F̂ 并证 r = D_h^T F̂（面局部单值、两端反号、边界面单侧项）**。禁用「F = ∂E/∂u」。

## 0. 契约在 mim-2（面基未知）上的实例化（与 mim-1 探针同口径，显式声明）

mim-2 的全局未知是面基矩 `u ∈ R^{2F}`（spec variables：每面 u^0 均值 + u^1 一阶中心矩）。
契约在面基候选上的实例化（mim-1 同款，全程遵守）：

* `u : Face → Fin 2 → ℝ`（契约 u）。
* `z := G_h u`——逐胞有向面变量：胞 K gather 自己各面的矩（`zOf`，由 `slotOf : Cell → ι → Face × Fin 2`
  枚举；gather 无符号，**ε 的定向作用在通量/胞残差层**，见下）。
* `φ := ∂E/∂z`——逐胞面共轭 `φ_K = A_K z_K`（spec fluxRule 字面：φ_{K,σ} = ((N_K+S_{τ_K})U_K)_σ，
  显式收缩式，不用 ∂ 记号冒充）。
* `r := ∇_u E = G_h^T φ`——链式法则残差（面基，`p1_r_eq_GhT_phi`）。
* **F̂（显式构造，P1 主角）**：单值界面通量 `F̂_{σ,j} := Σ_{K∋σ} φ_{K,σ,j}`——同一共享面变量两侧的
  局部共轭被链式法则**合成**一个数（面局部单值）。这是构造，不是「F = ∂E/∂u」记号重述；
  其 = ∇_u E 由一阶变分定理证明（对称即势，binder hsym），不是假设。
* **胞残差** `rCell := D_h^T F̂`：incidence 收缩 `rCell_K^j = Σ_σ ε_{Kσ} F̂_{σ,j}`（D_h^T = DT）。
  两端反号 = ε_{Kσ} = −ε_{Lσ} 作用在**同一个数** F̂ 上（恒等式级、全自由度）；
  边界面单侧项 = Boundary ε σ ⇒ 只一胞非零；望远镜 Σ_K rCell_K = 边界面项。

**如实记录的接缝**：逐胞共轭 φ_{K,σ} 与 φ_{L,σ} 一般不相等（两个不同局部能量的导数）；
spec conservation「共享变量链式法则 ⇒ 单值通量 ⇒ 望远镜」的严格形态是上面的**链式合成** F̂ 与
rCell := D_h^T F̂；若把「单值」读成逐胞共轭相等（φ_{K,σ} = φ_{L,σ}），恒等式级为假
（wg-stab 死因同型）。链式法则本身不给出 incidence 分解——本探针把两步构造显式化。

## 1. 局部代数（mim-2 spec energy 节字面，非替身）

每胞 K（nf 面，面基矩 2nf 个；单元矩可进局部块后被凝聚=可选，本探针取面基纯形）：

1. **矩提升** `Mom : R⁶ → R^ι`（P₂ 单项式 1,x,y,x²,xy,y² 的面基矩；单射 = unisolvency，binder）。
2. **LS 重建** `R = (MᵀWM)⁻¹MᵀW`（W = DOF 权 Gram ≻ 0，binder）⇒ `R·Mom = 1`（多项式零残差）。
   形式梯度 `gradD`（∇: P₂ → P₁² 单项式系数；核 = span{e₀}，ℚ 上逐项可判）。
   梯度重建 `G := gradD·R` ⇒ **G·Mom = gradD**（P3 梯度精确）。
3. **一致性 Gram** `N_K = Gᵀ M₁ G`（M₁ = P₁(K)² Gram ≻ 0，binder）⇒ N PSD、ker N = ker G。
4. **稳定项（mim-2 P4 规范形）** `S_τ = τ·S_0`，`S_0 = Gram_{L²(∂K)}(Π_{C_K^⊥}) = Πᵀ M_K Π`
   （M_K = 面矩 L²(∂K) Gram ≻ 0 = 广义特征值右端；Π 幂等、ker Π = C_K = im Mom，binder）。
   ⇒ ker S_0 = C_K 精确；τ > 0 时 ker S_τ = C_K 不变。
5. **A_K(τ) = N_K + S_τ**。核：ker A = ker N ∩ ker S = ker G ∩ im Mom = span{Mom·e₀} = span{U(1)}，
   **dim = 1**（Z∩C 交论证；τ>0 只改补空间强度、不改核 ⇒ 核对 τ 不变）。

## 2. P1 incidence 分解（结构恒等式，先做）

* 链式法则层：`r = G_h^T φ`（gather 矩阵 G_h 的转置收缩；`p1_r_eq_GhT_phi`）。
* **F̂ 显式构造** + `p1_grad_E`（一阶变分 E(u+w) = E(u) + ⟨F̂(u),w⟩ + E(w)，binder hsym）+
  `p1_grad_unique`（梯度唯一）⇒ **F̂ = ∇_u E**（不是记号）。
* `rCell = D_h^T F̂`（incidence 转置 DT 收缩）；`p1_two_end_antisym`（同一数两端反号）；
  `p1_boundary_single_sided`（边界面单侧）；`p1_conservation` 望远镜（内部面列和 0 ⇒ Σ_K rCell = 边界项）。
* 面局部单值 `p1_fhat_local`：F̂_σ 只依赖 stencil 胞上的 u（局部性）。

## 3. P2 核刻画（binder 显式；周期/Neumann = PSD + 常数核）

* 局部：`p2_kerA_eq_const : ker A_K(τ) = span{U(1)}`（dim 1；τ>0）；`p2_kerA_tau_invariant`。
* 契约形：`p2_kerA_eq_kerG`（binder：局部块 PosDef ⇒ ker A_h = ker G_h）；
  `p2_kerG_h_eq_const`（gather 满覆盖 + 连通 ⇒ ker G_h = 常数迹）。
* 全局：`p2_kerA_global : ker A_h = span{全局常数迹}`（PSD + 常数核；连通 binder）；
  零均值商空间/Dirichlet 上才写 SPD（`p2_zero_mean_spd`）。
* 均匀稳定：**不拿裸欧氏 λ_min**；mim-2 的对象是 P4 的可判定谱界证书（σ_* M_K ⪯ A_K ⪯ σ^* M_K
  在 1^⊥ 上的合同正定），h 一致广义特征值下界属 Suite 数值红灯（域外，如实声明）。

## 4. P3 复现

* `p3_S0_annihilates`：Π v = 0（v ∈ C_K）⇒ S_τ v = 0（稳定项湮灭 P₂ 迹）。
* `p3_AK_eq_NK_on_CK`：A_K(τ)v = N_K v on C_K ⇒ 稳定项不扰动 P₂ 数据。
* `p3_grad_exact : G·Mom = gradD`（G_K 对 P₂ 精确）+ `p3_ls_exact : R·Mom = 1`（LS 复现）。
* `p3_flux_quadratic`（条件）：P₂ 迹矩提升 qLift（Π qLift = 0）+ G_K 精确（hexact）
  ⇒ A_K qLift = GᵀM₁∇q = 通量矩（伴随恒等式 binder：GᵀM₁∇q ↔ ∫_σ Λ∇q·n）。
  通量级 O(h²) 是 P3 误差估计层（域外，spec consistency 节声明）。

## 5. P4（mim-2 区分点：可判定谱界 + argmax-τ）

* 证书 `certBand P A M σ_* σ^*`：Pᵀ(A − σ_*M)P ≻ 0 ∧ Pᵀ(σ^*M − A)P ≻ 0（P = 1^⊥ 有理基）。
* **R2**：σ_* = 1/10、σ^* = 10 显式有理常数，对 Suite 一切 K 一致（红灯陈述，ℚ 上 LDLᵀ 可判
  ——精确判定在数值通道，Lean 侧持形状与规则）。
* τ 规则 `IsTauChoice T score τ`：T = {2^j : j = −10..10}（`Tspec`）上最大化 certified σ_*、
  平手取小 ⇒ 全函数、确定、可复算：`p4_tau_choice_unique/exists/total` + `p4_tie_break`。
* **零人工参数**：规则输出只依赖 (T, score, 证书)，无连续旋钮（`p4_parameter_free`）。

## 6. binder 账本（binder = 条件定理，不许当无条件 pass）

hW（LS 权 Gram ≻ 0）· hMomInj（unisolvency）· hMom0（Mom·e₀ = 常数迹 ctr）· hM1（P₁² Gram ≻ 0）·
hP/hPk（Π 幂等 + ker Π = C_K = im Mom 精确）· hL（M_K Gram ≻ 0）· hτ（0 < τ）· hsym（A_K 对称）·
hshape/hface（ε ∈ {0,±1}、两胞反号）· hfk（胞面枚举单射）· hcov（面被胞覆盖）· hconn（面邻接连通）·
hexact/hadjoint（P3 通量精确链）。均为网格/几何/格式定义级要求，严格弱于结论。

## 7. 变异测试（规则 8）

`Eu` 的常数 1/2 → 1/3 ⇒ `p1_grad_E` 变红（目标定理；一阶变分恒等式抓住能量定标）。
日志：`mutation-test.log`。

## 8. 域外（如实声明，不当 pass）

Suite 数值红灯（R2 逐胞腔判定、δ 畸变族均匀性）· h 一致广义特征值下界 · k>2 升阶 ·
凝聚 Schur 补核（mim-2 spec 明示可选）· LDLᵀ 分母膨胀可行性（E 级）。
