# hke-1 proof-sketch（规则 1：脱离 Lean 的数学论证）

契约口径（全程一致）：`z = G_h u`（有向面变量）· `φ = ∂E/∂z`（面共轭）· `r = ∇_u E = G_hᵀφ`（单元残差）。
P1 要求显式构造 `F̂` 并证 `r = D_hᵀ F̂`；禁用「F=∂E/∂u」旧口径。

## 0. 全局未知与面组（spec §2）

- 全局未知 `u = (u_ν : V) ⊕ (a_{σ,j} : E×Fin m) ⊕ (b̃_{K,j} : C×Fin b)`（m = k−1 边矩/边；b = 泡矩数）。
- 面组 `z = (δ_σ, a_{σ,1..m})_{σ∈E} ⊕ (b̃_{K,j})`，`δ_σ = u_tailσ − u_headσ`（有向）。
- **G_h 是纯关联算子**：δ 行 = (0,±1) 关联行（尾 +1、头 −1）；边矩行、泡矩行 = 单位行。
  矩匹配（重构 J_q）不在 G_h 里，在 Gram `M_K = Σ_q ω_q J_qᵀΛ_qJ_q` 里。

## 1. P1：r = D_hᵀ F̂（结构恒等式，链式法则不直接给出）

记 `z := G_h u`，`W := Σ_K M_K`（装配 Gram，逐胞支撑：`M_K` 在 K 的面组分量外为零行），
`E = ½ zᵀ W z`，`E_K = ½ d_Kᵀ M_K d_K`（d_K = z|_K 面组限制）。

**(a) 面共轭 φ**：`φ := W z`（= ∂E/∂z，方向导数刻画：`d/dt E(z+t w)|₀ = φ·w`，W 对称）。

**(b) 显式构造 F̂（面局部单值）**：
`F̂_l := Σ_{K ∈ cellsOf l} (M_K z)_l`，其中 cellsOf((σ,i)) = 包含 σ 的胞、cellsOf((K,j)) = {K}。
逐胞通量 `F_{K,l} := (M_K z)_l` 只依赖 K 的面组分量（Gram 局部性）⇒
`φ_l = Σ_K F_{K,l} = Σ_{K∈cellsOf l} F_{K,l} = F̂_l`（**F̂ = φ，每面一个数**；两胞的 ∂E_K/∂δ 合成
单值面通量，边界面 cellsOf = {K} 单侧项）。

**(c) r = D_hᵀ F̂**：`r = G_hᵀ φ = G_hᵀ F̂`（D_h := G_h，纯 (0,±1/1) 关联）。逐行展开（这才是
链式法则不给出的部分）：
- 顶点行：`r_ν = Σ_σ δRow(σ,ν)·F̂_{(σ,0)} = Σ_{σ: tail=ν} F̂_σ − Σ_{σ: head=ν} F̂_σ`
  （**两端反号**：同一 F̂_σ 在尾端 +1、头端 −1；两点贡献和 0）。
- 边矩行：`r_{(σ,j)} = F̂_{(σ,j+1)} = Σ_{K∋σ} F_{K,(σ,j+1)}`（**两胞平衡** F_K + F_L；边界面单侧）。
- 泡矩行：`r_{(K,j)} = F̂_{(K,j)}`（单胞方程）。

**(d) 全局守恒**：`Σ_ν r_ν = Σ_σ F̂_σ·(Σ_ν δRow(σ,ν)) = 0`（行和零 telescope）。

## 2. P2：ker A_h = ker G_h = 常数（binder 显式；Neumann/周期=PSD+常数核）

`A_h u := G_hᵀ(W(G_h u))`。binder（物理来源写明，绝不当无条件 pass）：
- **hMk_psd**：逐胞 `M_K ⪰ 0`（Λ_q ⪰ 0、ω_q > 0）；
- **hMk_pos**（unisolvency 定理 U 的能量读法）：`dᵀM_K d = 0 ⇒ d|_{onK K} = 0`
  （E_K=0 ⇔ ∇p_K=0 ⇔ d=0，spec §6.2；证明 = 定理 U + Λ ≻ 0 + 求积，**本轮作 binder**）；
- **hMk_local**：`M_K` 在 K 的面组分量外零行（J_q 列支撑）；
- **hMk_sym**：`M_K` 对称（Hessian 一致性）；
- **hcover**：每个面组分量属于某胞（无悬边）；
- **hconn**：图连通（`f∘tail = f∘head 处处 ⇒ f 常数`）。

推导链（无新增假设）：
1. `zᵀW z = Σ_K zᵀM_K z ≥ 0`（A_h 半正定 = W 半正定）；
2. `= 0 ⇒ 逐胞 zᵀM_K z = 0 ⇒ z|_K = 0 ⇒ z = 0`（覆盖）⇒ **W ≻ 0**；
3. `uᵀA_h u = (G_h u)ᵀ W (G_h u)` ⇒ **ker A_h = ker G_h**；
4. `ker G_h`：δ 行 ⇒ u_tail=u_head 处处 ⇒ hconn ⇒ 顶点常数 c；边矩/泡矩行 ⇒ 矩未知量 = 0
   ⇒ **ker A_h = ker G_h = span{(1_V,0,0)}**。

**SPD 口径**：对称=W 对称、半正定=W ⪰ 0 已证；**严格正定只在零均值商空间/Dirichlet 固定常数上谈**
（`u ≠ 0 ∧ u ⊥ 1 ⇒ uᵀA_h u > 0`，需 `Nonempty V`）。周期/Neumann 读法 = PSD + 1 维常数核。
**均匀稳定（对参考 H1/Gram 广义特征值下界 h 一致）本轮不主张**——裸欧氏 λ_min 不作数。

## 3. P3：复现（定理 U ⇒ R(D(u)) = u ⇒ 能量精确）

抽象矩匹配链（系数空间 Fin n = dim P_k 局部；Mom = 矩映射；Crec = 重构）：
- 矩条件满足（重构定义）：`Mom(Crec d) = d`；
- 定理 U（unisolvency，**binder hinj**：Mom 单射）⇒
  `Mom(Crec(Mom c) − c) = 0 ⇒ Crec(Mom c) = c` —— **复现 R(D(u)) = u**；
- ⇒ 逐求积点 `∇p(x_q) = J_q c = ∇u(x_q)` ⇒
  `E_h(Mom c) = ½ Σ_q ω_q ∇u(x_q)ᵀΛ_q∇u(x_q)`（**能量匹配**，离散能量 = 真能量密度求积）；
- 求积精确（**binder hquad**：deg Q ≥ 2(k−1)+deg Λ ⇒ 求积=积分）⇒ `E_h = ½∫∇uᵀΛ∇u` 精确。
  （求积误差界 = G4/T4 同族缺口，**D 类**，binder 如实标注。）

## 4. P4：参数清单（空）

能量只含几何定标（q_m/φ_j 规范基、次数精确求积）；F̂ := W z 是 E 的面共轭，**无独立通量参数、
无稳定化项**——P2 核刻画在零稳定项下成立（unisolvency 顶替稳定化，spec §6.2「稳定项：不需要」）。

## 5. 变异点（spec §11 与本探针对应）

| 变异 | 应变红 |
|---|---|
| δ 行 (1,−1) 改 (1,1) 或 (1,0) | P1 两端反号 / 顶点残差行展开 / 全局守恒 |
| 删泡矩 / 删最高边矩 | P3 复现（unisolvency 失效 → hinj 不可 discharge，数值侧 U-det 红） |
| 求积降一点 | P3 能量匹配（数值侧；Lean 侧 hquad binder 不可 discharge） |
| Λ_q 改非 SPD | hMk_psd/hMk_pos（P2 半正定红） |
