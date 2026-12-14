# anq-1 Lean 形式化验证 findings（LEAN verifier）

产物：`probe.lean`（27 条定理，`lake env lean` **exit 0**）、`lean-build.log`（编译输出，全绿）、
`mutation-test.log`（变异 KILLED 记录）、`proof_attempts.local.jsonl`（失败记录 4 行，待 Judge 聚合）。
公理审计：27 条 `#print axioms` 全部 **仅 [propext, Classical.choice, Quot.sound]**；0 sorry/admit/自定义 axiom/opaque。

**总判：partial**（P1/P2/P4 全绿、P3 1D 锚全链绿；P3 的 2D 张量合成组合代数未闭合，B 类，留给续作探针）。

## 1. P1 —— r = D_hᵀ F̂ incidence 分解：全绿（含混合块）

- **p1_r_eq_DhT_fhat**：r = G_hᵀφ，F̂ = −φ，G_h = −D_h 逐字 ⇒ **r = D_hᵀ F̂**（结构恒等式，
  契约口径 z/G_h/φ/r/D_h，未用「F=∂E/∂u」）。
- **p1_cell_balance**：逐胞展开 = 有限体积通量差形式
  r(i,j) = F̂ˣ(i,j) − F̂ˣ(i−1,j) + F̂ʸ(i,j) − F̂ʸ(i,j−1)（面局部单值、出面 +F̂、入面 −F̂）。
- **p1_two_end_antisym**：D_h 行 src 端 +1、tgt 端 −1、其余 0 ⇒ 两端反号来自 G_h 的关联符号
  结构、**与 W 块结构无关**（aug-cond 两侧定标死因的正面对照）。
- **p1_phi_blocks**：混合块只耦合 x/y 面的 φ：φ^x = W^{xx}z^x + W^{xy}z^y（显式读出）。
- **p1_sum_zero**：1ᵀr = 0（每面关联符号和为零的组合源头）。
- **P1 ④ 边界面**（1D 开链影子）：p1b_boundary_row_zero/last（边界行单非零）、
  p1b_boundary_single（单侧进 K）、p1b_load_split（r = A u − GᵀW ĝ，ĝ 进荷载侧）。

## 2. P2 —— ker A_h = ker G_h = 常数：全绿（binder 显式）

- **p2_kerGh_eq_const**（构造级，无 binder）：z=0 ⇒ 逐行/列平移不变 ⇒ 全局常数
  （ZMod 平移归纳 const_of_shift/const2_of_shift，无 unisolvency 赌注）。
- **p2_kerA_eq_kerG**（binder `W.PosDef`）：uᵀA_h u = (G_h u)ᵀW(G_h u)（quad_eq）⇒
  ker A_h = ker G_h；**p2_kernel_char** 合成：A_h u = 0 ↔ u = 常数（周期 = PSD + 常数核）。
- **p2_psd**（binder `W.PosSemidef`）：E = ½zᵀWz ≥ 0；**p2_E_zero_iff**（binder `W.PosDef`）：E=0 ↔ 常数。
- 均匀稳定广义特征值界 [λ_min(Λ),λ_max(Λ)]：构造级（逐 Gauss 点二次型界求和），其点态前提
  即假设、单列定理属同义反复——不设独立定理，F4 留给数值波（数值波已双侧 0.000e+00 越界 ✓）。
- E 取 **E := ½zᵀWz** 口径（与数值波 findings §1 factor-2 采纳口径一致）。

## 3. P3 —— 复现：1D 锚（= 逐向张量因子）全链绿；2D 张量合成未闭合（B）

已证（全 ℚ/ℝ 代数 + intervalIntegral 精确积分）：
矩规则 **p3_moment_even/odd**（∫t^{2k}=h^{2k+1}/(4^k(2k+1))、奇次为零）·
胞平均 **p3_cell_average** · 逐胞能量恒等式 **p3_cell_energy**（2 点 Gauss 定标）·
反平均映射复现 **p3_recon_exact/p3_recon_quadratic**（窗口胞平均 → (p,p′,c₂)，逐向张量因子）·
跳量-导数桥 **p3_jump_exact** · 通量精确 **p3_flux_exact**（W^1D 面模板 = p′(面心)）·
残差精确 **p3_residual_exact**（F̂ᴿ−F̂ᴸ = −h·p″ = −∫div∇p）。
未闭合：2D 张量积合成（rank-1 张成 + 双指标重排）——组合代数（B 形式化成本），
非数学障碍（数值波 F1 已证能量级 Q₂ 含混合块 ℚ 精确）；续作依赖 p3_recon_exact 两次复合。

## 4. P4 —— 零手调参数：全绿

- **p4_gamma_unique**：逐胞恒等式对一切 a 强制 **γ = 1/12**（系数唯一解，op1-hunt 反例 B 对账）。
- **p4_W1D_stencil**：W^1D = (1/(6h))tridiag(1,4,1) 面模板逐字实现（周期链，含 n=1,2 退化）。

## 5. 变异测试

**KILLED ✓**：recon1d 反平均修正常数 /24→/20 ⇒ p3_recon_exact 变红，残余 goal 逐字显示
`(A + C*(-1/10), …) = (A + C*(-1/12), …)`（指对位置）；改回后复跑 exit 0。详见 mutation-test.log。

## 6. 工程教训（proof_attempts.local.jsonl 已录 4 行）

① Mathlib v4.35 的 `CStarMatrix` HMul 实例会抢注 `Matrix` 的 `*`，与 `Matrix.mulVec_mulVec`
陈述实例不一致 ⇒ A_h 改链式作用形绕开；② `volume` ≠ `MeasureTheory.volume`，积分引理一律测度多态；
③ `rw [if_pos h]` 的隐式分支被首匹配钉死 ⇒ 多 ite 案例用 `simp_all`；④ `simpa using` 对
Nat.cast 形态差（↑(2k+1) vs ↑(2k)+1）会把待证式化简成 True ⇒ 用 `exact_mod_cast`。
