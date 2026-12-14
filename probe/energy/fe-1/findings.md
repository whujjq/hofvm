# fe-1 Lean 形式化验证 findings（面矩 enrichment 能量，P2-exact Gram + 面-面交叉项）

日期：2026-03 · 验证者：mimo-lean-verifier-fe1 · 候选：probe/energy/fe-1（spec.md + proof-sketch.md）
契约口径（全程一致）：z = G_h u · φ = ∂E/∂z · r = ∇_u E = G_hᵀφ · P1 义务 = 显式 F̂ 且 r = D_hᵀ F̂。
**未使用「F = ∂E/∂u」旧口径**（F̂ = −φ|跳跃，命名全部按 z/G_h/φ/r/D_h）。

## 0. 验证结论（总）

| 项 | 结果 |
|---|---|
| `lake env lean probe/energy/fe-1/probe.lean` | **exit 0**（lean-output.txt） |
| 定理数 | 26（#print axioms 全量审计） |
| 公理 | **26/26 仅 [propext, Classical.choice, Quot.sound]** |
| 占位符 | **0**：grep sorry/admit/axiom 无命中；0 "declaration uses sorry" 警告 |
| 变异测试 | **M1 KILLED**：a1d 交叉系数 1/12→1/20 ⇒ p3_a1d_reproduction 变红、指对曲率矩系数（mutation-test.log） |
| 假设处理 | 一律 binder（variable/include in）；hGK/hW/Loewner 均为条件定理，上报按 binder 标注 |

## 1. fe-1 实际方程的例化（非简化替身）

spec energy 节逐字进 Lean：E(ū,m) = ½ Σ_K E_K，E_K = Σ_{σ,τ∈E_K} ξ_{K,σ}ᵀ G^K_{στ} ξ_{K,τ}，
ξ_{K,σ} = (ε_{Kσ} j_σ, m_σ)。Lean 载体：
- 局部面指标 `lface : Cell → Fin 4 → Face`（每胞 x⁻/x⁺/y⁻/y⁺ 四面 = E_K 面集）；
- 分量 `Comp := Option (Fin 2)`（none = 跳跃 j，some r = 面矩 m^r，k=2 enrichment）；
- **局部 Gram 块** `GK c : Matrix (Fin 4 × Comp) (Fin 4 × Comp) ℝ`（12×12 局部空间，
  σ≠τ 非对角块 = 面-面交叉项；非全空间替身）；
- `sgnL`：跳跃分量带 ε_{Kσ} = G_h σ c（两端反号进 ε 结构），面矩分量两侧同号共享；
- `Eu`：½ Σ_c (ξ_c ᵀ G^K ξ_c)；`phi`：显式收缩式（不借 ∂ 记号冒充）；
  `fhat := −phi|跳跃`；`rvec := G_hᵀ phi|跳跃`。
网格基座 = 2D Cartesian 周期张量网格（anq-1 同款，组合引理逐字复用）。

## 2. P1（r = D_hᵀ F̂，无条件证）

- **p1_r_eq_DhT_fhat**：r = D_hᵀ F̂（F̂ = −φ|跳跃 显式、面局部单值）——G_h = −D_h 结构恒等式 ✓
- p1_two_end_antisym：D_h 行 src 端 +1 / tgt 端 −1 / 其余 0（两端反号）✓
- p1_cell_balance：逐胞 FV 通量差形 r(c) = F̂ˣ(c) − F̂ˣ(c₁−1) + F̂ʸ(c) − F̂ʸ(c₂−1) ✓
- p1_sum_zero：1ᵀr = 0（无源相容）✓
- p1b_boundary_row_zero/row_last/single/load_split：边界面单侧项（1D 开链影子，ĝ 进荷载侧）✓
- p1_moment_balance：面矩驻值 ∂E/∂m^r_σ = φ(f, some r) = 两侧胞局部 Gram 导数之和（逐面平衡）✓

## 3. P2（ker A_h = ker G_h = 常数；binder 显式）

- p2_kerGh_eq_const：ker G_h = 常数（ZMod 平移归纳，构造级、无赌注）——**无条件证** ✓
- p2_kerA_eq_kerG + p2_kernel_char：ker A_h = ker G_h = 常数（A_h = G_hᵀW_h G_h 链式作用形；
  **binder hW : W_h.PosDef**）✓
- **p2_full_energy_kernel**（主战场）：E = 0 ↔ u 常数 ∧ m = 0（**binder hGK : 局部 Gram 块 PosDef**
  = unisolvency + Λ≻0 的离散侧；链：E=0 ⇒ 每胞 ξ_K=0 ⇒（关联覆盖 + ε=±1 非零 + 退化面 j=0 自动）
  j=0 ∧ m=0 ⇒（连通）u 常数；核维数 = 1）✓
- p2_condensed_kernel：(∃m, E(u,m)=0) ↔ u 常数（凝聚 ker A = {0}）✓
- p2_zero_mean_spd：零均值商空间 SPD（Σū=0 ∧ E=0 ⇒ ū=0 ∧ m=0）✓
- p2_stability_generalized：**均匀稳定（广义特征值口径）**——Loewner 序 binder
  （W_h − αH_h ⪰ 0、βH_h − W_h ⪰ 0，H_h = 参考离散 H1/Gram）⇒ 广义 Rayleigh 商界
  α·(zᵀH_hz) ≤ zᵀW_hz ≤ β·(zᵀH_hz)。**未用裸欧氏 λ_min**（契约要求）；h 一致常数 α>0 由 binder 承载 ✓

## 4. P3（复现定理）

- p3_cross_terms_coeff：spec 加粗式逐字：(δ²ū)(δ²v̄)/(12h) = (1/12h)[j₊j'₊ + j₋j'₋] −
  (1/12h)[**j₊j'₋** + **j₋j'₊**]（粗体 = 面-面交叉项，系数 −1/(12h)）✓
- p3_cell_integral_exact：∫_{x−h/2}^{x+h/2} p'q' = h·p'(x)q'(x) + (h³/12)p''q''（deg ≤ 2 逐项精确）✓
- **p3_cell_reproduction**：spec 1D 闭式锚点逐字恒等——∫_胞 p'q' = (u₊−u₋)(v₊−v₋)/(4h) +
  (δ²u)(δ²v)/(12h)，**误差恒零**（p,q ∈ P₂ 任意）✓
- p3_a1d_reproduction：规范锚 a1d（γ=1/12）逐胞精确（a1d 形式 = 锚点形式）✓
- p3_reproduction_global：Σ_N 胞 = ∫_0^{Nh} p'q'（区间可加）✓

## 5. P4（零自由参数）

- **p4_cross_coeff_unique**：对一切 p,q ∈ P₂ 逐胞精确再现 ⇒ γ = 1/12（唯一强制；
  反证例 p=q=x²、x=0、h=1 即钉死）——交叉系数 −1/(12h) 无手调自由度；P4 = ∅ ✓

## 6. 已知缺口（如实标注，不虚报）

| 缺口 | 分类 | 说明 |
|---|---|---|
| 通量级复现 F_σ(ū_p) = −∫_σ Λ∇p·n（P₂ Gram 的 Riesz 表示） | B（形式化成本） | 需 Gram/Riesz 表示机械；spec consistency 通量级条目留待后续探针 |
| 凝聚权重 W_h 的 Schur 补代数（m 静态凝聚显式矩阵） | B | ker 侧已由 p2_full_energy_kernel/p2_condensed_kernel 承载；Schur 补矩阵恒等式未展开 |
| 一般多边形胞 + 环三角形求积块的具体 G^K 数值 | D（缺库/构造输入） | 探针在抽象局部 Gram 块（binder PosDef）层证结构定理；数值例化属数值波 |
| 2D 混合块张量合成（anq-1 同族） | B | 张量积组合代数，数学无障碍 |

## 7. 工程教训（本轮新增，已记 proof_attempts.local.jsonl）

1. Lean 4.35：`variable`/`include` 只对**语句中出现**的变量自动绑定；仅证明体使用的假设
   必须 `include hGK in` 显式拉入（section 也一样）。
2. `/-- doc -/` 后跟 `variable` 或 `include` 会解析报错（"expected lemma"）——这两类命令前
   只能用普通注释 `/- -/`。
3. rw/kabstract 对「矩阵应用片段」模式（如 `(Wh - α • Hh) ?i ?j`）会报
   "not type-correct under implicit transparency"——改用**整形状等式**（sum_congr 组装 +
   整条 LHS 形状 rw）或 `simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]`。
4. `tac1; tac2` 在 tac1 已闭合目标时报 "No goals"——用分开的 `all_goals tac1` / `all_goals tac2`。
5. ℕ 下标规范化：`n+1-1` ≠ `n`、`n+1+1` ≠ `n+2` 同法匹配——`simp only [Nat.add_sub_cancel]`
   + 引理陈述用原始下标形状（`pseq ... (n + 1 + 1)`）。
6. `push_cast` 不关 refl 目标；`((0:ℝ)*h)` 与 `↑0 * h` 语法不同——用 `norm_num` 或 simp 引理名。

## 8. 交付物清单

- probe/energy/fe-1/probe.lean（26 定理，exit 0）
- probe/energy/fe-1/lean-output.txt（buildLog：lake env lean 全量输出 + exit=0 + 公理审计）
- probe/energy/fe-1/mutation-test.log（M1 KILLED 证据）
- probe/energy/fe-1/proof-sketch.md（mathSketch 补全，规则 1）
- probe/energy/fe-1/findings.md（本文件）
- probe/energy/fe-1/proof_attempts.local.jsonl（本轮工程失败记录；**未写 research/lean/proof_attempts.jsonl**，
  留待 Judge 聚合）
