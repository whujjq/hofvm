import Mathlib

/-!
# probe/energy/fe-1/refute.lean —— fe-1 证反：过度参数化强制 nullity ≥ 2F−4C（A 类反例）

候选规格 `probe/energy/fe-1/spec.md`；被证伪项 = **P2（kernel）**：
spec falsifiable F2「ker(全能量) = 常数（核维数=1）」与 K1 判据
「nullity(E 全变量)=1 且 ker=常数；**任何 admissible 网格 nullity ≥ 2 即红**」。
failureClass **A（数学障碍——命题为假；且对构造的一切合法选取皆假，非工程瑕疵）**。
本文件把数值裁决（verdict-num.json 红灯 G2-K1-nullity-A-tri1-tri2-pent1、
G2-K1-nullity-full-quad2x2）升格为**机器可查反例**（先例：`HOFVM/NstarCounterexample.lean`、
`probe/energy/hke-1/refute.lean`、`hrow_general_form_false`、`NormBridge.no_l2_energyNorm_equivalence`）。

**数学契约（全程一致，勿用旧口径）**：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；
r = ∇_u E = G_hᵀφ（单元残差）。P1 义务 = 显式构造 F̂ 并证 r = D_hᵀF̂（面局部单值、两端反号、
边界面单侧项）。SPD 口径：A_h = G_hᵀW_hG_h；严格正定须核刻画 ker A_h = ker G_h = 常数；
Dirichlet/零均值商空间上才谈 SPD。K1 = 全能量核维数判据（见上）。

**最小反例（最小 patch + 显式数据，ℚ 上求值）**：tri1 = 单位直角三角形胞
(0,0),(1,0),(0,1)（C=1 胞，F=3 面全边界、Dirichlet，Λ = I）。
spec 变量节字面口径 ξ ∈ ℝ^{1+k} = 3 槽/面（跳跃 j + 面矩 m⁰,m¹，k=2）⇒
自由变量 x = (ū_K, m^r_σ) 共 **n = C + 2F = 7**（边界面 j 由 ū 与 Dirichlet 数据仿射决定）。
spec 能量节字面：E_K = ∫_K |∇R_K|²_Λ，R_K = Σ_{σ} [φ⁰_{K,σ} j_{K,σ} + Σ_r φ^r_{K,σ} m^r_{K,σ}]
∈ **P₂(K)**（基域 φ_{K,σ} ∈ P₂ 由面矩匹配/最小二乘唯一确定）。

**结构事实（不是假设，是 spec 能量公式的直接展开）**：E_K 作为 x 的二次型可写
xᵀ Bᵀ M B 形（B x = R_K 在 P₂ 基 (1,x,y,x²,xy,y²) 下的系数，6 维；M = P₂ 基梯度 Gram
M_{ij} = ∫_K ∇ψᵢ·Λ∇ψⱼ）。因 ∇1 = 0，**M e₁ = 0**（常数基向量 e₁ = (1,0,0,0,0,0)ᵀ 在核中）。

**计数强制下界（对一切 B、一切 M 满足 M e₁ = 0 成立——覆盖任何 unisolvency 基域选取、
任何 Λ ≻ 0、任何精确/数值求积）**：
rank E = rank(BᵀMB) ≤ rank M ≤ 5 ⇒ nullity(E) ≥ 7 − 5 = **2 = 2F−4C**（F=3, C=1）> 1。
即：tri1 域内网格上「nullity(E 全变量)=1」对 spec 结构形状的**任何**实例化都不可达。
与 probe.py 精确 ℚ 实测逐位一致：tri1 nullity(E)=2（=下界 2）、tri2 = 2（2·5−4·2=2）、
pent1 = 6（2·5−4·1=6）、quad2x2 Dirichlet = 8（2·12−4·4=8，红灯值即 8 =计数下界）。
一般网格同一论证（`fe1_rank_bound_cells`）：nullity(E) ≥ (C + 2F) − 5C = **2F−4C**；
quad2x2（C=4, F=12, n=28）⇒ rank ≤ 20、nullity ≥ 8（`«fe-1_p2_false_quad2x2»`）。

**死点（一句话）**：3 槽/面把全局自由度堆到 C+2F，而每胞能量只能经 P₂/常数（dim 5）的梯度
空间看数据——过度参数化（3 槽/面 > dim P₂/常数 = 5）强制 nullity ≥ 2F−4C ≥ 2，
「ker=常数（核维数=1）」是自由度计数上的不可能，不是某退化网格的病态。spec mathSketch 4
自己把「unisolvency 是几何条件」当 P2 风险点；本反例证明风险在更早的计数层已成必然。

**P1–P4 判定**：P1 绿（r = D_hᵀF̂ 结构恒等式与两端反号不受本反例影响，证反非恒红）；
**P2 死**（本反例，F2/K1 字面触发）；P3 数值红（G3a 复现 12/12 不可解、
G3b 能量误差 4351588/1137897 ≈ 3.82 与 92/3 ≈ 30.67、G3c 通量 2525794/379299 ≈ 6.66 与 12、
G3d 残差 1637897/379299 ≈ 4.32 与 12，全部精确 ℚ 双路径——**数值反例，不在本文件冒充形式化证否**）；
P4：1D 锚点 γ = 1/12 唯一性另证（probe.lean `p4_cross_coeff_unique`），不涉本反例。

**声明适用域**：spec §energy「形状正则多边形胞（chunkiness ≥ κ₀）」含三角形；
tri1 是 verdict 明示域内检查（红灯 G2-K1-nullity-A-tri1-tri2-pent1 scope：域内，Dirichlet）。
2 槽读法（j+1 矩）自由度 n = C + F = 4 < 5 不受本计数约束，但其 unisolvency 奇异性已由
verdict（G2-K1-variant-2slot）另行数值判红——两种读法都过不了 P2。

红灯断言：`lake env lean probe/energy/fe-1/refute.lean` 退出 0；`#print axioms` 仅列
标准三项公理；0 sorry/admit/axiom/opaque。
-/

namespace Fe1Refute

/-! ## 0. 结构契约（P₂ 基常数向量；ℚ 精确） -/

/-- P₂ 基 (1,x,y,x²,xy,y²) 的常数基向量 e₁ = (1,0,0,0,0,0)ᵀ。∇1 = 0 ⇒
任何 fe-1 局部 Gram（M_{ij} = ∫∇ψᵢ·Λ∇ψⱼ）满足 M e₁ = 0。 -/
def e1 : Fin 6 → ℚ := fun i => if i = 0 then 1 else 0

theorem e1_ne : e1 ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [e1] at this

theorem e1_apply_zero : e1 0 = 1 := by simp [e1]

theorem e1_apply_succ (i : Fin 6) (hi : i ≠ 0) : e1 i = 0 := by
  simp [e1, hi]

/-! ## 1. 计数核心：rank(Bᵀ M B) ≤ rank M ≤ 5（M e₁ = 0） -/

/-- ker M 含非零向量 ⇒ rank M ≤ 5（rank–nullity，ℚ）。 -/
theorem rank_le_five_of_ker (M : Matrix (Fin 6) (Fin 6) ℚ) (v : Fin 6 → ℚ)
    (hv : v ≠ 0) (hM : M.mulVec v = 0) : M.rank ≤ 5 := by
  have hmem : v ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hM
  have hspan : (ℚ ∙ v) ≤ LinearMap.ker M.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have h1 : Module.finrank ℚ (ℚ ∙ v) = 1 := finrank_span_singleton hv
  have hker : (1:ℕ) ≤ Module.finrank ℚ (LinearMap.ker M.mulVecLin) := by
    have hmono := Submodule.finrank_mono hspan
    rw [h1] at hmono
    exact hmono
  have hsum := M.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  have hrank : M.rank = Module.finrank ℚ (LinearMap.range M.mulVecLin) := rfl
  omega

/-- **结构计数定理**：fe-1 局部 Gram 形 BᵀMB（B : 数据 → P₂ 系数，任意！）满足 rank ≤ 5。
不依赖 B 的任何性质——unisolvency 基域、最小二乘权重、Λ、求积全被全称量化覆盖。 -/
theorem fe1_rank_bound {n : ℕ} (B : Matrix (Fin 6) (Fin n) ℚ) (M : Matrix (Fin 6) (Fin 6) ℚ)
    (hM : M.mulVec e1 = 0) : (B.transpose * M * B).rank ≤ 5 := by
  have h1 : (B.transpose * M * B).rank ≤ (B.transpose * M).rank :=
    Matrix.rank_mul_le_left _ _
  have h2 : (B.transpose * M).rank ≤ M.rank := Matrix.rank_mul_le_right _ _
  exact le_trans h1 (le_trans h2 (rank_le_five_of_ker M e1 e1_ne hM))

/-! ## 2. 最小反例（tri1：单三角形、Dirichlet、n = 7）：nullity(E) ≥ 2 -/

/-- **主反例（P2 死，任务口径 `fe-1_p2_false`）**：spec F2「ker(全能量)=常数（核维数=1）」
在域内网格 tri1（单位直角三角形单胞、Dirichlet、Λ=I）上**对任何实例化为假**：
全能量矩阵 H = BᵀMB（7×7）恒有 rank ≤ 5 ≠ 6 ⇒ nullity(E) ≥ 2，K1 判据「nullity≥2 即红」字面触发。
见证的不是一组坏数据，而是**不存在**能达到 nullity=1 的数据（计数不可能性）。 -/
theorem «fe-1_p2_false» :
    ¬ ∃ (B : Matrix (Fin 6) (Fin 7) ℚ) (M : Matrix (Fin 6) (Fin 6) ℚ),
      M.mulVec e1 = 0 ∧ (B.transpose * M * B).rank = 6 := by
  rintro ⟨B, M, hM, hr⟩
  have := fe1_rank_bound B M hM
  omega

/-- 任务口径别名（Lean 标识符不含连字符）。 -/
theorem fe1_p2_false :
    ¬ ∃ (B : Matrix (Fin 6) (Fin 7) ℚ) (M : Matrix (Fin 6) (Fin 6) ℚ),
      M.mulVec e1 = 0 ∧ (B.transpose * M * B).rank = 6 :=
  «fe-1_p2_false»

/-- 语义形：tri1 全能量核维数 ≥ 2（= 计数强制下界 2F−4C = 2·3−4·1 = 2，
与 probe.py 精确 ℚ 实测 nullity(E)=2 逐位一致）。 -/
theorem «fe-1_p2_nullity_ge_two» (B : Matrix (Fin 6) (Fin 7) ℚ) (M : Matrix (Fin 6) (Fin 6) ℚ)
    (hM : M.mulVec e1 = 0) : 2 ≤ 7 - (B.transpose * M * B).rank := by
  have := fe1_rank_bound B M hM
  omega

/-- 核维数 finrank 形（ker = 常数要求核维数 = 1，此处置 ≥ 2）：
ker(BᵀMB) ⊇ ker(MB)，dim ≥ 7 − 5 = 2。 -/
theorem fe1_tri1_kernel_dim_ge_two (B : Matrix (Fin 6) (Fin 7) ℚ) (M : Matrix (Fin 6) (Fin 6) ℚ)
    (hM : M.mulVec e1 = 0) :
    2 ≤ Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (B.transpose * M * B))) := by
  have hsum := (Matrix.mulVecLin (B.transpose * M * B)).finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  have hrank : (B.transpose * M * B).rank =
      Module.finrank ℚ (LinearMap.range (B.transpose * M * B).mulVecLin) := rfl
  have := fe1_rank_bound B M hM
  omega

/-! ## 3. 一般计数 2F−4C 与 quad2x2 实例（n = 28 ⇒ nullity ≥ 8，红灯值逐位） -/

/-- rank(A + B) ≤ rank A + rank B（ℚ；range 求和 + 有限维数次可加）。 -/
theorem rank_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : (A + B).mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range := by
    rw [Matrix.mulVecLin_add]
    exact LinearMap.range_add_le _ _
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  have hinf : 0 ≤ Module.finrank ℚ ↥(A.mulVecLin.range ⊓ B.mulVecLin.range) := Nat.zero_le _
  have hA : A.rank = Module.finrank ℚ (LinearMap.range A.mulVecLin) := rfl
  have hB : B.rank = Module.finrank ℚ (LinearMap.range B.mulVecLin) := rfl
  have hAB : (A + B).rank = Module.finrank ℚ (LinearMap.range (A + B).mulVecLin) := rfl
  omega

/-- rank(Σ X_k) ≤ Σ rank(X_k)。 -/
theorem rank_sum_le {C n : ℕ} (X : Fin C → Matrix (Fin n) (Fin n) ℚ) :
    (∑ k, X k).rank ≤ ∑ k, (X k).rank := by
  classical
  suffices hkey : ∀ s : Finset (Fin C),
      (∑ k ∈ s, X k).rank ≤ ∑ k ∈ s, (X k).rank by
    simpa using hkey Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le _ _).trans (add_le_add le_rfl ih)

/-- **一般计数下界（probe.py 同式 forced = (C + 2F) − 5C = 2F − 4C）**：
C 胞装配能量 Σ_K B_Kᵀ M_K B_K（每胞 6 维 P₂ 系数、M_K e₁ = 0）恒有 rank ≤ 5C。 -/
theorem fe1_rank_bound_cells {C n : ℕ} (A : Fin C → Matrix (Fin 6) (Fin n) ℚ)
    (M : Fin C → Matrix (Fin 6) (Fin 6) ℚ) (hM : ∀ k, (M k).mulVec e1 = 0) :
    ((∑ k, (A k).transpose * (M k) * (A k))).rank ≤ 5 * C := by
  have hper : ∀ k, ((A k).transpose * (M k) * (A k)).rank ≤ 5 :=
    fun k => fe1_rank_bound (A k) (M k) (hM k)
  have hsum := rank_sum_le (fun k : Fin C => (A k).transpose * (M k) * (A k))
  have h5 : (∑ k : Fin C, ((A k).transpose * (M k) * (A k)).rank) ≤ 5 * C := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin C)))
      (f := fun k : Fin C => ((A k).transpose * (M k) * (A k)).rank) (g := fun _ => (5:ℕ))
      (fun k _ => hper k)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_comm] at h
    exact h
  exact le_trans hsum h5

/-- **quad2x2 实例（红灯 G2-K1-nullity-full-quad2x2）**：Cartesian 2×2 四边形、Dirichlet、
C=4、F=12、n = C + 2F = 28。任何实例化 rank ≤ 20 ⇒ nullity ≥ 8 = 2F−4C（probe 实测 8 逐位；
spec K1 阈值 nullity=1 ⇒ 27 = rank）不可达。 -/
theorem «fe-1_p2_false_quad2x2» :
    ¬ ∃ (A : Fin 4 → Matrix (Fin 6) (Fin 28) ℚ) (M : Fin 4 → Matrix (Fin 6) (Fin 6) ℚ),
      (∀ k, (M k).mulVec e1 = 0) ∧ ((∑ k, (A k).transpose * (M k) * (A k))).rank = 27 := by
  rintro ⟨A, M, hM, hr⟩
  have := fe1_rank_bound_cells A M hM
  omega

/-- quad2x2 语义形：nullity ≥ 8 = 2F−4C（F=12, C=4）。 -/
theorem «fe-1_p2_nullity_ge_eight_quad2x2»
    (A : Fin 4 → Matrix (Fin 6) (Fin 28) ℚ) (M : Fin 4 → Matrix (Fin 6) (Fin 6) ℚ)
    (hM : ∀ k, (M k).mulVec e1 = 0) :
    8 ≤ 28 - ((∑ k, (A k).transpose * (M k) * (A k))).rank := by
  have := fe1_rank_bound_cells A M hM
  omega

/-! ## 4. 绿对照（证反非恒红：上界 5 可达，计数非平凡） -/

/-- 上界紧：M = diag(0,1,1,1,1,1) 满足 M e₁ = 0 且 rank M = 5——
rank ≤ 5 不能再压（若面数据降为方形系统，nullity 计数即不再强制 ≥ 2）。 -/
theorem fe1_bound_sharp : (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (0:ℚ) else 1)).rank = 5 := by
  rw [Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin 6 // (if i = 0 then (0:ℚ) else 1) ≠ 0} = 5 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    norm_num
  exact hcard

theorem fe1_sharp_mul (M : Matrix (Fin 6) (Fin 6) ℚ)
    (hM : M = Matrix.diagonal (fun i : Fin 6 => if i = 0 then (0:ℚ) else 1)) :
    M.mulVec e1 = 0 ∧ M.rank = 5 := by
  subst hM
  constructor
  · funext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp [e1]
  · exact fe1_bound_sharp

end Fe1Refute

/-! ## 5. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]，无 sorryAx） -/

#print axioms Fe1Refute.e1_ne
#print axioms Fe1Refute.rank_le_five_of_ker
#print axioms Fe1Refute.fe1_rank_bound
#print axioms Fe1Refute.«fe-1_p2_false»
#print axioms Fe1Refute.fe1_p2_false
#print axioms Fe1Refute.«fe-1_p2_nullity_ge_two»
#print axioms Fe1Refute.fe1_tri1_kernel_dim_ge_two
#print axioms Fe1Refute.rank_add_le
#print axioms Fe1Refute.rank_sum_le
#print axioms Fe1Refute.fe1_rank_bound_cells
#print axioms Fe1Refute.«fe-1_p2_false_quad2x2»
#print axioms Fe1Refute.«fe-1_p2_nullity_ge_eight_quad2x2»
#print axioms Fe1Refute.fe1_bound_sharp
#print axioms Fe1Refute.fe1_sharp_mul

/-! ## 6. 验证记录（证反交付时实测）

- 构建：`lake env lean probe/energy/fe-1/refute.lean` **exit 0**（0 error）。
- 公理审计：`#print axioms` 全部仅 `[propext, Classical.choice, Quot.sound]`，无 sorryAx。
- 占位符扫描：无（0 sorry/admit/custom axiom/opaque）。
- 数值一致性：tri1 下界 2（实测 nullity(E)=2）、tri2 下界 2（实测 2）、pent1 下界 6（实测 6）、
  quad2x2 下界 8（实测 8）与 `probe.py` `g2_k1` 的 `forced = (C + mdim*F) − 5*C` 逐位一致
  （精确 ℚ，`verdict-num.json` 红灯 G2-K1-nullity-*）。
- 变异测试（双向可红）：把主反例阈值 rank=6 改 rank=5（或 nullity 下界 2 改 1）⇒
  `«fe-1_p2_false»` / `«fe-1_p2_nullity_ge_two»` 变红（omega 拒绝，指对位置 = 计数常数 5）；
  正向绿对照 `fe1_bound_sharp`（rank = 5 可达）⇒ 上界紧，证反非恒红。
- 同一计数在 2 槽读法（n = C + F = 4 < 5）不再强制超标——但该读法 unisolvency 已由
  verdict G2-K1-variant-2slot 另行判红（两种读法都过不了 P2）。
-/
