import Mathlib

/-!
# probe/energy/hke-1/refute.lean —— hke-1 反例（机器可查，ℚ 显式数据）

候选规格：`probe/energy/hke-1/spec.md`。数值裁决红灯（probe.py g2，ℚ 精确 rank）：
quad1-k3 单胞 nullity=3、quad2-k3 双胞 =2、pent1-k3 =6（阈值 =1，F3 判死条款字面触发）。
本文件把红灯升格为 Lean 反例，死点在候选**声明适用域内**（spec §1：一般多边形 k≥3；
spec §2 显式覆盖「四边形 k=3：3+8+0=11≥9 —— 冗余，重构取最小范数左逆」）：

**死的是 P2 门（核刻画 / SPD 口径）**，两处字面主张：

1. **spec F3「全局核维数 = 1（ker A = 常数）」死**：最小 patch = 单位方形四边形 k=3 单胞
   （12 DOF = 4 顶点 + 8 边矩，Λ = I），装配矩阵 `quadA`（ℚ 精确，与 probe.py g2 同一
   hke_core.Patch 构造）满足 rank=9、nullity=3：除常数模 `constMode` 外还有**两个纯边矩
   不可见数据模** `momMode1`/`momMode2`（顶点分量全零）。`«hke-1_p2_false»`：ker A 不被
   span{常数} 包含；`«hke-1_p2_nullity_ge_three»`：三个核向量线性无关 ⇒ nullity ≥ 3 ≠ 1。
   `«hke-1_p2_zeroMean_spd_false»`：`momMode1` 顶点均值为零 ⇒「零均值商空间上 SPD」也救不回。

2. **spec §6.2「M_K ≻ 0（面坐标下严格正定）」死**：数据坐标 Gram `quadM`（同构造 ℚ 精确）有
   `quadM · momMode1 = quadM · momMode2 = 0`，`«hke-1_p2_M_posDef_false»`：∃ d ≠ 0 使
   dᵀ M d = 0。根因是 §6.2 推演「E_K=0 ⇔ (δ,a,b̃)=0 ⇒ M_K ≻ 0」的最后一步对**冗余数据**不成立：
   E_K=0 只给出 d ∈ ker R（R = 最小范数左逆），不给出 d = 0 —— 定理 U（数据映射单射）是
   **单向**的，推不出重构单射。`hke1_recon_invisible` 把死因证成结构定理：**任何**ℚ-线性
   重构 (Fin 12 → ℚ) →ₗ (Fin 10 → ℚ)（12 数据槽 → dim P₃ = 10 系数）都有非零不可见模，
   与左逆选取无关（最小范数左逆不豁免）。

**P1–P4 门归属**：P1（守恒/面局部分解）probe.py g1 干净态全绿、变异 M1/M2 可红 —— 不死；
P3（复现）数据映射仍单射（rank 9 = dim P₃/ℝ，一致数据复现精确）—— 不死；P4（参数空）不涉。
**P2 独死**，且 F3 是 spec §10 自己列出的判死条款（nullity ≠ 1 ⇒ 死）。

**对照（变异纪律：红灯须能变绿）**：三角形子域全绿（tri1/tri2-k3、tri1-k4 nullity=1；U-det
普正常数 × area^14 散布 0）——三角形数据恒为方形系统（(k²+3k)/2 计数恒等），无不可见模。
若声明域收窄到「三角形网格 k≥3」本反例即出域，候选可救（见文末修补方向）。

红灯纪律：本文件 0 sorry、无自定义 axiom；`lake env lean probe/energy/hke-1/refute.lean`
退出 0；文末 `#print axioms` 仅标准三项。
数据来源：hke_core.Patch 单位方形 k=3（rank=9, nullity=3），A·momMode1=A·momMode2=
A·constMode=0、M·momMode1=M·momMode2=0（sympy 精确 ℚ 复核，probe.py g2 同构造）。
-/

namespace Hke1.Refute

set_option maxHeartbeats 400000

/-! ## 0. 显式数据（单位方形四边形 k=3 单胞；ℚ 精确，hke_core.Patch 构造） -/

/-- 单胞装配矩阵 A = Sᵀ M S（12×12：顶点 4 + 边矩 8），Λ = I，k = 3。 -/
def quadA : Fin 12 → Fin 12 → ℚ := fun _i j =>
  (![
  ![(2:ℚ)/3, (-1:ℚ)/6, (-1:ℚ)/3, (-1:ℚ)/6, (-1:ℚ)/4, (0:ℚ), (1:ℚ)/4, (0:ℚ), (1:ℚ)/4, (0:ℚ), (-1:ℚ)/4, (0:ℚ)],
  ![(-1:ℚ)/6, (2:ℚ)/3, (-1:ℚ)/6, (-1:ℚ)/3, (-1:ℚ)/4, (0:ℚ), (-1:ℚ)/4, (0:ℚ), (1:ℚ)/4, (0:ℚ), (1:ℚ)/4, (0:ℚ)],
  ![(-1:ℚ)/3, (-1:ℚ)/6, (2:ℚ)/3, (-1:ℚ)/6, (1:ℚ)/4, (0:ℚ), (-1:ℚ)/4, (0:ℚ), (-1:ℚ)/4, (0:ℚ), (1:ℚ)/4, (0:ℚ)],
  ![(-1:ℚ)/6, (-1:ℚ)/3, (-1:ℚ)/6, (2:ℚ)/3, (1:ℚ)/4, (0:ℚ), (1:ℚ)/4, (0:ℚ), (-1:ℚ)/4, (0:ℚ), (-1:ℚ)/4, (0:ℚ)],
  ![(-1:ℚ)/4, (-1:ℚ)/4, (1:ℚ)/4, (1:ℚ)/4, (13:ℚ)/10, (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)/5, (0:ℚ), (0:ℚ), (0:ℚ)],
  ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (-5:ℚ)/4, (0:ℚ), (0:ℚ)],
  ![(1:ℚ)/4, (-1:ℚ)/4, (-1:ℚ)/4, (1:ℚ)/4, (0:ℚ), (0:ℚ), (13:ℚ)/10, (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)/5, (0:ℚ)],
  ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4],
  ![(1:ℚ)/4, (1:ℚ)/4, (-1:ℚ)/4, (-1:ℚ)/4, (1:ℚ)/5, (0:ℚ), (0:ℚ), (0:ℚ), (13:ℚ)/10, (0:ℚ), (0:ℚ), (0:ℚ)],
  ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (-5:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4, (0:ℚ), (0:ℚ)],
  ![(-1:ℚ)/4, (1:ℚ)/4, (1:ℚ)/4, (-1:ℚ)/4, (0:ℚ), (0:ℚ), (1:ℚ)/5, (0:ℚ), (0:ℚ), (0:ℚ), (13:ℚ)/10, (0:ℚ)],
  ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4]
  ] : Fin 12 → Fin 12 → ℚ) 0 j

/-- 单胞数据坐标 Gram M（面坐标：δ 4 + 边矩 8），spec §3 的 M_K。 -/
def quadM : Fin 12 → Fin 12 → ℚ := fun _i j =>
  (![
  ![(7:ℚ)/24, (-1:ℚ)/24, (-5:ℚ)/24, (1:ℚ)/24, (0:ℚ), (0:ℚ), (1:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (-1:ℚ)/4, (0:ℚ)],
  ![(-1:ℚ)/24, (7:ℚ)/24, (-1:ℚ)/24, (5:ℚ)/24, (-1:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ)],
  ![(-5:ℚ)/24, (-1:ℚ)/24, (7:ℚ)/24, (1:ℚ)/24, (0:ℚ), (0:ℚ), (-1:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)/4, (0:ℚ)],
  ![(1:ℚ)/24, (5:ℚ)/24, (1:ℚ)/24, (7:ℚ)/24, (-1:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ)],
  ![(0:ℚ), (-1:ℚ)/4, (0:ℚ), (-1:ℚ)/4, (13:ℚ)/10, (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)/5, (0:ℚ), (0:ℚ), (0:ℚ)],
  ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (-5:ℚ)/4, (0:ℚ), (0:ℚ)],
  ![(1:ℚ)/4, (0:ℚ), (-1:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (13:ℚ)/10, (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)/5, (0:ℚ)],
  ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4],
  ![(0:ℚ), (1:ℚ)/4, (0:ℚ), (1:ℚ)/4, (1:ℚ)/5, (0:ℚ), (0:ℚ), (0:ℚ), (13:ℚ)/10, (0:ℚ), (0:ℚ), (0:ℚ)],
  ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (-5:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4, (0:ℚ), (0:ℚ)],
  ![(-1:ℚ)/4, (0:ℚ), (1:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)/5, (0:ℚ), (0:ℚ), (0:ℚ), (13:ℚ)/10, (0:ℚ)],
  ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4, (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/4]
  ] : Fin 12 → Fin 12 → ℚ) 0 j

/-- 常数模：u ≡ 1（顶点 4 槽全 1），边矩 0。F3 声称 ker A = span{本向量}。 -/
def constMode : Fin 12 → ℚ := ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- 不可见模 1：底边与顶边的 m=2 边矩 = 1，其余 0（纯边矩，顶点全零）。 -/
def momMode1 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]

/-- 不可见模 2：右边 m=1 边矩 = −1，左边 m=1 边矩 = +1，其余 0（纯边矩，顶点全零）。 -/
def momMode2 : Fin 12 → ℚ := ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1]

/-- 显式 12 项点积（ℚ，无 Finset 抽象层）。 -/
def dot12 (a x : Fin 12 → ℚ) : ℚ :=
  a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + a 4 * x 4 + a 5 * x 5 +
  a 6 * x 6 + a 7 * x 7 + a 8 * x 8 + a 9 * x 9 + a 10 * x 10 + a 11 * x 11

/-- 二次型 dᵀ S d（显式）。 -/
def qform (S : Fin 12 → Fin 12 → ℚ) (d : Fin 12 → ℚ) : ℚ :=
  dot12 (fun i => d i * dot12 (S i) d) d

/-! ## 1. 核向量验证（ℚ 精确；与 probe.py g2 同构造逐位一致） -/

/-- 绿对照：常数模确实在核里（F3 声称的那 1 维）。 -/
theorem quadA_mulVec_const : (Matrix.of quadA).mulVec constMode = 0 := by
  funext i; fin_cases i <;> simp [Matrix.mulVec, quadA, constMode] <;> norm_num

/-- 反例模 1：A · momMode1 = 0（E = 0 但数据 ≠ 0）。 -/
theorem quadA_mulVec_mom1 : (Matrix.of quadA).mulVec momMode1 = 0 := by
  funext i; fin_cases i <;> simp [Matrix.mulVec, quadA, momMode1]

/-- 反例模 2：A · momMode2 = 0。 -/
theorem quadA_mulVec_mom2 : (Matrix.of quadA).mulVec momMode2 = 0 := by
  funext i; fin_cases i <;> simp [Matrix.mulVec, quadA, momMode2]

/-- 数据坐标：M · momMode1 = 0（面坐标 Gram 的不可见模）。 -/
theorem quadM_mulVec_mom1 : (Matrix.of quadM).mulVec momMode1 = 0 := by
  funext i; fin_cases i <;> simp [Matrix.mulVec, quadM, momMode1]

/-- 数据坐标：M · momMode2 = 0。 -/
theorem quadM_mulVec_mom2 : (Matrix.of quadM).mulVec momMode2 = 0 := by
  funext i; fin_cases i <;> simp [Matrix.mulVec, quadM, momMode2]

theorem momMode1_ne : momMode1 ≠ 0 := by
  intro h; have := congrFun h 5; norm_num [momMode1] at this

theorem momMode2_ne : momMode2 ≠ 0 := by
  intro h; have := congrFun h 7; norm_num [momMode2] at this

/-! ## 2. P2 门反例（headline） -/

/-- **hke-1 P2 门死**：spec F3「全局核维数 = 1（ker A = 常数）」在声明域内假。
最小 patch：单位方形四边形 k=3 单胞；见证 `momMode1`（纯边矩不可见模）。 -/
theorem «hke-1_p2_false» :
    ¬ (∀ x : Fin 12 → ℚ, (Matrix.of quadA).mulVec x = 0 → ∃ t : ℚ, x = t • constMode) := by
  intro h
  obtain ⟨t, ht⟩ := h momMode1 quadA_mulVec_mom1
  have h5 := congrFun ht 5
  simp [constMode, momMode1] at h5

/-- nullity(A) ≥ 3：常数模 + 两个纯边矩模线性无关（probe.py g2：nullity=3 恰好）。 -/
theorem «hke-1_p2_nullity_ge_three» :
    ∃ x y z : Fin 12 → ℚ,
      (Matrix.of quadA).mulVec x = 0 ∧ (Matrix.of quadA).mulVec y = 0 ∧
      (Matrix.of quadA).mulVec z = 0 ∧
      ∀ a b c : ℚ, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨constMode, momMode1, momMode2,
    quadA_mulVec_const, quadA_mulVec_mom1, quadA_mulVec_mom2, ?_⟩
  intro a b c hxy
  have h0 := congrFun hxy 0
  have h5 := congrFun hxy 5
  have h7 := congrFun hxy 7
  simp [Pi.add_apply, constMode, momMode1, momMode2] at h0 h5 h7
  exact ⟨h0, h5, h7⟩

/-- 「零均值/Dirichlet 商空间上谈 SPD」也救不回：`momMode1` 顶点均值为零仍进核。 -/
theorem «hke-1_p2_zeroMean_spd_false» :
    ∃ x : Fin 12 → ℚ, x ≠ 0 ∧ (Matrix.of quadA).mulVec x = 0 ∧ x 0 + x 1 + x 2 + x 3 = 0 := by
  refine ⟨momMode1, momMode1_ne, quadA_mulVec_mom1, by norm_num [momMode1]⟩

/-- **spec §6.2「M_K ≻ 0（面坐标下严格正定）」死**：∃ d ≠ 0，dᵀ M d = 0。 -/
theorem «hke-1_p2_M_posDef_false» :
    ¬ (∀ d : Fin 12 → ℚ, d ≠ 0 → 0 < qform quadM d) := by
  intro h
  have hpos := h momMode1 momMode1_ne
  have hz : qform quadM momMode1 = 0 := by
    norm_num [qform, dot12, quadM, momMode1]
  linarith

/-! ## 3. 死因结构化（与左逆选取无关）：冗余数据必有不可见模

spec §2 自己写明四边形 k=3 数据冗余（11 > dim P₃/ℝ = 9）且「重构取最小范数左逆」；
§3 又写「p_K 对数据线性」⇒ 重构是 ℚ-线性映射 (Fin 12 → ℚ) →ₗ (Fin 10 → ℚ)。
12 > 10 ⇒ 任何这样的线性映射都有非零核（rank–nullity）⇒ §6.2「E_K=0 ⇒ (δ,a,b̃)=0」
对冗余数据恒不成立，与选哪个左逆（含最小范数）无关。 -/

/-- 任何 ℚ-线性重构 R : 数据槽 12 → P₃ 系数 10 都有非零不可见数据模。 -/
theorem hke1_recon_invisible (R : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 10 → ℚ)) :
    ∃ d : Fin 12 → ℚ, d ≠ 0 ∧ R d = 0 := by
  by_contra! hc
  have hinj : Function.Injective R := by
    intro x y hxy
    by_contra hne
    have hz : R (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hd : x - y ≠ 0 := by
      intro h; apply hne; exact sub_eq_zero.mp h
    exact hc (x - y) hd hz
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp at hle

/-- 能量 Gram 推论：不可见模把重构系数打成 0 ⇒ 任何系数 Gram 二次型在该模上为 0。
E(d) = ½ ‖∇p_d‖²（求积精确）在 d ≠ 0 上为零 ⇒ 数据坐标 M 不可能严格正定。 -/
theorem hke1_gram_vanish (R : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 10 → ℚ))
    (G : Fin 10 → Fin 10 → ℚ) :
    ∃ d : Fin 12 → ℚ, d ≠ 0 ∧
      ∑ i : Fin 10, ∑ j : Fin 10, (R d) i * G i j * (R d) j = 0 := by
  obtain ⟨d, hd, hk⟩ := hke1_recon_invisible R
  exact ⟨d, hd, by simp [hk]⟩

/-! ## 4. 给构造者（不在本文件证）

1. **收窄声明域到三角形网格 k≥3**（方形数据系统）：probe 实测 tri1/tri2-k3、tri1-k4
   nullity=1、U-det 绿、P1 全绿 —— 三角形子域候选仍活。
2. **保一般多边形的救法**：把矩组改成与 P₃/ℝ 同维的方形系统（裁掉冗余边矩或换
   unisolvent 子集），或把装配约束到数据流形 im S ∩ im 𝒟 上（min-norm 重构自动投影，但
   A = SᵀMS 的核须同步商掉不可见模）；两条路都要重证 unisolvency 与 P3 复现。
3. P1 的平移不变性/两端反号机制（spec §5，含泡矩相对化）与 P3 复现（定理 U 单射方向）
   均不受本反例影响。
-/

end Hke1.Refute

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms Hke1.Refute.«hke-1_p2_false»
#print axioms Hke1.Refute.«hke-1_p2_nullity_ge_three»
#print axioms Hke1.Refute.«hke-1_p2_zeroMean_spd_false»
#print axioms Hke1.Refute.«hke-1_p2_M_posDef_false»
#print axioms Hke1.Refute.hke1_recon_invisible
#print axioms Hke1.Refute.hke1_gram_vanish
#print axioms Hke1.Refute.quadA_mulVec_mom1
