import Mathlib

/-!
# probe/energy/aug-2/refute.lean —— aug-2 证反：一般网格仿射精确（P3）为假（A 类反例）

候选规格 `probe/energy/aug-2/spec.md`；被证伪项 = **P3 复现（受约束极限仿射 patch test）**
及其几何前提 **网格恒等式 Σ_σ |σ| d_σ⊗n̂_σ = 2|K|I**（spec P3 声称「矩形、正 n 边形逐字验证
成立」、对仿射场「任意多边形成立，不需要正交性」），failureClass **A（数学障碍——命题为假，
非工程瑕疵）**。本文件把数值裁决（verdict-num.json 的 P3-skew-patch-test 红灯 +
边界约定敏感性旁记）升格为**机器可查反例**（先例：`HOFVM/NstarCounterexample.lean`、
`HrowBridge.hrow_general_form_false`、`NormBridge.no_l2_energyNorm_equivalence`、
`probe/energy/{hke-2,fe-2}/refute.lean`）。

**数学契约（全程一致，勿用旧口径）**：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；
r = ∇_u E = G_hᵀφ（单元残差）。P1 义务 = 显式构造 F̂ 并证 r = D_hᵀF̂（面局部单值、
两端反号、边界面单侧项）。**P1 面局部分解在本候选存活**（面支撑缺陷结构性给出单值反号通量，
probe G1 绿）——本反例死的是 **P3**，不是 P1/P2。

**反例（最小 patch + 显式 ℚ 数据，全部精确求值）**：**5 胞全矩形 patch**（连通、闭曲面）：
中心胞 K = [0,1]²（|K| = 1）+ 4 个矩形邻居：东 [1,3/2]×[0,1]、西 [−1,0]×[0,1]、
北 [0,1]×[1,2]、南 [0,1]×[−1/2,0]。**中心胞四面全为内面**（无边界约定可借口——雾区 F-B
的边界面约定争议不适用，反例纯靠内面几何）：
d_东 = x_{K'}−x_K = (3/4,0)、d_西 = (−1,0)、d_北 = (0,1)、d_南 = (0,−3/4)
（质心差，精确 ℚ）；|σ_i| = 1（单位正方形边）、n̂ = ±e（矩形面）。仿射解 u = x：
p = ∇u = (1,0)，Λ = I₂ ≻ 0。

**死点（ℚ 精确）**：见证 q = p = (1,0)：
Σ_i |σ_i|(n̂_i·q) d_i = (7/4, 0) ≠ (2, 0) = 2|K|q（`aug2_p3_geomId_false`）⇒
受约束极限 g-方程（E–L 第一方程，spec §5）(1/2)Σ λ_i d_i = (7/8,0) ≠ (1,0) = |K|Λp
（`aug2_p3_false`，0-分量缺口 1/8 = `aug2_p3_el_gap`）⇒ 仿射态不是离散平衡 ⇒
仿射精确 patch test（falsifiable#6 族）在**声明域内**（一般多边形网格；本例甚至全部是矩形）
为假。对照 probe.lean `p3_hgeom_iff`（复现 ⟺ GeomId，雾区 F-2 机器化）：等价式两侧被同一
见证同时杀死——不是恒等式"差一点"，是复现本身死。

**绿灯正对照（证反非恒红）**：
* 闭几何 ∑|σ| n̂ = 0 成立（`hclosed`）——u-方程/逐面守恒存活，死点不是开几何伪影；
* 均匀 Cartesian 面组（d = ±e 平衡，均匀网格）满足恒等式（`geomId_uniform`）——
  spec 只在这一类上「逐字验证成立」，本反例证明该验证**不能外推**到非均匀矩形网格
  （更不用说一般多边形）。

**声明适用域**：spec P3 自称一般网格仿射恒等/受约束极限仿射精确；5 胞 patch 是连通闭曲面
纯矩形网格、Λ = I ≻ 0、w > 0 有限。数值通道（`refute-counterexample.py`，精确 ℚ）：
有限 w 仿射 patch test 残差 r = (−1/27, −10/297, −2/99, 0, 0) ≠ 0（mirror-weight 边界约定，
该约定在均匀 Cartesian 上仿射残差恰 0，对照公平）；declared 红灯 skew2 残差 rel ≈ 1.636e-2
同源复现。全部 ℚ，无浮点。

**P1–P4 判定**：P1 存活（面支撑缺陷 ⇒ 单值反号通量）；P2 不由本反例判死（A_zz≻0、
ker=常数、H1/Gram 广义特征值口径均匀稳定存活；κ(S) 欧氏发散 h^−4.1 超 O(h^−2) 属数值红灯
falsifiable#7，度量歧义如实记账）；**P3 死**（本文件）；P4 未判死（M2/M3 变异红为预期，
w 归一 F-1 仍雾）。

红灯断言：`lake env lean probe/energy/aug-2/refute.lean` 退出 0；`#print axioms` 仅列
标准三项公理；0 sorry/admit/axiom/opaque。命名对齐裁决：`aug2_p3_false` 即「aug-2_p3_false」
（Lean 标识符不能含连字符）。
-/

namespace Aug2Refute

open scoped BigOperators Matrix

/-! ## 0. 反例数据（5 胞全矩形 patch 的中心胞面组；全部 ℚ 嵌入 ℝ，精确求值）
面序：0=东、1=西、2=北、3=南。 -/

/-- 面面积 |σ_i|（单位正方形边长 = 1）。 -/
def area : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- 单位外法向 n̂_i = (1,0),(−1,0),(0,1),(0,−1)。 -/
def nrm : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

/-- d_i = x_{K'} − x_K（邻胞质心 − 中心胞质心，精确 ℚ）：
东 (3/4,0)（东邻宽 1/2）、西 (−1,0)（西邻宽 1）、北 (0,1)（北邻高 1）、
南 (0,−3/4)（南邻高 1/2）。非均匀矩形网格的质心差。 -/
noncomputable def d : Fin 4 → Fin 2 → ℝ := ![![3/4, 0], ![-1, 0], ![0, 1], ![0, -3/4]]

/-- 中心胞体积 |K| = 1。 -/
def vol : ℝ := 1

/-- 均匀 Cartesian 面组（d = ±e，均匀网格质心差；绿灯对照用）。 -/
def dU : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

/-- 收缩形网格恒等式 Σ_σ (|σ|(n̂·q)) d_σ = (κ|K|) q（probe.lean `GeomId` 同口径；
κ = 2 即 Σ|σ| d⊗n̂ = 2|K|I）。 -/
def GeomId (area : Fin 4 → ℝ) (nrm : Fin 4 → Fin 2 → ℝ) (d : Fin 4 → Fin 2 → ℝ)
    (vol : ℝ) (κ : ℝ) : Prop :=
  ∀ q : Fin 2 → ℝ, ∑ i, (area i * (nrm i ⬝ᵥ q)) • d i = (κ * vol) • q

/-- 受约束极限乘子通量 λ_i(p) = |σ_i| n̂_i·Λ p（probe.lean `fluxMult` 同口径）。 -/
def fluxMult (area : Fin 4 → ℝ) (nrm : Fin 4 → Fin 2 → ℝ)
    (lam : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) (i : Fin 4) : ℝ :=
  area i * (nrm i ⬝ᵥ (lam *ᵥ p))

/-! ## 1. 绿灯正对照（证反非恒红） -/

/-- ℚ 坐标精确求值的 simp 核（VecNotation 归约：`cons_val_*` + `head/tail_cons` 抹平
`vecHead(vecTail …)` 卡死形；`dotProduct` 为根命名空间常量，非 `Matrix.dotProduct`）。 -/
macro "aug2_eval" : tactic =>
  `(tactic| simp only [area, nrm, d, dU, vol, fluxMult,
      dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.head_cons, Matrix.tail_cons,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.sub_apply])

/-- 绿灯 1：闭曲面几何 ∑|σ| n̂ = 0 成立——u-方程/逐面守恒存活，死点不是开几何伪影。 -/
theorem hclosed : ∑ i, area i • nrm i = (0 : Fin 2 → ℝ) := by
  funext j
  simp only [Finset.sum_apply]
  rw [Fin.sum_univ_four]
  fin_cases j <;> aug2_eval <;>
    norm_num [area, nrm]

/-- 绿灯 2：均匀 Cartesian 面组满足网格恒等式（spec「矩形…逐字验证成立」实际成立处）。
反例是**非均匀**矩形：恒等式的成立条件是面组平衡（本例 Σ|σ|(n̂·q)d = (7/4,0) 失衡），
不是"矩形"这个形状标签。 -/
theorem geomId_uniform (q : Fin 2 → ℝ) :
    ∑ i, (area i * (nrm i ⬝ᵥ q)) • dU i = ((2:ℝ) * vol) • q := by
  apply funext
  simp only [Fin.forall_fin_two]
  constructor <;> (simp only [Finset.sum_apply]; rw [Fin.sum_univ_four]; aug2_eval; ring)

/-! ## 2. 红灯 1：网格恒等式在非均匀矩形 patch 上失效（spec P3 几何前提死） -/

/-- 见证 q = (1,0) 的左端精确值：Σ(|σ|(n̂·q)) d = (7/4, 0)。 -/
lemma geom_lhs_eval :
    ∑ i, (area i * (nrm i ⬝ᵥ (![1, 0] : Fin 2 → ℝ))) • d i = ![7/4, 0] := by
  funext j
  simp only [Finset.sum_apply]
  rw [Fin.sum_univ_four]
  fin_cases j <;> aug2_eval <;> norm_num

/-- 见证 q = (1,0) 的右端精确值：(2|K|) q = (2, 0)。 -/
lemma geom_rhs_eval : ((2:ℝ) * vol) • (![1, 0] : Fin 2 → ℝ) = ![2, 0] := by
  funext j
  fin_cases j <;> aug2_eval <;> norm_num [vol]

/-- **红灯 1**：网格恒等式 Σ|σ| d⊗n̂ = 2|K|I 在本 patch 上为假（见证 q = (1,0)：7/4 ≠ 2）。
spec P3「（矩形、正 n 边形逐字验证成立）」对非均匀矩形网格不成立。 -/
theorem aug2_p3_geomId_false : ¬ GeomId area nrm d vol 2 := by
  intro h
  have hq := h ![1, 0]
  rw [geom_lhs_eval, geom_rhs_eval] at hq
  have h00 := congrFun hq 0
  simp only [Matrix.cons_val_zero] at h00
  norm_num at h00

/-! ## 3. 红灯 2：受约束极限仿射复现（E–L g-方程）为假（P3 本体死） -/

/-- g-方程左端精确值（Λ = I，p = (1,0)）：(1/2)Σ λ_i d_i = (7/8, 0)。 -/
lemma el_lhs_eval :
    ∑ i, ((1/2:ℝ) * fluxMult area nrm 1 ![1, 0] i) • d i = ![7/8, 0] := by
  funext j
  simp only [Finset.sum_apply]
  rw [Fin.sum_univ_four]
  fin_cases j <;> aug2_eval <;> norm_num

/-- g-方程右端精确值：|K|Λp = (1, 0)。 -/
lemma el_rhs_eval :
    vol • ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (![1, 0] : Fin 2 → ℝ)) = ![1, 0] := by
  funext j
  simp only [Matrix.one_mulVec]
  fin_cases j <;> aug2_eval <;> norm_num [vol]

/-- 死点显式缺口：|K|Λp − (1/2)Σ λ_i d_i 的 0-分量 = 1 − 7/8 = 1/8 ≠ 0。 -/
theorem aug2_p3_el_gap :
    (vol • ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (![1, 0] : Fin 2 → ℝ))
      - ∑ i, ((1/2:ℝ) * fluxMult area nrm 1 ![1, 0] i) • d i) 0 = 1/8 := by
  rw [el_rhs_eval, el_lhs_eval]
  aug2_eval
  norm_num

/-- **红灯 2（主断言）**：受约束极限仿射复现（spec §5 / probe.lean `p3_hgeom_iff` 右端：
两 E–L 方程之一的 g-方程对一切 Λ, p 成立）为假。见证 Λ = I、p = (1,0)：
(7/8, 0) ≠ (1, 0)。仿射精确 patch test（falsifiable#6 族）在声明域内死。 -/
theorem aug2_p3_false :
    ¬ (∀ (lam : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ),
        ∑ i, ((1/2:ℝ) * fluxMult area nrm lam p i) • d i = vol • (lam *ᵥ p)) := by
  intro h
  have h1 := h 1 ![1, 0]
  rw [el_lhs_eval, el_rhs_eval] at h1
  have h10 := congrFun h1 0
  simp only [Matrix.cons_val_zero] at h10
  norm_num at h10

/-! ## 4. 红灯纪律自检 -/

#print axioms hclosed
#print axioms geomId_uniform
#print axioms aug2_p3_geomId_false
#print axioms aug2_p3_el_gap
#print axioms aug2_p3_false

end Aug2Refute
