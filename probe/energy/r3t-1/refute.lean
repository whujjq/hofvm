import Mathlib

/-!
# probe/energy/r3t-1/refute.lean —— r3t-1 证反：B2 边界能量项定标「唯一解」为假（A 类反例）

候选规格 `probe/energy/r3t-1/spec.md`；被证伪项 = **B2 主线（补边界能量项）的定标义务**：
spec §BOUNDARY B2 声称「(i) 双线性精确 a_total(p,q)=∫∇p·Λ∇q 对 Q_k×Q_k 含边界窗口；
(ii) 边界面共轭 φ̃_σ = ∂E_total/∂z_σ 等于精确单侧通量泛函（Q_k 数据）。系数 = **最小边界 patch
（1D 三窗；2D 边界条带）上 ℚ 线性组唯一解**；不可行 ⇒ Farkas 证书落盘 + 自动降级 B1」。
failureClass **A（数学障碍——「唯一解」命题为假，非工程瑕疵）**。本文件把数值裁决
（verdict 红灯 `B2-feasible-1D-S_patch`：rank(A)=5、rank([A|b])=5、nullity=5 ⇒ 可行但 5 维
解族非唯一；连同 S_min 的 Farkas 不可行）升格为**机器可查反例**（先例：`HOFVM/NstarCounterexample.lean`、
`HrowBridge.hrow_general_form_false`、`NormBridge.no_l2_energyNorm_equivalence`、
`probe/energy/{hke-2,fe-2,aug-2}/refute.lean`）。

**数学契约（全程一致，勿用旧口径）**：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；
r = ∇_u E = G_hᵀφ（单元残差）。P1 义务 = 显式构造 F̂ 并证 r = D_hᵀF̂（面局部单值、
两端反号、边界面单侧项）。**P1 内部分解、P2 核链条、P3a 能量精确在本候选存活**（probe G1 绿、
Lean 裁决 proved/binder）——本反例死的是 **B2 边界定标的「唯一解」**，并连带 P1-boundary
的「恒等式级」判词失去来源（B2 死 ⇒ 只剩 B1，其 P1-boundary 按 spec 自降「定义级」）。

**反例（最小 patch + 显式 ℚ 数据，全部精确求值）**：**1D 三窗 patch**（spec B2 明文点名的
最小边界 patch）：胞 0,1,2 + ghost −1,3，h = 1，k = 2（Q₂），λ = 1，左边界面 x = −1/2。
面槽 z_b（x=−1/2）、z_1、z_2、z_3。B2 定标义务在 Q₂ 数据 {1, x, x²} 上化为 **5 条 ℚ 线性方程**
（probe.py `part2c_B2` 逐行复刻，`refute-counterexample.py` 导出；行丢弃审计：被丢全零行的
RHS 亦为零 ⇒ 无隐藏约束，5 条即完整义务组）：
* 行 1–3 = 义务 (i)：z(p)ᵀW_∂z(q) = 0（基 E 已精确 ⇒ E_∂ 须在 Q₂ 数据像上为零），
  数据对 (x,x)、(x,x²)、(x²,x²)（(1,·) 三对因 z(1)=0 给出平凡行）；
* 行 4–5 = 义务 (ii)：[W_∂z(p)]_b = p′(−1/2) − [Wz̃(p)]_b（D2 ½ 缺陷恰是 RHS 的 1/2、−5/6）。

**死点 1（S_min = {z_b, z_1}，3 未知数 w00,w01,w11）：Farkas 不可行**——
证书 y = (−12, 12, 0, 7, 0)：yᵀA = 0（三列逐格）、yᵀb = 7/2 ≠ 0（`r3t1_b2_farkas_witness`）
⇒ **无解**（rank(A)=3 < rank([A|b])=4；`r3t1_b2_min_infeasible`）。不是「欠定」，是**空解集**：
结构原因——(i) 强迫 W_∂ 在多项式数据像上为零，而 S_min 上 Q₂ 数据张成全支撑槽空间 ⇒ W_∂ = 0，
与 (ii) 的 D2 缺陷修正（RHS = 1/2 ≠ 0）冲突。

**死点 2（S_patch = 全部 4 槽，10 未知数）：可行但非唯一**——显式相异双解
x₁ = (32/7, −103/42, 2/3, 0, 57/56, −3/16, 0, 0, 0, 0)、
x₂ = x₁ + (0, 1, −2, 1, 0, 0, 0, 0, 0, 0)（零空间向量），二者均满足全部 5 条方程、x₁ ≠ x₂
（`r3t1_b2_patch_two_sols`、`r3t1_b2_patch_not_unique`）。秩账 rank(A)=rank([A|b])=5、
nullity=5：扩支撑**恢复可行性但买不回唯一性**，5 维解族意味着「唯一解来源，非拟合」（P4）的
定标出处不存在；任何 min-norm 之类挑选都是「唯一解」之外的选择约定（新自由度，P4 契约外）。

**结论**：B2 主线在其**声明适用域内**（1D 三窗 patch 就是 spec 点名的最小 patch）为假：
「系数 = ℚ 线性组唯一解」两头落空（最小支撑无解、扩支撑非唯一）。spec 预授权的降级路径
「不可行 ⇒ Farkas + 自动降级 B1」本身按字面触发，故**底层能量方案不由此判死**：
P1 内部恒等式、P2 核/均匀稳定、P3a 能量精确、B1 备线（P1-boundary「定义级」）存活（见 salvage）。

**绿灯正对照（证反非恒红）**：probe G1 全绿（P1 面局部分解 r=D_hᵀF̂ 恒等式级、两端反号、
边界面单侧项）；1D 锚 ½ 链 F̂=−p′ 逐面精确；本反例只杀 B2 定标的唯一性，不碰这些。

红灯断言：`lake env lean probe/energy/r3t-1/refute.lean` 退出 0；`#print axioms` 仅列
标准三项公理；0 sorry/admit/axiom/opaque。命名对齐裁决：`r3t1_b2_*` 即「r3t-1 B2 线」。
-/

namespace R3t1Refute

/-! ## 0. 反例数据：B2 定标 ℚ 线性组（1D 三窗 patch，h=1，k=2，λ=1）

方程语义（probe.py `part2c_B2` 逐行；系数全部 ℚ 精确）：
* 行 1–3：义务 (i) z(p)ᵀW_∂z(q)=0，数据对 (x,x),(x,x²),(x²,x²)；
  z(1,x,x²)（通量槽口径）= (1/2,1,1,1)、(−1/12,1,3,5)……见下注。
* 行 4–5：义务 (ii) [W_∂z(p)]_b = p′(−1/2) − [Wz̃(p)]_b，p = x, x²。
-/

/-- **S_min = {z_b, z_1}**（3 未知数：(W_∂)_bb、(W_∂)_b1、(W_∂)_11）。B2 定标义务组。 -/
abbrev sysMin (x : Fin 3 → ℚ) : Prop :=
  ((1:ℚ)/4) * x 0 + x 1 + x 2 = 0 ∧
  ((-(1:ℚ))/24) * x 0 + ((5:ℚ)/12) * x 1 + x 2 = 0 ∧
  ((1:ℚ)/144) * x 0 + ((-(1:ℚ))/6) * x 1 + x 2 = 0 ∧
  ((1:ℚ)/2) * x 0 + x 1 = (1:ℚ)/2 ∧
  ((-(1:ℚ))/12) * x 0 + x 1 = ((-(5:ℚ))/6)

/-- **S_patch = 全部 4 槽**（10 未知数：(W_∂)_ij，0 ≤ i ≤ j ≤ 3，展平序
(00),(01),(02),(03),(11),(12),(13),(22),(23),(33)）。同一义务组的扩支撑版。 -/
abbrev sysPatch (x : Fin 10 → ℚ) : Prop :=
  ((1:ℚ)/4) * x 0 + x 1 + x 2 + x 3 + x 4 + 2 * x 5 + 2 * x 6 + x 7 + 2 * x 8 + x 9 = 0 ∧
  ((-(1:ℚ))/24) * x 0 + ((5:ℚ)/12) * x 1 + ((17:ℚ)/12) * x 2 + ((29:ℚ)/12) * x 3
    + x 4 + 4 * x 5 + 6 * x 6 + 3 * x 7 + 8 * x 8 + 5 * x 9 = 0 ∧
  ((1:ℚ)/144) * x 0 + ((-(1:ℚ))/6) * x 1 + ((-(1:ℚ))/2) * x 2 + ((-(5:ℚ))/6) * x 3
    + x 4 + 6 * x 5 + 10 * x 6 + 9 * x 7 + 30 * x 8 + 25 * x 9 = 0 ∧
  ((1:ℚ)/2) * x 0 + x 1 + x 2 + x 3 = (1:ℚ)/2 ∧
  ((-(1:ℚ))/12) * x 0 + x 1 + 3 * x 2 + 5 * x 3 = ((-(5:ℚ))/6)

/-! ## 1. 死点 1：S_min 空解集（Farkas 证书，ℚ 整数化） -/

/-- Farkas 证书 y = (−12, 12, 0, 7, 0)（sympy 左零空间元 (−12/7,12/7,0,1,0) 的 7 倍）：
yᵀA = 0 逐列、yᵀb = 7/2 ≠ 0 ⇒ 线性组不可行。 -/
lemma r3t1_b2_farkas_witness :
    (-(12:ℚ)) * (((1:ℚ)/4)) + 12 * ((-(1:ℚ))/24) + 7 * ((1:ℚ)/2) = 0 ∧
    (-(12:ℚ)) * 1 + 12 * ((5:ℚ)/12) + 7 * 1 = 0 ∧
    (-(12:ℚ)) * 1 + 12 * 1 + 7 * 0 = 0 ∧
    (-(12:ℚ)) * 0 + 12 * 0 + 7 * ((1:ℚ)/2) = ((7:ℚ)/2) := by
  norm_num

/-- **S_min 无解**：最小边界 patch（1D 三窗）上 B2 定标组空解集——
「系数 = ℚ 线性组唯一解」连存在性都不成立。 -/
theorem r3t1_b2_min_infeasible : ¬ ∃ x : Fin 3 → ℚ, sysMin x := by
  rintro ⟨x, h1, h2, h3, h4, h5⟩
  -- 证书线性组合：(−12)·行1 + 12·行2 + 7·行4 ⇒ 左端 0（见证前三个合取）、右端 7/2
  have h : (0:ℚ) = ((7:ℚ)/2) := by
    linear_combination (-(12:ℚ)) * h1 + 12 * h2 + 7 * h4
  norm_num at h

/-- ∃! 级陈述：S_min 上「唯一解」假（无解 ⇒ 当然不唯一）。 -/
theorem r3t1_b2_min_not_unique : ¬ ∃! x : Fin 3 → ℚ, sysMin x :=
  fun hex => r3t1_b2_min_infeasible ⟨hex.choose, hex.choose_spec.1⟩

/-! ## 2. 死点 2：S_patch 相异双解（可行但 5 维解族，非唯一） -/

/-- 显式解 1 = gauss_jordan_solve 特解（自由元取 0）。 `abbrev`（reducible）保证 decide/norm_num 归约可见。 -/
abbrev x1 : Fin 10 → ℚ :=
  ![((32:ℚ)/7), ((-(103:ℚ))/42), ((2:ℚ)/3), 0, ((57:ℚ)/56), ((-(3:ℚ))/16), 0, 0, 0, 0]

/-- 显式解 2 = 特解 + 零空间向量 (0,1,−2,1,0,0,0,0,0,0)。 -/
abbrev x2 : Fin 10 → ℚ :=
  ![((32:ℚ)/7), ((-(61:ℚ))/42), ((-(4:ℚ))/3), 1, ((57:ℚ)/56), ((-(3:ℚ))/16), 0, 0, 0, 0]

/-- 双解均满足 S_patch 全部 5 条方程（ℚ 精确求值）。 -/
theorem r3t1_b2_patch_two_sols : sysPatch x1 ∧ sysPatch x2 := by
  repeat constructor <;> norm_num [x1, x2]

/-- 双解相异（第 4 坐标 0 ≠ 1）。 -/
theorem r3t1_b2_patch_x1_ne_x2 : x1 ≠ x2 := by
  intro h
  exact absurd (congrFun h 3) (by decide)

/-- **S_patch 非唯一**：扩支撑上「唯一解」假（5 维解族，rank(A)=rank([A|b])=5、nullity=5）。
任何对解族的挑选（min-norm 等）都在「唯一解来源，非拟合」（P4）契约之外。 -/
theorem r3t1_b2_patch_not_unique : ¬ ∃! x : Fin 10 → ℚ, sysPatch x := by
  rintro ⟨x, hx, huniq⟩
  have e1 := huniq x1 r3t1_b2_patch_two_sols.1
  have e2 := huniq x2 r3t1_b2_patch_two_sols.2
  exact r3t1_b2_patch_x1_ne_x2 (e1.trans e2.symm)

/-! ## 3. 总反例：B2「唯一解」两头落空（P4 假；P1-boundary「恒等式级」无源） -/

/-- **r3t-1 B2 唯一解为假**：最小边界 patch（1D 三窗）上定标组无解（Farkas），
扩支撑（全部 4 槽）上可行但非唯一（显式相异双解）。「系数 = ℚ 线性组唯一解」
在声明适用域内（Q₂、λ=1、1D 三窗 patch 即 spec 点名的最小 patch）为假。
P1/P2/P3a 不由此判死；B1 降级路径（P1-boundary「定义级」）为 spec 预授权 salvage。 -/
theorem r3t1_p4_b2_unique_false :
    (¬ ∃! x : Fin 3 → ℚ, sysMin x) ∧ (¬ ∃! x : Fin 10 → ℚ, sysPatch x) :=
  ⟨r3t1_b2_min_not_unique, r3t1_b2_patch_not_unique⟩

#print axioms r3t1_b2_farkas_witness
#print axioms r3t1_b2_min_infeasible
#print axioms r3t1_b2_min_not_unique
#print axioms r3t1_b2_patch_two_sols
#print axioms r3t1_b2_patch_x1_ne_x2
#print axioms r3t1_b2_patch_not_unique
#print axioms r3t1_p4_b2_unique_false

end R3t1Refute
