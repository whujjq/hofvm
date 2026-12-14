import Mathlib

/-!
# probe/energy/seed-1/refute.lean —— seed-1（TensorQ 张量化矩公式 k 族）证反：P3 逐点残差/通量精确为假（A 类反例）

候选规格 `probe/energy/seed-1/spec.md`；被证伪项 = 契约 **P3 一致性**的逐点复现主张
（数值裁决红灯 G3-P3「残差/通量逐点精确（2D 全部）」6.667e−01 / spec 张量通量 1.333e+00，
与 G3-P3 非等距 1D、G3-spec 截断指数 O(h^{2k})→实测 O(h^{2k−2}) 同族），failureClass
**A（数学障碍——命题在声明域内为假，非工程瑕疵）**。本文件把数值裁决升格为**机器可查反例**
（先例：`HOFVM/NstarCounterexample.lean`、`HrowBridge.hrow_general_form_false`、
`NormBridge.no_l2_energyNorm_equivalence`、`probe/energy/{mim-1,fe-2}/refute.lean`）。

**数学契约（全程一致，勿用旧口径）**：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；
r = ∇_u E = G_hᵀφ（单元残差）。P1 义务 = 显式构造 F̂ 并证 r = D_hᵀF̂（面局部单值、
两端反号、边界面单侧项）。本文件判死的是 **P3**（逐点残差/通量精确），不动 P1 的结构分解。

**最小反例（最小 patch + 显式数据，ℚ 上精确求值）**：**均匀矩形张量网格**（声明域内：
spec §energy「矩形张量网格……可非等距」含均匀；取无限均匀网格使每个胞都是深内区行，
彻底避开 spec 边界处理雾区），**k=2**（族种子），h_x = h_y = 1，胞心 x_i = i+1/2（i ∈ ℤ），
Q₂ 单项式 **p = x²y²**（∈ Q_k，探针 G3-B 全单项式基之一），u = 精确胞平均
`u i j = f i * f j`，`f i = i²+i+1/3 = ∫_{[i,i+1]} x² dx`（ℚ 字面）。

1D 深内区算子（spec §energy k=2 闭式 a₂ = Σ[宽差²/(4h) + 曲率²/(12h)] 展开 + spec §fluxRule
张量通量的 1D 核；系数由矩公式 h^{2m+1}/(2^{2m}(2m+1)!) 唯一强制，见 probe.py `energy_matrix_1d`
精确 ℚ 输出 K 行 = [−1/6, −1/3, 1, −1/3, −1/6]）：

    kOp v i = v i − (v(i−1)+v(i+1))/3 − (v(i−2)+v(i+2))/6        （= K 作用）

1D 精确质量阵（spec §energy「M^y…Q_k 平均坐标下 ∫gG 精确」；probe.py `mass_matrix_1d`
矩求积 m≤2 精确 ℚ 输出 M 行 = [−7/360, −1/180, 21/20, −1/180, −7/360]）：

    mOp v j = (21/20)v j − (v(j−1)+v(j+1))/180 − 7(v(j−2)+v(j+2))/360   （= M 作用）

2D 组装 = spec 核心公式的 Kronecker 形 `aOp w i j = (K⊗M + M⊗K)w`（Kx⊗My + Mx⊗Ky）。
精确残差参照（probe G3-B 口径）：`Rex i j = ∫_胞(−Δp) = −2(f i + f j)`。

**死点（ℚ 精确恒等，与 verdict-num.json 逐位一致）**：机理恒等式
**`(M ḡ)_j − h ḡ_j = −h³g″/12`**（`seed1_mech_identity`：`mOp f j = f j − 1/6`，g = y²、h = 1）
⇒ 质量精确性与逐点算子精确性互斥。逐胞残差缺陷（`seed1_defect`，一切 i j ∈ ℤ）：

    aOp u i j − Rex i j = **2/3 ≠ 0**

均匀 6×6 探针的 4 个深内区胞 (2,2),(2,3),(3,2),(3,3) 缺陷逐一 = 2/3（红灯值 6.667e−01 同源；
`seed1_explicit` 单胞 ℚ 直评）。spec §fluxRule 张量通量同样死（`seed1_flux_defect`）：
F_spec(面 i+1/2, j) − F_exact = **(i+1)/3 = x_face/3 ≠ 0**（面 x=2,3,4 → 2/3, 1, 4/3，
红灯值 1.333e+00 = 4/3 同源）。故 **P3 逐点残差/通量精确在声明域内不存在**（`«seed-1_p3_false»`、
`«seed-1_p3_flux_false»`）：E 层 Q_k 精确（F1 绿）与算子层逐点精确在张量质量耦合下不能兼得，
调 M 修逐点精确必破 E 精确（互斥，非调参能救）。

**绿灯正对照（证反非恒红）**：`seed1_1d_residual_exact`（1D 均匀 k=2 残差逐点精确 = −2·h，
probe G3-B 1D uniform GREEN 同款）；`seed1_oneDflux_eq`（1D spec 局部通量逐点精确，
probe P3-flux-exact GREEN 同款）；`seed1_mass_const`（M 逐行和 = h = 1，常数再现）；
`seed1_defect_zero_1d`（1D 退化（无横向质量耦合）残差缺陷 = 0）——失败特异于 2D 张量质量耦合。

**P1–P4 判定**：**P3 死**（本文件，Lean 反例，恒等式级；旁证：G3d 收敛阶 L2 实测 ≈2 预测 3、
k=3 全红；G3-spec 截断斜率实测 2k−2 ≠ 字面 O(h^{2k})）。P1 仅字面死（G1：φ = −2·F_spec + 规范常数，
「F = ∂E/∂u」差因子 −2——文本修正项，结构分解不受损，见 salvageable）。P2 未判死（k=2 PSD/核论证
未受本反例触及；k≥3 不定号是候选自己的 F3 赌注，被 G3d 红灯兑现，非本文件对象）。P4 红灯
（G3c 闭合 1.271e+01/5.098e+01）落在探针自选「覆盖胞求解+边界胞=精确均值」约定内（spec 边界处理为雾区），
不作本反例判据。

**声明适用域**：spec §energy/§consistency 对矩形张量网格（含均匀）声称 Q_k 逐单元精确与
O(h^{2k}) 截断；反例取均匀网格 + Q₂ 单项式 + 深内区（无限网格无边界），全部在域内。
全部数据 ℚ，无浮点。

**信任边界（如实声明）**：`f`（胞平均）、`kOp`/`mOp` 系数为 spec §energy 矩公式的字面输出
（probe.py `energy_matrix_1d`/`mass_matrix_1d` 精确 ℚ 复算一致；kOp 另可由 spec k=2 闭式手推）；
其下游全部代数（缺陷恒等式、绿灯恒等式、¬ 定理）由 Lean 内核核验。数值裁决只作旁证，不冒充形式化证否。

**变异测试（规则 8：断言必须能变红，见 refute-mutation.log）**：
- V1：`mOp` 的 7/360 → 1/360 ⇒ `seed1_mech_identity` 变红；
- V2b：`u` 点值化（胞心 (i+1/2)²），`Rex` 保持精确胞积分 ⇒ `seed1_defect` 变红（缺陷变 1 ≠ 2/3）；
- V3：`oneDflux` 的 1/6 → 1/4 ⇒ `seed1_oneDflux_eq` / `seed1_flux_defect` 变红；
- V4：`mOp` → Id（删横向质量耦合，spec M2 同源）⇒ `seed1_mech_identity` / `seed1_defect` 变红。
（注：单纯全局改 f 不红——缺陷恒等式对任意 f″=2 的二次 f 结构成立；变异必须解耦 u 与精确胞平均，
这也说明 2/3 缺陷不是平均化约定的假象。）

红灯断言：`lake env lean probe/energy/seed-1/refute.lean` 退出 0；`#print axioms` 仅列
标准三项公理；0 sorry/admit/axiom/opaque。
-/

namespace Seed1Refute

set_option maxHeartbeats 200000

/-! ## 0. 反例数据与算子（均匀张量网格 h=1，胞心 i+1/2；全部 ℚ） -/

/-- 胞 i 上 x² 的精确胞平均 = ∫_{[i,i+1]} x² dx = i² + i + 1/3。 -/
def f (i : ℤ) : ℚ := (i : ℚ)^2 + (i : ℚ) + 1/3

/-- Q₂ 单项式 p = x²y² 的精确胞平均张量 u i j = f i * f j。 -/
def u (i j : ℤ) : ℚ := f i * f j

/-- 1D 能量算子（k=2 宽差+曲率核的深内区行；K 行 = [−1/6, −1/3, 1, −1/3, −1/6]）。 -/
def kOp (v : ℤ → ℚ) (i : ℤ) : ℚ :=
  v i - (1/3) * (v (i - 1) + v (i + 1)) - (1/6) * (v (i - 2) + v (i + 2))

/-- 1D 精确质量阵（Q₂ 平均坐标、矩求积 m≤2；M 行 = [−7/360, −1/180, 21/20, −1/180, −7/360]）。 -/
def mOp (v : ℤ → ℚ) (j : ℤ) : ℚ :=
  (21/20) * v j - (1/180) * (v (j - 1) + v (j + 1)) - (7/360) * (v (j - 2) + v (j + 2))

/-- 2D 组装 = Kx⊗My + Mx⊗Ky（spec 核心公式 Kronecker 形）。 -/
def aOp (w : ℤ → ℤ → ℚ) (i j : ℤ) : ℚ :=
  kOp (fun x => mOp (fun y => w x y) j) i + mOp (fun x => kOp (fun y => w x y) j) i

/-- 精确残差参照 ∫_胞(−Δp)，p = x²y²：−2(f i + f j)。 -/
def Rex (i j : ℤ) : ℚ := -2 * (f i + f j)

/-! ## 1. 绿灯正对照（证反非恒红；1D 逐点精确在 probe G3-B 为 GREEN） -/

/-- 1D 均匀 k=2 残差逐点精确：(K f) i = ∫(−p'') = −2（h=1）。 -/
theorem seed1_1d_residual_exact : ∀ i : ℤ, kOp f i = -2 := by
  intro i
  simp only [kOp, f]
  push_cast
  ring

/-- 机理恒等式 (M ḡ)_j − h ḡ_j = −h³g″/12 在 g = y²、h = 1 的实例：mOp f j = f j − 1/6。 -/
theorem seed1_mech_identity : ∀ j : ℤ, mOp f j = f j - 1/6 := by
  intro j
  simp only [mOp, f]
  push_cast
  ring

/-- M 逐行和 = h = 1：常数再现（PSD 质量阵的正规化检验）。 -/
theorem seed1_mass_const : ∀ j : ℤ, mOp (fun _ => 1) j = 1 := by
  intro j
  simp only [mOp]
  ring

/-- 1D spec 局部通量逐点精确（probe P3-flux-exact GREEN 同款）：F = −p'(面) = −2x_face。 -/
theorem seed1_oneDflux_eq : ∀ i : ℤ,
    (f (i - 1) - f (i + 2)) / 6 + (f i - f (i + 1)) / 2 = -2 * ((i : ℚ) + 1) := by
  intro i
  simp only [f]
  push_cast
  ring

/-- 1D 退化（无横向质量耦合）残差缺陷 = 0：(K f) i − ∫(−p'') = 0，失败特异于 2D 张量质量耦合。 -/
theorem seed1_defect_zero_1d : ∀ i : ℤ, kOp f i - (-2) = 0 := by
  intro i
  simp only [kOp, f]
  push_cast
  ring

/-! ## 2. 死点：P3 逐点残差精确为假（2D 均匀，Q₂ 单项式 x²y²，缺陷恒 = 2/3） -/

/-- 逐胞残差缺陷精确恒等式：aOp u i j − Rex i j = 2/3（一切 i j ∈ ℤ，深内区=全域）。 -/
theorem seed1_defect : ∀ i j : ℤ, aOp u i j - Rex i j = 2/3 := by
  intro i j
  simp only [aOp, u, Rex, kOp, mOp, f]
  push_cast
  ring

/-- 显式数据单胞直评（ℚ）：胞 (3,3) 缺陷 = 2/3 ≠ 0（probe 4 深内区胞同值）。 -/
theorem seed1_explicit : aOp u 3 3 - Rex 3 3 = 2/3 := by
  norm_num [aOp, u, Rex, kOp, mOp, f]

/-- **P3 逐点残差精确为假**（探针 G3-B P3-residual-exact-2D 阈值 1e−11 的精确版）：
不存在「对 Q₂ 场在深内区胞上 (Au)_{ij} = ∫_胞(−Δp)」的逐点精确性。 -/
theorem «seed-1_p3_false» : ¬ (∀ i j : ℤ, aOp u i j = Rex i j) := by
  intro hall
  have d := seed1_defect 3 3
  have e := hall 3 3
  simp only [e] at d
  norm_num at d

/-! ## 3. 死点：spec §fluxRule 张量通量逐点精确为假（缺陷 = x_face/3） -/

/-- 1D spec 局部通量（k=2 均值闭式，spec §fluxRule 括号项）。 -/
def oneDflux (i : ℤ) : ℚ := (f (i - 1) - f (i + 2)) / 6 + (f i - f (i + 1)) / 2

/-- spec §fluxRule 张量通量：F^x_{i+1/2,j} = Σ_{j'} M^y_{jj'} [1D 通量(row j')]。 -/
def tflux (i j : ℤ) : ℚ := mOp (fun y => oneDflux i * f y) j

/-- 张量通量缺陷精确恒等式：F_spec(面 i+1/2, j) − F_exact = (i+1)/3 = x_face/3（一切 i j）。 -/
theorem seed1_flux_defect : ∀ i j : ℤ,
    tflux i j - (-2 * ((i : ℚ) + 1) * f j) = ((i : ℚ) + 1) / 3 := by
  intro i j
  simp only [tflux, oneDflux, mOp, f]
  push_cast
  ring

/-- **P3 逐点通量精确为假**：spec §fluxRule 张量通量不复现精确面通量（红灯 1.333e+00 = 4/3 同源：
面 x=2,3,4 缺陷 2/3, 1, 4/3）。 -/
theorem «seed-1_p3_flux_false» : ¬ (∀ i j : ℤ, tflux i j = -2 * ((i : ℚ) + 1) * f j) := by
  intro hall
  have d := seed1_flux_defect 3 3
  have e := hall 3 3
  simp only [e] at d
  norm_num at d

#print axioms Seed1Refute.seed1_1d_residual_exact
#print axioms Seed1Refute.seed1_mech_identity
#print axioms Seed1Refute.seed1_defect
#print axioms Seed1Refute.seed1_explicit
#print axioms Seed1Refute.«seed-1_p3_false»
#print axioms Seed1Refute.seed1_flux_defect
#print axioms Seed1Refute.«seed-1_p3_flux_false»

end Seed1Refute
