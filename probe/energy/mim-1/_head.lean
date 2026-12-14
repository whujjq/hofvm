import Mathlib

/-!
# probe/energy/mim-1/refute.lean —— mim-1（CondDDR-k2）证反：P1 面局部单值通量为假（A 类反例）

候选规格 `probe/energy/mim-1/spec.md`；被证伪项 = 契约 **P1「面局部单值、两端反号、
边界面单侧项」**（spec conservation：「同一面两侧的贡献合成单值通量……天然单值、
方向由面法向约定给两端反号」「望远镜恒等式……内部面成对相消」），failureClass
**A（数学障碍——命题在声明域内为假，非工程瑕疵）**。本文件把数值裁决
（verdict-num.json 红灯 G1a/G1b/G1c/G1d/G1e）升格为**机器可查反例**（先例：
`HOFVM/NstarCounterexample.lean`、`HrowBridge.hrow_general_form_false`、
`NormBridge.no_l2_energyNorm_equivalence`、`probe/energy/{mim-2,fe-1}/refute.lean`）。

**数学契约（全程一致，勿用旧口径）**：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；
r = ∇_u E = G_hᵀφ（单元残差）。P1 义务 = 显式构造 F̂ 并证 r = D_hᵀF̂
（**面局部单值、两端反号**、边界面单侧项）——链式法则本身不给出这个分解。
mim-1 全局未知是面基矩 u ∈ ℝ^{2F}（spec §variables），单元均值 c_K 被凝聚；
契约的「单元残差」取自然胞残差 r_c = ∇_cE（verdict G1c/G1d 的对象，与 probe 逐位同源）。
2 胞 patch 上 r = D_hᵀF̂ 的展开即 r_{c,K} = Σ_{σ⊂∂K} ε_{Kσ} F̂_σ，ε_{Kσ} = ±1、
共享面两胞反号、边界面单侧——这是本文件证伪的等式形态。

**最小反例（最小 patch + 显式数据，ℚ 上精确求值）**：**m2c = 两单位方格共享一内面**
（2 胞 / 7 面；K₀ = [0,1]²、K₁ = [1,2]²，共享面 σ = face0 = (1,0)–(1,1)）——
含内面的最小 patch，k=2 面基矩（每面 u⁰ 均值 + u¹ 一阶中心矩），全部有理几何。
mim-1 局部 Hessian A = N + S（凝聚前后同块，c 槽 = slot 8）在两胞上平移协变，
其 c 行（= 胞均值残差 r_{c,K} = ∂E_K/∂c_K 的系数）精确为

    A 8 · = [-6, 0, -6, 0, -6, 0, -6, 0, 24]   （`a_crow` 见证，ℚ 字面）

即 r_{c,K} = 24 c_K − 6 Σ_{i<4} u_i⁰。共享面均值 u_0⁰ 在 K₀（局部 slot 2）与
K₁（局部 slot 6）各贡献 −6 ⇒ **望远镜缺陷（G1d 红灯值逐位）**：

    ∂(r_{c,0} + r_{c,1})/∂u_0⁰ = (−6) + (−6) = **−12 ≠ 0**（`mim1_G1d_defect`）。

任何面局部单值、两端反号 F̂ 的分解都必须使 Σ_K r_{c,K} 与内面变量无关
（内面项 ε₊F̂ + ε₋F̂ = 0 相消，边界面 F̂ 各自单侧、不依赖内面变量）——
实测系数 −12 ≠ 0 ⇒ **P1 分解不存在**（`«mim-1_p1_false»`）。该缺陷是常数、
状态无关、精确 ℚ，且 u¹ 定向通道同时为 0（`mim1_G1d_defect_j1` 绿对照，
probe G1c-m2c-j1 = 0 同款）——断言可绿可红、非空洞。

**证书层（字面数据 = 构造精确输出，逐层核验，不信任任何矩阵求逆算法）**：
`ginv{0,1}{L,R}`（(MᵀM) 双向逆证书）、`clift_gram{0,1}`（CliftᵀClift = MᵀM ⇒
Ginv 同时是稳定项投影所需 (CliftᵀClift)⁻¹）、`clift{0,1}_eq`（Clift = Permᵀ·Mom）、
`r{0,1}_eq`（R = Ginv·Momᵀ·Perm）、`g{0,1}_eq`（G = GradD·R）、`n_eq{0,1}`
（N = Gᵀ·Gram·G，双胞核验）、`proj_eq{0,1}`（Proj = I − Clift·Ginv·Cliftᵀ）、
`s_eq`（S = ½ ProjᵀProj，spec §kernel 规范形 |K|/h_K²·Gram(Π_{C_K^⊥})，
单位方格 |K|/h² = 1/2）。所有证书陈述按**逐项显式和**书写（矩阵积/转置的
entry 展开，即 `Matrix.mul_apply`/`transpose_apply` 的 rfl 内容）——绕开
Mathlib v4.35 中 `Mul`/`HMul` 实例在字面矩阵上的 simp 匹配陷阱；下标归一引理
`fin4_3`/`fin7_*`/`fin9_8` 把数字下标改写成 `Fin.succ` 链使 `cons_val_*` 可归约。
**信任边界（如实声明）**：Mom0/Mom1/Perm/Gram0/Gram1/GradD 为几何数据字面
（面矩泛函、单项式微分、P₁² Gram、目标矩映射，由 `refute-data.py`（精确 ℚ，
禁浮点）从 spec §energy 构造逐项复算并断言一致）；其**下游全部代数**
（含一切矩阵求逆的正确性）由 Lean 内核核验。

**死点（一句话）**：mim-1 把「E 对共享面变量的链式求导合成」误当「面局部单值、
两端反号的守恒通量」——P₂ 重建使 r_{c,K} 依赖整胞数据（24c_K − 6Σu_i⁰），
共享面均值两端系数 (−6)+(−6) = −12 不相消，而任何面局部单值两端反号 F̂ 都
强制它相消 ⇒ r = D_hᵀF̂ 的 P1 分解在声明域内不存在（spec §conservation 的
「天然单值」与「内面成对相消」两步均为假；链式法则只给「一个数一面」的合成
导数 F̂ = Σ_K φ，它不是面局部两端反号通量）。

**P1–P4 判定**：**P1 死**（本文件，Lean 反例，恒等式级）；P2 未判（数值漏斗
G1 红即停——单胞 ker A_K = span{U(1)} 维 1 非判据，Suite 矩判据未跑）；
P3/P4 未跑（G1 判死按纪律停止）。独立数值佐证（不冒充形式化证否）：
G1a 逐胞 φ 非单值、G1b 非两端反号（常数项 13435/2738）、G1e 物理重构通量
非恒等单值（183/37）——均见 verdict-num.json / probe.py g1。

**声明适用域**：spec §energy/§conservation 对 k=2、凸多边形胞腔（三角形/凸四边形
起步）声称该守恒机制；m2c（两单位方格）是声明域内含内面的最小 patch，
反例恒等式级、ℚ 精确、状态无关。

**绿灯正对照（证反非恒红）**：`mim1_G1d_defect_j1`（u¹ 通道缺陷 = 0，probe 同款
GREEN）；`mim1_ctrl_good_variant`（存在满足两端反号的面局部单值分解的守恒残差族，
证伪框架假设可满足、非空洞）。

红灯断言：`lake env lean probe/energy/mim-1/refute.lean` 退出 0；`#print axioms` 仅列
标准三项公理；0 sorry/admit/axiom/opaque。
-/

namespace Mim1Refute

open Matrix BigOperators

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ## 0. 反例数据（m2c 两单位方格；字面 = `refute-data.py` 精确 ℚ 输出）-/

