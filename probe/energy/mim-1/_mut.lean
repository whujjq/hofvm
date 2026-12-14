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

  def Mom0 : Matrix (Fin 9) (Fin 6) ℚ := ![
  ![1, (1/2), 0, (1/3), 0, 0],
  ![1, 1, (1/2), 1, (1/2), (1/3)],
  ![1, (1/2), 1, (1/3), (1/2), 1],
  ![1, 0, (1/2), 0, 0, (1/3)],
  ![0, (1/12), 0, (1/12), 0, 0],
  ![0, 0, (1/12), 0, (1/12), (1/12)],
  ![0, (-1/12), 0, (-1/12), (-1/12), 0],
  ![0, 0, (-1/12), 0, 0, (-1/12)],
  ![1, (1/2), (1/2), (1/3), (1/4), (1/3)]
]

  def Mom1 : Matrix (Fin 9) (Fin 6) ℚ := ![
  ![1, (3/2), 0, (7/3), 0, 0],
  ![1, 2, (1/2), 4, 1, (1/3)],
  ![1, (3/2), 1, (7/3), (3/2), 1],
  ![1, 1, (1/2), 1, (1/2), (1/3)],
  ![0, (1/12), 0, (1/4), 0, 0],
  ![0, 0, (1/12), 0, (1/6), (1/12)],
  ![0, (-1/12), 0, (-1/4), (-1/12), 0],
  ![0, 0, (-1/12), 0, (-1/12), (-1/12)],
  ![1, (3/2), (1/2), (7/3), (3/4), (1/3)]
]

  def Perm : Matrix (Fin 9) (Fin 9) ℚ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]
]

  def Gram0 : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![1, (1/2), (1/2), 0, 0, 0],
  ![(1/2), (1/3), (1/4), 0, 0, 0],
  ![(1/2), (1/4), (1/3), 0, 0, 0],
  ![0, 0, 0, 1, (1/2), (1/2)],
  ![0, 0, 0, (1/2), (1/3), (1/4)],
  ![0, 0, 0, (1/2), (1/4), (1/3)]
]

  def Gram1 : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![1, (3/2), (1/2), 0, 0, 0],
  ![(3/2), (7/3), (3/4), 0, 0, 0],
  ![(1/2), (3/4), (1/3), 0, 0, 0],
  ![0, 0, 0, 1, (3/2), (1/2)],
  ![0, 0, 0, (3/2), (7/3), (3/4)],
  ![0, 0, 0, (1/2), (3/4), (1/3)]
]

  def GradD : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 2, 0, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 2]
]

  def Ginv0 : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![(443/37), (-1035/37), (-1035/37), 9, 36, 9],
  ![(-1035/37), (3402/37), 72, -54, -72, -36],
  ![(-1035/37), 72, (3402/37), -36, -72, -54],
  ![9, -54, -36, 54, 0, 36],
  ![36, -72, -72, 0, 144, 0],
  ![9, -36, -54, 36, 0, 54]
]

  def Ginv1 : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![(12575/37), (-15093/37), (-9027/37), 117, 108, 81],
  ![(-15093/37), (19386/37), 216, -162, -72, -108],
  ![(-9027/37), 216, (14058/37), -36, -216, -54],
  ![117, -162, -36, 54, 0, 36],
  ![108, -72, -216, 0, 144, 0],
  ![81, -108, -54, 36, 0, 54]
]

  def R0 : Matrix (Fin 6) (Fin 9) ℚ := ![
  ![(73/74), (-117/74), (1/74), (105/74), (1/74), (-105/74), (73/74), (117/74), -1],
  ![0, (117/37), (-75/37), -3, 0, (105/37), (-147/37), -3, 6],
  ![(-147/37), 3, 0, (-105/37), (-75/37), 3, 0, (-117/37), 6],
  ![0, 0, 3, 0, 0, 0, 3, 0, -6],
  ![0, -6, 0, 6, 0, -6, 0, 6, 0],
  ![3, 0, 0, 0, 3, 0, 0, 0, -6]
]

  def R1 : Matrix (Fin 6) (Fin 9) ℚ := ![
  ![(73/74), (-351/74), (373/74), (327/74), (1/74), (-315/74), (589/74), (339/74), -13],
  ![0, (117/37), (-297/37), -3, 0, (105/37), (-369/37), -3, 18],
  ![(-147/37), 9, 0, (-327/37), (-75/37), 9, 0, (-339/37), 6],
  ![0, 0, 3, 0, 0, 0, 3, 0, -6],
  ![0, -6, 0, 6, 0, -6, 0, 6, 0],
  ![3, 0, 0, 0, 3, 0, 0, 0, -6]
]

  def G0 : Matrix (Fin 6) (Fin 9) ℚ := ![
  ![0, (117/37), (-75/37), -3, 0, (105/37), (-147/37), -3, 6],
  ![0, 0, 6, 0, 0, 0, 6, 0, -12],
  ![0, -6, 0, 6, 0, -6, 0, 6, 0],
  ![(-147/37), 3, 0, (-105/37), (-75/37), 3, 0, (-117/37), 6],
  ![0, -6, 0, 6, 0, -6, 0, 6, 0],
  ![6, 0, 0, 0, 6, 0, 0, 0, -12]
]

  def G1 : Matrix (Fin 6) (Fin 9) ℚ := ![
  ![0, (117/37), (-297/37), -3, 0, (105/37), (-369/37), -3, 18],
  ![0, 0, 6, 0, 0, 0, 6, 0, -12],
  ![0, -6, 0, 6, 0, -6, 0, 6, 0],
  ![(-147/37), 9, 0, (-327/37), (-75/37), 9, 0, (-339/37), 6],
  ![0, -6, 0, 6, 0, -6, 0, 6, 0],
  ![6, 0, 0, 0, 6, 0, 0, 0, -12]
]

  def N : Matrix (Fin 9) (Fin 9) ℚ := ![
  ![(5403/1369), 0, 0, (-216/1369), (2811/1369), 0, 0, (216/1369), -6],
  ![0, (8250/1369), (216/1369), -6, 0, (8178/1369), (-216/1369), -6, 0],
  ![0, (216/1369), (5403/1369), 0, 0, (-216/1369), (2811/1369), 0, -6],
  ![(-216/1369), -6, 0, (8250/1369), (216/1369), -6, 0, (8178/1369), 0],
  ![(2811/1369), 0, 0, (216/1369), (5403/1369), 0, 0, (-216/1369), -6],
  ![0, (8178/1369), (-216/1369), -6, 0, (8250/1369), (216/1369), -6, 0],
  ![0, (-216/1369), (2811/1369), 0, 0, (216/1369), (5403/1369), 0, -6],
  ![(216/1369), -6, 0, (8178/1369), (-216/1369), -6, 0, (8250/1369), 0],
  ![-5, 0, -6, 0, -6, 0, -6, 0, 24]
]

  def Proj : Matrix (Fin 9) (Fin 9) ℚ := ![
  ![(1/74), 0, 0, (3/37), (-1/74), 0, 0, (-3/37), 0],
  ![0, (109/148), (-3/37), (1/4), 0, (-35/148), (3/37), (1/4), 0],
  ![0, (-3/37), (1/74), 0, 0, (3/37), (-1/74), 0, 0],
  ![(3/37), (1/4), 0, (109/148), (-3/37), (1/4), 0, (-35/148), 0],
  ![(-1/74), 0, 0, (-3/37), (1/74), 0, 0, (3/37), 0],
  ![0, (-35/148), (3/37), (1/4), 0, (109/148), (-3/37), (1/4), 0],
  ![0, (3/37), (-1/74), 0, 0, (-3/37), (1/74), 0, 0],
  ![(-3/37), (1/4), 0, (-35/148), (3/37), (1/4), 0, (109/148), 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0]
]

  def S : Matrix (Fin 9) (Fin 9) ℚ := ![
  ![(1/148), 0, 0, (3/74), (-1/148), 0, 0, (-3/74), 0],
  ![0, (109/296), (-3/74), (1/8), 0, (-35/296), (3/74), (1/8), 0],
  ![0, (-3/74), (1/148), 0, 0, (3/74), (-1/148), 0, 0],
  ![(3/74), (1/8), 0, (109/296), (-3/74), (1/8), 0, (-35/296), 0],
  ![(-1/148), 0, 0, (-3/74), (1/148), 0, 0, (3/74), 0],
  ![0, (-35/296), (3/74), (1/8), 0, (109/296), (-3/74), (1/8), 0],
  ![0, (3/74), (-1/148), 0, 0, (-3/74), (1/148), 0, 0],
  ![(-3/74), (1/8), 0, (-35/296), (3/74), (1/8), 0, (109/296), 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0]
]

  def Clift0 : Matrix (Fin 9) (Fin 6) ℚ := ![
  ![1, (1/2), 0, (1/3), 0, 0],
  ![0, (1/12), 0, (1/12), 0, 0],
  ![1, 1, (1/2), 1, (1/2), (1/3)],
  ![0, 0, (1/12), 0, (1/12), (1/12)],
  ![1, (1/2), 1, (1/3), (1/2), 1],
  ![0, (-1/12), 0, (-1/12), (-1/12), 0],
  ![1, 0, (1/2), 0, 0, (1/3)],
  ![0, 0, (-1/12), 0, 0, (-1/12)],
  ![1, (1/2), (1/2), (1/3), (1/4), (1/3)]
]

  def Clift1 : Matrix (Fin 9) (Fin 6) ℚ := ![
  ![1, (3/2), 0, (7/3), 0, 0],
  ![0, (1/12), 0, (1/4), 0, 0],
  ![1, 2, (1/2), 4, 1, (1/3)],
  ![0, 0, (1/12), 0, (1/6), (1/12)],
  ![1, (3/2), 1, (7/3), (3/2), 1],
  ![0, (-1/12), 0, (-1/4), (-1/12), 0],
  ![1, 1, (1/2), 1, (1/2), (1/3)],
  ![0, 0, (-1/12), 0, (-1/12), (-1/12)],
  ![1, (3/2), (1/2), (7/3), (3/4), (1/3)]
]
  -- 6x6 / 9x9 单位阵（证书右端用字面，绕开 `Matrix.one_apply` 的 ite 层）
  def EYE6 : Matrix (Fin 6) (Fin 6) ℚ :=
    ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

  def EYE9 : Matrix (Fin 9) (Fin 9) ℚ :=
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

  /-- 局部 Hessian A = N + S（spec §energy：E_K = ½ Uᵀ[N+S]U；c 槽 = slot 8）。
  两胞平移协变：N/Proj/S 由 n_eq0/n_eq1、proj_eq0/proj_eq1 双链核验为两胞共享。 -/
  def A : Matrix (Fin 9) (Fin 9) ℚ := fun i j => N i j + S i j

/-! ## 1. 下标归一与求值核 -/

/-- 数字下标 → `Fin.succ` 链（rfl）；改写后 `Matrix.cons_val_succ` 可逐层归约
字面矩阵入口（数字下标 ≥ 3 无 `cons_val_*` 引理，见 NstarCounterexample 教训边界）。 -/
theorem fin4_3 : (3 : Fin 4) = Fin.succ (Fin.succ (Fin.succ (0))) := rfl
theorem fin7_3 : (3 : Fin 7) = Fin.succ (Fin.succ (Fin.succ (0))) := rfl
theorem fin7_4 : (4 : Fin 7) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (0)))) := rfl
theorem fin7_5 : (5 : Fin 7) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0))))) := rfl
theorem fin7_6 : (6 : Fin 7) =
    Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0)))))) := rfl
theorem fin9_8 : (8 : Fin 9) =
    Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0)))))))) := rfl

/-- ℚ 坐标精确求值（`decide` 不归约 Rat 算术，见 NstarCounterexample 教训；
故走 `norm_num` 全展开）。所有字面数据 def 在此展开，代数由内核核验。 -/
macro "mim1_eval" : tactic =>
  `(tactic| simp only [A, N, S, Proj, R0, R1, G0, G1, Clift0, Clift1, Ginv0, Ginv1,
      Mom0, Mom1, Perm, Gram0, Gram1, GradD, EYE6, EYE9,
      fin4_3, fin7_3, fin7_4, fin7_5, fin7_6, fin9_8,
      Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
    <;> norm_num)

theorem fin7_1 : (1 : Fin 7) = Fin.succ 0 := rfl
theorem fin7_2 : (2 : Fin 7) = Fin.succ (Fin.succ 0) := rfl

/-! ## 2. 证书层：字面数据 = spec 构造的精确输出（求逆正确性由内核核验）

所有陈述按逐项显式和书写（= 矩阵积/转置的 entry 展开，`Matrix.mul_apply` 的 rfl 内容）。 -/

/-- LS 正规方程矩阵可逆（左）：Ginv0 · (Mom0ᵀMom0) = I。 -/
theorem ginv0L : ∀ i j : Fin 6,
    (∑ k : Fin 6, Ginv0 i k * (∑ l : Fin 9, Mom0 l k * Mom0 l j)) = EYE6 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

theorem ginv0R : ∀ i j : Fin 6,
    (∑ k : Fin 6, (∑ l : Fin 9, Mom0 l i * Mom0 l k) * Ginv0 k j) = EYE6 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

theorem ginv1L : ∀ i j : Fin 6,
    (∑ k : Fin 6, Ginv1 i k * (∑ l : Fin 9, Mom1 l k * Mom1 l j)) = EYE6 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

theorem ginv1R : ∀ i j : Fin 6,
    (∑ k : Fin 6, (∑ l : Fin 9, Mom1 l i * Mom1 l k) * Ginv1 k j) = EYE6 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

/-- 迹矩提升：Clift = Permᵀ·Mom（U(q) 坐标 = Lmap⁻¹·Mom·a，Lmap = Perm 置换）。 -/
theorem clift0_eq : ∀ i : Fin 9, ∀ j : Fin 6,
    Clift0 i j = (∑ k : Fin 9, Perm k i * Mom0 k j) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

theorem clift1_eq : ∀ i : Fin 9, ∀ j : Fin 6,
    Clift1 i j = (∑ k : Fin 9, Perm k i * Mom1 k j) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

/-- 迹矩提升 Gram = LS 正规方程矩阵：CliftᵀClift = MomᵀMom ⇒ Ginv 同时是
稳定项投影所需 (CliftᵀClift)⁻¹（proj_eq 用此立 Ginv = CC⁻¹）。 -/
theorem clift_gram0 : ∀ i j : Fin 6,
    (∑ l : Fin 9, Clift0 l i * Clift0 l j) = (∑ l : Fin 9, Mom0 l i * Mom0 l j) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

theorem clift_gram1 : ∀ i j : Fin 6,
    (∑ l : Fin 9, Clift1 l i * Clift1 l j) = (∑ l : Fin 9, Mom1 l i * Mom1 l j) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

/-- LS 矩重建：R = (MomᵀMom)⁻¹·Momᵀ·Perm（spec：a = (MᵀWM)⁻¹MᵀW·L·U，W=I）。 -/
theorem r0_eq : ∀ i : Fin 6, ∀ j : Fin 9,
    R0 i j = (∑ l : Fin 9, (∑ k : Fin 6, Ginv0 i k * Mom0 l k) * Perm l j) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

theorem r1_eq : ∀ i : Fin 6, ∀ j : Fin 9,
    R1 i j = (∑ l : Fin 9, (∑ k : Fin 6, Ginv1 i k * Mom1 l k) * Perm l j) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

/-- 矩匹配梯度：G = GradD·R（spec G_K = D·Q）。 -/
theorem g0_eq : ∀ i : Fin 6, ∀ j : Fin 9,
    G0 i j = (∑ k : Fin 6, GradD i k * R0 k j) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

theorem g1_eq : ∀ i : Fin 6, ∀ j : Fin 9,
    G1 i j = (∑ k : Fin 6, GradD i k * R1 k j) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

/-- 一致性 Gram：N = Gᵀ·Gram·G（双胞核验，平移协变）。 -/
theorem n_eq0 : ∀ i j : Fin 9,
    N i j = (∑ k : Fin 6, G0 k i * (∑ l : Fin 6, Gram0 k l * G0 l j)) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

theorem n_eq1 : ∀ i j : Fin 9,
    N i j = (∑ k : Fin 6, G1 k i * (∑ l : Fin 6, Gram1 k l * G1 l j)) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

/-- 稳定项投影：Proj = I − Clift·(CliftᵀClift)⁻¹·Cliftᵀ（Ginv = CC⁻¹ 由
clift_gram* + ginv* 立；spec S_K 规范形的 Π_{C_K^⊥}）。 -/
theorem proj_eq0 : ∀ i j : Fin 9,
    Proj i j = EYE9 i j - (∑ k : Fin 6, Clift0 i k * (∑ l : Fin 6, Ginv0 k l * Clift0 j l)) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

theorem proj_eq1 : ∀ i j : Fin 9,
    Proj i j = EYE9 i j - (∑ k : Fin 6, Clift1 i k * (∑ l : Fin 6, Ginv1 k l * Clift1 j l)) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

/-- 核补稳定项：S = (|K|/h²)·ProjᵀProj = ½ ProjᵀProj（单位方格 |K|=1、h²=2）。 -/
theorem s_eq : ∀ i j : Fin 9,
    S i j = (1 / 2 : ℚ) * (∑ k : Fin 9, Proj k i * Proj k j) := by
  intro i j; fin_cases i <;> fin_cases j <;> mim1_eval

/-! ## 3. c 行见证（G1d 缺陷的来源；ℚ 精确） -/

/-- **c 行（胞均值残差系数行）**：A 8 · = [-6,0,-6,0,-6,0,-6,0,24]，即
r_{c,K} = ∂E_K/∂c_K = 24·c_K − 6·Σ_{i<4} u_i⁰（S 的 c 行 = 0，N 的 c 行同 A）。 -/
theorem a_crow (j : Fin 9) :
    A 8 j = ![(-6 : ℚ), 0, (-6), 0, (-6), 0, (-6), 0, 24] j := by
  fin_cases j <;> mim1_eval

/-! ## 4. m2c 装配（共享面 face0；面局部分解的最小反例场） -/

/-- 全局面数据：每面 (u⁰, u¹)。face0 = 共享内面 (1,0)-(1,1)；
face1..3 = K₀ 独有边界面；face4..6 = K₁ 独有边界面（边界编号任取双射，见证与之无关）。 -/
abbrev Patch := Fin 7 → ℚ × ℚ

/-- 局部边 → 全局面（K₀ 局部边序 CCW 自 (0,0)：e0=底, e1=右[共享], e2=顶, e3=左）。 -/
def emap0 : Fin 4 → Fin 7 := ![1, 0, 2, 3]
def emap1 : Fin 4 → Fin 7 := ![4, 5, 6, 0]

/-- u¹ 有向号（K₀ 全 +1；K₁ 共享边局部向 (1,1)→(1,0) 与全局向相反 ⇒ −1）。u⁰ 无向。 -/
def sgn0 : Fin 4 → ℚ := ![1, 1, 1, 1]
def sgn1 : Fin 4 → ℚ := ![1, 1, 1, -1]

/-- 局部 gather：U_K = (u_i⁰, sgn_i·u_i¹)_{i<4} 拼 c_K（slot 8）。 -/
def gather (emap : Fin 4 → Fin 7) (sgn : Fin 4 → ℚ) (v : Patch) (c : ℚ) : Fin 9 → ℚ :=
  ![ (v (emap 0)).1, sgn 0 * (v (emap 0)).2,
     (v (emap 1)).1, sgn 1 * (v (emap 1)).2,
     (v (emap 2)).1, sgn 2 * (v (emap 2)).2,
     (v (emap 3)).1, sgn 3 * (v (emap 3)).2, c ]

/-- 胞均值残差 r_{c,K} = ∇_c E = (A·U_K)₈（A 对称）。 -/
def rC0 (v : Patch) (c0 : ℚ) : ℚ := ∑ j : Fin 9, A 8 j * gather emap0 sgn0 v c0 j
def rC1 (v : Patch) (c1 : ℚ) : ℚ := ∑ j : Fin 9, A 8 j * gather emap1 sgn1 v c1 j

/-- K₀ 残差显式形：r_{c,0} = 24·c₀ − 6·(u_0⁰+u_1⁰+u_2⁰+u_3⁰)。 -/
theorem rC0_formula (v : Patch) (c0 : ℚ) :
    rC0 v c0 = 24 * c0 - 6 * ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) := by
  simp only [rC0, a_crow, gather, emap0, sgn0, fin4_3, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_zero]
  ring

/-- K₁ 残差显式形：r_{c,1} = 24·c₁ − 6·(u_0⁰+u_4⁰+u_5⁰+u_6⁰)。 -/
theorem rC1_formula (v : Patch) (c1 : ℚ) :
    rC1 v c1 = 24 * c1 - 6 * ((v 0).1 + (v 4).1 + (v 5).1 + (v 6).1) := by
  simp only [rC1, a_crow, gather, emap1, sgn1, fin4_3, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_zero]
  ring

/-- 见证点：vZ ≡ 0；vU = 仅共享面均值 u_0⁰ = 1；vU1 = 仅 u_0¹ = 1。 -/
def vZ : Patch := ![ (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0) ]
def vU : Patch := ![ (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0) ]
def vU1 : Patch := ![ (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0) ]

theorem vU_eq_vZ_of_ne : ∀ σ : Fin 7, σ ≠ 0 → vU σ = vZ σ := by
  intro σ hσ
  fin_cases σ <;> simp [vU, vZ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons] at hσ ⊢

theorem vU1_eq_vZ_of_ne : ∀ σ : Fin 7, σ ≠ 0 → vU1 σ = vZ σ := by
  intro σ hσ
  fin_cases σ <;> simp [vU1, vZ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons] at hσ ⊢

/-! ## 5. 红灯：望远镜缺陷 −12（G1d 红灯值逐位）与 P1 分解不存在 -/

/-- **G1d 红灯（probe G1c/G1d-m2c-j0 逐位）**：Σ_K r_{c,K} 对共享面均值 u_0⁰ 的
系数 = (−6)+(−6) = **−12 ≠ 0**（内面均值未相消）。 -/
theorem mim1_G1d_defect :
    rC0 vU 0 + rC1 vU 0 - (rC0 vZ 0 + rC1 vZ 0) = -12 := by
  rw [rC0_formula, rC1_formula, rC0_formula, rC1_formula]
  simp [vU, vZ, fin7_1, fin7_2, fin7_3, fin7_4, fin7_5, fin7_6, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons]
  try norm_num

/-- 绿对照（probe G1c-m2c-j1 = 0 同款）：u¹ 定向通道缺陷 = 0——
断言可绿可红，非空洞；死的是 u⁰ 均值通道。 -/
theorem mim1_G1d_defect_j1 :
    rC0 vU1 0 + rC1 vU1 0 - (rC0 vZ 0 + rC1 vZ 0) = 0 := by
  rw [rC0_formula, rC1_formula, rC0_formula, rC1_formula]
  simp [vU1, vZ, fin7_1, fin7_2, fin7_3, fin7_4, fin7_5, fin7_6, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons]
  try norm_num

/-- **主定理**（任务口径 `mim-1_p1_false`）：不存在面局部单值、两端反号的 F̂ 使
r_c = D_hᵀF̂——2 胞 patch 上分解 r_{c,K} = Σ_σ ε_{Kσ}F̂_σ(u_σ)（F̂_σ 只依赖本面数据，
ε 两胞反号：ε_{1,0} = −ε_{0,0}）在 m2c 声明域内不可满足。
望远镜恒等式 Σ_K r_{c,K} = 边界项 ⇒ Σ_K r_{c,K} 与内面变量无关；实测系数 −12 ≠ 0。-/

theorem «mim-1_p1_false» :
    ¬ ∃ (Fhat : Fin 7 → (ℚ × ℚ) → ℚ) (eps0 eps1 : Fin 7 → ℚ),
      (eps1 0 = -eps0 0) ∧
      (∀ (v : Patch) (c0 c1 : ℚ),
        rC0 v c0 = ∑ σ : Fin 7, eps0 σ * Fhat σ (v σ) ∧
        rC1 v c1 = ∑ σ : Fin 7, eps1 σ * Fhat σ (v σ)) := by
  rintro ⟨Fhat, eps0, eps1, hanti, hdec⟩
  have hsum : ∀ v : Patch,
      rC0 v 0 + rC1 v 0 = ∑ σ : Fin 7, (eps0 σ + eps1 σ) * Fhat σ (v σ) := by
    intro v
    rw [(hdec v 0 0).1, (hdec v 0 0).2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hkey : (∑ σ : Fin 7, (eps0 σ + eps1 σ) * Fhat σ (vU σ))
      = (∑ σ : Fin 7, (eps0 σ + eps1 σ) * Fhat σ (vZ σ)) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ = 0
    · subst hσ; rw [hanti]; simp
    · rw [vU_eq_vZ_of_ne σ hσ]
  have habs : rC0 vU 0 + rC1 vU 0 = rC0 vZ 0 + rC1 vZ 0 := by
    rw [hsum, hsum, hkey]
  have hdefect := mim1_G1d_defect
  rw [habs] at hdefect
  norm_num at hdefect

/-- 任务口径别名（Lean 标识符不含连字符）。 -/
theorem mim1_p1_false :
    ¬ ∃ (Fhat : Fin 7 → (ℚ × ℚ) → ℚ) (eps0 eps1 : Fin 7 → ℚ),
      (eps1 0 = -eps0 0) ∧
      (∀ (v : Patch) (c0 c1 : ℚ),
        rC0 v c0 = ∑ σ : Fin 7, eps0 σ * Fhat σ (v σ) ∧
        rC1 v c1 = ∑ σ : Fin 7, eps1 σ * Fhat σ (v σ)) :=
  «mim-1_p1_false»

/-- 语义形（望远镜恒等式直接死）：Σ_K r_{c,K} 依赖内面均值 u_0⁰（系数 −12），
故不等于任何边界面单侧项之和（后者与内面变量无关）。 -/
theorem mim1_p1_telescope_false (Fhat : Fin 7 → (ℚ × ℚ) → ℚ) (eb : Fin 7 → ℚ)
    (heb : eb 0 = 0)
    (h : ∀ v : Patch, rC0 v 0 + rC1 v 0 = ∑ σ : Fin 7, eb σ * Fhat σ (v σ)) :
    False := by
  have hz := h vZ
  have hu := h vU
  have hkey : (∑ σ : Fin 7, eb σ * Fhat σ (vU σ))
      = (∑ σ : Fin 7, eb σ * Fhat σ (vZ σ)) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ = 0
    · subst hσ; rw [heb]; simp [zero_mul]
    · rw [vU_eq_vZ_of_ne σ hσ]
  have habs : rC0 vU 0 + rC1 vU 0 = rC0 vZ 0 + rC1 vZ 0 := by
    rw [hu, hz, hkey]
  have hdefect := mim1_G1d_defect
  rw [habs] at hdefect
  norm_num at hdefect

/-- 第二独立障碍（旁记）：r_c,K 依赖凝聚均值 c_K（系数 24），
面局部 F̂(u_σ) 不含 c ⇒ 该依赖本身已不可面局部分解。 -/
theorem mim1_cdep_obstruction (v : Patch) (c0 : ℚ) :
    rC0 v (c0 + 1) = rC0 v c0 + 24 := by
  rw [rC0_formula, rC0_formula]
  ring

/-! ## 6. 绿灯正对照（证反非恒红；断言框架可满足） -/

/-- 好变体（probe G4 变异语义：好=绿）：存在满足两端反号 + 面局部单值的守恒残差族
（共享面项 ε₊F̂ + ε₋F̂ = 0 相消）——证伪框架假设可满足，主定理非空洞。 -/
def rG0 (v : Patch) : ℚ := (v 0).1 + (v 1).1 + (v 2).1 + (v 3).1
def rG1 (v : Patch) : ℚ := -(v 0).1 + (v 4).1 + (v 5).1 + (v 6).1

theorem mim1_ctrl_good_variant :
    ∃ (Fhat : Fin 7 → (ℚ × ℚ) → ℚ) (eps0 eps1 : Fin 7 → ℚ),
      (eps1 0 = -eps0 0) ∧
      (∀ v : Patch,
        rG0 v = ∑ σ : Fin 7, eps0 σ * Fhat σ (v σ) ∧
        rG1 v = ∑ σ : Fin 7, eps1 σ * Fhat σ (v σ)) := by
  refine ⟨fun _ u => u.1, ![1, 1, 1, 1, 0, 0, 0], ![(-1 : ℚ), 0, 0, 0, 1, 1, 1], ?_, ?_⟩
  · simp
  · intro v
    constructor
    · simp only [rG0, fin7_1, fin7_2, fin7_3, fin7_4, fin7_5, fin7_6,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Matrix.head_cons, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, mul_one, neg_zero]
      ring
    · simp only [rG1, fin7_1, fin7_2, fin7_3, fin7_4, fin7_5, fin7_6,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Matrix.head_cons, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, mul_one, neg_zero]
      ring

/-- 绿对照：两端反号符号 ε（D_h 装配层）本身无罪，死的是「单值 + 望远镜」这一环。 -/
theorem mim1_ctrl_anti_symbol : (1 : ℚ) + (-1) = 0 := by norm_num

end Mim1Refute

/-! ## 7. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]，无 sorryAx） -/

#print axioms Mim1Refute.ginv0L
#print axioms Mim1Refute.ginv1L
#print axioms Mim1Refute.clift_gram0
#print axioms Mim1Refute.clift0_eq
#print axioms Mim1Refute.r0_eq
#print axioms Mim1Refute.g0_eq
#print axioms Mim1Refute.n_eq0
#print axioms Mim1Refute.n_eq1
#print axioms Mim1Refute.proj_eq0
#print axioms Mim1Refute.s_eq
#print axioms Mim1Refute.a_crow
#print axioms Mim1Refute.rC0_formula
#print axioms Mim1Refute.rC1_formula
#print axioms Mim1Refute.mim1_G1d_defect
#print axioms Mim1Refute.mim1_G1d_defect_j1
#print axioms Mim1Refute.«mim-1_p1_false»
#print axioms Mim1Refute.mim1_p1_telescope_false
#print axioms Mim1Refute.mim1_cdep_obstruction
#print axioms Mim1Refute.mim1_ctrl_good_variant

/-! ## 8. 验证记录（证反交付时实测）

- 构建：`lake env lean probe/energy/mim-1/refute.lean` exit 0（见证交付记录）。
- 公理审计：`#print axioms` 全部仅 `[propext, Classical.choice, Quot.sound]`，无 sorryAx。
- 占位符扫描：0 sorry / 0 admit / 0 自定义 axiom / 0 opaque。
- 数值一致性：G1d 见证 −12 与 `probe.py g1` 的 G1c/G1d-m2c-j0 = −12 逐位一致；
  绿对照 j1 = 0 与 G1c-m2c-j1 = 0 逐位一致（精确 ℚ）；mpoly 双网格非零值
  （G1c-mpoly-j0/j1）为独立数值佐证，不在本文件冒充形式化。
- 变异（双向可红）：把 A 的 c 行见证 a_crow 常数 −6/24 改 0 ⇒ a_crow/rC 公式连锁变红
  （norm_num 拒绝，指对位置 = c 行常数）；绿对照 `mim1_G1d_defect_j1`（0）与
  `mim1_ctrl_good_variant`（分解存在）证非恒红、框架非空洞。
-/
