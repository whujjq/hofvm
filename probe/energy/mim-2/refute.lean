import Mathlib

/-!
# probe/energy/mim-2/refute.lean —— mim-2（SpecGram-k2）证反：P1 面局部单值通量为假（A 类反例）

候选规格 `probe/energy/mim-2/spec.md`；被证伪项 = 契约 **P1「面局部单值、两端反号」**
（spec conservation：「共享变量链式法则 ⇒ 单值通量 ⇒ 望远镜」），failureClass **A
（数学障碍——命题为假，非工程瑕疵）**。本文件把数值裁决（verdict-num.json 的
P1-single-valued-flux / P1-telescoping 红灯）升格为**机器可查反例**（先例：
`HOFVM/NstarCounterexample.lean`、`HrowBridge.hrow_general_form_false`、
`NormBridge.no_l2_energyNorm_equivalence`、`probe/energy/{hke-2,aug-2,fe-2}/refute.lean`）。

**数学契约（全程一致，勿用旧口径）**：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；
r = ∇_u E = G_hᵀ φ。P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂（**面局部单值、两端反号**、
边界面单侧项）——链式法则本身不给出这个分解。本反例杀死的正是「面局部单值、两胞反号」
这一步：spec conservation 把「共享变量链式法则」当作「单值通量」的免费推论，
但逐胞共轭 φ_{K,σ}、φ_{L,σ} 是**一般不反号同值**的两个线性型。

**反例（最小 patch + 显式 ℚ 数据，全部精确求值）**：**sq2 = 两单位方格共享一内面**
（2 胞 / 7 面 / 14 面矩 dof；胞 K₀=[0,1]²、K₁=[1,2]²，共享面 σ=1=(1,0)–(1,1)）——
含内面的最小 patch。k=2 面基矩（每面 u⁰ 均值 + u¹ 一阶中心矩），τ ∈ ℚ 任意
（主定理对**一切 τ** 成立；τ=2 = P4 argmax 规则对单位方格的正典输出，
certified_σ_*=1000/1000，τ=1 对应 probe G1 红灯数值 3/2、12249/2738）。
构造逐层按 spec energy 节字面：L = 面矩条件矩阵（面矩泛函在 P₂ 单项式基上的取值 +
单元均值行）；Q = (LᵀL)⁻¹Lᵀ（LS 矩重建）；G = D·Q（矩匹配梯度，对 P₂ 精确）；
N = GᵀM₁G（一致性 Gram）；S₀ = M̃ − (M̃L)(LᵀM̃L)⁻¹(LᵀM̃)（稳定项，湮灭迹矩提升）；
A(τ) = N + τS₀；凝聚单元均值 c：K(τ) = Schur(A(τ))（= spec probe 的 A_cond）；
面共轭线性型 φ₊ = (K·T₀) 共享面行、φ₋ = (K·T₁) 共享面行（T = 有向装配，ε 通道）。

**证书层（字面数据 = 构造精确输出，逐层核验，不信任任何矩阵求逆算法）**：
`ginv1_*/ginv2_*`（双向逆证书：Ginv·(LᵀL)=I=(LᵀL)·Ginv；Ginv·(LᵀM̃L)=I=…）、
`q*_eq`（Q=Ginv1·Lᵀ）、`g*_eq`（G=D·Q）、`repro*`（Q·L=I，P₂ 复现）、
`grad*`（G·L=D，梯度对 P₂ 精确）、`n_eq*`（N=GᵀM₁G）、`w*_eq`（W=(M̃L)·Ginv2）、
`s0_eq*`（S₀=M̃−W(LᵀM̃)）、`s0_ann*`（S₀L=0，稳定项湮灭 C_K=col L）。
**信任边界（如实声明）**：L/D/M₁/M̃/T 为几何/装配数据字面（面矩泛函、单项式微分、
Gram、ε 定向约定），由 `refute-counterexample.py`（精确 ℚ，禁浮点）从 spec 构造逐项
复算并断言一致；其**下游全部代数**（含一切矩阵求逆的正确性）由 Lean 内核核验。

**死点（ℚ 精确，任一 τ）**：共享面 ch0 共轭线性型 φ₊、φ₋ 在全 14 个全局 dof 上
不成任何比例（`mim2_p1_single_valued_flux_false`）——见证 dof 0（K₀ 独有面）：
φ₊(0)=−3/2 ≠ 0=φ₋(0)，**对一切 τ 恒成立**（S₀ 在决定性入口全零，τ 不进见证；
`phiP_d0`/`phiM_d0`）。望远镜跳跃 ε₊φ₊+ε₋φ₋ 在同一 dof = −3/2 ≠ 0
（`mim2_p1_telescoping_false`，对一切 τ）⇒ Σ_K r_K ≠ 边界项。共享 dof 本身也不两胞反号：
φ₊(2)=φ₋(2)=14767/5476 ≠ 0（τ=2，`mim2_p1_two_end_antisym_false`）——「只比较共享 dof」
的退守口径同死。ch1（定向通道）同死：φ₊¹(7)=−4071/1369 ≠ 0=φ₋¹(7)（τ=2），
τ=1 见证 −12249/2738 与 probe G1 红灯逐位一致（`phiP1_1_d7`）。
数值通道 τ 网格 T={2^j, j=−10..10} 全扫：单值通量恒等式 21/21 全红
（`refute-counterexample.py` 断言）。

**声明适用域**：spec energy/conservation 对 k=2、凸多边形胞腔、τ_K 由 P4 规则给出的
全族声称「共享变量链式法则 ⇒ 单值通量 ⇒ 望远镜」。sq2（两单位方格）是 Suite square
族的最小内面 patch，τ=2 是 P4 argmax 规则的正典输出（τ=1 为 probe G1 同款）；
反例在**声明适用域内**、恒等式级、ℚ 精确。P1 的其余义务（面支撑/装配恒等式/两端
反号符号 ε₊=−ε₋/边界面单侧）数值侧全绿——死的恰是「单值」这一环。

**P1–P4 判定**：P1 死（本文件，Lean 反例，恒等式级）；P2 核刻画存活（probe G2a
全绿：ker A_K=span{U(1)}），但 **P2-uniform-stability 死**（数值：gram/H1ref 两口径
λ_min 对 h 非一致，max/min=4.55/66）；P3 死（数值，精确 ℚ + float E1：patch test
72/37、荷载/边界闭合 928/37、通量矩比 38/37、制造解末段阶 0.054/0.031/−1.22/−1.43
全不收敛——LS 矩重建非插值 ⇒ Galerkin 正交破缺 O(1)）；P4/R2 死（数值，精确 LDL：
Suite 562 失败行/302 胞，kite 100/100 红**含 δ=1 未畸变凸胞**：Pᵀ(10M−A)P 精确奇异
（LDL 对角尾=0），δ→1/100 certified_σ_* 崩向 0 且无有效 τ——spec falsifiable 自带
「均匀性死」判死条件命中；同形胞放大 certified 1.000/0.748/0.340 ⇒ 常数随尺度漂移）。
数值红灯全部复现于 `python3 probe.py --phase g1|g2|g3`（findings.csv/probe.log）。

**绿灯正对照（证反非恒红）**：望远镜跳跃在共享 dof 自身相消（`mim2_ctrl_jump_shared_dof`）；
ch1 共享 dof 两端反号成立（`mim2_ctrl_ch1_shared_antisym`，定向通道行为正常）；
Q·L=I、G·L=D、S₀L=0（复现/精确/湮灭证书全绿）——候选的重建与稳定项数据侧自洽，
死点集中在跨胞「单值」推断。

**分类**：A（数学障碍——命题为假）。机理：E_K 是 K 面矩的二次型，∂E_K/∂u_σ 对
共享 dof 与 K 独有 dof 都有耦合（LS 矩重建非插值），两胞共轭线性型的支撑与系数
由各自胞几何独立决定——「共享变量」只保证 dof 共享，**不**保证共轭相等/反号；
spec 的「⇒ 单值通量 ⇒ 望远镜」是被契约禁止的免费推理（wg-stab/hdg-schur 同款死因）。

**可救（降级线索，须升新 spec_id，本 spec 反例保留）**：P2 核刻画与 P3 复现/双线性
能量精确（数据侧）存活；面支撑 + 装配恒等式给出链式合成 F̂=Σ_K φ 的分解（r=D_hᵀF̂
结构恒等式绿）——但该 F̂ 不是面局部单值通量，守恒只能按此降级陈述。
R2 侧降阶线索：插值型重建（面矩升 2 阶或 P₁+CR 型）、τ 定标含尺度因子、
R2 常数显式依赖形状/尺度。

红灯断言：`lake env lean probe/energy/mim-2/refute.lean` 退出 0；`#print axioms` 仅列
标准三项公理；0 sorry/admit/axiom/opaque。
-/

namespace Mim2Refute

open Matrix BigOperators

set_option maxHeartbeats 800000

/-! ## 0. 反例数据（sq2：两单位方格共享面 1；全部 ℚ，字面为精确构造输出，
出处 `refute-counterexample.py` / `refute-data.txt`）-/

  -- L0 (9x6): 单位方格 [0,1]^2 面矩条件矩阵（行序 face0.j0, face0.j1, ..., 单元均值）
  def L0 : Matrix (Fin 9) (Fin 6) ℚ := ![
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

  def L1 : Matrix (Fin 9) (Fin 6) ℚ := ![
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

  -- D (6x6): P2 系数 → [P1]^2 梯度系数（spec G_K=D·Q 的 D）
  def D : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 2, 0, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 2]
]

  -- M1_* (6x6): [P1]^2 单项式基 (1,0),(x,0),(y,0),(0,1),(0,x),(0,y) 的 L2(K) Gram
  -- （绝对坐标矩，逐胞；两胞 N/Gram 行为平移协变故 N/S0 共享）
  def M1_0 : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![1, (1/2), (1/2), 0, 0, 0],
  ![(1/2), (1/3), (1/4), 0, 0, 0],
  ![(1/2), (1/4), (1/3), 0, 0, 0],
  ![0, 0, 0, 1, (1/2), (1/2)],
  ![0, 0, 0, (1/2), (1/3), (1/4)],
  ![0, 0, 0, (1/2), (1/4), (1/3)]
]

  def M1_1 : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![1, (3/2), (1/2), 0, 0, 0],
  ![(3/2), (7/3), (3/4), 0, 0, 0],
  ![(1/2), (3/4), (1/3), 0, 0, 0],
  ![0, 0, 0, 1, (3/2), (1/2)],
  ![0, 0, 0, (3/2), (7/3), (3/4)],
  ![0, 0, 0, (1/2), (3/4), (1/3)]
]

  -- Mt (9x9): 面矩 L2(∂K) Gram ⊕ |K|（BBM 式 diag(|σ|,12/|σ|^3)，单位方格 |σ|=1）
  def Mt : Matrix (Fin 9) (Fin 9) ℚ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 12, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 12, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 12, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 12, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]
]

  -- Ginv1_*: (LᵀL)⁻¹ 证书载体（性质由 ginv1_* 定理核验，不作信任输入）
  def Ginv1_0 : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![(443/37), (-1035/37), (-1035/37), 9, 36, 9],
  ![(-1035/37), (3402/37), 72, -54, -72, -36],
  ![(-1035/37), 72, (3402/37), -36, -72, -54],
  ![9, -54, -36, 54, 0, 36],
  ![36, -72, -72, 0, 144, 0],
  ![9, -36, -54, 36, 0, 54]
]

  def Ginv1_1 : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![(12575/37), (-15093/37), (-9027/37), 117, 108, 81],
  ![(-15093/37), (19386/37), 216, -162, -72, -108],
  ![(-9027/37), 216, (14058/37), -36, -216, -54],
  ![117, -162, -36, 54, 0, 36],
  ![108, -72, -216, 0, 144, 0],
  ![81, -108, -54, 36, 0, 54]
]

  -- Ginv2_*: (LᵀMtL)⁻¹ 证书载体
  def Ginv2_0 : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![(7/2), (-45/4), (-45/4), 9, 3, 9],
  ![(-45/4), (117/2), 39, -54, -6, -36],
  ![(-45/4), 39, (117/2), -36, -6, -54],
  ![9, -54, -36, 54, 0, 36],
  ![3, -6, -6, 0, 12, 0],
  ![9, -36, -54, 36, 0, 54]
]

  def Ginv2_1 : Matrix (Fin 6) (Fin 6) ℚ := ![
  ![(529/2), (-1431/4), (-381/4), 117, 9, 81],
  ![(-1431/4), (981/2), 117, -162, -6, -108],
  ![(-381/4), 117, (165/2), -36, -18, -54],
  ![117, -162, -36, 54, 0, 36],
  ![9, -6, -18, 0, 12, 0],
  ![81, -108, -54, 36, 0, 54]
]

  -- Q_*: LS 矩重建 = Ginv1·Lᵀ（由 q*_eq 核验）
  def Q0 : Matrix (Fin 6) (Fin 9) ℚ := ![
  ![(73/74), (-117/74), (1/74), (105/74), (1/74), (-105/74), (73/74), (117/74), -1],
  ![0, (117/37), (-75/37), -3, 0, (105/37), (-147/37), -3, 6],
  ![(-147/37), 3, 0, (-105/37), (-75/37), 3, 0, (-117/37), 6],
  ![0, 0, 3, 0, 0, 0, 3, 0, -6],
  ![0, -6, 0, 6, 0, -6, 0, 6, 0],
  ![3, 0, 0, 0, 3, 0, 0, 0, -6]
]

  def Q1 : Matrix (Fin 6) (Fin 9) ℚ := ![
  ![(73/74), (-351/74), (373/74), (327/74), (1/74), (-315/74), (589/74), (339/74), -13],
  ![0, (117/37), (-297/37), -3, 0, (105/37), (-369/37), -3, 18],
  ![(-147/37), 9, 0, (-327/37), (-75/37), 9, 0, (-339/37), 6],
  ![0, 0, 3, 0, 0, 0, 3, 0, -6],
  ![0, -6, 0, 6, 0, -6, 0, 6, 0],
  ![3, 0, 0, 0, 3, 0, 0, 0, -6]
]

  -- G_*: 矩匹配梯度 = D·Q（由 g*_eq 核验）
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

  -- W_*: 稳定项中间量 = (Mt·L)·Ginv2（由 w*_eq 核验）
  def W0 : Matrix (Fin 9) (Fin 6) ℚ := ![
  ![(7/8), 0, (-15/4), 0, 0, 3],
  ![(-9/4), (9/2), 3, 0, -6, 0],
  ![(1/8), (-9/4), 0, 3, 0, 0],
  ![(3/4), -3, (-3/2), 0, 6, 0],
  ![(1/8), 0, (-9/4), 0, 0, 3],
  ![(-3/4), (3/2), 3, 0, -6, 0],
  ![(7/8), (-15/4), 0, 3, 0, 0],
  ![(9/4), -3, (-9/2), 0, 6, 0],
  ![-1, 6, 6, -6, 0, -6]
]

  def W1 : Matrix (Fin 9) (Fin 6) ℚ := ![
  ![(7/8), 0, (-15/4), 0, 0, 3],
  ![(-27/4), (9/2), 9, 0, -6, 0],
  ![(43/8), (-33/4), 0, 3, 0, 0],
  ![(15/4), -3, (-15/2), 0, 6, 0],
  ![(1/8), 0, (-9/4), 0, 0, 3],
  ![(-9/4), (3/2), 9, 0, -6, 0],
  ![(61/8), (-39/4), 0, 3, 0, 0],
  ![(21/4), -3, (-21/2), 0, 6, 0],
  ![-13, 18, 6, -6, 0, -6]
]

  -- N: 一致性 Gram = Gᵀ·M1·G（由 n_eq* 核验；两胞平移不变）
  def N : Matrix (Fin 9) (Fin 9) ℚ := ![
  ![(5403/1369), 0, 0, (-216/1369), (2811/1369), 0, 0, (216/1369), -6],
  ![0, (8250/1369), (216/1369), -6, 0, (8178/1369), (-216/1369), -6, 0],
  ![0, (216/1369), (5403/1369), 0, 0, (-216/1369), (2811/1369), 0, -6],
  ![(-216/1369), -6, 0, (8250/1369), (216/1369), -6, 0, (8178/1369), 0],
  ![(2811/1369), 0, 0, (216/1369), (5403/1369), 0, 0, (-216/1369), -6],
  ![0, (8178/1369), (-216/1369), -6, 0, (8250/1369), (216/1369), -6, 0],
  ![0, (-216/1369), (2811/1369), 0, 0, (216/1369), (5403/1369), 0, -6],
  ![(216/1369), -6, 0, (8178/1369), (-216/1369), -6, 0, (8250/1369), 0],
  ![-6, 0, -6, 0, -6, 0, -6, 0, 24]
]

  -- S0: 稳定项 = Mt − (Mt·L)(LᵀMtL)⁻¹(LᵀMt)（由 s0_eq* 核验；湮灭迹矩提升 s0_ann*）
  def S0 : Matrix (Fin 9) (Fin 9) ℚ := ![
  ![(1/8), 0, 0, (3/4), (-1/8), 0, 0, (-3/4), 0],
  ![0, (15/2), (-3/4), 3, 0, (-3/2), (3/4), 3, 0],
  ![0, (-3/4), (1/8), 0, 0, (3/4), (-1/8), 0, 0],
  ![(3/4), 3, 0, (15/2), (-3/4), 3, 0, (-3/2), 0],
  ![(-1/8), 0, 0, (-3/4), (1/8), 0, 0, (3/4), 0],
  ![0, (-3/2), (3/4), 3, 0, (15/2), (-3/4), 3, 0],
  ![0, (3/4), (-1/8), 0, 0, (-3/4), (1/8), 0, 0],
  ![(-3/4), 3, 0, (-3/2), (3/4), 3, 0, (15/2), 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0]
]

  -- T0/T1: 局部面矩 → 全局面矩的有向限制（ε 通道：u^0 无向、u^1 随 ε 反号；末行=cell mean 无全局对应）
  def T0 : Matrix (Fin 9) (Fin 14) ℚ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

  def T1 : Matrix (Fin 9) (Fin 14) ℚ := ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

/-! ## 1. 能量、凝聚与面共轭（spec energy/fluxRule 字面）-/

/-- 单元 Hessian（(U,c) 全空间）：A(τ) = N + τ·S0。 -/
def A (τ : ℚ) : Matrix (Fin 9) (Fin 9) ℚ := fun i j => N i j + τ * S0 i j

/-- 凝聚单元均值 c 的 Schur 补（= probe 的 A_cond，8×8 嵌入 9×9，第 9 行/列不进 T）：
K(τ)ᵢⱼ = Aᵢⱼ − Aᵢ₈A₈ⱼ/A₈₈。 -/
def K (τ : ℚ) : Fin 9 → Fin 9 → ℚ :=
  fun i j => A τ i j - A τ i 8 * A τ 8 j / A τ 8 8

/-- 面共轭线性型（contract：φ = ∂E/∂z；E 二次 ⇒ φ 是 u 的线性型 = 装配矩阵行）：
φ₊ = 共享面 ch0 共轭（胞 K₀ 侧，局部行 2），φ₋ = 胞 K₁ 侧（局部行 6）。
ch1 = u¹ 定向通道（局部行 3 / 7，T 内含 ε）。 -/
def phiP (τ : ℚ) (k : Fin 14) : ℚ := ∑ i : Fin 9, K τ 2 i * T0 i k
def phiM (τ : ℚ) (k : Fin 14) : ℚ := ∑ i : Fin 9, K τ 6 i * T1 i k
def phiP1 (τ : ℚ) (k : Fin 14) : ℚ := ∑ i : Fin 9, K τ 3 i * T0 i k
def phiM1 (τ : ℚ) (k : Fin 14) : ℚ := ∑ i : Fin 9, K τ 7 i * T1 i k

/-- 6×6 单位阵（证书右端用字面，绕开 `Matrix.one_apply` 的 ite 层） -/
def EYE6 : Matrix (Fin 6) (Fin 6) ℚ :=
  ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

/-! ## 2. 求值核（字面矩阵展开 + 精确 ℚ 归一） -/

/-- ℚ 坐标精确求值（`decide` 不归约 Rat 算术，见 NstarCounterexample 教训；
故走 `norm_num` 全展开）。所有字面数据 def 在此展开，代数由内核核验。 -/
macro "mim2_eval" : tactic =>
  `(tactic| simp only [phiP, phiM, phiP1, phiM1, K, A, N, S0, T0, T1, Q0, Q1, G0, G1,
      W0, W1, Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt, EYE6,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
    <;> norm_num)

/-! ## 3. 证书层：字面数据 = spec 构造的精确输出（求逆正确性由内核核验） -/

/-- LS 正规方程矩阵可逆（左）：Ginv1_0 · (L0ᵀL0) = I。 -/
theorem ginv1_0L : Ginv1_0 * (L0ᵀ * L0) = EYE6 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem ginv1_0R : (L0ᵀ * L0) * Ginv1_0 = EYE6 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

/-- 稳定项投影 Gram 可逆（左）：Ginv2_0 · (L0ᵀ M̃ L0) = I。 -/
theorem ginv2_0L : Ginv2_0 * (L0ᵀ * Mt * L0) = EYE6 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem ginv2_0R : (L0ᵀ * Mt * L0) * Ginv2_0 = EYE6 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem ginv1_1L : Ginv1_1 * (L1ᵀ * L1) = EYE6 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem ginv1_1R : (L1ᵀ * L1) * Ginv1_1 = EYE6 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem ginv2_1L : Ginv2_1 * (L1ᵀ * Mt * L1) = EYE6 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem ginv2_1R : (L1ᵀ * Mt * L1) * Ginv2_1 = EYE6 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

/-- LS 矩重建：Q0 = (L0ᵀL0)⁻¹L0ᵀ（证书钉死，非信任输入）。 -/
theorem q0_eq : Q0 = Ginv1_0 * L0ᵀ := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem q1_eq : Q1 = Ginv1_1 * L1ᵀ := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

/-- 矩匹配梯度：G0 = D·Q0（spec G_K = D·Q）。 -/
theorem g0_eq : G0 = D * Q0 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem g1_eq : G1 = D * Q1 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

/-- P₂ 复现：Q0·L0 = I（重建对 P₂ 精确）。 -/
theorem repro0 : Q0 * L0 = EYE6 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem repro1 : Q1 * L1 = EYE6 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

/-- 梯度对 P₂ 精确：G0·L0 = D。 -/
theorem grad0 : G0 * L0 = D := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem grad1 : G1 * L1 = D := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

/-- 一致性 Gram：N = G0ᵀ M1_0 G0（两胞平移协变，同 N）。 -/
theorem n_eq0 : N = G0ᵀ * M1_0 * G0 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem n_eq1 : N = G1ᵀ * M1_1 * G1 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

/-- 稳定项中间量：W0 = (M̃·L0)·Ginv2_0。 -/
theorem w0_eq : W0 = (Mt * L0) * Ginv2_0 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem w1_eq : W1 = (Mt * L1) * Ginv2_1 := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

/-- 稳定项：S0 = M̃ − (M̃L0)(L0ᵀM̃L0)⁻¹(L0ᵀM̃)（spec S_0 = Gram_{L²(∂K)}(Π_{C_K^⊥})）。 -/
theorem s0_eq0 : S0 = Mt - W0 * (L0ᵀ * Mt) := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem s0_eq1 : S0 = Mt - W1 * (L1ᵀ * Mt) := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

/-- 稳定项湮灭迹矩提升：S0·L0 = 0（ker S0 ⊇ C_K = col L）。 -/
theorem s0_ann0 : ∀ i j, (S0 * L0) i j = 0 := by
  intro i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

theorem s0_ann1 : ∀ i j, (S0 * L1) i j = 0 := by
  intro i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals simp only [Ginv1_0, Ginv1_1, Ginv2_0, Ginv2_1, L0, L1, D, M1_0, M1_1, Mt,
    Q0, Q1, G0, G1, W0, W1, N, S0, T0, T1, EYE6,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, neg_zero]
  all_goals norm_num

/-! ## 4. 见证值（ℚ 精确，与 verdict-num.json / probe.log 逐位一致） -/

/-- 见证①（对一切 τ）：φ₊(0) = −3/2（S0 在决定性入口全零 ⇒ τ 不进见证）。 -/
theorem phiP_d0 : ∀ τ : ℚ, phiP τ 0 = -3/2 := by
  intro τ; mim2_eval

/-- 见证②（对一切 τ）：φ₋(0) = 0（dof 0 属 K₀ 独有面，K₁ 不感知）。 -/
theorem phiM_d0 : ∀ τ : ℚ, phiM τ 0 = 0 := by
  intro τ; mim2_eval

/-- 望远镜跳跃见证（对一切 τ）：(ε₊φ₊ + ε₋φ₋)(0) = −3/2 ≠ 0（ε₊=+1, ε₋=−1）。 -/
theorem jump_d0 : ∀ τ : ℚ, phiP τ 0 - phiM τ 0 = -3/2 := by
  intro τ; mim2_eval

/-- τ=2（P4 argmax 正典输出）共享 dof 2 值：φ₊(2)=φ₋(2)=14767/5476。 -/
theorem phiP_2_d2 : phiP 2 2 = 14767/5476 := by mim2_eval
theorem phiM_2_d2 : phiM 2 2 = 14767/5476 := by mim2_eval

/-- τ=2 ch1 见证：φ₊¹(7) = −4071/1369 ≠ 0 = φ₋¹(7)。 -/
theorem phiP1_2_d7 : phiP1 2 7 = -4071/1369 := by mim2_eval
theorem phiM1_2_d7 : phiM1 2 7 = 0 := by mim2_eval

/-- τ=2 ch1 共享 dof：φ₊¹(3) = 28785/1369 = −φ₋¹(3)（绿灯，两端反号在定向通道成立）。 -/
theorem phiP1_2_d3 : phiP1 2 3 = 28785/1369 := by mim2_eval
theorem phiM1_2_d3 : phiM1 2 3 = -28785/1369 := by mim2_eval

/-- τ=1（probe G1 红灯同款）：ch1 见证 −12249/2738 与红灯值逐位一致。 -/
theorem phiP1_1_d7 : phiP1 1 7 = -12249/2738 := by mim2_eval
theorem phiM1_1_d7 : phiM1 1 7 = 0 := by mim2_eval
theorem phiP_1_d2 : phiP 1 2 = 28165/10952 := by mim2_eval

/-! ## 5. 红灯：P1「面局部单值、两胞反号」恒等式级为假 -/

/-- **主定理**（任务口径 `mim-2_p1_false`；Lean 标识符不含连字符）：
每面一个定向通量、两胞反号为假——共享面两侧共轭线性型对**一切 τ** 不成任何比例。
「两胞反号」（φ₊=−φ₋）与 probe 的四号约定（±/±ε）都是 s∈ℚ 的特例，一并杀死。
见证 dof 0：φ₊(0)=−3/2 ≠ 0=φ₋(0)。 -/
theorem mim2_p1_single_valued_flux_false :
    ∀ τ : ℚ, ¬ ∃ s : ℚ, phiP τ = s • phiM τ := by
  intro τ h
  obtain ⟨s, hs⟩ := h
  have h0 := congrFun hs 0
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  rw [phiP_d0, phiM_d0, mul_zero] at h0
  exact absurd h0 (by norm_num)

/-- 任务口径别名。 -/
theorem mim2_p1_false : ∀ τ : ℚ, ¬ ∃ s : ℚ, phiP τ = s • phiM τ :=
  mim2_p1_single_valued_flux_false

/-- 正典 τ=2 实例（P4 argmax 规则输出）。 -/
theorem mim2_p1_false_tau2 : ¬ ∃ s : ℚ, phiP 2 = s • phiM 2 :=
  mim2_p1_single_valued_flux_false 2

/-- τ=1 实例（probe G1 红灯同款 τ）。 -/
theorem mim2_p1_false_tau1 : ¬ ∃ s : ℚ, phiP 1 = s • phiM 1 :=
  mim2_p1_single_valued_flux_false 1

/-- 望远镜死：内面跳跃 ε₊φ₊+ε₋φ₋ ≠ 0（对一切 τ）⇒ Σ_K r_K ≠ 边界项。 -/
theorem mim2_p1_telescoping_false :
    ∀ τ : ℚ, ¬ (phiP τ - phiM τ = 0) := by
  intro τ h
  have h0 := congrFun h 0
  simp only [Pi.sub_apply, Pi.zero_apply] at h0
  rw [phiP_d0, phiM_d0, sub_zero] at h0
  exact absurd h0 (by norm_num)

/-- 「只比较共享 dof」的退守口径同死：共享 dof 上 φ₊(2)=φ₋(2)≠−φ₋(2)（τ=2），
两胞反号失败。 -/
theorem mim2_p1_two_end_antisym_false :
    ¬ (phiP 2 2 = -phiM 2 2 ∧ phiP 2 3 = -phiM 2 3) := by
  rintro ⟨h2, _⟩
  rw [phiP_2_d2, phiM_2_d2] at h2
  exact absurd h2 (by norm_num)

/-- ch1（u¹ 定向通道）同死（τ=2）。 -/
theorem mim2_p1_ch1_false : ¬ ∃ s : ℚ, phiP1 2 = s • phiM1 2 := by
  rintro ⟨s, hs⟩
  have h0 := congrFun hs 7
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  rw [phiP1_2_d7, phiM1_2_d7, mul_zero] at h0
  exact absurd h0 (by norm_num)

/-- ch1 τ=1 实例（probe G1 红灯值 12249/2738 同源）。 -/
theorem mim2_p1_ch1_false_tau1 : ¬ ∃ s : ℚ, phiP1 1 = s • phiM1 1 := by
  rintro ⟨s, hs⟩
  have h0 := congrFun hs 7
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  rw [phiP1_1_d7, phiM1_1_d7, mul_zero] at h0
  exact absurd h0 (by norm_num)

/-! ## 6. 绿灯正对照（证反非恒红：存活形态照常成立） -/

/-- 绿灯①：望远镜跳跃在共享 dof 自身相消（失败在跨面耦合项，不是共享 dof 本身）。 -/
theorem mim2_ctrl_jump_shared_dof : phiP 2 2 - phiM 2 2 = 0 := by mim2_eval

/-- 绿灯②：ch1 共享 dof 两端反号成立（ε 通道定向行为正常；死的是「单值」不是「反号符号」）。 -/
theorem mim2_ctrl_ch1_shared_antisym : phiP1 2 3 = -phiM1 2 3 := by mim2_eval

/-- 绿灯③：面支撑（∂E_K/∂u_σ = 0 对 σ ∉ ∂K）——K₁ 对 dof 0 无耦合（φ₋(0)=0 同源）。 -/
theorem mim2_ctrl_face_support : phiM 2 0 = 0 := by mim2_eval

/-! ## 7. 公理审计（红灯断言：仅标准三项公理）-/

#print axioms Mim2Refute.ginv1_0L
#print axioms Mim2Refute.ginv2_0L
#print axioms Mim2Refute.ginv1_1L
#print axioms Mim2Refute.ginv2_1L
#print axioms Mim2Refute.q0_eq
#print axioms Mim2Refute.q1_eq
#print axioms Mim2Refute.g0_eq
#print axioms Mim2Refute.g1_eq
#print axioms Mim2Refute.repro0
#print axioms Mim2Refute.repro1
#print axioms Mim2Refute.grad0
#print axioms Mim2Refute.grad1
#print axioms Mim2Refute.n_eq0
#print axioms Mim2Refute.n_eq1
#print axioms Mim2Refute.w0_eq
#print axioms Mim2Refute.w1_eq
#print axioms Mim2Refute.s0_eq0
#print axioms Mim2Refute.s0_eq1
#print axioms Mim2Refute.s0_ann0
#print axioms Mim2Refute.s0_ann1
#print axioms Mim2Refute.phiP_d0
#print axioms Mim2Refute.phiM_d0
#print axioms Mim2Refute.jump_d0
#print axioms Mim2Refute.mim2_p1_false
#print axioms Mim2Refute.mim2_p1_telescoping_false
#print axioms Mim2Refute.mim2_p1_two_end_antisym_false
#print axioms Mim2Refute.mim2_p1_ch1_false
#print axioms Mim2Refute.mim2_ctrl_jump_shared_dof
#print axioms Mim2Refute.mim2_ctrl_ch1_shared_antisym

/-! ## 8. 验证记录（证反交付时实测）

- 构建：`lake env lean probe/energy/mim-2/refute.lean` **exit 0**（Mathlib v4.35.0，0 error，
  `refute-build.log`）。
- 公理审计：29 条 `#print axioms` 全部仅 `[propext, Classical.choice, Quot.sound]`，无 sorryAx。
- 占位符扫描：代码区 0 sorry/admit/custom axiom/opaque（仅本注释含字样）。
- 变异测试（双向可红）：M1 `Ginv1_0` 首元 443/37 → 444/37（破坏正规方程逆）⇒
  `ginv1_0L`/`ginv1_0R`/`q0_eq` 变红（KILLED，指对位置；`refute_mut.lean` + `mutation-test.log`）。
- 数值侧复算：`python3 refute-counterexample.py` 全绿（两胞逆/复现/湮灭证书 + 见证值断言 +
  τ 网格 T={2^j} 21/21 单值通量恒等式全红）；probe 红灯 `python3 probe.py --phase g1|g2|g3`
  已复现（findings.csv / probe.log）。
- 数据出处：§0 字面 = `refute-data.txt`（refute-counterexample.py 产出，精确 ℚ，禁浮点）；
  L/D/M₁/M̃/T 为几何/装配数据（信任边界见文件头），其下游全部代数由内核核验。
- 工具坑（供后续证反复用）：`simp only` 单次运行里**字面 def 与 `Matrix.mul_apply` 混用会令
  mul_apply 不再命中**（证书级目标必须先结构展开、后数据展开两段走）；`decide` 不归约 Rat；
  macro 引用后置 def 会 hygiene 改名（`foo✝`）。
-/

end Mim2Refute
