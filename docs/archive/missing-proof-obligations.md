> **SUPERSEDED（2026-12-14 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# 缺失证明义务（missing proof obligations）

> 收敛主定理闭合 = 缺口 **G1–G4 全绿**。本文对每个缺口给出：是什么 / 为什么需要 / 拟议证明 /
> 依赖 / **接受判据**（能变红的红灯）。与 `docs/theorem-tree.md`（缺口登记）、
> `docs/convergence-theorem.md` §7（闭合条件）互为索引。
>
> 状态词汇：`PROVED` / `CONDITIONAL` / `NUMERICAL EVIDENCE` / `CONJECTURE` / `REFUTED` / `NOT CHECKED`。
> 审计时间 2026-12-13，commit `bfe4f72`。

---

## G1 — hjump 接线（恢复精度 ⇒ 面跳界）

- **是什么**：把「LS 恢复精度」接到「$|u\mathrm{Jump}|\le C_j h^{k+1}$」。抽象跳桥早已在
  `EndToEndHigh` §2b（但以 `hU : uJump = RK − RL` 为假设）；**引理层已闭合**
  （`HOFVM/JumpBounds.lean`：`uJumpOf3/4` 定义 + `reconR3/4_geom_bound` 例化 +
  `hjump3/4_of_component_bounds`，$C_j=2(C_u+4C_m+6C_H+8C_T[+16C_Q])$，14 定理 0 sorry 三公理，
  变异可红）。
- **为什么需要**：面罚项 $\eta[\![p]\!]$ 的界直接进入一致性腿；跳界是「恢复精度 → 面缺陷」的桥。
- **拟议证明**：`JumpBounds` 已把跳写成重构分量界的线性组合；剩余是**接线**，非新估计。
- **依赖**：分量界 $\delta u/\delta m/\delta H/\delta T/\delta Q$ 的 $h$-幂（`CellMomHigh` 已给）；
  $\delta$/`hstar` 假设待 `Recovery`/`LineRestriction` 侧 discharge。
- **剩余两步（2026-12-13 更新）**：
  ① ~~faces 携矩数据结构后把 `uJump := uJumpOf3/4` 例化进端到端~~ **已闭合**——
  `HOFVM/G1Wire.lean`（`fvm_end_to_end_energy_k3/4_wired` + `_wired_mom`）在「带矩面参数」层完成接线
  （`uJumpOf3/4` + `hjump3/4_binder_of_component_bounds` discharge 抽象 hjump）。
  剩余具体连接点：`mid f = cellMid (faces f).v (faces f).σ`（面中点 = cellMid）。
  ② 分量界 δ/hstar 假设待 Recovery 侧 discharge（`ofMomDiff` 分量界 + `hstar` 参考矩面中点一致 +
  几何界 `geom3/4Bound`）——**仍未做**。
- **接受判据**：`lake build` 绿 ∧ `uJumpOf3/4` 真正进入端到端定理签名（非死代码）∧
  「把 $C_j$ 中某系数故意改小 → 定理不可证」的变异测试变红。
- **状态**：`CONDITIONAL`（引理层 + 接线 `PROVED`；Recovery 侧分量界 discharge `NOT CHECKED`）。

---

## G2 — hgradCtrl（离散 Poincaré / 面梯度控制）

- **是什么**：`FaceGradCtrl`：$X^2\le C_{\rm grad}(\eta[\![p]\!]^2+1)$（$X$=面法向平均梯度）。
  即「梯度能量被罚跳 + 常数控制」的离散 Poincaré–Friedrichs 边界层估计。
- **为什么需要**：强制腿（coercivity）的归约终点（`CoercivityAssembly.hbridge`：
  `FaceGradCtrl → Coercive`）；没有它，能量定理只能停在 inf-sup 假设（A5）。
- **拟议证明**：三条路都已被证死（见 `docs/uniform-infsup-proof.md`、`docs/poincare-friedrichs.md`）：
  - 精确归约到**边界层不等式**（BL），内部梯度到 width-3 层被 Theorem C 截断；
  - BL 用强制（死：罚项不定）、最大值原理（死：重构权重为负）、Aubin–Nitsche（死：循环）。
- **依赖**：`DiscretePoincare.lean`（statement 已形式化）+ `hbridge`（归约已证）；BL 的
  离散边界层迹估计是唯一缺口。
- **替代路径（推荐，已就绪）**：**$\eta_0\in\{1,4\}$ 区间强制**——数值上 $\alpha_0\approx0.114(\eta_0{=}1)$
  /$0.181(\eta_0{=}4)$ 对 $h$ 一致，可直接用 Lax–Milgram 闭合（`CoerciveInfSup.infSup_of_coercive`
  模板已就绪）。剩余：把 α₀ 常数与区间推广**解析形式化**（非数值常数）。
- **接受判据**：区间强制的解析证明（α₀ 显式常数、$\eta_0\in[\eta_{\min},\eta_{\max}]$ 显式区间、
  $h$-无关）入库并 0 sorry；或 BL 迹估计证明入库。
- **状态（2026-12-13 更新）**：
  - **周期符号部分已闭合**：`HOFVM/FourierSymbol.lean` 新增
    `fourier_symbol_gen_ge_bound_of_ge_one` + `fourier_symbol_gen_ge_bound_uniform_iff`——
    一般-μ 符号下界 `λ(μ;s,p) ≥ (14/9)s` 的**精确 μ 区间 = [1, +∞)**（μ_min=1，无上界，
    棋盘格 (4,4) 紧）。**注意**：这是「梯度-only」bulk 界，比满能量范数强制更强，故
    下阈 1 > 0.62；周期符号不感知有界域边界罚项，故无上阈 10。
  - **剩余（bounded-domain 腿）**：(a) 跳-Gram 符号闭式（Lemma 2：`λ ≥ β_per(g_grad+g_jump)`）；
    (b) 有限 width-2 边界层谱检验 / 非线性吸收论证（`E_h = O(1)` 缺陷非小扰动，见
    `uniform-infsup-proof.md`/`small-eta-coercivity.md`）。
  - 状态：`CONDITIONAL`（周期符号腿 `PROVED`；bounded-domain 边界层腿 `NOT CHECKED`）。

---

## G3 — F1 DualCalMatch（矩阵口径 ↔ 能量口径反对称化）

- **是什么**：证 $D(l_f,r_f)=\widehat F_f\wedge D(r_f,l_f)=-\widehat F_f$——矩阵口径有向缺陷
  = 能量口径误差面通量的反对称化。`HrowBridge` 已把一般 $\forall v$ 形态**证伪**
  （`hrow_general_form_false`），constField 口径**已 discharge**（`hrow_constField_canonical`、
  `aH_eq_residual_pairing`），最小缺口收窄到这一个面级恒等。
- **为什么需要**：一致性腿（A6）要把「装配矩阵残差」接到「能量口径误差面通量」，否则
  证的是不同算子（见 operator-equivalence-audit）。
- **拟议证明**：逐面展开 $D$（= $\widehat F_{\rm physical}$ 缺陷）与 $\widehat F$（单值 SIPG），
  用平均对交换对称、跳对交换反对称、法向反向，`ring_nf` 收口（同 `sipgFlux_conservation` 手法）。
- **依赖**：`hDface`/`hrow` 家族 binder（`assumption-ledger.md` §A1/A2/E1/E2、§F）。
- **接受判据**：`D(l_f,r_f)=\widehat F_f ∧ D(r_f,l_f)=-\widehat F_f` 两恒等入库 0 sorry，
  `#print axioms` 仅三公理；「把反对称号改成对称号」的变异测试变红。
- **状态（2026-12-13 更新，已大幅推进）**：
  - `HOFVM/DualCalMatch.lean`（已入库）：**定义层闭合**——`dualCalDefect`（反对称化）满足
    `DualCalMatch`（`dualCalMatch_of_wellFormed`，前提 `FaceWellFormed` 面表良构）。
  - `HOFVM/RowFaceIdentification.lean`（已入库）：**装配层闭合（修正前提）**——
    `elimIntegratedFlux_eq_errFaceFlux`（装配逐面通量 = 单值 SIPG 误差面通量）在三条对齐前提下成立：
    法向 `nstar = integratedNormal`、梯度 `gradAvg = gradP`、重构 `reconstructAvg = reconstruct`
    （两侧中点）+ `elimMom R u K = e K`；由此 `assembled_dualCalMatch` 给出装配有向缺陷满足 `DualCalMatch`。
    **反例 `sipgFlux_ne_integratedSipgFlux` 已固化**：字面（无前提）恒等为假。
  - **剩余义务**：对齐前提本身在具体网格几何上的 discharge——`nstar = integratedNormal`、
    `reconstructAvg = reconstruct`（平均保持 vs 形心点值）非一般网格自动成立，需在具体网格类证
    或显式保留为假设（对应 operator-equivalence-audit §4/§5）。
  - 状态：`CONDITIONAL`（定义层 + 装配层在修正前提下 `PROVED`；对齐前提 discharge 待做）。

---

## G4 — T4 求积 + halign/hrhs

- **是什么**：三个 binder：
  1. **T4 求积**：3 点 Gauss 对次数 ≤ 5 多项式**精确**（`∫_σ g = Σ w_i g(x_i)` 恒等）——
     Lean `sipgFlux` 现为中点，需升级为积分口径或显式证明 Gauss 恒等（Mathlib 无 Gauss 误差公式，
     需自行形式化）。
  2. **halign**：面/邻对齐（faces 携矩后，$K$ 的矩与 $\sigma$ 的几何对齐）。
  3. **hrhs**：源项精确平衡（$f_K|K|$ 与逐面通量和的对齐）。
- **为什么需要**：算子一致性（证明对象 = 实现算子）+ 源项一致性。
- **拟议证明**：①对次数 ≤ 5 单项式逐项验证 3 点 Gauss 恒等（对称性把奇数项归零，只验
  0/2/4 次三项的闭式系数，`norm_num`/`ring_nf` 收口）；②/③ 是装配层的纯代数对齐。
- **依赖**：`AssemblyConsistency`（T4 = `FaceQuadConsistencyK` binder + 扰动 hrow +
  `taylor_remainder_n1`）。
- **变系数腿（单列）**：$\Lambda(x)$ 变系数时通量被积非多项式，需**单独求积误差估计** +
  $\sigma_{\max}(\Lambda)$ 的**面 sup 认证界**（现为形心采样，非认证上界）。
- **接受判据**：①Gauss 恒等定理 0 sorry 入库且被 `sipgFlux` 积分口径消费；②变系数求积误差界
  或以「精确面积分」假设显式标注（不静默外推）。
- **状态（2026-12-13 更新）**：
  - `HOFVM/GaussQuadrature.lean`（已入库）：**T4 求积核心闭合**——`gauss3_exact`（三点 Gauss 对
    [-1,1] 次数 ≤ 5 多项式精确）+ `gauss3_segment_exact`（仿射 transport 到任意线段
    `[s0,s1]`）+ `gauss3_affine_exact`/`integral_affine_segment`。
  - **剩余**：①把 `sipgFlux`（中点 `cellMid`）真正换成「线段 Gauss 积分口径」并在面几何上
    例化 `gauss3_segment_exact`（transport 到 repo 的 `Pt` 面/`integratedNormal` 几何）；
    ② `halign`（面/邻对齐）③ `hrhs`（源项精确平衡）仍未做；④ 变系数腿（面 sup σmax 认证界 +
    非多项式被积求积误差）未做。
  - 状态：`CONDITIONAL`（T4 求积核心 `PROVED`；接线/对齐/平衡/变系数 `NOT CHECKED`）。

---

## 依赖顺序（闭合 G1–G4 的最小序）

```
G3（面级反对称化恒等，纯代数）── 最小、无前件 ── 先做
  └─ 依赖 G1 的跳界（输入 D 的界）？否：G3 是恒等，界在 G1。
G4（Gauss 恒等，纯代数）── 独立 ── 与 G3 并行
G1（接线 + 分量界 discharge）── 依赖 G3/G4 的算子口径统一后接线
G2（区间强制解析，或 BL 迹估计）── 独立最难 ── 替代路径已就绪
```

**每步都满足**：①编译绿 ∧ 0 sorry ∧ 三公理；②定理真表达目标对象（非同名外壳）；③引用的
是实际格式而非抽象壳；④被下游根定理实际消费；⑤有能变红的变异/反例。
