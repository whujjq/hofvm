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
- **剩余两步**：① faces 携矩数据结构后把 `uJump := uJumpOf3/4` 例化进 `fvm_end_to_end_energy_k3/k4`
  （hQ 正性加强、面族常数一致）；② 分量界 $\delta$/hstar 的 Recovery 侧 discharge。
- **接受判据**：`lake build` 绿 ∧ `uJumpOf3/4` 真正进入端到端定理签名（非死代码）∧
  「把 $C_j$ 中某系数故意改小 → 定理不可证」的变异测试变红。
- **状态**：`CONDITIONAL`（引理层 `PROVED`，接线未完成）。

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
- **状态**：`CONDITIONAL`（statement+归约 `PROVED`，证明本身 `NOT CHECKED`/解析开放；
  数值 α₀ `NUMERICAL EVIDENCE`）。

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
- **状态**：`CONDITIONAL`（constField 口径 `PROVED`，一般面级反对称化恒等未证）。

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
- **状态**：`NOT CHECKED`（三 binder 均未证）。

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
