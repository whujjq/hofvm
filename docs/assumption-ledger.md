# 端到端条件收敛定理 —— 假设账本（hofvm，v2 接口修正版）

对应探针：`/tmp/end_to_end.lean`（0 error 0 sorry，全部定理仅含标准三公理）。
结构：**主定理 `fvm_end_to_end_energy`（energyNorm 口径）+ 推论 `fvm_convergence_l2_of_mean`（l2 口径，带 hmean）**。
范数接线 binder `hnormbridge` 已删除（方向1 证伪：`no_l2_energyNorm_equivalence`）。

每个假设四项：**(a) 精确 statement；(b) 数学来源；(c) 从零证明需要什么；(d) 现状**。

---

## 0. paper H1–H13 ↔ 本账本编号对照（2026-12-08 口径同步）

> **权威口径**：论文假设总清单以 `paper/main.tex` §5（"A conditional convergence ladder in
> three norms" → "Explicit hypotheses" 段）的 **(H1)–(H13)** 为准。本账本的 A/B/C/D/E/F 编号
> 与 binder 旧名**不删除**，按下表与 H 编号互相索引。注意两套"13 项"**分解不同**：
> 账本 A1–A9+B1–B3+C1=13 项只覆盖能量阶梯，paper 的 H1–H13 还含对偶腿（D1–D5 族）。

| paper | 假设名（paper 口径） | 本账本旧编号 | binder 旧名 | 现状 |
|---|---|---|---|---|
| H1 | 解正则性 u∈C^{k+1}（导数有界） | A5 | hf/hM（P2 例化 ContDiff 3 / M3） | 作假设；一般 k 例化见 `HOFVM/TaylorGeneric.lean` |
| H2 | 网格：形状正则、拟一致、#faces=O(h⁻²)、‖σ‖=O(h) | A6 + B1 + A8（几何族） | hSR、hFcard、hN/hLpos/hLh/hL0 | 作假设/binder |
| H3 | 恢复：LS 设计矩阵 unisolvent、P_k 精确重现、patch 随 k 不随 h | A7（恢复精度接口）+ unisolvency 线（`Recovery*`/`Lagrange1D`） | hjump | 作假设（精度接口）；unisolvency 已证至任意 k（一维）；patch 维数上限见 README §3.4 |
| H4 | 罚参数标度 η_σ=η0·σmax(Λ)/h_σ、4C_grad<η_σ | A4 + A9 + A8（hηle） | hηmin/hηminpos、hbig、hηle | A9 已证（`hbridge_eta_large`/`coerConst_pos`）；余作假设/binder |
| H5 | 强制性 c‖v‖²_{1,h}≤a_h(v,v) | —（theorem-tree M3.2） | hcoer / hbridge | 归约已证（`CoercivityAssembly.hbridge`：FaceGradCtrl→Coercive）；完整强制待 H6 |
| H6 | 离散 Poincaré / 面梯度控制 | A3 | hgradCtrl | statement 已形式化（`DiscretePoincare.lean`）+ 归约已证；作假设 |
| H7 | 对偶可解 | D1 | hdual | 命名 binder |
| H8 | 对偶正则性 | D2 | hdualreg | 命名 binder |
| H9 | 对偶插值 | D3 | happrox | 命名 binder |
| H10 | 有界性 + Galerkin 正交（零均值商；或残差变体） | D5 + D4 | hB、horth | 命名 binder；残差变体免正交（`l2_error_of_dual_residual`，已证） |
| H11 | 装配一致性（energy caliber；一般 ∀v 形态为假） | A1 + C1 + E1 + §F | hrow、hrowMat、hrow3/hrow4 | 一般 ∀v 形态**已证伪**（`hrow_general_form_false`）；constField 测试类**已 discharge**（`hrow_constField_canonical`、`aH_eq_residual_pairing`）；矩阵口径 `hrow_of_hrhs` 部分 discharge；余 F1 |
| H12 | 面缺陷识别（D = 单值 SIPG 面通量，含符号/对侧约定） | A2 + E2 + §F | hDface、hDface3/4 | 命名 binder；最小缺口 = **F1 DualCalMatch**（双口径反对称化匹配） |
| H13 | L²-lift extras（H8 + 对偶插值 + 正交/残差变体 + 零均值商有界性） | D3+D4+D5 复述 + B2/B3 | happrox/horth/hB + hmean/hmeanspectral/hmeanembed | 命名 binder；B2/B3 是 `fvm_convergence_l2_of_mean` 推论的均值模附加，paper 未单列编号 |

**命名空间冲突警示**（三套 "A" 编号互不相干，勿混）：
1. 本账本 A1–A9（hrow/hDface/hgradCtrl…）；
2. `docs/theorem-tree.md` 层 5 的 (A1) Bramble–Hilbert / (A2) 伴随正则 / (A3) 矩恢复精度——
   对应 paper：(A1)≈H3（逼近/恢复精度链）、(A2)=H8、(A3)≈H3 恢复精度接口（δm/δH，A7 族）；
3. 红灯套件 A1–A4/A3g/A6/A6b（README §2.3）：实验断言编号，与假设无关。

另：原「已证零件清单」与「L² 全局收敛对偶腿 D1–D5」曾重号 "## D"（引用歧义）；2026-12-09 重号改名：前者改为无字母标题「## 已证零件清单」，现 "## D" 专指对偶腿，D1–D5 均属对偶腿，下游引用零变动。

---

## A. 主定理 fvm_end_to_end_energy 的待 discharge 假设

### A1. hrow —— 装配一致性（energy 口径，命名 binder）
- **(a)** `∀ v : Fin C → CellMom, aH Λ ηs faces (uExact - u_h) v = defectPairing Dpair faces v`，
  其中 `defectPairing D faces v = Σ_f D_f · [v]_f`（逐面缺陷 × 测试函数跳）。
- **(b)** FVM/DG 误差方程的标准分解：截断误差逐面求和后，误差双线性型 = 面缺陷与测试函数面跳的配对
  （Eymard–Gallouët–Herbin *Finite Volume Methods* §9.1 truncation error 求和；SIPG 一致性分析同型）。
- **(c)** 装配恒等式（矩阵行 = 逐面通量和，`physicalCellInternal` 结构）+ `recovered_error_equation`
  推广到矩空间测试函数；含 ℚ/ℝ cast 处理。
- **(d)** 命名 binder（P2 energy 口径，= paper **H11**）。**2026-12-08 更新（`HOFVM/HrowBridge.lean`）**：
  一般 `∀ v` 形态已证伪（`hrow_general_form_false`），constField 测试类形态已 discharge
  （`hrow_constField_canonical`、`aH_eq_residual_pairing`，详见 §F）；矩阵口径同族 binder 见 C1。

### A2. hDface —— 面缺陷识别
- **(a)** `∀ f, |Dpair f| ≤ |faceFluxDefectR (η_f) ΛR (taylorGAvg…) (taylorG…) (N_f) (uJump_f)|`。
- **(b)** 缺陷定义同义（Dpair 的逐面值 = `physicalFluxDefect` 的 ℝ 层 `faceFluxDefectR`）。
- **(c)** D 的逐面定义 + 正负号/对侧约定。
- **(d)** 作命名 binder（= paper **H12**）；随 A1 的 constField 口径闭合，最小缺口收窄为
  **F1 DualCalMatch**（§F：矩阵口径有向缺陷 = 能量口径误差面通量的反对称化）。

### A3. hgradCtrl —— 离散 Poincaré / 面梯度控制
- **(a)** `FaceGradCtrl`：`X² ≤ C_grad·(η·[p]² + 1)`（X = 面法向平均梯度，[p] = 跳）。
- **(b)** 离散 Poincaré + Trace 不等式 + 逆估计（Eymard–Gallouët–Herbin §9.2；
  Arnold–Brezzi–Cockburn–Marini 2002（SIPG）的稳定性分析）。
- **(c)** `hgrad_ctrl_of_poincare`（已形式化归约）的三个输入各自从零证明：
  `DiscretePoincare`（Bramble–Hilbert 离散版）、`TraceIneq`（迹定理）、离散正则性 `hinv`（重构稳定性）。
- **(d)** **作假设**（statement 已在 DiscretePoincare.lean 形式化；归约已证）。

### A4. hηmin / hηminpos —— 罚权重下界
- **(a)** `∀ f, ηmin ≤ ((ηs f : ℚ) : ℝ)` 且 `0 < ηmin`（ηmin 进入加权 Cauchy–Schwarz 常数 `√F·Cface/√ηmin`）。
- **(b)** SIPG 罚参数正性/下界；通常取 `η_σ ≈ η0·|σ|/h`、η0 足够大。
- **(c)** 若 `C_grad > 0`，由 `hbig : 4·C_grad < ηs f` 取 `ηmin := 4·C_grad` 即可派生（cast 单调）。
- **(d)** 作假设（可从 hbig 派生，探针保留为独立 binder 以显式化常数）。

### A5. hf / hM —— 光滑性（消费它们的引理已证）
- **(a)** `hf : ContDiff ℝ 3 u`；`hM : ∀ x, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M3`。
- **(b)** 正则性假设 u ∈ C³(Ω̄)（椭圆正则性先验）。
- **(c)** PDE 适定性 + 椭圆正则性理论（超出格式分析范围）。
- **(d)** 作假设；`taylor_gdef_of_smooth`（已证）真实消费二者，给 `‖gAvg − g‖ ≤ M3·h²`。
  ⚠️ 接口注：探针中 `gAvg` 是 **Taylor 代理梯度**；真实格式用矩重构平均梯度 `{{Λ∇p}}`，
  替换时需恢复精度接口（A7 同族）。

### A6. hSR —— 形状正则
- **(a)** `∀ f, ShapeRegular (faces f).v hQ`（非退化 + 重心扇一致定向 + 局部坐标 ≤ h）。
- **(b)** Ciarlet 型网格假设（形状正则比一致有界）。
- **(c)** 属网格生成几何；结构已形式化（GeomBounds.lean）。
- **(d)** 作假设；`xi_le_of_shapeRegular`（已证）真实消费，给 `‖ξ_f‖ ≤ h`。

### A7. hjump —— 恢复精度（跳跃缺陷）
- **(a)** `∀ f, |uJump f| ≤ Cj·h³`（Cj = 2·(Cu+8Cm+42CH)，重构残余三阶界）。
- **(b)** 矩恢复 O(h³) 精度；`reconR_cubic_le`（已证）+ `jump_defect_face_le`（已证）给出从分量界
  （|δu|≤Cu·h³、|δm|≤Cm·h²、|δH|≤CH·h）到 Cj 的显式通道。
- **(c)** 恢复算子多项式保持 + Bramble–Hilbert 型稳定性。
- **(d)** 作假设（恢复精度线的接口）。

### A8. 几何/罚参数族
- **(a)** `hN : absNormR N_f ≤ L_f`；`hLpos : 0 < L_f`；`hLh : L_f ≤ h`；`hL0 : L0 ≤ L_f`；
  `hηle : ((ηs f:ℚ):ℝ) ≤ η0/h`（η ≤ η0/h）；`hCj/hη0/hQpos` 非负与正性。
- **(b)** 几何恒等式（`|σ| = L`）+ SIPG 罚参数约定。注：`face_defect_total_le` 文档指出若按面长缩放
  `η ≤ η0·L/h`，常数与 L 无关；现约定 `η ≤ η0/h`，故 `Cface` 含 `η0/L0` 因子。
- **(c)** 网格几何恒等式（已证零件消费：`face_defect_cubic_of_L_le`）。
- **(d)** 作 binder（被已证引理真实消费）。

### A9. hbig —— 罚参数下界（η 足够大）
- **(a)** `∀ f, 4·C_grad < ηs f` ⇒ `0 < coerConst C_grad ηs`。
- **(b)** SIPG 强制性罚参数下限（Arnold–Brezzi–Cockburn–Marini 2002）。
- **(c)** 已证（`hbridge_eta_large` / `coerConst_pos`）。
- **(d)** **已证引理**，作 binder 输入。

---

## B. 两个推论的追加假设

### B1. hFcard —— 面基数 h-标度（order2 推论）
- **(a)** `(F : ℝ)·h² ≤ cF`（F = 面数）。
- **(b)** 2D 拟一致网格 `#faces ~ h⁻²`（与 `hcard : #cells·h² ≤ c1` 同族）。
- **(c)** 网格计数（拟一致网格族的定义性质）。
- **(d)** 作假设。**h-标度注**：主定理阶 3 含显式因子 `√F/√ηmin`；代入 F ~ h⁻²、ηmin ~ O(1) 得
  `√F·h³ ~ h²`，即有效二阶——order2 推论把这一步做成定理。

### B2. hmean —— 零均值 / 离散守恒（l2 推论）
- **(a)** `∑ K : Fin C, ((uExact - u_h) K).u = 0`。
- **(b)** 守恒格式的全局守恒：Σ_K 残差 = 边界通量相消 ⇒ 误差均值为零（FVM 守恒律代数痕迹；
  另见 `aH_consistent_kills_constants`：energyNorm 口径一致性蕴含 `aH(e, 常数场) = 0`）。
- **(c)** 离散守恒律证明（对边界通量的对称性/相消分析）。
- **(d)** 作假设。

### B3. hmeanspectral + hmeanembed —— 谱隙与误差嵌入（l2 推论，命名 binder）
- **(a)**
  - `hmeanspectral : ∀ u : Fin C → ℚ, (∑ K, u K = 0) → l2 (cast u) ≤ Csp·energyNorm (constField u)`；
  - `hmeanembed : energyNorm (constField (fun K => ((uExact−u_h) K).u)) ≤ Cemb·energyNorm (uExact−u_h)`。
- **(b)** 加权图 Laplacian 谱隙：零均值子空间上跳半范数 ≅ H¹ 半范数（离散 Poincaré，商掉常数核）。
  方向1 已证**不加零均值时不可能**（`no_l2_energyNorm_equivalence`，常数场反例）。
- **(c)** hmeanspectral：连通网格图 + Cheeger/特征值下界，或 Bramble–Hilbert 离散版。
  hmeanembed：⚠️ **实质性假设**——全矩空间 jump 核含全局多项式矩场（重构跳为 0 而均值模非零），
  嵌入控制需误差场结构限制（高阶矩误差为零，或恢复稳定性/逆估计）。
- **(d)** 均作**命名 binder**（精确 statement 已写入探针 §7）。

---

## C. 旁支（残差对偶口径）的假设

### C1. hrowMat —— 矩阵行恒等式（命名 binder）
- **(a)** `∀ K, truncationResidual A uExact rhs K = directedDefectSum (leftOf faces) (rightOf faces) D K`。
- **(b)** 装配一致性（行和 = 逐面缺陷和，`physicalCellInternal` 求和结构）。
- **(c)** 同 A1 的矩阵口径版本。
- **(d)** 命名 binder（= paper **H11** 矩阵口径）；已由 `HOFVM/AssemblyConsistency.hrow_of_hrhs`
  **部分 discharge**（输入 hrowSplit/hrhs）。旁支结论 `DualConsistencyK_l2` 已证
  （`residual_dual_l2_of_face_bounds`），但**不声称 l2 误差界**：`fvm_convergence_l2` 还需矩阵级
  ℓ2 强制性 `Coercive (vᵀAv, l2)`，它不由 energyNorm 强制性推出（方向1 反例）。

---

## 已证零件清单（本探针 + 库内，无假设）

| 定理 | 内容 | 消费 |
|---|---|---|
| `taylor_gdef_of_smooth` | ‖gAvg−g‖ ≤ M·h² | hf、hM（真消费） |
| `xi_le_of_shapeRegular` | ‖ξ_f‖ ≤ h | hSR（真消费） |
| `faceConst_nonneg` | Cface ≥ 0 | — |
| `abs_defectPairing_le`(+uniform) | 加权 CS：\|Σ D_f[v]_f\| ≤ (√F·B/√ηmin)·energyNorm | — |
| `cell_residual_le_of_face_bounds_sigma` | 面界→单元残差界 | hrowMat |
| `residual_dual_l2_of_face_bounds` | →DualConsistencyK_l2 | C1 |
| `fvm_end_to_end_energy` | **主定理** energyNorm ≤ C·h³ | A1–A9 |
| `fvm_end_to_end_energy_order2` | 有效二阶 | +B1 |
| `fvm_convergence_l2_of_mean` | l2 ≤ C'·h^k | +B2、B3 |
| 库内：`face_defect_total_le`、`face_defect_cubic_of_L_le`、`hbridge`、`hbridge_eta_large`、`fvm_convergence_energy_eta_large`、`no_l2_energyNorm_equivalence` | 面缺陷界/强制腿/汇总/反例 | — |

---

## D. L² 全局收敛对偶腿（`HOFVM/L2Duality.lean`）的待 discharge 假设

### D1. hdual — 对偶问题可解
- **(a)** `DualProblem a_h l2Inner e φ`：对偶解 φ 满足 `a_h(w, φ) = (e, w)_{L²}` ∀ w。
- **(b)** Aubin–Nitsche 对偶论证标准假设（FVM/DG 误差分析）。
- **(c)** 强制性 + Lax–Milgram 离散版可解性（需 hcoer）。
- **(d)** 命名 binder。

### D2. hdualreg — 对偶正则性
- **(a)** `energyNorm faces ηs φ ≤ C_reg * l2Of e`，即 ‖φ‖_{1,h} ≤ C_reg·‖e‖_{L²}。
- **(b)** 离散 H² 正则：对偶问题（数据 e 的椭圆问题）的 H² 正则离散版——Bramble–Hilbert 框架；椭圆 H² 正则（Gilbarg–Trudinger Thm 8.12 口径）；非协调元对偶 Chen–Luskin (1981)；FVM 对偶 Ewing–Russell–Wheeler (1983)。
- **(c)** 从零证明需：网格相关离散 H² 估计（形状正则 + Bramble–Hilbert + 对偶问题稳定性）。
- **(d)** 命名 binder（文献标准假设）。

### D3. happrox — 对偶插值
- **(a)** `energyNorm (φ − w₀) ≤ C_app * h * energyNorm φ`（离散空间对 φ 的逼近阶）。
- **(b)** 离散空间逼近性质（Scott–Zhang 型 / FVM 重构逼近）。
- **(c)** 插值算子构造 + Bramble–Hilbert。
- **(d)** 命名 binder。

### D4. horth — Galerkin 正交（离散）
- **(a)** `a_h(uExact − u_h, w₀) = 0`（w₀ 为对偶插值，Galerkin 型正交）。
- **(b)** 非协调 FVM 中精确正交可能失效——此时走残差线 `l2_error_of_dual_residual`（已证，免正交）。
- **(c)** 格式一致性结构（或改用残差线）。
- **(d)** 命名 binder（残差线为免此假设的替代）。

### D5. hB — 双线性型有界性
- **(a)** `|a_h(v,w)| ≤ M * energyNorm v * energyNorm w`。
- **(b)** 标准有界性。**注意**：energyNorm 是跳半范数（常数场核），hB 仅在商空间/零均值口径成立。
- **(c)** 代数展开 + Cauchy–Schwarz。
- **(d)** 命名 binder。

### 主定理链（已证，0 sorry）
`l2_le_energy_of_dual`（保阶）→ `l2_error_of_dual_abstract`（提升 ‖e‖ ≤ M·C_reg·C_app·h·‖e‖₁）→ `l2_lift_of_energy_bound` → `l2_error_of_dual_k1`：能量界 `C_E·h^k` ⇒ **L² 界 `(M·C_reg·C_app·C_E)·h^{k+1}`**。
副线（免正交）：`l2_error_of_dual_residual`：`‖e‖ ≤ C_reg·‖D/√η‖₂`。

---

## E. P3/P4 端到端的待 discharge 假设（`HOFVM/EndToEndHigh.lean` + `HOFVM/AssemblyHigh.lean`）

### E1. hrow3/hrow4 —— P3/P4 装配一致性（双口径，同 A1/C1 缺口的 P3/P4 版）
- **(a)** 矩阵口径（已证）：`hrow3_of_hrhs`/`hrow4_of_hrhs`（`hrow_of_hrhs` 的 D-参数化例化）：
  `hrowSplit + hrhs ⇒ truncationResidual = directedDefectSum`。
  energy 口径（EndToEndHigh 的命名 binder）：`aH(uExact−u_h, v) = defectPairing D faces v`。
- **(b)** 两口径连接引理 `aH(e,v) = ⟨r, meansOf v⟩`（装配矩阵二次型 = 残差 × 测试均值）——
  FVM 误差方程标准分解，P2/P3/P4 同款。
- **(c)** 装配恒等式（assembledMatrix_mulVec）+ 双线性型定义展开 + ℚ/ℝ cast。
- **(d)** hrow3_of_hrhs 已证（矩阵口径）；energy 口径连接引理待证（命名 binder）。

### E2. P3/P4 面缺陷识别 hDface3/hDface4（随 E1 一起 discharge）
### E3. 对偶五项（hdual/hdualreg/happrox/horth/hB，见 D1–D5，L² 提升用）
### E4. 其余同 P2 账本（hgrad_ctrl、网格基数、η 足够大、taylorGAvg 识别）

**P3/P4 主定理链（已证 0 sorry）**：
`TaylorGeneric`（局部 |δ_j|≤M·h^{k+1−j}/(k+1−j)!）→ `CellMomHigh`（分量界 O(h⁴)/O(h⁵)）→
`AssemblyHigh`（面缺陷 C3·h³·L / C4·h⁴·L → hcell）→ `EndToEndHigh`（energyNorm ≤ C·h³/h⁴）→
`l2_error_of_dual_k1` 例化（L² ≤ C·h⁴/h⁵）。

---

## F. hrow 双口径的机器验证结论（`HOFVM/HrowBridge.lean`，2026-12-08）

**⚠️ 数学事实修正（反例已证，0 sorry）**：hrow 的一般 v 形态
`∀ v, aH(e,v) = defectPairing D v` **为假**——`hrow_general_form_false`（Lean 内构造反例：
单面三角形、err=[constMom 1, constMom 0]、test=[linMom,linMom] ⇒ aH=−2/3 ≠ 0）。
原因：`aH` 含「测试梯度×误差跳」交叉项，不对测试跳因子化。

**精确分解（已证）**：`aH e v = defectPairing(errFaceFlux) v − gradPairing e v`
（`aH_eq_defectPairing_sub_gradPairing`），hrow ⇔ gradPairing = 0。

**正确形态**（FVM 测试类 = 分片常数）：
- `hrow_constField_canonical`：constField 测试类上 hrow **已 discharge**（canonical Dpair = 误差场单值 SIPG 面通量）；
- `aH_eq_residual_pairing`（主连接引理）：`aH e (constField c) = Σ_K r_K·c_K`（0 假设）；
- gradPairing 在 constField 测试类上恒零（`gradPairing_constField_zero`）。

**新最小缺口 F1（DualCalMatch）**：`D(l_f,r_f) = F̂_f ∧ D(r_f,l_f) = −F̂_f`——
矩阵口径有向缺陷 = 能量口径误差面通量的反对称化（唯一不能由现有引理组合出的部分）。

**对 EndToEnd 系列的影响**：`hrow : ∀ v` binder 形态数学上不可满足，须改写为
constField 测试类形态（或加 gradPairing=0 前提）；对偶线（L2Duality）的测试类正是
constField 型，不受影响。主定理的 energyNorm 口径结论在 constField 测试类下成立。

---

## Energy-first 新主线假设与缺口（divmatch-rt，2026-12-15）

| 编号 | 内容 | 当前证据/状态 | 关闭条件 |
|---|---|---|---|
| E-RT1 | 单元空间确为仿射三角形/矩形上的 (RT_r)，且 (\operatorname{div}RT_r=Q_K)（tri 为 (P_r)，quad 为 (Q_{r,r})）；(\nabla P_{r+1}\subset RT_r) 用于多项式复现 | `probe.py` 已做 r=1,2 数值空间秩与复现检查；Lean 只证明抽象 r=1 矩阵行模型，故具体空间桥仍为开放义务 | Lean 形式化参考元 DOF、散度满射、梯度包含和仿射 Piola 变换 |
| E-RT2 | 全局共享法向矩定义的 (H(\mathrm{div})) 共形空间及边界单侧闭合 | 有界结构化 quad/tri 数值通量反号通过（全 Dirichlet 弱约束 + 齐次纯 Neumann 去边界面 DOF）；边界完整空间装配未进入 Lean 定理 | 形式化内部面共享和 Dirichlet 面数据代入，并对照实际装配 |
| E-RT3 | (\ker(B^TW^{-1}B)=\ker B=\) 常数，且质量参考范数下谱隙对网格尺度一致 | 抽象拓扑/Gram 核条件定理历史通过；数值归一谱隙在已测网格族稳定；一般几何常数未证（D 类） | 对目标网格族证明具体 (\ker B) 刻画及 h 一致下界，不把实验或 binder 当一般证明 |
| E-RT4 | 荷载矩 ((f,\chi)_K) 与求积精确度符合 (Q_K) 阶数 | 常系数有界结构化网格制造解（齐次 Dirichlet）和精确积分 probe 通过；非多项式荷载/非齐次 Neumann/混合边界开放 | 明确求积次数，闭合边界误差与收敛估计 |

本轮新构造不得把 E-RT1–4 当作已 discharge 假设。对应建议与验证证据见 `research/energy/reliable-construction.md`。
