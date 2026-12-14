> **SUPERSEDED（2026-12-15 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# 收敛定理（最小的、当前方法可诚实支撑的完整定理）

> 本文回答：**当前 HOFVM 能诚实支撑的最小完整收敛定理是什么**，并逐项标注
> `PROVED` / `CONDITIONAL` / `NUMERICAL EVIDENCE` / `CONJECTURE` / `REFUTED`。
> 与 `docs/theorem-tree.md`（定理树/缺口）、`docs/assumption-ledger.md`（binder 账本）互为索引；
> 本文是**结论性陈述**（最小定理 + 精确口径 + 剩余缺口），不是账本。
>
> 审计时间 2026-12-13，commit `bfe4f72`。状态词汇沿用本提示定义。

---

## 0. 一句话结论

**最小完整定理 = P2（k=2）破碎能量范数收敛，$O(h^2)$**，其稳定性和一致性两条腿各有一个
尚未解析闭合的输入（区间强制 $\eta_0\in\{1,4\}$ 的解析证明 = G2；离散对偶范数一致性 = G3/G4）。
**更高阶（P3/P4）与 $L^2$ 提升不构成「已闭合定理」**：$L^2$ 诚实阶为 $O(h^k)$（非 $h^{k+1}$），
P3/P4 是同一条件阶梯的升阶例化。

---

## 1. 目标定理（模板 → 本格式具体化）

> **定理（P2 破碎能量收敛，条件于两条输入）。** 设 $u\in W^{3,\infty}(\Omega)$ 满足
> $-\nabla\cdot(\Lambda\nabla u)=f$、$u=u_b$ 于 $\partial\Omega$，$\Lambda$ 对称正定常数，
> $\{\mathcal T_h\}$ 形状正则拟一致多边形网格，恢复算子满足均匀谱界
> $c_0 I\le M_K^\top W_K M_K\le C_0 I$。设消元算子 $A_h$ 在 $\eta_0\in\{1,4\}$ 下
> **均匀强制**（$\alpha_0>0$ 对 $h$ 一致），且离散对偶范数一致性以 $O(h^2)$ 成立。
> 则 $p_h$（$p_h|_K=p_K$，规范算子 §2 的解）满足
> $$\lVert u-p_h\rVert_{1,h}\le C\,h^2\,\lVert u\rVert_{W^{3,\infty}(\Omega)},$$
> 其中 $\lVert\cdot\rVert_{1,h}$ 为破碎能量范数（§3），$C$ 与 $h$ 无关、显式依赖
> 形状正则、恢复谱界常数、$\alpha_0$、$\eta_0$。

**定理口径的五个显式限定**（不可省略）：

1. **误差对象**：本定理控制**重构场** $p_h$ 的破碎能量误差（非单元平均向量的 $\ell^2$ 误差）。
   两者是不同量，不互相冒充（见 §4）。
2. **范数**：$\lVert\cdot\rVert_{1,h}$（§3 定义）；不是跳半范数、不是 $\ell^2$、不是 sup 范数。
3. **阶**：$O(h^2)$（能量）；**$L^2$ 是 $O(h^2)$ 而非 $O(h^3)$**（§5 说明对偶测试空间的阻塞）。
4. **系数**：常数 SPD $\Lambda$。变系数/界面系数是**单独的扩展定理**，本定理不覆盖
   （变系数求积误差、$\sigma_{\max}$ 面 sup 上界是额外义务）。
5. **稳定性**：$\eta_0\in\{1,4\}$ 的**区间强制**（非「∃η₀*: ∀η₀≤η₀*」——后者已被
   `docs/small-eta-coercivity.md` 证伪：$\eta_0\downarrow0$ 棋盘模不定）。

---

## 2. 规范算子（本定理所证的算子 = 唯一规范算子）

见 `docs/operator-equivalence-audit.md` §1–§2。核心：单值 SIPG 面通量（对称平均梯度 + 罚）、
平均保持 Taylor 重构、单元平均守恒更新。Python（3 点 Gauss）≡ 规范算子；Lean `sipgFlux`
为中点简化变体，其对齐是 G4。

---

## 3. 范数结构与核

**破碎能量范数**（paper eq:enorm）：

$$\lVert v\rVert_{1,h}^2=\sum_{K}\lVert\Lambda^{1/2}\nabla v\rVert_{L^2(K)}^2+\sum_{\sigma}\eta_\sigma\lVert[\![v]\!]\rVert_{L^2(\sigma)}^2 .$$

- **核**：梯度项 + 罚跳项。**跳半范数单独不控制常数**（$[\![v]\!]=0$ 对任意全局多项式场；
  `NormBridge.no_l2_energyNorm_equivalence` 已证常数场反例：$\lVert\cdot\rVert_{1,h}$ 与
  $L^2$ 无等价，因常数场 $L^2\neq0$ 而跳=0）。
- **后果**：任意「$\lVert\cdot\rVert_{1,h}\le C\lVert\cdot\rVert_{L^2}$」或反向的桥都是**假**；
  离散 Poincaré–Friedrichs（G2）必须显式锚定边界条件（有界 Dirichlet 下非平凡）。
- 对偶腿（$L^2$）的常数核问题在 `assumption-ledger.md` §B3（`hmeanspectral`/`hmeanembed`）显式登记。

---

## 4. 误差对象的区分（不混用）

| 量 | 定义 | 本定理是否控制 |
|---|---|---|
| 重构场能量误差 $\lVert u-p_h\rVert_{1,h}$ | 逐胞多项式 vs 真解 | ✅ 是 |
| 重构场 $L^2$ 误差 $\lVert u-p_h\rVert_{L^2}$ | 同 | 单列 $L^2$ 定理，$O(h^k)$ |
| 单元平均误差 $\lVert u_K-\bar u_K\rVert_{\ell^2_h}$ | 平均向量 | ❌ 否（分片常数 $O(h)$，不作高阶声称） |

---

## 5. $L^2$ 的诚实阶：$O(h^k)$，非 $O(h^{k+1})$

paper Theorem thm:l2 + Remark rem:scope 已明确：对偶加权一致性 $\mathcal R_h(u;I_hz)$ 是 $O(h^k)$
而非 $O(h^{k+1})$，因为**消元算子只用单元平均测试**（分片常数测试空间），伴随解只经一阶单元平均
进入，Aubin–Nitsche 提升被阻断。实测 P2 $L^2\approx2$ 阶与此一致。

**不得**把 $O(h^k)$ 静默写成 $O(h^{k+1})$；任何更高 $L^2$ 阶都是带显式对偶正则性 + 对偶一致性
证明的**单独定理**。`HOFVM/L2Duality.lean` 的对偶五项（D1–D5）正是这一单独定理的条件形态。

---

## 6. 状态总账（按本提示的状态词汇）

| 组件 | 状态 | 依据 |
|---|---|---|
| 代数内核 S0–S3（格式定义/重构/守恒通量/恢复/装配/误差方程） | **PROVED** | `Basic`/`AvgReconstruction`/`IntegratedFlux`/`AverageLeftInverse`/`EliminatedAssembly`/`RecoveredErrorEquation`，0 sorry |
| 二次/一般 k reproduction + unisolvency（一维任意 k） | **PROVED** | `Recovery*`/`RecoveryP1/P2`/`Lagrange1D`（多元一般 k 未做） |
| Sobolev 逼近性质（Prop 6，A4） | **PROVED（条件于恢复谱界）** | `ReconApprox`/`BrambleHilbert`；谱界为 A3 输入 |
| 面缺陷界（局部 $O(h^{k+1})$/$O(h^k)$，W/H 口径） | **PROVED（条件于光滑性）** | `DefectBoundsR`/`ConsistencyAssembly`/`face-defect-consistency.md` |
| 一致性腿（离散对偶范数，A6） | **CONDITIONAL**（G3/G4 未闭合） | `AssemblyConsistency`（hrow 部分 discharge）+ F1 DualCalMatch 未证 + T4 求积未证 |
| 稳定性腿（A5 inf-sup） | **CONDITIONAL**（解析开放） | `DiscretePoincare`（statement 已形式化，证明 binder） |
| 区间强制 $\eta_0\in\{1,4\}$（P2 有界 Dirichlet） | **NUMERICAL EVIDENCE**（α₀≈0.114/0.181 均匀；解析待证） | `small-eta-coercivity.md`；Lean `CoerciveInfSup.infSup_of_coercive` 模板就绪、α₀ 常数形式化待做 |
| P2 能量收敛 $O(h^2)$ | **CONDITIONAL**（上述两条腿） | `EndToEnd`/`EnergyEndToEnd`（条件定理，0 sorry） |
| $L^2$ 收敛 $O(h^k)$ | **CONDITIONAL**（+对偶五项） | `L2Duality` |
| P3/P4 升阶（$O(h^3)/O(h^4)$ 能量） | **CONDITIONAL**（同阶梯升阶例化） | `AssemblyHigh`/`EndToEndHigh` |
| 小 η₀ 强制（∃η₀*: ∀η₀≤η₀*） | **REFUTED** | `small-eta-coercivity.md`（$\eta_0\downarrow0$ 棋盘模 $\alpha_h\to-6.5$） |

---

## 7. 最小完整定理的「闭合条件」清单（= 主线 G1–G4）

定理闭合 ⇔ 下列全绿（与 `README.md` §3、`theorem-tree.md` 缺口登记一致）：

- **G1**：hjump 接线（引理层已闭合 `JumpBounds`；剩 faces 携矩数据结构后例化进端到端 + 分量界
  δ/hstar 待 Recovery 侧 discharge）。
- **G2**：离散 Poincaré / 面梯度控制 `hgradCtrl`（statement + 归约已证；证明本身 binder）。
  **替代路径**：$\eta_0\in\{1,4\}$ 区间强制的解析证明（当前数值 α₀ 已得，解析待证）。
- **G3**：F1 DualCalMatch —— 矩阵口径有向缺陷 = 能量口径误差面通量的反对称化，
  证 $D(l_f,r_f)=\widehat F_f\wedge D(r_f,l_f)=-\widehat F_f$（`HrowBridge` 已把一般 ∀v 形态证伪，
  constField 口径已 discharge，最小缺口收窄于此）。
- **G4**：T4 求积 + halign/hrhs —— 3 点 Gauss 精确性形式化（次数 ≤ 5 多项式）、面/邻对齐、精确平衡；
  变系数另需面 sup $\sigma_{\max}$ 认证界 + 非多项式被积的求积误差估计。

其中 G3 与 G4 是「算子对接」腿（证明对象 = 实现的算子），G1/G2 是「稳定性 + 精度接线」腿。
**G1–G4 全绿前不宣称收敛主定理闭合**（README 纪律）。

---

## 8. 一页执行摘要（proved / conditional / numerical / open）

- **PROVED（无条件，0 sorry）**：格式定义、二次重构精确、单值通量守恒（额外法向假设下）、
  恢复线性与装配、误差方程恒等、reproduction（至任意 k 一维）、面缺陷界（条件于光滑性）。
- **CONDITIONAL（抽象条件定理，binder 未全 discharge）**：P2/P3/P4 能量收敛、$L^2$ 收敛——
  代数链 S0–S8 完整、0 sorry、`#print axioms` 仅标准三公理；**但稳定性（A5）与一致性（A6）**
  两条腿的解析输入未闭合。
- **NUMERICAL EVIDENCE**：P2 小罚 $\eta_0\in\{1,4\}$ 均匀强制（α₀≈0.114/0.181）；P2/P3/P4 收敛阶
  （P2≈2、P3≈4.1、P4≈3.5–3.9）；区间强制上下阈（0.62/10）。
- **REFUTED**：「∃η₀*: ∀0<η₀≤η₀* 强制」；「$\lVert\cdot\rVert_{1,h}\leftrightarrow L^2$ 等价」；
  「hrow 一般 ∀v 形态」。
- **OPEN**：G1–G4（本 §7）。

**推荐唯一下一步（研究）**：G3/F1 DualCalMatch 的反对称化恒等（`HrowBridge` 已把缺口收窄到
一个面级恒等），因为它是最小、可形式化、且是「证明对象=实现算子」的对接收口。
