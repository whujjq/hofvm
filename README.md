# HOFVM：内部矩有限体积格式与收敛阶证明

研究高阶、紧致、守恒的内部矩有限体积格式（P_k 重构 + 单值 SIPG 面通量），并用 Lean 4
机器验证其数学性质。**当前唯一主线：把 P2/P3/P4 三范数条件收敛阶梯的 binder 卸掉——收敛阶
证明闭合 = 缺口 G1–G4 全绿。**

> 定理现状详见 `docs/theorem-tree.md`；假设/binder 账本详见 `docs/assumption-ledger.md`；
> 失败账本见 `docs/FAILURES-hofvm.md`；格式规格见 `docs/numerical-scheme-spec.md`；
> **证明工程协议见 `AGENTS.md`（反停滞/定理完整性/交接九项），尝试与交接记录见 `research/lean/`。**

## 1. 目标与分层定位

| 层 | 目标 | 当前定位 |
|---|---|---|
| **L0 证据可信** | 修数值诊断与规格不一致 | ✅ 已完成 |
| **L1 P2 闭环** | 平均保持重构、recovery、消元装配、守恒、稳定性 | L1.1–L1.4 ✅；**L1.5 稳定性+一致性腿 = 主线** |
| **L2 P3 判定** | 高阶求积/秩/收敛阶是否支持推广 | ⚠️ 门控已越并追认；P3/P4 **条件机器**已建成 |
| **L3 任意阶** | 一般 P_k 构造与误差理论 | 条件性长期；一维任意阶对偶基已证，多元 unisolvency 未做 |

## 2. 当前状态（已证 = 绿）

### 2.1 Lean 侧

- **63 个 `HOFVM/*.lean` 模块，`lake build` 全绿，0 `sorry`/`admit`/自定义 `axiom`**；
  所有主定理 `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。
- 主干 = 收敛阶梯 8 站（S0–S8）：S0–S5 无条件代数件已闭合，**S6/S7/S8 是条件定理**（P2/P3/P4
  端到端收敛，以显式 binder 呈现，无 sorry）。完整 49 模块依赖图无环，已核查。

### 2.2 稳定性腿（2026-12-10/11 最新）

- **强制（coercivity）**：有界 Dirichlet P2 在 `η₀∈{1,4}` 下**无条件强制**——区间定理
  `η₀∈[0.62,10]`，`α₀≈0.114`(η₀=1)/`0.181`(η₀=4) 对 h 一致 ⇒ 能量收敛可用 Lax–Milgram
  **直接闭合，替代 A5 假设**。原「∃η₀\*: ∀0<η₀≤η₀\*」**为假**（η₀↓0 棋盘模不定）。
  见 `docs/small-eta-coercivity.md`（分析+数值；Lean 侧 `CoerciveInfSup.infSup_of_coercive`
  模板已就绪，α₀ 常数与区间推广待形式化）。
- **A5 均匀 inf–sup**：数值为真（`β_h→0.106>0`，n≤256），但**解析开放**——PF 精确归约到
  边界层不等式，用强制/最大值原理/Aubin–Nitsche 三条路都被证死。见 `docs/poincare-friedrichs.md`、
  `docs/uniform-infsup-proof.md`。

### 2.3 数值侧（交叉验证，非 Lean 判据）

P2/P3/P4 收敛阶实证：结构网格 P3≈4.1（奇次提升），P4 于 η₀=1 达 4.3–4.7；P2 实测 ~2 阶。
见 `docs/numerical-experiments.md`。已知异常（扰动族非嵌套、sine n=32 等）已如实披露。

## 3. 剩余工作：缺口登记 G1–G4（收敛阶证明闭合 = 全绿）

| # | 缺口 | 现状 | 下一步 |
|---|---|---|---|
| **G1** | hjump 接线 | 引理层已闭合（`HOFVM/JumpBounds.lean`，`hjump3/4_of_component_bounds`，0 sorry 三公理、变异可红） | ① faces 携矩后把 `uJumpOf3/4` 例化进 `fvm_end_to_end_energy_k3/k4`；② 分量界 δ/hstar 假设待 Recovery 侧 discharge |
| **G2** | H6 hgradCtrl（离散 Poincaré） | statement 已形式化（`DiscretePoincare.lean`）+ 归约已证（`hbridge`）；证明本身仍是 binder | 证出即得完整强制；**或绕过**：η₀∈{1,4} 区间强制已闭合（§2.2） |
| **G3** | F1 DualCalMatch | 最小缺口已定位（`HrowBridge.lean`）：矩阵口径有向缺陷 = 能量口径误差面通量的反对称化 | 证 `D(l_f,r_f)=F̂_f ∧ D(r_f,l_f)=−F̂_f`（hrow/hDface 族 binder 最后闭合点） |
| **G4** | T4 求积 + halign/hrhs | binder（Mathlib 无 Gauss 误差公式） | P3/P4 源项/面求积误差界、面-邻对齐、精确平衡 |

### 按优先序的「唯一下一步」

**P1 · 一致性腿（论文强度收益最大）**
1. ★ **G1 hjump 接线**（见上，收敛阶的「阶」已有机器证明来源，只差接线）；
2. 面型残差一致性界：从 `quadratic_fluxDefect_zero` → Taylor 余项 → `DualConsistencyBound`；
3. **G3 / F1 DualCalMatch**。

**P2 · 稳定性腿**
4. G2 / H6 hgradCtrl，或 inf-sup witness 真实化（`infSupModel_of_inverse_bound` 接到
   `assembledMatrix` 的实际 `IsUnit` 与范数界）。

**P3 · 口径裁决（论文自洽的前提）**
5. **hbig vs η₀=1 张力**：经验最优 η₀=1 与理论下界 `4·C_grad<η_σ` 矛盾（spec §1.2.1 列了三种
   可能），需裁决或明示适用域。

**次级（并行低成本，防审稿人戳洞）**
6. P2 实测 ~2 阶 vs 条件 L² 预测 3 阶的解释；7. sine 网格族异常可复现性；
8. 两处不可核实引文（paper 内 TODO 已标）；9. Lean 侧 `reconstruct` 平均口径统一。

**纪律**：G1–G4 落地前不宣称收敛主定理闭合；不再扩建条件机器；1/256 数值战役（基建已就绪）
只在需要渐近区证据时启动。

## 4. 统一验收纪律

每个节点同时回答：① 编译/实验通过？② 定理/指标真表达了目标？③ 引用的是实际格式而非
抽象同名外壳？④ 被下游根定理/论文结论实际使用？⑤ 有能变红的反例或变异测试？

- **Lean 判据**：`lake build` 退出 0 ∧ `#print axioms` ⊆ 标准三项 ∧ 无 `sorry`/`admit`。
- **数值判据**：账本记「实验/配方/指标/与断言比较/红绿/排除了什么」；一次只变一个变量；
  数值只作交叉验证，Lean 是形式化判据。
- **失败必记账**：命题/规格错误写 `docs/FAILURES-hofvm.md`，不靠额外假设或静默调参掩盖。
- **远程作业**：逐点落盘 + 断点续跑（`scripts/win_run.sh`/`win_status.sh`/`win_watch.sh`），
  长任务托管，不裸进程交班。
- **文档对账**：定期 `bash scripts/check-drift.sh`；编号/状态/计数过期视同 bug。

## 5. 文档索引

**现行（主线）**

| 文档 | 内容 |
|---|---|
| `docs/theorem-tree.md` | 定理现状：主干 8 站 + 缺口登记 G1–G4（权威） |
| `docs/assumption-ledger.md` | binder/假设账本（H1–H13 ↔ A/B/C/D/E 编号对照） |
| `docs/FAILURES-hofvm.md` | 新格式失败账本 |
| `docs/numerical-scheme-spec.md` | 路线 A 格式规格（数值求解器与论文唯一口径） |
| `docs/scheme-primer.md` | 零基础导读（先读它再看 spec） |
| `docs/numerical-experiments.md` | 数值实验账本与红灯断言 |
| `docs/small-eta-coercivity.md` / `docs/poincare-friedrichs.md` / `docs/uniform-infsup-proof.md` | 稳定性腿分析（区间强制 / PF / 归约） |
| `docs/boundary-stability.md` / `docs/fourier-symbol.md` / `docs/p2-energy-theorem.md` / `docs/face-defect-consistency.md` / `docs/p3-tri-stability.md` | 稳定性/一致性分项技术记录 |
| `docs/bramble-hilbert-plan.md` | Bramble–Hilbert / Sobolev 逼近 scoping |
| `docs/deepseek-audit/` / `docs/forensic-audit/` | 数学审计 / 法证审计 |
| `docs/AGENT_COORDINATION.md` | 多会话协作看板（作业/文件所有权） |
| `docs/pi-lean-workflow.md` / `docs/win-remote-runs.md` | Lean 工具链 / 远程算力 |

**历史归档**：`docs/archive/`（`ROADMAP.md`、旧 `FAILURES.md`、`LEGACY-CMath.md`、
`cim-fvm-design.md`；每份的一句话结论见 `docs/archive/README.md`）。
