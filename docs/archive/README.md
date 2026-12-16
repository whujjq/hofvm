# 历史归档（docs/archive/）

> 本目录存放已被当前「收敛阶证明」主线取代的旧文档。原文保留以可追溯，
> 结论性要点见下。主线导航只看 `../README.md` 与下表列出的现行文档。

| 归档文件 | 是什么 | 一句话结论（为何归档） |
|---|---|---|
| `ROADMAP.md` | 2026-12-03 版路线图 | 把「任意阶 P_k」当阶段 1 主线，已被现行 L0–L3 分层取代。留下的真教训：任意阶难点 = **数据→DOF 矩恢复 + P_k 通量 + 网格级守恒**，纯代数恒等糊不过去。 |
| `FAILURES.md` | 旧二阶格式失败账本（53KB） | 二阶旧格式的失败记录，与新格式无关。新格式的失败一律记 `../FAILURES-hofvm.md`（沿用「一次尝试一行、不删不覆盖」纪律）。 |
| `LEGACY-CMath.md` | 旧 `CMath/` 目录指针 | 早期 `CMath/HighOrder`、`CMath/CIMFVM` 两版尝试（同义反复、空洞守恒、42 处 sorry 占位），已被 `HOFVM/` 从正确设计重来取代。 |
| `cim-fvm-design.md` | CIM-FVM 设计规范（单侧紧致通量） | 其 §1.2 单侧紧致通量**不满足界面反对称**，已被路线 A 的**单值 SIPG 通量**取代（差异见 `../numerical-scheme-spec.md` §2）。 |

---

## 2026-12-14 彻底封存（LS+SIPG 主线 + HOFVM-2 + 审计 + paper）

> 起因：主线切换为**高阶 SPD 能量格式**（SM-VFVM 路线，能量→通量=能量梯度→矩阵=Hessian）。
> 本批全部**只移不删**；账本（FAILURES-hofvm / numerical-experiments / assumption-ledger /
> theorem-tree）与代码（HOFVM/ 63 模块、py/cim_fvm）原地保留作资产与对照。

| 归档 | 是什么 | 一句话结论（为何归档） |
|---|---|---|
| `missing-proof-obligations.md` | G1–G4 缺口登记（旧主线=卸 binder） | G1/G3 子义务已闭合入库（`c5c4512`），G4 求积留 binder；新方向不再推进此登记。 |
| `convergence-theorem.md` | 旧主线三范数条件收敛阶梯口径 | LS+罚 SIPG 格式的口径；SPD 能量路线改走 Lax–Milgram/教科书稳定性。 |
| `numerical-scheme-spec.md` | 路线 A 格式规格（LS 恢复 + 单值 SIPG 通量） | LS 闭合与罚参数正是被换掉的部分；平均保持重构/单值守恒通量仍是新方向资产。 |
| `scheme-primer.md` | 旧格式零基础导读 | 入学材料随格式封存（概念：内部矩/最小二乘/罚项仍可参考）。 |
| `small-eta-coercivity.md` | 区间强制定理 η₀∈[0.62,10] | 旧格式罚脆弱机制（η₀→0 棋盘模不定）——「为什么要换能量路线」的核心证据。 |
| `poincare-friedrichs.md`、`uniform-infsup-proof.md` | A5 均匀 inf–sup 三路攻击 | PF 精确归约到边界层不等式；强制/最大值原理/Aubin–Nitsche 均证死。诚实记录。 |
| `boundary-stability.md` | 有界 Dirichlet P2 边界稳定性 | η₀∈{1,4} 均匀 inf-sup；大 η₀ 罚截断不定（α_h<0）。 |
| `fourier-symbol.md` | P2 周期 Fourier 符号 | λ≥(14/9)s 已证（`HOFVM/FourierSymbol.lean`）；周期口径不感知边界。 |
| `p2-energy-theorem.md` | P2 条件能量定理 | A5 条件下 ‖u−p_h‖₁,h≤Ch²；A5 仍开放 ⇒ 条件件。 |
| `p3-tri-stability.md` | P3-tri β_h 衰减诊断 | 根因=1 圈恢复补丁（W2 证据）；2/3 圈修复且保 ~4 阶。 |
| `face-defect-consistency.md` | P2 面缺陷一致性 | 面缺陷 O(h³)(W^{3,∞})/O(h²)(H³)；全局残差 O(h²)。 |
| `stability-diagnostic.md` | 稳定性判定记录 | 强制→inf-sup 转向的依据（消元算子非对称，W3）。 |
| `bramble-hilbert-plan.md` | Bramble–Hilbert scoping | Mathlib 缺件盘点（旧主线 A4 逼近腿）。 |
| `hofvm2-design-study.md` + `hofvm2-research/` | HOFVM-2 三方向研究 | 模板新颖性已被 Blanc 2024 占；**OP-1 三分定理与 Direction A（对称能量型）与新方向直接相关，复活先看这里**。 |
| `deepseek-audit/`、`forensic-audit/` | 数学/法证审计 | L² 饱和 O(h^k)、T1–T3 全过等结论；随旧格式封存。 |
| `operator-equivalence-audit.md` | 三口径不一致审计 | paper/Python/Lean 求积口径差异（W6 证据）。 |
| `AGENT_COORDINATION.md` | 多会话协作看板 | 旧主线协作记录。 |
| `agent-handoff-2026-12-14.md` | 旧主线交接 | G1–G4 交接记录；新交接见 `../agent-handoff.md`。 |
| `paper/` | 旧主线论文草稿（计算数学口径） | 格式本身被换 ⇒ 草稿封存；能量格式定型后按新口径另起。 |
| `reproducibility.md` | 旧方向基线快照（2026-12-13 审计） | 钉在旧 commit 的环境/复现快照，随审计封存。 |

---

## 2026-12-16 Lean 树物理归档（参数依赖方向 vs 参数自由方向）

> 用户要求把「需要调优参数」和「不需要调优参数」作为两个方向隔离，避免旧罚参数、
> 旧稳定性假设、旧根定理通过 import 污染当前证明上下文。旧树不删除，物理移入归档并
> 从默认构建、当前定理树与当前评分中移出。

| 归档 | 是什么 | 一句话结论（为何归档） |
|---|---|---|
| `archive/lean-penalty-sipg/`（含 `HOFVM/`、`HOFVM.lean`） | 原 67 模块 LS 恢复 + 罚 SIPG Lean 证明树 | 含 `ηs/η0/hbig/hηle/ηmin/C_grad` 与条件根定理；参数依赖旧方向，冻结、不构建、不得作为当前证明引用；旧 theorem-tree / assumption-ledger 快照同目录保存 |
| `archive/lean-legacy/`（含 `CMath/`、`CMath.lean`） | 旧 CMath 二阶/超收敛树 | 含 sorry 占位与历史假命题；与当前参数自由格式无直接帮助，冻结 |
| 当前 `HOFVM/`（根模块 `HOFVM.lean`） | 16 个参数自由通用模块 | 仅保留抽象 Strang/强制模板、边界望远镜、Gram、矩/重构/恢复代数、Taylor/Bramble–Hilbert、Gauss 求积；无调优参数；尚无具体新格式根定理 |
