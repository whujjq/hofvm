> **SUPERSEDED（2026-12-14 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# 代理交接（agent handoff）

> 供下一代理继续。审计时间 2026-12-13，commit `bfe4f72`（main，工作树含本文新建的 5 份 docs）。

## 当前状态一句话

基线（Phase 0）完成：`lake build` 9117 jobs 全绿、0 sorry/admit、主定理仅三公理；
算子等价审计完成（发现 paper/Python/Lean 求积口径分歧 = G4）；最小完整收敛定理已陈述；
主线 = 闭合 **G1–G4**。

## 本轮产出（新建，未提交）

| 文件 | 内容 |
|---|---|
| `docs/operator-equivalence-audit.md` | 规范算子 + paper/spec/Python/Lean 对照 + 求积分歧裁决（G4 形态） |
| `docs/convergence-theorem.md` | 最小完整定理（P2 能量 $O(h^2)$，条件于 G2/G3/G4）+ 状态总账 |
| `docs/missing-proof-obligations.md` | G1–G4 逐项：是什么/为何/拟证/依赖/接受判据/依赖顺序 |
| `docs/hofvm2-design-study.md` | 弱点 W1–W10 + A/B/C 方向评分 + 可证伪新颖性 + 文献核实清单 |
| `docs/reproducibility.md` | 环境/命令/构建结果（9117 jobs 绿） |

## 已知阻塞与下一步

**主线（研究，按此顺序）**：

1. **G3 / F1 DualCalMatch**（最小、纯代数、无前件）——证 `D(l_f,r_f)=F̂_f ∧ D(r_f,l_f)=−F̂_f`
   逐面反对称化恒等（`HrowBridge` 已把缺口收窄到此；手法同 `sipgFlux_conservation` 的 `ring_nf`）。
2. **G4 / T4 求积**——形式化「3 点 Gauss 对次数 ≤ 5 多项式精确」恒等，把 `sipgFlux` 升级为
   积分口径（或证明 Gauss ≡ 精确积分）；变系数另需面 sup σmax 认证界。
3. **G1 接线**——`JumpBounds` 引理层已闭合，剩 faces 携矩数据结构后例化进 `EndToEndHigh`。
4. **G2 区间强制**——数值 α₀≈0.114/0.181 已得，解析形式化待做（`CoerciveInfSup` 模板就绪）。

**文档对账**：`docs/numerical-scheme-spec.md` §1.2 文字仍是「中点 × |σ|」，与代码 3 点 Gauss 不符，
需按 operator-equivalence-audit §6 改为「精确面积分（实现用 3 点 Gauss）」。

**待办环境**：`pytest` 未装（`py/tests/` 需 `pip install pytest` 后跑）；远程数值在 `ssh win`。

**HOFVM-2**（Part IV，独立分支）：`hofvm2-design-study.md` §3–§5 已给方向评分与可证伪新颖性；
**文献 8 篇未联网核实**（#8「Wu–Xu–Pan 2026」可疑，需查最终出版记录），是下一代理的独立任务。

## 权威文件索引（继续前必读）

- 现状/主线：`README.md` §2–§3；定理树：`docs/theorem-tree.md`；binder 账本：`docs/assumption-ledger.md`
- 格式口径：`docs/numerical-scheme-spec.md`；失败账本：`docs/FAILURES-hofvm.md`
- 稳定性分析：`docs/small-eta-coercivity.md`、`docs/uniform-infsup-proof.md`、`docs/poincare-friedrichs.md`
- 一致性分析：`docs/face-defect-consistency.md`、`docs/deepseek-audit/`、`docs/forensic-audit/`
