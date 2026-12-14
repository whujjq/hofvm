# 能量格式堆（candidate pool）

> 发散构造的候选能量格式登记处。每个候选一个目录 `<id>/spec.md`；REGISTRY.md 为总表。
> 验证波统一在 `probe/energy/<id>/` 落 verdict（由 energy-format 工作流执行），结论回填 REGISTRY。
> 构造纪律：P1–P4 四义务 + 可证伪陈述 + 变异点（模板见下）；数学论证先于形式化（规则1）。

## spec.md 模板字段

id / name / 能量 E（面基变量上的显式公式）/ 变量（面基变量定义）/ 通量规则 F=∂E/∂u /
P1 守恒机制 / P2 核与稳定项设计 / P3 高阶一致性论证 / P4 参数清单（应为空或几何定标）/
mathSketch（脱离 Lean 的数学论证）/ falsifiable（可证伪陈述：什么观测判死）/ mutation（变异点）。

## 证据基线（构造前必读）

- `../smvfvm-recipe/recipe.md`：SM-VFVM 机制链 + 高阶化清单（承重墙 Eq.7、面矩 enrichment）
- `../mfd-survey/report.md`：MFD/DDR 能量机制 + 新颖性边界
- `../op1-hunt/report.md`：OP-1 已证伪（1D 两点通量/2D 5×5 反例）；纯两点能量缺口 >0 须交叉项
