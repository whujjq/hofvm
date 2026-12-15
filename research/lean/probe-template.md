# Lean 探针共享模板（止血 C 类 gate 失败，2026-12-14）

> 波 3/round-3 的教训：探针工程质量（非数学）烧掉了大量验证轮次。本模板汇总**实录死法**与标准骨架，
> 新探针一律从这里出发。配套纪律见 `AGENTS.md` §1。

## 一、实录死法清单（全部真实发生过）

| 死法 | 症状 | 修法 |
|---|---|---|
| **注释里写裸词 `sorry`/`admit`** | gate `grep \bsorry\b` 把"0 sorry/admit"的文档注释误杀（aug-1/mim-1/mim-2 三案假红） | gate 已改为查编译器输出 `declaration uses 'sorry'`；注释里仍用「占位符」代替裸词 |
| Real 运算缺 `noncomputable` | `error(lean.dependsOnNoncomputable): ... Real.instDivInvMonoid`（aug-2） | 一切含 ℝ 除法/求逆的 `def`/`instance` 加 `noncomputable`；纯 ℚ 的不用 |
| `ring` 关不掉带 `Matrix`/`∑` 的目标 | `The 'ring' tactic failed... Use 'ring_nf'`（mim-1 refute） | 先 `ring_nf` 归一，再 `linarith`/`norm_num`/`exact?` 收尾 |
| `rewrite` 模式匹配不上 `∑` | `Did not find an occurrence of ∑ i ∈ ?s, ?a * ?f i`（fe-2/seed-1） | 无界 `∑ i,` 不是 `Finset.sum` 形态：用 `Finset.mul_sum`/`mul_sum`/`sum_congr`/`Fintype.sum_congr` 显式拆，别赌 rewrite 模式 |
| Unicode 记号/不存在的常量 | `unexpected token 'ᵀ'`、`Matrix.dotProduct` unknown（r3g-1 refute） | 用 `Matrix.transpose`、`∑ i, v i * w i` 显式写；少用上标/下标 Unicode |
| 首轮全量写完才编译 | 58 errors 一次爆发（wex-1） | **增量编译**：定义→小引理→主定理，每步 `lake env lean` 过了再往下 |

## 二、标准骨架

```lean
import Mathlib
/-!
# <候选 id> 探针（P1-P4）
P0 spec_id=<id>-v<n>，SHA-256=<hash>（与 spec.md 顶部一致）。
⚠️ 本文档注释不写「占位符」的英文原词（gate 按编译器输出检查，但保持习惯）。
-/
-- Real 相关一律 noncomputable；纯 ℚ 精确算术优先（反例/恒等式用 ℚ）
noncomputable section
namespace HOFVM.Probe.<Id>

-- 1) 定义（能量/变量/通量）——先编译过关
-- 2) P1 恒等式（r = D_h^T F̂，ℚ 精确；边界单侧项显式）
-- 3) P2 核/秩（最小 patch 精确秩；PSD/SPD 分口径）
-- 4) P3 复现/精确性（单项式基逐对）
-- 5) 变异点（改坏一个常数 → 目标定理必须红，日志落盘）

end HOFVM.Probe.<Id>
end

-- 文末审计段（保留）：
-- #print axioms <主定理>   -- 期望 [propext, Classical.choice, Quot.sound]
```

## 三、验收命令（与 gate 同口径）

```bash
lake env lean probe/energy/<id>/probe.lean > probe/energy/<id>/lean-gate.log 2>&1 \
  && ! grep -qE "uses .sorry.|uses .admit." probe/energy/<id>/lean-gate.log && echo GATE-OK
```

## 四、纪律重申

- 先数学论证后形式化（规则 1）；先 `exact?`/`apply?` 搜库（规则 2）；
- 失败 A–E 分类入 `proof_attempts.local.jsonl`（候选本地，勿写共享账本）；
- 变异测试不是可选项——没红过的断言只是一句愿望。
