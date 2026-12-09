/-!
# Lean 探针起手模板（scripts/lean_probe_template.lean）

用法：拷到 `/tmp/probe_<问题名>.lean`，只回答**一个**数值/数学问题；
打印中间量；不入正式代码；答完即收（账本记一行）。

**本模板的注释 = 失败账本（docs/FAILURES.md）高频 COMPILE 坑的固化。**
写探针前通读一遍，能省掉账本里大半的返工行。
-/

-- ══════════════ 坑 1：通用 Fin n 禁用字面 σ+1 ══════════════
-- 错：f (σ + 1)   —— Fin n 上 OfNat (Fin n) 1 合成失败（除非 NeZero n）
-- 对：用 finRotate n σ 做循环后继。
-- 注意 finRotate_apply 是 @[simp]，会把 finRotate 重写回 σ+1；
-- calc 里要还原时写 `← finRotate_apply`（方向别反，neg_div 同理——rw 方向错了就换 ←）。

-- ══════════════ 坑 2：import 位置 ≠ 你以为的位置 ══════════════
-- `mid` 在 CMath.Geometry.Polygon，不在 Planar；import 漏了报 Unknown identifier。
-- 不确定就先 grep 定义在哪：`grep -rn "def mid" CMath/`

-- ══════════════ 坑 3：ring 怕 metavariable 与原子爆炸 ══════════════
-- 错：`let` 绑定后 ring —— let 展开留 metavariable，ring 卡在 2⁻¹。
-- 对：sipgFlux / matvec / gradP 这类**展开为单表达式**或作**不透明原子**；
--     只展开 dot + 逐点，然后 `ring_nf`；simp only 展开 ∑ 会把 ring 噎死。

-- ══════════════ 坑 4：弃用名与别名 ══════════════
-- abs_add → abs_add_le；sub_apply 已弃用。编译报 deprecated 就换新名，别 suppress。

-- ══════════════ 坑 5：并行代理命名空间撞车 ══════════════
-- 多个代理同时写探针 → 定义/定理名必须加前缀（如 probe_p4_xxx）；
-- 合并进 CMath/HOFVM 命名空间时尤其查重（真实事故：sum_cyclic_shift 撞名导致整合失败）。

-- ══════════════ 红灯断言（本项目铁律） ══════════════
-- 每个探针必须有一个**能变红**的断言：
--   ① 编译退出 0；② 目标定理 #print axioms ⊆ {propext, Classical.choice, Quot.sound}；
--   ③ 无 sorry。任何一条不满足 = 红，记 FAILURES 行（一次尝试一行，不删不覆盖）。
--
-- 自检方式（探针末尾放这两行，编译输出即审计）：
--   #print axioms <主定理名>
--   -- 变异测试：故意改坏一处，确认报红且指对位置，再改回来（没变红过的断言只是愿望）。

-- ══════════════ 骨架 ══════════════
import Mathlib
-- import <按需，先 grep 确认定义所在>

namespace ProbeTemplate

-- 你的定义 / 引理 / 主定理

-- theorem probe_main : <目标> := by
--   ...

-- #print axioms ProbeTemplate.probe_main

end ProbeTemplate
