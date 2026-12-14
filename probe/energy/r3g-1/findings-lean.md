# r3g-1 Lean 形式化 —— 阶段状态（验证循环被上报时点截断）

## 状态：partial（P1–P4 全文已成文，编译验证未完成）

- 目标文件：`probe/energy/r3g-1/probe.lean`（P1–P4 全文 52 定理，0 sorry/admit/自定义 axiom）。
- 数学论证先行：`probe/energy/r3g-1/mathSketch.md`（规则 1 全文，含 P1 梯度恒等式推导、
  P2 核链、P3 复现、P4 缩放/梯度唯一、binder 账本、变异计划）。
- 构建：`probe/energy/r3g-1/lean-build.log` —— 首轮 `lake env lean` 仍在 elaboration
  （Mathlib import 约 2 分钟/轮），exit code 未取得 ⇒ **任何定理不得报 proved**（hke-1 同款教训）。

## 自审已知问题（待第 2 轮修复，与编译报错合并处理）

1. `p4_ker_scale`：缺 `hlam : lam ≠ 0` 假设（lam=0 时命题假）；`rintro ⟨h1,h2⟩` 不能分解
   配对等式 —— 改 `Prod.ext_iff` + 逐点 `mul_eq_zero`。
2. `p2_kerA_meanzero_zero`：`exact husum.symm` 方向错（应 `exact husum`）。
3. `p3_repro_mod_const_periodic`：choice witness 与 `K0` 需语法同一（`set` 引入）才能让
   `linarith` 认原子。

## 命名与口径核对

- 定理命名/陈述全部契约口径（z/G_h/φ/r/D_h）：`p1_z_eq_Gh_mulVec`、`p1_Gh_eq_Dh`、
  `p1_phi_face`、`p1_r_eq_DhT_fhat`、`p1_r_eq_GhT_phi`；无「F=∂E/∂u」表述。
- P1 核心 `p1_r_eq_DhT_fhat`：r 以**中心差分**定义（非 DᵀF̂ 定义）⇒ incidence 分解是定理；
  两端反号 `p1_two_end_antisym`、边界面单侧 `p1_boundary_one_sided`/`p1b_boundary_single_face_cell`、
  全局平衡 `p1_global_balance`（1ᵀr = Σ_∂R_σ）齐备。
- P2：`p2_kerA_eq_kerG`（hWpd binder）→ `p2_kerG_const`（hnb+hconn）→ `p2_kerA_const`
  （ker A_h = ker G_h = 常数）；Dirichlet SPD `p2_spd_dirichlet`（hdircov）；
  零均值商空间 `p2_kerA_meanzero_zero`。均匀稳定证书 not-run（D 类缺口，如实标注）。
- P3：复现定理两个（Dirichlet 唯一 / 周期模常数），hP3b（P3b 行精确）为显式 binder，
  条件定理如实上报。
- P4：缩放不变族 + `p4_grad_unique`（梯度唯一钉死 r，无自由倍数）。

## 变异计划（未执行——待主编译绿后跑）

M½：E 显示公式常数 ½ → ⅓（`scripts/lean_verify.py mutate`）⇒ `p1_grad_polar` 与
`p1_r_eq_DhT_fhat` 必须变红（½ 是梯度恒等式 s 系数与中心差分归一的唯一自由常数）。
