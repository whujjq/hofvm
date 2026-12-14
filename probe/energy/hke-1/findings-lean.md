# hke-1 Lean 反例 findings（REFUTE 通道）

产物：`refute.lean`（6 条定理 + 5 条核向量验证，`lake env lean` **exit 0**，直接实测两次）、
公理审计：全部 `#print axioms` **仅 [propext, Classical.choice, Quot.sound]**；0 sorry/admit/自定义 axiom。
（`scripts/lean_verify.py check` 的 120s 内部超时在本机多代理并发下对任何文件都会触发——
trivial `import Mathlib` 实测 3m2s——属环境限制，非本文件；直接编译为权威门。）

**总判：refuted（P2 门死，在声明域内）**。数值红灯（probe.py g2：quad1-k3 nullity=3、
quad2-k3 =2、pent1-k3 =6，阈值 1）已升格为机器可查 Lean 反例。

## 1. 最小反例（ℚ 显式，hke_core.Patch 同构造）

单位方形四边形 k=3 单胞（12 DOF = 4 顶点 + 8 边矩，Λ = I）：rank(A)=9、nullity(A)=3。
除常数模 `constMode` 外，两个**纯边矩不可见数据模**（顶点分量全零）：

| 模 | 数据 | 验证 |
|---|---|---|
| `momMode1` | 底/顶边 m=2 边矩 = 1 | `quadA_mulVec_mom1`：A·d=0；`quadM_mulVec_mom1`：M·d=0 |
| `momMode2` | 右边 m=1 = −1、左边 m=1 = +1 | `quadA_mulVec_mom2`、`quadM_mulVec_mom2` |

E(d)=0 但 d≠0 ⇒ 数据坐标 Gram M_K 奇异（不是 ≻ 0）；装配 ker A ⊋ span{常数}。

## 2. 死点（P2，spec 字面主张）

- **`«hke-1_p2_false»`**：F3「全局核维数 = 1（ker A = 常数）」假——ker A ⊄ span{constMode}。
- **`«hke-1_p2_nullity_ge_three»`**：constMode/momMode1/momMode2 线性无关进核 ⇒ nullity ≥ 3
  （与 probe nullity=3 恰好一致）。
- **`«hke-1_p2_zeroMean_spd_false»`**：momMode1 顶点均值 = 0 ⇒「零均值/Dirichlet 商空间 SPD」救不回。
- **`«hke-1_p2_M_posDef_false»`**：§6.2「M_K ≻ 0（面坐标下严格正定）」假——∃ d ≠ 0, dᵀMd = 0。
- **`hke1_recon_invisible`**（死因结构化，与左逆选取无关）：任何 ℚ-线性重构
  (Fin 12 → ℚ) →ₗ (Fin 10 → ℚ)（quad k=3：12 数据槽 → dim P₃ = 10 系数）必有非零不可见模
  （rank–nullity）。spec §2 自己写「冗余，重构取最小范数左逆」+ §3「p_K 对数据线性」
  ⇒ §6.2 推演「E_K=0 ⇔ (δ,a,b̃)=0」对冗余数据恒不成立：定理 U（数据映射单射）是单向的，
  推不出重构单射。
- **`hke1_gram_vanish`**：不可见模 ⇒ 任何系数 Gram 二次型在该模上为 0（能量 Gram 奇异）。

## 3. 变异纪律（红灯能变绿）

- 绿对照（同文件内）：`quadA_mulVec_const`——常数模确实在核（F3 声称的那 1 维）✓。
- 绿子域（probe 实测）：三角形恒为方形数据系统——tri1/tri2-k3、tri1-k4 nullity=1、
  U-det |det|/area^14 恒定 1.203998e-04 散布 0 ⇒ 收窄声明域到「三角形网格 k≥3」反例即出域。
- Lean 变异：`refute_mutant.lean`（momMode1 槽 4 由 0 改 1，脱离核）⇒ **KILLED**：
  `quadA_mulVec_mom1` 编译报红（unsolved goals），`«hke-1_p2_false»` 等下游定理退化出 sorryAx；
  数据无关的结构引理（hke1_recon_invisible/hke1_gram_vanish）不受影响仍全净 —— 断言可红 ✓。

## 4. 门归属与可救

P1 不死（probe g1 干净态全绿、M1/M2 变异可红）；P3 不死（数据映射仍单射，
一致数据复现精确——定理 U 的成立方向）；P4 不涉。**P2 独死**，F3 是 spec §10 自列判死条款。

可救：① 收窄声明域到三角形 k≥3（候选全绿存活）；② 保一般多边形须把矩组裁成与 P₃/ℝ
同维的方形系统（或装配商掉 im-data 流形外的不可见模），并重证 unisolvency 与 P3 复现。
