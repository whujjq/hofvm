# Judge 机械验收收口：修复件三候选（divmatch-rt / hdg-schur / wg-stab）

> 裁决者/聚合者产出。对象 = 被 kill 的验证波 `wf_9d3cab7e7e5f`（7/9 终止，Judge 缺位）留下的
> 三个反例驱动修复件。只读磁盘证据 + 本人复跑 `lake env lean` 与数值 fact-check；
> 不改共享账本（docs/*、research/lean/proof_attempts.jsonl、REGISTRY），不 git commit。
> 裁决合同：`docs/energy-format-workflow.md` §6-7 + `reports/energy-workflow-audit-2026-12-14.md`
> 数学契约（z=G_h u、φ=∂E/∂z、r=∇_uE；P1 义务 = r=D_h^T F̂ 分解，链式法则不自动给出面通量分解）。
> 日期：2026-12-15（round-2 修复件收口）。

## 0. 总裁决

| 候选 | verdict | 一句话 |
|---|---|---|
| **divmatch-rt** | **pass** | 抽象代数内核（r=1 规范形）P1–P4 全绿、变异全杀红、Lean 复跑 exit 0 + 26 定理仅标准三公理、无实质 binder |
| **hdg-schur** | **refuted** | falsifiable #2（L²≥k+1）实测红：τ=(n̂·Λn̂)/|σ| 定标把 L² 斜率压到 ≤2 封顶（k=1 近 0）；spec 字面包络恒等式 Lean ¬P；P2「对称白送」实测非对称 5.3e-3；另 4 个未 discharge binder |
| **wg-stab** | **refuted** | P1 恒等式级两胞反号为假（refute.lean k=0 反例成立且在声明域内，本人独立复核推导）；数值 pass 为断言口径降格误报（W4 回归案例，见 §4） |

**共享失败根因（两死候选同点死）**：两者都把「F=∂E/∂u 自动整理成单值面通量、两胞反号」当免费
（hdg-schur 靠包络定理、wg-stab 靦凝聚结构），而契约要求 P1 是独立义务 r=D_h^T F̂
（单值面通量、恒等式级）——hdg-schur 的包络恒等式被证否、wg-stab 的恒等式级反号被证否；
数值断言又按各候选自选的弱口径（解上/字面）书写而报绿，Judge 缺位使自报 pass 未被拦截。

---

## 1. divmatch-rt —— verdict: **pass**

**适用域（声明）**：抽象代数内核 r=1 规范形（矩空间 Fin 2：面矩跳跃行 + 气泡行；W SPD、
连通网格、常数 Λ、精确积分为模型输入）。证据等级 **E2（离散定理）**。
**未覆盖义务（域外，进假设账本，不计入本探针）**：d 维 RT 单元理论（div RT_r=P_r、
∇P_{r+1}⊂RT_r，D 类）；M2 h 一致 λ₂ 界（禁 h 依赖常数洗白）；M1 多边形 / M3 变系数 / M4 求积 / M5 边界。

### 1.1 硬清单

| 项 | 结果 | 证据 |
|---|---|---|
| P1–P4 声明域内全绿 | ✅ | findings.csv：checks 42 行全绿（P1 sympy 精确 2×2 有理 + quad/tri；P2 ker=1+棋盘模被杀+λ_min⁺ 记账；P3 死因回归精确 ℚ=0、P2/P3 全族复现 ≤1.2e-10、r=1/r=2 末段斜率 2.000/3.000 ≥ 阈值；P4 参数 0 个 + 定标律残差 3.6e-15） |
| P1 死因判决回归（falsifiable #1） | ✅ | 复现缺陷精确 ℚ = 0（mimetic-flux 时恰 1/12），float 5.6e-15 |
| 变异实际运行且杀红（日志在） | ✅ | Lean：mutation1-sign.txt / mutation2-constant.txt（各 2 error，红在 sign_right 常数消费点 / p3_death_defect 本体，均已改回）；数值 findings.csv 16 条 mutation 全 red（M1 乘子降 P₀ 回 1/12 ✓、M2 非对称、M3 丢面、M4 两套面 DOF 反号 4.26、M5 删基函数、M6a/b 核、M7 隐藏参数） |
| 证据文件全部存在 | ✅ | spec.md、probe.py、probe.log、findings.csv、findings.md、probe.lean、lean-output.txt、mutation1-sign.txt、mutation2-constant.txt |
| lake env lean probe.lean exit 0 + #print axioms 仅标准三项 + 无 sorry/admit | ✅（本人复跑） | `probe/energy/_aggregate/logs/divmatch-rt-probe.lean.rerun.log`（exit 0；26 条 #print axioms 全 [propext, Classical.choice, Quot.sound]；grep 无 sorry/admit/axiom） |
| 无未 discharge 的 binder | ✅ | 定理假设仅 hW:W.PosDef（数据输入，构造可 discharge：W=Gram(Λ⁻¹)）、t.Connected、[Inhabited Cell]——模型输入，非缺件 binder；无 hDT/CellKernelConst/hibrid 类缺件假设（对比 hdg-schur/wg-stab） |

### 1.2 证据文件清单（磁盘）

`probe/energy/divmatch-rt/{spec.md, probe.py, probe.log, findings.csv, findings.md, probe.lean, lean-output.txt, mutation1-sign.txt, mutation2-constant.txt}`
复跑日志：`probe/energy/_aggregate/logs/divmatch-rt-probe.lean.rerun.log`、`rerun-summary.txt`

### 1.3 备注（降级触发条件，供主代理审计）

若裁决口径把「常数对 h 一致（λ₂ 均匀界）」计入 P2 义务域（它在 spec kernel 节被标 M2 binder），
则本候选降为 partial——本裁决按「声明适用域 = 探针自述的抽象代数内核，M2 明示不在探针内」
执行 pass，并把 M2 + d 维 RT 理论列入未覆盖义务/假设账本。binder 读法：hW/连通/非空是
模型输入（可由构造与网格类假设 discharge），与 hdg-schur 的 hDT/hstab/CellKernelConst/hexact
（缺件性质顶替）性质不同。

---

## 2. hdg-schur —— verdict: **refuted**

**判决依据（实测红灯 + Lean 反例，均在声明域内）：**
1. **falsifiable #2（制造解收敛阶 L² ≥ k+1）实测红**（本人复跑 `probe.py all`，
   `_aggregate/logs/hdg-schur-rerun/hdg-schur-probe-all.log` + `results.csv`）：
   L² 末段斜率 quad/k1 ≈ 0、k2 = 2.00、k3 = 2.00（tri 同）；能量范数 k3 ≈ 1.0（名义 3）。
   τ=|σ| 对照（rates-rescue）恢复 3.99 ⇒ **死因 = τ=(n̂·Λn̂)/|σ| ∼ Λ/h 几何定标本身损阶**
   （P4 的"量纲强制"定标恰是 P3-rates 杀手）。probe.py 自身判定 `p3rates: ok=False`。
2. **spec 字面包络恒等式 Lean ¬P**（refute.lean，A 类）：spec fluxRule 断言
   「由包络定理，∂Ê/∂λ_σ=∑τ(w_K−λ_σ)」；最小反例（1D 单胞影子 + n=m=1 结构 2×2）证
   `hdg-schur_p1_false` / `hdg-schur_p1_false_2x2`：块解非 E_K 驻值点（∇ₓE≠0），
   真梯度 −1/2 vs 字面 1/12（2×2 版真斜率 −1 vs +1）。spec 自带雾区 M2 预案
   「若对不上 ⇒ F=∂E/∂u 链条断」——已触发。
3. **P2「对称/半正定白送」实测死**：方案装配矩阵反对称残差 5.32e-3/5.34e-3（quad/tri），
   「白送」只在修正配对后的能量 Hessian=Schur 补成立（refute.lean 尾注 §6.3 限定）。
4. **变异一盏未杀红**：τ=0 变异预测「核膨胀/Schur 奇异」，实测核维数仍 1（probe 自记
   「预测被实测修正」）——变异纪律缺口，如实记录。

**尚活部分（salvage，随下一版）**：核心修复（精确变分凝聚 vs aug-cond 投影）verified——
死因判决回归 tri k=2 p=x² recon=3.3e-13（aug-cond 曾 9.5e-4，≥1e-6 判死）全绿；
P2 核=常数（τ 无关，三档 τ 核维数 1）；P4 参数清单空 + 变异可红。
**binder（未 discharge，独立封顶 partial）**：hDT（离散散度定理口径）、hstab（稳定项对消）、
CellKernelConst（单胞核）、hexact（次数包含+求积）——verdict-lean.json 已自认 status:binder。

### 2.1 硬清单

| 项 | 结果 | 证据 |
|---|---|---|
| P1–P4 声明域内全绿 | ❌ | P3-rates 红（L²≥k+1 未达）；P1 字面包络恒等式 ¬P；P2「对称白送」实测 5.3e-3 |
| 变异实际运行且杀红 | 部分 | Lean 变异 2/2 杀红（mutation1-schur-sign.txt / mutation2-antisym-const.txt）；数值 MUT-drop-order/div-mismatch/proj-trace 红 ✓，**τ=0 未杀红** ✗ |
| 证据文件全部存在 | ✅（但数值覆盖面缺） | spec.md、probe.py、results.csv、findings.md、probe.lean、lean-build.log、verdict-lean.json、mutation1/2、refute.lean 都在；但 wave 落盘的 results.csv 仅 p3r 一节（P1/P2/P4/p3rates 数值行缺）——本人复跑补齐事实，**不计为 wave 证据** |
| lake env lean probe.lean + refute.lean exit 0 + 公理审计 + 无 sorry | 见 §5 复跑表 | `_aggregate/logs/hdg-schur-{probe.lean,refute.lean}.rerun.log` |
| 无未 discharge binder | ❌ | hDT/hstab/CellKernelConst/hexact 4 个 |

### 2.2 证据文件清单 + 复跑日志

磁盘：`probe/energy/hdg-schur/{spec.md, probe.py, results.csv, findings.md, probe.lean, lean-build.log, verdict-lean.json, mutation1-schur-sign.txt, mutation2-antisym-const.txt, refute.lean}`
复跑：`_aggregate/logs/hdg-schur-probe.lean.rerun.log`、`_aggregate/logs/hdg-schur-refute.lean.rerun.log`、
`_aggregate/logs/hdg-schur-rerun/{probe.py,hdg-schur-probe-all.log,results.csv}`（数值 fact-check，copy 上跑，未动候选目录）。

### 2.3 唯一下一步

构造者按 refute.lean §6 修订并**升 spec 版本**（规格锁纪律：spec 变更使旧 verdict 失效）：
① fluxRule 配对 = 增广能量驻值系统（div 匹配方程补 ⟨τ(w−λ),v⟩ 面项）；
② τ 定标从一致性重推（罚权不得随 h 发散；τ=|σ| 对照已给恢复证据）；
③ 「对称白送」限定到能量 Hessian=Schur 补。改定义/算子 ⇒ 触发数学规格审查（AGENTS.md 规则 5/§8 上抛）。

---

## 3. wg-stab —— verdict: **refuted**（冲突裁决，见 §4）

### 3.1 硬清单

| 项 | 结果 | 证据 |
|---|---|---|
| P1–P4 声明域内全绿 | ❌ | P1 恒等式级两胞反号为假（refute.lean `wg-stab_p1_false`；k=1 见证 115/16 也在 findings.csv 报红） |
| 变异实际运行且杀红 | 部分 | 13 盏 mut：12 红（ρ=0 核膨胀 ×4、ρ→−ρ 负定 ×4、面 DOF 两套 575/504、删边界项 6.2e-1、M6b Gram 奇异、可调倍数）；**M6a-underint-1pt 未杀红**（Gauss 带宽掩盖，report 已诚实标注；断言应锚 2k 阶） |
| 证据文件全部存在 | ✅ | spec.md、probe.py、probe.log、findings.csv、report.md、probe.lean、lake-lean-output.txt、refute.lean、make_report.py |
| lake env lean probe.lean + refute.lean + 公理审计 | ❌ | probe.lean **红**：本人两次独立重跑均确定性失败（55 error + sorryAx，历史 lake-lean-output.txt EXIT=1 同款）；refute.lean exit 0 干净 |
| 无未 discharge binder | ❌ | hPD（胞块 PosDef）、hrigid（算子刚性）、hconst（常数复现）——hibrid/hconst 是离散算子层缺件性质（探针.lean 以 `Rigid`/`ConstReproduced` 假设形态入定理） |

### 3.2 证据文件清单 + 复跑日志

磁盘：`probe/energy/wg-stab/{spec.md, probe.py, probe.log, findings.csv, report.md, make_report.py, probe.lean, lake-lean-output.txt, refute.lean}`
复跑：`_aggregate/logs/wg-stab-probe.lean.rerun.log`、`_aggregate/logs/wg-stab-refute.lean.rerun.log`

---

## 4. 【必解冲突】wg-stab：数值 pass vs refute 反例 —— 裁决：以反例为准，refuted

**① 反例是否在声明适用域内：是。**
- k=0 ∈ 候选声明的 P_k 族（spec name：「P_k 胞 / P_k 面矩」，卖点「一般 k」，无 k≥1 限制）；
- 两胞单位正方形 patch = 最小 patch；m=p=1 抽象层是 mathSketch 补全自己声明的形式化层
  （「胞 DOF w_K∈R^m、面 DOF u_σ∈R……m,p=1 只是影子」）；
- Λ=I（常数正定）在域内；ρ 用候选自己的 P4 几何定标 ρ|σ|=n̂·Λn̂（refute 的 rhoLen 逐字实现）；
- 被证否命题 = P1 门的恒等式级两胞反号（工作流 §2 P1 红灯「F̂_K+F̂_L=0 机器精度」；
  数学契约 r=D_h^T F̂ 的单值面通量分解）。

**② 反例推导是否成立：成立（本人独立复核，非转述）。**
- k=0 弱梯度：|K|g=Σ(u_σ−c)N_σ，ΣN=0 ⇒ g 与 c 无关；凝聚 c*=面均值（FOC），
  `eK0_eq_min` 证实凝聚=精确变分最小（E(u,c)=E(u,c*)+2(c−c*)²）；
- 面通量 F̂=g·N_σ+ρ|σ|(u_σ−c*)（= spec fluxRule 逐字）；
- 手工展开 fluxSum 共享面 f3：F̂_K0+F̂_K1 = 4u₃−u₂−u₄−c*₀−c*₁（与 `fluxSum_eq` 一致）；
- 代入 u*=e₃：4−0−0−1/4−1/4 = **7/2 ≠ 0**（与 `fluxSum_uStar` 一致）；
- 绿灯正对照 uSol（x+y 面均值、u₃=3/2 面方程解）：6−3−1−2 = **0**，且 uSol 非常数
  （`uSol_nonconstant`）——反号确是「只在解上」，非恒等式。
- refute.lean 本身 `lake env lean` 复跑 exit 0、公理仅标准三项（§5）。

**③ 数值 probe 为什么误报绿：断言写错口径（降格），不是域外。**
- 数值 P1 红灯断言只写了**解上反号**（解上 F̂_K+F̂_L=0、非面局部项=0——都绿）；
  恒等式级见证（k=1 非解点 115/16）在 wave 落盘版被记为 **n.a. 旁记**而非红灯断言
  （git diff 可证：committed report.md 该行 =「（非 0 ⇒ 仅解上反号……候选第一死穴）| n.a.」），
  聚合判绿 ⇒ 自报 pass。k=0 孪生行（7/2）是反例后补的（工作树未提交修改，13:28–13:35）。
- 该候选 spec 早已自标 M1 第一死穴 + falsifiable 3「若要求恒等式 ⇒ 如实降级 P1」——
  候选诚实，问题在**数值断言层把合同口径降成了自选口径**且无 Judge 收口。

**W4 回归案例结论（写清）**：本样本 = W4「pass 可自报」缺陷的完整活标本——
(a) schema 只有布尔自报字段时，候选把弱口径断言写绿即得 pass；
(b) 修复后的 Judge 机械验收硬清单（P1–P4 按合同口径域内全绿 + 恒等式级断言必须是红灯行 + 变异杀红 + Lean 审计 + binder 封顶）会在**断言口径比对**一格当场拦截；
(c) 回归用例固化：`assert 任何 P1 声明绿的候选，其 findings 必须含「恒等式级反号」红灯行或显式域界，否则判 partial/refuted`——wg-stab 的 findings.csv（含 7/2 red 行）+ refute.lean 即回归夹具；四态路由 W2 同时被验证：refuted 只因「具体可复现红灯 + Lean 反例」，未走"非绿即证反"。

---

## 5. 复跑记录（本人执行，logs 均在 `probe/energy/_aggregate/logs/`）

| 文件 | 命令 | exit | #print axioms | sorry/admit | 日志 |
|---|---|---|---|---|---|
| divmatch-rt/probe.lean | lake env lean | **0** | 26/26 仅 [propext, Classical.choice, Quot.sound] | 无 | `_aggregate/logs/divmatch-rt-probe.lean.rerun.log` |
| hdg-schur/refute.lean | lake env lean | **0** | 9/9 仅标准三项 | 无 | `_aggregate/logs/hdg-schur-refute.lean.rerun.log` |
| wg-stab/refute.lean | lake env lean | **0** | 4/4 仅标准三项 | 无 | `_aggregate/logs/wg-stab-refute.lean.rerun.log` |
| hdg-schur/probe.lean | lake env lean | **0** | 21/21 仅标准三项 | 无 | `_aggregate/logs/hdg-schur-probe.lean.rerun.log` |
| wg-stab/probe.lean | lake env lean | **非 0（红）** | 无有效审计输出 | error-recovery 生 sorry（历史全量跑 22/25 带 sorryAx、EXIT=1） | `_aggregate/logs/wg-stab-probe.lean.rerun.log` |

汇总：`_aggregate/logs/rerun-summary.txt`。注：单文件 elaboration 重（Mathlib 导入 + 重证明，约 30–40 分钟/文件），
第一轮顺序批次 2400s 超时（与原波 lake gate 超时同款根因：**旧脚本对重文件用无条件 gate 且超时预算过小**），
改为分文件大预算复跑。

**wg-stab/probe.lean 复跑定案**：确定性失败（历史 `lake-lean-output.txt` 与本次独立重跑同款错误）：
55 error（`def eK`/`E` 缺 `noncomputable`（依赖 Real.instInv）、`bform` 的 u w v z 未标型 binder、
70:9 等处 `*ᵥ` token elaboration 报 `subscriptTerm` 未实现、后续级联 Invalid field/unsolved goals），
error-recovery 产生 sorry ⇒ 公理审计带 sorryAx。wave 遗留的是**未修完的红稿**（lean:wg-stab gate 超时时
从未绿过），非环境偶发。refute.lean 却 exit 0 干净——证反件完整，主证明件红。

## 6. 账本行（供主代理合并入 docs/numerical-experiments.md；格式：实验|配方|关键指标|与断言比较|红/绿|排除什么）

```
修复件收口-2026-12-15 | divmatch-rt（div 匹配 RT 互补能量，乘子 P_r + 硬约束 (div q,χ)=(f,χ)）| 死因回归缺陷=0（mimetic-flux=1/12）；P2 ker=1；复现 r=1/r=2 末段斜率 2.000/3.000；Lean 26 定理三公理 | 与 P1–P4 断言比较全绿（域=抽象代数内核 r=1） | 绿 | 排除「乘子坍塌不可修」：div 匹配使 1/12 缺陷精确归零；排除 W 非对称/丢面/双面 DOF/删基函数等 16 条变异
修复件收口-2026-12-15 | hdg-schur（HDG 面迹能量 + 精确 Schur 凝聚，τ=(n̂·Λn̂)/|σ|）| 死因回归 recon=3.3e-13（绿）；L² 斜率 k1≈0/k2=2.00/k3=2.00（名义 k+1）；Schur 反对称残差 5.3e-3；包络恒等式 Lean ¬P | falsifiable #2 阈值 L²≥k+1 | 红 | 排除「投影死因未修」（凝聚修复成立）；但排除「精确凝聚即可活」：τ 几何定标损阶 + 字面包络配对错是独立死因；τ=|σ| 对照恢复 3.99 定位死因为 τ 尺度
修复件收口-2026-12-15 | wg-stab（WG 弱梯度能量 + 几何定标凸稳定项填核）| 恒等式级反号 k=0 反例 F̂_K+F̂_L=7/2（u=e₃）；解上反号=0（uSol）；k=1 见证 115/16；填核 ρ>0 核=1 / ρ=0 核膨胀 41–97 | P1 恒等式级断言「≡0」 | 红 | 排除「稳定项填核机制」（P2 填核判决全绿、变异可红）；排除「解上反号=守恒恒等式」——两胞反号恒等式级为假，P1 按 M1/falsifiable 3 降级判死
```

## 7. proof_attempts 聚合行（JSONL 文本，供主代理单点追加 research/lean/proof_attempts.jsonl；勿由子代理直写）

见 `probe/energy/_aggregate/proof_attempts.rows.jsonl`（4 行）。

## 8. 裁决纪律自检

- 只写 `probe/energy/_aggregate/**`（judge-repair-trio.md、verdicts.json、proof_attempts.rows.jsonl、logs/、hdg-schur-rerun/ copy）；候选目录零改动（hdg-schur 数值复跑在 _aggregate 的 copy 上执行，results.csv/findings.md 未回写）。
- 未改 docs/*、research/lean/*、REGISTRY；未 git commit。
- 所有「复跑」结论以 `probe/energy/_aggregate/logs/` 落盘日志为准，不认转述。
