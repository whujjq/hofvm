# HOFVM 数值实验账本（P2-SIPG 红灯断言）

> 本账本还收录能量格式新主线的独立验证条目；各候选严格注明适用域与证据等级。

> 目的：给 Lean 形式化的 SIPG 格式一个**能变红变绿的数值红灯断言**——证明被形式化的格式确实按声称的阶收敛。
> 脚本：`py/sipg_p2_experiment.py`。运行：Mac 冒烟调试 + Windows 正式全量（torch-gpu python）。
> 判定纪律：每条断言硬 `assert`，红了报错不掩盖；阶与范数是判据（场级标量→可下结论），图只辅助。

## 红灯断言结果（Mac 冒烟 + Windows 正式全量，双平台一致全绿）

> Windows（torch-gpu python，ssh 前台 `-u`）与 Mac 冒烟**逐位一致**：同一收敛表、同阶；仅重现残差浮点末位差（1.11e-16 / 2.22e-16）。

| # | 断言 | 对应 Lean 定理 | 指标 | 判据 | 结果 |
|---|---|---|---|---|---|
| A1 | 二次重现 | `reconstruct_exact_quadratic` | max\|u_h−u\| | <1e-10 | **1.11e-16** 🟢 |
| A2 | 矩阵对称 | `sipgA_symm` | \|A−Aᵀ\|_max | <1e-10 | **1.78e-15** 🟢 |
| A3 | 正定/强制 | `sipgA_coercivity_reduction` | λ_min | >0 | **6.4e-3>0** 🟢 |
| A4 | 局部守恒 | `faceFlux_conservation` | max\|ΣF̂−∫f\| | <1e-8 | **4.34e-14** 🟢 |
| A5 | L² 阶=3 | Lax（p=2） | 最细段斜率 | ≥2.7 | **3.00** 🟢 |
| A6 | H¹ 阶=2 | Lax（p=2） | 最细段斜率 | ≥1.7 | **2.00** 🟢 |
| A5' | 各向异性 | — | L² 阶 | ≥2.7 | **3.00** 🟢 |
| A5'' | 扰动网格 | — | L² 阶 | ≥2.5 | **3.32** 🟢 |

收敛数据（各向同性 Λ=I，η=20，sin·sin 制造解）：

| n | h | L2 | H1 | L2 阶 | H1 阶 |
|---|---|---|---|---|---|
| 8 | 1.25e-1 | 3.07e-4 | 2.93e-2 | — | — |
| 16 | 6.25e-2 | 3.85e-5 | 7.41e-3 | 2.99 | 1.98 |
| 32 | 3.12e-2 | 4.84e-6 | 1.86e-3 | 2.99 | 1.99 |
| 64 | 1.56e-2 | 6.08e-7 | 4.65e-4 | 2.99 | 2.00 |
| 128 | 7.81e-3 | 7.61e-8 | 1.16e-4 | 3.00 | 2.00 |

## 账本行

| 实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| A1 重现 | 二次场插值 | 1.11e-16 | <1e-10 | 绿 | 排除"重构不精确" |
| A2 对称 | 装配矩阵 | 1.78e-15 | <1e-10 | 绿 | 排除"通量/双线性型不对称" |
| A3 正定 | eigvalsh | λ_min=6.4e-3 | >0 | 绿 | 排除"伪模态/奇异"（η=20 时） |
| A4 守恒 | 逐单元通量平衡 | 4.34e-14 | <1e-8 | 绿 | 排除"跨面不守恒" |
| A5 L² | 5 层细化 | 3.00 | ≥2.7 | 绿 | 排除"阶不足 3" |
| A6 H¹ | 5 层细化 | 2.00 | ≥1.7 | 绿 | 排除"H¹ 不收敛" |

## 调试中抓到的真实 bug（红灯断言正确变红 → 定位）

> 这是数值实验的价值：断言变红 → 找到实现 bug，而非掩盖。**三个 bug 都在实现/检查层，格式数学本身正确。**

| # | 症状（红灯） | 根因 | 修法 |
|---|---|---|---|
| 1 | L² 卡 0.35 不收敛 | **梯度变换矩阵错**：行向量梯度应 `∇_ξ φ̂·J^{-1}`，我乘了 `J^{-T}`；非对称 Jacobian（直角三角）下二者不同 | `tri_geom` 用 `inv(J)` 而非 `inv(J).T` |
| 2 | 线性重现 9e-3（非精确） | **边定向不匹配**：共享边在两单元反向，局部参数 `t` 使跳跃 `[u]` 在不同物理点取值 | 改用**物理点 + 重心坐标**求基（定向鲁棒） |
| 3 | 各向异性最细层掉阶 | **罚参数欠罚**：固定标量 η=20 对大 Λ（谱范数~11）欠罚 → 最细层失稳 | 罚项按 Λ 谱范数缩放 `η·σ_max(Λ)/h` |
| 4 | 守恒残差 0.53/0.13 | **检查代码法向 + 边界梯度**：K=B 侧外法向符号错、边界 `{{Λ∇u}}` 应单侧全梯度非减半 | 修 `conservation_test` |

**发现沉淀（对 Lean 形式化的输入）**：
- 罚参数必须随扩散张量缩放（`η·σ_max(Λ)/h`）才对各向异性鲁棒——这直接关系 `sipgA_coercivity_reduction` 里 `η₀` 的下界与 `hgrad_ctrl` 常数。
- 梯度变换 `J^{-1}`（行向量）是符号正确性的关键，Lean 的 `nstar`/`gradP` 定义已无此问题（用 `rot90`/显式分量）。

## 结论

**P2-SIPG 格式数值验证通过（双平台一致）**：二次重现机器精度、守恒机器精度、对称正定、L² 三阶、H¹ 二阶、各向异性/扰动网格鲁棒。
这证明 Lean 形式化的**格式设计确实工作**（不是纸面自洽但数值不收敛）。收敛阶 3 (L²) 与 Lean `sipg_lax_convergence`（p=2 → L² p+1=3）一致。

---

## 路线 A 同型实验（2026-12-05，py/cim_fvm/，规格 docs/archive/numerical-scheme-spec.md）

| 实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| S2 红灯 A1-A4 | quad/tri/kerhaw × Λ=I,diag(1,10),rot-aniso，非调和二次场 | A1≤3.3e-14、A2=0、A3≤7e-13、smin≥1.2e-2 | <1e-9 / 1e-12 / 1e-10 / 1e-10 | 绿 | 格式代数自洽；非调和场才测得出平均保持项 |
| M1-M4 全矩阵 | Windows ssh win，n=8..128，M1:4网格×P1/P2×u1/u2；M2:4Λ×4η0；M3:16配置；M4:带宽 | 进行中（exp.log） | A5 斜率≥1.85 | 待判 | — |

| M1 收敛阶（v2）⚠️ **P1 行诊断修复前，不作结论**（Hessian 未清零，L0.1 修复后重跑为准） | Windows，4 网格族 × P1/P2 × u1/u2，n=8..128 | L2 渐近阶 1.95–2.54（finest pair 64→128）；梯度误差同阶；u2 在结构网格超收敛 ~2.4 | A5 断言 ≥1.85 | 绿（行内数字仅存档，已被 L0.1 重跑取代——见下行 L0.1 消融重跑） | 路线 A 格式在四族网格上 L² 二阶成立 |
| M2 各向异性/罚参数（v2） | Λ∈{I,diag(1,10),diag(1,100),rot10} × η0∈{1,4,10,40} | 全配置稳定二阶（1.87–2.00）；η0=1 误差常数最小，η0=40 大一个量级但不失阶；rot10（f 修复后）1.90–1.98 | 斜率≥1.85 | 绿 | 罚缩放 σmax(Λ)/h 对旋转各向异性鲁棒 |
| M3 守恒残差（v2） | 16 配置 n=128 | A2 面反对称=0（结构精确抵消）；~~A3 全局守恒~~ **实为局部方程残差** 9e-14..2.6e-11（⚠️ 2026-12-06 误标更正：此列是 max\|Au−b\|，全局质量残差当时未记录） | <1e-10 | 绿（指标名已更正） | 单值通量逐胞平衡成立；全局质量待 L0.2 重记 |
| M4 紧致/稀疏（v2） | quad/tri × n=8..128 | nnz/row 饱和：quad ≤20.9、tri ≤24.7（不随 n 增长）；bw=O(n) 为编号假象 | 与 h 无关 | 绿 | stencil 1 圈紧致性数值证实 |

**A5 判定**：绿（全族渐近 L2 斜率 ≥1.95，最低单点 1.87 为 η0=1 预渐近尾段）。数据归档：CSV 回收至 /tmp/cim_results/（m1-m4），论文表格由脚本生成（paper/tables/）。

| L0.1 消融重跑 | Windows 全矩阵 M1，P1(H=0)/P2(H≠H) × 4 网格 × u1/u2 × n=8..128（诊断统一走 Scheme.recover） | **Hessian 贡献 = 梯度阶 1→2**：grad rate P1 1.00–1.22 vs P2 1.95–2.57；**L2 阶两者皆 ~2**（P1 1.95–2.33 vs P2 1.95–2.42），常数 P2 略优 | 红灯 A6b（诊断==H=0 截断参考）变异 KILLED；A6（P1/P2 梯度比>100）抓**消融空转**、变异 KILLED（⚠️ A6 对截断 bug 恒真无判别力，证据不得互混——见 FAILURES「A6 断言无区分度」两条） | 绿 | 「Hessian 带来 L2 高阶」旧说法**不成立**——L2 二阶来自线性 Taylor 本身；Hessian 的真实贡献是梯度精度 O(h)→O(h²)。旧 P1 消融数据作废 |
| L0.2 双指标 | M3 全 16 配置 n=128，local=max\|Au−b\| 与 global-mass=\|Σ(Au−b)\| 分列 | local 9e-14..2.6e-11；global-mass 1.7e-12..3.1e-10（比 local 大 1–2 个量级，求和累积效应） | 红灯 A3/A3g 各自独立验收 | 绿 | 两指标确为不同量；旧「全局守恒」误标已更正（规格 A3l/A3g、论文、账本三处） |

**L0.1 判读摘要**（详表见 experiments/ 归档）：P1/P2 的 L2_recon 渐近速率几乎重合（线性重构的 Taylor 误差即 O(h²)），差异集中在 H1_broken——P1 恒 ~1.0（缺 Hessian 时梯度只有 O(h)），P2 稳定 ~2.0+。故「内部矩（Hessian）带来高阶」的准确表述是：**梯度阶从 1 提到 2**；L2 高阶并非 Hessian 独有贡献。

| L0.3 罚参数裁决 | M5 单变量 min↔max（u1、Λ=I、η0=10、P2 全冻结），4 网格 × n=8..128 | 等距网格 min≡max（hK=hL）；非均匀 max 常数持平或更优（err(min)/err(max)=1.000/1.000/1.146/1.005）；速率 1.95–2.00 无差；local/gmax 残差同量级 | 裁决：**统一 h_σ=max(h_K,h_L)** | 绿 | min 的强罚在本轮无收益；若 L1.5 强制性证明要求 h_min，再单变量切回（留开关 h_sigma_mode） |

| L0.4 证据归档 | experiments/results-l0/（m1–m5 全量 CSV，按键去重 0 冗余）+ REPRO.md 复现链 | 复现验证：make_tables.py 从归档重生成表格 **diff 逐字节一致**；paper/main.pdf 5 页含新表（M1 消融/M3 双指标/M5 裁决）；红灯套件全绿 | 契约两条款齐 | 绿 | results-v2 已标『诊断修复前不作结论』；P2-DG/SIPG 与路线 A 目录分离标注；PS5.1 `-Filter`+正斜杠坑与 Compress-Archive 锁坑记入 REPRO.md |

| L1.5 算子诊断 | quad/tri n=4,8,16，P2、Λ=I、η0=10；真实 A 的 SVD + 制造解截断残差 | 非正规缺陷 0.026–0.089；σ_min quad 2.175→0.5016→0.0920、tri 1.028→0.2141→0.04297；err/res quad 0.124→1.102→7.093、tri 0.174→1.320→4.170 | 仅诊断，不设虚假绿灯 | 黄 | 非零非正规缺陷证实不能默认 SPD；残差下降不等于一致稳定，需从 A⁻¹ 估计稳定性 |

## 能量格式 cell-moment 基线（2026-12-14）

规格与完整证据：`research/energy/candidates/cm-sipg-p1/`；spec SHA-256=`2ea6702633ed571339e15ee2118cb022b9f01966269b0ee64531bfd7f14ae9d1`。该候选是已知 SIPG(P₁) 的矩坐标表达，不主张新颖。

| 实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| E0 patch 结构 | 周期 2×2 Cartesian，12 DOF，精确有理组装 | 对称；rank=11；常数核维数 1；均值零主子块 11 个正 LDL pivot（最小 273/544）；cell mean residual=面通量散度；翻转面定向不变 | 全部精确恒等 | 绿 | 排除该 patch 上的额外零模、非对称、通量方向依赖 |
| E1 收敛趋势 | 周期 u=sin(2πx)sin(2πy)，n=4,6,8,10,12,16,20，penalty=4 | L² error 0.1927→0.01627；观测阶 1.15→1.87 | 预期 P₁ 二阶；仅小网格数值趋势 | 黄（E1） | 支持指定网格族上的二阶趋势，不证明渐近定理 |
| E0 变异 | penalty 4→0 | patch 精确断言失败 | 必须见红 | KILLED | 断言能检出稳定项移除后的退化 |

| Gemini 工程与深化诊断 | run_point 默认 max；P2 基按 hK 尺度化；负范数/对称主部诊断 n=4,8,16 | Kershaw n=128 smin_rel 1.19e-8→2.108e-4（约 1.77e4 倍）；err/dual quad 0.065→0.128→0.198、tri 0.060→0.137→0.186；tri n=16 对称主部最小特征值 −1.097e-3 | 红灯全绿；不再以 err/res L2 单独判稳定 | 黄（负特征值警示） | 负范数比 err/dual 目前 O(1)，但对称主部不强制，后续走 inf-sup/扰动控制而非标准 SPD 强制性 |

| Neumann/inf-sup 路线裁决 | η0=1,4,10,40 × quad/tri × n=4,8,16,32；计算 ρ=‖S⁻¹(A-S)‖ | 仅 quad/η4/n4 ρ=0.565<1；其余 ρ>1，且随 h 增大（quad η4：0.565→1.790→3.431→5.613）；err/dual 多维持 O(1)（约 0.04–0.38） | Neumann 通用路线判红；inf-sup 保留 | 红（Neumann 适用域）/绿（对偶比值提示） | 不能强行用“对称主部+小扰动”证稳定；新增 InfSupStability 作为严格替代路径，但 witness 与一致性仍待构造 |

| 尺度化 P2 一致性交叉检查 | 主实现 M1 levels 8,16,32，48 点逐键对旧 results-l0/m1.csv；fvm_lab `test_p2_scaled_matches_unscaled` 同步通过 | 最大相对误差 7.84e-10（三范数全部）；Kershaw smin_rel n=8/16/32 = 1.78e-2/7.40e-3/2.67e-3，n=128 = 2.108e-4 | 坐标变换而非格式改变，判绿 | 绿 | 尺度化只改善条件数，收敛数据不变；全矩阵重跑列入后续工程 |

| 尺度化 M1 全矩阵 | Windows 全 80 点 n=8,16,32,64,128（cim_scaled_m1_full），与旧 results-l0 逐键比对 | 全 80 点最大相对差 3.54e-7；smin_rel Kershaw n=128 = 2.108e-4；A2=0，局部/全局残差保持机器精度 | 坐标变换与格式同型，判绿 | 绿 | 尺度化全矩阵与旧 P2 结果一致；M2–M5 同代码补齐中 |

| 尺度化 M2–M5 全矩阵 | Windows 同 outdir 顺序完成 m2/m3/m4/m5，回收 results-l1/m1–m5 全量 CSV | M2 与旧值最大相对差 1.51e-8；M3 双指标保持 local 9e-14..2.6e-11、global 1.7e-12..3.1e-10；M4 nnz/row 饱和 quad 20.9/tri 24.7；M5 min/max 裁决数据一致 | 表格由 results-l1 全量重生成 | 绿 | 全部论文表格与尺度化主实现同源，证据链闭合 |

<!-- 实验完成后在此追加行，不改写历史行 -->

## P4 收敛阶诊断收尾（2026-12-09，py/cim_fvm/ P4，探针归档 experiments/results-highorder/probes/）

> 背景：P4（degree="P4"）quad/u1/Λ=I 实测 ~3.6 阶（m7，η0=10），低于理论 4。前轮（probe_p4d/e/f）
> 定位两发现，本轮（probe_p4e2/g）复测收尾。配置冻结：u1、Λ=I、P4、L2avg=‖u−ū‖_{ℓ²_h}、
> n=8/16/32（quad 末段另有 n=64）；Mac 本机，恢复预计算 ≈0.05 s/胞（quad n=32 单例 ≈60 s，
> tri n=32 ≈110 s），故 tri/kerhaw 未加 n=64（单例预计 >8 分钟，超「<3 分钟」门槛）。

| 实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| P4-η0 扫描（前轮，probe_p4d/f） | quad u1 Λ=I P4，η0∈{1,2,5,10}，n=8/16/32 + η0=1/2/5 加 n=64 | 32→64 L2 rate：η0=1→4.77、2→3.84、5→3.56、10→3.60（m7）；η0=1 的 n=8/16/32 rates 3.64/4.68 | 红灯「P4 末段 rate ≥3.8」 | 绿（η0=1）/红（η0≥2） | 欠阶主因是罚参数 η0 伪影，不是格式阶数不够 |
| P4-rec 分解（前轮，probe_p4e，η0=10） | quad u1 Λ=I P4 η0=10，逐面残差分解 + 恢复矩误差（精确平均恢复隔离求解误差） | flux_int/bnd、pen_int/bnd、jump 全 4.36–5.28 阶干净；rec1 2.93→3.76、rec2 2.10→2.87、rec3 2.36→2.40、rec4 1.03→0.84 | —（诊断，无断言） | 黄 | 残差侧瓶颈是恢复矩分量（rec3/rec4 严重） |
| P4-rec 分解 η0=1 复测（本轮，probe_p4e2） | 同上口径，η0∈{1,10} 对照，另加 recS（用解出的 u 恢复） | rec1–4 与 η0=10 **逐位相同**（恢复算子 η 无关，代码可证）；pen 项恰 ÷10（8.756e-3 vs 8.756e-2）；recS(η0=1) rates：recS1 3.67/3.89、recS2 2.61/2.92、recS3 2.46/2.61、recS4 1.01/0.72 仍欠阶；recS(η0=10) 更差（recS3 0.05/1.26、recS4 −0.29/0.27） | —（诊断） | 黄 | 「rec 欠阶是 η0 伪影」**排除**：恢复精度欠阶是本征的、与 η0 无关；但 L² 解欠阶确由 η 放大项驱动（η0=1 稀释 ÷10 后解阶恢复 4.68/4.77） |
| P4 网格族交叉（本轮，probe_p4g） | tri、kershaw × η0∈{1,2,10} × n=8/16/32，其余冻结 | 末段 16→32 L2 rate：tri 4.55/3.66/3.62、kershaw 4.34/3.71/3.50（η0=1/2/10）；resid 全程 4.31–4.99；smin(A) 全正（η0=1 最低 tri 9.6e-3、kershaw 1.1e-2） | 红灯「末段 ≥3.8」：η0=1 两族绿，η0=2/10 全红 | 绿（η0=1）/红（η0≥2） | η0=1 恢复阶不是 quad 特有；tri/kerhaw 同样成立 |

**红灯断言「P4 末段 L2 rate ≥ 3.8」达成情况（如实）**：η0=1 下 quad（32→64，4.77）、tri（16→32，4.55）、
kershaw（16→32，4.34）**全绿**；η0=2/10 在 tri/kerhaw **全红**（3.50–3.71），quad η0=10（32→64，3.60）红。
口径注意：tri/kerhaw 末段为 16→32（n=64 超时门槛未加），与 quad 的 32→64 不同段。

**判读（三级：场级标量）**：欠阶 = η0 伪影（主因）+ 恢复矩精度不足（本征，rec3/rec4 最大范数仅 ~2.4/~1 阶）。
η0=1 时 η 加权罚项 ÷10，恢复跳/矩误差不再主导解误差 → 解阶恢复 4.3–4.7。恢复欠阶本身不阻断解的四阶
（通量只用面平均梯度，高阶矩误差面平均抵消），但它是 η0≥2 时被罚项放大的误差源；大 η0 还污染解的
恢复输入（recS(η0=10) 几乎不收敛）。

**复现**（探针已归档 `experiments/results-highorder/probes/`，脚本 stdout 即输出，*.out 为归档）：

```bash
cd py && ~/miniconda3/envs/py312/bin/python ../experiments/results-highorder/probes/probe_p4e2.py   # η0∈{1,10} rec 分解 + recS
cd py && ~/miniconda3/envs/py312/bin/python ../experiments/results-highorder/probes/probe_p4g.py tri      # tri 交叉
cd py && ~/miniconda3/envs/py312/bin/python ../experiments/results-highorder/probes/probe_p4g.py kershaw  # kershaw 交叉
# 前轮：probe_p4d.py（η0 扫描）/ probe_p4e.py（η0=10 分解）/ probe_p4f.py（η0=1 加 n=64 + P3 对照）
```


## energy-format 工作流 round 1（2026-12-14，wf_c1d6b666f566：构造→双验证→证反→裁决）

> 三候选（ring-hi1/aug-cond/mimetic-flux）全部证伪，各固化 Lean 反例定理。账本行如下（Judge 产出，磁盘证据复核）。

ring-hi1-正式-P1|底层能量(≡劈分网格P2 FEM)，sympy 2胞23dof精确+quad n=4/tri n=3|残差系数 0/529；max|F−D^TKδ|=7.1e-15/2.1e-14；|F̂a+F̂b|≤3.1e-14；asym(K)=1.1e-16|≤1e-12|green|排除「面局部链式法则可能不成立」：F=D^TKδ 恒等+单值面通量机器精度，控制组骨架有效
ring-hi1-正式-P2|quad/tri n=2..32 装配矩阵谱+顶点/胞棋盘/中点/随机模搜索|kern=1（常数模能量比≤1.2e-17）、minRay≥8.39e-2 无零模；λ2=6.35e-2→1.18e-3 拟合 h^{+1.919}|核=1 绿；「λ_min~h^{-2}」反向|red|排除零模/棋盘风险；「λ_min≥c·h^{-2}」证伪（h^{-2} 只在 λ_max 端，广义(H,M)特征值 h 一致），归一化口径待重述（雾区 E3）
ring-hi1-正式-P3-复现|二次场 U=1+2x−3y+0.5x²+5xy−2y²，quad/tri/五边形|复现残差≤2.9e-14，但 ∂uK/∂bK=1.1e-16/1.2e-16/−1.1e-16≡0（解析 ∫_T N_corner=2|T|/6−|T|/3=0）|∂uK/∂bK=0 ⇒ spec §8.2 该胞族死|red|排除「FV 桥可用」：b_K 不可经均值约束反解，对一切环劈分胞族（quad/tri/kerhaw）恒成立
ring-hi1-正式-P3-阶|u1=sin(πx)sin(πy)、Λ=diag(2,1)、精确荷载、n=8..64|quad 末段 2.999（三点拟合 2.998）；tri 2.998（2.996）|≥2.85|green|底层能量三阶成立，控制组价值确认（变异 M2 末段 2.000、M4 0.339 先见红）
ring-hi1-正式-P4|参数审计|PARAMS={}（仅几何 S_T/|T|/x_T 与 Λ）|空|green|排除「参数审计是形式」：M6 注入罚参数见红
ring-hi1-变异 M1-M6|取向反号/均值捷径/破对称/权重不一致/丢κ/注入罚参数|M1:|F−D^TKδ|=1.02e+01；M2:复现 4.69e-02·阶 2.000；M3:asym(K)=0.6；M4:复现 2.60e-01·阶 0.339；M5:kern_dim=105 中点模零能；M6:PARAMS 非空|各触发对应红灯阈值|red(变异全部先见红)|排除「断言是愿望」：取向/对称/核/均值/权重/参数六条断言均可红
aug-cond-正式-P1|sympy 有理两胞片（等/非等面积），δp≡1|机制 F̂=−λσ/|σ| 两胞反号=精确0、胞平衡=精确0；字面 F̂=−λσ/|K| 非等面积=−2/3|≤1e-12|字面red/机制green|排除「共享变量没进链式法则」（机制无损）；红在 spec §2 通量定标一行，应改 −λσ/|σ|（(I) 式 λ0=−Σλσ 同步）
aug-cond-正式-P2|quad/tri n=3 全能量 Hessian 谱+棋盘/胞常数错位探针|核维数恰=1（|H·1|≤2.2e-16）、λ2/λmax≈6-8e-3、minRQ=7.25/8.28>0|核恰=1|green|排除棋盘模/胞常数错位模；丢均值变异核=10/19 见红，「无罚、核恰常数」主张成立
aug-cond-正式-P3-复现|P_2/Q_2 基逐场，重构+全局解双读法|tri max 9.51e-4（x²−y²）/3.13e-2、quad 3.99e-3（x²y²）；仅线性+调和子空间（x²+y²）机器精度|>1e-9|red|排除 spec §6「p|_K 是最小元」：p=x² 反例 cross=1/9（KKT 显式解与手算逐位互验），可复现子空间=EL 兼容（tri span{1,x,y,x²+y²}）
aug-cond-正式-P3-阶|u=sin(πx)sin(πy)、n=8..64、L²(cell-mean)|quad 末段 1.999/tri 1.998（重构 L²≈2.000）|<2.85|red|名义 3 阶死；2 阶与一致性缺陷∝u_xy·h² 预测一致（与复现破缺同根因）
aug-cond-正式-P4|参数扫描+维数墙+σmin 族（aspect≤2 形状正则，h=1/0.5/0.25）|PARAMS=[]；r=1 tri/quad 显式 DimWallError；σmin=5.812e-2、h 展布=0|空/≥1e-3 且 h 无关|green|排除隐藏罚与 W1 换衣；磁盘 results.csv:73 candidate-r2='失败'行为记账笔误（原样保留），r=2 良定性由各检查 W 装配成功覆盖
aug-cond-变异|面迹拆独立 v^K,v^L，eps=1/10|F̂K+F̂L=14/25（eps=0 对照=0）|>1e-12|red|共享变量是两胞反号唯一来源，断言可红
mimetic-flux-正式-P1|sympy 2×2 quad r=0 精确 + r=1 quad/tri 数值|A=Aᵀ(≤1.1e-14)、非面局部系数=0、F̂K+F̂L=0、守恒≤7.8e-16；旁记 r=1 凝聚 A 非邻接 max|A_KL|=0.34/0.57|主断言 <1e-12 绿；A_KL 行按 CSV 自设阈值 <1e-12 判红|green(主)/red(stencil 行)|排除装配符号/面共享 bug；但 r=1 凝聚算子非严格面邻接稀疏（stencil 半径 √2h），「面邻接稀疏」不成立（红行如实入账）
mimetic-flux-正式-P2|quad r=1 n=4/8/16 谱+周期 6×6+Kershaw 畸变族|λ_min 6.13→0.457>0、kern=0/周期 ker=1=常数模、棋盘 corr=0；raw λ_min~h^1.87（h² 质量归一 −0.13≈平）；cond(W_K) aspect≤2≤9e2、aspect4=3.58e3（CSV 阈值红）|核/棋盘绿；§5「λ_min≥c」字面不成立|green(核心)/red(措辞+cond 行)|排除核模/棋盘模；λ_min 衰减=h² 质量定标伪影；cond(W_K) 形状正则口径内超阈红行如实入雾区 M2
mimetic-flux-正式-P3-复现|RT_1/RT_0 × quad/tri × P0..P2 基族，W 矩双路核验（Gauss+精确有理）|RT_1 连 P1 不复现（q=1.25/1.15）、P2 全红（u≤0.27/q≤2.77）；RT_0 quad P2 全绿~1e-15、tri x²/y² 红（9.88e-3/4.44e-2）；W 矩 r≤1≤1.1e-13、r=2 3.3e-8|P2<1e-9|red|排除实现 bug（对偶=单位阵、Gram/KKT 逐项互验）；缺一必要条件：(u_ex−Π₀u_ex,div τ)≠0，div RT₁=P₁⊋P₀——τ₀ 正落在 P₀ 看不见的内矩方向
mimetic-flux-正式-P3-阶|u1=sin(πx)sin(πy)、quad/tri n=8..64、L²(cell-mean)|RT_1 斜率 −0.002/−0.001（误差平台 0.42/0.37）；RT_0 1.999/1.998|阈值 2.85/1.85|red(RT_1)/green(RT_0)|RT_1 一致性坍塌 0 阶（死因非稳定性）；RT_0 名义 2 阶成立
mimetic-flux-反例最小patch|单胞 [0,1]²、RT_1、Λ=I、u_ex=x、τ₀=((x²−x)/2,0)∈RT₁（面法向迹恒零）|residual(q*,ū;τ₀)=1/12（ℚ 精确）；单胞 max|q−q_ex|=5.0|=0 才绿|red|OP-1 预言方向得旁证（复现失败+率塌 0 阶），spec §8.1「OP-1 为假」分支被排除
mimetic-flux-变异 M1-M6|W 非对称/删基/丢面/双套面 DOF/拆周期识别/隐藏 β|6/6 见红（2.0e-2/1.5e1/2.4e-2/4.6/ker≠1/1.5e-3），对照绿|必须能变红|red(变异)|五条红灯断言均可红，排除「断言是愿望」
mimetic-flux-正式-P4|定标律 W(λK)/W(cΛ)+M6 隐藏参数|0 自由参数、残差 3.6e-15、β=1e-3 被 P1 复现捕获（1.5e-3 vs 对照 1.1e-15）|空/<1e-12|green|排除隐藏常数


## energy-format 波 2（2026-12-14，wf_c3fa29e8330e）：wex-1/anq-1 双双证伪（Lean 反例 ×5）

> 本波自组织跑了 REGISTRY 优先项 wex-1/anq-1（args 两次被丢，见审计 W-11）。Judge 机械验收账本行：

wex-1 | 修正版 F̂=+ε_{Kσ}φ_σ（边界）分解，1D 符号W+2D ℚW×3 种子 | max|r−D^TF̂| | =0（Fraction 精确） | 绿 | 排除「链式法则自动给面分解」——须显式构造 F̂
wex-1 | spec 字面公式 F̂=−εφ 于边界，1D Dirichlet 3胞 u=0 ĝ=(1,0,0,0) | r−D^TF̂|_边界胞 | =−4/3=2φ_∂≠0（Lean wex1_p1_boundary_flux_formula_false） | 红 | 排除字面公式（修一符即闭合：ffix 绿灯恒等式级）
wex-1 | P2 核 ℚ 秩：1D 周期 n=3/4/5 + Dirichlet n=3/4 + 2D 环面锚 | nullity(A) | 周期=1（PSD+常数核）/Dirichlet=0（SPD λ_min 1.16–1.32） | 绿 | 排除 nullity≥2；SPD/PSD 分口径执行
wex-1 | 均匀稳定 (A,A_ref) 广义特征值均值零商空间 n=8..64 | 下界及 h-斜率 | 等距 1/3、窄条 r2 0.2917/r4 0.1458，斜率 0.000 | 绿 | 排除 h 退化；裸 λ_min（4.2→0.62 衰减）按口径作废不作证据
wex-1 | 1D 等距锚三行 n=3/4/6 ℚ | 能量/通量/残差行残差 | 全 0 | 绿 | 排除锚定标错位（1/4、1/12 对账）
wex-1 | 2D Cartesian (xy,xy) 通量行×能量行 n=4/8 | E_pinned−∫|∇xy|² | −h²/6 逐位（−0.010416667/−0.002604167；Lean wex1_p3_flux_energy_incompatible） | 红 | 排除『平衡类承载 P₂ 逐面通量精确』（与宽度无关、任意 W 不可联立）⇒ 通量降 P₂→P₁
wex-1 | F4 γ 空间 D₁ 回归五例 ℚ | D₁ vs 2(h₃²−h₁²)/[(h₁+h₂)(h₂+h₃)(Σh)] | 逐位合（0、∓1/16、16/45、8/45，D₂=−D₁） | 绿 | 排除 no-go 公式读错
wex-1 | F4 W 空间复现（温和不对称比 1.7 / seed-3 / 等距） | P₂ 通量行+对称 W 缺口 | 2.2e-15/2.2e-15/3.1e-15（=0 可行）；seed-3 0.026≠D₁ | 红（判死条款自触发） | 排除『γ 空间 Farkas no-go 随换元带入 W 空间』⇒ scope 红线重画
wex-1 | 2D 设计行组（能量P₂+残差P₂+通量P₁）Cartesian/pert ε=0.05–0.15 4×4 | 行残差 / c* / cond(W) | ≤8e-15 / 0.879–0.957 / 2.7–3.5 | 绿 | 排除「降级行组不可行」；F5 实用性过（max|W|≤2.7）
wex-1 | 1D 锚完整单项式基复现 n=4/8（两轮） | max|ū_h−p̄| | 0.5–1.25（仅常数项 0） | 红 | 排除『复现链整体保住』（仅设计行组复现绿）
wex-1 | 1D 锚收敛阶 n=8..128（两轮制造解） | L2/能量/通量 阶（预测 2/2/2） | 第一轮 ≈1.07/1.99/机器零；第二轮两模全平坦≈0（能量误差 4.10→5.74 涨） | 红 | 预测阶未证实；能量行红系断言符号口径误记（|s|=1.99 实达标）
wex-1 | 变异 M1/M2/M5/M6/M3/M4（数值）+ Lean M2 + [M-refute] | 断言见红 | M3 ±138/5、M4 斜率 +1.000、M5 复现 1.073、M6 cond 210 vs 3.5、M2 因子 3（16 vs 48） | 绿（变异有效） | 排除「断言是空愿望」——各红灯可红可定位
anq-1 | F1 能量精确 Q2 9×9 × Λ∈{(2,1,3),(3,−2,5),(1,0,1)} ℚ | a_h−∫∇p·Λ∇q | 0 全对（混合块 a_h(x,y)=b 自动） | 绿 | 排除混合块需手工装配/各向异性不兼容
anq-1 | F2 通量精确 Q2 单项式×内部面 ℚ 周期 7×7 | F̂ vs −∫_σΛ∇p·n | (1,2)=5/6、(2,2)=15/2 缺口；7/9 精确（含全 P₂） | 红 | 排除『F̂=−φ 即物理面通量』（Lean «anq-1_p3_false»：¬∃F̂(P1∧F2)）⇒ 降级 P₂⁺
anq-1 | consistency-4 残差 Dirichlet 5×5 内部胞 ℚ（p=x²y²，Λ=(2,1,3)） | ΣεF̂ vs −∫_K div | 缺陷 5/3（连符号反，全平面常数；Λ=I 同款 2/3） | 红 | 排除 Q₂ 残差精确（与 F2 同源，数值/Lean 双路逐位合）
anq-1 | F5 边界闭合 Dirichlet 9×9 closure-A + oracle ghost 诊断 | 边界行残差 | 4441.82；oracle 仍 4103.36 ⇒ 单侧 φ ~½ 定标缺陷独立于 ĝ 闭合 | 红 | 排除「ĝ 闭合是唯一边界缺陷」（两缺陷分离：ĝ 面平均≠胞平均 + ~½ 定标）
anq-1 | F6 k=3 族字面规则 vs 修正规则 | Q₃ 能量 max|err| | 字面 1/2800 红（Lean «anq-1_F6_false»）；修正 deg≤2k 全绿 + PSD min −1.8e-15 | 红→修一行即绿 | 排除『k≥3 同一规则逐级上推』（3 点 Gauss 欠阶 t⁶）
anq-1 | F3 核 ℚ 秩（周期 3×3/4×3/4×4 + Dirichlet 3×3） | nullity(A) | 1/1/1/0（ker A=ker G=常数；SPD 分口径） | 绿 | 排除混合块下核跑掉
anq-1 | F4 稳定 (A_Λ,A_I)∈[λ_min,λ_max] + (A_I,A_ref) 符号比 N=8..32 | 越界量 / 下界 spread | 0.000e+00 / 0.333333 spread 1.0000 | 绿 | 排除裸 λ_min 顶替（ring-hi1 死法不复发）与 h 衰减
anq-1 | rates 周期制造解 N=8..64（预注册 2.0） | L2/能量/通量RMS 末段阶 | 2.007/2.004/1.998 | 绿 | 命中预测；面加权口径 1.498=阶−0.5 面数缩放（口径事实非缺陷）
anq-1 | 变异 M1/M2/M3/M5/M6/M4 + 荷载扰动 | 断言见红 | M1 缺口=闭式 2、M2 −1/3、M3 1/48、M5 Δ209.67、M6 0.112、扰动阶 2.01→0.41 | 绿（KILLED） | 荷载降阶变异无效已如实记（截断同阶）并以扰动替补
anq-1 | spec 记账：E 显示公式 vs ½z^TWz | −∂(Σ𝔊)/∂z ÷ (−p') | =2 | 红（记账） | 排除未钉死 ½ 的形式化——须采纳 E:=½z^TWz（calib_x2 校准钉口径）


## 修复件三候选终局收口（2026-12-14，judge-repair-trio 补被 kill 波的缺位 Judge）

> divmatch-rt=**pass**（堆内首个全绿）/ hdg-schur=**refuted** / wg-stab=**refuted**。
> wg-stab 冲突定案：域内反例为准，数值误报绿=断言口径降格（W4 活标本）。

修复件收口-2026-12-14 | divmatch-rt（div 匹配 RT 互补能量，乘子 P_r + 硬约束 (div q,χ)=(f,χ)）| 死因回归缺陷=0（mimetic-flux=1/12）；P2 ker=1；复现 r=1/r=2 末段斜率 2.000/3.000；Lean 26 定理三公理 | 与 P1–P4 断言比较全绿（域=抽象代数内核 r=1） | 绿 | 排除「乘子坍塌不可修」：div 匹配使 1/12 缺陷精确归零；排除 W 非对称/丢面/双面 DOF/删基函数等 16 条变异
修复件收口-2026-12-14 | hdg-schur（HDG 面迹能量 + 精确 Schur 凝聚，τ=(n̂·Λn̂)/|σ|）| 死因回归 recon=3.3e-13（绿）；L² 斜率 k1≈0/k2=2.00/k3=2.00（名义 k+1）；Schur 反对称残差 5.3e-3；包络恒等式 Lean ¬P | falsifiable #2 阈值 L²≥k+1 | 红 | 排除「投影死因未修」（凝聚修复成立）；但排除「精确凝聚即可活」：τ 几何定标损阶 + 字面包络配对错是独立死因；τ=|σ| 对照恢复 3.99 定位死因为 τ 尺度
修复件收口-2026-12-14 | wg-stab（WG 弱梯度能量 + 几何定标凸稳定项填核）| 恒等式级反号 k=0 反例 F̂_K+F̂_L=7/2（u=e₃）；解上反号=0（uSol）；k=1 见证 115/16；填核 ρ>0 核=1 / ρ=0 核膨胀 41–97 | P1 恒等式级断言「≡0」 | 红 | 排除「稳定项填核机制」（P2 填核判决全绿、变异可红）；排除「解上反号=守恒恒等式」——两胞反号恒等式级为假，P1 按 M1/falsifiable 3 降级判死

### divmatch-rt 全量复跑（2026-12-15）

| 实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| divmatch-rt 全量数值复跑 | py312；probe.py `--phase all`；有界结构化三角/四边形 r=1/2；patch、制造解（齐次 Dirichlet sin·sin）、纯 Neumann 去边界面 DOF、变异 | 组装有理 patch P1 恒等通过；纯 Neumann ker=1；质量归一谱隙约 9.87；P₂/P₃ 复现最大残差 ≤1.19e-10；r=1/2 末段 L² 率 2.000/3.000；守恒残差 ≤3.24e-13 | 全量脚本退出 0；P₀ 乘子变异精确回到 1/12 缺陷，降阶误差斜率 −0.001 | 绿（E0/E1） | 乘子必须覆盖完整 div RT 空间；有界结构化指定网格族上支持高阶实现，不能外推成一般网格定理；原记录误写「周期」已更正 |
| divmatch-rt Lean 独立复跑 | `python3 scripts/lean_verify.py check probe/energy/divmatch-rt/probe.lean`，随后直接 `lake env lean` | 项目脚本在 120 秒超时；直接运行未在观察窗口内完成并已中断 | 不把旧通过记录冒充本轮通过 | OPEN（沿用历史 E2 证据） | 当前机器无法在本轮复跑 Lean；实际 RT 基函数/几何装配桥仍不在抽象 Lean 探针内 |

### M1 契约/测试器与标准 HHO 严格 P1 屏幕（2026-12-15）

| 实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| M1 契约测试器 | `py/fvm_research` + `py/tests/test_fvm_research.py`（3 网格族×5 层；4 制造解×4 边界；moment rank/activity、源项 FD 散度、散度定理、Neumann 符号恒等式） | 20 个 harness 测试 + 12 个既有测试全绿；契约 manifest SHA-256 `832791217f...` 锁定 | 契约条目与测试一致 | 绿（基础设施） | 排除契约参数/符号/边界标签/求积未验证；不构成任何候选格式证据 |
| hybrid-p1 标准 HHO 严格 P1 屏幕 | 精确 ℚ 两四边形 patch（k=1, Λ=I，2017 Eq (16)(18)(22)/(23)(45)-(46)），`probe/energy/hybrid-p1/hho_patch.py` | 解上 46a/46b 精确 0；离解 witness `e[0]`：`S_K1,F1=(6,0)`、`S_K2,F1=(0,0)`；解上面 trace 梯度=0 而 one-sided flux≠0；incidence 修改 W_N/W_D SPD、H_N 核=常数 | 严格 P1 离解恒等式 | **红（标准 HHO）** | 标准 primal HHO 的守恒/通量连续只是解上性质，不能充当 P1 全自由度恒等式；`face_flux=dE/dy` 对面 trace 变量不成立；修改版结构恒等但 W 规则/荷载配对/边界仍开放 |
| r3g-salvage 精确可行性屏幕 | 精确 sympy Q；1D n=1..4 Dirichlet P2、2D 单位正方形 P2 全 Dirichlet；dual load ℓ*=T^{-T}ℓ0；R_a+R_b(+R_c)；S_min 对称 W；`probe/energy/r3g-salvage/feas.py` | 1D n=1：rank 9=rank_aug 9、nullity 1，但 `Ra(0,0)`/`Rb2(K0,m2,1)` 强制 `W[m2,m2]=0` ⇒ 永不正定；PSD witness τ=1/100 的 Dirichlet `A_h` nullity 1；2D：rank 39、rank_aug 40，Farkas `y^TA=0`,`y^Tb=1/6`（p=xy, q=(x-1/2)(y-1/2), a=1/6）；raw load 1D 复现 `y^Tb=−1/6`；删 Rb2(K0,m11,xy) 行 2D 翻一致 | 1D 一致性经精确确认但 PD 不可能；2D 无对称 W | **红（E0 不可行）** | 排除「dual-load 修复已救活 incidence-Gram」；排除「1D 一致=一般可行」（1D 边界面是点、face average=trace 值，2D face-average Dirichlet 数据不能承载精确边界配对）；不据此声称任意支撑/任意定义都不可能 |


## 波 3（2026-12-14，wf_5543abb6ee6f）：10 候选全数证伪（含域内 Lean 反例与计数不可能性）

> 22/31 agents（部分 gate 失败由 Judge 磁盘证据补偿）。salvage 全部记录于 probe/energy/<id>/report.md。

hke-1 G2-kernel-quad1-k3 | probe.py g2，ℚ 精确 rank（hke_core.Patch 单胞方形 k=3） | ndof=12 rank=9 nullity=3（momMode1/2 不可见模） | F3『nullity=1』阈值 1 | 红 | 排除实现误差（ℚ 精确可复现）；排除『最小范数左逆可救』（rank–nullity 与左逆无关）；三角形子域（nullity=1）不受累
hke-1 G1-P1+M1/M2 | probe.py g1 + 变异 δ 反号/泡矩不相对化 | 16 系数全零；M1 max=1、M2 max|v|=2.352e3 | 分解=0 才绿/变异须红 | 绿+变异杀红 | 排除 P1 义务缺位；排除断言空洞
hke-2 G1c-decomp-minimal-two-tri | probe.py g1，2 胞三角 patch ℚ | A[3,0]=-145/91，泄漏 20011/519840，远程 Hessian 80 对 | E_K=E_K(面变量) 应=0 | 红 | 排除实现 bug（B1 对称/B2 守恒/B4 复现全绿）；排除『共享变量求导单值⇒面通量』免费推理
hke-2 B5-poised-triangle-k3-onering | probe.py g1，一环 patch 点数计数 | rank(M)=6<10，上界 3+3(n_N−2)≤9<10 | poised 满秩 10 | 红 | 排除坏网格运气（结构计数恒成立）
fe-1 G2-K1-nullity-quad2x2 | probe.py G2，精确 ℚ 秩 | nullity(E)=8=B=2F−4C；tri/pent=2/6=下界 | F2『nullity=1』 | 红 | 排除数据坏/权重坏（计数不可能性，Lean «fe-1_p2_false»）；排除凝聚救法（A 凝聚仍奇异）
fe-1 G3a-G3d | probe.py G3，P₂ 全单项式 ℚ | 复现 12/12 不可解；能量 3.82/30.67；通量 6.66/12；残差 4.32/12 | 精确=0 | 红 | 排除实现 bug（G1 双路径绿）；定位语义不相容（j=跳跃平均 vs 迹均值）
fe-2 G1-F2-symmetry+min-norm | probe.py L1/probe_min.py，ℚ 精确 | A−Aᵀ max=0.122…；eps=0 失配 2987602/175660315=O(1) | F2 精确 0 / 预测 O(ε) | 红 | 排除装配假象（harness 双自检绿）；排除『ε 小可救』（ε=0 即红）；证伪 track-2 锚点（25/25 满支撑）
aug-1 G1b/G1h-min-counterexample | probe.py g1，2 胞 u=x η̂=1 ℚ | F̂_box=−2h vs 精确 −1h，恒等式缺陷 [1/2,−1/2]，相对误差 1.0 | falsifiable #2『相对误差>1e-12 ⇒ 死』 | 红 | 排除实现 bug（G1a/F̂_true 恒等式级绿）；定位假恒等式（杠杆臂项）
aug-1 G2f-uniform-stability | probe.py g2，广义特征值（禁裸 λ_min） | η̂∈{1,2,3,5,10} 下界 0.50–1.00 h 一致 | 下界>0 且不塌 | 绿 | 排除 SPD 口径违规（裸 λ_min 仅旁记）；P2 不是死因
aug-2 P3-geomId/受约束 g-方程 | refute-counterexample.py，5 胞非均匀矩形 patch ℚ | Σ|σ|(n̂·q)d=7/4≠2；g 缺口 1/8；max|r|=1/27 | 恒等式 2|K|I / 残差 0 | 红 | 排除边界雾区（全内面）；排除『矩形即成立』（真条件=面组平衡）；本人复现逐位一致
aug-2 P2-uniform-stability | probe.py P2-kernel，H1 参照广义下界 | min λ=1.724→0.984（n=4..32），max/min=1.75 | h 一致>0 | 绿 | 排除 P2 死因候选；κ(S)~h^-4.1 属独立 P4 字面红（度量歧义已记）
mim-1 G1c/G1d-anti-Fhat/telescope | probe.py g1，2 胞 m2c ℚ | ∂r0/∂u+∂r1/∂u=−12；Σr 内面系数=−12 | =0 才绿 | 红（本人复现逐位） | 排除实现 bug（本地矩阵自检全绿）；排除『求导单值=守恒单值』混同
mim-2 P1-single-valued-flux | probe.py g1 + refute.lean，sq2 ℚ | ch0=3/2、ch1=12249/2738，∀τ 不变 | =0（任一号约定） | 红（Lean mim2_p1_false） | 排除号约定/τ 依赖；排除共享 dof 退守（两端反号在共享 dof 自身成立=绿对照）
mim-2 R2-uniform-spectral-bound | probe.py g2，Suite 302 胞精确 LDL | 562 失败行；kite δ=1 刀刃奇异；σ_* 崩 0；尺度漂移 1.000/0.748/0.340 | σ_*=1/10–10 一致 | 红 | 排除浮点假红（精确 LDL/无理坐标守卫）；spec 自带判死条款命中
seed-1 G3b-residual-2D | probe.py g3b + refute.lean，均匀张量 k=2 p=x²y² ℚ | 深胞残差 2/3；通量缺陷 x/3；机理 (Mḡ)−hḡ=−h³g″/12 | =0 | 红（Lean «seed-1_p3_false»） | 排除边界雾区（深内区）；排除实现 bug（能量层 256 对全精确）；质量精确与逐点算子精确互斥被钉死
seed-2 G2-ker-A-flux | probe.py g2 + refute.lean，3×3 warp patch ℚ | kerdim=3（1,x̄,ȳ 全在核，max|w|=0） | ker=1 | 红（Lean affine_in_ker） | 排除 c 修正/对称化/加权选解（CN=0、对 t 全称）；排除边界截断口径（两通皆杀仿射）
seed-2 G3-flux-Q2-exact | probe.py g3，六矩 ℚ | max|Ct−d|=0（t^ex 与 t^ex+Nc 均精确） | =0 | 绿 | 排除数据侧缺陷；确认『数据精确不救 scheme 级义务』（与 mim-2 同型教训）


## round-3 波（2026-12-14，wf_9a83c8a96c6e，双轴裁决首跑）：r3g-1/r3g-2 invalid、r3t-1 conditional

> schemeStatus×targetStatus×evidenceLevel 首次执行。P0 specHash 均 UNLOCKED（构造先于规格锁补丁，如实记）。

r3g-1 | 1D 3胞 Dirichlet 符号 W + 2D 2×2 ℚ patch，P1 构造恒等断言 | max|r−D^TF̂|=0 共 12 项（sympy/ℚ 精确） | =0（P1 恒等断言） | 绿 | 排除『incidence-coupled 分解本身有错』——P1 面局部分解是构造级免费
r3g-1 | M3 变异：边界符号 z_∂=ū_K−ĝ 翻转 | r−D^TF̂ 于胞 0 非零多项式 | ≠0（必须红） | 红 | 排除『断言永真』（变异有效，指对边界行）
r3g-1 | 1D 周期 n=3 调和 p=x（ℚ 精确） | defect(x,x)=a−load=1 | =0（行组可行必要条件） | 红 | 排除『荷载修正可救周期域』——任何对称 W（乃至任何 W）均死
r3g-1 | 1D n=1 Dirichlet 精确 Farkas（能量行(1,x²)×−12 + 矩行(K0,α2,x²)×1） | w^TA=0、w^Tb=−1/6 | w^Tb=0 才可行 | 红 | 排除『求解器/支撑/浮点』问题——恒等式级矛盾
r3g-1 | 红灯指对性：对偶荷载 ℓ*=T^{-T}(∫f·t^γ) 修复 | Dirichlet 行残差 5.5e-2→1.3e-15；周期 1.98→1.97 | 修复后应翻绿 | 绿(诊断) | 定位死因=ℓ 非对偶（可修）+周期结构性矛盾（不可修）
r3g-1 | 1D 周期 n=3 / Dirichlet ℚ 秩（G、GᵀW_0G） | nullity=1（周期）/0（Dirichlet） | ker=常数（周期）/0（Dir） | 绿 | 排除『拓扑核刻画错』（不依赖行组）
r3g-1 | M1/M2 变异闭式对账（纯两点 w=1/h；1/12→1/4） | 逐胞缺口=1/324=(h³/6)(p'')² 逐位 | 须≠0 且逐位相合 | 红 | 校准变异断言（『反号』预期不符记雾区）；排除『锚闭式错』
r3g-1 | F2/F3/F8/M4-M10/制造解 | n.a.（两阶段规划可行集空） | — | n.a. | 核心死点后按漏斗停止昂贵测试（防伪测试）

r3g-2 | 3 patch（1D 3胞 Dir/2×2 周期/2×2 全 Dir）ℚ 装配 P1 | r−G_f^TF̂=0、反号/单侧/平衡精确 | =0 | 绿 | 排除『边界能量项改动破坏 P1 恒等』
r3g-2 | 1D 1 胞 R_b 九行对对称 W（ℚ 线性组 + 4 行 Farkas 证书） | rank 8/9、y^Tb=−1/6（逐系数手验） | 可行（defect=0） | 红 | 排除『支撑不足/符号/求解器』——全支撑对称仍死、破对称即活 ⇒ 死因=对称 W vs 非自伴荷载
r3g-2 | 解析必要条件（独立代码路径）：周期 Skew(x²,x)、Dirichlet 联立 gap | 145/36…145/9；1/144…1/9 | =0（必要条件） | 红 | 独立复证 R_b 判死（与 Farkas 双验证）；排除单代码路径伪 bug
r3g-2 | S_a/S_c/S_ac 子系统 ℚ 秩（grid2x2-dir 等） | rank 21/21、48/48、69/69 一致 | 一致=可行 | 绿 | 排除『边界行组 R_c^∂ 本身死』——死源唯 R_b（5/3 分账）
r3g-2 | M11：W_∂=0（删边界能量项） | S_c/S_ac 仍精确一致 | 仍一致⇒承重主张假 | 红(证伪) | 排除『W_∂ 承重』叙事；W_∂ 与 W_int 同支撑不可识别
r3g-2 | P2 精确秩（W=I 与随机对角占优） | nullity(A)=nullity(G)=1/0 | 相等 | 绿 | 排除『核刻画依赖 W 选取』
r3g-2 | 降级 t* 旁记（S_a/S_ac 解集、30k 样本） | sup t=0；max min-eig=−0.78 | >0.05 才稳 | n.a.旁记 | 提示『能量行+S_min 解集无 PD 成员』（不入红绿）
r3g-2 | 复现构造性演示（降级 W，1d3-dir） | err=2.5（p=x）/6.55（p=x²） | =0 才是复现 | 红 | 排除『降级 W 可凑合复现』
r3g-2 | MMS/求积扰动/F8 | not-run（无格式可解） | — | n.a. | 防伪测试（基线死不做假收敛）

r3t-1 | F9 锚链（ℚ，k=2,h=1）：Xinv/Q1/W^1D/M̂ | maxdiff=0 全部 | =0 | 绿 | 排除『继承 anq-1 锚数字漂移』
r3t-1 | ½ 口径链 p=x² 五面 + M7 变异（E 全量） | F̂=−p' 逐位；变异后 ratio=2 | 精确=−p'；变异须红 | 绿+红 | 钉死 ½ 是口径非参数（anq-1 factor-2 教训闭环）
r3t-1 | G1 P1 分解（周期 3×3 + Dirichlet 3×3 ℚ 符号） | r=D_h^TF̂ maxdiff=0；单侧 12 槽、角槽 G 行零 | =0 | 绿 | 排除『分离数据装配丢角槽/边界面非单侧』
r3t-1 | M4 变异（胞侧分算） | 18 面反号破 | >0 必须红 | 红 | 变异有效
r3t-1 | B2 定标 ℚ 线性组（1D 三窗 S_min/S_patch） | S_min Farkas y^Tb=1/2；S_patch nullity=5 显式双解 | 唯一解（P4） | 红 | 排除『B2 唯一解来源』——最小支撑空解集、扩支撑欠定；B1 降级路线存活
r3t-1 | probe.lean 编译+公理审计 | EXIT=0、43 定理仅三标准公理、0 sorry | exit 0 + 三公理 | 绿 | 排除『P1/核链条/1D 锚复现有形式化漏洞』（binder 显式不洗白）
r3t-1 | M-D2 Lean 变异（h²/3→h²/4） | 变异后编译失败、残余 goal 180↔192 指对 1/3 定标 | 必须 KILLED | 红 | 变异有效（断言非永真）
r3t-1 | G2 谱/G3/制造解/F7/其余变异 | not-run（probe.log 止于 PART 2c） | — | n.a. | 数值通道中断如实记（不做假阶）

### pf-rt-tri：无参数混合 RT/FVE（2026-12-16）

> 候选 `pf-rt-tri-v1`，spec SHA-256 `056d7308b43732d6d3a9e1fc0e3acb49ded7710a6f52f64dfecdba99574a544b`。
> 通道：NUM（E0+E1）；合同：`hofvm-problem-contract-v2`（v2 仅修改 D0/P3/P4
> 文字口径；PDE/网格/问题/边界/阶数公式与 v1 相同）。
> 产物：`probe/energy/pf-rt-tri/{spec.md,probe.py,results.json,report.md,verdict-num.json}`；
> 实现：`py/fvm_research/adapters/pf_rt_tri.py`；测试：`py/tests/test_pf_rt_tri.py`。

| 实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| pf-rt-tri 精确性/守恒 | 三角 level0；r=1,2；`poly2_iso`/`poly2_aniso` × dirichlet/neumann/mixed_lr/mixed_bl；精确 W 与 RT 基 | 通量 L2 误差 1.2e-14–1.6e-13；r=2 压力 1.9e-15–7.3e-15；单元平衡 ≤2.3e-13；KKT 对称 0；任意 DOF 平衡恒等式 ~7e-15 | 全部通过（r=1 压力为 P1 投影误差，符合理论） | 绿（E0） | 排除边界符号、Neumann 本质面矩、gauge 与通量复现错误 |
| pf-rt-tri 谱/可解性 | 三角 level0；trig_aniso；r=1,2；dirichlet/mixed_lr/neumann；显式约化算子 A=BᵀW⁻¹B 与压力质量矩阵广义特征值 | Dirichlet/mixed 最小特征值 23.7–33.4；Neumann 恰 1 个零特征值（gauge 残差 ~2e-16）；非零条件数 78.8/326.8/215.1/897.7 | SPD/核/SPD 通过；均匀条件数界未证 | 绿（有界 patch） | 排除可解性/常数核缺失；不声称 h 一致条件数 |
| pf-rt-tri 收敛（C2） | 5 层（n=4..64）；三角/kershaw-tri/sine-tri；r=1,2；`trig_aniso`；dirichlet 与 kershaw-tri 上 neumann/mixed_lr/mixed_bl | r=1 压力/通量末段率 ~1.99–2.01；r=2 末段率 ~2.997–3.02；末三层拟合 r=1 1.985–2.008、r=2 2.997–3.019 | 观测阶符合 r+1；E1，不是定理 | 绿（E1） | 排除高阶机制仅结构化网格或全 Dirichlet 的假象（限仿射三角形） |
| pf-rt-tri 收敛（C3） | 5 层；三角/kershaw-tri；r=1,2；`smooth_var`；dirichlet | r=1 末段率 ~2.00；r=2 末段率 ~3.00 | 观测阶符合；变系数复现未作解析证明 | 绿（E1） | 排除只对常系数工作的假象（限仿射三角形/光滑变系数） |
| pf-rt-tri 求解器/变异 | 稀疏直接 KKT；r=2 精确 patch 扰动与单边界面通量反号 | 最大 KKT 相对残差 1.42e-13；收敛行最大单元平衡 2.42e-9；压力扰动 1e-2 使通量误差 1.5e-13→3.0e-2；翻一面符号使平衡 2.3e-13→3.1e-1 | 变异均红 | 绿+红 | 排除守恒断言永真/通量符号无效 |
| pf-rt-tri 测试接入 | `py/tests/test_pf_rt_tri.py` 4 tests + 既有 32 tests | 36 tests OK（12.2s） | 全部通过 | 绿 | 排除 adapter 与 harness 接口/缓存状态错误 |

**结论（如实）**：`schemeStatus=usable-in-scope`（仿射三角形、C1/C2/C3、r=1/2、四边界与 pure-Neumann gauge），
`targetStatus=limited`。r=2 在声明域上 **E1 观测三阶且通量/压力均如此**，但不是 E2/E3 定理；
无一般非仿射四边形/多边形、无网格一致条件数证明、无物理 Lean 桥；新颖性不主张（标准 mixed RT/FVE）。
混合互补能量配对是 `Wq=Bu`，不是 `face_flux=dE/dy`。下一步是在干净的参数自由 Lean 树中
接入实际 RT_r/Piola/装配并直接证明稳定性+逼近+一致性收敛定理（不以 LP 为假设）。

### 多边形网格扩展可行性审计（一般凸多边形，E0，2026-12-16）

> 子代理 `polygon-general-audit` 的独立审计；产物：
> `research/lean/polygon-feasibility-audit-2026-12-16.md`、
> `probe/energy/pf-rt-polygon/{probe.py,report.md,results.json,probe.log}`。
> 该审计**未修改**现有 adapter/spec/README/账本；以下为 E0 秩/等式/失败记录，**无新增 E1**。

| 实验 | 配方 | 关键指标 | 结论 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| 当前 adapter 多边形门禁 | 仿射四边形、合同 kershaw 非仿射四边形、凸五边形+2 三角形 patch、三角形对照 | 三种非三角形均在 `pf_rt_tri.py` 抛 `ValueError: pf-rt-tri requires triangular cells`；三角形对照成功 | 当前格式只接三角形；delete 一行 raise 也不能扩展（参考元/J/求积/Piola 仍三角形专属） | 红（多边形未支持） | 排除“已有 adapter 可测试真四边形/多边形”的误读 |
| 多项式 `V_r=(P_r)^2+xH_r` 精确容量 | 有理坐标三角形/平行四边形/非平行四边形/五/六边形；精确有理积分与秩 | 五边形 r=1 面矩秩 8<10；六边形 r=1 秩 8<12、r=2 秩 15<18；所有测试 `rank div = dim P_r` | 必要容量条件 `n_e ≤ r+3`；五边形 r=2 面矩恰好满秩但 interior DOF=0 | 红（一般多边形 V_r 容量障碍） | 排除“div 像不足”误判；障碍是面矩空间容量 |
| MFD r=1 精确局部构造 | 有理凸五/六边形；`N`、`R`、`M_0`、`M(μ)` 精确有理 | 五边形 dimX=17（15 面+2 胞），六边形 dimX=20；DIV rank3；`NᵀR` SPD；`μ=tr(M0)` 与 `2μ` 均 SPD、均满足 `M N=R`，但矩阵不同 | MFD 局部代数对任意凸多边形闭合；自由 `μ_E` 与 P4 空参数 registry 直接冲突 | 绿（代数闭合）/红（P4 冲突） | 排除“MFD 是现成无参数答案”；排除“MFD 无容量障碍⇒可直接锁定” |
| 三角化 fallback 计数 | n=4,5,6；r=1,2；压力/面 DOF 精确计数 | 压力 `n_r → (n-2)n_r`；面 DOF `n(r+1) → (2n-3)(r+1)`；如 r=1 四边形压力 3→6、面 8→10 | 三角化是三角网格后处理，不是多边形 P_r 胞格式：D0/P1(beyond zero-order total)/P4 对角剖分选择/高阶解释均不成立 | 设计结论 | 排除“三角化后可宣称一般多边形覆盖” |

结论：`pf-rt-tri` 的一般多边形扩展目前被 **E0 容量障碍** 阻塞到 MFD/其他空间；
MFD 需要锁定唯一 `μ_E` 规则（例如 `μ_E=tr(M_0)`）并另证网格无关谱界，才可能满足 P4。
最小下一步是 **2-cell 精确有理多边形 patch**（先两有理四边形/五边形+四边形）锁定
`μ=tr(M_0)` 做 MFD r=1 装配，检查通量/压力复现、Dirichlet/Neumann/mixed/pure-Neumann
与 gauge，并用 `μ` vs `2μ` 精确解差异证明必须锁定规则；Lean 侧先建多边形几何/精确矩、
`V_r` 维数反例及 MFD DOF/DIV/N/R/M(μ) 定义，不能把抽象 incidence/Gram 当作多边形证明。

### pf-rt-quad：真非仿射四边形上的无参数 mixed RT/FVE（2026-12-16）

> 候选 `pf-rt-quad-v1`，spec SHA-256 `b48b1d086a9c92217c9fa93f5e78803b173dd1e4d516ee714e49d118487da70a`；
> 合同 `hofvm-problem-contract-v2`；实现 `py/fvm_research/adapters/pf_rt_quad.py`；
> 产物 `probe/energy/pf-rt-quad/{spec.md,probe.py,report.md,results.json,verdict-num.json,probe.log}`；
> 候选摘要 `research/energy/candidates/pf-rt-quad/README.md`。证据等级 E0+E1；数值通道；无 Lean 证明。

| 实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| 真四边形精确性 | kershaw/sine 真四边形（非三角化）level0；3 网格片 × 4 边界 × r=1,2 × poly2_iso/aniso | 通量 L2 ≤ `1.38e-11`；r=2 压力 L2 ≤ `4.97e-13`；r=1 压力 `5.63e-3–8.53e-3` 为允许 Q1 投影误差；KKT 对称 0；任意 DOF 平衡恒等式通过 | 全部通过 | 绿（E0） | 排除非仿射双线性 Piola/边界/守恒错误；排除必须三角化的误判 |
| SPD/核/局部质量 | kershaw/sine level0/1；r=1,2；Dirichlet/mixed/Neumann | 逐胞 W SPD（min eig ≥`1.36e-2`）；Dirichlet/mixed 约化正定；Neumann 恰 1 零模，gauge `3.19e-16`/`1.92e-13`；条件数 98.98–1009.08 | SPD/核通过；网格一致条件数未证 | 绿（有界 patch） | 排除质量矩阵非 SPD/常数核缺失 |
| 五层收敛（C2/C3） | 5 层 n=4..64；kershaw/sine 真四边形；r=1,2；trig_aniso 全 4 边界 + smooth_var C3 | r=1 末三层拟合压力/通量 2.001–2.012；r=2 3.000–3.016；例 r=2 kershaw trig dirichlet 压力 `2.378e-3→6.874e-7`、通量 `1.144e-2→3.402e-6` | 满足 r=2 目标 L2 阶 ≥3（E1 only） | 绿（E1） | 排除“r=2 三阶只在三角网格/三角化后成立”的假象（限直线边凸四边形） |
| 求积/求解/变异 | 非仿射积分含 1/detJ；n=2r+8 vs n+4；稀疏直接 KKT；两项变异 | 求积差 ≤`5.44e-14`；最大 KKT 相对残差 `8.71e-13`；最大单元平衡 `7.43e-9`；两项变异均 red | 数值稳定；求积非精确但敏感度小 | 绿+红 | 排除求积选择/变异无效的假象 |

**结论（如实）**：`schemeStatus=usable-in-scope`（直线边严格凸四边形、C1/C2/C3、r=1/2、四边界与
pure-Neumann gauge），`targetStatus=limited`。r=2 在真非仿射 kershaw/sine 四边形上 **E1 观测三阶**
（压力与通量 L2），但无误差/inf-sup/网格一致条件数定理、无物理 Lean 桥；一般多边形、曲边、
3D、C4 未覆盖；本质是标准张量积 RT/Piola 混合法，新颖性未声张；非仿射积分用固定高阶 Gauss
而非精确积分；能量配对仍是混合互补 `Wq=Bu`，不是 `face_flux=dE/dy`。

### pf-rt-vertex-dual：原始顶点持有的质心对偶 RT/FVE（2026-12-18）

> 候选 `pf-rt-vertex-dual-v1`，spec SHA-256 `15873fa8728e556fe9d510f6aded379b9f8aa58bc461fb59197a93080a227a71`；
> 合同 `hofvm-problem-contract-v2`。对偶网格实现 `py/fvm_research/dual_meshes.py`，局部算子复用
> `PFRTQuadAdapter`；产物 `probe/energy/pf-rt-vertex-dual/{spec.md,probe.py,results.json,report.md,verdict-num.json,verdict-lean.json}`。

| 实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| 顶点对偶拓扑/几何 | kershaw/sine 原四边形，5 层；每原顶点一个质心对偶四边形 | 对偶胞 25/81/289/1089/4225；总面积 1；流形共享面反号；装配点 detJ 全正；max quality 3.425–9.400 | 无三角化、无几何调参；全层通过 | 绿（E0/E1 几何） | 排除把原单元守恒换名成顶点型；排除分支切口修复后的拓扑/朝向错误 |
| 精确性/任意状态守恒 | 2 族 × r=1/2 × poly2_iso/aniso × 4 边界；随机压力 DOF | 32 用例最大通量 L2 `7.321e-12`；r=2 压力 `3.321e-13`；任意状态平衡约 1e-14；r=1 二次压力为允许 Q1 投影误差 | 通量/r=2 压力复现、局部/全局平衡全过 | 绿（E0） | 排除边界符号、单值面通量、内部模态空转与只验证解上守恒 |
| SPD/核/内部矩 | kershaw 小 patch；r=1/2；Dirichlet/mixed/pure Neumann；压力 Gram | Dirichlet/mixed 广义约化谱正定；Neumann 恰一零模、第二特征值约 7.484；Gram SPD；高阶模态扰动和翻面变异见红 | 有限 patch 核与可解性通过；非均匀稳定证明 | 绿+变异红 | 排除把完整 KKT 误称 SPD；排除把系数冒充矩值；不推出 h 一致下界 |
| 五层收敛 | 2 族、r=1/2、Dirichlet/C3；r=2 另测 Neumann/mixed_lr/mixed_bl；共 14 用例 | r=1 末三层压力/通量拟合 `[1.9701,2.0061]`/`[1.9781,1.9972]`；r=2 `[2.9396,2.9833]`/`[2.9521,2.9806]`；最大 KKT 残差 `1.038e-12`、平衡 `7.351e-10` | 达到预注册 E1 经验阶；不是定理 | 绿（E1） | 排除只在单一网格或 Dirichlet 下的高阶假象（仍限声明域） |
| 求积/回归/Lean 桥 | 求积 +4；45 py tests；一原胞九点/四胞/12 面 Lean 对应 | 求积最大差 `8.331e-15`；45 tests/18.957 s 全绿；Lean 5 定理三公理、面积变异 KILLED | 数值—Lean 最小 patch 一致；一般网格义务未闭合 | 绿（E2 仅 patch） | 排除 Lean 与数值几何排列/面朝向不一致；不把抽象模板当根定理 |

**结论**：`schemeStatus=usable-in-scope`、`targetStatus=limited`。顶点型 r=1/r=2 分别观测约二/三阶，
零调参且四边界覆盖；但没有一般网格覆盖、网格一致稳定性、实际物理 RT/Piola 全桥或高阶误差根定理。
本轮未重跑单元型完整五层探针，只复跑其回归测试；单元型五层数字引用仓库既有报告。

### pf-rt-polygon-macro：一般直边简单多边形的 cell-centered 宏观 RT/FVE（2026-12-18）

> 候选 `pf-rt-polygon-macro-v1`，spec SHA-256 `0c150109f5f6e422a30d8f37ce76cce202c64cbd4e4cc04d8805c340a66ae12c`；
> 合同 `hofvm-problem-contract-v2`；实现 `py/fvm_research/adapters/pf_rt_polygon_macro.py`；
> 产物 `probe/energy/pf-rt-polygon-macro/{spec.md,probe.py,report.md,results.json,verdict-num.json,verdict-lean.json,probe.log}`；
> 候选摘要 `research/energy/candidates/pf-rt-polygon-macro/README.md`；独立审计
> `research/lean/pf-rt-polygon-macro-audit-2026-12-18.md`。证据等级 E0+E1；Lean 仅代数桥。

| 实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么 |
|---|---|---|---|---|---|
| 拓扑/耳切/辅助三角化 | hanging/graded_hanging/voronoi_mixed/nonconvex_l_hanging；r=1,2 | 28/28 辅助审计通过；面积和 1；原始面映射；Voronoi L3 576 cells（固定 12 位恒等键，1156→1154 顶点，0–2 逐位一致） | 允许混合边数、非凸、共线/悬挂；无固定胞形限制 | 绿（E0 几何） | 排除“仍暗中要求三角形/四边形”或顶点重复导致 L3 崩溃 |
| 精确性（预注册 §7.3） | 3 族 × 4 边界 × r=1,2 × poly2_iso/aniso | r=2：24/24 通过（flux 4.2e-13–6.5e-12，pressure 2.2e-15–1.3e-13）；r=1：24/24 flux 红（0.284–1.518），pressure ~1e-2 为允许 P1 投影误差；poly1 诊断 48/48 通过（≤5.5e-14/2.7e-12） | r=1 二次压力通量精确目标在宏观 P1(K) 数学上不可达 | 绿（r=2）/红（r=1 目标） | 排除实现错误（poly1 精确）；保留预注册红行，不调参 |
| 守恒与参数纯度 | 三族四边界 poly2；任意状态/辅助内面/翻符号变异 | 16/16 守恒行通过（cell ≤3.3e-12，aux cancellation ≤8.9e-16）；翻边界通量符号 3.3e-12→0.955 红；构造器仅 `(degree,spec_hash)`，`quadrature_extra` 被拒；+4 仅诊断 helper，默认路径 0.0 | 结构守恒与 P4 空参数表；`T/B/f/constant-row` 独立复核 ~1e-14–1e-16 | 绿+红（变异） | 排除参数伪装、解上守恒、辅助面漏项 |
| SPD/核/内部活性 | nonconvex/hanging 小 patch；r=1,2；Dirichlet/mixed/Neumann | `W_ff` 正定；Dirichlet/mixed Schur 最小特征 >23；Neumann 恰一数值零模（≤3.4e-13），第二特征 ≥7.45，null cosine 1.0，gauge ≤1.9e-16；Gram SPD；r=2 最高模态扰动 1.09e-12→1.15e-2 破坏精确性 | 有限 patch SPD/核通过；Voronoi 高阶 `W_ff` cond ~1.6e8 由审计补充，未作 uniform 界 | 绿（有限诊断） | 排除把完整 KKT 当 SPD、把系数当矩值、内部模态空转 |
| 收敛（预注册 §7.6） | hanging 5 层；voronoi 4 层；r=1,2；四边界/C3；graded stress | 压力拟合 r=1 1.984/1.958、r=2 3.013/3.024（9/9 通过）；通量 r=1 0.990/0.983、r=2 2.004/1.991（9/9 红，差约 1 阶）；共形细 RT 诊断 r+1/r+1；graded r=1 2.127/1.109、r=2 3.385/2.152（无保证） | 压力 r+1 通过；通量 r+1 目标 miss，观测阶 r | 绿（压力）/红（通量目标） | 排除只在单一网格/边界的高阶假象；归因于宏观 P_r(K) 压力限制 |
| 压力 H1 误差（新增诊断） | 按网格分类：hanging 5 层、voronoi_mixed 4 层、graded_hanging 4 层；r=1,2；H1 = 压力破片 H1 范数 `sqrt(‖p_h−p‖²+‖∇(p_h−p)‖²)` | hanging 拟合：r=1 1.006、r=2 2.001；voronoi：r=1 0.995、r=2 1.990；graded stress：r=1 1.092、r=2 2.203 | H1 观测阶为 r；非预注册 E1 目标，主报告按 `h—L2—H1—阶` 分类列出 | 诊断（绿记录，非 E1 判定） | 排除“压力 L2 达到 r+1 就等于 H1 也达到 r+1”的误读；H1 与通量同阶 r |
| 灵敏度/表示 | +4 辅助求积；源项求积口径；Voronoi 条件数 | 最大 ΔP=2.74e-6、ΔQ=5.87e-5；poly2 ~1e-14–1e-13；装配载荷 vs testkit min_degree=8 非多项式差已记录（L trig 3.39e-5、L smooth 5.13e-4） | 固定公式，结果不依赖 +4 调参 | 绿+诊断 | 排除求积选择/残差口径造成的假红或假绿 |

**结论**：`schemeStatus=usable-in-scope / target limited`；**按当前锁定 spec 的预注册目标不能给“通过”**。
两条 hard blocker 为 B1（r=1 flux exactness 不可达）与 B2（flux order r+1 失败，观测 r）；均保留红行。
缺 candidate 验收的 mesh-uniform 稳定性、收敛根定理与任意多边形普适证明；Lean 仅
`MacroPressureSchur.lean` 的条件性代数桥（20 theorems，显式 hW/hB/hT 等假设，非收敛根）。
