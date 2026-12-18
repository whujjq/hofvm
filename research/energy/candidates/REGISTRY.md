# 能量格式候选登记表 · REGISTRY（dated snapshots; see current route assessment）

> 5 个构造者 × 互异角度的发散产物。spec 原件：`<id>/spec.md`；验证路径：`probe/energy/<id>/`
> （verdict 由 energy-format 工作流落盘，结论回填本表状态列）。
> 证据基线：`../smvfvm-recipe/`、`../mfd-survey/`、`../op1-hunt/`。
> 状态词汇：`待验证` / `通过` / `证伪` / `开放`（binder 挂起） / `可修`。
> **当前研究方向和可行性排序见 `../route-assessment.md`。** 本表含按轮次累积的历史快照，个别早期行可能与后续 closeout/verdict 重复或状态过期；当前判词以同 spec hash 的最新 `probe/energy/<id>/report.md`/closeout 为准，不要据较早行启动工作。

| id | 族 | 一句话定位 | 自报死穴（验证波靶点） | 状态 |
|---|---|---|---|---|
| hke-1 | 高阶环三角形·VEM 矩匹配 | 边矩组+泡矩，cell 局部 k 阶矩匹配重构 ∇p_K；几何无关 unisolvency 顶替 Eq.7 承重墙；P1 逐字保住、零参数 | 泡必要性被推翻 / 三角形 10×10 unisolvency 出零（自评低概率）；**求积掉阶**静默死点 | **refuted**（2026-12-14 波 3，域内反例/计数不可能性；salvage 见 FAILURES 索引） |
| hke-2 | 高阶环三角形·patch LSQ | 不扩自由度仍顶点值，两环加权 LSQ 任意网格 k 阶精确；P1 显式降级为全局守恒 | P2 联合零模 `nullity(A)=1` 无一般证明；退化 patch checkerboard/秩亏 | **refuted**（2026-12-14 波 3，域内反例/计数不可能性；salvage 见 FAILURES 索引） |
| fe-1 | 交叉项+面矩 enrichment | P2-exact Gram 能量，交叉系数由精确性唯一钉死（1D 锚 −1/(12h)）；对称=Hessian 免费 | 退化多边形 nullity≥2 / λ_min 随 h 衰减 | **refuted**（2026-12-14 波 3，域内反例/计数不可能性；salvage 见 FAILURES 索引） |
| fe-2 | 交叉项几何规则化 | 5×5 反例系数 → 显式伪逆公式 γ=W⁻¹Mᵀ(MW⁻¹Mᵀ)⁺b + 扰动闭式轨；从可行点变格式 | 对称不能纯局部化；M 扰动可逆性 | **refuted**（2026-12-14 波 3，域内反例/计数不可能性；salvage 见 FAILURES 索引） |
| aug-1 | 增广能量+静态凝聚·SIPG 型 | 凝聚内部梯度矩到单元平均，通量显式 F=η\|σ\|/h·[ū]−\|σ\|/2·n̂Λḡ | η 阈值随畸变漂移（**P4 沾参数**）；k≥2 核论证缺 unisolvency | **refuted**（2026-12-14 波 3，域内反例/计数不可能性；salvage 见 FAILURES 索引） |
| aug-2 | 增广能量+静态凝聚·LS 型 | 面支撑拟合缺陷+凸稳定项凝聚；旧格式死因（BΛR 非 Hessian）与"对称≠面局部"已显式推导 | 斜网格恒等式 Σ\|σ\|d⊗n̂=2\|K\|I 失效，patch test 大概率红 | **refuted**（2026-12-14 波 3，域内反例/计数不可能性；salvage 见 FAILURES 索引） |
| mim-1 | mimetic·CondDDR-k2 | DDR k=2 凝聚掉单元矩只留面矩；守恒=定义级恒等式；核刻画压成 ℚ 上秩判据 | 畸变胞腔伪模：核维数>1 或 A_cc 奇异 | **refuted**（2026-12-14 波 3，域内反例/计数不可能性；salvage 见 FAILURES 索引） |
| mim-2 | mimetic·SpecGram-k2 | MFD 谱界可判定化：σ*=1/10 显式有理 + 精确 LDLᵀ 证书，τ 由 argmax 唯一产生 | 畸变 δ→0.01 时 σ_* 崩向点态；LDLᵀ 分母膨胀 | **refuted**（2026-12-14 波 3，域内反例/计数不可能性；salvage 见 FAILURES 索引） |
| seed-1 | 反例推广·TensorQ | 1/4、1/12 系数 → 矩公式 k 族，Kronecker E=S_x⊗M_y+M_x⊗S_y 张量化到 Q_k | k≥3 高阶矩项不定号，PSD 赌稳定项；**族可能封顶 k=2** | **refuted**（2026-12-14 波 3，域内反例/计数不可能性；salvage 见 FAILURES 索引） |
| seed-2 | 反例推广·GeoRule-5 | 5×5 系数=精确解 t^{ex}=C⁺d + 19 维零空间修正（M_patch⁻¹b 闭式）；1D 影子 b=D₁ 即缺口补偿 | M_patch 可逆性无保证；**PD 点或靠非物理高频放大撑起** | **refuted**（2026-12-14 波 3，域内反例/计数不可能性；salvage 见 FAILURES 索引） |
| divmatch-rt | 反例修复·混合互补能量 | 修 mimetic-flux 死因：乘子 P₀→P_r（div 匹配），1/12 缺陷由 L² 正交精确归零；P_{r+1} 复现；P1=硬约束+共享 H(div) 自由度恒等反号 | 死因回归失败（1/12 仍在）；M2 h 一致核常数 binder | 待验证 |
| hdg-schur | 反例修复·增广+精确凝聚 | 修 aug-cond 死因：投影→逐胞精确变分最小（Schur）；HDG 单值数值通量；复现对任何 τ>0 精确（jump=0）；核恒等式 τ 无关（避开罚区间） | p=x² 回归失败（仍 ~1e-3）；M2 ∂E/∂λ=\hat q 恒等式符号核对 | 待验证 |
| wg-stab | 稳定项填核·弱梯度 WG | P2「被凸稳定项填掉」条款设计化：无稳定项核胖（k=1 三角形 ≥3 维），ρ 几何定标填到常数；ρ=0 变异灯 | P1 口径（解上反号 vs 恒等式）；与 mim-1 同族重叠 | 待验证 |

## 跨族共性风险（验证波 P2 主战场）

核/unisolvency（hke-2/fe-1/aug-1/mim-1 全预判此死）· 非正交网格一致性（aug-2/fe-2）·
均匀常数（mim-2）· 求积静默掉阶（hke 族，已埋变异灯）。

### 第二批（2026-12-14，4 新族 + 3 反例驱动修复件）

| id | 族 | 一句话定位 | 自报死穴（验证波靶点） | 状态 |
|---|---|---|---|---|
| mix-1 | 混合未知量·3 DOF | 平均+梯度矩全局，破碎 P1 能量+SIPG 面项；绕开均值反解断桥 | **dim 论证：3 DOF 只够 P1**（dim P₂=6>3）；方法=SIPG-DG(1) | 待验证 |
| mix-2 | 混合未知量·6 DOF 全矩 | P2 精确、L² O(h³)；**与 SIPG-DG(P2) 合同重合已证**（T 基变换） | 方法层新颖性=0；c₀≠ū 口径陷阱（非平行四边形胞） | 待验证 |
| dual-1 | 对偶 box·Delaunay | box 通量=能量梯度（cotan 恒等式）；富化走曲率矩（**bubble 白干已证**） | 高阶上限（基底 1 阶/富化 2 阶）；Delaunay 假设 | 待验证 |
| dual-2 | 对偶 box·一般多边形 | 胞平均+交叉项两锚（γ^⊥ 修非正交、γ^curv=1/12h 补纯两点缺口） | 纯两点连 P₁ 都不保（漏项 λ\|σ\|(g·t)tanψ）；交叉项系数一般性 | 待验证 |
| lsf-1 | 残差能量·纯 LSFEM | E=∫(div(Λ∇p)−f)²+面跳项 | **设计层证否：常数盲性 ∂E/∂ū≡0，F≡0 缺陷通量**；核 dim≥2k+1 | 待验证（预期证伪） |
| lsf-2 | 残差能量·守恒增强 | 独立面通量+硬平衡约束 | 同上结构性证否：物理通量只活在约束层，进不了能量梯度 | 待验证（预期证伪） |
| cart-1 | 结构网格紧致·4 阶 | P₄×P₄ 逐单元精确、5 点核、解唯一；符号闭式 ρ=t(1260+420t−189t²−65t³)/630>0；显式面通量 c=(259/288,5/32,−119/1440,13/2016)；P₂ 截断=op1 反例 B（管线自校验） | 2D 面通量 patch 施工（截断提示）；仅 Cartesian | 待验证（**独立抽查绿**：reports/evidence/cart1_spotcheck.out；裁决 partial，边界/荷载 OPEN，见 reports/energy-workflow-audit-2026-12-14.md §5） |
| cart-2 | 结构网格紧致·6 阶 | 7 点核、w=3 唯一、符号可证正、P₆ 逐单元精确 | 同族风险；宽 stencil | 待验证 |
| divmatch-rt | 反例驱动修复·互补能量 | div 匹配 RT 有限体积元法（乘子对齐 div RT_r） | 物理 RT 到 Lean 几何桥、边界/荷载、一般谱界；当前未建立面通量等于面差能量梯度 | **usable-in-scope FVE reference / requested contract open**（有界结构化 quad/tri、常系数、r=1/2 数值复跑通过；全 Dirichlet（弱，非齐次 patch/齐次收敛）与齐次纯 Neumann；Lean 抽象内核；弱形式推导本身不作否决理由；不主张新颖；锁定 spec sha256 c6de7013…） |
| hdg-schur | 反例驱动修复·静态凝聚 | HDG 面迹能量+精确静态凝聚（修 aug-cond 投影死因） | — | **refuted**（2026-12-14：τ 定标损阶 k=1≈0；包络恒等式 Lean ¬P；对称白送 5.3e-3） |
| wg-stab | 反例驱动修复·稳定项填核 | 弱 Galerkin 弱梯度能量+几何定标凸稳定项 | — | **refuted**（2026-12-14：P1 恒等式反号假，k=0 反例；数值误报绿=W4 断言降格标本） |
| cm-sipg-p1 | 单元矩坐标基线 | 单元平均 + 两个一阶中心矩参数化分片 P₁；能量写成 SIPG 双线性型，作为实现/等价性基线 | **与 SIPG(P₁) 基变换等价，不主张新颖**；惩罚 4 的一般 coercivity 未证 | 有限 patch + 小网格数值已验证；一般性质开放 |

**第二批判前发现（跨族）**：残差能量与「通量=∂E/∂u」蓝图**结构性互斥**（常数盲性）——能量必须对
常数模有正确响应，梯度型能量是必经之路；「矩全局= DG」已有构造级证明（mix-2）。

### 第三批（2026-12-14，energy-format round=1 构造者；契约口径 z=G_h u / φ=∂E/∂z / r=G_h^Tφ）

| id | 族 | 一句话定位 | 自报死穴（验证波靶点） | 状态 |
|---|---|---|---|---|
| wex-1 | 面-面交叉项·W 空间 SDP 设计 | A=D_h^T W_h D_h 作 ansatz：W 由精确性行 + max-c*/min‖W‖ 两阶段凸规划唯一选定；对称/核=常数/恒等反号构造免费；均匀稳定=W⪰cW_ref 证书（广义特征值口径）；分层精确性阶梯 + Farkas 边界红灯（宽度不对称 1D 通量级不主张） | ①能量+通量行联立在高畸变 patch 不可行（降级可活）②c* 随畸变→0（格式死）③边界行掉阶 ④min-norm 压不住系数病态 | 待验证 |
| anq-1 | 结构网格·全张量 Λ Q_k 混合块 | 统一 Gauss-梯度构造 E=Σ_K𝔊_K[(∇R_Ku)ᵀΛ(∇R_Ku)]：混合块 W^{xy} 自动产生（cart-1 a3 留白的旋转各向异性独立候选）；核=Λ-椭圆性+Gauss 正权；稳定常数 [λ_min,λ_max] 闭式 h 无关；荷载/边界给构造+红灯（cart-1 §5/§6 OPEN） | ①2D 通量精确不成立（降级能量级）②边界行掉阶 ③k=3 族 PSD 破（封顶 k=2）④符号比随 ρ=h_x/h_y 病态 | 待验证 |

**第三批去重声明**：wex-1 与 dual-2/fe-2/seed-2 同属面跳跃交叉能量族，mathematically new = ①γ↦W 换元
（对称/核构造化，fe-2 雾区①消解）②均匀稳定 SDP 证书（op1-hunt §7.5②/fe-2 F5 病态封死、ring-hi1 归一化死因封死）
③精确性分层 + Farkas 边界回归红灯；若裁决判同族微调则撤。anq-1 为 seed-1 的 λ_xy=0 超集（对账回归 F8），
新点 = 混合块构造 + 混合块下核/稳定论证 + 全 Λ 系数类。

### 参考基线（非候选，不进验证波）

| id | 族 | 一句话定位 | 自报死穴（验证波靶点） | 状态 |
|---|---|---|---|---|
| cm-sipg-p1 | 等价性筛除基线 | 胞矩（均值+2 一阶中心矩）坐标下的 SIPG(P1)——**基变换等价已证，无新颖性主张**；用途=对新候选做算子等价筛除（Gate 0）+ 工作流测试载具；spec_id=cm-sipg-p1-v1，SHA-256 锁定 | 惩罚 4 无规范推导（P4 开）；仅 E1 数值证据；无 Lean | **基线已验证**（我方复跑：patch 恒等/变异杀红/收敛 1.15→1.87 逐位复现，2026-12-14） |

### round-3（2026-12-14，按 possible-energy-definitions 简报；边界+荷载一等公民、稳定证书强制、P3 三分立）

| id | 族 | 一句话定位 | 自报死穴（验证波靶点） | 状态 |
|---|---|---|---|---|
| r3g-1′ | （salvage）对偶荷载版 | 矩荷载改对偶 ℓ\*=T^{-T}(∫f·t^γ)（1e-15 翻绿已实测）+ scope 裁剪 | W_h≻0 阶段一 SDP 承重（min-distance 解 M 块奇异） | 待构造 |
| r3g-1 | incidence-coupled Gram·基线 | z=[Dū;m] 全局 Gram，r=D^TF̂ 构造恒等；z=Dū 逐字约定（边界行 ĝ−ū_K）消灭 wex-1 符号滑移类；两阶段凸规划补全+广义谱证书强制 | 强制行组（能量+残差+矩行）在最小稀疏/畸变 patch Farkas 不可行 | refuted**（invalid/E0：荷载非对偶，W 无关矛盾） |
| r3g-2 | incidence-coupled Gram·边界能量项 | W=W_int+W_∂ | — | **refuted**（invalid/E0：对称 W×非自伴荷载不相容；W_∂ 被 F10 证无用）→ salvage r3g-3=自伴化配对 |
| r3t-1 | Cartesian 全张量 Λ 张量积 | anq-1 正统接班（主张三分立+边界三分解+deg≥2k） | B1 边界通量脱离严格能量梯度；Dirichlet 末段阶数 0.845/0.830/0.662；B2 已测支持欠定 | **周期原型 / target not met**（局部 Q₂ 能量与采样核/谱通过；周期观测阶约 2；不宣称完成 Dirichlet FVM） |
| r3g-1p/r3g-3（salvage 屏幕） | incidence-coupled Gram·dual-load 修复 | ℓ*=T^{-T}ℓ0 后 R_a/R_b 行组精确可行性（1D n=1..4、2D 1×1 全 Dirichlet P2） | 1D 一致但强制 `W[m2,m2]=0`（永不正定）；2D 不一致（rank 39/40，Farkas） | **refuted/infeasible at E0**（`probe/energy/r3g-salvage/report.md`；仅定义级：去掉常矩坐标 + 2D 面矩/精确边界泛函后再重测；不跑 SDP/大 patch） |

### round-4（2026-12-16）：parameter-free 方向与混合 RT/FVE

> 2026-12-16 用户澄清：cell moments 非必选；P4 零调参为硬红线；LP 是充分性工具而非
> 收敛阶前提；核心为局部守恒、SPD/核与有解易解。旧 LS+SIPG 罚参数 Lean 树已归档隔离。

| id | 族 | 一句话定位 | 自报死穴（验证波靶点） | 状态 |
|---|---|---|---|---|
| pf-rt-tri | 混合 RT/FVE 互补能量（无参数） | 共享 RT_r 面通量矩 + 胞压力 P_r 矩 + 硬 div 匹配；W=∫Λ⁻¹φᵢ·φⱼ；完整 Dirichlet/Neumann/混合/pure-Neumann gauge；仿射三角形（含合同 kershaw/sine 对角三角化）；无任何罚/稳定化参数 | 一般非仿射四边形/多边形、误差定理、网格一致条件数、物理 Lean 桥、C4；新颖性不主张（标准 mixed RT/FVE） | **usable-in-scope / target limited**（spec sha256 `056d7308b43732d6d3a9e1fc0e3acb49ded7710a6f52f64dfecdba99574a544b`；r=1 观测二阶、r=2 观测三阶；所有 4 边界×poly2 精确通量复现；小 patch SPD/核；36 py tests 全绿；E0+E1；`probe/energy/pf-rt-tri/`） |
| pf-rt-quad | 张量积 RT/FVE 互补能量（无参数，真四边形） | 参考正方形 RT_r(Q)=Q_{r+1,r}×Q_{r,r+1}、压力 Q_r=Q_{r,r}、bilinear Piola；W=∫Λ⁻¹φᵢ·φⱼ；真非仿射 kershaw/sine 四边形（无三角化）；完整四边界+pure-Neumann gauge；无 tuning 参数 | 一般多边形/曲边/3D/C4、误差/inf-sup/一致条件数定理、非仿射精确积分、物理 Lean 桥；新颖性不主张（标准张量积 RT/Piola） | **usable-in-scope / target limited**（spec sha256 `b48b1d086a9c92217c9fa93f5e78803b173dd1e4d516ee714e49d118487da70a`；r=1 约二阶、r=2 约三阶；E0+E1；四边界/C3；39 py tests 全绿；`probe/energy/pf-rt-quad/`） |

**2026-12-16 多边形扩展 E0 审计：** 当前 `pf-rt-tri` 有三角形边数门禁；一般凸多边形
多项式 `V_r` 约需 `n_e≤r+3`（五边形 r=1、六边形 r=1/2 面矩秩不足）。MFD 局部代数
可在五/六边形闭合，但其自由 `μ_E` 与 P4 空参数冲突（`μ=tr(M0)` 与 `2μ` 均 SPD/一致但不同）。
三角化后处理不是多边形胞 P_r 格式。当前无 E1 多边形收敛数据；见
`probe/energy/pf-rt-polygon/` 与 `research/lean/polygon-feasibility-audit-2026-12-16.md`。

### round-5（2026-12-18）：顶点型质心对偶格式

| id | 族 | 一句话定位 | 自报死穴（验证波靶点） | 状态 |
|---|---|---|---|---|
| pf-rt-vertex-dual | 原始顶点持有的质心对偶 RT/FVE（无参数） | 每原顶点一个对偶四边形；内部/边界/角分别由四中心、两中心+两边中点、角+两中点+中心构造；复用张量积 RT/Piola 与 Q_r 压力；共享面矩和真实内部矩；四边界+pure-Neumann gauge | 一般网格覆盖、网格一致 SPD/inf–sup/Poincaré、物理 RT/Piola Lean 全桥、收敛根定理、独立审查；不主张标准 RT 的新颖性 | **usable-in-scope / target limited**（spec sha256 `15873fa8728e556fe9d510f6aded379b9f8aa58bc461fb59197a93080a227a71`；r=1/r=2 观测约二/三阶；E0+E1；Lean 仅一原胞 E2 面积/反号/任意状态平衡；45 py tests 全绿；`probe/energy/pf-rt-vertex-dual/`） |

### round-6（2026-12-18）：cell-centered 一般多边形宏观 RT/FVE

| id | 族 | 一句话定位 | 自报死穴（验证波靶点） | 状态 |
|---|---|---|---|---|
| pf-rt-polygon-macro | cell-centered 宏观多边形 RT/FVE（无参数） | 原始直边简单多边形（混合边数、非凸、共线/悬挂显式保留）保留 P_r(K) 压力块为守恒中心；固定 ear-clipping 辅助三角化承载 RT_r/Piola 通量；`B_macro=B_fine T`、`f_macro=T^T f_fine`；无稳定化/罚/调参；四边界+pure-Neumann gauge | **两条预注册目标红**：r=1 二次压力通量 exactness 不可达（宏观 P1 空间不足）；通量观测阶为 r（压力 r+1），E1 flux r+1 对 r=1,2 均失败；无 mesh-uniform 稳定性/收敛根定理；Lean 仅条件性 Schur/transfer 代数桥；不主张新颖性 | **usable-in-scope / target limited**（spec sha256 `0c150109f5f6e422a30d8f37ce76cce202c64cbd4e4cc04d8805c340a66ae12c`；12/12 probe sections，partial=false；r=2 精确性/守恒/SPD 通过；15 unittest OK with 1 expected failure；Lean 20 theorems 标准三公理 + 变异 KILLED；`probe/energy/pf-rt-polygon-macro/`、`HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean`、独立审计 `research/lean/pf-rt-polygon-macro-audit-2026-12-18.md`） |

**验证波结论：** 数值证据与 Lean 代数桥内部一致、可复跑；但按当前锁定 spec 的 §7.3/§7.6 验收目标
**不能判通过**。若继续该方向，先决策：修订 flux exactness/order 目标（记录 consistency 降阶）或重设计
宏观压力/通量空间；不得用调参、删失败网格或改阈值掩盖红行。
