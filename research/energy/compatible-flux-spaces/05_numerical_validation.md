# 05 数值验证：凸多边形的局部精确代数、能量诊断与最小 manufactured-solution 试验

日期：2026-12-16。范围：在三角形、四边形、五边形、六边形和不规则凸多边形上
补充/复核候选局部通量空间的精确代数事实；对已有可运行实现的两个候选
（triangle RT_1、quad tensor RT_1）做局部能量矩阵诊断和小型多项式
manufactured-solution 试验。**未修改**任何现有 adapter、spec、README 或账本；
本文件与 `05_artifacts/` 是本任务的全部新增内容。

证据分级严格按 README 约定：

- **E0**：精确有理算术事实（秩、精确矩阵、Sylvester 顺序主子式 SPD 证书、
  精确一致性恒等式）；
- **E1**：浮点特征值/条件数、逐胞浮点 W 诊断、求解器上的
  manufactured-solution 误差；
- **E0/E1 都不是收敛定理**；数值特征值不作为 SPD 证明。

## 0. 结论摘要

1. **triangle RT_1、quad tensor RT_1 的局部 DOF 满秩、边界面矩满射与散度满射
   均通过精确有理算术复核（E0）。**
   - triangle RT_1：`dim=8`，面矩泛函 6 个，边界 trace 秩 6，interior kernel
     dim 2，全 DOF 矩阵秩 8，`div` 秩 3（满射到 `P_1`）。
   - quad tensor RT_1（`Q_{2,1}×Q_{1,2}`，双线性 Piola）：`dim=12`，面矩泛函
     8 个，边界 trace 秩 8，interior kernel dim 4，全 DOF 矩阵秩 12，
     `div` 秩 4（满射到 `Q_{1,1}`）。
2. **多项式 `V_r=(P_r)^2+xH_r` 的边界容量障碍在五、六边形及两个不规则凸多边形
   上再次得到精确秩证书（E0）：**
   - 五边形 `r=1`：面矩 10 个，秩 8（缺 2）；六边形 `r=1`：面矩 12 个，秩 8
     （缺 4）；不规则五/六边形同样为 8。
   - 六边形 `r=2`：面矩 18 个，秩 15（缺 3）；五边形 `r=2` 恰好 15=15 且满秩，
     但 interior kernel dim 0（无内部通量 DOF），只是局部秩事实。
   - 所有测试中 `div` 秩均等于 `dim P_r`（满射）；障碍是**边界面矩空间容量**，
     不是 `div` 像。
3. **MFD r=1 局部构造在三角、四边、五边、六边及不规则五/六边形上精确闭合
   （E0）**：`dim X = 3 n_e + 2`，`rank(DIV)=3`，`ker(DIV)=dim X-3`，
   `N^T R` 顺序主子式全正，`M_0 N=R`；`M(μ*)=M_0+μ*(I-N(N^T N)^{-1}N^T)`、
   `M(2μ*)` 都精确 SPD 且两者不同（`μ*=tr(M_0)`）。这是 MFD 局部代数闭合，
   同时是 **P4 自由 `μ` 冲突**的精确证书，不是全局格式或收敛证明。
4. **两个已有可行的局部能量矩阵 W 精确 SPD（E0），浮点条件数仅作诊断（E1）。**
   参考三角形/正方形（`Λ=2I` 和合同各向异性 `Λ=[[5/2,7/10],[7/10,1]]`）上，
   8×8 与 12×12 精确有理 W 的顺序主子式全部为正；浮点条件数分别为
   60.82/130.43（tri）与 223.82/592.85（quad）。精确参考 W 与 adapter 的浮点
   `_local_W` 在参考胞上逐元一致（最大相对差 ≤ 8.64×10⁻¹⁶）。
   真实网格逐胞浮点 W 的最小特征值均为正、最大条件数 125.70–906.10（E1），
   不作为 SPD 证明。
5. **两个已有 adapter 的小型多项式 manufactured-solution 试验（E1）通过：**
   - triangle r=1：`poly2_iso`/`poly2_aniso` 的 flux L2 误差 2.12×10⁻¹⁴ /
     1.16×10⁻¹⁴；压力 L2 误差 3.595×10⁻³ / 5.663×10⁻³（r=1 压力空间 `P_1`
     不包含二次函数，属允许投影误差）；r=2 压力/通量误差量级 10⁻¹⁵/10⁻¹³。
   - quad r=1（`kershaw` 真非仿射四边形与 `square-quad` 仿射对照）：flux L2
     误差 2.86×10⁻¹⁴/3.73×10⁻¹⁴（kershaw）与 2.17×10⁻¹⁴/1.88×10⁻¹⁴
     （square）；压力 L2 误差 6.472×10⁻³/7.189×10⁻³ 与 5.629×10⁻³/
     6.670×10⁻³；r=2 压力/通量误差量级 10⁻¹⁴/10⁻¹²。
   这些是**多项式复现/求解器精度观测**，不是收敛阶或收敛定理。
6. **五/六/不规则凸多边形没有可用的全局实现**：本任务只给出局部精确实验和
   最小试验设计，没有多边形收敛数据，也没有伪造任何 E1 速率。

## 1. 输入、产物与复跑命令

先读的固定输入：

- `research/energy/compatible-flux-spaces/README.md`
- `probe/energy/pf-rt-polygon/{probe.py,report.md,results.json}`
- `research/lean/polygon-feasibility-audit-2026-12-16.md`
- `py/fvm_research/adapters/pf_rt_tri.py`、`pf_rt_quad.py`
- `research/energy/candidates/pf-rt-tri/spec.md`、`pf-rt-quad/spec.md`
- `research/energy/literature/notes/{mfd.md,rt-divmatch.md}`

本任务产物（均在 `05_artifacts/`）：

| 文件 | 内容 |
|---|---|
| `local_rank_probe.py` | 可复跑探针：精确有理积分/秩、精确 W、Sylvester 证书、MFD 构造、浮点诊断、manufactured 试验 |
| `results.json` | 机器可读汇总：候选表、精确 W 矩阵、MFD 证书、浮点诊断、manufactured 结果 |
| `exact_mfd_matrices.json` | 每个多边形上 MFD r=1 的精确 `N,R,NtR,M0,P,M(μ*),M(2μ*)` 矩阵（字符串形式有理数） |
| `probe.log` | 本次运行日志 |

复跑命令（工作目录 `/Users/jage/AI/hofvm`）：

```sh
~/miniconda3/envs/py312/bin/python \
    research/energy/compatible-flux-spaces/05_artifacts/local_rank_probe.py
```

环境（日志记录）：Python 3.12.13，SymPy 1.14.0，NumPy 2.5.2。本次运行耗时
约 16.4 s。

## 2. 局部精确实验（E0）

### 2.1 测试多边形与积分口径

所有多边形取有理坐标、严格 CCW 凸；面积/多项式积分用顶点 0 的扇形三角化做
精确有理积分，秩由 SymPy 精确有理行化简得到。测试多边形：

| 名称 | 顶点（CCW） |
|---|---|
| `triangle` | (0,0),(1,0),(0,1) |
| `quad_affine` | (0,0),(1,0),(1,1),(0,1) |
| `quad_nonaffine` | (0,0),(2,0),(3,1),(0,2) |
| `pentagon` | (0,0),(2,0),(3,1),(1,3),(0,2) |
| `pentagon_irregular` | (0,0),(3,0),(4,2),(2,5),(-1,1) |
| `hexagon` | (0,0),(2,0),(3,1),(2,3),(0,3),(-1,2) |
| `hexagon_irregular` | (0,0),(3,0),(4,3/2),(3,3),(1,4),(-1,2) |

多项式候选 `V_r(K)=(P_r)^2+xH_r`（`dim=(r+1)(r+3)`）用：

- 边界面矩：每条边 `l=0..r` 的 `∫_e (v·n)L_l(2t-1)dt`，未归一化外法向
  `(dy,-dx)`；
- interior 泛函：两个分量对总次数 `≤ r-1` 单项式的体积矩；
- 散度矩阵：`div: V_r → P_r` 的单项式系数矩阵。

说明：对五/六边形 `r=1`，面矩泛函数超过空间维数，边界映射是**单射但不满射**；
表中 `interior_kernel_dim = dim V_r - rank(face)` 为 0 并不表示"面矩可任意指定"，
恰恰表示该 8 维空间无法容纳 10/12 个独立面矩。`full_dof_matrix_rank` 为
face+interior 全部泛函堆叠矩阵的秩（最大为 `dim V_r`）。

### 2.2 `V_r` 精确秩表

`r=1`：

| 多边形 | dim `V_1` | 面矩数 | rank boundary trace | interior kernel dim | full DOF rank | rank div→`P_1` | 结论 |
|---|---:|---:|---:|---:|---:|---:|---|
| triangle | 8 | 6 | 6 | 2 | 8 | 3 | 满面矩 |
| quad_affine | 8 | 8 | 8 | 0 | 8 | 3 | 满面矩 |
| quad_nonaffine | 8 | 8 | 8 | 0 | 8 | 3 | 满面矩（adapter 仍拒绝） |
| pentagon | 8 | 10 | **8** | 0 | 8 | 3 | **缺 2** |
| pentagon_irregular | 8 | 10 | **8** | 0 | 8 | 3 | **缺 2** |
| hexagon | 8 | 12 | **8** | 0 | 8 | 3 | **缺 4** |
| hexagon_irregular | 8 | 12 | **8** | 0 | 8 | 3 | **缺 4** |

`r=2`：

| 多边形 | dim `V_2` | 面矩数 | rank boundary trace | interior kernel dim | full DOF rank | rank div→`P_2` | 结论 |
|---|---:|---:|---:|---:|---:|---:|---|
| triangle | 15 | 9 | 9 | 6 | 15 | 6 | 满面矩 |
| quad_affine | 15 | 12 | 12 | 3 | 15 | 6 | 满面矩 |
| quad_nonaffine | 15 | 12 | 12 | 3 | 15 | 6 | 满面矩 |
| pentagon | 15 | 15 | 15 | 0 | 15 | 6 | 面矩恰好满秩；无内部通量 DOF |
| pentagon_irregular | 15 | 15 | 15 | 0 | 15 | 6 | 同上 |
| hexagon | 15 | 18 | **15** | 0 | 15 | 6 | **缺 3** |
| hexagon_irregular | 15 | 18 | **15** | 0 | 15 | 6 | **缺 3** |

结论：所有测试中 `rank div = dim P_r`，即散度像满射；五/六边形 `r=1` 与六边形
`r=2` 的障碍是**边界法向矩映射的秩亏**，由必要维数条件
`n_e(r+1) ≤ (r+1)(r+3) ⇔ n_e ≤ r+3` 直接预见并在两个不规则例上复核。
五边形 `r=2` 的面矩满秩不能推出稳定性、inf-sup 或收敛。

### 2.3 quad tensor RT_1（参照正方形）

参考正方形 `[0,1]^2` 上取
`RT_1(Q)=Q_{2,1}×Q_{1,2}`，`dim=3·2+2·3=12`；四条参考边每边 2 个面矩
（共 8 个），内部 4 个 flux 矩。精确结果：

| 量 | 值 |
|---|---:|
| dim space | 12 |
| face functionals | 8 |
| rank boundary trace | 8 |
| interior kernel dim | 4 |
| full DOF matrix rank | 12 |
| rank div → `Q_{1,1}` | 4 |
| face unisolvent / full square | true / true |
| div surjective | true |

对任意非退化直线边凸四边形，双线性映射是一个线性同构；参考正方形上的这些
秩由此保持不变（adapter 实际实现也用参考元 + 双线性 Piola/有理求积）。
注意：总次数多项式空间 `V_1=(P_1)^2+xH_1` 在四边形上 dim=8，与 tensor RT_1
的 dim=12 是**不同空间**；上表同时列出两者正是为了区分这一点。`quad_nonaffine`
上的 tensor RT_1 由参考正方形代表，逐胞浮点 W 诊断见 §3.2。

### 2.4 MFD r=1 局部构造

按 `mfd.md` §A.2–A.3：`Q_K=P_1`（dim 3），每边 `deg≤2` 法向 flux 矩 3 个
（共 `3n_e`），胞内 flux 矩 2 个（对 `∇P_1`），所以
`dim X=3n_e+2`。在全部七个多边形上精确构造 `DIV,N,R`，结果：

所有多边形的 `rank(DIV)=3`、`ker(DIV)` 维数 `=dim X-3`、`N^T R` 精确对称且
顺序主子式全正、`M_0 N=R`、`M(μ*)` 与 `M(2μ*)` 都精确 SPD 且两矩阵不同。
精确的 `rank_N=9`（`P_3` 非恒定单项式 9 个）在所有例上相同。逐例数值：

| 多边形 | 面 DOF | 胞 flux DOF | dim X | rank DIV | ker DIV dim | projection rank |
|---|---:|---:|---:|---:|---:|---:|
| triangle | 9 | 2 | 11 | 3 | 8 | 2 |
| quad_affine | 12 | 2 | 14 | 3 | 11 | 5 |
| quad_nonaffine | 12 | 2 | 14 | 3 | 11 | 5 |
| pentagon | 15 | 2 | 17 | 3 | 14 | 8 |
| pentagon_irregular | 15 | 2 | 17 | 3 | 14 | 8 |
| hexagon | 18 | 2 | 20 | 3 | 17 | 11 |
| hexagon_irregular | 18 | 2 | 20 | 3 | 17 | 11 |

这里 `boundary trace rank = 面 DOF`、`interior kernel dim = 胞 flux DOF`、
`full DOF matrix rank = dim X` 是 MFD 空间**按 DOF 定义**的直接结论：MFD
不先固定一个多项式空间再取矩。**非平凡精确秩是 `rank(DIV)=3`、`N^T R` SPD
以及 `M_0 N=R`。** 作为补充诊断，把同一组 DOF 泛函作用在 `(P_3)^2`（dim 20）
上时，精确秩随几何而变：三角形/五边形/不规则五边形给出 ambient full 秩
11/17/17，对称六边形为 17（face 秩 17<18，full 17<20），不规则六边形为
face 秩 18、full 秩 20。
这说明不能把 MFD 空间直接等同于 `(P_3)^2` 的规范多项式子空间；它不改变
MFD 的 DOF 定义或上述精确证书。

`μ*=tr(M_0)` 的精确有理数（完整值见 `results.json`）：

- pentagon：`1598192869976048929/85524588149133000`（≈18.686940）；
- hexagon：`13858573064962571010491/548903171990419803000`（≈25.247755）；
- pentagon_irregular ≈40.225407，hexagon_irregular ≈35.736186
  （精确分数见 `results.json`）。

`M(μ*)` 的浮点特征值/条件数仅作诊断（精确 SPD 由上述顺序主子式证书给出）：

| 多边形 | `min eig` | `max eig` | `cond(M(μ*))` |
|---|---:|---:|---:|
| triangle | 3.890862×10⁻² | 5.796626 | 148.980 |
| quad_affine | 8.210917×10⁻² | 6.713848 | 81.767 |
| quad_nonaffine | 5.058444×10⁻² | 14.895371 | 294.465 |
| pentagon | 9.219886×10⁻² | 20.593261 | 223.357 |
| pentagon_irregular | 7.122966×10⁻² | 48.912689 | 686.690 |
| hexagon | 1.215702×10⁻¹ | 29.541175 | 242.997 |
| hexagon_irregular | 1.240279×10⁻¹ | 43.326714 | 349.331 |

## 3. 局部能量矩阵诊断

### 3.1 参考胞精确 W（E0）与精确/浮点对照

在 repo 现有 `build_reference("tri",1)` / `build_reference("quad",1)` 的
RT_1 对偶基与 DOF 顺序下，对参考三角形 `(0,0),(1,0),(0,1)` 和参考正方形
`[0,1]^2` 精确计算
`W_{ij}=∫_K (Λ^{-1} φ_j)·φ_i dx`。`Λ` 取合同问题中的
`poly2_iso: 2I` 与 `poly2_aniso: [[5/2,7/10],[7/10,1]]`。结果：

| 候选/胞 | Λ | dim | 精确对称 | 精确 SPD（顺序主子式） | 浮点 min eig | 浮点 max eig | 浮点 cond |
|---|---|---:|---|---|---:|---:|---:|
| triangle RT_1 | `2I` | 8 | 是 | 是（全正） | 2.683104×10⁻² | 1.631778 | 60.817 |
| triangle RT_1 | `poly2_aniso` | 8 | 是 | 是（全正） | 2.705000×10⁻² | 3.528109 | 130.429 |
| quad tensor RT_1 | `2I` | 12 | 是 | 是（全正） | 4.088942×10⁻² | 9.151760 | 223.817 |
| quad tensor RT_1 | `poly2_aniso` | 12 | 是 | 是（全正） | 3.842472×10⁻² | 22.780260 | 592.854 |

**证据边界**：SPD 证明是精确有理顺序主子式全正（E0）；列出的特征值/条件数是
把精确矩阵转成 float 后的数值诊断（E1），不能替代 SPD 证明。完整精确矩阵在
`results.json` 的 `exact_reference_energy[*].W_exact`（字符串有理数矩阵）。

与实现的交叉检查：同一参考胞、同一 `Λ` 下，精确 W 与
`PFRTTriAdapter._local_W` / `PFRTQuadAdapter._local_W` 的浮点 W 逐元比较，
最大相对差分别为 `1.95×10⁻¹⁷`（tri, iso）、`1.31×10⁻¹⁶`（tri, aniso）、
`8.64×10⁻¹⁶`（quad, iso）、`5.95×10⁻¹⁶`（quad, aniso），见
`results.json` 的 `exact_vs_adapter_reference_W_cross_check`。这确认精确矩阵
确实对应 adapter 的基/DOF 顺序，而不是另取了一套空间。

### 3.2 真实网格逐胞浮点 W（E1，仅诊断）

对已有 adapter 的 level 0 小网格逐胞计算浮点 W 的特征值与条件数：

| 网格（family, level, r） | 胞数 | 问题 | min eig | max eig | max cond | max 对称误差 |
|---|---:|---|---:|---:|---:|---:|
| triangular, 0, 1 | 32 | `poly2_iso` | 2.648309×10⁻² | 3.328916 | 125.700 | 2.78×10⁻¹⁷ |
| triangular, 0, 1 | 32 | `poly2_aniso` | 3.854982×10⁻² | 5.125466 | 132.957 | 2.22×10⁻¹⁶ |
| kershaw, 0, 1 | 16 | `poly2_iso` | 3.661196×10⁻² | 12.177848 | 322.085 | 0 |
| kershaw, 0, 1 | 16 | `poly2_aniso` | 2.874029×10⁻² | 33.555212 | 906.104 | 0 |
| sine, 0, 1 | 16 | `poly2_iso` | 2.754336×10⁻² | 14.118645 | 512.597 | 0 |
| square-quad, 0, 1 | 16 | `poly2_iso` | 4.088942×10⁻² | 9.151760 | 223.817 | 0 |

所有逐胞浮点最小特征值为正；对真非仿射四边形（kershaw/sine），W 的被积函数
含 `1/det J`，adapter 用固定张量 Gauss 阶数 `n=2r+8` 求积，且这里没有任何
精确 SPD 证明或网格一致条件数证明。表中正特征值只是 E1 诊断。

## 4. 多项式复现 / manufactured-solution 试验（E1）

只使用现有可运行 adapter，做小型单项多项式制造解（`u_ex∈P_2`，常系数
`Λ`），不改变算法，不报告收敛阶。令 `q*=-Λ∇u_ex`（对 `u_ex∈P_2` 是线性
向量场），在 `poly2_iso` / `poly2_aniso` 下：

### 4.1 triangle RT_1（`triangular` level 0，32 胞，Dirichlet）

| r | 问题 | 压力 L2 | 通量 L2 | KKT 相对残差 |
|---:|---|---:|---:|---:|
| 1 | `poly2_iso` | 3.595×10⁻³ | 2.119×10⁻¹⁴ | 5.52×10⁻¹⁶ |
| 1 | `poly2_aniso` | 5.663×10⁻³ | 1.158×10⁻¹⁴ | 3.75×10⁻¹⁶ |
| 2 | `poly2_iso` | 1.936×10⁻¹⁵ | 1.020×10⁻¹³ | 2.23×10⁻¹⁵ |
| 2 | `poly2_aniso` | 3.754×10⁻¹⁵ | 1.490×10⁻¹³ | 4.09×10⁻¹⁵ |

`r=1` 的压力 L2 非零是 `Q_K=P_1` 对二次函数的投影误差（spec 允许）；通量
复现到浮点舍入。`r=2` 的 `P_2` 压力与 RT_2 通量均复现到求解器浮点容差。

### 4.2 quad tensor RT_1（`kershaw` 真非仿射 level 0，16 胞；`square-quad` 仿射对照，16 胞，Dirichlet）

| 网格 | r | 问题 | 压力 L2 | 通量 L2 | KKT 相对残差 |
|---|---:|---|---:|---:|---:|
| kershaw | 1 | `poly2_iso` | 6.472×10⁻³ | 2.857×10⁻¹⁴ | 3.88×10⁻¹⁶ |
| square-quad | 1 | `poly2_iso` | 5.629×10⁻³ | 2.165×10⁻¹⁴ | 6.49×10⁻¹⁶ |
| kershaw | 1 | `poly2_aniso` | 7.189×10⁻³ | 3.729×10⁻¹⁴ | 1.59×10⁻¹⁵ |
| square-quad | 1 | `poly2_aniso` | 6.670×10⁻³ | 1.882×10⁻¹⁴ | 7.90×10⁻¹⁶ |
| kershaw | 2 | `poly2_iso` | 4.269×10⁻¹⁴ | 2.445×10⁻¹² | 4.48×10⁻¹⁴ |
| square-quad | 2 | `poly2_iso` | 5.731×10⁻¹⁴ | 3.320×10⁻¹² | 2.00×10⁻¹⁴ |
| kershaw | 2 | `poly2_aniso` | 1.627×10⁻¹³ | 5.214×10⁻¹² | 1.24×10⁻¹³ |
| square-quad | 2 | `poly2_aniso` | 6.453×10⁻¹⁴ | 3.115×10⁻¹² | 7.70×10⁻¹⁴ |

说明：

- quad tensor RT_1 的 `r=1` 物理空间含总次数 ≤1 的常向量多项式，故对
  `u_ex∈P_2` 的通量精确复现；压力空间 `Q_{1,1}` 不含物理二次函数，非零压力
  误差是允许的投影误差。
- `r=2` 的误差 ~10⁻¹²–10⁻¹⁴ 是求解器/求积浮点舍入量级；真非仿射四边形的
  `1/det J` 积分由固定高阶 Gauss 规则计算，不是精确积分。
- 单元平衡最大残差在 triangle 试验 ≤2.30×10⁻¹³，在 quad 试验
  ≤2.13×10⁻¹²；全局平衡残差 ≤2.21×10⁻¹²。所有数值在
  `results.json` 的 `manufactured_solution` 中。

**与已有 E1 收敛证据的关系（引用，未在本任务重跑）**：候选报告
`probe/energy/pf-rt-tri/report.md` 与 `probe/energy/pf-rt-quad/report.md` 已在
五层网格上记录 E1 观测阶（tri r=1/2 约 2.00/3.00；quad r=1/2 约 2.0/3.0）。
这些是既有 E1 观测，不是本任务的新数据；本任务没有重跑五层收敛，也没有
任何多边形收敛数据。

## 5. 五/六/不规则凸多边形：阻塞与最小试验设计

### 5.1 阻塞

- `pf-rt-tri` adapter 在几何之前硬门禁 `len(cell)==3`，`pf-rt-quad` 硬门禁
  `len(cell)==4`；两者都不能直接运行五/六边形（既有探针
  `probe/energy/pf-rt-polygon` 已记录 E0 拒绝证书）。
- 本任务没有编写一般凸多边形的全局装配/边界 partition/pure-Neumann gauge/
  求解器；因此**没有** pentagon/hexagon/irregular 的 manufactured-solution
  误差、收敛阶或全局谱数据。只做了局部精确代数（§2）与 MFD 局部 metric 的
  浮点诊断（§2.4）。

### 5.2 最小试验设计（设计提议，尚未执行）

在锁定“MFD r=1 + `μ_E=tr(M_0)`”这一新 spec（或另行选定 canonical 规则）后，
最小可证伪数值试验：

1. 建一个 2-cell 有理凸多边形 patch（先两个共享一条边的凸四边形，随后
   pentagon+quad、hexagon+quad）；用精确有理装配 `N,R,DIV,M(μ)`，检查共享
   面矩单值、相邻胞反号、每胞 `DIV u=f` 的 `P_1` 全部矩约束。
2. 取常系数 `Λ=2I` 与 `Λ=[[5/2,7/10],[7/10,1]]`，以及 `u_ex∈P_2`（通量线性，
   可由 MFD `P_3` 一致性检查）和 `u_ex∈P_3`；用精确有理数或高精度检查全局
   面矩/胞矩与精确 `q*` 的差，只作为精确性检查，不宣称收敛阶。
3. 锁定参数敏感性：同一 patch 用 `μ=tr(M_0)` 与 `μ=2tr(M_0)` 两次求解；若
   非多项式解/一般载荷下解不同，则应将其作为 P4 规则锁定的必要证据（不得
   仅凭多项式偶然相同宣称无参数）。
4. 边界与 gauge：Dirichlet、非齐次 Neumann、mixed、pure-Neumann 四种；检查
   pure-Neumann 的常数核、兼容条件 `∫f=∫g_N` 与 `∫u_h=0` gauge。
5. 通过标准：精确秩/恒等式 + 上述四种边界的精确残差；若不通过，保存具体
   矩阵/残差证书，不报告任何伪造收敛数据。

## 6. 证据边界与失败/阻塞清单

- **E0 已完成**：§2 所有秩；§2.4 MFD 精确 `DIV,N,R,N^T R,M_0,P,M(μ)` 与
  Sylvester 证书；§3.1 参考胞精确 W、精确 SPD 与精确/浮点交叉检查。
- **E1 已完成**：§3.1–§3.2 浮点特征值/条件数；§4 两个已有 adapter 上的
  多项式 manufactured-solution 误差。所有这些 E1 结果都不构成 SPD 证明、
  inf-sup 证明或收敛定理。
- **未完成/阻塞**：五、六、不规则凸多边形的全局格式实现、边界 partition、
  Neumann/mixed/pure-Neumann、全局谱与误差收敛；MFD 自由 `μ_E` 的 P4 规则
  锁定与网格一致 (S1)/(S2) 证明；非仿射四边形局部 W 的精确有理 SPD 证书
  （本任务仅给参考正方形精确证书 + 真四边形浮点诊断）；任何 Lean/形式化
  结论。
- **未修改**：现有 adapter、probe、spec、README、账本、定理树均未改动；
  新增仅 `05_numerical_validation.md` 与 `05_artifacts/`。

复跑命令再次记录：

```sh
cd /Users/jage/AI/hofvm
~/miniconda3/envs/py312/bin/python \
    research/energy/compatible-flux-spaces/05_artifacts/local_rank_probe.py
```
