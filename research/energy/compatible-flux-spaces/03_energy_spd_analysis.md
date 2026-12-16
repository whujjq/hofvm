# 03 — 兼容局部通量空间的能量 / SPD 分析

> **任务范围。** 本文只分析局部通量空间的离散能量结构、对称性/正定性、核、
> 边界条件、静态凝聚与 P4 参数问题。**未修改**任何现有 adapter、spec、README、
> 账本或 Lean 文件；只新增本文与自有 `03_artifacts/` 下的精确有理证书。
> 局部空间的显式构造与秩计算见 [`01_local_space_audit.md`](01_local_space_audit.md)
> 与 [`02_candidate_space_constructions.md`](02_candidate_space_constructions.md)。
>
> **阅读输入。** [`README.md`](README.md)、
> [`research/lean/polygon-feasibility-audit-2026-12-16.md`](../../lean/polygon-feasibility-audit-2026-12-16.md)、
> [`probe/energy/pf-rt-polygon/report.md`](../../../../probe/energy/pf-rt-polygon/report.md)、
> [`research/energy/literature/notes/mfd.md`](../literature/notes/mfd.md)、
> [`rt-divmatch.md`](../literature/notes/rt-divmatch.md)、
> [`hho-fve.md`](../literature/notes/hho-fve.md)、
> [`py/fvm_research/adapters/pf_rt_tri.py`](../../../../py/fvm_research/adapters/pf_rt_tri.py)、
> [`pf_rt_quad.py`](../../../../py/fvm_research/adapters/pf_rt_quad.py)、
> [`docs/assumption-ledger.md`](../../../../docs/assumption-ledger.md)、
> [`HOFVM/PFRTTri/KktAlgebra.lean`](../../../../HOFVM/PFRTTri/KktAlgebra.lean)。

**证据分级（全篇沿用）：**

- **E0**：精确整数/有理代数事实（含代码可复跑、精确秩/等式/Sylvester 判据）。
- **E1**：浮点数值或特征值观测；只作诊断，**不是**证明。
- **E2**：离散数学定理；本文给出证明的标为 E2，带未 discharge 假设的标为 E2-conditional。
- **E3**：收敛阶定理；本文不新证任何 E3。
- **文献陈述**：来自上面文献笔记的论文事实，单独标注。
- **设计提议 / 猜想**：未锁定、未证明，明确标注。

---

## 0. 结论摘要

1. **局部 SPD 与全局 SPD 是不同命题，必须分层陈述。**
   - 局部通量能量矩阵 $W_K$ 的 SPD 只取决于基函数的线性无关性与 $\Lambda^{-1}$
     的一致椭圆性；它**不**保证面法向矩满秩、$\operatorname{div}X_K=Q_K$、
     全局 Schur 算子 SPD 或边界问题可解。
   - 全局鞍点/KKT 矩阵是对称**不定**的，不是 SPD。只有消去通量后的压力 Schur
     算子 $A=B_f^T W_{ff}^{-1}B_f$ 才是对称半正定；它 SPD 的精确条件是
     $B_f$ 列满秩（加上 $W_{ff}$ SPD）。
   - Dirichlet/mixed（$\Gamma_D\neq\emptyset$）下 $B_f$ 的单射性是离散 inf–sup /
     无伪压力模态的全局引理，不能从局部 SPD 自动推出；pure Neumann 下
     $B_f$ 的核是全局常数模态（一维），需兼容条件与 gauge。
2. **E0 精确证书（本文 artifacts）。**
   - 单位方形两三角形 $RT_1/P_1$ patch：局部 $D$ 可逆（$\det D=1/216$）、局部
     $W$ SPD；assembled $W$ SPD；Dirichlet/all-free、`mixed_lr`、`mixed_bl`
     三种 Schur 均精确 SPD；pure Neumann Schur 秩 $5/6$、核恰为逐胞常数向量；
     gauge 限制后 SPD；gauge 增广 KKT 为 $13\times13$ 满秩但**不定**；
     兼容条件对 $f=1,g_N=1/4$ 精确为 $0$，对 $f=2$ 精确为 $1$。
   - 单位方形 $r=1$ MFD：$\dim X_E=14$、$\dim Q_E=3$、$\operatorname{rank}DIV=3$、
     $\dim\ker DIV=11$、$\operatorname{rank}N=9$、$N^TR$ 对称 SPD；
     $M_0$ 秩 $9$、投影 $P$ 秩 $5$；$\mu^*=\operatorname{tr}M_0=193/30$；
     $\mu=1,\mu^*,$ $2\mu^*$ 三者都精确 SPD 且都满足 $M(\mu)N=R$，但矩阵不同
     （显式二次差 $1351/780>0$）。这是 $P4$ 冲突的 E0 证书。
3. **每个候选的主要 blocker：**
   - **经典 $RT_r$（多边形 $V_r$）**：$n_e>r+3$ 时面矩容量障碍（E0：五边形
     $r=1$ 秩 $8<10$；六边形 $r=1/2$ 秩 $8<12$、$15<18$；五边形 $r=2$ 满秩但
     内部通量 DOF 为 $0$）；三角形/仿射四边形上的 $W_K$ 是 canonical physical
     Gram、无参数，但一般非仿射四边形 Piola 后为有理函数、积分需固定求积；
     mesh-uniform 谱界、离散 inf–sup、一般边界/gauge 与 Lean 物理桥仍缺。
   - **Enriched $RT$**：**零法向迹的 bubble enrichment 不改变面矩映射的秩**，
     因而不能修复五边形 $r=1$ 的 $8<10$ 障碍（E0 线性代数）；若加非零迹
     富集函数，须重新证明 unisolvence、面矩满秩、$\operatorname{div}$ 兼容与
     稳定性，且富集构造/权重必须 canonical（P4）。
   - **MFD-inspired**：任意凸多边形 DOF/div 兼容，局部度量 $M(\mu)=M_0+\mu P$
     在 $N^TR$ SPD、$\operatorname{rank}N=n_q$ 时对任意 $\mu>0$ 都 SPD；但
     $\mu_E$ 是自由构造参数，一致性 $MN=R$ 只固定 $M$ 在 $\operatorname{span}N$
     上的作用，不能唯一确定 $M$；锁 $\mu=\operatorname{tr}M_0$ 是新 spec 约定，
     仍需证明 mesh-uniform (S1) 与通用边界/gauge。论文无 Neumann/mixed/
     pure-Neumann/静态凝聚。
   - **Hybrid/HHO**：局部能量形式对称、无自由数值调优系数（选定公式后系数由
     $\kappa,h$ 几何/材料给出），但**局部空间上不是 SPD**，而是 PSD，核是局部
     常数（cell 常数与各面常数相等）；商空间上 SPD；全局强 Dirichlet 下
     $a_h$ SPD，pure Neumann 下仍有全局常数核，需 gauge。文献只覆盖齐次
     Dirichlet；混合边界/Neumann 需新定义；弱 Dirichlet 的 Nitsche 罚
     $\zeta>0$ 是 P4 违规的自由参数；稳定化公式族非唯一（(22)/(23) 等），
     选取本身是 spec 决定；face 未知量是 trace 而非有向面差，守恒只在解处成立。
   - **Custom energy-compatible**：若取物理 Gram
     $W_K=\int_K\Lambda^{-1}\phi_i\cdot\phi_j$，则对称 SPD 自动且无参数；但必须
     另证面矩满秩、div 兼容、全局核/边界与 uniform 稳定化。若用优化/最小化
     规则定义度量，$W_0$、权重、正则化或稳定化标量会成为新的 P4 风险；已有
     repo 证据（`r3g-salvage` 的 Farkas 证书、`wex-1`/`anq-1` 的 P2/Q2
     反例）表明“能量级精确”不推出“物理通量精确”，可行性不能假设。
4. **不可混淆的三句话：** 对称 $\neq$ SPD；数值特征值正 $\neq$ 证明；
   局部 SPD $\neq$ 全局 SPD。特别地，MFD 的 $M(\mu)$ 对每个固定 patch 的
   E1 特征值为正只是诊断，必须用精确分解或对所有 $\mu$ 成立的代数证明
   （本文 §3.3 的 E2 证明）来证 SPD；而 $W_K$ 的 Gram 结构给出的是条件于
   基无关性与一致椭圆性的 E2 证明。

---

## 1. 局部能量 bilinear form 与离散 counterpart

### 1.1 连续问题与两种能量

取 $\Omega\subset\mathbb R^2$，$\Lambda$ 对称一致椭圆：
$\lambda_{\min}|\xi|^2\le \xi^T\Lambda(x)\xi\le\lambda_{\max}|\xi|^2$，
$0<\lambda_{\min}\le\lambda_{\max}<\infty$（$\lambda_{\min},\lambda_{\max}$
与 $h$ 无关）。记 $q=-\Lambda\nabla u$。两种常用等价的连续能量：

- **原始（primal）能量**：$a(u,v)=\int_\Omega \Lambda\nabla u\cdot\nabla v\,dx$，
  $E(u)=\frac12 a(u,u)-(f,u)$。
- **互补（complementary）通量能量**：$E^*(q)=\frac12\int_\Omega \Lambda^{-1}
  q\cdot q\,dx$，约束 $\operatorname{div}q=f$（或带边界条件）。

本文的候选大多用互补通量能量；HHO 用原始能量加稳定化；二者都只需同一个
矩阵 SPD 分析框架，但“核”和边界处理不同。

### 1.2 离散对象

对每个胞 $K$，设局部通量空间 $X_K$（有限维，基 $\{\phi_{K,i}\}_{i=1}^{m_K}$）
与局部标量/压力空间 $Q_K$（基 $\{\chi_{K,j}\}_{j=1}^{n_K}$）。记局部通量
系数向量 $c_K\in\mathbb R^{m_K}$。定义：

```text
局部能量双线性形式 / metric:
    w_K(u,v) = ∫_K (Λ^{-1} u)·v dx        (physical Gram, 若 X_K 有可积函数表示)
    (W_K)_{ij} = w_K(φ_{K,j}, φ_{K,i}) = w_K(φ_{K,i}, φ_{K,j})  (要求对称)

局部互补能量:
    E_K(c_K) = 1/2 c_K^T W_K c_K

局部散度约束矩阵（测试空间 Q_K）:
    (B_K)_{j,i} = ∫_K (div φ_{K,i}) χ_{K,j} dx
    (若 X_K 只有矩 DOF, 则由离散 DIV 的 (2.5b) 定义；MFD/HHO 见下文)

局部约束/互补 KKT 系统（无边界时）:
    [ W_K   -B_K ] [ c_K ]   [ rhs_1 ]
    [ -B_K^T  0  ] [ u_K ] = [ rhs_2 ]
```

全局装配时，记 $c_K=T_K c$（$T_K$ 是全局通量 DOF 到局部 DOF 的符号/共享
映射；共享面矩在两个邻胞取相反外法向符号）。则

```text
W = Σ_K T_K^T W_K T_K,        B = Σ_K T_K^T B_K^T 嵌入全局压力列,
E_h(c) = 1/2 c^T W c,
W c - B u = rhs_flux,         B^T c = f_r.
```

对 Neumann 边界面矩固定（记为 $c_N$）后，只保留自由通量 $c_f$：

```text
W_ff = W[free,free],   B_f = B[free,:],   c = (c_f, c_N),
W_ff c_f - B_f u = -G_D - (W c_N)_f,
B_f^T c_f = f_r - B^T c_N.
```

**具体实现对应（代码事实，非新证明）：**

- [`pf_rt_tri.py`](../../../../py/fvm_research/adapters/pf_rt_tri.py) 对三角形
  $RT_r/P_r$：constant-$\Lambda$ 用精确参考 Gram + 仿射 Piola；变系数用参考
  求积；`W = 0.5*(W+W.T)` 在装配后数值对称化；`W_ff` 是固定 Neumann 面矩后
  的主子矩阵；压力 Schur 为 `A = B_f^T W_ff^{-1} B_f`
  （`reduced_operator_dense`）；pure Neumann 用 `gvec_{K,j}=∫χ_j detJ` 作为
  $\int_\Omega u_h=0$ gauge。
- [`pf_rt_quad.py`](../../../../py/fvm_research/adapters/pf_rt_quad.py) 对双线性
  四边形上的 tensor $RT_r(Q)/Q_r(Q)$：非仿射 Piola 下
  $W_K=\int_{\hat K}\frac1{\det J}(J\psi_i)^T\Lambda^{-1}(F(\xi))(J\psi_j)\,d\xi$；
  被积函数在非仿射四边形上一般是有理函数，采用固定 tensor Gauss 阶
  $n=2r+8$；同样在装配后数值对称化并构造同一形式的 Schur 算子。
- 这两个 adapter 的 `W` 对称化只是**数值保证**，不能替代 P0-W 的精确
  symmetry/PD 证明；`KktAlgebra.lean` 的 `schur_quadPosDef` 也是条件于
  `QuadPosDef W` 与 `B.mulVec` 单射的抽象代数结论，**尚未**对具体 RT 几何
  discharge。

### 1.3 Symmetry、正定性、连续性与稳定性的定义

**定义 1（局部对称 / SPD / PSD）。** 对实矩阵 $W_K$：

- symmetric：$W_K^T=W_K$；
- PSD：$x^TW_Kx\ge0\ \forall x$；
- SPD：$x^TW_Kx>0\ \forall x\ne0$。

**注 1。** 对称与 SPD 是独立条件：投影矩阵 $P=I-N(N^TN)^{-1}N^T$ 对称 PSD
但奇异；一个数值对称化后的矩阵不等于精确对称；组装符号错误可破坏对称性。

**定义 2（局部连续性/稳定性）。** 给定局部 DOF 范数 $|\cdot|_K$（论文 MFD
(2.22) 的 $h_E^2$ 缩放胞矩 + 面矩）与尺度 $|K|$：

```text
(S1) 稳定性/谱等价:
    σ_* |K| |v|_K^2 ≤ v^T W_K v ≤ σ^* |K| |v|_K^2
    ∀v, 其中 σ_*, σ^* > 0 与 h 无关。

连续性（用能量范数）:
    |w_K(u,v)| ≤ C_cont ||u||_{X_K} ||v||_{X_K}
```

对物理 Gram $W_K=\int_K\Lambda^{-1}\phi_i\cdot\phi_j$，若 $\Lambda$ 一致椭圆且
$\{\phi_i\}$ 是独立基，则 $W_K$ 自动 SPD（§3.5 给出 E2 证明）；但
**mesh-uniform 的 (S1) 仍不是一个 Gram 矩阵自动给出的结论**：它还需要
局部多项式逆/迹不等式、shape regularity、自由度缩放以及有限边数假设。对
MFD，论文把 (S1) 作为**假设**，并对推荐 $\mu$ 没有给出显式一致常数（文献陈述）。

**定义 3（离散 inf–sup / 压力稳定性）。** 在 Dirichlet/mixed（$\Gamma_D\neq
\emptyset$）下，鞍点问题稳定的关键条件是存在 $h$ 无关的 $\beta_*>0$：

```text
inf_{u∈Q_h} sup_{v∈X_{h,Γ_N}} (DIV v,u)_{Q_h}/(||v||_{X_h}||u||_{Q_h}) ≥ β_*,
```

其中 $X_{h,Γ_N}=\{v: v|_{\Gamma_N}\text{ 面矩约束}\}$。等价地，
$B_f$ 列满秩且其最小奇异值在适当的质量归一/能量范数下与 $h$ 无关。pure
Neumann 时需在商空间 $Q_h/\mathbb R$（模常数）上成立。**核维数**只需
$B_f$ 的单射性/核刻画（代数），而**稳定性/误差估计**需要 $\beta_*$ 的
mesh-uniform 下界（分析）。二者不可混同。

**定义 4（局部 vs 全局 SPD 的层次）。** 至少应区分：

| 层次 | 对象 | 精确条件 | 备注 |
|---|---|---|---|
| L1 | 局部通量 metric $W_K$ | symmetric + SPD，或 Gram + 独立基 | 仅由局部通量能量决定；与面矩秩/div 无关 |
| L2 | 局部约束矩阵 $B_K$ | $\operatorname{rank}B_K=n_K$（若需局部 Schur SPD） | 等价于 $\operatorname{div}X_K=Q_K$（测试空间全） |
| L3 | 局部压力 Schur $A_K=B_K^TW_K^{-1}B_K$ | $W_K$ SPD 且 $B_K$ 单射 | $A_K$ 总是 symmetric PSD |
| G1 | assembled flux mass $W$ | 每个 $W_K$ SPD + 全局 DOF 识别单射 | 共享面矩/符号正确；固定 Neumann 后主子块仍 SPD |
| G2 | pressure Schur $A=B_f^TW_{ff}^{-1}B_f$ | $W_{ff}$ SPD 且 $B_f$ 单射 | $A$ symmetric PSD；Dirichlet/mixed 需单射；pure Neumann 有常数核 |
| G3 | full KKT $ \begin{bmatrix}W_{ff}&-B_f\\-B_f^T&0\end{bmatrix}$ | G2 成立 | 对称**不定**；可逆 $\Leftrightarrow$ $W_{ff}$ SPD 且 $B_f$ 单射 |
| G4 | gauge 增广 KKT | G2 的常数核 + gauge 在核上非零 | 可逆但一般仍对称不定；Schur 在 gauge 子空间 SPD |

**定理 1（条件化 E2；抽象 Schur/KKT 代数，与 `KktAlgebra.lean` 一致）。**
设 $W_{ff}$ 对称 SPD，$B_f$ 有 $m$ 列。令 $A=B_f^TW_{ff}^{-1}B_f$。则：

1. $A$ 对称 PSD；$A$ SPD $\iff$ $B_f$ 列满秩（$B_fx=0\Rightarrow x=0$）。
2. 对任意 $c\in\mathbb R^{n_f},u\in\mathbb R^m$，令 $\tilde c=c-W_{ff}^{-1}B_fu$，
   则
   $$ \begin{bmatrix}c\\u\end{bmatrix}^T
      \begin{bmatrix}W_{ff}&-B_f\\-B_f^T&0\end{bmatrix}
      \begin{bmatrix}c\\u\end{bmatrix}
      = \tilde c^T W_{ff}\tilde c - u^T A u. $$
   因此 full KKT 对称不定（当 $B_f\neq0$；若 $B_f=0$ 则退化为
   $\operatorname{diag}(W_{ff},0)$，为 PSD 奇异）；它非奇异 $\iff$
   $W_{ff}$ SPD 且 $B_f$ 单射。
3. 若 $B_f$ 有非零核，则 $\ker A=\ker B_f$；特别地，$A$ 的零空间就是压力
   约束矩阵的零空间，不是“数值小特征值”。

**证明要点：** $A$ 的对称性由 $W_{ff}^{-1}$ 对称；$x^TAx=(B_fx)^TW_{ff}^{-1}
(B_fx)>0$ 当且仅当 $B_fx\neq0$。KKT 配方式给出惯性 $(\operatorname{rank}
W_{ff},\operatorname{rank}A,\dim\ker B_f)$ 的分解。$\square$

**推论 1。** （i）对称矩阵 numerically symmetrized 不等于精确满足对称性；
必须从局部 basis/符号映射证明 $W_K=W_K^T$ 且 $W$ 装配精确对称（或记录
对称化前后误差的 E0 界）。（ii）$A$ 的数值特征值全正在固定网格只是 E1；
SPD 证明应给出 $W_{ff}$ 的精确分解/谱下界与 $B_f$ 的单射性证明。

### 1.4 Local SPD vs Global SPD：几个具体提醒

- **局部 SPD 不修面矩容量障碍。** 对五边形 $r=1$ 的经典
  $V_1=(P_1)^2+xH_1$，物理 Gram $W_K$（若取独立基）仍然 SPD；但面法向矩
  映射秩只有 $8<10$（E0，来自 `probe/energy/pf-rt-polygon/results.json`）。
  这是 trace 容量问题，不是能量矩阵正定问题。
- **面矩满秩不推出全局 SPD。** 即使局部 trace 满秩、局部 $B_K$ 满秩，
  若跨胞共享面矩的符号/定向装配错误，或全局压力 $B_f$ 有一个非物理的
  spurious kernel，则 $A$ 仍奇异；反之 pure Neumann 的常数核是合法的，
  不是 bug。
- **局部 SPD 不推出 full KKT SPD。** 局部 $K_K$ 对称不定；若错误地把
  KKT 对称性当作 SPD 证据，会得到错误结论。
- **局部 Schur SPD 只是局部。** $A_K$ 的 SPD 需要 $B_K$ 满列秩（即
  $\operatorname{div}X_K$ 覆盖 $Q_K$）；全局 $A$ 还需全局 $B_f$ 的单射性/
  核刻画与边界处理。
- **HHO 的“局部 SPD”需要降级为 PSD：** 局部常数模态使局部 form 有
  1 维核（§3.4）；它是在商空间上 SPD，而不是在原始局部空间上 SPD。
- **数值特征值 $\ne$ 证明。** `local_mass_diagnostics` 的
  `min_eigenvalue>0` 只是 E1；对每个网格算特征值不能证所有网格一致下界。
  精确有理 Sylvester/秩分解只证该 patch 的 E0；对参数族的证明必须给出代数
  公式或一致的定性论证。

---

## 2. 核、边界、规范与静态凝聚

### 2.1 无约束局部核与全局常数核

**(a) 局部无约束。** 若 $W_K$ SPD，则局部 flux-only 能量核为 $\{0\}$；
若 $W_K$ 只有 PSD（例如某些未闭构造或 HHO 的局部形式），必须实际刻画
$\ker W_K$（HHO 中为局部常数）。注意“无约束”指没有散度/边界约束的
flux energy；局部 full KKT 的核与 $B_K$ 有关，不是 $W_K$ 的核。

**(b) 全局常数压力核（E2，条件于局部/装配结构）。** 记 $c_0$ 为“每个胞
压力取常数 1、其余矩/模态为 0”的压力向量（在常数属于 $Q_K$ 时）。考察
$B_fc_0$：

- 若边界上有至少一个**自由**的 Dirichlet 面矩 DOF（特别是 $\Gamma_D\neq
  \emptyset$），则对应的测试通量在边界面的法向迹非零，而相邻胞不共享该面
  （边界只属一胞），故 $(B_fc_0)$ 在该 DOF 上等于 $\pm\int_\sigma1\,ds\neq0$，
  从而 $c_0\notin\ker B_f$。因此 Dirichlet/mixed 下常数压力被 Dirichlet
  边“钉住”，Schur SPD（仍需证明没有其他核）。
- 若 $\Gamma_D=\emptyset$（pure Neumann），所有边界面矩固定/移除；对自由
  通量 DOF：共享内面的两个邻胞贡献因外法向反号而抵消；
  $\operatorname{div}$-free 的胞内测试通量满足零边界迹，其胞内积分为 0；
  故 $B_fc_0=0$。即 $c_0\in\ker B_f$。
- 若混合边界但 $\Gamma_D\neq\emptyset$，$\Gamma_N$ 上固定的面矩不参与
  $B_f$ 列（已列固定/移去），而至少一个 Dirichlet 边界面矩自由，故同样
  $c_0\notin\ker B_f$。

**精确条件（E2，核维数）：** 在上述局部空间与装配满足 (i) 每个胞的
$\operatorname{div}$ 约束能由自由通量实现（含适当零迹约束），(ii) $Q_K$
包含常数且其余模态不被 $B_f$ 盲目消去，(iii) 网格按共享面连通时：

```text
Dirichlet/mixed (Γ_D≠∅):   ker B_f = {0}   ⇔   A SPD
pure Neumann (Γ_D=∅):      ker B_f = span{c_0}  ⇔ A PSD, dim ker A = 1
```

其中“无其他核”的证明不是纯局部线性代数：它需要全局离散 Poincaré /
inf–sup（即 §1.3 的单射性与稳定性）。因此表中把它标为 **E2 待证引理**
（具体空间需各自逐条证明），而不是从 $W_K$ SPD 自动推出。当前仓库的
`pf-rt-tri`/`pf-rt-quad` spec 声明了该结论；其严格证明仍属于未闭合的
Lean/分析义务（见 §6）。

### 2.2 Pure Neumann 兼容条件、gauge 与增广系统

设 $\Gamma_D=\emptyset$，全部边界面矩固定为 $c_N$（由 $g_N$ 数据给出）。
自由系统的第二个方程是 $B_f^Tc_f = f_r-B^Tc_N$。由 $c_0\in\ker B_f
=\ker B_f^T$（$B_f$ 实矩阵，左零=右零的转置关系），有解的必要条件是

```text
c_0^T (f_r - B^T c_N) = 0.
```

对 RT/MFD 的常数压力行，$c_0^Tf_r=\sum_K\int_K f\,dx$；利用
$B c_0$ 只在边界面零阶矩上非零且等于定向符号 $\sigma_{K,\sigma}$，
$(B c_0)^Tc_N$ 等于 $\sum_{\sigma\subset\Gamma_N}\int_\sigma g_N\,ds$。
因此兼容条件就是

```text
∫_Ω f dx - ∫_{Γ_N} g_N ds = 0.
```

这是**数据兼容**条件，不是稳定性参数；若不满足，方程无解，不能靠 gauge
或换求解器修复。

**Gauge（E2 精确条件）。** 在 pressure 空间加入一维约束
$g^T u=0$（典型取 $g_j=\int_\Omega\chi_j\,dx$，即 $\int_\Omega u_h\,dx=0$）
并通过一个 Lagrange 乘子实现。增广 KKT 为

```text
[ W_ff  -B_f   0 ] [ c ]   [ rhs_c ]
[ -B_f^T  0    g ] [ u ] = [ rhs_u ]
[ 0       g^T  0 ] [ λ ]   [ 0     ].
```

若

```text
ker B_f = span{c_0},   且   g^T c_0 ≠ 0,
```

则该增广系统非奇异（E2 证明：见下），且 $A$ 限制在子空间
$H_g=\{u:g^Tu=0\}$ 上 SPD；因此 gauge 既去掉 1 维核，又不改变
物理常数模式之外的压力分量。要点：gauge 向量必须在核 $c_0$ 上非零；
对 $g_j=\int\chi_j$，$g^Tc_0=\sum_K\int_K1=|\Omega|>0$，满足条件。

**证明（E2，gauge 增广）。** 齐次方程：
$W_{ff}c-B_fu=0$，$-B_f^Tc+g\lambda=0$，$g^Tu=0$。第一式给出
$c=W_{ff}^{-1}B_fu$；代入第二式得 $Au=g\lambda$。左乘 $c_0^T$，利用
$c_0^TA=0$（因 $c_0\in\ker B_f\Rightarrow B_fc_0=0\Rightarrow A c_0=0$），
得 $\lambda\,g^Tc_0=0$，故 $\lambda=0$。于是 $Au=0\Rightarrow u\in\ker A
=\ker B_f=\operatorname{span}\{c_0\}$；再由 $g^Tu=0$ 与 $g^Tc_0\neq0$
得 $u=0$，继而 $c=0$。$\square$

**注意：** gauge 归一化（零均值 vs 零某一压力 DOF）会改变乘子/矩阵分量
但不应改变物理压力解（只差常数）；它是 spec 归一化选择，不是 P4 的“调优
参数”，但必须锁定并在 Lean/实现中一致。若 gauge 向量选错（在常数核上为
0，例如只固定一个非常数矩），则增广矩阵仍奇异，这是可检测的代数失败。

### 2.3 边界条件总表

| 边界情形 | 自由通量 | 压力核 $\ker B_f$ | 兼容条件 | 消元后 Schur | full KKT |
|---|---|---|---|---|---|
| Dirichlet 全边（弱 Dirichlet：边界面矩保留为未知） | 全部 flux DOF | $\{0\}$（待证无其他核） | 无 | $A$ SPD | 对称不定但可逆 |
| mixed $\Gamma_D\neq\emptyset,\Gamma_N\neq\emptyset$ | 除固定 Neumann 面矩外全部 | $\{0\}$（待证） | 无（Dirichlet 侧吸收通量） | $A$ SPD | 对称不定但可逆 |
| pure Neumann $\Gamma_D=\emptyset$ | 仅内面矩 + 胞内矩 | $\operatorname{span}\{c_0\}$ | $\int_\Omega f-\int_{\Gamma_N}g_N=0$ | $A$ PSD，$\dim\ker A=1$ | 奇异（1 维核） |
| pure Neumann + gauge | 同上 | 核被 gauge 切除 | 同上 | 限制到 $H_g$ 上 SPD | gauge 增广 $13\times13$ 类可逆、仍不定 |

（表中“可逆”依赖 $W_{ff}$ SPD 与上述核刻画；“待证”指需要具体空间的
离散 inf–sup/Poincaré 引理，不是已知自动事实。）

### 2.4 静态凝聚后的 Schur 算子

**(a) 通量内部 DOF 凝聚。** 将自由通量分为面矩 $c_\sigma$ 与胞内矩
$c_i$（HHO/RT 的 cell-interior flux moments）。固定面矩后对 $c_i$ 极小化
$\frac12 c^TWc$ 得

```text
c_i = -W_{ii}^{-1}W_{i\sigma}c_\sigma,
S_\sigma = W_{\sigma\sigma}-W_{\sigma i}W_{ii}^{-1}W_{i\sigma}.
```

若 $W$ SPD，则 $W_{ii}$ 与 $S_\sigma$ 都 SPD（主子块/Schur 补
preserve SPD）；组装后面矩全局块 SPD。局部面矩不可独立表示（trace 容量
不足）会造成 $S_\sigma$ 的结构问题/自由度不足，但不是 $W$ SPD 的失败。

**(b) 压力 Schur（adapter 的 `reduced_operator_dense`）。** 消去
$c_f$ 得

```text
A = B_f^T W_ff^{-1} B_f,   symmetric PSD.
```

- 证明：$x^TAx=(B_fx)^TW_ff^{-1}(B_fx)\ge0$；等号 $\iff B_fx=0$。
- 因此 SPD 的**精确条件**就是 $\ker B_f=\{0\}$（§2.1）；pure Neumann 时
  核为常数，必须靠 Dirichlet 边界或 gauge 处理。
- 数值上 `reduced_operator_dense` 对 $A$ 做 `0.5*(A+A.T)` 对称化；这只
  是数值卫生，不能替代 $W_ff$ 精确对称与 $B_f$ 的证明。
- 对线性系统求解稳定性还需 $A$ 的条件数/最小特征值在适当归一化下
  mesh-uniform；仅有 $A$ SPD 不保证条件数不随 $h$ 爆炸。

**(c) HHO 型凝聚。** HHO 消去胞内压力 DOF 得到 face/skeletal Schur
$A_{FF}-A_{FT}A_{TT}^{-1}A_{TF}$。若全局 $a_h$ 在强 Dirichlet 空间上
SPD，则其 Schur 也 SPD；pure Neumann 下局部常数/全局常数核需 gauge；
弱边界 penalty 会进入 $A_{FF}$ 并引入 $\zeta$ 参数（P4 风险）。这与
RT/MFD 的 flux-SPD 路径是不同代数结构，但“Schur SPD 需核条件”的原则
相同。

---

## 3. 候选空间逐项分析

### 3.1 经典 $RT_r$ / tensor $RT_r$（`pf-rt-tri`, `pf-rt-quad`）

**局部空间与能量。**
- 三角形：$V_r(K)=(P_r)^2+xH_r$，$\dim=(r+1)(r+3)$，每边 $r+1$ 个法向矩，
  胞内 $r(r+1)$ 个矩，$\operatorname{div}V_r=P_r$。
- 仿射四边形：tensor $RT_r(Q)=Q_{r+1,r}\times Q_{r,r+1}$，压力 $Q_{r,r}$，
  每边 $r+1$ 矩，胞内 $2r(r+1)$；非仿射四边形用 bilinear Piola。
- 能量：canonical physical Gram
  $$W_K=\int_K \Lambda^{-1}\phi_i\cdot\phi_j\,dx.$$
  常数 $\Lambda$ + 仿射胞时是精确多项式积分；非仿射 quad 为有理函数积分
  （固定 Gauss 阶 $n=2r+8$）。

**已知/可证性质。**

- **E2（条件于基无关 + 一致椭圆）**：$W_K$ 对称 SPD。证明与候选 E 同
  （§3.5）。对三角形/仿射四边形，$RT_r$ 基由其参考元 unisolvence 与仿射
  Piola 给出独立基；对非仿射 quad，tensor $RT_r$ 参考基 + Piola 仍是
  $m=\dim$ 个独立物理函数（Piola 是线性同构）。
- **E0（本文 artifact）**：单位方形两三角形 $r=1$ 的精确有理装配：
  $W_K$ SPD，assembled $W$ SPD（14×14 Sylvester 主子式全部正），
  Dirichlet/mixed Schur SPD，pure Neumann Schur 秩 $5/6$ 且核为常数。
- **E1（repo 现有）**：`pf-rt-tri`/`pf-rt-quad` 探针在测试网格上观察到
  $W_K$ 对称正定、压力收敛阶等；只是 E1，不是证明。

**核与边界/凝聚。** 在已实现范围（三角形 $r=1,2$；四边形 $r=1,2$）：
局部 $W_K$ SPD $\Rightarrow$ 局部无约束 flux 核 $\{0\}$；local KKT 对称
不定；local $B_K$ 需满列秩（$\operatorname{div}RT_r=Q_K$，E0 参考元
rank 检查 + E2 一般证明）。全局 pure Neumann 核常数（E2 待证无其他核），
Dirichlet/mixed 需无其他核；Schur 条件见 §2；gauge 条件 $g^Tc_0=\Omega>0$。
静态凝聚：消胞内 flux 得局部面矩 Schur SPD；消全部自由 flux 得压力
Schur $A$ PSD/SPD 如上。

**需要证明的引理 / 已知 blocker。**

| 编号 | 命题 | 当前状态/blocker |
|---|---|---|
| RT-1 | 参考 $RT_r$ unisolvence 与 $\dim$ / div 满射 | 参考元代码精确 rank 检查在测试 $(r)$；E2 一般证明（Lean 物理层）尚未完成 |
| RT-2 | Piola 保持法向面矩、$W_K$ 对称 SPD | 数值/精确 patch 有证据；Lean 无物理 RT/Piola 定义；`KktAlgebra` 只有抽象假设 |
| RT-3 | 局部 $B_K$ 满列秩（$\operatorname{div}X_K=Q_K$） | 三角形/quad 参考元 rank 检查 E0；全局一般网格证明待做 |
| RT-4 | $W_K$ 的 mesh-uniform 上下谱界 (S1) | 未证明；依赖 shape regularity、Λ 一致椭圆、基缩放；现有探针只测单网格特征值 |
| RT-5 | 全局 $\ker B_f$ 恰为 $0$（D/mixed）或常数（pure N） | spec 声明；未形式化；需 inf–sup/Poincaré 证明 |
| RT-6 | Dirichlet/mixed/pure-Neumann 兼容 + gauge 精确条件 | 本文 E0 patch 验证；一般空间需证明 |
| RT-7 | 静态凝聚 Schur SPD/条件数 | 代数 SPD 条件清楚；条件数均匀界未证 |
| RT-8 | 一般多边形容量障碍 | **E0 已证反例**：$n_e>r+3$ 时面矩秩不足；五边形 $r=1$ 秩 $8<10$，六边形 $r=1/2$ 为 $8/15<12/18$；五边形 $r=2$ 秩 $15=15$ 但 interior flux DOF $=0$。这是格式/空间障碍，不是 SPD 可修 |
| RT-9 | 非仿射四边形 quadrature 诚实性 | 被积函数有理、$n=2r+8$ 非精确；需固定阶收敛/误差证明；现有 E1 诊断 |
| RT-10 | 现有 adapter 的 scope 门禁 | `pf_rt_tri` 硬拒绝非三角形；`pf_rt_quad` 硬拒绝非四边形；不能把三角化后处理当作一般多边形格式 |

**静态凝聚/边界实现注意：** `pf_rt_tri` 中 fixed Neumann 面矩被移出
free 集合，`W_ff` 主子块 SPD；`G_D` 只进 RHS（非齐次 Dirichlet 不改变
矩阵 SPD 性质）；pure Neumann code 用 `gvec_{K,j}=∫χ_j`，在本文 E0
patch 上 $g^Tc_0=|\Omega|=1$。`pf_rt_quad` 同样；其非仿射 W 的对称化
与固定 Gauss 阶只是实现手段，不能当作稳定化证明。

### 3.2 Enriched $RT$（一般多边形）

设 $X_K=V_r(K)\oplus E_K$，其中 $V_r$ 是经典多项式 RT-like 空间，加入
富集子空间 $E_K$ 以尝试恢复面矩/div 兼容。$Q_K$ 可取 $P_r(K)$（或另行
放大，需锁定）。局部能量仍可取 canonical physical Gram
$W_K=\int_K\Lambda^{-1}\phi_i\cdot\phi_j$（若 $E_K$ 有可积函数表示）：
只要合成基独立且 $\Lambda$ 一致椭圆，$W_K$ 仍对称 SPD，**不需要**额外
参数。但 SPD 不代表候选可行：

**E0 引理（零迹富集不能修复面矩容量）。** 设 face moment map
$L_K:X_K\to\mathbb R^{N_\sigma}$，$N_\sigma=n_e d_\sigma$。若
$E_K\subset\ker L_K$（即每个富集函数的法向迹在每条边上为零），则

```text
rank L_K(X_K) = rank L_K(V_r)   (因为 L_K|_{E_K}=0).
```

取线性代数证明：$L$ 的列为 $L|_V$ 的列再拼接零列；增广矩阵秩不变。
因此，若 $V_r$ 的面矩映射秩不足（五边形 $r=1$：$8<10$），仅添加
zero-trace bubble（$E_K$ 中函数在 $\partial K$ 上法向迹为零）**不能**
使面矩独立可表；同时这类 bubble 对 $\operatorname{div}$ 可贡献内部
模态但不能弥补边界矩容量。

**若添加非零迹富集**（例如带边法向迹的低阶/高阶分层函数、harmonic
lifts、边 bubble 等），则必须：

1. 证明合成基独立（unisolvence）与面矩映射满行秩：
   $\operatorname{rank}L_K=N_\sigma$；
2. 定义/证明离散 $DIV$ 与 $Q_K$ 的兼容性，特别是
   $\operatorname{div}X_K=Q_K$（或至少 $B_K$ 满列秩），以及
   $\chi=1$ 行给出精确胞平衡；
3. 证明物理 Gram $W_K$ SPD（自动若基独立）与一致谱界 (S1)；
4. 处理全局共享面矩的符号/定向、核/边界/gauge、静态凝聚；
5. 审计富集构造的 P4：$E_K$ 的选取（哪些函数、缩放、权重、是否依赖
   胞几何）必须是 canonical 的几何/精确代数规则；任何“选哪几个 bubble”的
   自由度若不能由几何唯一确定，都是 spec 自由参数；改变基只应做可逆线性
   变换（能量矩阵按合同变换），不能改变离散格式解。

**引理/blocker 清单。**

| 编号 | 命题 | 状态/blocker |
|---|---|---|
| ERT-1 | 零迹富集面矩秩不变 | **E0 已证**（线性代数）；对五/六边形经典 $V_r$ 直接给出不可行结论 |
| ERT-2 | 非零迹富集后 $L_K$ 满行秩 | 需构造与精确秩证明；目前无锁定构造 |
| ERT-3 | 富集后 $\operatorname{div}X_K=Q_K$ 且 $B_K$ 满列秩 | 需按具体 $E_K$ 证明；扩大 $Q_K$ 会改变压力 DOF/counts，须锁定 |
| ERT-4 | $W_K$ SPD / 一致谱界 (S1) | Gram SPD 若基独立；uniform 界需证明（富集函数可能破坏 scaling） |
| ERT-5 | 全局核/边界/gauge/凝聚 | 同一般框架，需逐条证明 |
| ERT-6 | P4 无自由参数 | 富集选择/缩放/权重必须 canonical；否则 blocker |

**与 02 artifacts 的衔接（只读 E0 证据）。** 同级
[`02_artifacts/enriched_rt_checks.json`](02_artifacts/enriched_rt_checks.json)
的精确有理秩测试给出了几个候选富集族的必要秩结果（单胞 E0，不是全局
格式或 SPD 证明）：对五边形 $r=1$，$(P_2)^2$ 富集后
$\dim=12$、面矩秩 $10$（满）、$\operatorname{rank}div=3$、合并秩 $12$；
对六边形 $r=1$，$(P_2)^2$ 的面矩秩仍为 $10<12$，需 $(P_3)^2$ 的
$17$ 维空间（面矩秩 $12$、合并秩 $14$，并选出 $14$ 维子空间）；
对五边形 $r=2$，$(P_3)^2$ 的合并秩 $19<20$（容量仍不足），需
$(P_4)^2$ 的 $26$ 维/所选 $20$ 维；对六边形 $r=2$，$(P_4)^2$ 的
$26$ 维/所选 $23$ 维达到容量。该 artifact 的
`hdiv_trace_rank_tests` 还显示若干 $H_m$ 子空间的面矩秩不随维数增长而
恢复（五边形 $r=1$ 保持 $8<10$，六边形 $r=1$ 保持 $9<12$），与上面的
零迹/边界约束富集秩不变现象一致。**这些测试只证明面矩/散度的必要秩
条件与某些容量可行性；不证明 $W_K$ SPD 的 uniform 界、全局 $B_f$ 单射、
离散 inf–sup、边界/gauge、静态凝聚或收敛。** 另外，artifact 中
“minimal selected subspace”的选取（哪些富集函数、子空间维数）是待锁定
的构造选择，必须按 ERT-6/P4 审计其 canonical 性。

**注意：** 如果“enrichment”只是把 $Q_K$ 改为更大空间而不同时扩大通量
trace，局部 inf–sup 可能恶化；如果只加胞内 bubble 而不加边界迹，trace
障碍仍在。02 文件的具体构造应在此清单下逐条审计。

### 3.3 MFD-inspired（任意凸多边形）

**局部 DOF / 能量。** 按 Gyrya–Lipnikov–Manzini (2016)（文献陈述，
`mfd.md` §A.2–A.4）：

```text
Q_E = P_r(E): n_r=(r+1)(r+2)/2 个矩;
face moments: 每边 deg≤r+1, r+2 个/边 (共 n_e(r+2));
cell flux moments: n_r-1 个 (测试 ∇φ_{E,i}, i=1..n_r-1);
dim X_E = n_e(r+2)+n_r-1;
DIV v 由分部积分定义，DIV: X_E→Q_E 满射；χ=1 行给精确胞平衡。
```

局部度量（论文公式 (2.29)）：

```text
S = N^T R,
M_0 = R S^{-1} R^T,
P = I - N(N^T N)^{-1}N^T,
M(μ) = M_0 + μ P,        μ > 0.
```

- **E0（本文 artifact，单位方形 r=1）**：$\dim X=14$，$\dim Q=3$，
  $\operatorname{rank}DIV=3$，$\ker DIV$ 维 $11$，$\operatorname{rank}N=9$；
  $S=N^TR$ 对称 SPD；$M_0$ 秩 $9$，$P$ 秩 $5$；
  $\mu^*=\operatorname{tr}M_0=193/30$；$\mu=1,\mu^*,2\mu^*$ 均精确 SPD 且
  $M(\mu)N=R$；$M(2\mu^*)-M(\mu^*)$ 非零，显式二次差 $1351/780>0$。
- **E0（现有 probe，五/六边形 r=1）**：`results.json` 记录相同结构
  （例如 $M_0N=R$、两个 $\mu$ 都 SPD 且矩阵不同）；六边形同样闭合。
  这些是**局部**事实，不是全局格式或收敛证明。

**E2 引理（MFD 局部度量的 SPD 条件）。** 假设
(i) $S=N^TR$ 对称 SPD；(ii) $\operatorname{rank}N=n_q$（$N$ 的列数）。
则对任意 $\mu>0$，$M(\mu)=M_0+\mu P$ 对称 SPD，且 $M(\mu)N=R$。

**证明。** $S$ SPD $\Rightarrow$ $M_0=R S^{-1}R^T$ 对称 PSD，且
$\ker M_0=\ker R^T$；$P$ 是正交投影，PSD，$\ker P=\operatorname{span}N$。
$M(\mu)N=M_0N+\mu PN=R$（因为 $R^TN=S$）。若 $x^TM(\mu)x=0$，
则 $x^TRS^{-1}R^Tx+\mu x^TPx=0$；两项均非负，故 $Px=0$ 且 $R^Tx=0$。
$Px=0$ 给出 $x=Na$；$R^Tx=0$ 给出 $R^TNa=Sa=0$；$S$ SPD 推出 $a=0$，
$x=0$。故 SPD。$\square$

**重要限制：** 该证明的条件 $S$ 对称 SPD、$\operatorname{rank}N=n_q$
本身是候选必须证明的引理；E0 只在测试方形/五/六边形 $r=1$ 验证。论文
（文献陈述）指出 $N^TR$ 在常数 $K$ 时包含 $\int\nabla\phi\cdot\nabla\phi$
故 SPD（p. 861 Remark 2.8），但对一般变系数 $K$、一般 $r$/多边形需完整
证明；论文还给出更广的矩阵族 $G$ 替代 $\mu I$，说明构造非唯一。

**一致性 / 核 / 边界 / 凝聚。**

- 一致性 (S2)：对 $q\in P_{r+2}$ 和适当测试通量，
  $[(\Pi K\nabla q)^I,v^I]_E=\int_E\nabla q\cdot v$；$MN=R$ 是其
  矩阵形式的一部分。**注意：** $MN=R$ 只固定 $M$ 在 $\operatorname{span}N$
  上的作用/一致性，不固定 $N^\perp$ 上的稳定性部分；因此 $\mu$ 不同不
  违反一致性。
- 局部 $Q_E$ 的 DIV 满射 + 全局共享面矩 $\Rightarrow$ 局部 $W$ SPD
  （若 $S$ SPD + μ>0）且全局 flux metric SPD；full KKT 仍对称不定；
  pressure Schur $A=B_f^TW_ff^{-1}B_f$ symmetric PSD，其核/SPD 条件
  同 §2（Dirichlet/mixed 无核、pure Neumann 常数核 + gauge）。**但 MFD
  论文只给全边 Dirichlet**（文献陈述）：Neumann/mixed/pure Neumann/goal
  gauge/static condensation 均**不在论文中**，本项目须新定义并证明。
- MFD 的 load $f_h$、Dirichlet 弱泛函 (2.6)、S1 稳定条件假定、inf–sup
  Lemma 5.5/Cor 5.6、误差定理 4.1/5.1/5.7 是文献陈述；其边界/gauge 扩展
  不能从论文直接继承。静态凝聚/压力 Schur 也未在论文出现（文献陈述）；
  代数上可行，但需单独证明并锁定。

**引理 / blocker 清单。**

| 编号 | 命题 | 状态/blocker |
|---|---|---|
| MFD-1 | `N^T R` 对称 SPD、`rank N=n_q` | E0 在方形/五/六边形 r=1 验证；一般 $r$/多边形/变系数待证（论文在常数 K 下的论证不足以覆盖本项目全部声明；变系数需 Π 处理） |
| MFD-2 | $M(\mu)$ SPD + $M(\mu)N=R$ | **E2 已证**（条件于 MFD-1）；但 $\mu$ 自由 |
| MFD-3 | DIV 满射、χ=1 胞平衡、局部 $B_K$ 满秩 | E0 计数/构造在测试多边形闭合；一般证明待做 |
| MFD-4 | (S1) mesh-uniform 双侧谱界 | 论文**假设**；对推荐 $\mu=\operatorname{tr}M_0$ 未给常数/证明；本文 E0 仅单 patch |
| MFD-5 | 全局 $\ker B_f$ 刻画 + 离散 inf–sup | 论文 Dirichlet-only 证明可作参考；Neumann/mixed/pure Neumann/gauge 需本项目新定义和证明 |
| MFD-6 | 静态凝聚/ Schur SPD/条件数 | 论文无；需新证明 |
| MFD-7 | P4 | **直接冲突**：$\mu_E$ 自由；$G$ 矩阵族更广；锁 $\mu=\operatorname{tr}M_0$ 是新 spec 约定，仍需 uniform 谱界证明 |
| MFD-8 | 与物理能量一致 | $M(\mu)$ 不是 physical Gram $\int\Lambda^{-1}\phi\cdot\phi$；不同 $\mu$ 给不同离散能量/解（非多项式数据），不能声称“能量由材料唯一确定” |

### 3.4 Hybrid/HHO

**局部空间与能量（文献陈述，`hho-fve.md`）。** 对 $k\ge0$（2D）：

```text
U_T^k = P_k(T) × ∏_{F∈∂T} P_k(F)   (或 2016 的 U^{k,l}: P_l(T)×∏ P_k(F));
dim = (k+1)(k+2)/2 + n_F(k+1).
```

局部 reconstruction $p_T^{k+1}:U_T^k\to P_{k+1}(T)$ 由局部 Neumann 问题
定义（闭合 $\int_T(p_T-v_T)=0$），局部能量：

```text
a_T(u_T,v_T) = (κ ∇p_T^{k+1}u_T, ∇p_T^{k+1}v_T)_T + s_T(u_T,v_T),
```

其中 2017 Eq (22)：
$s_T=h_T^{-2}(\delta_T^k u_T,\delta_T^k v_T)_T+
\sum_F h_F^{-1}(\delta_{TF}^k u_T,\delta_{TF}^k v_T)_F$，
Eq (23)：
$s_T=\sum_F h_F^{-1}(\delta_{TF}^k u_T-\delta_T^k u_T,\,
\delta_{TF}^k v_T-\delta_T^k v_T)_F$；
$\delta_T^k v_T=\pi_T^{0,k}(p_T^{k+1}v_T-v_T)$，
$\delta_{TF}^k v_T=\pi_F^{0,k}(p_T^{k+1}v_T-v_F)$。
系数 $h_F^{-1},h_T^{-2},\kappa_{TF}/h_F$ 由几何扩散系数给出，**无自由
数值调优系数**（选定公式后）。论文列出 (22)/(23) 等多种稳定化都满足
(S1)–(S3)，故**公式族非唯一**（选择本身是 spec 决定）。

**局部核与 SPD 精确分析（E2）。**

- 局部重建 $p_T$ 的 Neumann 问题核为常数，由 $\int_T(p_T-v_T)=0$ 唯一
  固定；这是几何/方程定义的唯一解，没有自由权重。
- $a_T$ 对称。它是 **PSD 而非 SPD**（在原始 $U_T^k$ 上）：零能量当且仅当
  对每个胞 $\nabla p_T=0$（$p_T$ 常数）且稳定化残差为零。由闭合条件
  $p_T$ 常数 $=v_T$ 的胞均值；$\delta_T=0$ 迫使 $v_T=p_T$ 常数（这里
  用 $v_T\in P_k$ 与 L2 投影到 $P_k$ 为恒等）；$\delta_F=0$ 迫使每个面
  迹 $v_F=p_T|_F$ 同一常数。因此
  $$ \ker a_T = \operatorname{span}\{\text{局部常数 (cell 常数 = 各面常数)}\}. $$
  对满足 (S1) 的稳定化，局部能量范数
  $\|v_T\|^2_{1,T}=\|\nabla v_T\|^2_T+\sum_F h_F^{-1}\|v_F-v_T\|^2_F$
  的零空间同样是局部常数，所以上述结论在 (S1) 下成立。商空间
  $U_T^k/\text{局部常数}$ 上 $a_T$ 严格正定（由 (S1)）。
- **全局：** $a_h=\sum_T a_T$ 对称 PSD；在连通网格上，其核是全局常数
  模态（逐胞常数相等且等于面迹）。强齐次 Dirichlet（所有边界面 DOF
  固定为 0）下，邻接传递使核为 $\{0\}$，故 $a_h$ 在 $U_{h,0}^k$ 上 SPD
  （条件于 (S1) 与网格连通；文献 2017 §3 讨论）。pure Neumann 下全局
  常数核仍在，需 gauge（零均值或等价约束）；mixed 边界需新定义边界迹/
  自然条件，文献未给。
- **Schur/静态凝聚：** 消去胞内压力 DOF 得骨骼 Schur
  $A_{FF}-A_{FT}A_{TT}^{-1}A_{TF}$。在强 Dirichlet 下 $A_{TT}$ SPD
  （固定面迹后局部能量正定；需证明），全局 Schur SPD；pure Neumann 下
  Schur 有常数核（face 常数）需 gauge。局部重建/稳定性常数依赖 $\kappa$
  与网格；文献 (S1) 常数未显式计算。**弱 Dirichlet** 的 2017 §5.1
  形式含用户依赖罚参数 $\zeta>0$（coercivity for $\zeta\ge1$），
  这是 P4 违规的自由参数，除非有几何/最优闭式规则。

**守恒与目标合同（文献陈述 + 推论）。** HHO 的 face 未知量是单值多项式
trace $u_F$，不是有向面差 $y$；face 方程是通量连续性/transmission
condition，local balance 在离散解 $u_h$ 处成立（2017 Lemma 3），不是
任意 DOF 的单值通量恒等式，也没有 $E$ 使 face flux $=dE/dy$（有向面差）。
若取 $E_h=\frac12 a_h(u_h,u_h)-l_h(u_h)$，$a_h$ 对称使 assembled matrix
为 Hessian；cell residual/face continuity 是 $dE/dx$ 的分量（reviewer
inference），但坐标是 HHO 的 (cell,face) DOF，不是面差变量。目标 contract
的 `face_flux=dE/dy` **未满足**，不能由 HHO 论文的 energy norm 代替。

**引理 / blocker 清单。**

| 编号 | 命题 | 状态/blocker |
|---|---|---|
| HHO-1 | 局部 Neumann reconstruction 唯一性/闭合 | 文献命题；可精确有理验证（建议 patch，未实现） |
| HHO-2 | (S1)–(S3) 对锁定稳定化公式 | 文献假设/命题；常数依赖 $\kappa$、mesh；本 repo 尚未证明/实例化 |
| HHO-3 | 局部核恰为局部常数，商空间 SPD | **E2 证明見上**（条件于 (S1)/(S3) 与投影性质）；局部原始空间非 SPD |
| HHO-4 | 全局强 Dirichlet SPD、pure Neumann 常数核 | 文献讨论/强 Dirichlet；mixed/Neumann/gauge 需新定义与证明 |
| HHO-5 | 静态凝聚 Schur SPD/核 | 代数框架明确；本项目未证明/实现 |
| HHO-6 | 边界完整性 | 三篇文献只覆盖齐次强 Dirichlet；Neumann/mixed/非齐次 Dirichlet（弱边界）缺；弱 Dirichlet 的 $\zeta$ 是自由参数（P4 blocker） |
| HHO-7 | 守恒/能量目标 | conservation 只在解处；face 变量非有向面差；`face_flux=dE/dy` 不成立；无任意状态通量单值恒等式 |
| HHO-8 | P4 | 选定公式后系数几何/材料确定（无自由标量）；但稳定化公式选择非唯一；若引入权重/罚 $\zeta$ 则违反 P4 |
| HHO-9 | 均匀稳定性/误差 | 文献有 $h^{k+1}$ 能量/$h^{k+2}$ L2（强 Dirichlet、指定 (S1)–(S3) 等假设下）；本项目一般边界/多边形需重证 |

### 3.5 Custom energy-compatible

这里指不预先限定为 RT/MFD/HHO，而直接按能量/SPD/一致性要求设计局部空间
与 metric 的路线。给出三类子型：

**(Ca) 物理 Gram 型（canonical）。** 若 $X_K$ 有显式可积函数基
$\{\phi_i\}$ 且基独立，定义 $W_K=\int_K\Lambda^{-1}\phi_i\cdot\phi_j$。
则：

- **E2**：$W_K$ 对称。（若代码/装配破坏对称需单独修。）
- **E2**：若 $\Lambda$ 一致椭圆、$\{\phi_i\}$ 独立，则 $W_K$ SPD。
  证明：$c^TW_Kc=\int_K\Lambda^{-1}|\sum_i c_i\phi_i|^2\ge
  \lambda_{\max}^{-1}\|\sum_i c_i\phi_i\|_{L^2}^2>0$（$c\ne0$，基独立）。
- 连续性/一致界：$W_K$ 对应 $L^2(\Lambda^{-1})$ 内积；从 DOF 向量范数到
  $L^2$ 的等价常数需要基归一化/网格 shape regularity；得到 (S1) 是
  **待证引理**，不是 Gram 自动给出。
- 面矩满秩、div 兼容、全局核/边界/凝聚仍需逐条证明；Gram SPD 不替代这些
  （见 §1.4 五边形例子：物理 Gram 可以 SPD 但 trace 秩不足）。
- P4：Gram 由 $\Lambda$ 与几何唯一确定（选定独立基后矩阵按合同变换，不改变
  能量/解）；无自由标量。但若基/积分规则引入可调缩放、权重、经验求积阶，
  仍需审计；固定求积阶须由精确性/几何锁定。

**(Cb) 投影/最小化度量型。** 例如 MFD 的 $M(\mu)$、或更一般的
$\min \|W-W_0\|_F^2$ s.t. $W=W^T$、$W N=R$、$W\succeq tW_0$ 等。此类
可产生确定性矩阵，但必须区分：

- 约束 $WN=R$ 只固定部分作用（§3.3）；剩余自由度需要**额外的 canonical
  规则**才能唯一确定；
- 目标函数中的 $W_0$、范数、正则化/稳定化权重、阈值 $t$ 都是新的选择；
  若不能由几何/材料闭式唯一确定或证明为最优，则 P4 blocker；
- 可行性（SPD 解存在）不是自动的：需要线性约束 + PSD 的可行性证明；若
  不可行，应给 Farkas/精确对偶证书。repo 的 `r3g-salvage` 报告给出了一个
  最小 2D patch 的 Farkas 证书（E0），说明“能量级约束 + face 数据”可能
  不可行；`wex-1`/`anq-1` 给出 P2/Q2 级别的反例/不匹配（候选特异）。
  这些证明的是某锁定 ansatz 不可行，不是所有 custom 空间的普遍不可能定理。

**(Cc) 精确局部最小化/Schur 型（HDG/HHO 类能量）。** 以共享面迹矩
$\lambda$ 为全局变量，定义
$J_K(v_K;\lambda)=\frac12\int_K\Lambda\nabla v_K\cdot\nabla v_K-\int_K fv_K$，
约束 $v_K|_{\partial K}=\lambda$（可加稳定化/约束），令
$\widehat E_h(\lambda)=\sum_K\min_{v_K}J_K(v_K;\lambda)$。则其 Hessian
是局部消元后的 Schur 补；若每个局部极小问题严格凸且唯一的，Schur 补
SPD（在适当的边界/核处理下），并且由包络定理对 $\lambda$ 的导数给出数值
通量。风险：

- 必须证明局部 minimizer 存在唯一、约束空间与边界定义一致；
- 若有附加稳定化/penalty/权重，它们进入同一 functional，P4 审计不可跳过；
- “KKT 鞍点被称为最小化”不等于它真是能量极小：repo 的 `hdg-schur`
  反例警告必须验证被消元的方程确实是 $J_K$ 的平稳方程，否则包络/Schur
  导数公式不成立；
- 共享面迹仍是全局未知量，D0 高阶机制需明确是否满足（cell moments 非
  强制，但需要作为真实解自由度进入方程）。

**引理/blocker 总清单（custom）。**

| 编号 | 命题 | 状态/blocker |
|---|---|---|
| CE-1 | 选定空间的基独立/unisolvence | 具体构造所需；Gram SPD 的前提 |
| CE-2 | $W_K$ 对称 SPD（物理 Gram 或选定 metric） | 物理 Gram **E2 条件命题**；最小化 metric 需显式证明 SPD/可行性 |
| CE-3 | 面矩满秩、div 兼容、B 满列秩 | 独立于 CE-2；需按空间证明；零迹 bubble 不可修复 trace |
| CE-4 | 全局核/边界/gauge/凝聚 | 同 §2；需具体空间 inf–sup/Poincaré |
| CE-5 | mesh-uniform 稳定性 | 需 scaling/shape regularity；数值特征值不够 |
| CE-6 | P4 无自由参数/权重/阈值 | 任何 $W_0$、权重、正则化、稳定化标量、经验阈值均需锁定并证明；不可把“优化得到唯一解”当作无参数 |
| CE-7 | 与目标能量合同/一致性 | 能量级精确 $\not\Rightarrow$ 物理通量精确（repo `wex-1`/`anq-1` 证据）；需分别证明残差/通量/误差 |
| CE-8 | 最优性/不可行证书 | 若约束不可行，给 Farkas 精确证书；若可行，给精确 SPD 分解与 uniform 界 |

---

## 4. P4 与能量构造的冲突

### 4.1 参数分类（P4 审计口径）

依据 [`docs/assumption-ledger.md`](../../../../docs/assumption-ledger.md) 的 P4
硬红线：**不得含自由罚参数、稳定化幅度、权重或经验阈值；只允许由几何、
材料、维度唯一确定或精确代数定义导出的量；若必须有参数，必须给出严格
闭式/最优估计并证明作用，否则不用。** 按此把候选中的量分三类：

- **G（geometry/material determined）**：$\Lambda$、胞/边几何、长度/面积、
  $h_K,h_F$、法向/定向、常数多项式基点；固定 exactness 的求积阶
  （$n=2r+8$ 等，按 $r$ 固定，不含问题相关调节）。
- **S（spec convention / normalization）**：基的归一化、DOF 排序、gauge
  的归一化（$\int u=0$ 等）、固定求积规则、选定的 canonical 公式
  （如 HHO (22) 或 (23)、$\mu=\operatorname{tr}M_0$ 的锁定规则）。
  S 不一定是“调优参数”，但必须写入锁定 spec，并在 Lean/实现一致；S 若
  含无法由几何/材料推导的额外标量，则升级为 F。
- **F（free parameter / weight / threshold）**：可任意取值的标量/矩阵/
  权重，改变离散解或离散能量，且没有唯一闭式/最优证明；P4 **禁止**。
  MFD 的 $\mu_E$（作为自由量）、更广的 SPD 稳定化矩阵 $G_E$、HHO 弱边界
  penalty $\zeta$、任意稳定化乘子 $c$、未锁定的重构/富集权重、经验求积
  阈值都属于此类（除非另行锁定并证明）。

### 4.2 MFD $\mu_E$ 冲突（重点）

**文献事实（`mfd.md`）：** 论文公式 $M_E=M_0+M_1$，$M_1=\mu_E P$，
称 $\mu_E$ 是 scalar factor “usually the trace of matrix $M_0$”，并明确
存在更广的矩阵族；论文假设 (S1) 存在网格无关 $\sigma_*,\sigma^*$，但没有
为 $\mu_E=\operatorname{tr}M_0$ 推导显式常数，也没有声称这是唯一/最优。
Paper B 低阶只给“推荐 mean trace of the first term”，允许任意 SPD $G_c$
并有谱界假设；高阶公式委托 Paper A。**因此“MFD 无参数”不是论文事实。**

**E0 非唯一性证书：** 见 §3.3 及
[`03_artifacts/mfd_square_mu_exact.json`](03_artifacts/mfd_square_mu_exact.json)：
$\mu=1,193/30,193/15$ 都给精确 SPD、$M(\mu)N=R$，但矩阵不同；局部
二次能量 $c^TM(\mu)c$ 对同一 $c$ 不同（例如 witness 差值 $1351/780>0$）。
对非多项式 $f$/变系数/边界数据，不同 $\mu$ 一般产生不同离散解（需 E1/E2
求解验证；局部的 E0 差异已证明离散能量本身不唯一）。

**哪些部分被一致性固定：** $M(\mu)N=R$ 固定 $M$ 在 $\operatorname{span}N$
（一致性梯度测试空间）上的作用；$P$ 方向（$N^\perp$，稳定性方向）上的
系数 $\mu$ 未被 (S2) 固定。这正是“稳定化项”的本质。因此：

- 若保留 $\mu_E$ 为自由参数：直接违反 P4，不能作为参数自由候选；
- 若锁定 $\mu_E=\operatorname{tr}M_0$（或其他几何闭式）：需要在 spec 中
  明确写为定义，并证明 (i) $S=N^TR$ SPD/rank 条件；(ii) 该固定规则的
  mesh-uniform (S1) 双侧界（显式或严格论证）；(iii) 该规则是 canonical
  还是仅 convention（若仅 convention，需说明为何满足项目 P4 口径）；
  (iv) 所有边界/load/gauge 处理同样无自由参数；
- 若改用 $M_F=R(R^TN)^{-1}R^T+P G P$（Paper B 一般 $G$）：更一般地暴露
  $G$ 的自由度，除非 $G$ 被几何闭式/最优性规则唯一确定；
- 数值上固定 patch 的 $M(\mu)$ 特征值为正只是 E1；代数证明必须覆盖
  所有 $\mu>0$（本文 E2）或所有网格/patch 族（尚未）。

### 4.3 HHO 稳定化、重构权重与边界罚

- **局部 reconstruction $p_T^{k+1}$**：由局部 Neumann 问题唯一确定（核
  常数由均值闭合固定）；其系数由 $\kappa$、几何和局部矩阵逆给出，没有
  自由权重。若实现中把投影/L2 内积替换为带权投影，权必须由几何/材料
  唯一确定或证明等价，否则是 F。
- **稳定化形式：** (22)、(23)、以及 2015/2016 的 $\kappa_F/h_F$ 版本都满足
  (S1)–(S3)（文献陈述），因此**公式选择是非唯一的**。一旦锁定某个公式，
  其系数 $h_F^{-1}$、$h_T^{-2}$、$\kappa_{TF}/h_F$ 由几何/材料确定，无
  自由数值调优；但：
  - 若乘任意稳定化幅度 $c>0$（例如 $c\,s_T$），则 $c$ 是 F（除非证明
    最优/唯一；文献没有）；
  - 若在 (22)/(23) 之间按问题选，属于 problem-dependent 选择，违反
    “不按问题调参”；
  - (S1)/(S3) 是设计条件而不是唯一性定理，故“选定公式”是 spec 声明。
- **弱边界 Nitsche：** 2017 §5.1 形式含用户依赖罚 $\zeta>0$（coercivity
  for $\zeta\ge1$）；虽然任何 $\zeta\ge1$ 可能稳定，但没有唯一 canonical
  值/最优估计，按 P4 红线属于自由参数；若使用强 Dirichlet 则无此参数，
  但文献只覆盖 strong homogeneous Dirichlet，Neumann/mixed 需新定义。
- **重构/输出：** HHO 的 face flux 是一侧 trace；若为 $L^2$ 输出做
  post-processing，重构权重若由对偶/投影方程定义且无自由标量，则不是
  调优参数；任意加权平均/修正权重则是 F，且不能改变离散解本身。
- **网格/scaling 常数：** (S1) 中的 $\eta$ 依赖 $\kappa$ 与网格 regularity
  常数；不是可调数值参数，但必须证明 mesh-independent（或明确依赖），
  不能被当作自由参数吸收误差。

### 4.4 Custom/enriched/其他

- **富集函数的选取/缩放：** 若 $\{\phi_i\}$ 是基，则基变换 $W\mapsto
  A^TWA$ 只改变坐标，不改变能量/解；因此单纯基选择不是 P4 问题。但
  “加入哪些独立函数、每个面的 enrichment 权重、是否按胞大小归一化”若
  不由几何/材料唯一确定，会改变离散空间/能量，属于 F 或至少 S（须锁定
  并说明唯一性）。
- **物理 Gram 的求积/积分规则：** 对多项式被积函数，固定精确阶是几何/
  代数确定的；对非仿射有理函数/非多项式系数，$2r+8$ 等固定函数是 S，
  不是按问题调参；但需证明收敛/误差，不得用“求积收敛”掩盖误差。
- **MFD 的载荷/边界 quadrature：** 对非多项式 $f,g$，高阶 exactness
  只对多项式有效；固定阶 Gauss 是 S，若按问题选阶/加阈值则是 F。论文
  未给 nonpolynomial quadrature 规则，需新锁定。
- **Gauge：** $\int_\Omega u=0$ 是 canonical 归一化（S，不改变能量/解，
  只固定常数）；若使用加权 gauge $w^Tu=0$ 且 $w$ 任意，只要 $w^Tc_0\ne0$
  就只改常数归一化，不改变梯度/通量；但仍应锁定为 $\int u=0$ 或等价。
- **Optimization/regularization：** 任何 $W_0$、权重矩阵、$\varepsilon$、
  秩阈值、最小特征值阈值都是 F 除非有严格最优/几何闭式证明；不能把
  “优化问题有唯一解”误认为“无参数”，因为目标函数本身可能引入参数。

### 4.5 参数/P4 审计表（候选汇总）

| 量/构造 | 类别 | 说明/判定 |
|---|---|---|
| $\Lambda$、几何、$h_K,h_F$、法向、面积/长度 | G | 由 PDE/几何确定；网格 regularity 常数依赖须证明而非调参 |
| RT/MFD/HHO 多项式基/DOF 归一化 | S | 基变换合同变换；需锁定与实现一致 |
| 固定多项式 exactness 求积阶 | S-G | 由次数确定的固定规则；非多项式误差需分析 |
| $RT$ physical Gram $W_K$ | G | 由 $\Lambda$ 与基唯一确定；无自由标量；仍需 uniform 界证明 |
| MFD $\mu_E$（自由） | **F** | 直接违反 P4；$M(\mu)$ 非唯一 |
| MFD 锁定 $\mu=\operatorname{tr}M_0$ | S 但需证明 | 新 spec convention；必须证明 uniform (S1)、作用/最优性；论文仅说 usually |
| MFD 一般 SPD 稳定化矩阵 $G_E$ | **F** | 矩阵自由度更大；除非 canonical 唯一规则 |
| MFD 一致性矩阵 $N,R$ | G-S | 由多项式/几何和精确积分定义；$N^TR$ 的 SPD 需证明 |
| HHO reconstruction $p_T$ | G | 局部 Neumann 问题唯一（均值闭合）；无自由权重 |
| HHO 稳定化公式选择 (22)/(23)/... | S | 公式族非唯一；必须锁定；选定后系数几何/材料给出 |
| HHO 稳定化幅度 $c$ / 权重 | **F** | 无唯一性证明则为调参；违反 P4 |
| HHO 弱 Dirichlet 罚 $\zeta$ | **F** | 文献明示 user-dependent；除非另有 strict 最优/闭式规则 |
| HHO gauge/边界归一化 | S | 需锁定；不改变物理解只差常数 |
| Enriched 基函数/富集权重/选择 | S or **F** | 基变换合同可控；富集构造/权重若几何不唯一则为 F |
| Custom metric $W_0$/正则化/阈值 | **F**（除非证明） | “最小化唯一”不等于无参数；需可行性与 canonical 证明 |
| Gauge $\int u=0$ | S | 锁定即可；需 $g^Tc_0\ne0$ |
| 数值 solver 容差/对称化 | 实现参数 | 非格式参数，但必须在证明口径外单独处理；不能掩盖矩阵错误 |

---

## 5. 最小精确 patch 检查建议与不可行证书

### 5.1 已经执行的 E0 精确有理 patch（本文 artifacts）

**(A) `rt1_patch_exact.py`**（单位方形两三角形，$r=1$，$\Lambda=I$，
标量 $P_1$，物理 Gram $W_K=\int_K\phi_i\cdot\phi_j$）。已精确验证：

1. 两胞局部 DOF 矩阵 $D$ 可逆（$\det D=1/216$）、局部 $W$ SPD、
   局部 $K$ Schur SPD；局部 full KKT 对称不定（惯性 8 正、3 负）。
2. 全局通量 mass $W$（14×14）对称、Sylvester 主子式全正 $\Rightarrow$ SPD；
   $\operatorname{rank}B=6$ 满列秩。
3. **Dirichlet/all-free**：$W_{ff}$ SPD，$\operatorname{rank}B_f=6$，
   Schur $A=B_f^TW_{ff}^{-1}B_f$ 精确 SPD。
4. **mixed_lr**（左/右 D，下/上 N）：$W_{ff}$ SPD，rank 6，Schur 精确 SPD。
5. **mixed_bl**（下/左 D，上/右 N）：$W_{ff}$ SPD，rank 6，Schur 精确 SPD。
6. **pure Neumann**：自由通量 6，$W_{ff}$ SPD，$B_f$ 秩 5，Schur 秩 5
   （6×6），核一维且恰为逐胞常数向量；gauge $\int u=0$ 在常数上为 $1$，
   Schur 限制到 gauge 子空间精确 SPD；gauge 增广 KKT 大小 13、秩 13
   （非奇异但对称不定）。
7. **兼容性**：$f=1$、$g_N=1/4$ 时精确 $\int_\Omega f-\int_{\Gamma_N}
   g_N=0$；$f=2$ 时精确兼容残差 $1$（不可解）。

输出见 [`03_artifacts/rt1_patch_exact.json`](03_artifacts/rt1_patch_exact.json)。

**(B) `mfd_square_mu_exact.py`**（单位方形 $r=1$ MFD）。精确验证：

- $\dim X=14,\dim Q=3,\operatorname{rank}DIV=3,\dim\ker DIV=11$；
- $\operatorname{rank}N=9$，$N^TR$ 对称 SPD；
- $M_0=R(N^TR)^{-1}R^T$ 秩 9，$P=I-N(N^TN)^{-1}N^T$ 秩 5；
- $\mu^*=\operatorname{tr}M_0=193/30$；$\mu=1,\mu^*,2\mu^*$ 三者精确 SPD
  且 $M(\mu)N=R$；显式二次差 $1351/780>0$。

输出见 [`03_artifacts/mfd_square_mu_exact.json`](03_artifacts/mfd_square_mu_exact.json)。

**复跑命令：**

```sh
cd /Users/jage/AI/hofvm
python3 research/energy/compatible-flux-spaces/03_artifacts/rt1_patch_exact.py
python3 research/energy/compatible-flux-spaces/03_artifacts/mfd_square_mu_exact.py
```

这些脚本不导入/修改现有 adapter，只依赖 SymPy 精确有理数；输出 JSON 完整
记录 exact minors/ranks/strings。

### 5.2 建议的最小精确 patch 检查（按候选）

以下检查是**设计提议**；除 §5.1 两项外尚未执行。

1. **RT/MFD 2-cell patch（推广现有 RT patch）**：
   - 取两个共享一边的多边形（先有理四边形，再五边形+四边形），$r=1$；
   - 精确装配 $W$、$B$、$B_f$；检查 $W$ SPD（精确分解）、面矩满秩、
     $\operatorname{rank}B_f$、Schur 核；
   - 对 Dirichlet/mixed/pure Neumann/gauge 四种边界分别记录
     exact Schur SPD/PSD 与兼容 residual；
   - 对 MFD 同一 patch 取 $\mu=\operatorname{tr}M_0$ 与 $2\operatorname{tr}M_0$，
     对非多项式载荷/非多项式边界（或用非多项式精确解）检验解/面通量是否
     不同；若不同，则锁 $\mu$ 规则是必要 spec 内容（E0/E1 敏感性）；
   - 对任意 DOF perturbation 检查 cell residual/global conservation identity
     （不是只对解），避免把“解处守恒”误当结构恒等式（RT/MFD 的 χ=1 行
     对任意通量成立；HHO 不是）。
2. **Enriched RT 不可行/可行性证书**：
   - 先在五边形 $r=1$ 上精确计算 $L_K(V_r)$ 的秩（已有结果 8<10）；
   - 若采用 zero-trace 富集，计算 $L_K(V_r\oplus E)$ 的精确秩，验证仍为 8；
     这给出**不可行证书**（不能独立指定 10 个面矩）；
   - 若采用非零迹富集，给出具体基与精确秩 $=10$、$\operatorname{rank}B$
     $=\dim Q$、$W$ SPD（Sylvester）证书；同时检查 P4（富集规则是否
     geometric-only）。
3. **HHO $k=1$ 单胞/2-cell patch**：
   - 在参考三角形上构造 $U_T^1=P_1(T)\times\prod_F P_1(F)$，精确解局部
     Neumann 问题得 $p_T$；
   - 分别用 (22)/(23) 稳定化（以及若讨论的弱边界形式带 $\zeta$）构造
     $a_T$；精确检查：对称、核 $=\operatorname{span}\{$局部常数$\}$、
     商空间/补空间上 SPD（用有理基与 Sylvester）、多项式一致性
     $s_T(I^k w,\cdot)=0$（$w\in P_2$）；
   - 检查两个稳定化矩阵不同（例如存在 $u,v$ 使 $s_{22}(u,v)\ne s_{23}(u,v)$）；
     这支持“公式选择是 spec 自由度”；
   - 两胞共享边装配，强 Dirichlet 边界面 DOF 固定 0，检查 skeletal
     Schur SPD；去掉边界固定检查常数核与 gauge 条件；
   - 如需证明 P4 风险，可显示弱 Dirichlet penalty $\zeta$ 改变矩阵但
     无 canonical 唯一值。
4. **Custom metric 可行性/Farkas patch**：
   - 锁定候选空间的 $W=W^T$、$WN=R$、$W\succeq W_0$ 等约束，在最小
     patch 用精确线性代数检查 PSD；若不可行，输出 $y^TA=0,y^Tb\ne0$
     形式的 Farkas/对偶证书（参照 `r3g-salvage` 的报告方法）；
   - 若可行，输出唯一性条件（目标严格凸 + 约束秩）与 canonical 参数
     审计；不得把“最小化唯一”当作 P4 通过而忽略 $W_0$/权重。
5. **Non-affine quad RT patch**：重复 `rt1_patch_exact` 的非仿射 bilinear
   quad，精确积分有理 Piola 基（SymPy rational）检查 $W$ SPD、face moment
   rank/div rank；把固定 Gauss 阶结果与精确有理值比较，量化求积误差；
   同时记录 non-affinity 参数，避免把 patch 结果当成所有 quad 的 E2。

### 5.3 精确 patch 不能证明什么

- 单一 patch E0 的 SPD/秩结论**不能**推出所有网格族的 (S1)/(inf–sup)；
  E2 需要参数化/几何证明，E3 需要一致性+逼近+稳定性；数值特征值仅为 E1。
- 精确 patch 中 `W` 对称/SPD 是具体有理矩阵证书；不能替代 symbolic 的
  basis independence/Piola/div 证明（对一般 $r$、一般多边形）。
- patch 中 pure Neumann 的 1 维常数核不能证明一般网格没有额外 spurious
  kernel；必须证明 inf–sup/Poincaré。
- 局部 $\mu$ 敏感性 patch 证明“不同 $\mu$ 能量/矩阵不同”，但若只在多项式
  精确解上测解可能偶然相同；应补非多项式/非齐次边界才能证解敏感（E1/E2）。

---

## 6. 未决义务与证据边界

### 6.1 本文新增 E0/E2 事实汇总

- **E0（本文 script）**：RT1 2-cell 精确 SPD/核/gauge/兼容/KKT 秩；
  方形 MFD r=1 的 $\mu$ 非唯一与 SPD 证书。
- **E2（本文代数证明）**：
  - 定理 1（Schur PSD/SPD、KKT 不定/可逆、核 = ker B）；
  - 命题：$B_f$ 在 D/mixed 下常数不在核，pure Neumann 下常数在核（基于
    装配结构；无其他核仍需具体空间证明）；
  - 命题：pure Neumann 兼容条件与 gauge 增广非奇异（条件于核=常数）；
  - 命题：HHO 局部能量核=局部常数（条件于 (S1)/(S3) 与重建闭合）；
  - 命题：MFD $M(\mu)$ SPD + consistency（条件于 $N^TR$ SPD/rank N）；
  - 命题：physical Gram SPD（条件于基独立/一致椭圆）。
  这些 E2 的适用范围分别标明；不要把条件命题当作已 discharge 的格式定理。
- **E0（现有 probe，引用）**：经典 $RT/V_r$ 多边形面矩秩障碍
  （$n_e\le r+3$ 必要；五/六边形反例），以及 MFD 在五/六边形的局部
  精确构造（`probe/energy/pf-rt-polygon/`）。
- **E1**：本文没有新数值试验；现有 `pf-rt-tri`/`pf-rt-quad` 的 E1 观测
  不因本文分析升级为 E2/E3。
- **文献陈述**：MFD/HHO 的 DOF、S1/S2、误差定理、边界缺口/参数自由度；
  详见 `mfd.md`/`hho-fve.md`/`rt-divmatch.md`。
- **设计提议**：Enriched RT 非零迹构造、custom metric 锁定规则、§5.2 的
  patch 计划均为未验证提议。

### 6.2 当前格式级 blocker（不修改现有实现）

1. **物理桥未 completion**：Lean 仅有抽象 `KktAlgebra`；`W_K` 的实际
   Gram/RT/Piola/几何定义、$B_f$ 单射性（P0-B）、边界/gauge 都未 discharge。
2. **一般多边形**：经典 RT 有面矩容量障碍；MFD 有 $\mu$ 自由与
   uniform S1 未证；Enriched 构造未锁定；HHO 的边界/稳定化公式族/
   face-difference contract 未闭合。
3. **全局稳定性**：即使局部 SPD/秩通过，也需 mesh-uniform 的 $W$ 谱界
   与 inf–sup/Poincaré 常数；现有数值小特征值不能证明。
4. **P4**：当前没有候选在“一般多边形 + 能量构造 + 通用边界”下同时满足
   无自由参数与已证明 uniform 稳定；MFD 需要锁 $\mu$ 规则并证明；
   HHO 需要锁定稳定化公式并解决边界（强 D 无罚 vs 弱 D 有 $\zeta$）；
   custom/enriched 需要 canonical 构造与可行性证书。
5. **边界完整性**：MFD/HHO 文献均缺 Neumann/mixed/pure-Neumann/gauge
   定义与证明；只能把现有 RT adapter 的边界实现作为实现证据，不能当
   一般多边形格式定理。

---

## 7. 文件与复跑

本文新增（未改既有文件）：

- `research/energy/compatible-flux-spaces/03_energy_spd_analysis.md`（本文）；
- `research/energy/compatible-flux-spaces/03_artifacts/README.md`；
- `research/energy/compatible-flux-spaces/03_artifacts/rt1_patch_exact.py`
  及 `.json`；
- `research/energy/compatible-flux-spaces/03_artifacts/mfd_square_mu_exact.py`
  及 `.json`。

复跑：

```sh
cd /Users/jage/AI/hofvm
python3 research/energy/compatible-flux-spaces/03_artifacts/rt1_patch_exact.py
python3 research/energy/compatible-flux-spaces/03_artifacts/mfd_square_mu_exact.py
```

现有证据引用（只读）：`probe/energy/pf-rt-polygon/{probe.py,results.json,report.md}`、
`probe/energy/pf-rt-tri`、`probe/energy/pf-rt-quad`、`py/fvm_research/adapters/pf_rt_tri.py`、
`pf_rt_quad.py`、`docs/assumption-ledger.md`、`HOFVM/PFRTTri/KktAlgebra.lean`。

**证据边界声明：** 本文所有 E2 命题均显式列出条件假设；本文没有新 E3
收敛定理，也没有改变任何既有候选的 verdict；`03_artifacts` 只含精确有理
单 patch 证书，不是网格族稳定性证明。**矩阵对称不等于 SPD；数值特征值
不等于证明；局部 SPD 不等于全局 SPD。**
