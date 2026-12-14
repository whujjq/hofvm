> **SUPERSEDED（2026-12-14 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# 路线 A 数值格式规格（内部矩 FVM · 与 Lean HOFVM 同型）

> 状态：**S1 规格定稿（2026-12-04）**。本文是数值求解器与论文的唯一格式口径来源。
> 与 `archive/cim-fvm-design.md` 的差异见 §2（该文档 §1.2 的单侧紧致通量**不满足**界面反对称，
> 其 §3.3 自己已标注；路线 A 采用 Lean 已形式化的**单值 SIPG 通量**变体）。
> 数值结果可以合法称为「Lean HOFVM 格式的同型数值验证」，仅当求解器逐项实现本规格。
> **零基础读者**：先读 `scheme-primer.md`（每个概念与符号都解释的入门导读），再回本文。

---

## 0.5 格式是怎么构造的（总览，看不懂就先读这节）

**一句话**：每个单元用一个二次多项式 $p_K$ 代表解；相邻两胞在公共面上各出一半、算出**一个共用的面通量**；
让每个单元「流出 = 源」，就得到关于单元平均值 $\{u_K\}$ 的线性方程组，解完即得数值解。

### 直觉：三件事

1. **每胞一个二次多项式（重构）**。解 $u$ 在胞 $K$ 里用
   $p_K(x)=u_K+m_K\cdot\xi+\tfrac12\xi^\top H_K\xi$（$\xi=x-x_K$）近似——
   $u_K$ 是单元平均值（守恒量），$m_K$ 是胞内梯度、$H_K$ 是 Hessian（**内部矩**，共 2+3 个）。
   阶数越高多项式越富：P3/P4 就是把 $m,H$ 换成更多 Taylor 分量（10/15 个）。
2. **每面一个共用通量**。面 $\sigma=K\cap L$ 上只算**一个数** $\hat F$，两胞反向使用：
   流出 $K$ 是 $\hat F$，流出 $L$ 是 $-\hat F$。这个数由两部分拼成（见下方最小算例）：
   **扩散倒流项**（两侧梯度取平均）+ **罚项**（两侧多项式在面中点的落差 × η）。
   因为两胞用同一个数，守恒**自动成立**——不需要额外假设。
3. **每胞一个守恒方程**。$\sum_{\sigma\subset\partial K}\hat F_{K,\sigma}=f_K\|K\|$（流出=源）。
   把 $\hat F$ 里对 $\{u_L\}$ 的依赖展开，就得到线性系统 $Au=b$，一次解出全部 $u_K$。

### 完整求解流程（算法，对应 py/cim_fvm）

**输入**：网格、$\Lambda$、源项 $f$、边界值 $u_b$、罚参数 $\eta_0$、阶数（P2/P3/P4）。

1. **定 DOF**：每胞存 $(u_K, m_K, H_K)$（P2 共 6 个数/胞）。
2. **恢复内部矩**：在 $K$ 的一圈邻域里做最小二乘——找一个二次多项式 $q_K$，其**单元平均**尽量贴近邻域的 $u_L$；
   取 $m_K=\nabla q_K(x_K)$、$H_K=\nabla^2 q_K(x_K)$。矩是**从 $\{u\}$ 算出来的**，不是独立未知量。
3. **写重构多项式**：组装 $p_K$（注意常数项带平均保持修正，见 §1.1）。
4. **算面通量**：每个内面算一个 $\hat F$（§1.2 公式），每条边界面单侧算（§1.4）。
5. **装配并求解**：组 $Au=b$，SciPy `splu` 直接解出 $\{u_K\}$。
   （恢复对 $u$ 线性、通量对 $(u,m,H)$ 线性 ⇒ **单次线性求解**，不是迭代格式。）
6. **后处理**：误差三范数（§3）、红灯断言（§4）。

### 每个组件为什么存在（动机）

| 组件 | 解决什么问题 | 没有它会怎样 |
|---|---|---|
| 内部矩 $m_K,H_K$ | 高阶精度的全部来源 | 只剩分片常数，一阶精度 |
| 平均保持常数项（§1.1） | $u_K$ 是单元平均、不是形心点值 | 二次场复现差 $\tfrac12\mathrm{tr}(H\Sigma)$，面跳不归零 |
| 平均梯度 $\{\!\{\Lambda\nabla p\}\!\}$ | 通量单值 ⇒ 守恒自动成立 | 单侧通量在界面不反对称（旧设计文档的老毛病） |
| 罚项 $\eta[\![p]\!]$ | 压制跳、给稳定性/强制性 | 纯中心通量会振荡，强制性无从谈起 |
| 最小二乘矩恢复 | 守恒量只有平均值，高阶信息从邻域拟合得来 | 矩无处可得 |
| 扩圈 + $\sigma_{\min}$ 检查（§1.3） | 保证拟合矩阵可逆（unisolvency） | 边界胞拟合病态，静默出错 |

### 最小算例：一条面上发生了什么

两个相邻四边形胞 $K$、$L$，公共面 $\sigma$，中点 $c=\mathrm{mid}_\sigma$，$K$ 的外法向 $n$：

$$\hat F=\underbrace{-\|\sigma\|\,\tfrac12\bigl(\Lambda\nabla p_K(c)+\Lambda\nabla p_L(c)\bigr)\cdot n}_{\text{倒流：两侧梯度的平均，代表扩散}}
+\underbrace{\|\sigma\|\,\eta\,\bigl(p_K(c)-p_L(c)\bigr)}_{\text{罚：两侧多项式在面中点的落差}}$$

$K$ 记流出 $+\hat F$，$L$ 记流出 $-\hat F$（法向反向、同一个数）——所以两胞账目严格抵消，全局质量
自动守恒。η 越大，两胞多项式在面上被压得越贴合（越像连续），但代价是精度（见 §1.2.1 的张力）。

### 常见疑问（FAQ）

- **$u_K$ 到底是平均还是点值？**——数值侧是**单元平均**（所以重构常数项带修正）；Lean 侧
  `reconstruct` 目前是形心点值口径（P0.3 列了改造）。所谓「两个口径」就是这件事，仅此而已。
- **解出来的到底是什么？**——$\{u_K\}$（单元平均值）；高阶对象是逐胞多项式拼成的 $p_h$，
  误差三范数里第 1、3 个就是对 $p_h$ 的。
- **P3/P4 怎么构造？**——同一条流水线，只是把每胞矩结构升阶（P3：10 分量，P4：15 分量），
  最小二乘拟合升阶多项式；面通量、装配、求解形式**不变**。
- **为什么叫「内部矩」？**——$m_K,H_K$ 是解在胞内的 Taylor 系数（梯度/Hessian）；它们不参与
  守恒方程（守恒只管 $u_K$），由恢复独立闭合——「守恒量 + 独立矩恢复」两轨并行是本格式的核心结构。
- **和 SIPG 什么关系？**——面通量就是 SIPG 数值通量的 FVM 读法：平均梯度 ↔ 交替项，
  跳 ↔ 罚项；这也正是 Lean 侧叫 `sipgFlux` 的原因。

---

## 0. 问题与记号

稳态：$-\nabla\cdot(\Lambda\nabla u)=f$ 于 $\Omega=(0,1)^2$，$u=u_b$ 于 $\partial\Omega$。
$\Lambda$ 对称正定（各向异性实验见 §5）。多边形网格 $\mathcal T_h$（三角形/四边形族），
$h=\max_K h_K$，$x_K=$ 重心，$\xi=x-x_K$，面 $\sigma=K\cap L$，中点 $\mathrm{mid}_\sigma$，
**单位**外法向 $n_\sigma$（由边向量旋转构造，与 Lean `CMath.integratedNormal`
同源：$n_\sigma = \mathrm{rot90}(e_\sigma)/\|e_\sigma\|$，ℝ 层归一化）。

## 1. 三件套（与 `HOFVM/Basic.lean` 逐项对应）

### 1.1 DOF 与重构（↔ `CellMom` / `reconstruct` / `gradP`；构造总览先看 §0.5）

每胞腔：守恒量 $u_K$（1，**单元平均**）+ 内部矩 $m_K\in\mathbb R^2$、$H_K\in\mathbb R^{2\times2}_{\rm sym}$（3）。

$$p_K(x)=\underbrace{\bigl(u_K-\tfrac12\mathrm{tr}(H_K\Sigma_K)\bigr)}_{\text{平均保持常数项}}+m_K\cdot\xi+\tfrac12\xi^\top H_K\xi,
qquad \nabla p_K(x)=m_K+H_K\xi .$$

其中 $\Sigma_K=\frac1{\|K\|}\int_K \xi\xi^\top dx$。**口径要点**（2026-12-04 实测定）：守恒量 $u_K$
是单元平均，而 Lean `reconstruct` 的 `p_K(x_K)=u_K` 把常数项当形心点值；数值侧必须取
平均保持修正（设计文档 §1.1 注），否则跳项 $[\![p]\!]$ 不归零、二次场复现差 $\tfrac12\mathrm{tr}(H\Sigma)$。
论文中如实区分这两个口径（Lean 侧对应改造列入 P0.3）。

### 1.2 单值面通量（↔ `HOFVM.sipgFlux`，内面）

$$\boxed{\;\hat F_{K,\sigma}=-\|\sigma\|\,\bigl(\{\!\{\Lambda\nabla p\}\!\}\cdot n_\sigma\bigr)
+\|\sigma\|\,\eta_\sigma\,[\![p]\!]\;}$$

- $\{\!\{\Lambda\nabla p\}\!\}=\tfrac12\bigl(\Lambda\nabla p_K(\mathrm{mid}_\sigma)+\Lambda\nabla p_L(\mathrm{mid}_\sigma)\bigr)$；
- $[\![p]\!]=p_K(\mathrm{mid}_\sigma)-p_L(\mathrm{mid}_\sigma)$；
- **罚参数** $\eta_\sigma=\eta_0\,\sigma_{\max}(\Lambda)/h_\sigma$，$h_\sigma=\max(h_K,h_L)$（L0.3 裁决 2026-12-06：min/max 单变量对照后统一取 max——等距网格两者相同，非均匀网格 max 误差常数持平或更优；若强制性证明要求 h_min 再切回，代码留 `h_sigma_mode` 开关），默认 $\eta_0=10$
  （缩放依据：FAILURES 账本 A5'，固定 η 对大 $\sigma_{\max}(\Lambda)$ 欠罚）；**2026-12-09 更新：数值最优与默认值存在张力，选择建议见 §1.2.1**；
- $\hat F_{L,\sigma}$ 同式（$n_L=-n_K$），故 $\hat F_{K,\sigma}+\hat F_{L,\sigma}=0$
  **逐面精确抵消**——这是 `sipgFlux_conservation`/`faceFlux_conservation` 的数值对应，
  也是全局守恒望远镜和的来源。**注意 Lean 侧 `hn : nstar w τ = -nstar v σ` 目前是显式假设**；
  数值侧用真单位法向自动满足（`integratedNormal` 反向性，P0.2 已证）。

### 1.2.1 罚参数 $\eta_0$ 选择口径（2026-12-09 补充）——经验最优 vs 理论下界，张力待解

**数值证据**（详见 `numerical-experiments.md`「P4 收敛阶诊断收尾」，探针 `experiments/results-highorder/probes/`）：

- P4 三网格族（quad/tri/kerhaw，u1、Λ=I）末段 L² rate：$\eta_0{=}1$ → 4.77/4.55/4.34（红灯「≥3.8」全绿）；
  $\eta_0{=}2$ → 3.84/3.66/3.71；$\eta_0{=}5,10$ → 3.5–3.8 全红。P2 收敛阶不受 $\eta_0$ 影响，但误差常数 $\eta_0{=}1$ 最小（M2）。
- 机制（probe_p4e2 分解）：恢复矩 rec3/rec4 本征欠阶（~2.4/~1 阶，与 $\eta_0$ 无关），
  $\eta_0{\ge}2$ 时 $\eta$ 加权罚项把该误差放大进解误差；$\eta_0{=}1$ 将罚项稀释 ÷10 后解阶恢复。
  $s_{\min}(A)$ 全配置为正（最低 9.6e-3），未见失正，但 SPD/coercivity 仍未证（见 L1.5/inf-sup 口径）。

**选择建议**：数值实验与论文报告口径取 $\eta_0=1$（P2/P4、光滑解；quad/tri/kerhaw 已验证）。
各向异性缩放 $\eta\propto\sigma_{\max}(\Lambda)/h_\sigma$ 保留（A5' 教训），$\eta_0$ 只是无量纲倍数；
大 $\sigma_{\max}(\Lambda)$ 下 $\eta_0{=}1$ 未单独验证，沿用 M2 的 $\eta_0\in\{1,4,10,40\}$ 扫描确认。

**张力（诚实标注，勿掩盖）**：理论强制性要求 $\eta$ 大——假设账本 H4/hbig 要求
$4\cdot C_{\rm grad} < \eta_\sigma$（`hbridge_eta_large`/`coerConst_pos` 的 coercivity 下界），
而数值最优恰在小罚 $\eta_0{=}1$，且 $\eta_0$ 越大越差。矛盾未裁决，三种可能：
(a) $C_{\rm grad}$ 实际很小，$\eta_0{=}1$ 仍满足 hbig；(b) 强制性界非 sharp，大 $\eta$ 的理论安全以精度为代价；
(c) 需要 $\eta$ 随 $h$/网格族缩放的更细口径（如 $h_{\min}$ 与局部恢复常数）。
**结论口径：经验最优（$\eta_0{=}1$）与理论下界（hbig）的权衡待解。** 论文中数值结果按 $\eta_0{=}1$
报告并注明 hbig 假设未在该取值下核实；理论陈述保留 H4 为假设，不以数值绿灯冒充强制性证明。

### 1.3 更新 + 矩恢复（↔ 守恒量更新 / 独立矩恢复）

**守恒更新（稳态）**：$\sum_{\sigma\subset\partial K}\hat F_{K,\sigma}=f_K\|K\|$，$f_K=\frac1{\|K\|}\int_K f$（精确或二次求积）。

**矩恢复（最小二乘，独立于守恒方程）**：在一圈邻域 $\mathcal N(K)$（含 $K$）求
$q_K\in\mathcal P_2$ 最小化 $\sum_{L}w_{KL}\bigl(\frac1{\|L\|}\int_L q_K-u_L\bigr)^2$，取
$m_K=\nabla q_K(x_K)$、$H_K=\nabla^2 q_K(x_K)$。比较对象是 **$q_K$ 的单元平均**（非点值），
故对二次场精确（设计文档引理 R2）。

**Unisolvency**：设计矩阵需秩 6。邻域不足（边界胞）时**自适应扩圈**到 2-ring 直到
$\sigma_{\min}>$ 阈值；仍不满秩则报红（不静默 lstsq 伪逆）。实现层采用坐标尺度化基
$[1,\xi_1/h_K,\xi_2/h_K,(\xi_1/h_K)^2,\xi_1\xi_2/h_K^2,(\xi_2/h_K)^2]$，再把尺度化系数换回
物理矩 $m\sim h_K^{-1}$、$H\sim h_K^{-2}$；这只是坐标变换，不改变 P2 空间或格式，
但显著改善细网条件数（Kershaw n=128 的最小相对奇异值 1.19e-8 → 2.108e-4）。

### 1.4 边界面（$\sigma\subset\partial\Omega$）

$$\hat F_{K,\sigma}=-\|\sigma\|\,(\Lambda\nabla p_K(\mathrm{mid}_\sigma)\cdot n_\sigma)
+\|\sigma\|\,\eta_\sigma\,\bigl(p_K(\mathrm{mid}_\sigma)-u_b(\mathrm{mid}_\sigma)\bigr)$$

（单侧 + 边界罚项；对称化项 $\pm$ 不加，保持与 Lean `sipgFlux` 同型。）

### 1.5 线性系统

矩恢复对 $\{u_L\}$ **线性**，通量对 $(u,m,H)$ 线性 ⇒ 稳态方程组对 $\{u_K\}$ 是**线性**系统
$A u=b$，逐行 stencil $=\mathcal N(K)$（1 圈）。直接法（SciPy `splu`）解。

## 2. 与 `archive/cim-fvm-design.md` 的差异（口径决议）

| 项 | 设计文档 §1.2 | 本规格（路线 A） | 依据 |
|---|---|---|---|
| 通量 | 单侧 $-\|\sigma\|\nabla p_K\cdot n_\sigma$ | 单值 SIPG（平均梯度+罚项） | 单侧通量无界面反对称（该文档 §3.3 自认）；守恒需单值通量（FAILURES 设计红线）；Lean 已形式化的是单值版 |
| 法向 | 单位 $n_\sigma$ | 同（`integratedNormal` 归一化） | P0.2 |
| 罚项 | 无 | $\eta_\sigma=\eta_0\sigma_{\max}(\Lambda)/h_\sigma$ | A5' 教训 |
| 矩恢复 | 最小二乘（单元平均） | 同 | 引理 R2 |
| 紧致性 | 单侧 stencil $\{K,\sigma\}$ | 1 圈 stencil | 仍紧致（`cellFlux_compact` 同级） |

**论文口径**：`archive/cim-fvm-design.md` §6 的旧双轨数据（单侧通量，tri 1.928/quad 2.029）
只作历史参考，**不得**直接充当本规格格式的收敛证据；一切数字以本轮账本为准。

## 3. 误差度量（论文报告的三个范数）

1. $L^2$ 重构误差：$\|u-p_h\|_{L^2}$，$p_h|_K=p_K$（逐胞二次，高阶求积）；
2. 离散平均误差：$\|u_K-\bar u_K\|_{\ell^2_h}$，$\bar u_K=\frac1{\|K\|}\int_K u$；
3. 破碎 $H^1$：$\|\nabla u-\nabla p_h\|_{L^2}$（逐胞）。

（分片常数 $u_h$ 的 $L^2$ 误差理论为 $O(h)$，不作高阶声称；高阶属于重构 $p_h$。）

## 4. 红灯断言（实验代码内建，跑前必须见红/见绿）

| ID | 断言 | 阈值 | 对应目标 |
|---|---|---|---|
| A1 | 二次场 reproduction：$u$ 二次 ⇒ 解得 $u_K=\bar u_K$ | max err $<10^{-9}$ | R1/R2 同型 |
| A2 | 逐面反对称：$\max_\sigma\|\hat F_{K,\sigma}+\hat F_{L,\sigma}\|$ | $<10^{-12}\cdot$尺度 | `faceFlux_conservation` 同型 |
| A3l | **局部方程残差**（逐胞平衡）：$\max_K\|\sum_\sigma \hat F_{K,\sigma}-f_K\|K\|\|$ | $<10^{-10}\cdot$尺度 | 局部平衡 |
| A3g | **全局质量残差**（望远镜和）：$\|\sum_K(\sum_\sigma \hat F_{K,\sigma}-f_K\|K\|)\|$ | $<10^{-10}\cdot$尺度 | 全局质量守恒 |

（L0.2 口径：面反对称 A2、局部平衡 A3l、全局质量 A3g **三个概念分别验收**；
2026-12-05 前的旧账本把 A3l 称作「全局守恒」，属误标，已作废。）
| A4 | unisolvency：所有胞设计矩阵 $\sigma_{\min}>10^{-10}$ | 全绿，扩圈率有记录 | 良定性 |
| A5 | 收敛阶：P2 矩、光滑解、渐近区 $L^2$ 斜率 | $\ge 1.85$（记账值，不裁剪） | 目标特性 3 |

## 5. 实验矩阵（四模块，Windows `ssh win`）

| 模块 | 变量 | 输出 |
|---|---|---|
| M1 收敛阶 | 网格族{结构四边形、criss-cross 三角、扰动(seed)、Kershaw 型} × n=8,16,32,64,128 × 矩{P1: 仅 m / P2: m+H} | 三范数误差表 + 斜率（渐近区拟合） |
| M2 各向异性/罚参数 | $\Lambda\in\{I,\mathrm{diag}(1,10),\mathrm{diag}(1,100),R_{45^\circ}\mathrm{diag}(1,10)R^\top\}$ × $\eta_0\in\{1,4,10,40\}$ | 误差 + 最小特征值/条件数 |
| M3 守恒残差 | 全部算例 | A2/A3 机器精度列 |
| M4 紧致性/稀疏性 | 每行 nnz、stencil 环数、$\mathrm{bw}(A)$ vs $h$ | 稀疏模式表（证 stencil 与 $h$ 无关） |

**算例**：$u_1=\sin(\pi x)\sin(\pi y)$；$u_2=e^{x}\sin(y)$（非零源）；$u_3=x^2+2xy+3y^2$（二次**非调和**，Δu=8，走 A1，能测出平均保持项）；
$f=-\nabla\cdot(\Lambda\nabla u)$ 精确给定。

## 6. 工程约定

- 求解器：`py/cim_fvm/`（新包），纯 NumPy/SciPy；开发与全部重实验在 **Windows**（`ssh win`）；
- 账本：每次运行一行入 `docs/numerical-experiments.md`（实验|配方|关键指标|与断言比较|红/绿|排除什么）；
- 传输：单次 zip/base64，禁 `scp -r`；本机只做轻量验证与文档；
- 失败：命题假/断言红 ⇒ 记 `docs/FAILURES-hofvm.md` 再改，禁止静默放宽阈值。
