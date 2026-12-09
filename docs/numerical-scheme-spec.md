# 路线 A 数值格式规格（内部矩 FVM · 与 Lean HOFVM 同型）

> 状态：**S1 规格定稿（2026-12-04）**。本文是数值求解器与论文的唯一格式口径来源。
> 与 `cim-fvm-design.md` 的差异见 §2（该文档 §1.2 的单侧紧致通量**不满足**界面反对称，
> 其 §3.3 自己已标注；路线 A 采用 Lean 已形式化的**单值 SIPG 通量**变体）。
> 数值结果可以合法称为「Lean HOFVM 格式的同型数值验证」，仅当求解器逐项实现本规格。

---

## 0. 问题与记号

稳态：$-\nabla\cdot(\Lambda\nabla u)=f$ 于 $\Omega=(0,1)^2$，$u=u_b$ 于 $\partial\Omega$。
$\Lambda$ 对称正定（各向异性实验见 §5）。多边形网格 $\mathcal T_h$（三角形/四边形族），
$h=\max_K h_K$，$x_K=$ 重心，$\xi=x-x_K$，面 $\sigma=K\cap L$，中点 $\mathrm{mid}_\sigma$，
**单位**外法向 $n_\sigma$（由边向量旋转构造，与 Lean `CMath.integratedNormal`
同源：$n_\sigma = \mathrm{rot90}(e_\sigma)/\|e_\sigma\|$，ℝ 层归一化）。

## 1. 三件套（与 `HOFVM/Basic.lean` 逐项对应）

### 1.1 DOF 与重构（↔ `CellMom` / `reconstruct` / `gradP`）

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

## 2. 与 `cim-fvm-design.md` 的差异（口径决议）

| 项 | 设计文档 §1.2 | 本规格（路线 A） | 依据 |
|---|---|---|---|
| 通量 | 单侧 $-\|\sigma\|\nabla p_K\cdot n_\sigma$ | 单值 SIPG（平均梯度+罚项） | 单侧通量无界面反对称（该文档 §3.3 自认）；守恒需单值通量（FAILURES 设计红线）；Lean 已形式化的是单值版 |
| 法向 | 单位 $n_\sigma$ | 同（`integratedNormal` 归一化） | P0.2 |
| 罚项 | 无 | $\eta_\sigma=\eta_0\sigma_{\max}(\Lambda)/h_\sigma$ | A5' 教训 |
| 矩恢复 | 最小二乘（单元平均） | 同 | 引理 R2 |
| 紧致性 | 单侧 stencil $\{K,\sigma\}$ | 1 圈 stencil | 仍紧致（`cellFlux_compact` 同级） |

**论文口径**：`cim-fvm-design.md` §6 的旧双轨数据（单侧通量，tri 1.928/quad 2.029）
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
