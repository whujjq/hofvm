> **SUPERSEDED（2026-12-14 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# 算子等价审计（operator-equivalence audit）

> 目标：回答一个问题——「收敛定理证的是不是代码实现的算子」。这是**阻塞性**任务：证一个不同
> 算子的收敛定理 ≠ HOFVM 的收敛定理。本文定义**唯一规范算子**，并把 paper / spec / Python / Lean
> 四份表示逐项对齐；任何分歧都给出裁决与后续动作。
>
> 审计时间：2026-12-13。基线 commit `bfe4f72`（main，工作树干净）。
> 依据文件：`paper/main.tex`、`docs/numerical-scheme-spec.md`、`py/cim_fvm/scheme.py`、
> `py/cim_fvm/recovery.py`、`HOFVM/Basic.lean`、`HOFVM/IntegratedFlux.lean`。

---

## 1. 唯一规范算子（canonical operator）

**连续问题**（spec §0、paper §2）：$-\nabla\cdot(\Lambda\nabla u)=f$ 于 $\Omega=(0,1)^2$，
$u=u_b$ 于 $\partial\Omega$；$\Lambda$ 对称正定（常数或光滑变系数）。

**每胞 DOF**（P2）：$u_K$（单元平均，守恒量）+ 内部矩 $m_K\in\mathbb R^2$、$H_K\in\mathbb R^{2\times2}_{\rm sym}$
（由邻域最小二乘恢复，独立于守恒方程）。P3/P4 升阶为 Taylor 分量（10/15 个）。

**重构**（平均保持 Taylor 多项式）：

$$p_K(x)=\bigl(u_K-\tfrac12\mathrm{tr}(H_K\Sigma_K)\bigr)+m_K\cdot\xi+\tfrac12\xi^\top H_K\xi,\qquad
\nabla p_K(x)=m_K+H_K\xi,$$

其中 $\xi=x-x_K$，$\Sigma_K=\tfrac1{|K|}\int_K\xi\xi^\top dx$（平均保持修正项）。

**单值面通量**（内面 $\sigma=K\cap L$，单位外法向 $n_\sigma$）：

$$\widehat F_{K,\sigma}(p_h)=-\underbrace{\int_\sigma \{\!\{\Lambda\nabla p_h\}\!\}\cdot n_\sigma\,ds}_{\text{扩散（对称平均）}}
+\underbrace{\int_\sigma \eta_\sigma\,[\![p_h]\!]\,ds}_{\text{罚（跳）}},\qquad
\eta_\sigma=\eta_0\,\frac{\sigma_{\max}(\Lambda)}{h_\sigma},$$

$$\{\!\{\Lambda\nabla p_h\}\!\}=\tfrac12(\Lambda\nabla p_K+\Lambda\nabla p_L),\qquad
[\![p_h]\!]=p_K-p_L,\qquad h_\sigma=\max(h_K,h_L).$$

边界面为单侧通量 $\widehat F_{K,\sigma}=-\int_\sigma\Lambda\nabla p_K\cdot n\,ds+\int_\sigma\eta\,(p_K-g)\,ds$。

**离散问题**（守恒更新）：$\sum_{\sigma\subset\partial K}\widehat F_{K,\sigma}(p_h)=|K|f_K$，$f_K=\tfrac1{|K|}\int_K f$。
矩恢复对 $\{u\}$ 线性 ⇒ 单次线性系统 $A_h u_h=b_h$。

**关键：守恒是定理**。因 $n_L=-n_K$ 且通量单值，$\widehat F_{K,\sigma}+\widehat F_{L,\sigma}=0$ 逐面精确
（paper eq:antisym；Lean `sipgFlux_conservation`）。

---

## 2. 四份表示逐项对照

| 组件 | paper (`main.tex`) | spec (`numerical-scheme-spec.md`) | Python (`py/cim_fvm/scheme.py`) | Lean (`HOFVM/Basic.lean`) | 一致？ |
|---|---|---|---|---|---|
| DOF | 单元平均 + 内部矩 | 同 | `Scheme.ndof`=6/10/15 | `CellMom`(u,m,H) | ✅（P3/P4 见 CellMomHigh） |
| 重构 | eq:recon，平均保持 | §1.1 平均保持 | `_mom_val`（含 `mom_cent` 修正） | `reconstruct`（**形心点值口径**，无平均保持修正） | ⚠️ 见 §4 |
| 面通量 | eq:flux **精确面积分** | §1.2 **中点求值** | `_assemble` **3 点 Gauss** | `sipgFlux` **中点**（`cellMid`） | ❌ 见 §3 |
| 法向 | 单位 $n_\sigma$（边法向） | 同（`integratedNormal` 归一化） | 真单位边法向 `nA` | `nstar = rot90(mid−barycenter)`（**非边法向**） | ❌ 见 §5 |
| 罚参数 | $\eta_0\sigma_{\max}/h_\sigma$ | 同 | `eta0*smag/hsig` | 显式参数 $\eta$（调用处给定） | ✅ |
| 守恒 | 面反对称 + 望远镜 | 同 | `face_fluxes` 逐面抵消 | `sipgFlux_conservation`（额外法向假设下） | ✅（条件） |
| 恢复 | 邻域 LS，谱界 A3 | §1.3 扩圈+σmin | `Recovery`（SVD + pinv，尺度化基） | 抽象 LS 左逆（`AverageLeftInverse`） | ✅（抽象层） |

**结论**：代数结构（DOF、重构阶、SIPG 面通量、守恒）四份一致；**面通量的积分方式**（精确 vs
中点 vs 3 点 Gauss）与**法向口径**（边法向 vs `nstar`）两处不一致，是收敛定理与实现对接的
两个真实断点，对应主线缺口 **G4（求积）** 与 Lean 侧 `nstar` 假设。

---

## 3. 面求积：精确积分 vs 3 点 Gauss vs 中点（= G4 的具体形态）

### 3.1 三种定义不能混为一谈

1. **精确面积分** $\int_\sigma g\,ds$ —— paper eq:flux 的规范算子；
2. **3 点 Gauss–Legendre** $\sum_{i=1}^3 w_i\,g(x_i)$（$x_i$ 为 $[-1,1]$ 上 $\{-\sqrt{3/5},0,\sqrt{3/5}\}$，
   权 $\{5/9,8/9,5/9\}$ 映射到面）—— Python `_face_pts` / `_GAUSS3`；
3. **中点求值** $|\sigma|\,g(\mathrm{mid}_\sigma)$ —— Lean `sipgFlux`（`cellMid`）、spec §1.2 文字。

### 3.2 被积多项式的次数（常数 $\Lambda$、直边）

面为直线段，弧长参数 $s$。$p_K|_\sigma$ 是 $s$ 的 $k$ 次多项式，$\nabla p_K\cdot n|_\sigma$ 是
$k-1$ 次。故：

| 项 | 次数 | P2(k=2) | P3(k=3) | P4(k=4) |
|---|---|---|---|---|
| 跳 $[p_h]$ | $k$ | 2 | 3 | 4 |
| 通量 $\{\!\{\Lambda\nabla p\}\!\}\cdot n$ | $k-1$ | 1 | 2 | 3 |
| 中点（1 点，精确到 1 次） | — | 跳**不精确** | 均不精确 | 均不精确 |
| 3 点 Gauss（精确到 5 次） | — | ✅ 精确 | ✅ 精确 | ✅ 精确 |

**绑定约束是跳项**（次数 $k$）：中点只对仿射 $g$ 精确，对 P2 跳项（2 次）就留下 $O(h^2)$ 再现缺陷；
对 P4 跳项（4 次）缺陷更重。paper §3.2 已推导：所需 Gauss 点 $n_G=\lceil(k+1)/2\rceil$（k=2,3 需 2 点，
k=4 需 3 点）；实现统一用 3 点，对所有 $k\le4$ 的被积恰好精确。paper §6.2 的实测：中点把 P4 卡在
$\approx2.8$ 阶，换 3 点 Gauss 恢复 $3.60$ 阶（细网对 $32\to64$）、P3 保持 $\approx4$ 阶。

### 3.3 裁决

- **规范算子是精确面积分**（paper eq:flux）。对常数 $\Lambda$、直边、$k\le4$，**3 点 Gauss 与精确积分
  逐项恒等**（被积次数 ≤ 4 < 5）。故 **Python 实现的算子 = 规范算子**（在 spec 的系数/网格类内）。
- **spec §1.2 的「中点 × |σ|」文字与代码不符**：代码是 3 点 Gauss。spec 文字应改为「精确面积分
  （实现用匹配的 3 点 Gauss）」，否则 spec 与代码两处口径冲突。
- **Lean `sipgFlux` 是中点**，即 paper §6.2 诊断为**被 3 点 Gauss 修复的旧单点规则**。
  对 $k\ge2$ 它不是规范算子；它的收敛阶分析（若按中点）会低估。这是 **G4（T4 求积）** 的形式化断点：
  Mathlib 无 Gauss 误差公式，需自行形式化 3 点 Gauss 的精确性（对次数 ≤ 5 多项式）或证明
  「3 点 Gauss ≡ 精确积分」这一具体恒等式，再把 `sipgFlux` 换成积分口径。

### 3.4 变系数 $\Lambda(x)$

paper Remark rem:quadrature 已诚实标注：Gauss 点数论证只在 $\Lambda$ 沿面为常数时成立；变系数时
通量被积非多项式，分析假设「精确面积分」，实现规则需**单独的求积误差估计**。spec §1.2.1 的
$\sigma_{\max}(\Lambda)$ 罚参数用形心采样，**不是面上的认证上界**——变系数理论需面 sup 或认证界。
这两点均记入 missing-proof-obligations（G4 的变系数腿）。

---

## 4. 重构口径：单元平均 vs 形心点值

- **Python / spec**：$u_K$ 是**单元平均**，重构常数项带 $\tfrac12\mathrm{tr}(H_K\Sigma_K)$ 平均保持修正
  （`scheme.py::_mom_val` 对 $|\alpha|\ge2$ 项减 `mom_cent`）。
- **Lean `reconstruct`**：`p_K(x) = u + m\cdot\xi + \tfrac12\xi^\top H\xi`，**无**平均保持修正——
  即把 `u` 当**形心点值**口径（$p_K(x_K)=u_K$）。
- **影响**：二次场 + 精确矩时，Lean 版 $p_K$ 逐点精确（`reconstruct_exact_quadratic`），因为它的 `u`
  是「形心点值」。而数值侧 $u_K$ 是平均，若不修正则跳项 $[p_h]$ 不归零、二次再现差
  $\tfrac12\mathrm{tr}(H\Sigma)$。spec §1.1 已如实区分两口径，Lean 侧改造列 P0.3。

**裁决**：这是**两个不同但可显式互译的口径**（形心点值 vs 单元平均），不是同一算子的隐藏分歧；
误差阶不受影响（平均保持修正对二次场精确）。但 Lean 的端到端定理若要声称「数值格式同型」，
必须显式写清其 `u` 是形心点值，或补一个「平均保持修正项」的定义与引理。记入 G1/G4 相邻口径项。

---

## 5. 法向口径：`nstar` vs 真边法向

- **Lean `sipgFlux`** 用 `nstar v σ = rot90(cellMid v σ − barycenter v)`：这是「形心到面中点向量
  的旋转」，**一般不垂直于边、相邻胞不保证反向**（`HOFVM/NstarCounterexample.lean` 有精确反例：
  `nstar_not_perpendicular`、`nstar_not_reversed`）。`sipgFlux_conservation` 因而把
  `hn : nstar w τ = -nstar v σ` 列为**额外假设**，非几何推论。
- **Python / spec** 用真单位边法向 `nA`（`rot90(edgeVector)/‖·‖`，与 `CMath.integratedNormal` 同源，
  反向性 P0.2 已证）。

**裁决**：数学上规范算子用**边法向**。Lean 的 `nstar` 是历史简化，守恒定理在它之下是
「额外法向假设下的面级恒等式」而非一般网格守恒。对收敛定理的算子一致性，Lean 端应把 `nstar`
替换为 `integratedNormal`（边法向），或显式在定理签名中保留该几何假设并标注其限制（已在
`Basic.lean` 文档注释中如实声明）。这不等价于缺陷，但审计必须记录它使「Lean 守恒」的适用域窄于
「数值守恒」。

---

## 6. 结论与后续动作

**算子等价结论**：在 $\{常数\ \Lambda，直边，k\le4，形状正则网格，单元平均口径\}$ 的规范设定内，

- **Python ≡ 规范算子**（3 点 Gauss 对次数 ≤ 5 被积逐项精确；法向为真边法向）；
- **paper ≡ 规范算子**（显式写精确面积分，并给出 Gauss 匹配论证）；
- **Lean 是「中点 + nstar + 形心点值」的简化变体**，三处都与规范算子有可显式声明的差异，
  分别对应 G4（求积）、法向假设、§4 口径。

**后续动作（按优先级）**：

1. 改 `docs/numerical-scheme-spec.md` §1.2 的文字口径：「中点 × |σ|」→「精确面积分（实现用 3 点 Gauss）」。
2. Lean 端把 `sipgFlux` 升级为积分口径（或显式引入 3 点 Gauss 恒等式），形式化
   「3 点 Gauss 对次数 ≤ 5 多项式精确」这一 G4 核心引理；这是 G4 的最小可交付。
3. Lean 端 `reconstruct` 补平均保持修正项（或显式声明形心点值口径）。
4. Lean 端 `nstar` → `integratedNormal` 的替换与守恒定理适用域扩展（法向几何已在 `IntegratedFlux`）。
5. 加回归测试：独立装配 + 面求积等价性（T2 已有，见 `scripts/audit/`）、
   中点 vs Gauss 的 P4 阶对比（paper §6.2 已复现）、多项式再现至 $k$ 阶（T1）。

**不做的事**：不把「3 点 Gauss ≡ 精确积分」当作默认成立的数学事实（需按 §3.2 的逐项次数论证
形式化）；不把变系数通量的 Gauss 精确性外推到非多项式被积（paper rem:quadrature）。
