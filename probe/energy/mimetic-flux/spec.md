# mimetic-flux — mimetic/H(div) 面通量能量（守恒硬约束 + 静态凝聚）

> 构造者 round=1。四义务 P1–P4 口径见 `README.md` §1；文献族见 `docs/fvm-literature-comparison.md`（MFD/mimetic）。
> 本文先给脱离 Lean 的数学论证（规则 1）。

## 0. 定位（诚实标注）

- 能量建在**面通量自由度**上（互补能量）：$q$ 是 $H(\mathrm{div})$ 共形面法向通量，
  守恒是**硬约束**（= 散度定理的离散版，P1 最强形态），SPD 从 $W_K$ 正定 + Schur 补免费。
- 新颖性诚实标注：= 混合 RT/BDM 或 MFD 的能量写法（设计研究：B 方向区分度 1/5，
  「= 重标号 HHO/MFD」）。本候选的价值：(a) P1 的天花板对照；(b) **OP-1 三分定理的判决实验**
  （§8.1）——凝聚后全局未知只剩单元均值，若仍复现 $P_2$，OP-1 为假。
- 它是三个候选里唯一「守恒不需要任何恒等式推导、直接由自由度共享保证」的。

## 1. 面基变量

- 面自由度：每个面 $\sigma$ 上法向通量矩 $q_\sigma^i=\int_\sigma q\!\cdot\!n_\sigma\,\phi_i$，
  $i=0..r$（RT$_r$ 口径；BDM$_r$ 用 2 组矩）。**单值**：$H(\mathrm{div})$ 共形 ⇒ 一个面一套
  自由度，两胞共用；$n_K=-n_L$ ⇒ 两端/两胞看到的通量自动反号。
- 胞空间：$q|_K\in \mathrm{RT}_r(K)$（三角形/四边形标准；一般多边形见雾区 M1，需 mimetic/VE 版）。
- 胞压力 $u_K$（= 拉格朗日乘子，最终全局未知；单元均值口径）。

## 2. 能量公式（面基变量上的二次型）

$$\boxed{\;E(q)=\frac12\sum_K\int_K(\Lambda^{-1}q)\!\cdot\!q\,dx=\frac12\sum_K q_K^{\mathsf T}W_Kq_K\;},\qquad
(W_K)_{ij}=\int_K(\Lambda^{-1}\varphi_j)\!\cdot\!\varphi_i\,dx .$$

- $W_K$ SPD（$\Lambda$ SPD ⇒ $\Lambda^{-1}$ SPD ⇒ 积分型 SPD，只要 $\{\varphi_i\}$ 线性无关）。
- **mimetic 构造（P4 关键）**：$W_K$ 的元素由几何 + $\Lambda$ 经矩矩阵伪逆/精确积分算出
  （MFD 标准做法：对 $P_r\times P_r$ 精确、对 $\Lambda$ 冻结或分片精确），**无自由常数**。
- 硬约束（守恒）：$\forall K:\ (\nabla\!\cdot\!q,1)_K=f_K|K|$，即 $B^{\mathsf T}q=f$，
  $(B^{\mathsf T}q)_K=\sum_{\sigma\subset\partial K}\pm q_\sigma$（定向求和 = 散度定理）。

## 3. ∂E/∂u 的推导（KKT → Schur 补）

$\min_q E(q)$ s.t. $B^{\mathsf T}q=f$。KKT：
$$Wq=Bu,\qquad B^{\mathsf T}q=f\ \Longrightarrow\ q=W^{-1}Bu,\quad
\boxed{\,A=B^{\mathsf T}W^{-1}B,\ \ Au=f\,}.$$
原变量能量 $\widehat E(u)=\frac12u^{\mathsf T}Au-f^{\mathsf T}u$（$E$ 关于约束的 Legendre 变换）。
**flux rule**：$F=\partial\widehat E/\partial u=Au=q$ 的面分量——即
$\hat F_{K,\sigma}=q_\sigma\cdot(\text{定向})$，面通量**就是面自由度本身**。

## 4. P1 守恒机制（为何两端/两胞反号）

每个面只有一个 $q_\sigma$（$H(\mathrm{div})$ 共形 ⇒ 两胞共享同一个数，法向反向 ⇒ 反号）；
胞方程 $B^{\mathsf T}q=f$ 就是 $\sum_{\sigma\subset\partial K}\pm q_\sigma=f_K|K|$——
**守恒是约束本身**，机器精度恒等，且对任意网格拓扑成立。红灯断言：$\max_K|\sum_\sigma\pm q_\sigma-f_K|K||<10^{-12}$；
$\hat F_{K,\sigma}+\hat F_{L,\sigma}=0$ 由单一自由度定义自动成立。

## 5. P2 核分析

$u^{\mathsf T}Au=q^{\mathsf T}Wq=0\iff q=0\iff Bu=0$（$W$ SPD）⇒ $u\in\ker B$。
$B$ = 面跳算子（$(Bu)_\sigma\propto u_L-u_K$）⇒ 连通网格 $\ker B$ = 常数；
Dirichlet 边界面自由度消除/代入后 $A$ 在内部胞上 **SPD**，核恰为常数。无棋盘模（$q=0$ 不可能
支撑棋盘压力场：跳量必须逐面为零）。常数对 $h$ 一致：$W_K$ 的 mimetic 定标（$|K|h^{-2}$ 量级
一致）给出 $\lambda_{\min}(A)\ge c\,\Lambda_{\min}^{-1}$ 型均匀界——显式常数与形状正则假设见雾区 M2。
**无稳定项**：核本来就是常数（硬约束的红利）。

## 6. P3 高阶一致性

mimetic/混合理论：$\mathrm{RT}_r\supset\nabla P_{r+1}$，$\Lambda$ 常数时精确通量
$-\Lambda\nabla u\in \mathrm{RT}_r$（$u\in P_{r+1}$）⇒ 通量复现精确；$W_K$ 对
$P_r\times P_r$ 精确（伪逆构造的定义性质）⇒ 离散方程对多项式解的残差 $O(h^{r+1})$，
压力（$u_K$ 口径）名义阶 $r+1$（混合法标准阶数：RT$_r$-P$_r$ ⇒ $O(h^{r+1})$）。
$r=0$ ⇒ 2 阶；$r=1$ ⇒ 3 阶（与 OP-1 的张力见 §8.1）。变系数 $\Lambda$ 下复现降级见雾区 M3。

## 7. P4 参数清单

**空**。$W_K$ 由几何 + $\Lambda$ 经矩矩阵（伪逆）算出，是定标不是调参；
无罚参数、无稳定常数。伪逆的秩亏处理是唯一「选择」（雾区 M1，属实现细节不是物理参数）。

## 8. 可证伪陈述（什么观测判死）

1. **OP-1 判决实验（本候选的科学赌注）**：凝聚后全局未知只剩 $\{u_K\}$、单值面通量、
   固定圈数 stencil、线性、SPD。若 $\mathrm{RT}_1$ 凝聚系统对制造 $P_2$ 解复现残差
   $<10^{-9}$ 且三族实测率 $\ge3$，则 **OP-1 三分定理为假**（一个反例格式）；
   若复现失败且失败模式正是 OP-1 预言的「一致性阶塌到 ≤1/复现差不可消」，则 OP-1 得旁证。
   两种结果都有信息量——这是可证伪的，不是修辞。
2. **P1**：$\sum_\sigma\pm q_\sigma\neq f_K|K|$（>1e-12）⇒ 死（约束没进求解器）。
3. **P2**：$\lambda_{\min}(A)$ 随 $h$ 系统性衰减（非均匀），或 $\mathrm{cond}(W_K)$ 在 Kershaw
   畸变族上爆掉（$\sigma_{\min}(W_K)\to0$）⇒ 「mimetic 均匀稳定」死。
4. **P3**：$W_K$ 的 $P_r\times P_r$ 精确性核验失败（矩残差 $>10^{-12}$）⇒ 高阶主张死。

## 9. 变异点（改坏什么应使哪条断言变红）

| 变异 | 应变红的断言 |
|---|---|
| $W_K$ 一个 off-diagonal 加扰（破坏对称） | 「矩阵 = Hessian」对称断言 $\|A-A^{\mathsf T}\|=0$ |
| $W_K$ 矩构造删掉一个基函数（伪逆少一项） | P3 $P_r\times P_r$ 精确性断言（矩残差报红） |
| 散度约束行丢掉一个面（$B^{\mathsf T}$ 少一列） | P1 守恒断言 $\sum\pm q_\sigma-f_K|K|=0$ |
| 把面自由度改成两胞各自一套（丢 $H(\mathrm{div})$ 共形） | P1 反号断言（$\hat F_K+\hat F_L\neq0$） |

## 10. 雾区（如实标注）

- **M1 一般多边形**：RT/BDM 的标准定义只覆盖三角形/四边形/平行四边形；多面胞需 mimetic/VE
  质量矩阵（矩 + 伪逆）或虚拟单元桥接；伪逆秩亏（退化多边形）的处理未定。
- **M2 显式常数**：$\lambda_{\min}$ 的 $h$-一致界依赖 $W_K$ 特征值的几何定标界
  （MFD 文献有，本仓库未证）；形状正则类假设须显式入账。
- **M3 变系数 $\Lambda$**：$\mathrm{RT}_r\supset\nabla P_{r+1}$ 只对常 $\Lambda$ 保证精确复现；
  变系数/间断系数（W8 场景）下复现阶与界面对齐性未分析——这是本候选对 W8 的弱项，如实标注。
- **M4 源项**：$f_K|K|$ 用单元均值（精确或求积）；求积阶影响误差常数。
- **M5 DOF 代价**：面矩自由度 $O(r\cdot\#\text{faces})$；凝聚后求解仍只剩 $\{u_K\}$，
  但局部 $W_K$ 分解每胞一次——与 HHO 同量级（设计研究 W10 代价对照未做，此处如实继承）。
