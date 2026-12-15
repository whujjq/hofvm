# SM-VFVM 公式速查表（Eq. 编号 = Cheng–Wu–Zhang 论文；代码锚点 = `~/AI/SM-VFVM-cm/smvfvm/`）

| Eq. | 公式 | 名称 | 代码锚点 | 一句话角色 |
|---|---|---|---|---|
| 3 | $S_{K,\sigma}=\mathrm{area}(\triangle(x_K,x_\nu,x_{\nu^+}))$，$x_{K,\sigma}=\frac13(x_K+x_\nu+x_{\nu^+})$，$\Lambda_\sigma=\Lambda(x_{K,\sigma})$ | 环三角形数据 | `mesh.py` Cell | 能量的求积块 + 张量采样点 |
| 4 | $\delta_{K,\sigma}=u_\nu-u_{\nu^+}$，$\delta_K=D_Ku_K$ | 面差分（面基变量） | `energy.py` `D[i,i]=1,D[i,i+1]=-1` | 种子：能量只看差分 ⇒ 核含常数 + 两端反号 |
| 5 | $g_K=-\frac1{|K|}\sum_\sigma N^*_{K,\sigma}\delta_{K,\sigma}$ | 平均梯度 | `gradients.py` `AverageGradient` | 法向信息；对仿射精确 |
| 7 | $\sum_\sigma\lvert\sigma\rvert N^*_{K,\sigma}t_\sigma^{\mathsf T}=\lvert K\rvert I$ | 几何恒等式 | `tests` `test_eq7_...` | **LP 与核论证共同承重墙** |
| 8 | $\varrho_{K,\sigma}=t_\sigma^{\mathsf T}g_K+\delta_{K,\sigma}/\lvert\sigma\rvert$ | 边差商残差 | `gradients.py` `EdgeResidual` | 逐边切向精确性的修正量 |
| 9 | $G_{K,\sigma}=g_K-t_\sigma\varrho_{K,\sigma}+\varsigma_K$ | 环三角形辅助梯度 | `gradients.py` `AuxiliaryGradient` | 切向=边差商，法向=平均，ς 矩匹配 |
| 10 | $\varsigma_K=\frac1{|K|}\sum_\sigma S_{K,\sigma}t_\sigma\varrho_{K,\sigma}$ | 重心修正 | `gradients.py` `ZetaCorrection` | 恢复 Eq. 11 |
| 11 | $\frac1{|K|}\sum_\sigma S_{K,\sigma}G_{K,\sigma}=g_K$ | 平均恒等式 | —（由 9–10 保证） | LP + 核论证的第二根柱子 |
| 12 | $u$ 仿射 ⇒ $g_K=\varrho=\varsigma=0,\ G_{K,\sigma}=\nabla u$ | LP（Prop. 2.1） | `test_affine_exactness` | 一致性的全部来源（依赖 Eq. 7） |
| 13 | $E_K=\frac12\sum_\tau S_{K,\tau}G_{K,\tau}^{\mathsf T}\Lambda_\tau G_{K,\tau}$ | 单元能量 | `energy.py` `CellEnergy` | 凸平方和 ⇒ Hessian PSD |
| 15 | $F_{K,\sigma}=\partial E_K/\partial\delta_{K,\sigma}$ | 通量=能量梯度 | `energy.py` `CellFlux` | SPD 引擎（Euler–Lagrange） |
| 16 | 两端顶点见 $\pm F_{K,\sigma}$（$\epsilon_{\nu,\sigma}$） | 两端反号（同一单元边的两个端点；**不是**两个相邻单元共享面的单值通量——见 `face-flux-audit.md`） | 由 $D_K^{\mathsf T}$ 自动 | 链式法则结构，非假设 |
| 17 | $q=-\Lambda G$，$\bar q=\frac1{|K|}\sum S q$，$c=\frac{S}{|{\sigma}|}t^{\mathsf T}(q-\bar q)$ | 通量中间量 | `energy.py` `CellFlux.__call__` | 链式法则的解析整理 |
| 18 | $F_{K,\sigma}=c_{K,\sigma}+N^{*\mathsf T}_{K,\sigma}\big[\bar q_K-\frac1{|K|}\sum_\tau|{\tau}|c_{K,\tau}t_\tau\big]$ | 通量显式 | 同上 | 本面几何量 + cell 共享量 |
| 19 | $\sum_{K\ni x_\nu}\sum_{\sigma\ni x_\nu}\epsilon_{\nu,\sigma}F_{K,\sigma}=Q_\nu(f)$ | FV 方程 | `assembler.py` scatter | 顶点守恒方程 |
| 20 | $Q_{K,\nu}$ 两三角形重心求积 | 源项 | `source.py` | （高阶须提阶） |
| 24 | $A_K=\partial^2E_K/\partial\delta_K^2$，$F_K=A_K\delta_K$；$B_K=D_K^{\mathsf T}A_KD_K$ | Hessian / 顶点矩阵 | `energy.py` `cell_matrix`（基向量求值）、`cell_vertex_matrix` | $A_K=\sum S J^{\mathsf T}\Lambda J$（Gram，构造对称） |
| Thm 3.3 | $A_{\mathrm{int}}\succ0$ | 全局 SPD | `assembler.py` Dirichlet 提升 | 核=常数 + 连通 + Dirichlet |

## 核=常数五步链（$E_K=0\Rightarrow\delta=0$）

1. $S>0,\Lambda\succ0$ ⇒ $G_\tau=0\ \forall\tau$
2. Eq. 11 ⇒ $g_K=0$
3. Eq. 8 ⇒ $\varrho_\sigma=\delta_\sigma/|\sigma|$
4. Eq. 9 ⇒ $\delta_\sigma=|\sigma|t_\sigma^{\mathsf T}\varsigma_K$
5. Eq. 5 + **Eq. 7** ⇒ $\varsigma_K=-g_K=0$ ⇒ $\delta=0$；再加 $\ker D_K=$ 常数 ⇒ $\ker B_K=$ 常数

## 高阶替换对照（速记）

| 二阶构件 | 高阶替身 | 断点 |
|---|---|---|
| $G_{K,\sigma}$（P1 精确） | $k$-exact 重构 $R_{K,\sigma}$：VEM 矩匹配 / patch LSQ / 大单元插值 | unisolvency（核=常数） |
| $\delta_\sigma$（1 数/边） | 边矩组 $\delta^{(0..k)}_\sigma$（共 $(k^2+3k)/2$ 个模常数） | 面局部性 |
| 一点 $\Lambda$ 采样 + 二次能量 | 凸平方和形状不变；求积阶 $\ge2(k-1)+\deg\Lambda$、$\Lambda$ 多点 | 精度（SPD 无损） |
| Eq. 7 + Eq. 11 | $R$ 重现 $P_k$ + $R$ injective（模常数） | **最先断** |
| Eq. 16 两端反号 | 面变量 ⇒ 保；patch 重构 ⇒ 只剩全局守恒 | 构造选择 |
