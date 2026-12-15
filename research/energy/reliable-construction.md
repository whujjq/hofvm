# 更可靠的高阶矩 FVM 构造：散度匹配互补能量

日期：2026-12-15。本文根据 `mimetic-flux`、`divmatch-rt`、`hdg-schur`、`wg-stab`、`anq-1`、`wex-1` 的反例与验证结果，给出当前最可靠的构造主线及其证据边界。

## 构造选择

建议把“从单元矩直接猜一个 Gram 矩阵”改为**从通量空间和精确散度序列定义能量**。这样自由度、局部守恒、矩精度和核之间有明确数学接口，不依赖最小元猜测、通量事后拆分或边界补丁。

在每个单元 (K) 取通量空间 (V_r(K)=RT_r(K))，乘子/单元矩空间取其散度像 (Q_K=\operatorname{div}V_r(K))。具体为三角形 (Q_K=P_r(K))，张量积四边形 (Q_K=Q_{r,r}(K))。注意四边形的 (Q_{r,r}) 不是总次数 (P_r)；空间错配会重现已知复现缺口。全局通量取 (H(\mathrm{div})) 共形空间，使每个内部面法向矩只有一份共享自由度。

定义互补能量和矩约束

\[
 E(q)=\tfrac12\sum_K\int_K q^T\Lambda^{-1}q,\qquad
 (\operatorname{div}q,\chi)_K=(f,\chi)_K\quad(\forall\chi\in Q_K).
\]

对离散系统记能量 Gram 矩阵为 (W\succ0)，约束矩阵为 (B)。固定符号约定后，KKT 系统为 (Wq=Bu+g)、(B^Tq=f_Q)，消去 (q) 得 Schur 矩阵 (A=B^TW^{-1}B)。因此 (A) 对称半正定；在连通 Neumann 网格上，证明 (\ker A=\ker B=\{\text{常数}\})，商掉常数后正定；Dirichlet 边界面矩作为已知数据代入后要求 (A\succ0)。这是已知混合/mimetic 方法家族中的可靠构造，不先声称新颖。

单元平均守恒来自约束取 (\chi=1)：每胞源积分等于该胞边界法向通量积分。共享的 (H(\mathrm{div})) 面矩加相反外法向给出两胞反号恒等式。高阶单元矩不是附加装饰：完整 (Q_K=\operatorname{div}V_r(K)) 测试消除了 `mimetic-flux` 中 P₀ 乘子看不见的线性缺陷。对常系数扩散和精确积分，若 (u\in P_{r+1})，则 (-\Lambda\nabla u\in RT_r)，且 (\operatorname{div}RT_r\) 投影正交性给出离散复现；物理面通量的逐点/逐矩精确阶仍须单列验证。

## 为什么这比先前试法可靠

- `mimetic-flux` 的 Lean 反例给出 (1/12) 缺陷；根因是乘子只取 P₀。当前构造把乘子空间定义为实际散度空间，数值变异降回 P₀ 后再次得到 (1/12)，并且名义二阶误差平台化。
- `hdg-schur` 表明 saddle 块若不是同一能量的驻值方程，包络定理不能保证通量是约化能量梯度。此处从同一个凸二次能量和硬约束直接写 KKT，不混用两个系统。
- `wg-stab` 表明“解上面方程守恒”不能替代全状态恒等式。本构造把守恒写成约束，把面 DOF 共享写进空间定义。
- `wex-1`/`anq-1` 表明能量精确、胞残差精确与物理面通量高阶精确是不同条件。本构造先以散度矩平衡为核心精度目标，不用逐面物理通量插值替代胞平衡；更高的通量精确性作为独立升级目标。
- 与 incidence-Gram 的直接 SDP 补全相比，这条路线不需要同时求解可能互相冲突的能量/残差/通量约束，也没有人为选择的 (W_0) 距离或最大化 (t) 规则。

## 已复核证据

2026-12-15 用项目环境复跑：

```bash
/Users/jage/miniconda3/envs/py312/bin/python probe/energy/divmatch-rt/probe.py --phase all
```

本次记录脚本退出 0（约 66 秒）；2026-12-15 closeout 复跑同一命令也退出 0（96.2 秒）。结果写入 `probe/energy/divmatch-rt/findings.csv`：

| 检查 | 实测结果 | 能支持的结论 |
|---|---|---|
| 精确 patch 与组装 | 三角形/四边形 (r=1) 的有理组装检查通过；矩阵对称、所有散度矩行一致、共享面反号为 0 | E0：这些 patch 上构造/符号一致 |
| 核与稳定性诊断 | 纯 Neumann quad/tri (n=2,4,8,16) 的核维数均为 1；质量归一广义谱隙序列约为 9.87，拟合指数 0.003/−0.001；18 个剪切/长宽/网格组合核维数均为 1 | E1：已测网格族未见额外核或谱隙衰减；不是一般网格定理 |
| 高阶复现 | quad/tri 的 (r=1) 复现 (P_2)，(r=2) 复现 (P_3)，最大残差 (1.19\times10^{-10}) 以下 | E0：测试多项式和 patch 通过 |
| 制造解网格率 | quad/tri，(r=1) 末段 (L^2) 率约 2.000；(r=2) 约 3.000；守恒残差约 (10^{-13}) 以下 | E1：指定有界结构化实现与网格族的观测率（原「周期」措辞已更正，probe 无周期识别） |
| 变异 | 降乘子至 P₀ 回到精确 (1/12) 缺陷，错误阶约 −0.001；非对称 (W)、丢约束、重复面自由度等变异均报红 | 对关键设计条件有区分度的数值反证 |
| Lean | `probe/energy/divmatch-rt/probe.lean` 有 26 个定理的历史成功日志，axioms 仅标准三项；本次项目脚本复跑超 120 秒，直接 `lake env lean` 也未在观察窗口内结束 | 已有 E2 抽象代数内核证明；**本轮没有完成独立 Lean 复跑**，且证明尚未形式化实际 RT 基函数/几何装配 |

## 裁决与后续门槛

当前裁决：**它是有限体积元法（FVE）：在已测常系数有界结构化三角形/四边形网格族上有 E1 可用性证据，高阶实测目标达到 (r+1)，但一般网格结论和新颖性尚未建立。** 混合弱形式是推导路线，不构成排除理由。边界证据仅为弱全 Dirichlet（非齐次 patch/齐次收敛）与齐次纯 Neumann。当前互补能量形式尚未建立用户要求的 `face flux = energy gradient`：`∇_q E=Wq=Bu`，物理通量 q 是 KKT 解，`∇_u Ê=Au=Bᵀq` 是胞残差。Lean 的 26 定理覆盖抽象矩阵、拓扑、正交投影与 (1/12) 回归，不覆盖 RT 元素空间到具体网格矩阵的桥接；本轮 `lean_verify.py check` 超过 120 秒限时。形式化技能版本检查脚本在当前安装目录中不可定位；记录为工具版本核验未完成。

## divmatch-rt closeout 与新颖性裁决

本轮数值命令 `/Users/jage/miniconda3/envs/py312/bin/python probe/energy/divmatch-rt/probe.py --phase all` 退出 0，总耗时 96.2 秒。逐项输出仍在 `probe.log`/`findings.csv`：quad/tri 上 r=1/2 复现残差、P1 守恒/反号、P2 离散谱诊断、r+1 阶有界结构化 L² 观测率和 P4 零自由参数检查通过；P₀ 乘子变异回到 1/12 缺陷并丢失二阶率。该证据只支持测试域的数值可用性。

`python3 scripts/lean_verify.py check probe/energy/divmatch-rt/probe.lean` 在 120 秒被工具终止；不能沿用旧日志表述为本轮 Lean 复验成功。旧的 26 定理成功产物仍支持抽象代数内核，但没有参考 RT 基函数、单元几何映射、物理装配和该装配到 KKT 矩阵的证明。技能版本 checker `scripts/check_skill_version.py` 在已安装技能目录不存在，版本核验未完成。

新颖性边界：已知文献明确建立混合有限元与有限体积格式之间的等价，并研究 Raviart–Thomas 混合方法消元所得的多点有限体积格式。因此当前 divmatch-rt 的 RT 空间、互补能量、散度矩和 Schur 消元组合本身不足以支撑“新方法族”主张。当前可主张的是项目内的散度匹配复现分析、`1/12` 反例修复与可复跑验证资产；是否有更窄的算法新颖性，仍需逐项对照具体高阶离散/局部消元文献。

参考：Baranger–Maître–Oudin, [Connection between finite volume and mixed finite element methods](https://www.numdam.org/item/M2AN_1996__30_4_445_0/)；Vohralík, [Equivalence between lowest-order mixed finite element and multi-point finite volume methods on simplicial meshes](https://www.numdam.org/item/10.1051/m2an%3A2006013/)。

下一版按 `divmatch-rt-v2` 锁定以下义务：

1. 把几何域固定为仿射三角形与矩形；明确 (RT_r)、(Q_K=\operatorname{div}RT_r)、基函数与精确 Gram 装配。
2. 先形式化一个三角形/矩形参考元上的维数、散度满射、梯度包含和面法向矩共享，再桥接到全局网格；不得以抽象行集代替此桥。
3. 分别闭合边界/荷载约定，并证明 (\ker B) 刻画及参考 H¹ 范数下的网格一致谱界。
4. 复跑 Lean gate、变异测试和独立数学审查后，再决定是否升级 scheme status；新颖性另行做文献比较。

目前建议把它作为**高阶矩 FVM/FVE 参考构造**保留，不把尚未成立的能量梯度关系写成已完成。

> **Updates (2026-12-15).** (1) Scope wording above corrected: the probe evidence is bounded
> structured grids, not periodic (asset audit `literature/notes/rt-divmatch.md`); the candidate
> and probe specs are synchronized at SHA-256 `c6de7013…150754b`. (2) The earlier suggestion to
> return to SM-VFVM vertex-energy extension is superseded by README §3: SM-VFVM is a comparison
> asset only (vertex-only fails D0, and `smvfvm-recipe/face-flux-audit.md` shows its per-cell
> flux is not a single-valued shared-face flux, P1 3→1). The active target is the cell-moment /
> hybrid FVE route under `README.md` §3 and the locked common contract
> `research/energy/problem-contract.md`.
