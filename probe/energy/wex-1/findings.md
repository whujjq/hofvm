# wex-1 NUM 验证 findings

预测阶（跑前落盘 PREDICTED_ORDERS.md）：L2=2, energyH1=2, flux=2（1D 锚修正方程 R=−(1/4)h³u''''）；行/复现=机器零

## 变异日志
- M1 两点求积(c₂=0)：逐胞缺口 1.838541667（闭式 -0.005208333）——F1 见红，指对面-面交叉项
- M2 1/12→1/4：逐胞缺口 5.885416667（闭式 0.010416667）——F1 见红
- M1' anchor 对角化全局缺口 3.479166667（口径含环面边界，与逐胞闭式分开记账）
- M3 ε翻号（1D 面0）：max|r−D^TF̂| = 8.667e+00 ——P1 见红
- M5 边界 ĝ 不入荷载：复现误差 1.073e+00（正确 4.789e-01）——边界闭合见红
- M6 去 max c*（纯 min-norm）：c=-1.1214 vs 两阶段 c=0.9584；cond(W)=2.10e+02 vs 3.52e+00

## 全量记账（results.csv 同步）

| check | experiment | metric | value | threshold | R/G |
|---|---|---|---|---|---|
| P1-chain-rule | 1D Dirichlet 3胞 符号W | r = G^T φ（逐字） | 0 | 0 | green |
| P1-incidence | G=−D 内部行逐字 | entrywise | 0 | 0 | green |
| P1-incidence | G=−D 边界行 | 逐字差（预期：边界行不成立） | rows [0, 3] mismatch | 如实记账 | n.a. |
| P1-decomposition | 1D 修正版 r=D^T F̂ | max/非面局部项/ | 0 | 0（sympy 精确） | green |
| P1-decomposition | 1D 字面公式（spec 边界 F̂=−εφ） | r−D^T F̂（边界胞） | r[{0}]-D^TF̂ = -2*g0*w0 + 2*u0*w0 - 2*u0*w4 + 2*u1*w4; r[{2}]-D^TF̂ = -2*g3*w3 - 2*u1*w6 + 2*u2*w3 + 2*u2*w6 | 0（字面合同） | red |
| P1-face-local | F̂ 面局部单值 | W 行支撑 /τ−σ/≤1（构造级） | 1 面 1 值，两端共享同一 F̂_σ | 面局部 | green |
| P1-antisym | 两端反号恒等式 | D 行系数 (+1,−1) | 0 | 0 | green |
| P1-conservation | 周期 1^T r = 0（恒等式） | Σ_K r_K | 0 | 0（sympy 精确） | green |
| P1-decomposition | 2D 2×2 周期 ℚW trial0 | max/r−D^T F̂/ | 0 | 0（Fraction 精确） | green |
| M3-mutation | 2D ε 翻号 面0 | r−D^T F̂ ≠ 0 胞数 | 2/4 | ≥1（必须红） | red |
| P2-kernel | 1D 周期 n=3 | nullity(A)（ℚ 精确） | 1 | =1 | green |
| P2-psd-spd | 1D 周期 n=3 | A_h 半正定（PSD，不写 SPD） | PSD（λ_min=-2.78e-16, λ_max=4.5000） | PSD | green |
| P2-kernel | 1D 周期 n=4 | nullity(A)（ℚ 精确） | 1 | =1 | green |
| P2-psd-spd | 1D 周期 n=4 | A_h 半正定（PSD，不写 SPD） | PSD（λ_min=5.18e-16, λ_max=5.3333） | PSD | green |
| P2-kernel | 1D 周期 n=5 | nullity(A)（ℚ 精确） | 1 | =1 | green |
| P2-psd-spd | 1D 周期 n=5 | A_h 半正定（PSD，不写 SPD） | PSD（λ_min=8.92e-16, λ_max=7.1817） | PSD | green |
| P2-kernel | 1D Dirichlet n=3 | nullity(A)（ℚ 精确） | 0 | =0 | green |
| P2-psd-spd | 1D Dirichlet n=3 | λ_min(A_h)（SPD） | 1.318669 | > 0 | green |
| P2-kernel | 1D Dirichlet n=4 | nullity(A)（ℚ 精确） | 0 | =0 | green |
| P2-psd-spd | 1D Dirichlet n=4 | λ_min(A_h)（SPD） | 1.162967 | > 0 | green |
| P2-kernel | 2D Cartesian 周期 2×2（锚张量W，读法A） | nullity(A)（W ⪰ 0 独立核过：λ_min(W)=0.671） | 1 | =1（ker A = ker G = 常数） | green |
| P2-kernel | 2D Cartesian 周期 3×3（锚张量W，读法A） | nullity(A)（W ⪰ 0 独立核过：λ_min(W)=0.500） | 1 | =1（ker A = ker G = 常数） | green |
| P2-kernel | 2D Cartesian 周期 4×4（锚张量W，读法A） | nullity(A)（W ⪰ 0 独立核过：λ_min(W)=0.333） | 1 | =1（ker A = ker G = 常数） | green |
| P2-kernel | 2D 锚 M̂ 矩阵字面歧义 | spec 3×3 [[148,−41,13],[−41,202,−41],[13,−41,148]] | 非 Toeplitz，作 stencil 读法未定（fog）；本检采用读法A=middle row(−41,202,−41)/120·h | 构造者澄清 | n.a. |
| P2-psd-spd | 2D Dirichlet 2×2（设计W level=p1） | nullity/λ_min | nullity=0, λ_min=6.0000 | nullity=0 且 λ_min>0 | green |
| P2-psd-spd | 2D Dirichlet 3×3（设计W level=p1） | nullity/λ_min | nullity=0, λ_min=2.4241 | nullity=0 且 λ_min>0 | green |
| P2-stability | equidist | (A,A_ref) 广义特征值下界 log-log 斜率 | +0.0000（min=0.3333, 全序列 ['0.3333', '0.3333', '0.3333', '0.3333']） | /slope/<0.1 且下界>0.05 | green |
| P2-stability | equidist | 裸欧氏 λ_min(A)（对照，禁作判据） | ['4.229e+00', '2.374e+00', '1.222e+00', '6.154e-01']（随 h 衰减） | 只对照不判红 | n.a. |
| P2-stability | narrow-r2 | (A,A_ref) 广义特征值下界 log-log 斜率 | +0.0000（min=0.2917, 全序列 ['0.2917', '0.2917', '0.2917', '0.2917']） | /slope/<0.1 且下界>0.05 | green |
| P2-stability | narrow-r2 | 裸欧氏 λ_min(A)（对照，禁作判据） | ['4.219e+00', '2.448e+00', '1.270e+00', '6.406e-01']（随 h 衰减） | 只对照不判红 | n.a. |
| P2-stability | narrow-r4 | (A,A_ref) 广义特征值下界 log-log 斜率 | -0.0000（min=0.1458, 全序列 ['0.1458', '0.1458', '0.1458', '0.1458']） | /slope/<0.1 且下界>0.05 | green |
| P2-stability | narrow-r4 | 裸欧氏 λ_min(A)（对照，禁作判据） | ['3.505e+00', '2.554e+00', '1.416e+00', '7.264e-01']（随 h 衰减） | 只对照不判红 | n.a. |
| M4-mutation | narrow-r2 | W_ref 均匀化后下界 h-斜率 | +1.000（序列 ['2.3333', '4.6667', '9.3333', '18.6667']） | 须偏离 h 无关（红） | red |
| M4-mutation | narrow-r4 | W_ref 均匀化后下界 h-斜率 | +1.000（序列 ['1.1667', '2.3333', '4.6667', '9.3333']） | 须偏离 h 无关（红） | red |
| P3-energy-rows | 1D 锚 n=3 | max/逐胞能量恒等式差/（ℚ） | 0（Fraction 精确） | 0 | green |
| P3-energy-rows | 1D 锚 n=3 | max/Σ_i form − ∫_0^1 p'q'/（ℚ） | 0（Fraction 精确） | 0 | green |
| P3-flux-rows | 1D 锚 n=3 | max/(Wz)_f − p'(x_f)/（ℚ，覆盖像） | 0（Fraction 精确） | 0 | green |
| P3-residual-rows | 1D 锚 n=3 | max/F̂_{i+1}−F̂_i − (−h p'')/（ℚ） | 0（Fraction 精确） | 0 | green |
| P3-energy-rows | 1D 锚 n=4 | max/逐胞能量恒等式差/（ℚ） | 0（Fraction 精确） | 0 | green |
| P3-energy-rows | 1D 锚 n=4 | max/Σ_i form − ∫_0^1 p'q'/（ℚ） | 0（Fraction 精确） | 0 | green |
| P3-flux-rows | 1D 锚 n=4 | max/(Wz)_f − p'(x_f)/（ℚ，覆盖像） | 0（Fraction 精确） | 0 | green |
| P3-residual-rows | 1D 锚 n=4 | max/F̂_{i+1}−F̂_i − (−h p'')/（ℚ） | 0（Fraction 精确） | 0 | green |
| P3-energy-rows | 1D 锚 n=6 | max/逐胞能量恒等式差/（ℚ） | 0（Fraction 精确） | 0 | green |
| P3-energy-rows | 1D 锚 n=6 | max/Σ_i form − ∫_0^1 p'q'/（ℚ） | 0（Fraction 精确） | 0 | green |
| P3-flux-rows | 1D 锚 n=6 | max/(Wz)_f − p'(x_f)/（ℚ，覆盖像） | 0（Fraction 精确） | 0 | green |
| P3-residual-rows | 1D 锚 n=6 | max/F̂_{i+1}−F̂_i − (−h p'')/（ℚ） | 0（Fraction 精确） | 0 | green |
| F4-D1-gap | h=(1,1,1) | 实测 D1 vs 公式 2(h3²−h1²)/[...] | D1=0, 公式=0, D2=0 | 逐位相合；不对称须≠0、对称=0 | green |
| F4-D1-gap | h=(6/5,1,1) | 实测 D1 vs 公式 2(h3²−h1²)/[...] | D1=-1/16, 公式=-1/16, D2=1/16 | 逐位相合；不对称须≠0、对称=0 | green |
| F4-D1-gap | h=(1,1,6/5) | 实测 D1 vs 公式 2(h3²−h1²)/[...] | D1=1/16, 公式=1/16, D2=-1/16 | 逐位相合；不对称须≠0、对称=0 | green |
| F4-D1-gap | h=(1/2,1,3/2) | 实测 D1 vs 公式 2(h3²−h1²)/[...] | D1=16/45, 公式=16/45, D2=-16/45 | 逐位相合；不对称须≠0、对称=0 | green |
| F4-D1-gap | h=(1,2,3) | 实测 D1 vs 公式 2(h3²−h1²)/[...] | D1=8/45, 公式=8/45, D2=-8/45 | 逐位相合；不对称须≠0、对称=0 | green |
| F4-D1-gap | W 空间全链 等距 n=10（辅助口径） | P₂ 通量行 + 对称 W 最小缺口 | 3.108624e-15 | 如实记账（见 F4-no-go-wspace 汇总） | n.a. |
| F4-D1-gap | W 空间全链 温和不对称 n=10（辅助口径） | P₂ 通量行 + 对称 W 最小缺口 | 2.220446e-15 | 如实记账（见 F4-no-go-wspace 汇总） | n.a. |
| F4-D1-gap | W 空间全链 seed-3 随机 n=10（辅助口径） | P₂ 通量行 + 对称 W 最小缺口 | 2.220446e-15 | 如实记账（见 F4-no-go-wspace 汇总） | n.a. |
| F4-no-go-wspace | W 空间 no-go 复现（width-asymmetric 1D） | 汇总判死条款 | 温和不对称链缺口=0（可行）⇒ spec F4「测成 0 = 我读错 no-go 边界，scope 须改写」触发；seed-3 链缺口 0.026（≠D₁ 闭式）；γ 空间 D₁ 逐位复现 ✓（no-go 原生口径成立） | 缺口须= D₁ 公式值 | red |
| F1-flux-conflict | 2D Cartesian 4×4 | E_pinned(xy,xy)−∫/∇xy/² vs 闭式 −h²/6 | -0.010416667（−h²/6=-0.010416667） | ≡ −h²/6 ≠ 0（P₂ 通量行与能量行不相容） | red |
| F1-flux-conflict | 2D Cartesian 8×8 | E_pinned(xy,xy)−∫/∇xy/² vs 闭式 −h²/6 | -0.002604167（−h²/6=-0.002604167） | ≡ −h²/6 ≠ 0（P₂ 通量行与能量行不相容） | red |
| F1-flux-conflict | 2D 通量级主张（P₂×宽度平衡类） | 结构结论 | (xy,xy) 精确缺口 −h²/6 与宽度无关 ⇒ spec consistency-3『平衡类承载 P₂ 逐面通量精确』被证伪；设计程序按合同降级 P₁（能量 P₂ 强制优先） | 如实改判 | red |
| P3-energy-rows | 2D Cartesian 4×4（level=p1） | max/能量行残差/（21 对） | 6.661e-16 | < 1e-8 | green |
| P3-residual-rows | 2D Cartesian 4×4（level=p1） | max/残差行残差/（P₂, −∫_KλΔp） | 3.626e-16 | < 1e-8 | green |
| P3-flux-rows | 2D Cartesian 4×4（level=p1） | max/通量行残差/（P₁ 降级后） | 1.125e-15 | < 1e-8（层级如实报告） | green |
| F5-practicality | 2D Cartesian 4×4 | cond(W) / max/W/ / c* | cond=2.590e+00, max/W/=2.287e+00, c*=0.9961, 39.5s | cond<100000000.0 | green |
| P3-energy-rows | 2D pert-eps0.05 4×4（level=p1） | max/能量行残差/（21 对） | 8.882e-16 | < 1e-8 | green |
| P3-residual-rows | 2D pert-eps0.05 4×4（level=p1） | max/残差行残差/（P₂, −∫_KλΔp） | 4.580e-16 | < 1e-8 | green |
| P3-flux-rows | 2D pert-eps0.05 4×4（level=p1） | max/通量行残差/（P₁ 降级后） | 2.177e-15 | < 1e-8（层级如实报告） | green |
| F5-practicality | 2D pert-eps0.05 4×4 | cond(W) / max/W/ / c* | cond=2.731e+00, max/W/=2.308e+00, c*=0.9570, 65.4s | cond<100000000.0 | green |
| P3-energy-rows | 2D pert-eps0.1 4×4（level=p1） | max/能量行残差/（21 对） | 4.530e-14 | < 1e-8 | green |
| P3-residual-rows | 2D pert-eps0.1 4×4（level=p1） | max/残差行残差/（P₂, −∫_KλΔp） | 7.910e-15 | < 1e-8 | green |
| P3-flux-rows | 2D pert-eps0.1 4×4（level=p1） | max/通量行残差/（P₁ 降级后） | 7.494e-15 | < 1e-8（层级如实报告） | green |
| F5-practicality | 2D pert-eps0.1 4×4 | cond(W) / max/W/ / c* | cond=3.516e+00, max/W/=2.689e+00, c*=0.9375, 63.9s | cond<100000000.0 | green |
| P3-energy-rows | 2D pert-eps0.15 4×4（level=p1） | max/能量行残差/（21 对） | 9.992e-16 | < 1e-8 | green |
| P3-residual-rows | 2D pert-eps0.15 4×4（level=p1） | max/残差行残差/（P₂, −∫_KλΔp） | 4.996e-16 | < 1e-8 | green |
| P3-flux-rows | 2D pert-eps0.15 4×4（level=p1） | max/通量行残差/（P₁ 降级后） | 3.077e-15 | < 1e-8（层级如实报告） | green |
| F5-practicality | 2D pert-eps0.15 4×4 | cond(W) / max/W/ / c* | cond=3.289e+00, max/W/=2.553e+00, c*=0.8789, 64.5s | cond<100000000.0 | green |
| P3-boundary | 1D Dirichlet n=4 | 设计行组层级（能量/残差/通量） | level=p2（行残差 4.4e-16） | 如实报告 | n.a. |
| P3-boundary | 1D Dirichlet n=4（level=p2） | 复现 p=x² max/ū−p̄/ | 4.718e-16 | < 1e-8 | green |
| P3-boundary | 1D Dirichlet n=4 | 边界反应通量（F̂_0,F̂_n） | (+0.000000, -2.000000) vs (0, −2) | 单侧显式可读 | green |
| P3-boundary | 1D Dirichlet n=4 | 全局平衡 /Σb − Σ∂ εF̂/ | 1.332e-15 | < 1e-8 | green |
| P3-boundary | 1D Dirichlet n=8 | 设计行组层级（能量/残差/通量） | level=p2（行残差 4.0e-15） | 如实报告 | n.a. |
| P3-boundary | 1D Dirichlet n=8（level=p2） | 复现 p=x² max/ū−p̄/ | 1.443e-15 | < 1e-8 | green |
| P3-boundary | 1D Dirichlet n=8 | 边界反应通量（F̂_0,F̂_n） | (-0.000000, -2.000000) vs (0, −2) | 单侧显式可读 | green |
| P3-boundary | 1D Dirichlet n=8 | 全局平衡 /Σb − Σ∂ εF̂/ | 9.326e-15 | < 1e-8 | green |
| P3-reproduction | 1D 锚 n=4 p=[1, 0, 0] | max/ū_h − p̄/ | 1.000e+00 | < 1e-12 | red |
| P3-reproduction | 1D 锚 n=4 p=[0, 1, 0] | max/ū_h − p̄/ | 1.000e+00 | < 1e-12 | red |
| P3-reproduction | 1D 锚 n=4 p=[0, 0, 1] | max/ū_h − p̄/ | 8.333e-01 | < 1e-12 | red |
| P3-reproduction | 1D 锚 n=8 p=[1, 0, 0] | max/ū_h − p̄/ | 1.000e+00 | < 1e-12 | red |
| P3-reproduction | 1D 锚 n=8 p=[0, 1, 0] | max/ū_h − p̄/ | 1.250e+00 | < 1e-12 | red |
| P3-reproduction | 1D 锚 n=8 p=[0, 0, 1] | max/ū_h − p̄/ | 1.208e+00 | < 1e-12 | red |
| P3-rates | 1D 锚 n=8 | L2 / 能量H1 / 通量RMS | 1.9600e-01 / 6.6916e-01 / 1.9142e-15 | 预测阶 2/2/2 | n.a. |
| P3-rates | 1D 锚 n=16 | L2 / 能量H1 / 通量RMS | 8.4592e-02 / 1.7027e-01 / 4.0963e-15 | 预测阶 2/2/2 | n.a. |
| P3-rates | 1D 锚 n=32 | L2 / 能量H1 / 通量RMS | 4.0633e-02 / 4.2758e-02 / 2.4188e-14 | 预测阶 2/2/2 | n.a. |
| P3-rates | 1D 锚 n=64 | L2 / 能量H1 / 通量RMS | 2.0109e-02 / 1.0701e-02 / 7.6153e-14 | 预测阶 2/2/2 | n.a. |
| P3-rates | 1D 锚 n=128 | L2 / 能量H1 / 通量RMS | 1.0029e-02 / 2.6761e-03 / 2.4517e-13 | 预测阶 2/2/2 | n.a. |
| P3-rates | 1D 锚 收敛阶（L2） | log-log 斜率（预测 2） | -1.0650 | >= 1.85 | red |
| P3-rates | 1D 锚 收敛阶（能量H1） | log-log 斜率（预测 2） | -1.9924 | >= 1.85 | red |
| P3-rates | 1D 锚 收敛阶（通量） | log-log 斜率（预测 2） | 1.8218 | >= 1.85 | red |
| M-quad-mutation | 1D 锚 单点求积 | L2 收敛阶 | -1.018 | < 1.85（必须红） | red |
| M1-mutation | 1D n=8 p=x²（两点求积 c₂=0） | 逐胞能量缺口 vs 闭式 h³(c₂−1/12)(p″)²·n | 1.838541667 vs -0.005208333 | 缺口非零且与 op1-hunt 闭式逐位（/·/=(h³/6)(p″)²·n） | red |
| M2-mutation | 1D n=8 p=x²（1/12→1/4） | 逐胞能量缺口 vs 闭式 h³(c₂−1/12)(p″)²·n | 5.885416667 vs 0.010416667 | 缺口非零且对账（反号对账 M1） | red |
| M1-mutation | 1D n=8 p=x²（anchor 对角化） | 全局 z^T W_diag z − ∫p'² | 3.479166667 | ≠ 0（红） | red |
| M3-mutation | 1D n=8 ε翻号 面0 | max/r − D^T F̂/ | 8.667e+00 | > 0（必须红） | red |
| M5-mutation | 1D Dirichlet n=4 ĝ 不入荷载 | 复现 max/ū−p̄/ | 1.073e+00（正确闭合 4.789e-01） | > 1e-3（必须红） | red |
| M6-mutation | 2D pert 4×4 | c（min-norm）vs c*（两阶段） | -1.1214 vs 0.9584；cond 2.10e+02 vs 3.52e+00 | min-norm c 显著更小或 cond 更大（红） | red |

统计：green=64 red=24 total=103
