# wg-stab NUM 验证报告（probe/energy/wg-stab）

候选：弱 Galerkin 弱梯度能量 + 几何定标凸稳定项（核被稳定项填掉）。

机器可读证据：`findings.csv`（76 行：green 58 / red 14 / n.a. 4）、`probe.log`。

复跑：`python3 probe.py --phase all`（纯 NumPy/SciPy/sympy，Mac 可跑，n≤64）。


## 变异测试（先变异后断言；红=变异被杀死=断言有效）

| 变异 | 观测 | 期望 | 判定 |
|---|---|---|---|
| P1 反号断言（L 侧面值漂移 δ=(1/7,1/9)）：F̂_K+F̂_L | 575/504 | ≠0（红） | red |
| P2 核维数断言（quad k=1 ρ=0 变异）：核维数 | 41 | >1（红） | red |
| P2 正定断言（quad k=1 ρ→−ρ 变异）：λ_min | -1.025e+00 | <0（红） | red |
| P2 核维数断言（quad k=2 ρ=0 变异）：核维数 | 57 | >1（红） | red |
| P2 正定断言（quad k=2 ρ→−ρ 变异）：λ_min | -1.335e-01 | <0（红） | red |
| P2 核维数断言（tri k=1 ρ=0 变异）：核维数 | 65 | >1（红） | red |
| P2 正定断言（tri k=1 ρ→−ρ 变异）：λ_min | -3.909e-01 | <0（红） | red |
| P2 核维数断言（tri k=2 ρ=0 变异）：核维数 | 97 | >1（红） | red |
| P2 正定断言（tri k=2 ρ→−ρ 变异）：λ_min | -1.704e-02 | <0（红） | red |
| P3 复现断言（弱梯度删边界项变异）：max L² 复现残差 | 6.226e-01 | >1e-9（红） | red |
| P3 复现断言（求积降阶变异 M6a-underint-1pt）：max L² 复现残差 | 4.497e-15 | >1e-9（红） | green |
| P3 复现断言（求积降阶变异 M6b-underint-2k-1）：max L² 复现残差 | Gram 奇异（欠积分致弱梯度 Riesz 失定） | >1e-9（红） | red |
| P4 参数清单断言（ρ 加可调倍数 c=1.7 变异）：清单 | {'rho_scale_c': 1.7} | 非空（红） | red |

## 红灯断言（P1-P4）

| 检查 | 指标 | 值 | 阈值 | 判定 |
|---|---|---|---|---|
| P1-face-locality | sympy 精确：∂E/∂c 代入凝聚点 c*(u) 恒等于 0（6/6 分量） | True | True | green |
| P1-face-locality | sympy 精确：凝聚矩阵 A=A^T | True | True | green |
| P1-face-locality | sympy 精确：∂E/∂u 系数矩阵支撑 = 14 面变量 | 14 | 14 | green |
| P1-face-locality | sympy 精确：解上面方程残差（∂E/∂u_interior） | 0 | 0 | green |
| P1-face-locality | sympy 精确：解上 F̂(K,σ)+F̂(L,σ) = 0（2/2 分量） | (0, 0) | (0, 0) | green |
| P1-face-locality | 恒等式级反号断言（k=1 非解点见证 u_i=(7i mod 5)−2）：F̂_K+F̂_L | 115/16 | 恒等于 0（恒等式级反号） | red |
| P1-identity-k0 | k=0 最小反例（u=e₃，refute.lean 孪生）：F̂_K+F̂_L | 7/2 | 恒等于 0（恒等式级反号） | red |
| P1-identity-k0 | 绿灯正对照（解上 uSol）：F̂_K+F̂_L | 0 | 0（解上反号成立） | green |
| P1-face-locality | quad k=1 n=4 解上 max‖F̂_K+F̂_L‖_∞（显式公式） | 4.441e-15 | <1e-12 | green |
| P1-face-locality | quad k=1 n=4：显式通量 vs 矩阵路线 max 差（交叉验证） | 1.554e-15 | <1e-12 | green |
| P1-face-locality | quad k=1 n=4：凝聚后非面局部项 max|∂E/∂c| | 1.610e-15 | <1e-12 | green |
| P1-face-locality | quad k=2 n=4 解上 max‖F̂_K+F̂_L‖_∞（显式公式） | 3.146e-15 | <1e-12 | green |
| P1-face-locality | quad k=2 n=4：显式通量 vs 矩阵路线 max 差（交叉验证） | 2.442e-15 | <1e-12 | green |
| P1-face-locality | quad k=2 n=4：凝聚后非面局部项 max|∂E/∂c| | 5.218e-15 | <1e-12 | green |
| P1-face-locality | tri k=1 n=4 解上 max‖F̂_K+F̂_L‖_∞（显式公式） | 6.189e-15 | <1e-12 | green |
| P1-face-locality | tri k=1 n=4：显式通量 vs 矩阵路线 max 差（交叉验证） | 2.939e-15 | <1e-12 | green |
| P1-face-locality | tri k=1 n=4：凝聚后非面局部项 max|∂E/∂c| | 2.498e-15 | <1e-12 | green |
| P1-face-locality | tri k=2 n=4 解上 max‖F̂_K+F̂_L‖_∞（显式公式） | 1.290e-14 | <1e-12 | green |
| P1-face-locality | tri k=2 n=4：显式通量 vs 矩阵路线 max 差（交叉验证） | 9.349e-15 | <1e-12 | green |
| P1-face-locality | tri k=2 n=4：凝聚后非面局部项 max|∂E/∂c| | 1.421e-14 | <1e-12 | green |
| P2-lambda-min | 填核判决 quad k=1 n=4（ρ>0）：核维数 | 1 | =1 | green |
| P2-lambda-min | 核模（棋盘模搜索）quad k=1：ker 向量与常数场相关 | 1.000000 | >0.999 | green |
| P2-lambda-min | quad k=1 n=4：λ_min（ρ>0） | 6.250e-15 | >0（除常数模） | green |
| P2-lambda-min | 填核判决 quad k=2 n=4（ρ>0）：核维数 | 1 | =1 | green |
| P2-lambda-min | 核模（棋盘模搜索）quad k=2：ker 向量与常数场相关 | 1.000000 | >0.999 | green |
| P2-lambda-min | quad k=2 n=4：λ_min（ρ>0） | -2.465e-15 | >0（除常数模） | green |
| P2-lambda-min | 填核判决 tri k=1 n=4（ρ>0）：核维数 | 1 | =1 | green |
| P2-lambda-min | 核模（棋盘模搜索）tri k=1：ker 向量与常数场相关 | 1.000000 | >0.999 | green |
| P2-lambda-min | tri k=1 n=4：λ_min（ρ>0） | 5.515e-17 | >0（除常数模） | green |
| P2-lambda-min | 填核判决 tri k=2 n=4（ρ>0）：核维数 | 1 | =1 | green |
| P2-lambda-min | 核模（棋盘模搜索）tri k=2：ker 向量与常数场相关 | 1.000000 | >0.999 | green |
| P2-lambda-min | tri k=2 n=4：λ_min（ρ>0） | 4.272e-15 | >0（除常数模） | green |
| P2-lambda-min | 畸变胞族（quad k=1 n=4 distort=0.25）核维数 | 1 | =1 | green |
| P2-lambda-min | 畸变胞族（quad k=2 n=4 distort=0.25）核维数 | 1 | =1 | green |
| P2-lambda-min | 畸变胞族（tri k=1 n=4 distort=0.25）核维数 | 1 | =1 | green |
| P2-lambda-min | 畸变胞族（tri k=2 n=4 distort=0.25）核维数 | 1 | =1 | green |
| P2-lambda-min | λ₂ h-斜率记账 | quad k=1: n=4:λ₂=5.5373e-02 n=8:λ₂=3.5229e-02 n=16:λ₂=1.1486e-02 | log-log 斜率 dlogλ₂/dlogh = 1.135（如实记账，无阈值） | 如实记账 | n.a. |
| P2-lambda-min | λ₂ h-斜率记账 | quad k=2: n=4:λ₂=3.2234e-03 n=8:λ₂=3.4056e-03 n=16:λ₂=3.4211e-03 | log-log 斜率 dlogλ₂/dlogh = -0.043（如实记账，无阈值） | 如实记账 | n.a. |
| P2-lambda-min | λ₂ h-斜率记账 | tri k=1: n=4:λ₂=4.4017e-02 n=8:λ₂=2.2726e-02 n=16:λ₂=7.0058e-03 | log-log 斜率 dlogλ₂/dlogh = 1.326（如实记账，无阈值） | 如实记账 | n.a. |
| P2-lambda-min | λ₂ h-斜率记账 | tri k=2: n=4:λ₂=9.8991e-04 n=8:λ₂=9.8991e-04 n=16:λ₂=9.8991e-04 | log-log 斜率 dlogλ₂/dlogh = 0.000（如实记账，无阈值） | 如实记账 | n.a. |
| P3-reproduction | P_0 全族复现（quad n=3，1 个单项式）：max(EL残差,L²) | 0.000e+00（EL 0.000e+00 / L² 0.000e+00） | <1e-9 | green |
| P3-reproduction | P_1 全族复现（quad n=3，3 个单项式）：max(EL残差,L²) | 3.553e-15（EL 3.553e-15 / L² 1.262e-15） | <1e-9 | green |
| P3-reproduction | P_2 全族复现（quad n=3，6 个单项式）：max(EL残差,L²) | 4.330e-15（EL 4.330e-15 / L² 9.812e-16） | <1e-9 | green |
| P3-reproduction | P_3 全族复现（quad n=3，10 个单项式）：max(EL残差,L²) | 1.421e-14（EL 1.421e-14 / L² 5.750e-15） | <1e-9 | green |
| P3-reproduction | P_0 全族复现（tri n=3，1 个单项式）：max(EL残差,L²) | 6.656e-16（EL 0.000e+00 / L² 6.656e-16） | <1e-9 | green |
| P3-reproduction | P_1 全族复现（tri n=3，3 个单项式）：max(EL残差,L²) | 3.553e-15（EL 3.553e-15 / L² 1.464e-15） | <1e-9 | green |
| P3-reproduction | P_2 全族复现（tri n=3，6 个单项式）：max(EL残差,L²) | 1.421e-14（EL 1.421e-14 / L² 6.471e-15） | <1e-9 | green |
| P3-reproduction | P_3 全族复现（tri n=3，10 个单项式）：max(EL残差,L²) | 2.272e-14（EL 1.743e-14 / L² 2.272e-14） | <1e-9 | green |
| P3-rates | quad k=1 n=8..64：L² 末段斜率 | 1.996（全程斜率 1.96,1.99,2.00；L² 末值 1.351e-04） | >=0.85 | green |
| P3-rates | quad k=1：能量范数末段斜率（spec 口径保守 ≥k） | 1.005（全程 1.07,1.02,1.00；末值 2.527e-02） | >=0.85 | green |
| P3-rates | quad k=2 n=8..64：L² 末段斜率 | 3.003（全程斜率 3.05,3.01,3.00；L² 末值 9.390e-07） | >=1.85 | green |
| P3-rates | quad k=2：能量范数末段斜率（spec 口径保守 ≥k） | 2.006（全程 2.08,2.02,2.01；末值 2.282e-04） | >=1.85 | green |
| P3-rates | quad k=3 n=8..64：L² 末段斜率 | 4.004（全程斜率 4.07,4.02,4.00；L² 末值 5.573e-09） | >=2.85 | green |
| P3-rates | quad k=3：能量范数末段斜率（spec 口径保守 ≥k） | 3.006（全程 3.08,3.02,3.01；末值 1.504e-06） | >=2.85 | green |
| P3-rates | tri k=1 n=8..64：L² 末段斜率 | 2.002（全程斜率 2.03,2.01,2.00；L² 末值 8.374e-05） | >=0.85 | green |
| P3-rates | tri k=1：能量范数末段斜率（spec 口径保守 ≥k） | 1.005（全程 1.08,1.02,1.01；末值 1.571e-02） | >=0.85 | green |
| P3-rates | tri k=2 n=8..64：L² 末段斜率 | 3.002（全程斜率 3.03,3.01,3.00；L² 末值 5.469e-07） | >=1.85 | green |
| P3-rates | tri k=2：能量范数末段斜率（spec 口径保守 ≥k） | 2.004（全程 2.06,2.02,2.00；末值 1.300e-04） | >=1.85 | green |
| P3-rates | tri k=3 n=8..64：L² 末段斜率 | 4.002（全程斜率 4.03,4.01,4.00；L² 末值 2.968e-09） | >=2.85 | green |
| P3-rates | tri k=3：能量范数末段斜率（spec 口径保守 ≥k） | 3.004（全程 3.06,3.02,3.00；末值 8.036e-07） | >=2.85 | green |
| P4-params | 参数清单（除 ρ 几何定标外） | {} | {}（空） | green |
| P4-params | ρ 几何定标律残差（缩放 λ=3：ρ→ρ/λ） | 3.768e-16 | <1e-12 | green |
| P4-params | 参数清单恢复后 | {} | {}（空） | green |

## 诚实标注

- **REFUTE 裁决（2026-12）**：P1 恒等式级反号**为假，P1 判死**。机器可查反例：`refute.lean`（k=0 最小反例 u=e₃ ⇒ F̂_K+F̂_L=7/2，`lake env lean` 0 sorry、仅标准三公理）+ 本报告 k=1 见证 115/16（恒等式级反号行保持报红）。按候选 spec falsifiable 3 / M1「若判定解上反号不足（要求恒等式）⇒ 如实降级 P1」降级，不改口径。解上反号（=面方程）仍绿，但那不是恒等式级守恒。

- M6a（求积降 1 个 Gauss 点）**不红**：Gauss 带宽掩盖（基线富余 1 阶）；真正欠积分（<2k 阶）才红（M6b：Gram 奇异）。求积雾区 M3 的断言应锚定 2k 阶而非默认阶。

- λ₂ 记账基于胞/面系数自由度的归一化（非自然范数），斜率仅供量级参考，无阈值。

