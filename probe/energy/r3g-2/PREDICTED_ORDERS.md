# PREDICTED_ORDERS —— r3g-2（预注册，制造解跑之前写下；2026-07-02）

预测阶（P2-exact 名义阶 k=2）：
- L2（重构 P₂ vs 精确解）= 3（k+1）
- 能量H1（(z_err)ᵀ W₀ z_err 的 1/2 次幂）= 2（k）
- 通量（面通量 F̂ vs ∫λ∇u·n）= 2（k）

**实际状态：not-run。** 制造解通道在跑之前被 G3 行组可行性判死：
强制行组 R_b（R_b1+R_b2）对对称 W 在 S_min 支撑上 Farkas 不可行（最小反例 1D 1 胞，
4 行证书 y^Tb = −1/6；解析必要条件 Skew(x²,x) = 145/16（周期）/ joint gap = 1/144（1 胞 Dirichlet））。
无离散格式可解 ⇒ 无收敛阶可测。降级通道（S_ac 解）上的复现构造性演示误差见
results.csv `P3-reproduction-demo` 行（非零 ⇒ 复现红）。

如后续候选修复 R_b（如非对称 W / 改荷载配对），本预注册原样适用。
