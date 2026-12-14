> **SUPERSEDED（2026-12-14 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# 稳定性诊断（inf-sup / coercivity）—— 决定性结果

> 数据源：`experiments/results-l1/infsup_diagnostic.csv`（脚本 `scripts/infsup_diagnostic.py`）。
> 定义（论文 A5）：
> $\beta_h=\sigma_{\min}(G_h^{-1/2}A_hG_h^{-1/2})$（离散 inf–sup 常数），
> $\alpha_h=\lambda_{\min}\big(\mathrm{sym}(G_h^{-1/2}A_hG_h^{-1/2})\big)$（强制性常数）。
> $G_h$ 为能量范数 Gram 矩阵，$A_h$ 为消元算子。均匀界 $\inf_h\beta_h>0$ ⇒ inf–sup 稳定（Case A）；
> $\inf_h\alpha_h>0$ ⇒ 更强的一致性结论（强制）。

## 结论（quad = 结构四边形；tri = criss-cross 三角）

**P2（k=2）是决定性的正面结果：小罚参数下算子均匀强制。**

| mesh | deg | η₀ | α_h (n=8→64) | 判读 |
|---|---|---|---|---|
| quad | P2 | 1 | 0.116 → 0.114 | **均匀 > 0，稳定** ✅ 强制 |
| quad | P2 | 4 | 0.218 → 0.182 | 均匀 > 0 ✅ 强制 |
| quad | P2 | 10 | 0.113 → 0.040 → 0.007 → **−0.005** | 细网格**穿过 0** ❌ |
| quad | P2 | 40 | −0.17 → −0.76 | 强负 ❌ |
| tri | P2 | 1 | 0.086 → 0.073 | 正、缓降 ✅ |
| tri | P2 | 4 | 0.194 → 0.169 | 正 ✅ |
| tri | P2 | 10 | 0.052 → **−0.021** | 穿过 0 ❌ |

**P3（k=3）：** quad η₀=4 强制（α≈0.08–0.09 稳定）；quad η₀=1 α 负（−0.076，但 β≈0.06 稳定 → 仅 inf–sup）。
**tri P3 是 Case C（β 快速衰减）：** η₀=4 时 β=0.0030 → 0.00040 → 0.000088，η₀=1 时 β≈0.002；inf–sup 常数不守住，能量范数下不稳定。

## 结构判读（与论文/用户 eq (26)–(27) 一致）

1. 本格式的**罚项不是 SIPG 罚项**：$S_h(p,q)=\sum_\sigma(\int\eta[p])(\bar q_K-\bar q_L)$，对角 $S_h(p,p)$
   **非自动非负**。因此 η₀ 越大，罚项非正部越被放大 → α_h 越负。数值完全吻合：η₀=1/4 强制、η₀=10 穿 0、η₀=40 强负。
2. 反向于经典 SIPG（强制需大罚），本格式**强制在小罚**（η₀=1，恰是数值最优）。强制性来自**梯度（扩散）主部**，
   罚项保持小以不破坏它。
3. **P2 能量定理可走强制性路线**（α_h 均匀 > 0，η₀∈{1,4}），比 inf–sup 更强、更简单。
4. **P3 在 tri 上 β_h 快速衰减（Case C）**：需改稳定化/通量，或对 P3 限 quad；这与 P3 在 tri/kerhaw 的
   前渐近/反向收敛现象一致。

## 下一步

- 论文能量定理（P2）可写为**强制性**（η₀ 小）而非仅 inf–sup；P3 只对 quad 且 η₀=4 声称强制。
- Lean：`HOFVM/RecoverySpectral.lean`（A3 谱界）、`HOFVM/ReconApprox.lean`（Prop 6 Sobolev 逼近）、
  `HOFVM/EnergyInfSup.lean`（inf–sup Strang 模板，进行中）→ 装配 `EnergyEndToEnd.lean`。
