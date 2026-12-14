# probes-archive — G1–G4 探针原件（2026-12-14 收编，历史证据）

> 来源：/tmp 探针系列（一次性脚本，答完即收纪律的例外：作为闭合子义务的审计证据收编）。
> 内容均已入库 `HOFVM/`（commit `c5c4512` "Close G1-G4 sub-obligations" 等）；
> 此处保留**入库前原件**，供 mellos 页（`g1-hjump-bridge`、`fourier-symbol`、`hrow-bridge`、
> `hofvm-theorem-audit` 等）的证据链不断。**勿在此目录继续开发**——只读。

| 探针 | 一句话结论 | 入库去向 |
|---|---|---|
| `g1_wire.lean` | G1 hjump 接线：恢复分量界 ⇒ uJump 界，例化链打通 | `HOFVM/G1Wire.lean` / `JumpBounds.lean` |
| `g2_symbol.lean` | Fourier 符号一般 μ 下界 λ≥(14/9)s，精确区间 μ∈[1,∞)（棋盘格紧） | `HOFVM/FourierSymbol.lean` |
| `g3_dualcalmatch.lean` | F1 DualCalMatch 最小缺口：矩阵口径有向缺陷 = 能量口径误差面通量反对称化 | `HOFVM/DualCalMatch.lean` |
| `g3b_rowface.lean` | 行/面识别 assembledMatrix↔sipgFlux + `sipgFlux_ne_integratedSipgFlux` 反例 | `HOFVM/RowFaceIdentification.lean` |
| `g4_gauss.lean` | T4 Gauss 求积误差界（Mathlib 无现成公式，自证特例） | `HOFVM/GaussQuadrature.lean` |
| `g4b_transport.lean` | halign/hrhs 传输类子义务探针 | G4 家族（`HOFVM/`） |

同批已删除（一次性草稿，无独立结论价值）：check*/gradtest*/monomtest*/proto_*/mt/postest*/
ringtest/settest/simpatest/t1/test_q/ghtest/helpertest、probe_*.py、fix_recon.py、
render_block.py、分析报告_old.md 等约 55 件。
