# hdg-schur NUM 验证 findings（probe.py 自动生成 + 裁决注记）

复跑：`python3 probe/energy/hdg-schur/probe.py`；逐项数值见 `results.csv`。

## p3r

- ok=True
- 值：死因判决回归 tri k=2 p=x²：recon=3.304e-13, global=9.314e-13（aug-cond 曾 9.5e-4/3.1e-2，≥1e-6 判死）；全族 tri/quad k=1..3 复现均 ≤1e-9；变异残差 {drop-order:4.87e-01, div-mismatch:1.04e-01, proj-trace:3.34e+00}

