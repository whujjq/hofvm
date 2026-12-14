# aug-cond NUM 验证 findings（probe.py 自动生成 + 裁决注记）

复跑：`python3 probe/energy/aug-cond/probe.py`；逐项数值见 `results.csv`。

## p1

- 值：非面局部项=0(精确)；Fhat=-lambda/|sigma| 反号 max=0(精确0)；字面 Fhat=-lambda/|K| 非均匀片 max|Fhat_K+Fhat_L|=-2/3（≠0）等面积片=0；恒等式/平衡精确0；变异独立迹 eps=1/10: sum=14/25（红）

## p2

- 值：quad n=3: 核维数 1, lambda_2/lmax=8.11e-03, 棋盘探针 min RQ=7.25e+00; tri n=3: 核维数 1, lambda_2/lmax=5.92e-03, min RQ=8.28e+00; 变异丢均值: 核维数 quad=10 tri=19（红）

## p3r

- 值：真候选最大残差（tri: recon=9.509e-04, global=3.125e-02; quad: recon=3.993e-03, global=1.776e-15）；最坏场 tri=x2my2 quad=x2y2；变异点值面迹 max recon: tri=7.398e-01 quad=1.043e-02（红）

## p3rates

- 值：quad 斜率 1.978,1.994,1.999；tri 斜率 1.974,1.994,1.998（L2 cell-mean；重构斜率 quad 1.996,1.999,2.000 tri 1.995,1.999,2.000）

## p4

- 值：参数=[]；维数墙 r=1 tri/quad 均显式 DimWallError（红已见）；sigma_min 形状正则下界=5.812e-02（aspect<=2），h 定标展布=0.0e+00；全族: tri-aspect-1.00=5.812e-02, tri-aspect-1.25=5.812e-02, tri-aspect-1.67=5.812e-02, tri-aspect-2.00=5.812e-02, tri-aspect-2.50=5.812e-02, tri-aspect-3.33=5.812e-02, tri-h-1.0=5.812e-02, tri-h-0.5=5.812e-02, tri-h-0.25=5.812e-02

