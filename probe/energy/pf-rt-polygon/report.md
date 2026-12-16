# pf-rt-polygon 精确可行性探针报告（2026-12-16）

命令：

```sh
cd /Users/jage/AI/hofvm
~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-polygon/probe.py
```

产物：`probe.py`、`results.json`、`probe.log`、本报告。
本探针只做**精确代数（E0）**，没有 E1 收敛数据，也没有实现一般多边形全局求解器；
它验证/指出最小障碍。完整审计见
`research/lean/polygon-feasibility-audit-2026-12-16.md`。

## 1. 当前 adapter 的多边形失败路径（E0）

| 网格 | 单元边数 | 实际结果 |
|---|---|---|
| 单位方形 2×2 仿射四边形 | 4 | `ValueError: pf-rt-tri requires triangular cells` |
| 合同 `kershaw` level 0 非仿射四边形 | 4 | 同一异常 |
| 单位方形“凸五边形 + 2 三角形”片 | 3, 5 | 同一异常 |
| 合同 `triangular` level 0 对照 | 3 | `assemble` 成功 |

异常统一来自 `py/fvm_research/adapters/pf_rt_tri.py:90-92`；对仿射四边形也在
几何之前被边数门禁拒绝。`probe/energy/pf-rt-tri/probe.py:35-48` 先把 `kershaw`/
`sine` 四边形对角三角形化才送入 adapter，所以 v1 从未向 adapter 传入非三角形。

## 2. 多项式“RT_r on polygon”空间 V_r 的精确秩（E0）

对有理坐标凸多边形，取

    V_r(K) = (P_r(K))^2 + x H_r(K),   dim V_r = (r+1)(r+3),
    faces: n_e(r+1) 个法向通量矩 (deg <= r),
    div V_r = P_r(K), dim P_r = (r+1)(r+2)/2.

精确有理积分和秩（完整 15 行见 `results.json`）：

| 多边形 | r | dim V_r | 面矩数 | rank 面矩 | rank div | 障碍 |
|---|---:|---:|---:|---:|---:|---|
| 三角形 | 1 | 8 | 6 | 6 | 3 | 否 |
| 三角形 | 2 | 15 | 9 | 9 | 6 | 否 |
| 平行四边形 | 1 | 8 | 8 | 8 | 3 | 否 |
| 非平行四边形四边形 | 1 | 8 | 8 | 8 | 3 | 否（但当前 adapter 拒绝） |
| 非平行四边形四边形 | 2 | 15 | 12 | 12 | 6 | 否 |
| 凸五边形 | 1 | 8 | 10 | **8** | 3 | **是：8<10** |
| 凸五边形 | 2 | 15 | 15 | 15 | 6 | 否（面矩恰好满秩，无内部通量 DOF） |
| 凸五边形 | 3 | 24 | 20 | 20 | 10 | 否 |
| 凸六边形 | 1 | 8 | 12 | **8** | 3 | **是：8<12** |
| 凸六边形 | 2 | 15 | 18 | **15** | 6 | **是：15<18** |
| 凸六边形 | 3 | 24 | 24 | 24 | 10 | 否（面矩恰好满秩） |

结论（E0，维数必然条件）：若沿用“V_r 多项式空间 + 每边 deg<=r 法向矩”，
必须有 `n_e <= r+3`；五边形 r=1、六边形 r=1/2 已发生面矩空间维数不足。
五边形 r=2 虽恰好维数相等且面矩矩阵满秩，但 interior DOF = 0，且这只是局部
秩事实，**不**证明稳定性、逼近性、全局装配或收敛。一般多边形（任意 n_e）的
标准共识路线是 MFD，而不是经典 RT 多项式空间。

## 3. MFD（Gyrya–Lipnikov–Manzini 2016）r=1 精确局部构造（E0）

标准 MFD 局部 DOF 数（任意凸 n 边形）：

    Q_E = P_r(E), dim = n_r = (r+1)(r+2)/2;
    X_E: 每边 deg<=r+1 法向通量矩 (r+2 个/边) + 胞通量矩 (n_r-1 个);
    dim X_E = n_e(r+2) + n_r - 1.

对本探针的有理凸五边形、凸六边形，r=1，精确有理构造结果：

| 量 | 五边形 | 六边形 |
|---|---:|---:|
| dim Q（P_1） | 3 | 3 |
| 面 DOF | 15 | 18 |
| 胞通量 DOF | 2 | 2 |
| dim X | 17 | 20 |
| rank(DIV: X→Q) | 3 | 3 |
| dim ker DIV | 14 | 17 |
| 一致性矩阵 N 列数 / rank N | 9 / 9 | 9 / 9 |
| NᵀR 对称 / 精确 SPD | 是 / 是 | 是 / 是 |
| M_0 = R(NᵀR)⁻¹Rᵀ 满足 M_0 N = R | 是 | 是 |
| μ* = tr(M_0)（精确值见 results.json） | ≈18.68694 | ≈25.24776 |
| M(μ*)、M(2μ*) 精确 SPD | 是 / 是 | 是 / 是 |
| 两个 μ 的度量矩阵不同 | 是 | 是 |
| projection rank dimX-rankN | 8 | 11 |

因此：

1. MFD 的 DOF/散度/一致性代数在任意凸多边形（此处至少五、六边形）上闭合，
   不受 `n_e <= r+3` 的 RT 多项式容量障碍影响；
2. 但 MFD 的局部度量 `M_E = M_0 + μ_E (I − N(NᵀN)⁻¹Nᵀ)` 含自由标量 `μ_E`
   （原文是“usually trace of M_0”，非唯一规则）。本探针用精确有理数证明
   `μ=tr(M_0)` 与 `μ=2tr(M_0)` 都给出 SPD、且都满足同一局部一致性 `M N = R`，
   但矩阵不同；这就是 P4“空参数 registry”的直接冲突，需项目锁定规则并另证。

## 4. 证据边界

- E0：上述所有整数/有理秩、精确 SPD 与精确等式。
- E1：无（本探针不求解，不报告收敛阶）。
- 未做：全局多边形装配、边界 partition、pure-Neumann gauge、误差/稳定性证明、
  MFD 完整误差定理复核。
