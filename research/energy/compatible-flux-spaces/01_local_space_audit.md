# 01 局部空间审计（Local-space audit）

日期：2026-12-16（Asia/Shanghai）
范围：`research/energy/compatible-flux-spaces/` 研究任务第 1 项。只做审计与独立
精确复现，**不修改**任何现有实现、README、账本、probe 或其他人的文件。

证据分级（本文使用）：

- **E0**：精确有理数/精确代数计算或可直接核验的精确恒等式；
- **E1**：浮点数值观察（本文不新增 E1 数据；只在引用既有 probe 时注明）；
- **literature**：来自仓库文献笔记的论文陈述；
- **design**：尚未实现/未证明的下一步设计提议。

本文的所有新秩计算都是 **E0**：`01_artifacts/exact_rank_audit.py` 只使用 Python
标准库 `fractions.Fraction`，不导入 SymPy、probe 或任何仓库模块；精确矩阵与秩
写入 `01_artifacts/exact_rank_results.json`。复现命令：

```sh
cd /Users/jage/AI/hofvm
~/miniconda3/envs/py312/bin/python \
  research/energy/compatible-flux-spaces/01_artifacts/exact_rank_audit.py
```

输出的 `matrices_reproduced_exactly` 字段保存了本文全部命名多边形/参考单元的
**精确有理矩阵**（面矩矩阵、`div` 矩阵、参考单元内部矩矩阵）；`cross_check_existing_probe`
字段把独立复算的 15 行与既有 `probe/energy/pf-rt-polygon/results.json` 逐项比较
（全部一致），`lean_rt1_dof_matrix_check` 保存与 Lean `dofMatrix` 的逐项比较。

---

## 0. 结论摘要

1. **现有 `pf-rt-tri-v1`**（`py/fvm_research/adapters/pf_rt_tri.py`）的局部通量空间是
   参考三角形上的多项式 Raviart–Thomas 空间
   `RT_r(T) = (P_r(T))^2 + x H_r(T)`，`dim = (r+1)(r+3)`；r=1/2 分别为 **8/15**。
   每面 `r+1` 个法向通量矩（共 `3(r+1)`），内部通量矩 `r(r+1)`，压力空间
   `Q_T = P_r(T)`，维数 `(r+1)(r+2)/2`（r=1/2 为 **3/6**）。
2. **现有 `pf-rt-quad-v1`**（`py/fvm_research/adapters/pf_rt_quad.py`）的局部通量空间是
   参考正方形上的 **tensor-product RT**
   `RT_r(Q) = Q_{r+1,r} × Q_{r,r+1}`，`dim = 2(r+1)(r+2)`；r=1/2 分别为
   **12/24**。每面 `r+1` 个法向通量矩（共 `4(r+1)`），内部通量矩 `2r(r+1)`；
   压力空间是 `Q_{r,r}`（**不是**总次数 `P_r`），维数 `(r+1)^2`（r=1/2 为
   **4/9**）。
3. **独立精确秩复现**（E0）：对报告所用的有理凸五边形/六边形及额外三角形、
   四边形、对称/不规则凸多边形，结果与既有 probe 的 15 行完全一致，并补充了
   `dim ker`、`dim coker` 与严格凸性退化例子：

   | 多边形（r=1 / r=2） | `dim V_r` | 面矩数 | `rank F_r` | `dim ker F_r` | `dim coker F_r` | `rank div` |
   |---|---:|---:|---:|---:|---:|---:|
   | 三角形 | 8 / 15 | 6 / 9 | 6 / 9 | 2 / 6 | 0 / 0 | 3 / 6 |
   | 四边形（含不规则凸四边形） | 8 / 15 | 8 / 12 | 8 / 12 | 0 / 3 | 0 / 0 | 3 / 6 |
   | 五边形 | 8 / 15 | 10 / 15 | **8 / 15** | 0 / 0 | **2 / 0** | 3 / 6 |
   | 六边形 | 8 / 15 | 12 / 18 | **8 / 15** | 0 / 0 | **4 / 3** | 3 / 6 |

   五边形 r=1 的障碍是 **cokernel 维数 2**（面矩映射不满射），不是
   `ker F_r ≠ 0`；其 `ker F_r = 0`。五边形 r=2 是方阵满秩：`ker = coker = 0`，
   面矩唯一决定局部通量（详见 §4.4）。
4. **必须区分的四个量**：`rank F_r`（边界法向矩/trace map 的秩）、
   `dim ker F_r`（面矩核/内部通量自由度）、完整局部 DOF unisolvence（指定的
   面矩 + 内部矩集合是否满秩且方阵）、`rank D_r`（`div: V_r → P_r` 的像维数）。
   既有 probe 的字段/报告有几处把"满射/不满射"与"单射/局部 unisolvence"混写，
   详见 §5。
5. **关键跨空间警告**：polygon probe 中的 `V_r=(P_r)^2+xH_r` 在四边形上
   `dim=8/15`，**不是** `pf-rt-quad` 的 tensor `RT_r(Q)`（`dim=12/24`），
   也不是其压力空间 `Q_{r,r}`（`dim=4/9`）。标量 `P_r`、标量 `Q_{r,r}`、
   向量 `RT_r` 的维数不可混用（§2.3）。
6. **Lean 形式化状态**：当前只有通用模板、抽象 KKT 代数（`KktAlgebra.lean`）、
   参考三角形 `RT_1` 的基/散度（`ReferenceRT1.lean`）以及参考 `RT_1` 的显式
   8×8 DOF 矩阵及左逆（`ReferenceRT1DOF.lean`）。尚无四边形 tensor RT、
   一般多边形 `V_r`、面矩秩定理、Piola/几何层或格式级收敛定理；
   `P0-W`/`P0-B` 仍是显式假设（`docs/assumption-ledger.md`）。

---

## 1. 审计对象与事实边界

固定输入（只读）：

- `probe/energy/pf-rt-polygon/{report.md,results.json,probe.py}`；
- `research/lean/polygon-feasibility-audit-2026-12-16.md`；
- `py/fvm_research/adapters/{pf_rt_tri.py,pf_rt_quad.py}`；
- `research/energy/candidates/pf-rt-tri/spec.md`、`pf-rt-quad/spec.md`；
- `docs/theorem-tree.md`、`docs/assumption-ledger.md`；
- 参考元构造：`probe/energy/divmatch-rt/probe.py`（被两个 adapter 动态导入）。

本文不重新运行现有 `probe/energy/pf-rt-polygon/probe.py`（它会覆盖既有产物），
而是用独立脚本重算并**只读**比较其 `results.json`。本文不声称：

- 已实现一般多边形全局装配或求解器；
- 局部秩/局部 unisolvence 推出稳定性、inf–sup 或收敛；
- 三角化等价于多边形胞格式；
- 新增了 E1 数值实验。

---

## 2. 现有实现审计

### 2.1 三角形 `pf-rt-tri-v1`

文件：`py/fvm_research/adapters/pf_rt_tri.py`；spec：
`research/energy/candidates/pf-rt-tri/spec.md`；参考元：
`probe/energy/divmatch-rt/probe.py`。

#### 2.1.1 参考元、基与空间

- `PFRTTriAdapter._reference()`（`pf_rt_tri.py:74-77`）调用
  `_DM.build_reference("tri", r)`；`_DM` 由 `_load_divmatch_probe()`
  （`pf_rt_tri.py:37-48`）动态加载 `probe/energy/divmatch-rt/probe.py`。
- 参考三角形取 `(0,0),(1,0),(0,1)`；参考边法向/长度见
  `probe/energy/divmatch-rt/probe.py:111-130`。
- 单项式生成集（`probe/energy/divmatch-rt/probe.py:88-100`）：

  ```text
  RT_r(T) = (P_r(T))^2 + x H_r(T),
  dim RT_r(T) = (r+1)(r+3).
  ```

  其中 `H_r` 为 r 次齐次多项式，`x=(x,y)`。`r=1` 为 8 维，`r=2` 为 15 维。
- 实现把参考基以精确有理数构造为 `build_reference("tri", r)` 的
  `C = D.inv()`（`probe/energy/divmatch-rt/probe.py:143-187`），再转成浮点
  `Cf` 供装配使用。参考 DOF 矩阵 `D` 是方阵（面矩 + 内部矩），其可逆性由
  `C = D.inv()` 断言/构造在测试范围内验证；这是一个**构造/浮点前精确有理检查**，
  不是一般几何定理。

#### 2.1.2 面法向矩、内部矩、压力空间与计数

- 面法向矩定义（spec 第 31-36 行；参考构造
  `probe/energy/divmatch-rt/probe.py:163-176`）：

  ```text
  q_σ^i = ∫_σ (q · n_σ) L_i(2t-1) ds,   i = 0,...,r,
  ```

  其中 `L_i` 为 Legendre 多项式，`t∈[0,1]` 为边上线性参数，`n_σ` 为面法向。
  每面 `r+1` 个；每个三角形 3 面，故每胞 `3(r+1)` 个面矩泛函。
  实现中全局面 DOF 索引为 `fid*(r+1)+i`（`pf_rt_tri.py:244-247`），方向符号
  由 `sign/eps` 与 `chi[i]=(-1)^i` 处理（`pf_rt_tri.py:103-124,
  242-247`），`_mesh_geom` 还会核对 incidence sign
  （`pf_rt_tri.py:110-112`）。
- 内部通量矩：参考构造取

  ```text
  ∫_T ξ^a η^b ψ_x dξdη,  a+b <= r-1,
  ∫_T ξ^a η^b ψ_y dξdη,  a+b <= r-1,
  ```

  即两个分量分别对总次数 `≤ r-1` 的多项式取矩；数目
  `2 · dim P_{r-1} = r(r+1)`（`probe/energy/divmatch-rt/probe.py:151-155`）。
  r=1 为 2 个，r=2 为 6 个。
- 压力空间（spec 第 37-40 行；`pf_rt_tri.py:224-227, 265-270`）：

  ```text
  Q_T = P_r(T),   dim = (r+1)(r+2)/2;
  r=1: 3;  r=2: 6.
  ```

  参考单项式为 `ref["Qmons"]`（`probe/energy/divmatch-rt/probe.py:131-137`
  对 `tri` 返回 `a+b <= r`）；全局压力未知量是每胞 `nq` 个参考单项式系数。
- 全局计数（`pf_rt_tri.py:224-227, 376-386`）：若网格有 `C` 个三角形、`F` 个面，

  ```text
  通量 DOF = (r+1) F + C · r(r+1)
  压力 DOF = C · (r+1)(r+2)/2
  r=1: 通量 2F+2C,  压力 3C
  r=2: 通量 3F+6C,  压力 6C
  ```

- 局部总 DOF 数：`(r+1)(r+3)`；r=1 为 `8 = 6 面 + 2 内部`，r=2 为
  `15 = 9 面 + 6 内部`（spec 第 34-36 行）。

#### 2.1.3 局部散度约束

- 参考约束矩阵（`probe/energy/divmatch-rt/probe.py:208-230`）：

  ```text
  Cq[j,a] = ∫_ref (div ψ̂_a) χ_j dξ,   χ_j ∈ Q_T = P_r(T).
  ```

- 装配时物理约束矩阵由 `sa * ref["Cq"][j,a]` 组成
  （`pf_rt_tri.py:259-264`）。因为仿射 Piola 满足
  `q = (1/detJ) J q̂`、`div q = (1/detJ) div q̂` 且 `dx = detJ dξ`，有精确恒等式

  ```text
  ∫_K (div q) χ_j dx = ∫_ref (div q̂) χ_j dξ.
  ```

  因此参考 `Cq` 的数值不依赖具体三角形几何（只要 `detJ>0`）。
- 数学上 `div RT_r = P_r`（r≥1）：`div (P_r)^2 = P_{r-1}`，
  `div(x h) = (2+r) h`（h∈H_r），而 `P_r = P_{r-1} ⊕ H_r`。故局部
  `rank(D: V_r → P_r) = dim P_r`（本文 §4 用精确矩阵确认）。
- 载荷矩由参考三角形规则计算 `f_r[K*nq+j] = (f, χ_j)_K`
  （`pf_rt_tri.py:265-270`）；对仿射三角形用 `detJ` 与参考求积。

#### 2.1.4 几何、Piola 与局部能量 W

- `_mesh_geom`（`pf_rt_tri.py:79-158`）先把单元边数门禁放在几何之前：
  `pf_rt_tri.py:90-92` 的

  ```python
  if len(cell) != 3:
      raise ValueError("pf-rt-tri requires triangular cells")
  ```

  是所有非三角形单元（包括单位方形 2×2 仿射四边形、`kershaw` level 0
  非仿射四边形、五边形+三角形 patch）的失败路径；既有 probe 的异常证书来自
  此门禁（`probe/energy/pf-rt-polygon/results.json` 的 `adapter_rejection`）。
- 三角形使用常数 Jacobian `J`（`pf_rt_tri.py:94-100`）：

  ```text
  x = v0 + J ξ,
  q(x) = (1/detJ) J q̂(ξ)       (contravariant Piola),
  W_K[i,j] = ∫_K (Λ^{-1} φ_j) · φ_i dx,
  ```

  `W_K` 的物理 Piola 基为 `φ_i`。常数 `Λ` 路径调用
  `_DM.local_W(ref, J, Λ^{-1})`（`pf_rt_tri.py:181-192`），参考 Gram `Pk` 是
  精确有理构造再转浮点（`probe/energy/divmatch-rt/probe.py:239-285`）；
  变量 `Λ` 路径在参考三角形求积点上计算
  `M = J^T Λ^{-1} J` 并累加 `(w/detJ) Vqa M Vqa^T`
  （`pf_rt_tri.py:193-202`）。参考求积规则 `_ref_rule` 取
  `triangle_rule(max(10, 2r+6))`（`pf_rt_tri.py:160-162`）。
- 能量为

  ```text
  E(q) = 1/2 Σ_K q_K^T W_K q_K,
  W_K SPD (for uniformly elliptic Λ),
  ```

  对 `r=1,2` 的既有谱/可解性 E1 诊断见 `probe/energy/pf-rt-tri/report.md` 与
  `research/energy/candidates/pf-rt-tri/README.md`；`W_K` 的 SPD 来自
  `φ_i` 线性无关、`Λ^{-1}` 一致 SPD 的 Gram 正定性，不含自由调优参数
  （spec 第 52-55、92-100 行）。注意：这不是 `face_flux = dE/dy` 的能量配对；
  物理通量是约束能量极小元，spec 第 71-75 行已明确声明。
- 重建：压力/通量误差与重建在参考三角形坐标上求值；`flux_l2_error` 中
  `qh = (J @ vhat)/detJ`（`pf_rt_tri.py:617`），说明其 Piola 约定。

#### 2.1.5 边界装配

- 边界数据在 `pf_rt_tri.py:272-297` 处理；对边界面的方向符号
  `eps = face["cells"][0][1]`（相对 canonical normal 的 ±1）：
  - **Dirichlet（弱）**：对自由面矩 RHS 加

    ```text
    G_D[gidx] += eps * (2i+1) ∫_0^1 g_D(x(t)) L_i(2t-1) dt,
    gidx = fid*(r+1)+i,  i=0,...,r.
    ```

    `(2i+1)` 来自 `[0,1]` 上 Legendre 正交归一化；边界通量矩仍是未知量。
  - **Neumann（本质）**：固定

    ```text
    q_σ^i = eps * |σ| ∫_0^1 g_N(x(t), n_out) L_i(2t-1) dt,
    ```

    其中 `n_out = eps * face["normal"]`；装入 `cN`
    （`pf_rt_tri.py:292-297`），并从自由变量中移除（`fixed_mask`）。
  - **mixed**：同一循环对各自 `side` 的 `kind` 应用 D/N 规则。
  - **pure Neumann**：`pf_rt_tri.py:310-329` 添加一个 Lagrange 乘子行/列，
    施加 `gvec·u = 0`，即 `∫_Ω u_h dx = 0`；三角形 `gvec` 为
    `detJ * ∫_ref χ_j dξ`。兼容条件 `∫_Ω f - ∫_{Γ_N} g_N = 0` 由数据假设
    （spec 第 88-90 行）。
- 共享面未知量是结构性的：同一 `(fid,i)` 在相邻两胞的面局部基中只出现一次，
  两胞的 `sign/eps` 相反，给出一致法向通量与反对称面平衡（spec 第 64-69 行；
  实现见 `pf_rt_tri.py:238-264`）。
- 压力质量矩阵：`Mq[j,k]=∫_ref χ_j χ_k`，每胞乘 `detJ`
  （`pf_rt_tri.py:649-662`）。

### 2.2 Tensor-product 四边形 `pf-rt-quad-v1`

文件：`py/fvm_research/adapters/pf_rt_quad.py`；spec：
`research/energy/candidates/pf-rt-quad/spec.md`；参考元仍来自
`probe/energy/divmatch-rt/probe.py`。

#### 2.2.1 参考元、基与压力空间

- `PFRTQuadAdapter._reference()`（`pf_rt_quad.py:100-103`）调用
  `_DM.build_reference("quad", r)`。参考单元格为 `[0,1]^2`。
- 单项式生成集（`probe/energy/divmatch-rt/probe.py:101-108`）：

  ```text
  RT_r(Q) = Q_{r+1,r} × Q_{r,r+1},
  dim RT_r(Q) = 2(r+1)(r+2);
  r=1: 12;  r=2: 24.
  ```

  其中 `Q_{a,b} = span{ξ^i η^j : 0<=i<=a, 0<=j<=b}`。
- 压力空间（`probe/energy/divmatch-rt/probe.py:131-137`；spec 第 42-45 行）：

  ```text
  Q_T = Q_{r,r},   dim = (r+1)^2;
  r=1: 4;  r=2: 9.
  ```

  `div RT_r(Q) = Q_{r,r}`：对 `u∈Q_{r+1,r}` 的 ξ 导数落入 `Q_{r,r}`，对
  `v∈Q_{r,r+1}` 的 η 导数落入 `Q_{r,r}`。**这里若误用总次数 `P_r`**
  （r=1 维数 3、r=2 维数 6）会错算压力自由度并破坏 div 匹配/复现
  （见 `research/energy/literature/notes/rt-divmatch.md:55-60` 的记录）。

#### 2.2.2 面/内部 DOF 与计数

- 面法向矩定义与三角形相同（spec 第 35-39 行；
  `probe/energy/divmatch-rt/probe.py:163-176`）：

  ```text
  q_σ^i = ∫_σ (q·n_σ) L_i(2t-1) ds,  i=0,...,r;
  每胞 4(r+1) 个面矩泛函.
  ```

  对 tensor RT_r 的每条边，法向迹在边参数上次数 `≤r`，故 `i=0..r` 的矩
  足以确定迹。实现中面 DOF 同样按 `fid*(r+1)+i` 共享
  （`pf_rt_quad.py:303-305, 326-331`）。
- 内部矩（参考构造 `probe/energy/divmatch-rt/probe.py:157-158`）：
  x 分量对 `ξ^a η^b`（`0<=a<=r-1, 0<=b<=r`）取矩，y 分量对
  `ξ^a η^b`（`0<=a<=r, 0<=b<=r-1`）取矩；总数 `2r(r+1)`。
  r=1 为 4，r=2 为 12。局部总 DOF 数 `2(r+1)(r+2)`。
- 全局计数（`pf_rt_quad.py:298-305, 457-470`）：

  ```text
  通量 DOF = (r+1) F + C · 2r(r+1)
  压力 DOF = C · (r+1)^2
  r=1: 通量 2F+4C,  压力 4C
  r=2: 通量 3F+12C, 压力 9C
  ```

- `_mesh_geom` 对每个单元要求 `len(cell)==4`（`pf_rt_quad.py:122-126`）；
  检查四个参考角点处 `det J>0`（`pf_rt_quad.py:128-146`），并核对每个面
  incidence sign（`pf_rt_quad.py:154-156`）。允许真正非仿射的双线性四边形，
  不进行对角三角化。

#### 2.2.3 双线性几何、Piola、W 与求积

- 双线性映射（`pf_rt_quad.py:128-146, 208-225`）：

  ```text
  F(ξ,η) = V0 + ξ a + η b + ξη c,
  a = V1-V0, b = V3-V0, c = V0-V1+V2-V3;
  J(ξ,η) = ∂F/∂(ξ,η),  det J 对 ξ/η 仿射.
  ```

  `_mesh_geom` 存 `a,b,c`、四角 `det_corners` 和 `is_affine`
  （`max|c|<=1e-14`）；`_geom_at` 返回 `F, J, det`。
- 通量使用 contravariant Piola（`pf_rt_quad.py:251-286`）：

  ```text
  φ(x) = J(ξ) ψ̂(ξ) / det J(ξ),
  W_K[i,j] = ∫_K (Λ^{-1} φ_j)·φ_i dx
           = ∫_[0,1]^2 (1/detJ) (J ψ̂_j)^T Λ^{-1}(F(ξ)) (J ψ̂_i) dξdη.
  ```

  非仿射四边形上 `detJ` 非常数，Piola 后的物理基可能是有理函数；被积函数
  `1/detJ` 使得 W 积分一般不是多项式精确。实现固定使用每方向
  `n=2r+8` 点 tensor Gauss–Legendre 规则（`pf_rt_quad.py:61-72, 78-87,
  105-108`），并把它视为 `r` 的固定函数，而非问题依赖的调优参数；
  其求积收敛性由既有 probe 以 E1 方式检查（spec 第 59-67、104-111 行）。
- 常数 `Λ` 快路径与变量 `Λ` 路径均在 `_local_W` 中
  （`pf_rt_quad.py:251-286`），并显式对称化 `0.5*(W+W.T)`。
- 局部 `div` 约束：`BT c = f_r`，其中 `B` 用同一 `ref["Cq"]`；物理约束仍由
  `∫_K (div q)χ dx = ∫_ref (div q̂)χ dξ` 变为参考积分。`div RT_r(Q)=Q_{r,r}`，
  所以局部 `rank div = (r+1)^2`（r=1/2 为 4/9）。载荷矩
  `f_r[K*nq+j] = ∫_ref f(F(ξ)) χ_j detJ dξ` 用同一 tensor 规则
  （`pf_rt_quad.py:351-353`）。
- 压力质量矩阵用 `χ_ref^T (w * det) χ_ref` 逐胞累加
  （`pf_rt_quad.py:774-787`）；纯 Neumann gauge 向量同样按
  `∫_ref χ_j detJ` 计算（`pf_rt_quad.py:394-410`）。

**关于 spec 的物理多项式包含陈述**：`pf-rt-quad/spec.md:126-135` 声称
“任意总次数 `<=r` 的物理多项式向量场都在 Piola `RT_r` 中，任意总次数
`<=r` 的物理标量都在 `Q_r` 中”。结论正确。精确理由是：对
`q(x)=Q(F(ξ))`（`Q` 总次数 `<=r`），`Q(F(ξ))` 的总次数 `<=r`；又
`q̂ = (detJ) J^{-1} q(F) = adj(J) q(F)`，而 `adj(J)` 第一行元素仅含 ξ、
次数 `<=1`（第二行仅含 η、次数 `<=1`），所以第一分量 bidegree 落入
`(r+1,r)`，第二分量落入 `(r,r+1)`，即 `RT_r(Q)`。spec 的括注
“composition ... bidegree ≤(r,r)”单独看不完整，但结论成立；审计中不要把
该陈述误读成“任意 bidegree ≤(r,r) 多项式都在”。

#### 2.2.4 边界装配

`pf_rt_quad.py:355-381` 的结构与三角形完全同形：

- Dirichlet 弱项：`eps*(2i+1)∫ g_D L_i dt`；
- Neumann 本质：固定 `eps*|σ|∫ g_N L_i dt`，`n_out=eps*face["normal"]`；
- mixed：按 side 分别应用；
- pure Neumann：`gvec_{K,j}=∫_ref χ_j detJ dξ` 的零均值 gauge
  （`pf_rt_quad.py:394-410`），兼容条件同 spec 第 99-102 行。

### 2.3 维数总表：标量 `P_r` / 标量 `Q_{r,r}` / 向量 `RT_r` 不可混用

| r | `dim P_r`（总次数标量，三角形/adapter压力） | `dim Q_{r,r}`（双次数标量，quad压力） | `dim V_r=(P_r)^2+xH_r`（多项式向量，三角形 RT） | `dim RT_r(Q)`（tensor 向量，quad RT） |
|---:|---:|---:|---:|---:|
| 1 | 3 | 4 | 8 | 12 |
| 2 | 6 | 9 | 15 | 24 |
| 3 | 10 | 16 | 24 | 40 |

具体注意事项：

- `V_r` 在任意凸多边形上的维数都是 `(r+1)(r+3)`，与边数无关；`face moments
  n_e(r+1)` 是**泛函个数**，要与向量空间维数 `dim V_r` 比较，不能与标量
  `dim P_r` 比较。
- 阈值 `n_e <= r+3` 来自
  `n_e(r+1) <= dim V_r = (r+1)(r+3)`，是**面矩映射满射**的必要维数条件；
  与标量 `P_r` 的 `(r+1)(r+2)/2` 无关。
- 对 `pf-rt-quad`：压力是 `Q_{r,r}`（r=1/2：4/9），div 像秩也是 4/9；不是
  `P_r`（3/6）。通量是 tensor `RT_r(Q)`（12/24），不是 `V_r`（8/15）。
- 对 MFD：压力标量 `n_r=(r+1)(r+2)/2`，通量 DOF 为
  `n_e(r+2)+n_r-1`（每边次数 `<=r+1`）；这是另一个空间/DOF 布局，不能把
  `n_e(r+1)` 的 RT 多项式面矩计数代入 MFD 的 `face_dofs`（见 §5 第 5 条）。

### 2.4 Lean 形式化状态

当前 Lean 资产（`docs/theorem-tree.md`；文件已读）：

- `HOFVM/PFRTTri/KktAlgebra.lean`：
  - `QuadPosDef`（34-35）、`schur`（55-57）、`schur_quadPosDef`（79-115）、
    `schur_dotProduct_pos`（118-123）、`kktMap_eq_zero_iff`
    （132-165）、`kktMap_injective`（168-178）。
  - 内容是抽象有限维代数：`W` 对称正定 + `B` 列满秩 ⇒ `A=B^T W^{-1}B`
    对称正定、KKT 映射单射/核零。`W` 正定与 `B` 单射是显式假设
    （`docs/assumption-ledger.md:88-102` 的 P0-W/P0-B），**尚未**由实际
    RT 几何/边界层 discharge；不是收敛根定理。
- `HOFVM/PFRTTri/ReferenceRT1.lean`：
  - `R2Poly = MvPolynomial (Fin 2) ℚ`、`VecPoly`（34-38）；
  - `basisRT1 : Fin 8 → VecPoly`（46-54），显式 8 个参考 `RT_1` 基函数；
  - `divRT1`（40-41）、`div_basisRT1`（108-120）、
    `div_surjective_on_P1`（124-166）：证明 `div RT_1` 对显式
    `a+bξ0+cξ1` 满射到 `P_1`。该文件不含积分/几何；且明确声明面/胞 DOF 矩阵、
    局部 `W` SPD 尚缺（文件头 24-27 行）。
- `HOFVM/PFRTTri/ReferenceRT1DOF.lean`：
  - `dofMatrix : Matrix (Fin 8) (Fin 8) ℚ`（36-46），8 行 = 3 面×2 面矩 +
    2 个内部 `∫q_x, ∫q_y`；
  - `dofLeftInverse`（49-59）、`dofLeftInverse_mul`（62-66）、
    `dofMatrix_mulVec_injective`（68-73）、`dofMatrix_isUnit`（76-77）。
  - 精确证明了该 8×8 矩阵可逆/单射；但文件头 24-27 行明确说“符号积分公式
    到矩阵项的具体链接”仍是子义务。我们独立用精确有理计算核对了
    `basisRT1` 与面/内部矩：在列顺序
    `[0,2,1,3,5,4,6,7]` 并把第 7、8 列（`1/3 xH_1` 缩放）乘以 `1/3` 后，
    独立矩阵与 `dofMatrix` 逐项完全一致
    （`exact_rank_results.json` 的 `lean_rt1_dof_matrix_check.exact_match=true`）。
    这说明矩阵数值本身与基/定义一致，但**不改变** Lean 中该链接尚未形式化的事实。
- **尚不存在的 Lean 内容**：
  - 四边形 tensor `RT_r(Q)`、`Q_{r,r}` 压力空间；
  - 一般凸多边形 `V_r`、面矩映射的秩/核/余核定理；
  - Piola 映射、物理面矩保持、`B` 的列满秩/几何层；
  - 局部 `W` SPD 的具体证明；
  - 任何具体格式的根收敛/误差定理（`docs/theorem-tree.md` 明确说明当前最高层
    只是抽象模板）。
- **文档小不一致**：`docs/theorem-tree.md:12,30` 写“`HOFVM/` 16 模块”/
  “以下 16 个模块”，但 `HOFVM.lean` 实际导入 **19** 个模块（16 个基础模块 +
  3 个 `PFRTTri` 模块；`HOFVM.lean` 第 1-19 行）。建议把计数/措辞更新为 19，
  或在文字中区分基础 16 + PFRT 3；不影响数学内容。

---

## 3. 本审计使用的精确秩定义

设 `K` 为顶点按逆时针排列的严格凸直线边多边形，`n_e` 条边，边 `e` 的单位
外法向 `n_e`。对 `r >= 1`：

1. **多项式 RT 空间**：

   ```text
   V_r(K) = (P_r(K))^2 + x H_r(K),
   dim V_r(K) = (r+1)(r+3),
   div V_r(K) = P_r(K),  dim P_r(K) = (r+1)(r+2)/2.
   ```

   其中 `H_r` 是 r 次齐次多项式空间（2D 维数 `r+1`）。`r=0` 时
   `div V_0=0`，不满足 `div V_r=P_r`，本文不涉及 r=0。

2. **边界法向矩映射（boundary normal-moment map）**：

   ```text
   F_r : V_r(K) → R^{m},   m = n_e(r+1),
   (F_r(q))_{e,i} = ∫_e (q·n_e) L_i(2t-1) ds,  i=0,...,r.
   ```

   因为 `q = p + x h`（`p∈(P_r)^2`, `h∈H_r`），在直线边 `e` 上
   `x·n_e` 是常数，`h|_e` 是次数 `≤r` 的多项式，`p·n_e` 次数 `≤r`，故
   `q·n_e|_e ∈ P_r(e)`。因此 `i=0,...,r` 的 Legendre 矩是 `P_r(e)^*` 的一组
   基，和“边界法向迹 map `q ↦ (q·n_e)_e` 的秩”一致。我们另外用每条边
   `r+1` 个不同 `t` 点的法向迹评价矩阵（`rank_normal_trace_eval`）核对，
   所有命名情形两者相等。

3. **四个必须分开的量**：

   | 记号 | 定义 | 含义 |
   |---|---|---|
   | `rank F_r` | 上述 map 的秩 | 可独立指定的面矩/trace 维数 |
   | `dim ker F_r` | `dim V_r - rank F_r` | 面矩核维数（局部内部通量自由度） |
   | `dim coker F_r` | `m - rank F_r` | 面矩目标的余核维数（冗余/不可实现面矩约束） |
   | `rank D_r` | `D_r: V_r → P_r`, `q↦div q` 的秩 | 局部散度像维数 |

   另一个独立概念是 **完整局部 DOF unisolvence**：给定一组局部泛函
   `{ℓ_1,...,ℓ_N}`（例如面矩 + 内部矩），若 `N = dim V_r` 且
   `rank(ℓ: V_r→R^N) = dim V_r`，则这组 DOF 是方阵 unisolvent
   （局部双射，唯一决定 q）。若 `N>dim V_r` 且 `rank=dim V_r`，泛函能唯一
   决定 q 但冗余；若 `N<dim V_r` 且 `rank=N`，则泛函独立但不完备（需补
   `dimV_r - N` 个泛函）。**“rank F_r = dim V_r”不自动等于“面矩是合法的
   方阵 DOF 集”**：还要看 `m` 是否等于 `dim V_r`；若 `m>dimV_r`，面矩集
   是过完备的，`ker=0` 但 `coker>0`。

4. **如何计算 E0 秩**：脚本用精确有理数对凸多边形做扇形三角化，对
   `x^a y^b` 在参考三角形上使用
   `∫_Tref ξ^i η^j dξdη = i! j! / (i+j+2)!`；边矩用未归一化法向
   `(dy,-dx)` 乘 `dt`（等价于单位法向乘 `ds`）和 Legendre 多项式
   `L_i(2t-1)`；所有矩阵在 `Fraction` 上做精确 Gaussian 消元求秩。无浮点、
   无随机数值判定。脚本对每个命名情形保存原始精确矩阵到 JSON。

---

## 4. 独立精确秩结果

### 4.1 既有 probe 的五个多边形（r=1,2,3）

下表由独立脚本 `exact_rank_results.json` 的 `named_polygon_tests` 生成
（不是抄写 `probe/.../results.json`；脚本还逐项比较了既有 15 行，`matches`
全为 true）。`F_r` 为面矩映射；`coker = m-rankF`，`ker = dimV-rankF`。

| 多边形（probe 名 / 本文名） | r | n_e | dim V_r | 面矩 m | rank F_r | dim ker | dim coker | rank div |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 三角形（triangle_unit） | 1 | 3 | 8 | 6 | 6 | 2 | 0 | 3 |
| 三角形 | 2 | 3 | 15 | 9 | 9 | 6 | 0 | 6 |
| 三角形 | 3 | 3 | 24 | 12 | 12 | 12 | 0 | 10 |
| 平行四边形（square_unit） | 1 | 4 | 8 | 8 | 8 | 0 | 0 | 3 |
| 平行四边形 | 2 | 4 | 15 | 12 | 12 | 3 | 0 | 6 |
| 平行四边形 | 3 | 4 | 24 | 16 | 16 | 8 | 0 | 10 |
| 非平行四边形凸四边形 | 1 | 4 | 8 | 8 | 8 | 0 | 0 | 3 |
| 非平行四边形凸四边形 | 2 | 4 | 15 | 12 | 12 | 3 | 0 | 6 |
| 非平行四边形凸四边形 | 3 | 4 | 24 | 16 | 16 | 8 | 0 | 10 |
| 凸五边形 | 1 | 5 | 8 | 10 | **8** | 0 | **2** | 3 |
| 凸五边形 | 2 | 5 | 15 | 15 | **15** | 0 | **0** | 6 |
| 凸五边形 | 3 | 5 | 24 | 20 | 20 | 4 | 0 | 10 |
| 凸六边形 | 1 | 6 | 8 | 12 | **8** | 0 | **4** | 3 |
| 凸六边形 | 2 | 6 | 15 | 18 | **15** | 0 | **3** | 6 |
| 凸六边形 | 3 | 6 | 24 | 24 | 24 | 0 | 0 | 10 |

对照检查：

- `dim V_r`、面矩数、`rank F_r`、`rank div` 与既有
  `probe/energy/pf-rt-polygon/results.json` 的
  `polynomial_rt_space_tests` 15 行完全一致（`probe_cross_check` 全 true）。
- 既有 probe 的 `interior_capacity_dimV_minus_face` 在五边形 r=1 为 `-2`、
  六边形 r=1 为 `-4`、六边形 r=2 为 `-3`，但真正的 `dim ker F_r` 都为 0；
  负值只是 `dim V_r - #面矩泛函`，不是核维数（§5 第 2 条）。
- 所有情形 `rank div = dim P_r`（r=1/2/3: 3/6/10）。

### 4.2 坐标、对称性、几何是否影响秩

**命名额外多边形（r=1,2,3）**：脚本还测试了

- `triangle_skew = [(0,0),(3,0),(1,2)]`；
- `parallelogram_skew = [(0,0),(2,0),(3,1),(1,1)]`；
- `quad_nonparallelogram_2 = [(0,0),(3,0),(4,2),(1,3)]`；
- `pentagon_symmetric = [(0,0),(4,0),(5,2),(2,4),(-1,2)]`（关于 x=2 对称）；
- `pentagon_irregular = [(0,0),(5,0),(6,2),(2,5),(-1,1)]`；
- `hexagon_symmetric = [(0,0),(4,0),(5,2),(4,4),(0,4),(-1,2)]`（关于 x=2 对称）；
- `hexagon_irregular = [(0,0),(5,0),(6,1),(4,4),(2,5),(-1,2)]`。

结果（完整数据在 `named_polygon_tests`）：所有 r=1,2,3 的秩只依赖 `n_e` 与 `r`，
与同 `n_e` 的基准行完全相同；也就是对上述严格凸有理多边形，
`rank F_r = min(dimV_r, n_e(r+1))`，`rank div = dim P_r`。**坐标缩放/仿射
变形、对称/不规则、非平行四边形性在测试范围内均未改变秩。**

**确定性随机严格凸有理多边形扫描**（`random_convex_sweep_summary`）：
用整数点随机凸包（排除共线点），n_e=3:2 个，n_e=4..7:各 4 个，
r=1,2 共 36 个 (polygon,r) 情形。全部满足
`rank F_r = min(dimV_r, n_e(r+1))`，无例外（`all_rank_equals_expected=true`）。
因此在该测试范围内，几何坐标/对称性不影响秩；但这是一个 **E0 有限测试观察**，
不是对所有严格凸多边形的定理。

**退化例子（说明严格凸假设不可省）**：
`triangle_edge_split = [(0,0),(1,0),(2,0),(0,1)]` 是一个边被共线顶点切成两段的
弱凸三角形，**不是严格凸**。精确结果：

| 例子 | r | n_e | dim V_r | 面矩 m | rank F_r | dim ker | dim coker |
|---|---:|---:|---:|---:|---:|---:|---:|
| triangle_edge_split | 1 | 4 | 8 | 8 | **6** | 2 | 2 |
| triangle_edge_split | 2 | 4 | 15 | 12 | **9** | 6 | 3 |

它表面上满足 `n_e <= r+3`（r=1 时 4≤4；r=2 时 4≤5），却出现
`rank F_r < min(dimV_r,m)`。原因是两条共线子边上的法向迹属于同一个
`P_r(line)`，面矩泛函相互依赖。结论：**`n_e <= r+3` 只是维数必要条件；
非退化/严格凸（无连续共线顶点、无重复点、正面积）是秩满的额外几何前提。**
既有报告和 probe 的“在测试多边形上满秩”应被理解为严格凸测试族上的观察，
不能直接推广到带共线顶点的弱凸多边形。

### 4.3 现有 adapter 参考空间的精确 DOF/散度检查

脚本独立重建了参考三角形和参考正方形的基与内部矩（不导入 adapter）：

| 参考空间 | r | dim 通量 | dim 压力 | 面矩数 | 内部矩数 | rank F | rank 全部 DOF | rank div |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 三角形 `V_r`（压力 P_r） | 1 | 8 | 3 | 6 | 2 | 6 | **8**（方阵） | 3 |
| 三角形 `V_r`（压力 P_r） | 2 | 15 | 6 | 9 | 6 | 9 | **15**（方阵） | 6 |
| tensor 四边形 `RT_r(Q)`（压力 Q_{r,r}） | 1 | 12 | 4 | 8 | 4 | 8 | **12**（方阵） | 4 |
| tensor 四边形 `RT_r(Q)`（压力 Q_{r,r}） | 2 | 24 | 9 | 12 | 12 | 12 | **24**（方阵） | 9 |

（脚本也算了 r=3：三角形 dim24/面12/内部12/rankDOF24/rankDiv10；tensor
四边形 dim40/面16/内部24/rankDOF40/rankDiv16，全部满秩。adapter 代码只允许
r=1,2，见 `pf_rt_tri.py:54-56`、`pf_rt_quad.py:81-83`。）

说明：

- 对三角形参考元，面矩 + 内部矩恰好是 `dim V_r` 个，矩阵满秩；这与
  `ReferenceRT1DOF.lean` 的 8×8 矩阵在 r=1 的精确检查一致（§2.4）。
- 对 tensor 四边形，面矩 + 内部矩也是方阵满秩；内部矩数 `2r(r+1)` 与
  `pf_rt_quad.py` 的 `ni` 一致。这里**不是** polygon probe 的 `V_r` 四边形
  行（见 §2.3 的跨空间警告）。
- `rank div` 与压力空间维数一致：三角形 P_r 的 3/6；四边形 Q_{r,r} 的 4/9。

对一般多边形 `V_r`，若直接沿用三角形的标准内部矩
`I_tri`（两个分量对 `P_{r-1}` 取矩，数量 `r(r+1)`），再把面矩与 `I_tri` 合并检查
（`named_polygon_tests[*].combined_standard_interior`）：

| 多边形/空间 | r | 面矩行 | 内部矩行 | 总行数 | dim V_r | 合并 rank | 方阵? |
|---|---:|---:|---:|---:|---:|---:|---|
| 三角形 | 1 | 6 | 2 | 8 | 8 | 8 | 是 |
| 三角形 | 2 | 9 | 6 | 15 | 15 | 15 | 是 |
| 正方形 `V_r` | 1 | 8 | 2 | 10 | 8 | 8 | 否（冗余 2） |
| 正方形 `V_r` | 2 | 12 | 6 | 18 | 15 | 15 | 否（冗余 3） |
| 五边形 `V_r` | 1 | 10 | 2 | 12 | 8 | 8 | 否（冗余 4） |
| 五边形 `V_r` | 2 | 15 | 6 | 21 | 15 | 15 | 否（冗余 6） |
| 六边形 `V_r` | 1 | 12 | 2 | 14 | 8 | 8 | 否（冗余 6） |
| 六边形 `V_r` | 2 | 18 | 6 | 24 | 15 | 15 | 否（冗余 9） |

合并矩阵 rank 均等于 `dim V_r`，说明这些泛函合起来能唯一决定 `q`；但行数多于
`dim V_r`，不是方阵 DOF 集。**三角形标准内部矩的数量不能自动搬到一般多边形**：
只有 n_e=3 时才有 `m+r(r+1)=dimV`；对 n_e=4, r=1 甚至不需要内部矩，
对 n_e=5/6 面矩已过多。一般多边形若要用方阵局部 DOF 集，必须按
`dimV-rankF` 精确选取补充泛函（`n_e<r+3` 时），或减少面矩数/改换空间
（`n_e>r+3` 时）。

### 4.4 秩的一般模式与“五边形 P2、kernel=0”的含义

在本次测试的所有严格凸有理多边形上，精确结果为：

```text
m = n_e(r+1),  dimV = (r+1)(r+3)
rank F_r = min(dimV, m)
dim ker F_r = max(dimV - m, 0)
dim coker F_r = max(m - dimV, 0)
rank D_r = dim P_r = (r+1)(r+2)/2     (r >= 1)
```

分三种情形：

1. **`n_e < r+3`**：`m<dimV`，面矩泛函独立（`rank F=m`），
   `dim ker = dimV-m = (r+1)(r+3-n_e) > 0`。这些核函数是面矩看不到的
   内部通量模态；要形成方阵 unisolvent 局部 DOF 集，需要再补
   `dimV-m` 个独立内部泛函。例子：三角形 r=1 需补 2 个（正好
   `r(r+1)`），r=2 需补 6 个；四边形 `V_2` 需补 3 个。**注意：三角形标准
   内部矩个数 `r(r+1)` 只对 n_e=3 恰好；对四边形 `V_2` 补 6 个会冗余
   （多出 3 个），对五边形/六边形更会冗余。**
2. **`n_e = r+3`**：`m=dimV`，`F_r` 是方阵；测试中满秩，故
   `ker=coker=0`，**面矩 alone 是方阵 unisolvent DOF 集**。例子：
   五边形 r=2（15=15）、六边形 r=3（24=24）、四边形 `V_1`（8=8）。
3. **`n_e > r+3`**：`m>dimV`，`F_r` 的核为 0（`rank F=dimV`，
   即面矩能唯一决定 q），但 `coker=m-dimV=(r+1)(n_e-r-3)>0`：
   面矩泛函存在线性关系，不能独立指定全部 `m` 个面矩。例子：
   五边形 r=1（ker0, coker2）；六边形 r=1（ker0, coker4）；
   六边形 r=2（ker0, coker3）。

**五边形 r=2、`dim ker F_2=0` 的精确含义**：

- `V_2` 维数 15，面矩数 15，`rank F_2=15`，故
  `F_2 : V_2 → R^{15}` 是双射（核 0、余核 0）。任意 15 个面矩数据都有唯一
  `q∈V_2` 实现；`q` 完全由边界法向矩决定，**不存在非零局部 bubble 通量**
  （内部核维数 0）。
- 因此按“面矩 alone”的局部 DOF 集，它是 unisolvent 的；但**没有内部通量
  DOF**。这不是“五边形 r=2 局部秩失败”，而是恰好落在
  `n_e=r+3` 的边界上：全部自由度在边界上，局部空间对内部 bubble 的
  承载为 0。
- 与五边形 r=1 对比：r=1 也有 `ker=0`，但 `m=10 > dimV=8`，所以
  `coker=2`：10 个面矩中有 2 个线性关系，不能任意指定。可见“kernel=0”
  本身既不区分“方阵 unisolvent”（r=2）也不区分“过完备面矩集”（r=1）；
  必须同时报告 `rank F`、`ker`、`coker` 和 `m` 与 `dimV` 的关系。
- 这仍只是局部代数事实：不推出 `pf-rt-*` 类格式的全局 inf–sup、稳定性、
  逼近阶或边界/gauge 可解性；也不构成把五边形 r=2 当作收敛格式的证明。

### 4.5 `rank div` 的独立性与标量/向量维度核对

- `rank D_r = dim P_r` 对 `r>=1` 是**精确代数事实**（§2.1.3 的
  `P_r = P_{r-1} ⊕ H_r` 论证），不依赖多边形几何；脚本在所有测试多边形
  上复算得到 r=1/2/3 分别为 3/6/10，与 `dim P_r` 一致。这正是为什么
  既有报告的所有测试都出现“rank div 满射”，障碍只在面矩像/coker。
- 对 tensor 四边形，`rank div = dim Q_{r,r} = (r+1)^2`（r=1/2 为 4/9）；
  这是**另一个压力空间**。若把 §4.1 表中 `V_r` 的 `rank div=3/6` 直接
  套到 `pf-rt-quad` 上，会错算 1-3 个自由度；反之亦然。

---

## 5. 不一致与需要修正的表述

以下按严重程度排列；均已给出文件/行号与本文的精确对照。

1. **“单射/满射”用反（数学表述错误）**：
   `research/lean/polygon-feasibility-audit-2026-12-16.md:129-132` 写
   “面矩映射 `V_r(K) -> R^{n_e(r+1)}` 要单射/满秩必须有
   `dim V_r >= n_e(r+1)`”。这是把条件用反了：
   - 对线性映射 `F: V→R^m`，**单射**需要 `dim V <= m`（核为 0 时
     `rank=dim V<=m`）；`dim V >= m` 是**满射**/满行秩的必要条件。
   - 五边形 r=1 是直接反例：`dimV=8 < m=10`，但 `rank F=8=dimV`，故
     `ker=0`（单射确实成立）；失败的是 `F` 不满射（`coker=2`），不是
     “单射失败”。
   - 建议改写成：“面矩映射要**满射**（能独立指定全部面矩）必须
     `dim V_r >= n_e(r+1)`，即 `n_e<=r+3`；其核维数为
     `max(dimV-m,0)`。”
2. **probe 字段名/布尔语义把“面矩满射”误叫“unisolvent”**：
   `probe/energy/pf-rt-polygon/probe.py:159-165`：
   - `interior_capacity_dimV_minus_face = len(vecs) - face_rows` 不是
     “内部核维数”，尤其为负时（五边形/六边形）它只是
      `dimV - 面矩泛函数`；应另存 `dim_ker_face = dimV - rank_F`。
   - `face_unisolvent = (rank_F == face_rows)` 实际是
     **`F` 满射/满行秩**，不是标准局部 DOF unisolvence；应拆成
     `face_surjective`（`rankF==m`）、`face_injective`（`rankF==dimV`）与
     `face_only_square_unisolvent`（`m==dimV and rankF==dimV`）。
   - `face_obstruction = (rank_F < face_rows)` 是“不满射/有 coker”，不是
     “存在非零核”或“局部空间一定不 unisolvent”；五边形 r=1 的
     `face_obstruction=True` 同时 `ker=0`。
   建议在 `results.json`/报告表补 `dim_ker`、`dim_coker` 两列（本文 §4.1
   已给出精确值）；同时把五边形 r=1 的“障碍是 8<10”明确写成
   “`rankF=8 < m=10`，coker=2；ker=0”。
3. **四边形行的空间归属容易误读**：
   `probe/energy/pf-rt-polygon/report.md:36-50` 的“平行四边形/非平行四边形
   四边形”行，计算的是 **多项式 `V_r=(P_r)^2+xH_r`**（r=1/2 为 8/15），
   不是 `pf_rt_quad.py` 的 tensor `RT_r(Q)=Q_{r+1,r}×Q_{r,r+1}`
   （12/24），也不是其压力 `Q_{r,r}`（4/9）。因此：
   - 不能用“probe 四边形 r=1 dimV=8, rank8, 无容量障碍”来证明
     `pf-rt-quad` 的局部 unisolvence/DOF 计数；`pf-rt-quad` 有自己的
     4(r+1) 面矩 + 2r(r+1) 内部矩（本文 §4.3 已独立验证方阵满秩）。
   - 反之，也不能把 `pf-rt-quad` 的 12/24、`Q_{r,r}` 的 4/9 代入
     `n_e<=r+3` 的 `V_r` 容量表。
   - 建议在报告/结果中把 `V_r` 表明确标为“total-degree polynomial RT on
     polygon”，并另立 `tensor RT(Q)`/`Q_{r,r}` 表；在提“adapter 拒绝四边形”
     时注明这里指 `pf-rt-tri` 的 arity gate，`pf-rt-quad` 已支持四边形但
     使用的是 tensor 空间。
4. **`mfd_dof_counts` 的 `face_dofs_minus_dim_Vr` 字段计算/命名不一致**：
   `probe/energy/pf-rt-polygon/probe.py:444-452` 中
   `face_dofs = n_edges*(r+2)`（MFD 面 DOF，正确），但同一项的
   `face_dofs_minus_dim_Vr` 却用
   `n_edges*(r+1) - (r+1)*(r+3)` 计算。对五边形 r=1，`face_dofs=15`，而该
   字段给出 `10-8=2`；若真表示“MFD face_dofs - dim V_r”，应为
   `15-8=7`（差 n_e）。它实际上是“RT 多项式 V_r 的面矩数 - dim V_r”，
   放在 MFD 计数记录里会误导。建议删去/改名为
   `Vr_face_moments_minus_dim_Vr`，或改用 `face_dofs - dim_Vr` 并重新核对
   所有值。
5. **标量/向量维数与跨空间比较**：
   - `dim P_r`、`dim Q_{r,r}`、`dim V_r`、`dim RT_r(Q)` 的数值不同（§2.3）；
     不能把 `n_e(r+1)` 与 `dim P_r` 比较，也不能把 MFD 的
     `n_r=(r+1)(r+2)/2` 与 `dim V_r` 比较。`n_e<=r+3` 只来自
     `n_e(r+1) <= (r+1)(r+3)`。
   - `pf-rt-quad` 的压力/div 像维数是 `(r+1)^2`（4/9），不是 `P_r` 的
     3/6；三角形 `pf-rt-tri` 的 3/6 才是 `P_r`。任何把二者混写的表格/断言
     都需改正。
   - MFD 的每边法向矩次数是 `<=r+1`（r+2 个/边），`dim X_E=n_e(r+2)+n_r-1`；
     不要与 `V_r` 的每边 r+1 个（次数 `<=r`）混用（文献依据：
     `research/energy/literature/notes/mfd.md:33-39, 87-92`；既有 probe
     的 MFD 计数 `probe/energy/pf-rt-polygon/probe.py:438-453`）。
6. **严格凸/非退化前提需要显式写明**：
   `probe/energy/pf-rt-polygon/report.md:52-55` 和
   `research/lean/polygon-feasibility-audit-2026-12-16.md:18-24, 269-278`
   的“精确秩实验确认 `n_e<=r+3` 时满秩”是**对测试的严格凸有理多边形**的
   E0 观察。本文 §4.2 的 `triangle_edge_split`（共线顶点）在 r=1 时
   `n_e=4` 满足 `n_e<=r+3` 却有 `rank F=6<8`（ker=2,coker=2）；
   r=2 时 `rank F=9<12`。因此：
   - 应写明测试族假设：严格凸、无连续共线顶点、无重复顶点、正面积；
   - 不要把“测试满足条件的多边形都满秩”写成对所有凸多边形的普遍定理；
   - 即使严格凸，`n_e<=r+3` 的充分性（面矩泛函独立）在本文中也只是
     测试范围内确认，未给出一般证明。
7. **Lean 文档模块计数陈旧（小问题）**：
   `docs/theorem-tree.md:12,30` 写 `HOFVM/` 16 模块 / “以下 16 个模块”，
   但 `HOFVM.lean` 实际导入 19 个模块（16 基础 + 3 个 `PFRTTri` 模块）。
   建议改为 19 或分列“基础 16 + PFRT 3”；不影响任何定理。
8. **Lean DOF 矩阵的“链接”仍是未闭义务（状态说明，不是矩阵数值错误）**：
   `HOFVM/PFRTTri/ReferenceRT1DOF.lean:24-27` 明确声明积分公式到矩阵项的
   链接尚待补。本文独立精确计算核对后确认 `dofMatrix` 与
   `basisRT1` + 面/内部矩定义在列置换/缩放后逐项一致
   （`lean_rt1_dof_matrix_check.exact_match=true`）；这说明矩阵本身没有
   数值错误，但 Lean 中“从积分定义推导出该矩阵”的形式化链接仍需完成，
   且局部 `W` SPD 仍完全未证。`KktAlgebra.lean` 的 `P0-W`/`P0-B` 仍是
   假设（`docs/assumption-ledger.md:88-102`）。
9. **`pf-rt-quad` 的包含性论证措辞可更精确（非错误）**：
   `pf-rt-quad/spec.md:126-135` 的结论正确，但理由若只写
   “composition has bidegree ≤(r,r)”不足以单独推出 `RT_r(Q)` 的
   bidegree 分配到 `Q_{r+1,r}×Q_{r,r+1}`；应补上 `adj(J)` 的行 bidegree
   结构（见 §2.2.3）。这不是结论错误，但审计/形式化时应使用精确论证，
   否则 Lean 中可能在“包含性”一步卡住。

---

## 6. 对后续文件（02–06）的最小交接点

（以下为审计结论，不修改任何文件。）

- 在 02/03 中若讨论多边形候选，先明确使用哪个局部空间：
  1. total-degree `V_r=(P_r)^2+xH_r`（容量 `n_e<=r+3`，表 §4.1）；
  2. tensor `RT_r(Q)`（仅四边形，比较 `pf-rt-quad`）；
  3. MFD DOF 空间 `X_E`（`n_e(r+2)+n_r-1`，压力 `P_r`，有自由 `μ_E`）。
  不要把三者统称“RT_r”而共用维数/面矩数。
- 任何新多边形局部空间必须列出四个量：`rank F`、`dim ker F`、
  方阵/补齐 unisolvence、`rank div`；同时报告 `dim V` 与面矩泛函数
  `m`，不要只写“满秩/不满秩”。
- 05 的验证脚本应复用/对照
  `research/energy/compatible-flux-spaces/01_artifacts/exact_rank_audit.py`
  的精确有理方法；若改坐标/符号，保留严格凸非退化检查。
- 06 的 Lean 计划优先补：
  (a) 参考 `RT_1` 积分→`dofMatrix` 的链接；
  (b) 局部 `W` SPD；
  (c) `B`（含边界/gauge 处理）的列满秩；
  (d) tensor `RT_r(Q)`/`Q_{r,r}` 与一般多边形 `V_r` 的定义分离；
  (e) 面矩映射的秩/核/余核定理与严格凸假设。
- 若推进 MFD，`μ_E` 规则（例如 `μ_E=tr(M_0)`）必须先作为**新的锁定
  规则**写入 spec，并证明网格无关谱界；不能把“MFD 无参数”当作文献事实。
  既有 probe 的 E0 证据（`μ=tr(M_0)` 与 `μ=2tr(M_0)` 都 SPD、都满足
  `M N=R`、矩阵不同）见 `probe/energy/pf-rt-polygon/results.json` 的
  `mfd_local_exact_r1`；本文不重复其 MFD 构造，只把它作为固定输入。

---

## 附录 A：可复现的精确矩阵示例

### A.1 五边形 r=1 的面法向矩矩阵

多边形 `pentagon_probe = [(0,0),(2,0),(3,1),(1,3),(0,2)]`，基按
`(P_r)^2+xH_r` 的生成顺序（x 分量 3 个、y 分量 3 个、xH_1 两个）。
行按五条边依次 `(x 分量第 0、1 个 Legendre 矩)` 排列；矩阵为 10×8，
精确秩 8（E0）。脚本输出中键为 `pentagon_probe_r1.face_moments`：

```text
[0, 0, 0, -2, 0, -2, 0, 0],
[0, 0, 0, 0, 0, -2/3, 0, 0],
[1, 1/2, 5/2, -1, -1/2, -5/2, 1, 5],
[0, 1/6, 1/6, 0, -1/6, -1/6, 1/3, 1/3],
[2, 4, 4, 2, 4, 4, 16, 16],
[0, 2/3, -2/3, 0, 2/3, -2/3, 8/3, -8/3],
[-1, -5/2, -1/2, 1, 5/2, 1/2, 5, 1],
[0, 1/6, 1/6, 0, -1/6, -1/6, -1/3, -1/3],
[-2, -2, 0, 0, 0, 0, 0, 0],
[0, 2/3, 0, 0, 0, 0, 0, 0],
```

行数与行空间的关系：10 行、8 列、秩 8；因此 `coker = 10-8 = 2`、
`ker = 8-8 = 0`。五边形 r=2（15×15）、六边形 r=1/2，以及全部命名/随机
多边形和两个参考单元的精确矩阵都在
`01_artifacts/exact_rank_results.json` 的 `matrices_reproduced_exactly` 中，
可用脚本一键重算。

### A.2 脚本与产物

- `research/energy/compatible-flux-spaces/01_artifacts/exact_rank_audit.py`：
  独立精确脚本（仅标准库，`Fraction` 精确消元）。
- `research/energy/compatible-flux-spaces/01_artifacts/exact_rank_results.json`：
  全部精确秩、核/余核、几何、随机扫描、参考空间、既有 probe 对比、
  Lean `dofMatrix` 对比、全部精确矩阵。

证据分级汇总：本文新增的秩/核/余核/DOF 检查、退化例子、与既有 probe
及 Lean 矩阵的逐项比较均为 **E0**；未新增 E1；MFD 的 `μ` 自由性与
“Neumann/mixed 不在 MFD 论文中”等仅引用既有文献笔记/固定 probe 的
**literature** 陈述；§6 的下一步与规则锁定均为 **design**。
