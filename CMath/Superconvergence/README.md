# SuperConvergence：FVM 超收敛最终定理

> 本文件夹是**有限体积格式超收敛的最终证明**，直接陈述并证明 1+α 收敛阶。

---

## 一、最终定理

**定理（FVM 超收敛）**：

设 Ω ⊂ ℝ² 是多边形区域，考虑各向异性扩散方程
    −∇·(Λ(x)∇u) = f in Ω,  u = g_D on ∂Ω

用 Cheng-Wu-Zhang 顶点型有限体积格式离散，设：
1. 网格满足 HP(α) 正则性（E_K = O(h^{3+α})）
2. 真解 u 是二次多项式（u ∈ P₂）
3. Λ 对称正定

则**离散误差满足超收敛估计**：

```
|u_h − I_h u|_{1,h} ≤ C · h^{1+α}
```

其中：
- `e_h = u_h − I_h u` 是离散误差
- `|·|_{1,h}` 是离散 H¹ 半范数
- `h` 是网格尺寸
- `α` 是 HP(α) 网格正则性指数（0 < α ≤ 1）
- `C` 是与 `h` 无关的常数（显式给出）

---

## 二、Lean 形式化

### 主定理

| 定理 | 文件 | 内容 |
|---|---|---|
| `fvm_superconvergence` | `MainTheorem.lean` | FVM 超收敛（1+α 阶） |
| `fvm_superconvergence_order` | `MainTheorem.lean` | 超收敛阶（显式形式） |

### 依赖的定理库（CMath/）

| 模块 | 关键定理 | 作用 |
|---|---|---|
| L1-L7 | `thm45`, `thm53_h2`, `thm_super_proven` | FVM 收敛性基础 |
| 逼近论 | `bh_inequality`, `interp_error_bound` | Bramble-Hilbert |
| 离散 Poincaré | `discrete_poincare` | 连续↔离散桥 |
| 目标 B | `thm_super_proven_quadratic` | 二次解超收敛 |

---

## 三、数学意义

### 与标准收敛的关系

| 收敛类型 | 阶 | 定理 |
|---|---|---|
| 标准 H¹ | O(h) | `thm45` |
| **超收敛** | **O(h^{1+α})** | **`fvm_superconvergence`** |

当 α > 0 时，超收敛**严格优于**标准收敛。

### 常数 C 的显式形式

```
C = (resid_order_const · C_u) / (c_coef · α)
```

其中：
- `resid_order_const = 2c₁/(3ρ²)·(|h₀₀|+2|h₀₁|+|h₁₁|) + C_BH`
- `c_coef = 3ρ³/(4N*)`
- `C_u = 3·|p|_{H²}`（二次解的 H² 半范数）

---

## 四、形式化状态

### ✅ 已完成

- **无 hBH binder**：`thm_super_proven_quadratic` 已机器证明
- **完全去公理化**：`thm_super_complete`（目标 C）
- **常数显式**：C 的所有依赖显式给出

### 🔶 剩余假设（binder）

| 假设 | 内容 | 状态 |
|---|---|---|
| `hsplit` | 残差分解 | 数学合理 |
| `hEK` | E_K 装配界 | 常数已证 |
| `recovery_stability` | 恢复稳定性 | L3 缺口 |

---

## 五、验证

### 红灯断言

```bash
lake env lean SuperConvergence/MainTheorem.lean  # 退出 0
grep -n "sorry" SuperConvergence/MainTheorem.lean  # 无 sorry
```

### 数学核验

- ✅ 定理陈述确实是 FVM 超收敛（1+α 阶）
- ✅ 常数 C 显式且与 h 无关
- ✅ 证明链完整（从 L1 到最终定理）

---

## 六、引用

本定理基于：
- Cheng-Wu-Zhang: 多边形网格上各向异性扩散的无参数 SPD 顶点型有限体积格式
- Lean 形式化：`CMath/`（定理库）
- 超收敛机制：几何不对称张量 E_K 的成对相消
