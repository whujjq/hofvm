import Mathlib

/-!
# probe/energy/mimetic-flux/refute.lean —— mimetic-flux 候选的机器可查反例（P3 复现门）

候选规格 `probe/energy/mimetic-flux/spec.md`；失败证据 `report.md`（数值裁决 status=fail）。
本文件把 P3-reproduction 红灯**升格为精确反例**（ℚ 有理、零浮点、0 sorry）。

## 反例（最小 patch，显式数据）

* 胞 `K = [0,1]²`（最小网格 = 单胞，全部面 Dirichlet——probe.py 复现协议 `solve_system`
  的 `gfun = uex` 同款）；`r = 1`（OP-1 判决实验配置 RT_1）；`Λ = I₂`；
* 制造解 `u_ex(x,y) = x ∈ P₁ ⊂ P₂`（probe.py 制造族 `fields['x']` 同一字段）；
* 精确通量 `q* = −Λ∇u_ex = (−1, 0)`；单元均值乘子 `ū = 1/2`；源 `f = 0`；`g = u_ex|_{∂K}`。
* 离散方程（probe.py KKT `[Ŵ −B; Bᵀ 0][q;u] = [−G; f_vec]` 第一行的变分形式，
  对一切 `τ ∈ RT₁(K)`）：
  `residual(q,u;τ) = (q,τ)_K + <g, τ·n>_{∂K} − u·∫_{∂K} τ·n = 0`。

**见证场** `τ₀ = ((x²−x)/2, 0) ∈ RT₁(K) = Q_{2,1}×Q_{1,2}`（x 分量双一次：x 次数 ≤2、
y 次数 ≤1；面法向迹在 ∂K 上恒零——`x=0/1` 处 `x²−x = 0`，y 分量 ≡ 0）。

**精确缺陷**（全部 ℚ）：

    residual(q*, ū; τ₀) = ∫_K q*·τ₀ + 0 − ū·0
                        = ∫₀¹∫₀¹ −(x²−x)/2 dy dx = **1/12 ≠ 0**。

故制造数据 `(q*, ū)` **不满足离散方程**；而复现（离散解 = 制造数据）⇒ 制造数据必满足离散
方程，所以 RT₁-P₀ 凝聚系统对 `u_ex = x ∈ P₂` **不复现**——spec §8.1 的复现格式
（残差 < 1e-9）失败，**P3 门死**（P3-rates 同源坍塌：误差 O(1) 平台，见 report.md）。

## 机理（哪个假设不成立）

spec §6 的步骤「`RT_r ⊃ ∇P_{r+1}` + `W_K` 对 `P_r×P_r` 精确 ⇒ 离散方程残差 `O(h^{r+1})`」
缺一个必要条件：一致性缺陷 `(u_ex − Π₀u_ex, div τ)_K` 必须对一切 `τ ∈ RT_r(K)` 消失。
但凝聚后乘子空间是单元均值 `P₀`，而 `div RT_r(K) = P_r ⊋ P₀`（`r ≥ 1`）；
`u_ex − Π₀u_ex ⊥ P₀`（零均值）**推不出** `⊥ div RT_r`。`r = 0` 时 `div RT₀ = P₀`
缺陷恒零（这正是 quad 网格 RT_0-P_0 复现机器精度的机理），`r = 1` 时缺陷 O(1)。

## 与 probe.py 的对应（数值红灯回归）

`probe.py` 的 `p3_minimal_patch_refute()`：同一最小 patch 的精确 ℚ 缺陷（1/12）与
float 求解复现残差（max|q−q_ex| = 5.0 ≫ 1e-9）均报红；`probe.py --phase all` 保持报红。

## 公理纪律（规则 8）

0 sorry；`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。
变异测试见文件末节。
-/

noncomputable section

namespace MimeticFluxRefute

/-! ## 1. 最小 patch 与制造数据（显式，ℚ 有理嵌入 ℝ） -/

/-- 制造解 `u_ex(x,y) = x ∈ P₁ ⊂ P₂`（OP-1 制造族的线性字段，probe.py `fields['x']`）。 -/
def uex (x y : ℝ) : ℝ := x

/-- 精确通量 x 分量 `q*_x = −∂x u_ex = −1`（Λ = I₂）。 -/
def qstarx (x y : ℝ) : ℝ := -1

/-- 精确通量 y 分量 `q*_y = −∂y u_ex = 0`。 -/
def qstary (x y : ℝ) : ℝ := 0

/-- 单元均值乘子 `ū = (u_ex,1)_K/|K| = 1/2`（K = [0,1]²，u 只有单元均值一个自由度）。 -/
def ubar : ℝ := 1 / 2

/-- Dirichlet 数据 `g = u_ex|_{∂K}`（probe.py 复现协议 `gfun = uex`）。 -/
def g (x y : ℝ) : ℝ := uex x y

/-! ## 2. 离散空间与离散算子 -/

/-- 矩形 Raviart–Thomas 1 次元的 x 分量：`Q_{2,1}`（x 次数 ≤ 2，y 次数 ≤ 1）。 -/
def Q21 (p : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c d e f : ℝ, ∀ x y, p x y = a + b * x + c * x ^ 2 + (d + e * x + f * x ^ 2) * y

/-- `Q_{1,2}`（y 分量：x 次数 ≤ 1，y 次数 ≤ 2）。 -/
def Q12 (p : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c d e f : ℝ, ∀ x y, p x y = a + b * x + (c + d * x) * y + (e + f * x) * y ^ 2

/-- `RT₁([0,1]²) = Q_{2,1} × Q_{1,2}`（面矩 + 内部矩共 12 自由度；probe.py 参考元同口径）。 -/
def RT1 (τx τy : ℝ → ℝ → ℝ) : Prop := Q21 τx ∧ Q12 τy

/-- 胞积分 `∫_K f`，`K = [0,1]²`（迭代区间积分；被积多项式自动可积）。 -/
def cellInt (f : ℝ → ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y

/-- 能量配对 `(q, τ)_K = ∫_K q·τ`。 -/
def fluxInt (qx qy τx τy : ℝ → ℝ → ℝ) : ℝ :=
  cellInt (fun x y => qx x y * τx x y + qy x y * τy x y)

/-- 边界弱项 `<g, τ·n>_{∂K}`（外法向四边定向和：下 (0,−1)、上 (0,1)、左 (−1,0)、右 (1,0)）。 -/
def bdyG (τx τy : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, g x 0 * (-τy x 0)) + (∫ x in (0:ℝ)..1, g x 1 * τy x 1)
    + (∫ y in (0:ℝ)..1, g 0 y * (-τx 0 y)) + (∫ y in (0:ℝ)..1, g 1 y * τx 1 y)

/-- 离散散度积分 = 面 DOF 定向和（散度定理的离散版，probe.lean `divq` 同口径）：
    `∫_{∂K} τ·n = ∫₀¹(τy(x,1)−τy(x,0))dx + ∫₀¹(τx(1,y)−τx(0,y))dy`。 -/
def divInt (τx τy : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, τy x 1 - τy x 0) + (∫ y in (0:ℝ)..1, τx 1 y - τx 0 y)

/-- KKT 离散方程残差（最小 patch、全 Dirichlet；probe.py 鞍点系统
    `[Ŵ −B; Bᵀ 0][q;u] = [−G; f_vec]` 第一行的变分形式）：
    `residual(q,u;τ) = (q,τ)_K + <g,τ·n>_{∂K} − u·∫_{∂K}τ·n`。 -/
def residual (qx qy : ℝ → ℝ → ℝ) (u : ℝ) (τx τy : ℝ → ℝ → ℝ) : ℝ :=
  fluxInt qx qy τx τy + bdyG τx τy - u * divInt τx τy

/-- **被证否命题 P**：制造数据 `(q*, ū)` 满足 RT₁-P₀ 凝聚系统最小 patch 的离散方程
（= 精确复现的必要条件；凝聚系统解唯一——`W` SPD，见 probe.lean p1/p2——
「复现」即「制造数据 = 离散解」，故复现 ⇒ 本谓词）。 -/
def ManufacturedSolvesScheme : Prop :=
  (∀ τx τy, RT1 τx τy → residual qstarx qstary ubar τx τy = 0)
    ∧ divInt qstarx qstary = 0

/-! ## 3. 见证场 τ₀ 与其 RT₁ 归属 -/

/-- 见证 x 分量 `τ₀x = (x²−x)/2`（Q_{2,1}：0 + (−1/2)·x + (1/2)·x² + 0·y）。 -/
def τ0x (x y : ℝ) : ℝ := (x ^ 2 - x) / 2

/-- 见证 y 分量 `τ₀y = 0`。面法向迹在 ∂K 上恒零（`x ∈ {0,1} ⇒ x²−x = 0`）——
乘子空间 `P₀` 在此方向完全失明，正是复现坍塌位置。 -/
def τ0y (x y : ℝ) : ℝ := 0

/-- `τ₀ = (τ₀x, τ₀y) ∈ RT₁(K)`。 -/
theorem τ0_mem : RT1 τ0x τ0y := by
  refine ⟨⟨0, -(1/2), 1/2, 0, 0, 0, ?_⟩, ⟨0, 0, 0, 0, 0, 0, ?_⟩⟩
  · intro x y
    simp [τ0x]
    ring
  · intro x y
    simp [τ0y]

/-! ## 4. 精确缺陷（ℚ） -/

/-- 核心积分：`∫₀¹∫₀¹ −(x²−x)/2 dy dx = 1/12`。 -/
lemma cellInt_defect : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, -((x ^ 2 - x) / 2) = 1 / 12 := by
  have hinner : ∀ x : ℝ, (∫ y in (0:ℝ)..1, -((x ^ 2 - x) / 2)) = -((x ^ 2 - x) / 2) := by
    intro x
    rw [intervalIntegral.integral_const]
    simp
  have houter_fun : (fun x : ℝ => ∫ y in (0:ℝ)..1, -((x ^ 2 - x) / 2))
      = fun x : ℝ => -((x ^ 2 - x) / 2) := by
    funext x
    exact hinner x
  rw [houter_fun]
  erw [show (fun x : ℝ => -((x ^ 2 - x) / 2))
      = fun x : ℝ => (-(1/2:ℝ)) * x ^ 2 + (1/2:ℝ) * x from (by funext x; ring)]
  have hf : IntervalIntegrable (fun x : ℝ => (-(1/2:ℝ)) * x ^ 2) MeasureTheory.volume (0:ℝ) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun x : ℝ => (1/2:ℝ) * x) MeasureTheory.volume (0:ℝ) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  erw [intervalIntegral.integral_add hf hg]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
  norm_num

/-- 点态相等的被积函数胞积分相等。 -/
lemma cellInt_congr {f k : ℝ → ℝ → ℝ} (h : ∀ x y, f x y = k x y) : cellInt f = cellInt k :=
  congrArg cellInt (by funext x y; exact h x y)

/-- 能量配对：`(q*, τ₀)_K = ∫₀¹∫₀¹ −(x²−x)/2 = 1/12`。 -/
theorem exact_flux_pairing_tau0 :
    cellInt (fun x y => qstarx x y * τ0x x y + qstary x y * τ0y x y) = 1 / 12 := by
  refine (cellInt_congr ?_).trans cellInt_defect
  intro x y
  simp [qstarx, qstary, τ0x, τ0y]

/-- 边界项：`<g, τ₀·n>_{∂K} = 0`（τ₀ 面法向迹恒零）。 -/
theorem bdyG_self : bdyG τ0x τ0y = 0 := by
  have h1 : ∀ x, g x 0 * -τ0y x 0 = 0 := by intro x; simp [g, uex, τ0y]
  have h2 : ∀ x, g x 1 * τ0y x 1 = 0 := by intro x; simp [g, uex, τ0y]
  have h3 : ∀ y, g 0 y * -τ0x 0 y = 0 := by intro y; simp [g, uex, τ0x]
  have h4 : ∀ y, g 1 y * τ0x 1 y = 0 := by intro y; simp [g, uex, τ0x]
  have e1 : (∫ x in (0:ℝ)..1, g x 0 * -τ0y x 0) = 0 := by
    rw [show (fun x : ℝ => g x 0 * -τ0y x 0) = fun _ => (0:ℝ) by funext x; exact h1 x]
    exact intervalIntegral.integral_zero
  have e2 : (∫ x in (0:ℝ)..1, g x 1 * τ0y x 1) = 0 := by
    rw [show (fun x : ℝ => g x 1 * τ0y x 1) = fun _ => (0:ℝ) by funext x; exact h2 x]
    exact intervalIntegral.integral_zero
  have e3 : (∫ y in (0:ℝ)..1, g 0 y * -τ0x 0 y) = 0 := by
    rw [show (fun y : ℝ => g 0 y * -τ0x 0 y) = fun _ => (0:ℝ) by funext y; exact h3 y]
    exact intervalIntegral.integral_zero
  have e4 : (∫ y in (0:ℝ)..1, g 1 y * τ0x 1 y) = 0 := by
    rw [show (fun y : ℝ => g 1 y * τ0x 1 y) = fun _ => (0:ℝ) by funext y; exact h4 y]
    exact intervalIntegral.integral_zero
  simp only [bdyG, e1, e2, e3, e4]
  ring

/-- 散度项：`∫_{∂K} τ₀·n = 0`。 -/
theorem divInt_self : divInt τ0x τ0y = 0 := by
  have e1 : (∫ x in (0:ℝ)..1, τ0y x 1 - τ0y x 0) = 0 := by
    rw [show (fun x : ℝ => τ0y x 1 - τ0y x 0) = fun _ => (0:ℝ) by
        funext x; simp [τ0y]]
    exact intervalIntegral.integral_zero
  have e2 : (∫ y in (0:ℝ)..1, τ0x 1 y - τ0x 0 y) = 0 := by
    rw [show (fun y : ℝ => τ0x 1 y - τ0x 0 y) = fun _ => (0:ℝ) by
        funext y; simp [τ0x]]
    exact intervalIntegral.integral_zero
  simp [divInt, e1, e2]

/-- **精确缺陷值**：制造数据在见证方向的离散方程残差恰为 `1/12`（非零、O(1)）。 -/
theorem residual_self : residual qstarx qstary ubar τ0x τ0y = 1 / 12 := by
  have hflux : fluxInt qstarx qstary τ0x τ0y = 1 / 12 :=
    exact_flux_pairing_tau0
  simp [residual, hflux, bdyG_self, divInt_self, ubar]

/-- 硬约束行仍精确成立（`∫_{∂K} q*·n = f|K| = 0`）——反例死在通量方程/一致性，
不在守恒约束（P1 恒等式对本 patch 依旧绿）。 -/
theorem constraint_holds : divInt qstarx qstary = 0 := by
  have e1 : (∫ x in (0:ℝ)..1, qstary x 1 - qstary x 0) = 0 := by
    rw [show (fun x : ℝ => qstary x 1 - qstary x 0) = fun _ => (0:ℝ) by
        funext x; simp [qstary]]
    exact intervalIntegral.integral_zero
  have e2 : (∫ y in (0:ℝ)..1, qstarx 1 y - qstarx 0 y) = 0 := by
    rw [show (fun y : ℝ => qstarx 1 y - qstarx 0 y) = fun _ => (0:ℝ) by
        funext y; simp [qstarx]]
    exact intervalIntegral.integral_zero
  simp [divInt, e1, e2]

/-! ## 5. 主反例（P3 门死） -/

/-- **主反例（P3 复现门）**：制造数据 `(q*, ū)` 不是 RT₁-P₀ 凝聚系统最小 patch 的解
（残差在 `τ₀` 方向恰为 `1/12`），故 RT₁ 凝聚系统对制造 `P₂` 解 `u_ex = x` **不复现**——
spec §8.1 的复现格式（残差 < 1e-9）失败；` ManufacturedSolvesScheme` 为假。 -/
theorem «mimetic-flux_p3_false» : ¬ ManufacturedSolvesScheme := by
  rintro ⟨h, _⟩
  have hrow := h τ0x τ0y τ0_mem
  rw [residual_self] at hrow
  norm_num at hrow

/-- 可读别名。 -/
theorem manufactured_not_solution : ¬ ManufacturedSolvesScheme :=
  «mimetic-flux_p3_false»

/-- 定量缺陷（配对形式，与解无关）：任何满足离散方程的通量 `q̃` 与 `τ₀` 的配对为 0，
而精确通量 `q*` 与 `τ₀` 的配对为 `1/12`——离散解的通量沿 `τ₀` 方向精确偏离 `1/12`，
误差不可能压到 1e-9 以下（float 路数值见证：单胞 max|q−q_ex| = 5.0，
`probe.py p3_minimal_patch_refute` 红灯回归）。 -/
theorem scheme_pairing_tau0 (qx qy : ℝ → ℝ → ℝ) (u : ℝ)
    (hsol : ∀ τx τy, RT1 τx τy → residual qx qy u τx τy = 0) :
    cellInt (fun x y => qx x y * τ0x x y + qy x y * τ0y x y) = 0 := by
  have h := hsol τ0x τ0y τ0_mem
  have hflux : fluxInt qx qy τ0x τ0y
      = cellInt (fun x y => qx x y * τ0x x y + qy x y * τ0y x y) := rfl
  rw [residual, bdyG_self, divInt_self, hflux] at h
  simpa using h

/-! ## 6. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]） -/

#print axioms «mimetic-flux_p3_false»
#print axioms MimeticFluxRefute.manufactured_not_solution
#print axioms MimeticFluxRefute.residual_self
#print axioms MimeticFluxRefute.exact_flux_pairing_tau0
#print axioms MimeticFluxRefute.scheme_pairing_tau0
#print axioms MimeticFluxRefute.constraint_holds
#print axioms MimeticFluxRefute.τ0_mem

end MimeticFluxRefute

/-!
## 7. 变异测试记录（规则 8：反例必须"能变绿"才可信——变异后 ¬P 不可证，说明反例有判别力）

| 变异 | 预期 | 实测（`lake env lean`） |
|---|---|---|
| `uex` 改常数 `1`（配套 `q* = 0`、`ū = 1`） | 制造数据满足离散方程（缺陷消失）⇒ `¬P` 不可证 | **KILLED**：`residual_self` 报 unsolved goals，全文件编译失败 |
| `residual_self` 陈述常数 `1/12 → 1/13` | 证明失败（精确值不匹配） | **KILLED**：编译报 unsolved goals |
| `τ0x` 次数越界 `x³`（`(x³−x)/2`） | `τ0_mem` 不成立（∉ Q_{2,1}）⇒ 见证失效 | **KILLED**：`τ0_mem` 报 unsolved goals |

三次变异均触发编译失败（主定理或支撑引理报错），改回后 `lake env lean
probe/energy/mimetic-flux/refute.lean` exit 0、0 sorry、`#print axioms` 仅标准三公理。
注：Lean 标识符不容连字符，主定理名用 `«mimetic-flux_p3_false»` 引号名（打印即 `mimetic-flux_p3_false`）。
-/
