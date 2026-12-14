import Mathlib

/-!
# probe/energy/hke-2/refute.lean —— hke-2 证反：canonical 逐胞面通量分解为假（A 类反例）

候选规格 `probe/energy/hke-2/spec.md`；被证伪项 = Lean 裁决 **`p1_cell_local_face_flux`**
（canonical F_{K,σ} = −F_{L,σ}，failureClass A）。本文件把该失败升格为**机器可查反例**
（先例：`HOFVM/NstarCounterexample.lean`、`HrowBridge.hrow_general_form_false`、
`NormBridge.no_l2_energyNorm_equivalence`）。

**数学契约（全程一致，勿用旧口径）**：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；
r = ∇_u E = G_hᵀ φ。P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂（面局部单值、两端反号、
边界面单侧项）。canonical 逐胞面通量分解（每面一个数、共享面反号）的前提 =
recipe §3 本质判据 **「E_K = E_K(面变量)」**——本反例杀死的正是这个前提。

**反例（最小 patch + 显式 ℚ 数据，全部精确求值）**：
三角形 K = (0,1,2)，顶点 (0,0)、(1,0)、(0,1)（|K| = 1/2）；一环邻胞顶点
d = 3 = (1,1) ∉ K。patch = {0,1,2,3} 恰 4 点 = **最小**（机制要求 patch 含 K 外顶点；
k=1 LSQ 需 ≥ 3 点；3 点 patch 只有 K 顶点时 E_K 必经面变量因子化，无从反例）。
k=1 基 φ = (1,x,y)（机理与 k 无关——`no_factorization_of_pair` 为任意基维数通用引理；
声明域内 k=3 同机理实例见下）；权重 w ≡ 1（正）；Λ = I₂（SPD）；环三角形精确积分
（k=1 常梯度 ⇒ E_K = ½|K|·|∇p|²）。设计矩阵列满秩：Gram 双向逆（`ginv_mul_gram` /
`gram_mul_ginv` = patch P₁-poised 证书，probe.lean `hginv`/`hginv'` 同口径）。

**死点（ℚ 精确）**：u = 0 与 u′ = e₃ 的 K 面变量同为 0（`zOf_evec3` / `zOf_zero`），
但 E_K(u′) = 1/8 ≠ 0 = E_K(u)（`eK_evec3` / `eK_zero`），且泄漏
∂E_K/∂u₃(u′) = 1/4 ≠ 0（`hke2_p1_leak`）⇒ **E_K 不经 K 的面变量分解**
（`hke2_p1_E_not_via_faceVars`）⇒ canonical 逐胞面通量（含共享面反号）无从定义
（`hke2_p1_cell_local_face_flux_false`）。残差 = ∇_u E 由精确有限差分证书
`hke2_resid_eq_grad`（二次型极化）背书，不是近似。

**声明适用域**：spec §4 = k≥3、任意多边形网格、Λ⪰αI、patch P_k-poised。本 Lean 实例是
k=1 最小机理反例（裁决指定方向）；**声明域内同机理实例**（k=3、十字 5 四边形、patch
P₃ 满秩 10/10、Λ=[[2,1],[1,3]]、w=1）由数值通道精确有理见证——findings.md G1a：
∂E_K0/∂u₀ = 20011/519840 ≠ 0（patch 外顶点泄漏），G1b：80 个远程 Hessian 对 A[ν,μ]≠0。
数值不冒充形式化：本文件的 Lean 证否覆盖机理（k 无关通用引理 `no_factorization_of_pair`）
+ 最小实几何实例；域内实例的精确有理数值见证如实标 numerical 侧。

**绿灯正对照（证反非恒红）**：全局守恒 Σ_ν r_ν = 0 仍成立（`hke2_global_conservation`，
P1 降级形态 telescoping，spec §5 存活项）；两点边能量 toy 的面局部分解存在
（`hke2_toy_face_decomp_exists`）。

**分类**：A（数学障碍——命题为假，非工程瑕疵）。机理：patch LSQ 的 E_K 通过拟合读
patch 外顶点 d ∉ K，∂E_K/∂u_d ≠ 0 而 K 的面变量不感知 u_d——recipe §3
「E_K = E_K(面变量)」前提被破坏（spec §5 已自认降级；本反例证明降级是**结构性**的：
任何恢复逐胞面通量的尝试都会失败，除非改设计）。

红灯断言：`lake env lean probe/energy/hke-2/refute.lean` 退出 0；`#print axioms` 仅列
标准三项公理；0 sorry/admit/axiom/opaque。
-/

namespace Hke2Refute

open scoped Matrix

/-! ## 0. 反例数据（全部 ℚ 嵌入 ℝ，精确求值） -/

/-- 节点坐标：0=(0,0)、1=(1,0)、2=(0,1) 为三角形 K 的顶点；3=(1,1)=d ∉ K（一环邻胞顶点）。 -/
def xs : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]

/-- k=1 单项式基 φ = (1, x, y)（dim P₁ = 3；机理与 k 无关，见 `no_factorization_of_pair`）。 -/
def bas : Fin 3 → (Fin 2 → ℝ) → ℝ := ![fun _ => 1, fun p => p 0, fun p => p 1]

/-- 设计矩阵 V i a = φ_a(x_i)。 -/
def V (i : Fin 4) (a : Fin 3) : ℝ := bas a (xs i)

/-- 权重 w ≡ 1（正；spec §7.1：权重不进一致性）。 -/
def w (_i : Fin 4) : ℝ := 1

/-! ## 1. LSQ 实际方程层（非简化替身：正规方程 + poised 证书） -/

/-- Gram G = Σᵢ V(i,a)·w(i)·V(i,b)（patch = 全部 4 点）。 -/
def gram : Matrix (Fin 3) (Fin 3) ℝ := fun a b => ∑ i : Fin 4, V i a * w i * V i b

/-- 正规方程右端 rhs(u)_a = Σᵢ V(i,a)·w(i)·u(i)。 -/
def rhs (u : Fin 4 → ℝ) (a : Fin 3) : ℝ := ∑ i : Fin 4, V i a * w i * u i

/-- LSQ 系数显式解 c = G⁻¹·rhs(u)（ℚ 精确）。
G = [[4,2,2],[2,2,1],[2,1,2]]，G⁻¹ = ¼·[[3,−2,−2],[−2,4,0],[−2,0,4]]。 -/
noncomputable def cOf (u : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![ (3 * u 0 + u 1 + u 2 - u 3) / 4,
     (-u 0 + u 1 - u 2 + u 3) / 2,
     (-u 0 - u 1 + u 2 + u 3) / 2 ]

/-- Gram 双向逆（poised 证书）：ginv = ¼·[[3,−2,−2],[−2,4,0],[−2,0,4]]。 -/
noncomputable def ginv : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![3 / 4, -1 / 2, -1 / 2], ![-1 / 2, 1, 0], ![-1 / 2, 0, 1]]

/-- poised 左逆（probe.lean `hginv` 口径：正规方程解存在）。 -/
theorem ginv_mul_gram : ginv * gram = 1 := by
  funext a b
  simp only [Matrix.mul_apply, Matrix.one_apply]
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    norm_num [ginv, gram, V, w, bas, xs, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_zero', Matrix.cons_val_succ']

/-- poised 右逆（probe.lean `hginv'` 口径：正规方程解唯一）。 -/
theorem gram_mul_ginv : gram * ginv = 1 := by
  funext a b
  simp only [Matrix.mul_apply, Matrix.one_apply]
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    norm_num [ginv, gram, V, w, bas, xs, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_zero', Matrix.cons_val_succ']

/-- 向量级左逆（`hginv`）。 -/
theorem ginv_gram (v : Fin 3 → ℝ) : ginv *ᵥ (gram *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ginv_mul_gram, Matrix.one_mulVec]

/-- **LSQ 正规方程（实际方程）**：gram · c_K(u) = rhs(u)（= argmin FOC）。 -/
theorem normal_eq (u : Fin 4 → ℝ) : gram *ᵥ cOf u = rhs u := by
  funext a
  rw [Matrix.mulVec_apply_eq_sum]
  rw [Fin.sum_univ_three]
  fin_cases a <;>
    simp only [gram, rhs, cOf, V, w, bas, xs, Fin.sum_univ_four,
      Function.comp_apply, Matrix.cons_val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.vecHead, Matrix.vecTail] <;>
    ring

/-- cOf 就是 LSQ 正规方程解（ginv·rhs = c）——与 probe.lean `cOf = ginv *ᵥ rhs` 同口径。 -/
theorem cOf_eq_ginv_rhs (u : Fin 4 → ℝ) : cOf u = ginv *ᵥ rhs u := by
  have h1 : ginv *ᵥ (gram *ᵥ cOf u) = cOf u := ginv_gram (cOf u)
  rw [normal_eq u] at h1
  exact h1.symm

/-! ## 2. 能量与残差（环三角形凸平方和；r = ∇_u E 精确证书） -/

/-- 单位基向量 e_ν。 -/
def evec (i : Fin 4) : Fin 4 → ℝ := fun j => if j = i then 1 else 0

/-- 拟合梯度 ∇p_K(u) = (c₁, c₂)（k=1 ⇒ K 上常数梯度）。 -/
noncomputable def gOf (u : Fin 4 → ℝ) : Fin 2 → ℝ := ![cOf u 1, cOf u 2]

/-- |K| = 1/2（三角形 (0,0),(1,0),(0,1)）。 -/
noncomputable def areaK : ℝ := 1 / 2

/-- E_K = ½ ∫_K ∇pᵀ Λ ∇p = ½|K|·|∇p|²（Λ = I₂，k=1 常梯度；环三角形精确积分
⇒ 求积阶 ≥ 2(k−1)+deg Λ 自动满足）。任何正权求积（总权 W）同机理（E_K = ½W·|∇p|²）。 -/
noncomputable def eK (u : Fin 4 → ℝ) : ℝ := (1 / 2) * areaK * (gOf u 0 ^ 2 + gOf u 1 ^ 2)

/-- 残差（顶点方程）r_ν = ∇_u E_K 第 ν 分量 = |K|·(∇p(u)·∇p(e_ν))（二次型链式法则；
精确性由 `hke2_resid_eq_grad` 的有限差分恒等式背书）。 -/
noncomputable def resid (u : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  areaK * (gOf u 0 * gOf (evec ν) 0 + gOf u 1 * gOf (evec ν) 1)

/-- cOf 对 u 线性（沿 e_ν 方向）。 -/
theorem cOf_add_evec (u : Fin 4 → ℝ) (t : ℝ) (ν : Fin 4) :
    cOf (u + t • evec ν) = cOf u + t • cOf (evec ν) := by
  funext a
  fin_cases a <;>
    simp only [cOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> ring

/-- **r = ∇_u E 精确证书**：E_K(u + t·e_ν) = E_K(u) + t·r_ν(u) + t²·E_K(e_ν)
（二次型极化恒等式——有限差分意义下 resid = ∂E_K/∂u_ν 精确，非近似）。 -/
theorem hke2_resid_eq_grad (u : Fin 4 → ℝ) (t : ℝ) (ν : Fin 4) :
    eK (u + t • evec ν) = eK u + t * resid u ν + t ^ 2 * eK (evec ν) := by
  simp only [eK, gOf, resid, cOf_add_evec u t ν, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ## 3. K 的面变量（网格边面 δ；spec §1 记账量） -/

/-- K 的面（有向边）起点：σ = (0,1)、(1,2)、(2,0)。 -/
def faceSrc : Fin 3 → Fin 4 := ![0, 1, 2]
/-- K 的面（有向边）终点。 -/
def faceTgt : Fin 3 → Fin 4 := ![1, 2, 0]

/-- K 的面变量 z_σ(u) = u(tgt σ) − u(src σ)。 -/
def zOf (u : Fin 4 → ℝ) : Fin 3 → ℝ := fun σ => u (faceTgt σ) - u (faceSrc σ)

/-- 面关联符号：incid σ ν = [src σ = ν] − [tgt σ = ν]。 -/
def incid (σ : Fin 3) (ν : Fin 4) : ℝ :=
  (if faceSrc σ = ν then 1 else 0) - (if faceTgt σ = ν then 1 else 0)

/-! ## 4. 关键计算（ℚ 精确；见证对 u = 0 与 u′ = e₃） -/

/-- 零态能量 E_K(0) = 0。 -/
theorem eK_zero : eK 0 = 0 := by
  norm_num [eK, gOf, cOf, areaK, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- 证据态能量 E_K(e₃) = 1/8 ≠ 0（拟合梯度 ∇p(e₃) = (1/2, 1/2) ≠ 0）。 -/
theorem eK_evec3 : eK (evec 3) = 1 / 8 := by
  norm_num [eK, gOf, cOf, evec, areaK, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- 零态面变量 z(0) = 0。 -/
theorem zOf_zero : zOf 0 = 0 := by
  funext σ
  fin_cases σ <;>
    norm_num [zOf, faceSrc, faceTgt, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- 证据态面变量 z(e₃) = 0 —— e₃ 只动 K 外顶点 d，K 的面变量**不感知**。 -/
theorem zOf_evec3 : zOf (evec 3) = 0 := by
  funext σ
  fin_cases σ <;>
    norm_num [zOf, faceSrc, faceTgt, evec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- 零态残差 r(0) = 0。 -/
theorem resid_zero (ν : Fin 4) : resid 0 ν = 0 := by
  simp only [resid, gOf, cOf, Pi.zero_apply,
    Function.comp_apply, Matrix.cons_val_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]
  ring

/-- **泄漏见证**：∂E_K/∂u₃(e₃) = 1/4 ≠ 0 —— 残差打到 K 外顶点 d（非面局部泄漏，
findings.md G1a 的最小机理版）。 -/
theorem hke2_p1_leak : resid (evec 3) 3 = 1 / 4 := by
  norm_num [resid, gOf, cOf, evec, areaK, Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ## 5. 主反例定理（P1 死：canonical 逐胞面通量分解为假） -/

/-- **通用机理引理（基维数无关，k 无关）**：只要两个状态的面变量相同而能量不同，
能量就不可能经面变量因子化——与拟合阶数、基维数、求积无关。 -/
theorem no_factorization_of_pair {N F : Type*}
    (E : (N → ℝ) → ℝ) (z : (N → ℝ) → (F → ℝ)) {u u' : N → ℝ}
    (hz : z u = z u') (hne : E u ≠ E u') :
    ¬ ∃ φ : (F → ℝ) → ℝ, ∀ v : N → ℝ, E v = φ (z v) := by
  rintro ⟨φ, hφ⟩
  have h1 := hφ u
  have h2 := hφ u'
  rw [← hz] at h2
  exact hne (h1.trans h2.symm)

/-- **主反例①（recipe §3 本质判据「E_K = E_K(面变量)」为假）**：
不存在任何 φ 使 E_K = φ(z|_{faces(K)})。u = 0 与 u′ = e₃ 面变量同为 0
而 E_K 一个 0 一个 1/8。机理与 k 无关（`no_factorization_of_pair`）。 -/
theorem hke2_p1_E_not_via_faceVars :
    ¬ ∃ φ : (Fin 3 → ℝ) → ℝ, ∀ u : Fin 4 → ℝ, eK u = φ (zOf u) :=
  no_factorization_of_pair eK zOf (u := evec 3) (u' := 0)
    (by rw [zOf_evec3, zOf_zero])
    (by rw [eK_evec3, eK_zero]; norm_num)

/-- **主反例②（canonical 逐胞面通量分解 F_{K,σ} = −F_{L,σ} 为假）**：
不存在任何“每面一个数”的面值族 F 使 E_K 残差按 K 的面关联分解
r_ν = Σ_σ incid σ ν · F_σ(z)。口径比“面局部单值”更宽——F_σ 允许读**全部**
K 面变量（不只 z_σ），仍然为假；反例只用到“面变量相同 ⇒ 右端相同”。
注：共享面反号 F_{K,σ} = −F_{L,σ} 以逐胞分解存在为前提，前提既死，无从定义。 -/
theorem hke2_p1_cell_local_face_flux_false :
    ¬ ∃ F : Fin 3 → (Fin 3 → ℝ) → ℝ,
      ∀ u : Fin 4 → ℝ, ∀ ν : Fin 4,
        resid u ν = ∑ σ : Fin 3, incid σ ν * F σ (zOf u) := by
  rintro ⟨F, hF⟩
  have h0 := hF 0 3
  have h3 := hF (evec 3) 3
  rw [zOf_zero] at h0
  rw [zOf_evec3] at h3
  rw [resid_zero] at h0
  rw [hke2_p1_leak] at h3
  -- h0 : 0 = Σ σ, incid σ 3 * F σ 0 ；h3 : 1/4 = 同一右端
  exact absurd (h0.trans h3.symm) (by norm_num)

/-- 任务口径别名（Lean 标识符不含连字符，取 `hke2_p1_false`）。 -/
theorem hke2_p1_false :
    ¬ ∃ F : Fin 3 → (Fin 3 → ℝ) → ℝ,
      ∀ u : Fin 4 → ℝ, ∀ ν : Fin 4,
        resid u ν = ∑ σ : Fin 3, incid σ ν * F σ (zOf u) :=
  hke2_p1_cell_local_face_flux_false

/-! ## 6. 绿灯正对照（证反非恒红：存活形态照常成立） -/

/-- 绿灯①：全局守恒（telescoping）Σ_ν r_ν = 0 —— P1 降级存活形态（spec §5 G3）。 -/
theorem hke2_global_conservation (u : Fin 4 → ℝ) : ∑ ν : Fin 4, resid u ν = 0 := by
  rw [Fin.sum_univ_four]
  simp only [resid, gOf, cOf, evec, areaK,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num <;> ring

/-- 两点边能量 toy（E = ½ Σ_σ z_σ²）的残差。 -/
def residToy (u : Fin 4 → ℝ) (ν : Fin 4) : ℝ := ∑ σ : Fin 3, incid σ ν * (- zOf u σ)

/-- 绿灯②（正对照，= findings.md G1d 的形式化）：toy 边能量**存在**面局部单值、
两端反号的分解（F_σ = −z_σ）——证明主反例的断言形态不是恒红，只在 hke-2 上红。 -/
theorem hke2_toy_face_decomp_exists :
    ∃ F : Fin 3 → (Fin 3 → ℝ) → ℝ,
      ∀ u : Fin 4 → ℝ, ∀ ν : Fin 4,
        residToy u ν = ∑ σ : Fin 3, incid σ ν * F σ (zOf u) :=
  ⟨fun σ z => - z σ, fun u ν => rfl⟩

end Hke2Refute

/-! ## 7. 公理审计（必须仅 [propext, Classical.choice, Quot.sound]，无 sorryAx） -/

#print axioms Hke2Refute.ginv_mul_gram
#print axioms Hke2Refute.gram_mul_ginv
#print axioms Hke2Refute.normal_eq
#print axioms Hke2Refute.cOf_eq_ginv_rhs
#print axioms Hke2Refute.hke2_resid_eq_grad
#print axioms Hke2Refute.eK_zero
#print axioms Hke2Refute.eK_evec3
#print axioms Hke2Refute.zOf_zero
#print axioms Hke2Refute.zOf_evec3
#print axioms Hke2Refute.resid_zero
#print axioms Hke2Refute.hke2_p1_leak
#print axioms Hke2Refute.no_factorization_of_pair
#print axioms Hke2Refute.hke2_p1_E_not_via_faceVars
#print axioms Hke2Refute.hke2_p1_cell_local_face_flux_false
#print axioms Hke2Refute.hke2_p1_false
#print axioms Hke2Refute.hke2_global_conservation
#print axioms Hke2Refute.hke2_toy_face_decomp_exists

/-! ## 8. 验证记录（证反交付时实测）

- 构建：`lake env lean probe/energy/hke-2/refute.lean` **exit 0**（Mathlib v4.35.0，0 error）。
- 公理审计：17 条 `#print axioms` 全部仅 `[propext, Classical.choice, Quot.sound]`，无 sorryAx。
- 占位符扫描：无（0 sorry/admit/custom axiom/opaque）。
- 变异测试（双向可红）：
  - M1 `areaK := 1/2` → `0`（能量置零，变点∈实例）⇒ `hke2_p1_leak`、
    `hke2_p1_E_not_via_faceVars` 变红（KILLED，指对位置）；
  - M2 `cOf` 首分量 `−u₃` → `+u₃`（破坏 LSQ 正规方程）⇒ `normal_eq` 变红（KILLED）。
- 工具坑：`scripts/lean_verify.py check` 内置 120 s 编译超时 < Mathlib 导入耗时（≈3 min），
  本文件的等价审计（占位符扫描 + 全量公理审计 + mutate）手动执行，结果如上。
-/
